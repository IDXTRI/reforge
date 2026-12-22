# Design

```
 C source ──> cfront ──> plan ──> translate ──> Rust ──┐
    │                                                  ├──> engine ──> report
    └──────────────> three C builds ───────────────────┤
                                                       │
 exe ──> lift ──> emit_c ──> recovered C ──────────────┘
  └──────────────> its own machine code (the old side)
```

| File | Job |
|---|---|
| `src/together.rs` | Joins the files of a program, and settles private names that two of them use |
| `src/cfront.rs` | Reads C through clang's syntax tree. A list of allowed parts; everything else is a refusal for that function |
| `src/plan.rs` | Decides what each pointer becomes: slice, reference, index, `Vec`, `Option`, or a raw pointer in `unsafe` |
| `src/translate.rs`, `src/rir.rs` | Writes Rust as a tree, prints it, and makes the planted mistakes |
| `src/lift.rs` | Reads the exe, decodes functions, turns machine code into variables and expressions |
| `src/emit_c.rs` | Turns jumps into loops and ifs, guesses types, writes C |
| `src/contract.rs` | What a signature does not say: buffer lengths and sensible ranges |
| `src/engine.rs`, `rt/rf_rt.c` | The tester |
| `src/check.rs` | Builds both sides, runs the tester, collects results |
| `src/fuzz.rs` | Random C programs |
| `src/report.rs`, `assets/` | The report page |

## The tester

**Three builds of the old C.** One build alone can hide a mistake.

- `checked` stops at undefined behaviour (clang's UBSan) and fills unset variables with a pattern.
- `plain` is not optimised, fills unset variables with zero, and counts branches.
- `fast` is optimised (`-O2`).

If the three disagree, the C itself has no single answer for that input. The input is set aside and named. It is never reported as a difference.

**Buffers end at a wall.** Each buffer sits against memory that cannot be touched, with 36 GB reserved on each side. The `checked` build has the wall at the end, the `plain` build at the start. A read one element too far stops at once.

**Inputs.** Random values, edge values, and numbers taken from both the old and the new code. An input that reaches a new branch is kept and changed a little to make more.

**When something differs**, the input is made smaller for as long as the difference stays.

**Each function runs in its own process**, so a crash or an endless loop costs one function, not the run.

**What is compared:** the return value, also when it is a whole struct, every buffer and struct the function could write to, and whether it stopped.

## C to Rust

- Unsigned arithmetic wraps in C, so it becomes `wrapping_add` and so on.
- Signed overflow is undefined in C. It becomes plain `+`, and the test build of the Rust stops on overflow. A normal release build of Rust wraps instead, unless `overflow-checks` is on.
- If a pointer fits no safe type, the whole function uses raw pointers inside `unsafe`, and the report says why.
- Global variables are inputs too. The tester sets them before each call and compares them after it.
- A linked list or a tree is built link by link for the test, with both short and long ones, and every node is compared.
- `malloc` becomes a `Vec`. A mistake such as use after free then becomes a compile error.

## Exe to C

1. Find functions by following direct calls from the start of the program, and every address the exe lists or takes.
2. Recover the functions that are called first, so their arguments are known. For recursion, guess the signature and repeat until it stays the same.
3. Turn each instruction into assignments on registers. Remember what every compare saw, because the jump may come later. A 16-byte register is two 8-byte ones.
4. Give each place on the stack its own variable. If an address on the stack is used, treat that part as one local array instead.
5. Split each register into the separate variables that lived in it, and give each the smallest width it needs.
6. Refuse, or return a smaller type, if a part of a register that nobody set could reach the result.
7. Put values used once back into the place that uses them.
8. Turn `x * M >> s` back into `x / d`, only when `0 <= M*d - 2^s <= 2^(s-32)`. That rule makes the quotient exact for every 32-bit `x`, so this one step is proven and not only tested. Signed division and 33-bit multipliers have rules of the same kind.
9. Rebuild loops and ifs from the jumps. Use `goto` only where nothing else fits.
10. Write unsigned C, because that is what the processor does and C defines it fully.

**Tables.** An exe does not say where a table ends, so its length is a guess. If an input reads beyond the guessed end, the same C runs again with its tables read from the exe's own memory. A different answer there still counts as a difference. The same answer is listed as not counted, never as a match.

For the test, the exe is loaded into memory without being started, and its own machine code is called directly.

The exe side is less strict than the C side. There is one build, no undefined-behaviour checks inside it, and no branch counting in the old code. Branches are counted in the recovered C.

## The survivors

`reforge plant` makes one small mistake at a time in correct code. These 266 were not caught. Each was read one by one.

**Missed (2 in Rust)**

Both are in `blake3_hasher_update_base`. They are real mistakes, and the tester should have found them.

| Mistake | When it shows |
|---|---|
| `while input_len > 1024` became `> 1025` | exactly 1,025 bytes are left at that point |
| `if input_len > 0` became `>= 0` | the input ends exactly with a full block of 2,048 or 4,096 bytes, and the hash was at the start of a chunk |

**Cannot change any answer (209 in Rust, 17 in recovered C)**

First the 139 in BLAKE3, by kind:

| Count | Mistake | Why nothing changes |
|---|---|---|
| 44 | wrapping became saturating | the values stay far from the limits |
| 35 | an 8-bit cast | the value is at most 64, or the result is cut to 8 bits anyway |
| 19 | a starting value of 1, not 0 | it is overwritten before anything reads it |
| 15 | a slice one element too long | nobody reads that element |
| 12 | in the check and the loop of `compress_subtree_to_parent_node` | with the portable C there are always exactly 2 values, so the check holds and the loop never runs |
| 6 | `1024` became `1025`, `>=` became `>`, or `*` became `+`, where chunks are split | both ways of splitting give the same hash |
| 3 | `>` became `>=` where the smaller of two is taken | picks between equal values |
| 2 | shift in the other direction | it shifts by 0 |
| 1 | `subtree_len - 1` became `- 2` | only bits above the lowest ten count |
| 1 | `out_len / 64` became `* 64` in a test for 0 | the call it guards then has 0 blocks to do |
| 1 | clears 65 bytes, not 64 | the next byte is already 0 |

The rest, by function:

| Where | Mistake | Why nothing changes |
|---|---|---|
| `gcd` (2) | `a < 0` became `a <= 0` or `a < 1` | `-0` is `0` |
| `count_bits` | wrapping became saturating | only runs when `x` is not 0 |
| `add_saturated` (2), `swap16` | an 8-bit cast | the result is cut to those bits anyway |
| `to_number`, `upper` | signed byte read as unsigned | already known to be a digit or a letter |
| `is_palindrome` | `<` became `<=` | compares the middle letter with itself |
| `count_words` | `inside = 1` became `2` | only tested for zero or not |
| `copy_text` (2), `adler32` (2), `rle_pack` (6) | wrapping became saturating | the sums stay far below the limit |
| `find_max`, `bubble_sort` (`>=`), `inside_box` (4) | `>` became `>=` | keeps or swaps an equal value |
| `bubble_sort` (2) | more outer passes | the inner loop is empty by then |
| `binary_search` | `<` became `<=` | the equal case has already returned |
| `fibonacci` (2), `stack_push`, `stack_pop`, `ring_put`, `inside_box` (8) | index read as 8 bits | the index is always below 16 |
| `tree_depth`, `edit_distance` (2) | `>` or `<` also takes equal values | picks between equal values |
| `edit_distance` | a loop starts at 1, not 0 | element 0 is already 0 |
| `edit_distance` (9) | index read as 8 bits | the code refuses texts above 32 characters |
| `hash_words`, `text_copy` | wrapping became saturating | the values stay far from the limits |
| `clamp_order`, `clamp_stock` (3) | a limit moved onto a value | gives the same answer for that value |
| `order_total` | `+=` became `-=` for the number of pieces | only tested for zero or not |
| `text_copy` | the new buffer starts with 1, not 0 | every byte is overwritten |
| `tree_find` | `<` became `<=` | the equal case has already ended the loop |
| `day_name` (2), `to_byte` (2) | a limit moved onto a value | that value has already been handled, or gives the same answer |
| `square_root` | `x > 1` became `x >= 1` | both start at 1 |
| `square_root` | `x > 1` became `x > 2` | another starting point, the same result. Checked for all 8,388,608 floats above 1 and up to 2 |
| `f_1030`, `f_1060` | compare with or without equal | picks between equal values |
| `f_1060`, `f_1170` | widened with the wrong sign | the value is never negative there |
| `f_10e0` (2) | widened with the wrong sign | only the lowest 8 bits are used |
| `f_1040` in `deeper.exe` | signed compare became unsigned | the value is never negative there |
| `f_1110` (2), `f_1140` (2), `f_1240` (4) in `deeper.exe` | widened with the wrong sign | small table positions, never negative |
| `f_1240` in `deeper.exe` | unsigned shift became signed | only the lowest 3 bits are kept |
| `f_1240` in `deeper.exe` | a loop fills 9 elements, not 8 | the ninth is never read |

**Outside what the test allows (23 in Rust, 3 in recovered C)**

| Where | Mistake | When it would matter |
|---|---|---|
| `histogram` | wrapping became saturating | more than 4 billion equal bytes |
| `fibonacci` | wrapping became saturating | `n` above 93; the comment in the C limits it to 90 |
| `find_first` (2), `scale_points` | index read as 8 bits | buffers above 127 elements; the comment in the C keeps them at 40 or below |
| `order_total` (4), `stock_find`, `stock_take` (4), `stock_value` (2) | index read as 8 bits | more than 127 shelves; the comment in the C allows 8 |
| `blake3_hasher_update_base` (4) | wrapping became saturating | after at least 2^54 chunks; the note allows a counter up to 7 |
| `blake3_hasher_update_base`, `output_root_bytes` | an 8-bit cast | more than 255 chunks or blocks at once |
| `text_add` | index read as 8 bits | a text buffer above 127 characters |
| `f_1140` in `deeper.exe` | length widened with the wrong sign | a buffer of 2 GB or more |
| `f_1000` | length widened with the wrong sign | a buffer of 2 GB or more |
| `f_1060` | length compared as unsigned | a negative length, where the old code already reads an element that isn't there |

**Functions without any input (12 in recovered C)**

These are the `start` functions of the two sample exes: `f_1250` in `lost.exe` (9) and `f_12a0` in `deeper.exe` (3). They always do the same single run, so a mistake that leaves that one result alone can't be seen. For 3 of the 9 nothing could be compared at all.

Planting also found real gaps in the tester while it was being built. All are closed now:

- buffers were never longer than 255 elements;
- texts were never longer than about 50 characters;
- even then most lengths were short, so long inputs in an unusual state were almost never tried;
- buffers stayed below 756 elements even when a note asked for more, so BLAKE3 was never tried above its first 1,024 bytes;
- an endless loop on an undefined input could hide a mistake;
- numbers that appear only in the new code were not tried;
- recovered C that read beyond a table's guessed end was set aside without a second look.

The random programs found mistakes in REFORGE itself. The last ones, all fixed, were in the exe half: a sign left above an 8-bit number, a variable declared twice after a `goto`, and a register that only one way through the function had set. Their seeds are now a test.
