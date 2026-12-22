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

**What is compared:** the return value, every buffer and struct the function could write to, and whether it stopped.

## C to Rust

- Unsigned arithmetic wraps in C, so it becomes `wrapping_add` and so on.
- Signed overflow is undefined in C. It becomes plain `+`, and the test build of the Rust stops on overflow. A normal release build of Rust wraps instead, unless `overflow-checks` is on.
- If a pointer fits no safe type, the whole function uses raw pointers inside `unsafe`, and the report says why.
- `malloc` becomes a `Vec`. A mistake such as use after free then becomes a compile error.

## Exe to C

1. Find functions by following direct calls from the start of the program.
2. Turn each instruction into assignments on registers. Remember what every compare saw, because the jump may come later.
3. Split each register into the separate variables that lived in it, and give each the smallest width it needs.
4. Put values used once back into the place that uses them.
5. Turn `x * M >> s` back into `x / d`, only when `0 <= M*d - 2^s <= 2^(s-32)`. That rule makes the quotient exact for every 32-bit `x`, so this one step is proven and not only tested.
6. Rebuild loops and ifs from the jumps.
7. Write unsigned C, because that is what the processor does and C defines it fully.

For the test, the exe is loaded into memory without being started, and its own machine code is called directly.

The exe side is less strict than the C side. There is one build, no undefined-behaviour checks inside it, and no branch counting in the old code. Branches are counted in the recovered C.

## The survivors

`reforge plant` makes one small mistake at a time in correct code. These 52 were not caught. We checked each by hand.

**Cannot change any answer (42 in Rust, 6 in recovered C)**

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
| `f_1030`, `f_1060` | compare with or without equal | picks between equal values |
| `f_1060`, `f_1170` | widened with the wrong sign | the value is never negative there |
| `f_10e0` (2) | widened with the wrong sign | only the lowest 8 bits are used |

**Outside what the test allows (2 in Rust, 2 in recovered C)**

| Where | Mistake | When it would matter |
|---|---|---|
| `histogram` | wrapping became saturating | more than 4 billion equal bytes |
| `fibonacci` | wrapping became saturating | `n` above 93; the comment in the C limits it to 90 |
| `f_1000` | length widened with the wrong sign | a buffer of 2 GB or more |
| `f_1060` | length compared as unsigned | a negative length, where the old code already reads an element that isn't there |

Planting also found real gaps in the tester while it was being built. All are closed now:

- buffers were never longer than 255 elements;
- texts were never longer than about 50 characters;
- an endless loop on an undefined input could hide a mistake;
- numbers that appear only in the new code were not tried.
