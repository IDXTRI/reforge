# REFORGE

Renews old C code, then tests that the new code behaves the same.

It has two ways in and one tester behind both:

- **C to Rust.** You have the C source. REFORGE writes Rust that is safe wherever it can be.
- **Exe to C.** The source is lost and only an exe is left. REFORGE reads small functions back out of the machine code as readable C. That C can then go on to Rust.

![The report page](assets/report.png)

## What it does with each function

It runs the old and the new version on thousands of inputs and gives one of three answers:

| Answer | Meaning |
|---|---|
| Matches on the tested inputs | Both gave the same result, and left memory the same, on every input that was tried |
| Differs | One input gives two different answers. The smallest one it can find is shown |
| Could not be checked | The code is outside what REFORGE supports, or nothing could be compared. The reason is shown |

**A match is a test result, not a proof.** Inputs nobody tried may still differ.

Many old programs contain inputs for which C has no defined answer, such as reading past the end of a buffer. REFORGE finds these, sets them aside, names the mistake, and shows what the Rust does instead.

## Results

Measured on 22 December 2026 with clang 19.1.5 and Rust 1.98.1 on Windows 11. The command for each number is in [docs/PROGRESS.md](docs/PROGRESS.md).

| | Functions | Match on the tested inputs | Differ | Could not be checked |
|---|---|---|---|---|
| C to Rust, our eight sample files | 74 | 66 | 0 | 8 |
| C to Rust, a small program of ours in three files | 9 | 9 | 0 | 0 |
| C to Rust, [BLAKE3](https://github.com/BLAKE3-team/BLAKE3) as one program | 53 | 51 | 0 | 2 |
| C to Rust, random programs | 2,400 | 2,400 | 0 | 0 |
| Exe to C, our two sample exes | 27 | 27 | 0 | 0 |
| Exe to C, random programs at three compiler settings | 16,573 | 16,331 | 0 | 242 |

- **BLAKE3** is a well-known hash function. Its C is unchanged, except that a small file of ours always picks the portable code, where the original asks the processor what it can do. The whole hash works in Rust: it gives the published hashes for an empty input and for `abc`, and the same hash as the C for 102,400 bytes. The two unchecked functions take an array of pointers, which the tester cannot make, but they run inside the others.
- **Unsafe Rust:** 34 of the 132 sample functions that were translated still use `unsafe` (628 of 1,801 lines). BLAKE3 has 17 of them.
- **The 8 unchecked samples:** 4 are refused, 3 have memory mistakes that the Rust compiler itself rejects, and 1 is translated but keeps a hidden value the tester cannot reach.
- **The 242 unchecked random exe functions:** 48 are refused with a reason. The other 194 have no input with a defined answer.
- The random programs use only C that REFORGE supports, so they test whether its translations are right. They don't show how much real C it can handle. The next table does.

**How much real C can it translate?** We gave it three openly licensed C projects and counted. This only counts translations. These functions were not tested, apart from the BLAKE3 code above. The files of BLAKE3 and of Lua were each read together, as one program.

| Project | Functions | To safe Rust | To unsafe Rust | Refused |
|---|---|---|---|---|
| stb, ten of its headers | 486 | 105 | 164 | 217 |
| BLAKE3 1.8.7, three files | 56 | 26 | 6 | 24 |
| Lua 5.4.9, 32 files | 1,060 | 49 | 133 | 878 |

That is 483 of 1,602, or 30%. The most common reason, for 593 of the 1,119 refused, is a call to another function that was refused. In BLAKE3 one such function, which asks the processor what it can do, holds back almost all the rest. With our small file in its place, nothing is refused.

**Does the tester notice mistakes?** We planted small ones in correct code and ran it again:

| | Planted | Caught | Survived |
|---|---|---|---|
| Wrong Rust | 1,534 | 1,300 | 234 |
| Wrong recovered C | 445 | 413 | 32 |

The 266 survivors were read one by one. **Two are real mistakes that the tester missed.** Both are in BLAKE3, and each shows only at an exact input length. The other 264 give no different answer on an input the test may use. An example is `>` in place of `>=` when finding a maximum. [docs/DESIGN.md](docs/DESIGN.md#the-survivors) explains them.

## Try it

You need Windows, [Rust](https://rustup.rs) and clang. Clang comes with Visual Studio 2022: choose *C++ Clang tools for Windows* in its installer.

1. Build it:

   ```powershell
   cargo build --release
   ```

2. Make the first sample exe:

   ```powershell
   .\target\release\reforge build samples/lost.c -o out/lost.exe
   ```

3. Make the second one:

   ```powershell
   .\target\release\reforge build samples/deeper.c -o out/deeper.exe
   ```

4. Check everything and write the report. This takes about 25 seconds:

   ```powershell
   .\target\release\reforge report samples/numbers.c samples/text.c samples/buffers.c samples/records.c samples/decimals.c samples/linked.c samples/mistakes.c samples/hard.c samples/shop samples/blake3 out/lost.exe out/deeper.exe
   ```

5. Open `out/report.html`.

Other commands:

| Command | What it does |
|---|---|
| `reforge translate FILE.c` | Prints the Rust, without testing it |
| `reforge check FILE.c` | Translates and tests |
| `reforge check FILE.c --rust MINE.rs` | Tests Rust you wrote yourself against the C |
| `reforge check FOLDER` | Reads every `.c` file in the folder as one program, and tests it |
| `reforge check --together A.c B.c` | The same, for the files you name |
| `reforge survey FILE.c` | Counts what it can translate, and what stops the rest |
| `reforge recover FILE.exe` | Recovers C from an exe and tests it |
| `reforge plant FILE` | Plants mistakes and counts how many the tester finds |
| `reforge fuzz N` | Writes N random C functions and checks them. Add `--exe O1` to go through an exe |

`-I FOLDER` and `-D NAME=VALUE` work as they do for a C compiler.

## Example

```c
uint32_t crc32(const uint8_t *data, size_t n)   /* old */
```
```rust
pub fn crc32(data: &[u8], n: usize) -> u32                // new
```

C does not say how long a buffer is, so you can write it in a comment above the function. The test uses it to make sensible inputs:

```c
/* reforge: a[n] s:str x:0..100 */
```

If you don't want to touch the C, put the same notes in a file next to it, as in `samples/blake3/blake3.about`.

And from machine code, with the compiler's trick for dividing by 10 undone:

![Machine code on the left, recovered C on the right](assets/recovered.png)

## What it supports

**C to Rust**

- One file, or all the files of a program together
- Whole numbers of every size, and decimals (`float`, `double`)
- `if`, `for`, `while`, `do`, and `switch`, also when a case falls into the next one
- Arrays, structs, strings, and pointers used as buffers, references or cursors
- Linked lists, trees, unions, and memory read as another type. These use `unsafe`
- Global variables, returned pointers, `malloc`, `calloc`, `realloc` and `free`
- Some library calls: `strlen`, `strcmp`, `memset`, `memcpy`, `memmove`, `memcmp`, `abs`, `sqrt`, `floor` and a few like them

Refused with a message: `goto`, calls through pointers, bit-fields, `volatile`, a variable number of arguments, `printf` and other outside calls, `sin` and other functions whose last digit depends on the library, and anything else not on the list.

**Exe to C**

- 64-bit Windows functions, with any number of whole-number or pointer arguments
- Calls between functions, and recursion
- Variables and arrays on the stack
- Tables stored in the exe, and `switch` jump tables
- 16-byte registers, when they hold whole numbers
- Division by a constant, turned back from the compiler's multiplication into `/` and `%`

Refused with a message: decimals, global variables that change, calls into Windows or through pointers, and arrays of pointers. A jump that fits no loop or `if` becomes a `goto`, so that function can't go on to Rust.

## Limits

- It is young. On real C it still refuses most functions.
- Files that are read together become one Rust file. If two of them use one private name for different things, the second gets its file's name added, such as `count_stock`.
- The exe half has been tried only on exes we built ourselves with clang. Exes from other compilers are untested.
- Windows only for now.
- Names and comments are not in an exe. They are gone for good, so recovered functions get names such as `f_1110`.
- For a recovered function, the lengths of buffers and tables are guesses. You can correct buffer lengths with `--about`.
- A function that takes too long on large numbers is tested with whole numbers up to 24 only. The report says so.
- Inputs are tried for at most 1.5 seconds per function by default.

## Use it on your own code

Use REFORGE only on software you wrote or have permission to work on. It has nothing for removing copy protection, and none will be added.

## How it works

[docs/DESIGN.md](docs/DESIGN.md) explains the parts, and [docs/DECISIONS.md](docs/DECISIONS.md) compares it with existing work such as c2rust and Ghidra.

## License

MIT, see [LICENSE](LICENSE). The files in `samples/blake3` come from the BLAKE3 project under CC0, see [their README](samples/blake3/README.md). The fonts in `assets/fonts` are under the SIL Open Font License, see [assets/fonts/OFL.txt](assets/fonts/OFL.txt).
