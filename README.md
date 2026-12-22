# Tajdid

Renews old C code, then tests that the new code behaves the same.

*Tajdid* (تجديد) is Arabic for renewal. The tool has two ways in and one tester behind both:

- **C to Rust.** You have the C source. Tajdid writes Rust that is safe wherever it can be.
- **Exe to C.** The source is lost and only an exe is left. Tajdid reads simple functions back out of the machine code as readable C. That C can then go on to Rust.

![The report page](assets/report.png)

## What it does with each function

It runs the old and the new version on thousands of inputs and gives one of three answers:

| Answer | Meaning |
|---|---|
| Matches on the tested inputs | Both gave the same result, and left memory the same, on every input that was tried |
| Differs | One input gives two different answers. The smallest one it can find is shown |
| Could not be checked | The code is outside what Tajdid supports, or nothing could be compared. The reason is shown |

**A match is a test result, not a proof.** Inputs nobody tried may still differ.

Many old programs contain inputs for which C has no defined answer, such as reading past the end of a buffer. Tajdid finds these, sets them aside, names the mistake, and shows what the Rust does instead.

## Results

Measured on 22 December 2026 with clang 19.1.5 and Rust 1.98.1 on Windows 11. The programs are our own, written for this project. The command for each number is in [docs/PROGRESS.md](docs/PROGRESS.md).

| | Functions | Match on the tested inputs | Differ | Could not be checked |
|---|---|---|---|---|
| C to Rust, our six sample files | 54 | 44 | 0 | 10 |
| C to Rust, random programs | 2,000 | 1,999 | 0 | 1 |
| Exe to C, our sample exe | 13 | 11 | 0 | 2 |
| Exe to C, random programs | 1,112 | 829 | 0 | 283 |

- **Unsafe Rust:** 3 of the 47 sample functions that were translated still use `unsafe` (48 of 502 lines).
- **The 10 unchecked samples:** 7 are refused on purpose (`samples/hard.c`), and 3 have memory mistakes that the Rust compiler itself rejects.
- **The 283 unchecked random exe functions:** 279 are refused with a reason. The other 4 have no input with a defined answer.
- The random programs use only C that Tajdid supports, so they test whether its translations are right. They don't show how much real-world C it can handle.

**Does the tester notice mistakes?** We planted small ones in correct code and ran it again:

| | Planted | Caught | Survived |
|---|---|---|---|
| Wrong Rust | 484 | 440 | 44 |
| Wrong recovered C | 127 | 119 | 8 |

We read all 52 survivors one by one. None gives a different answer on an input the test can make. An example is `>` in place of `>=` when finding a maximum. [docs/DESIGN.md](docs/DESIGN.md#the-survivors) lists them.

## Try it

You need Windows, [Rust](https://rustup.rs) and clang. Clang comes with Visual Studio 2022: choose *C++ Clang tools for Windows* in its installer.

1. Build it:

   ```powershell
   cargo build --release
   ```

2. Make the sample exe:

   ```powershell
   .\target\release\tajdid build samples/lost.c -o out/lost.exe
   ```

3. Check everything and write the report. This takes about 10 seconds:

   ```powershell
   .\target\release\tajdid report samples/numbers.c samples/text.c samples/buffers.c samples/records.c samples/mistakes.c samples/hard.c out/lost.exe
   ```

4. Open `out/report.html`.

Other commands:

| Command | What it does |
|---|---|
| `tajdid translate FILE.c` | Prints the Rust, without testing it |
| `tajdid check FILE.c` | Translates and tests |
| `tajdid check FILE.c --rust MINE.rs` | Tests Rust you wrote yourself against the C |
| `tajdid recover FILE.exe` | Recovers C from an exe and tests it |
| `tajdid plant FILE` | Plants mistakes and counts how many the tester finds |
| `tajdid fuzz N` | Writes N random C functions and checks them. Add `--exe O1` to go through an exe |

## Example

```c
uint32_t crc32(const uint8_t *data, size_t n)   /* old */
```
```rust
pub fn crc32(data: &[u8], n: usize) -> u32                // new
```

C does not say how long a buffer is, so you can write it in a comment above the function. The test uses it to make sensible inputs:

```c
/* tajdid: a[n] s:str x:0..100 */
```

And from machine code, with the compiler's trick for dividing by 10 undone:

![Machine code on the left, recovered C on the right](assets/recovered.png)

## What it supports

**C to Rust:** whole numbers of every size, `if`, `for`, `while`, `do`, `switch`, arrays, structs, strings, pointers used as buffers, references or cursors, `malloc`, `calloc` and `free` inside one function, and a few library calls (`strlen`, `memset`, `memcpy`, `abs`).

**Refused with a message:** floating point, `goto`, unions, bit-fields, function pointers, pointers inside structs (linked lists, trees), changing global variables, `static` variables inside functions, `volatile`, returning pointers, `printf` and other outside calls, `switch` cases that fall into the next one, and anything else not on the list.

**Exe to C:** 64-bit Windows functions that keep everything in registers and take up to four arguments. Refused: calls to other functions, variables on the stack, floating point and SSE, tables stored in the exe, structs, and jumps that don't fit into loops and ifs.

## Limits

- It is a first version, tried only on small programs we wrote. It has not been run on a real old codebase.
- Windows only for now.
- Names and comments are not in an exe. They are gone for good, so recovered functions get names such as `f_1110`.
- For a recovered function, buffer lengths are guessed from its arguments. You can correct them with `--about`.
- Inputs are tried for at most 1.5 seconds per function by default.

## Use it on your own code

Use Tajdid only on software you wrote or have permission to work on. It has nothing for removing copy protection, and none will be added.

## How it works

[docs/DESIGN.md](docs/DESIGN.md) explains the parts, and [docs/DECISIONS.md](docs/DECISIONS.md) compares it with existing work such as c2rust and Ghidra.

## License

MIT, see [LICENSE](LICENSE). The fonts in `assets/fonts` are under the SIL Open Font License, see [assets/fonts/OFL.txt](assets/fonts/OFL.txt).
