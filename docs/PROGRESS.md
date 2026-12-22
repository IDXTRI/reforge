# Progress

## Version 0.1, 22 December 2026

Done:

- [x] Looked at existing work ([DECISIONS.md](DECISIONS.md))
- [x] The tester, checked with planted mistakes
- [x] C to Rust for a listed part of C
- [x] Our own sample programs, with classic memory mistakes
- [x] Exe to C for simple functions
- [x] Report page, tests, documents

Second round, the same day:

- [x] Counted refusals in real C and added what was missing most: linked structs, globals, decimals, unions, `switch` cases that fall through
- [x] BLAKE3's portable C as a sample, unchanged
- [x] Exe to C: calls, recursion, the stack, tables, 16-byte registers
- [x] A new look for the report

Third round, the same day:

- [x] Several C files read, built and tested as one program
- [x] All of BLAKE3's portable C, checked against its published hashes
- [x] Functions that return a whole struct are tested too
- [x] Notes can ask for longer inputs, such as `n:0..5000`, and can give a `void *` a length

## Where the numbers come from

Run from the project folder after `cargo build --release`, `reforge build samples/lost.c -o out/lost.exe` and `reforge build samples/deeper.c -o out/deeper.exe`.

| Number | Command |
|---|---|
| 136 and 27 sample functions, `unsafe` counts | `reforge report` with the files, folders and exes shown in the README. For one program, name only its folder |
| BLAKE3's published hashes | The test `a_whole_program_matches` |
| 2,400 random C functions | `reforge fuzz 200 --seed S`, S from 1 to 12 |
| 16,573 random exe functions | `reforge fuzz 200 --cases 3000 --exe L --seed S`, L is O1, O2 and Os, S is 1 to 4, 21 to 26 and 31 to 50 |
| 1,534 planted, Rust | `reforge plant` on numbers (94, 88 caught), text (124, 118), buffers (179, 162), records (87, 72), decimals (44, 39), linked (88, 79), hard (90, 77), the folder `samples/shop` (85, 69) and the folder `samples/blake3` (743, 596; this one takes a few minutes) |
| 445 planted, recovered C | `reforge plant` on `out/lost.exe` (207, 190) and `out/deeper.exe` (238, 223) |
| 1,602 real functions | `reforge survey` on ten stb headers, each in a `.c` file that switches on its code (c_lexer, divide, dxt, easy_font, hexwave, image, image_write, perlin, rect_pack, truetype); with `--together` on `blake3.c`, `blake3_portable.c` and `blake3_dispatch.c`; and on the folder of Lua. File by file, 157 of Lua's 1,060 functions were translated. Together it is 182 |

Random exe functions, by compiler setting:

| Setting | Functions left in the exe | Recovered and match | Differ | Refused | No defined input |
|---|---|---|---|---|---|
| `-O1` | 5,525 | 5,455 | 0 | 10 | 60 |
| `-O2` | 5,524 | 5,435 | 0 | 18 | 71 |
| `-Os` | 5,524 | 5,441 | 0 | 20 | 63 |

These are the same 30 programs at three settings. Each has 200 functions. The compiler leaves some of them out, so fewer are in the exe.

Earlier runs of some of these seeds did show differences. They were mistakes in REFORGE, which were fixed. Then everything was run again, together with seeds it had not seen. The last ten, 41 to 50, were new and found nothing.

The number of inputs compared can change a little between runs, because there is a time limit.

Tests: `cargo test --release` runs 27 tests. They passed in 17 seconds.

## What does not work yet

- Calls through pointers, `goto`, bit-fields, a variable number of arguments
- Decimals, changing global variables and arrays of pointers in an exe. Of the four functions in the exe made from `samples/blake3_exe.c`, two match and two are refused for such reasons
- Linux and macOS

## Ideas for later

1. Make the tester find the two planted mistakes it missed, by trying round lengths together with a fresh state.
2. `volatile` data and pointers kept in structs. Most of Lua waits behind functions that use them.
3. Test some of the translated stb functions, not only count them.
4. Try exes from other compilers, such as MSVC and GCC.
5. Decimals in the exe half.
