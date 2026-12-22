# Progress

## Version 0.1, 22 December 2026

Done:

- [x] Looked at existing work ([DECISIONS.md](DECISIONS.md))
- [x] The tester, checked with planted mistakes
- [x] C to Rust for a listed part of C
- [x] Our own sample programs, with classic memory mistakes
- [x] Exe to C for simple functions
- [x] Report page, tests, documents

## Where the numbers come from

Run from the project folder after `cargo build --release` and `reforge build samples/lost.c -o out/lost.exe`.

| Number | Command |
|---|---|
| 54 and 13 sample functions, `unsafe` counts | `reforge report samples/numbers.c samples/text.c samples/buffers.c samples/records.c samples/mistakes.c samples/hard.c out/lost.exe` |
| 2,000 random C functions | `reforge fuzz 200 --cases 3000 --seed S`, S from 1 to 10 |
| 1,112 random exe functions | `reforge fuzz 200 --cases 3000 --exe O1 --seed S`, S from 1 to 4; `--exe O2 --seed 5`; `--exe Os --seed 6` |
| 484 planted, Rust | `reforge plant samples/F.c` for numbers (94, 88 caught), text (124, 118), buffers (179, 162), records (87, 72) |
| 127 planted, recovered C | `reforge plant out/lost.exe` |

Random exe functions, by compiler setting:

| Setting | Functions left in the exe | Recovered and match | Differ | Refused | No defined input |
|---|---|---|---|---|---|
| `-O1` | 740 | 570 | 0 | 168 | 2 |
| `-O2` | 188 | 128 | 0 | 59 | 1 |
| `-Os` | 184 | 131 | 0 | 52 | 1 |

Each run writes 200 functions. The compiler leaves some of them out, so fewer are in the exe.

The number of inputs compared can change a little between runs, because there is a time limit.

Tests: `cargo test --release` runs 13 tests. They passed in 8 seconds.

## What does not work yet

- Linked lists, trees and other pointers inside structs
- Floating point
- Global variables that change
- Exe functions that call others, use the stack, read tables, or hold structs
- Linux and macOS

## Ideas for later

1. Try it on a small, openly licensed C library and count what is refused. This would show best what to add next.
2. Stack variables and calls between functions in the exe half.
3. `switch` fall-through and global variables in the C half.
