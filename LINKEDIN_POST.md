# LinkedIn post (draft, not published)

Old C code still runs everywhere, and rewriting it is risky: how do you know the new version behaves the same?

I built REFORGE to look at that question. It has two ways in:

- C source goes in, Rust comes out, safe wherever possible
- An exe with no source goes in, readable C comes out, for small functions

Behind both is the same tester. It runs the old and the new version on thousands of inputs and shows the smallest one where they differ. If the old C has no defined answer for an input, such as reading past the end of a buffer, it names the mistake instead of raising a false alarm.

What I measured:

- 2,400 random C functions translated to Rust: all of them match on the tested inputs
- 30 random programs compiled to exes at three settings, 16,573 functions: 16,331 recovered and matching, 0 differ, the rest refused or not checkable
- BLAKE3, a real hash library, its portable C read as one program: 51 of 53 functions match, and the whole hash in Rust gives the published results
- 1,979 mistakes planted on purpose to test the tester: 1,713 caught. The other 266 were read one by one. Two are real misses, and the rest change no answer on an input the test may use

It is a test, not a proof. On real C projects it still refuses most functions (it translated 30% of stb, BLAKE3 and Lua), and it says why instead of guessing.

My favourite moment: a planted bug that my own tester missed. It never tried numbers that appear only in the new code. Now it does.

Built with Rust and clang, with Claude Code as my coding partner.

#rust #c #reverseengineering #testing
