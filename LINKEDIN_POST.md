# LinkedIn post (draft, not published)

Old C code still runs everywhere, and rewriting it is risky: how do you know the new version behaves the same?

I built Tajdid (Arabic for "renewal") to look at that question. It has two ways in:

- C source goes in, Rust comes out, safe wherever possible
- An exe with no source goes in, readable C comes out, for simple functions

Behind both is the same tester. It runs the old and the new version on thousands of inputs and shows the smallest one where they differ. If the old C has no defined answer for an input, such as reading past the end of a buffer, it names the mistake instead of raising a false alarm.

What I measured, on programs written for this project:

- 2,000 random C functions translated to Rust: 1,999 match on the tested inputs, 0 differ, 1 could not be checked
- 1,112 random functions compiled to an exe: 829 recovered and matching, 0 differ, the rest refused or not checkable
- 611 mistakes planted on purpose to test the tester: 559 caught. I went through the other 52 by hand, and none changes an answer on an input the test can make

It is a test, not a proof. It supports a small part of C, and refuses the rest with a reason instead of guessing.

My favourite moment: a planted bug that my own tester missed. It never tried numbers that appear only in the new code. Now it does.

Built with Rust and clang, with Claude Code as my coding partner.

#rust #c #reverseengineering #testing
