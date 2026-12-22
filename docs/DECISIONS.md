# Decisions

## Existing work, and what is different here

Looked at on 22 December 2026. Figures are the projects' own, from their pages or papers.

| Project | What it does | How it checks |
|---|---|---|
| [c2rust](https://github.com/immunant/c2rust) | Translates C99 to Rust. Its README says the output is "unsafe and unidiomatic"; safe code needs later steps | Optional cross-checks between the two programs |
| [R2C2](https://arxiv.org/abs/2611.18036) | Checks C to Rust translations | Real proofs: 486 of 519 programs proved, 3 wrong translations found |
| [Fluorine](https://arxiv.org/abs/2405.11514) | Translation by language models | Random inputs in both languages; the best model passed 47.3% of its benchmarks |
| [RustAssure](https://arxiv.org/abs/2510.07604) | Translation by language models | Symbolic execution |
| [Ghidra](https://github.com/NationalSecurityAgency/ghidra) | Turns machine code into readable pseudocode, for many processors | No behaviour test of its own that we found |
| [LLM4Decompile](https://github.com/albertan017/LLM4Decompile) | Language models that turn machine code into C | Runs the result; its best listed model reaches 64.9% |

These are far larger in what they accept. c2rust handles real C99 programs, and Ghidra handles whole executables. REFORGE handles a part of C and small functions.

What we do differently:

- **One tester for both directions**, so exe to C to Rust is checked at each step.
- **Undefined inputs are set aside and named.** They don't become false alarms, and the report shows them as mistakes in the old code.
- **The tester is tested**, with planted mistakes, and the survivors are listed.
- **A refusal instead of a guess**, with the reason and the line.
- **No language model.** The same input always gives the same translation.

R2C2 gives stronger answers than we do: it proves, we test.

## Choices

| Choice | Why |
|---|---|
| Use clang to read C | Types and hidden conversions come from a real compiler. Writing our own parser would add mistakes |
| Allow a list, refuse the rest | A list of forbidden things always misses one |
| Refuse one function, not the whole file | The rest of the file is still useful |
| Keep `unsafe` as a visible second choice | Honest, and it can be counted. The alternative is refusing pointer-heavy code |
| A `switch` case that falls into the next one becomes named blocks, one inside the other | Rust's `match` has no equivalent, and copying code is easy to get wrong. We refused it at first, but real code uses it too often |
| Several files are read through one generated file that includes them all | clang then checks that they fit together, and calls between them work like calls inside one file |
| Two files that both define one public function are an error | A linker would not accept them as one program either. Only private names are changed |
| Copies with changed names, never the files themselves | The old code stays as it was, and the report shows it as written |
| A size in brackets, such as `out[64]`, is not believed when a number from the caller decides how far the function reaches | C ignores that size, and `blake3_xof_many` in BLAKE3 writes past it on purpose. The tester found this |
| Lengths in a comment, or in an `.about` file | A comment stays with the code. The file is for C that should not be edited, such as BLAKE3 |
| Function pointers may be passed on, never called | We would have to guess what is at the other end |
| Stop at 1.5 seconds per function | Enough for 20,000 inputs on most functions, and the whole sample set takes about 20 seconds |
| Try again with small numbers when a function takes too long | A recursive function can run for hours on a large number. The report says it was done |
| `goto` in recovered C as the last choice | Correct and a little ugly is better than nothing |
| `iced-x86` for decoding | A well-known MIT decoder. Decoding x86 by hand is a project of its own |
| Our own reader for the exe format | Only sections and the entry point are needed |
| Choose what to add by counting refusals in stb, BLAKE3 and Lua | Real code shows what is missing better than guessing does |
| Load the exe without starting it | Its functions can be called without running the program |
| Recovered names are `f_` and the address | An invented name would look like knowledge |
| One HTML file for the report | Opens anywhere, needs no server, sends nothing |
| A weld as the look of the report | It fits the name. It cools into a full bead when old and new match, stays as a few spots when nobody could check, and is a hot crack when they differ |
| Three crates only: `serde`, `serde_json`, `iced-x86` | Less to trust and less to build |
