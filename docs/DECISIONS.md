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

These are far larger in what they accept. c2rust handles real C99 programs, and Ghidra handles whole executables. REFORGE handles a small part of C and simple functions.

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
| Refuse `switch` cases that fall through | Rust's `match` has no equivalent, and copying code is easy to get wrong |
| Lengths in a comment | It stays with the code, and the C compiler ignores it |
| Stop at 1.5 seconds per function | Enough for 20,000 inputs on most functions, and the whole sample set takes about 10 seconds |
| `iced-x86` for decoding | A well-known MIT decoder. Decoding x86 by hand is a project of its own |
| Our own reader for the exe format | Only sections and the entry point are needed |
| Load the exe without starting it | Its functions can be called without running the program |
| Recovered names are `f_` and the address | An invented name would look like knowledge |
| One HTML file for the report | Opens anywhere, needs no server, sends nothing |
| Stitching as the look of the report | Mending is what the tool does. The seam shows the result at a glance |
| Three crates only: `serde`, `serde_json`, `iced-x86` | Less to trust and less to build |
