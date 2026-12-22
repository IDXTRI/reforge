# BLAKE3, the portable C

`blake3.c`, `blake3_portable.c`, `blake3_impl.h` and `blake3.h` are copied unchanged from version 1.8.7 of the official
[BLAKE3](https://github.com/BLAKE3-team/BLAKE3) source, by Jack O'Connor and Samuel Neves. They are under
CC0 1.0 (see `LICENSE_CC0`), Apache 2.0, or Apache 2.0 with LLVM exceptions; here the first one applies.

These files are ours:

- `plain_dispatch.c` stands in for BLAKE3's `blake3_dispatch.c`, which asks the processor what it can do. Ours always picks the portable C.
- `whole_hash.c` makes one hash in one call.
- The `.about` files tell the tester which inputs make sense, so the C needs no edits.
