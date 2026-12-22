/* Makes an exe of BLAKE3's portable code, to be recovered without its source. This file is ours. */
#include "blake3/blake3_portable.c"

void *volatile keep[] = {
    (void *)blake3_compress_in_place_portable,
    (void *)blake3_compress_xof_portable,
    (void *)blake3_hash_many_portable,
};

/* There is no C library in this exe. */
__attribute__((optnone, noinline)) void *memcpy(void *to, const void *from, size_t n)
{
    for (size_t i = 0; i < n; i++)
        ((char *)to)[i] = ((const char *)from)[i];
    return to;
}

int start(void)
{
    return keep[0] != 0;
}
