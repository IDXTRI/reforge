/* This file is ours: the whole of BLAKE3 in one call, so that the tester sees it all at work. */
#include "blake3.h"

/* reforge: input[n] n:0..5000 */
void whole_hash(const uint8_t *input, size_t n, uint8_t out[BLAKE3_OUT_LEN])
{
    blake3_hasher h;
    blake3_hasher_init(&h);
    blake3_hasher_update(&h, input, n);
    blake3_hasher_finalize(&h, out, BLAKE3_OUT_LEN);
}
