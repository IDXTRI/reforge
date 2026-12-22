/* Arrays with a length next to them. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* reforge: a[n] */
long long total(const int *a, size_t n)
{
    long long sum = 0;
    size_t i;
    for (i = 0; i < n; i++)
        sum += a[i];
    return sum;
}

/* reforge: a[n] */
int find_max(const int *a, int n)
{
    int i, best;
    if (n <= 0)
        return 0;
    best = a[0];
    for (i = 1; i < n; i++)
        if (a[i] > best)
            best = a[i];
    return best;
}

/* reforge: a[n] */
void reverse(int *a, int n)
{
    int i;
    for (i = 0; i < n / 2; i++) {
        int t = a[i];
        a[i] = a[n - 1 - i];
        a[n - 1 - i] = t;
    }
}

static void swap(int *x, int *y)
{
    int t = *x;
    *x = *y;
    *y = t;
}

/* reforge: a[n] */
void bubble_sort(int *a, int n)
{
    int i, j;
    for (i = 0; i < n - 1; i++)
        for (j = 0; j < n - 1 - i; j++)
            if (a[j] > a[j + 1])
                swap(&a[j], &a[j + 1]);
}

/* reforge: a[n] */
int binary_search(const int *a, int n, int wanted)
{
    int low = 0, high = n - 1;
    while (low <= high) {
        int mid = low + (high - low) / 2;
        if (a[mid] == wanted)
            return mid;
        if (a[mid] < wanted)
            low = mid + 1;
        else
            high = mid - 1;
    }
    return -1;
}

/* reforge: data[n] */
uint32_t crc32(const uint8_t *data, size_t n)
{
    uint32_t crc = 0xFFFFFFFFu;
    int k;
    while (n--) {
        crc ^= *data++;
        for (k = 0; k < 8; k++)
            crc = (crc >> 1) ^ (0xEDB88320u & (0u - (crc & 1)));
    }
    return ~crc;
}

/* reforge: data[n] */
uint32_t adler32(const uint8_t *data, size_t n)
{
    uint32_t a = 1, b = 0;
    const uint8_t *end = data + n;
    for (; data < end; data++) {
        a = (a + *data) % 65521;
        b = (b + a) % 65521;
    }
    return (b << 16) | a;
}

/* Run-length packing: pairs of (count, byte).
   reforge: in[n] out[n*2] */
size_t rle_pack(const uint8_t *in, size_t n, uint8_t *out)
{
    size_t i = 0, o = 0;
    while (i < n) {
        uint8_t b = in[i];
        uint8_t run = 1;
        while (i + run < n && in[i + run] == b && run < 255)
            run++;
        out[o++] = run;
        out[o++] = b;
        i += run;
    }
    return o;
}

/* How often each byte appears.
   reforge: data[n] counts[256] */
void histogram(const uint8_t *data, size_t n, unsigned int *counts)
{
    memset(counts, 0, 256 * sizeof(unsigned int));
    while (n--)
        counts[*data++]++;
}

/* reforge: n:0..90 */
unsigned long long fibonacci(int n)
{
    unsigned long long f[2] = {0, 1};
    int i;
    for (i = 2; i <= n; i++)
        f[i % 2] = f[0] + f[1];
    return f[n % 2];
}
