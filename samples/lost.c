/* The source we pretend to have lost. `reforge build` compiles it to an exe without
   symbols; the recovery only ever sees the exe. */
#include <stdint.h>

#define KEEP __attribute__((noinline))

KEEP uint32_t checksum(const uint8_t *data, uint32_t n)
{
    uint32_t sum = 0;
    for (uint32_t i = 0; i < n; i++)
        sum = sum * 31 + data[i];
    return sum;
}

KEEP int clamp(int x, int low, int high)
{
    if (x < low)
        return low;
    if (x > high)
        return high;
    return x;
}

KEEP uint32_t gcd(uint32_t a, uint32_t b)
{
    while (b) {
        uint32_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

KEEP int largest(const int *a, int n)
{
    int best = a[0];
    for (int i = 1; i < n; i++)
        if (a[i] > best)
            best = a[i];
    return best;
}

KEEP uint64_t text_length(const char *s)
{
    const char *p = s;
    while (*p)
        p++;
    return p - s;
}

KEEP int count_char(const char *s, char c)
{
    int n = 0;
    for (; *s; s++)
        if (*s == c)
            n++;
    return n;
}

KEEP void upper(char *s)
{
    for (; *s; s++)
        if (*s >= 'a' && *s <= 'z')
            *s -= 32;
}

KEEP uint32_t digits(uint32_t x)
{
    uint32_t n = 1;
    while (x >= 10) {
        x /= 10;
        n++;
    }
    return n;
}

KEEP uint32_t mix(uint32_t h)
{
    h ^= h >> 16;
    h *= 0x85ebca6b;
    h ^= h >> 13;
    h *= 0xc2b2ae35;
    h ^= h >> 16;
    return h;
}

KEEP void add_to_all(int *a, int n, int by)
{
    for (int i = 0; i < n; i++)
        a[i] += by;
}

KEEP int is_power_of_two(uint32_t x)
{
    return x != 0 && (x & (x - 1)) == 0;
}

KEEP int weekday(int day, int month, int year)
{
    static const char shift[] = {0, 3, 2, 5, 0, 3, 5, 1, 4, 6, 2, 4};
    if (month < 3)
        year--;
    return (year + year / 4 - year / 100 + year / 400 + shift[month - 1] + day) % 7;
}

/* Keeps every function in the exe. There is no C library, so this is the whole program. */
int start(void)
{
    char text[] = "reforge";
    int a[4] = {3, 1, 4, 1};
    uint32_t r = checksum((const uint8_t *)text, 7);
    upper(text);
    add_to_all(a, 4, 2);
    r ^= (uint32_t)clamp((int)r, 1, 100) + gcd(r, 48) + (uint32_t)largest(a, 4) + (uint32_t)text_length(text);
    r += (uint32_t)count_char(text, 'R') + digits(r) + mix(r) + (uint32_t)is_power_of_two(r);
    return (int)(r + (uint32_t)weekday(22, 12, 2026));
}
