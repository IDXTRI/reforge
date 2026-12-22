/*
 * Harder machine code for the exe half: functions that call each other and themselves,
 * more than four arguments, tables, a struct, 64-bit division, a switch and a buffer
 * on the stack. Built with `reforge build samples/deeper.c -o out/deeper.exe`.
 */
#include <stdint.h>

#define KEEP __attribute__((noinline))

struct item {
    uint16_t id;
    uint8_t kind;
    uint8_t flags;
    uint32_t count;
};

KEEP uint32_t square(uint32_t x)
{
    return x * x + 1;
}

KEEP uint32_t twice(uint32_t x)
{
    return square(x) ^ square(x + 3);
}

KEEP int fib(int n)
{
    return n < 2 ? n : fib(n - 1) + fib(n - 2);
}

KEEP uint32_t blend(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t e, uint32_t f)
{
    return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f;
}

KEEP uint32_t blend_two(uint32_t a, uint32_t b)
{
    return blend(a, b, a ^ b, 7, b + 1, a * 3);
}

KEEP uint64_t share(uint64_t a, uint64_t b)
{
    return b ? a / b + a % b : 0;
}

KEEP uint64_t tenth(uint64_t x)
{
    return x / 10;
}

KEEP int days_in(int month, int leap)
{
    static const int days[] = {31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31};
    if (month < 1 || month > 12)
        return -1;
    return days[month - 1] + (leap && month == 2);
}

KEEP uint32_t crc(const uint8_t *data, uint32_t n)
{
    static const uint32_t table[16] = {
        0x00000000, 0x1db71064, 0x3b6e20c8, 0x26d930ac, 0x76dc4190, 0x6b6b51f4, 0x4db26158, 0x5005713c,
        0xedb88320, 0xf00f9344, 0xd6d6a3e8, 0xcb61b38c, 0x9b64c2b0, 0x86d3d2d4, 0xa00ae278, 0xbdbdf21c,
    };
    uint32_t c = ~0u;
    for (uint32_t i = 0; i < n; i++) {
        c ^= data[i];
        c = c >> 4 ^ table[c & 15];
        c = c >> 4 ^ table[c & 15];
    }
    return ~c;
}

KEEP void restock(struct item *p, uint32_t by)
{
    if (p->kind == 3) {
        p->count += by;
        p->flags |= 1;
    }
    p->id++;
}

KEEP void restock_twice(struct item *p, uint32_t by)
{
    restock(p, by);
    if (by > 3)
        restock(p, 1);
}

KEEP uint32_t reply(uint32_t code, uint32_t x)
{
    switch (code) {
    case 0: return x + 1;
    case 1: return x * 3;
    case 2: x ^= 0x55; /* and on */
    case 3: return x - 9;
    case 5: return x / 7;
    case 6: return x << 4;
    case 7: return ~x;
    default: return 404;
    }
}

KEEP uint32_t dice(uint32_t seed)
{
    uint32_t face[8];
    for (uint32_t i = 0; i < 8; i++)
        face[i] = i * i;
    for (uint32_t i = 7; i > 0; i--) {
        uint32_t j = (seed >> i) & 7, t = face[i];
        face[i] = face[j];
        face[j] = t;
    }
    return face[seed & 7] * 8 + face[0];
}

int start(void)
{
    struct item it = {1, 3, 0, 5};
    static const uint8_t bytes[4] = {1, 2, 3, 4};
    restock_twice(&it, 5);
    uint32_t r = twice(3) + (uint32_t)fib(6) + blend_two(1, 2) + (uint32_t)days_in(3, 0) + crc(bytes, 4);
    r += (uint32_t)share(100, 7) + (uint32_t)tenth(r) + it.count + reply(r & 7, r) + dice(r);
    return (int)r;
}
