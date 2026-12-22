/* Whole-number helpers, written the way C code from the 1990s was. */
#include <stdint.h>

/* reforge: b:0..64 */
uint32_t power(uint32_t a, uint32_t b)
{
    uint32_t r = 1;
    while (b > 0) {
        if (b & 1)
            r *= a;
        a *= a;
        b >>= 1;
    }
    return r;
}

int gcd(int a, int b)
{
    int t;
    while (b != 0) {
        t = a % b;
        a = b;
        b = t;
    }
    return a < 0 ? -a : a;
}

int count_bits(uint32_t x)
{
    int n = 0;
    while (x) {
        x &= x - 1;
        n++;
    }
    return n;
}

/* A signed char widens with its sign: easy to get wrong by hand. */
int widen(char c)
{
    return c * 2;
}

unsigned char add_saturated(unsigned char a, unsigned char b)
{
    unsigned char s = a + b;
    if (s < a)
        s = 255;
    return s;
}

uint16_t swap16(uint16_t v)
{
    return (uint16_t)((v << 8) | (v >> 8));
}

int is_leap(int year)
{
    return (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
}

/* reforge: month:0..13 */
int days_in_month(int month, int year)
{
    switch (month) {
    case 2:
        return is_leap(year) ? 29 : 28;
    case 4:
    case 6:
    case 9:
    case 11:
        return 30;
    default:
        return 31;
    }
}

/* reforge: n:0..200 */
int collatz_steps(int n)
{
    int steps = 0;
    if (n < 1)
        return -1;
    do {
        if (n % 2 == 0)
            n /= 2;
        else
            n = 3 * n + 1;
        steps++;
    } while (n > 1);
    return steps;
}

/* Middle of two numbers. The famous bug: a + b can overflow. */
int middle(int a, int b)
{
    return (a + b) / 2;
}
