/* Classic memory mistakes, on purpose. Do not copy this code. */
#include <stdlib.h>
#include <string.h>

/* Off by one: `<=` reads one element too many.
   reforge: a[n] */
int sum_off_by_one(const int *a, int n)
{
    int i, sum = 0;
    for (i = 0; i <= n; i++)
        sum += a[i];
    return sum;
}

/* No room check: a long name runs over the end of `buf`.
   reforge: name:str */
int greet_length(const char *name)
{
    char buf[8];
    int i = 0;
    while (name[i]) {
        buf[i] = name[i];
        i++;
    }
    buf[i] = '\0';
    return i;
}

/* Reads memory after giving it back. */
int use_after_free(int x)
{
    int *p = malloc(4 * sizeof(int));
    if (!p)
        return -1;
    p[0] = x;
    free(p);
    return p[0];
}

/* Gives the same memory back twice when `x` is negative. */
int double_free(int x)
{
    int *p = malloc(sizeof(int));
    int r;
    if (p == NULL)
        return -1;
    *p = x;
    r = *p / 2;
    if (x < 0)
        free(p);
    free(p);
    return r;
}

/* Forgets to free on the early way out.
   reforge: a[n] */
int leaky_max(const int *a, int n)
{
    int i, best;
    int *copy;
    if (n <= 0)
        return 0;
    copy = malloc(n * sizeof(int));
    if (copy == NULL)
        return 0;
    memcpy(copy, a, n * sizeof(int));
    if (n == 1)
        return copy[0];
    best = copy[0];
    for (i = 1; i < n; i++)
        if (copy[i] > best)
            best = copy[i];
    free(copy);
    return best;
}

/* `best` is never set when every number is negative.
   reforge: a[n] */
int uninitialised_best(const int *a, int n)
{
    int i, best;
    for (i = 0; i < n; i++)
        if (a[i] >= 0)
            best = a[i];
    return best;
}

/* Forgets that `key` may be missing: then it reads a[-1].
   reforge: a[n] */
int value_before(const int *a, int n, int key)
{
    int i = n - 1;
    while (i >= 0 && a[i] != key)
        i--;
    return a[i - 1];
}

/* Trusts a length that came from outside.
   reforge: packet[8] len:0..255 */
int heartbeat(const unsigned char *packet, unsigned char len)
{
    int i, check = 0;
    for (i = 0; i < len; i++)
        check ^= packet[i];
    return check;
}

/* The size of the whole thing overflows before it is used. */
int area(int width, int height)
{
    return width * height;
}
