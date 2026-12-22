/* Code that does not fit the safe tier, or does not fit at all. */
#include <math.h>
#include <stdio.h>
#include <stdint.h>

/* Two rows that trade places: each pointer belongs to two buffers.
   reforge: a:str b:str */
int edit_distance(const char *a, const char *b)
{
    int one[33], two[33];
    int *prev = one, *cur = two, *t;
    int i, j, n = 0;
    while (b[n])
        n++;
    if (n > 32)
        return -1;
    for (j = 0; j <= n; j++)
        prev[j] = j;
    for (i = 1; a[i - 1]; i++) {
        cur[0] = i;
        for (j = 1; j <= n; j++) {
            int best = prev[j - 1] + (a[i - 1] != b[j - 1]);
            if (prev[j] + 1 < best)
                best = prev[j] + 1;
            if (cur[j - 1] + 1 < best)
                best = cur[j - 1] + 1;
            cur[j] = best;
        }
        t = prev;
        prev = cur;
        cur = t;
    }
    return prev[n];
}

/* Looks at numbers as plain bytes.
   reforge: words[n] */
uint32_t hash_words(const uint32_t *words, size_t n)
{
    const unsigned char *p = (const unsigned char *)words;
    uint32_t h = 2166136261u;
    size_t i;
    for (i = 0; i < n * 4; i++)
        h = (h ^ p[i]) * 16777619u;
    return h;
}

/* Points at whichever is larger.
   reforge: a[1] b[1] */
void raise_larger(int *a, int *b)
{
    int *p = *a > *b ? a : b;
    *p += 1;
}

static int counter;

/* reforge: counter:0..1000000 */
int next_id(void)
{
    return ++counter;
}

int score(int grade)
{
    int s = 0;
    switch (grade) {
    case 1:
        s += 10;
    case 2:
        s += 5;
        break;
    }
    return s;
}

int parse_sign(const char *s)
{
    if (*s == '-')
        goto negative;
    return 1;
negative:
    return -1;
}

void hello(const char *name)
{
    printf("hello %s\n", name);
}

int apply(int (*f)(int), int x)
{
    return f(x);
}

double wave(double x)
{
    return sin(x) / x;
}

/* No test can set a variable that only this function sees. */
int call_count(void)
{
    static int calls;
    return ++calls;
}
