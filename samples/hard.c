/* Code that does not fit the safe tier, or does not fit at all. */
#include <stdio.h>
#include <stdlib.h>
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

struct node {
    int value;
    struct node *next;
};

int list_sum(const struct node *n)
{
    int sum = 0;
    while (n) {
        sum += n->value;
        n = n->next;
    }
    return sum;
}

double average(const int *a, int n)
{
    double s = 0;
    int i;
    for (i = 0; i < n; i++)
        s += a[i];
    return s / n;
}

static int counter;

int next_id(void)
{
    return ++counter;
}

int parse_sign(const char *s)
{
    if (*s == '-')
        goto negative;
    return 1;
negative:
    return -1;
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

void hello(const char *name)
{
    printf("hello %s\n", name);
}

char *copy_of(const char *s, size_t n)
{
    char *p = malloc(n);
    size_t i;
    for (i = 0; i < n; i++)
        p[i] = s[i];
    return p;
}
