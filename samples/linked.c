/* Lists, trees, returned pointers and variables that stay alive between calls. */
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

struct node {
    int value;
    struct node *next;
};

int list_total(const struct node *n)
{
    unsigned sum = 0;
    while (n) {
        sum += n->value;
        n = n->next;
    }
    return (int)sum;
}

struct node *list_push(struct node *head, int value)
{
    struct node *n = malloc(sizeof *n);
    if (!n)
        return head;
    n->value = value;
    n->next = head;
    return n;
}

struct node *list_reverse(struct node *head)
{
    struct node *done = NULL;
    while (head) {
        struct node *next = head->next;
        head->next = done;
        done = head;
        head = next;
    }
    return done;
}

struct node *list_remove(struct node *head, int value)
{
    struct node **at = &head;
    while (*at) {
        struct node *n = *at;
        if (n->value == value) {
            *at = n->next;
            free(n);
        } else {
            at = &n->next;
        }
    }
    return head;
}

struct tree {
    int key;
    struct tree *left, *right;
};

int tree_depth(const struct tree *t)
{
    int l, r;
    if (!t)
        return 0;
    l = tree_depth(t->left);
    r = tree_depth(t->right);
    return 1 + (l > r ? l : r);
}

struct tree *tree_find(struct tree *t, int key)
{
    while (t && t->key != key)
        t = key < t->key ? t->left : t->right;
    return t;
}

/* reforge: s:str */
const char *skip_blanks(const char *s)
{
    while (*s == ' ' || *s == '\t')
        s++;
    return s;
}

/* reforge: v[n] n:0..40 */
int *find_first(int *v, int n, int want)
{
    int i;
    for (i = 0; i < n; i++)
        if (v[i] == want)
            return &v[i];
    return NULL;
}

const char *day_name(int d)
{
    switch (d) {
    case 0:
        return "Sunday";
    case 1:
        return "Monday";
    case 6:
        return "Saturday";
    default:
        return d > 0 && d < 7 ? "midweek" : NULL;
    }
}

/* reforge: s:str */
char *text_copy(const char *s)
{
    size_t n = strlen(s) + 1;
    char *out = malloc(n);
    if (!out)
        return NULL;
    memcpy(out, s, n);
    return out;
}

static uint32_t seed[4] = {1, 2, 3, 4};

uint32_t next_random(void)
{
    uint32_t t = seed[3], s = seed[0];
    seed[3] = seed[2];
    seed[2] = seed[1];
    seed[1] = s;
    t ^= t << 11;
    t ^= t >> 8;
    seed[0] = t ^ s ^ (s >> 19);
    return seed[0];
}

struct text {
    char *data;
    int len, room;
};

/* The buffer behind `t->data` is input too.
   reforge: t.data[t.room] t.room:0..40 t.len:0..40 */
int text_add(struct text *t, char c)
{
    assert(t->len <= t->room);
    if (t->len == t->room)
        return 0;
    t->data[t->len++] = c;
    return 1;
}

union word {
    uint32_t whole;
    uint8_t part[4];
};

uint32_t swap_ends(uint32_t x)
{
    union word w;
    uint8_t t;
    w.whole = x;
    t = w.part[0];
    w.part[0] = w.part[3];
    w.part[3] = t;
    return w.whole;
}
