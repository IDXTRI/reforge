/* Structs passed by pointer: a small stack, a ring buffer and a random generator. */
#include <stdbool.h>
#include <stdint.h>

#define STACK_MAX 8

typedef struct {
    int items[STACK_MAX];
    int top;
} Stack;

/* reforge: s.top:0..8 */
bool stack_push(Stack *s, int value)
{
    if (s->top >= STACK_MAX)
        return false;
    s->items[s->top++] = value;
    return true;
}

/* reforge: s.top:0..8 */
bool stack_pop(Stack *s, int *value)
{
    if (s->top == 0)
        return false;
    *value = s->items[--s->top];
    return true;
}

struct ring {
    uint8_t data[16];
    unsigned int head;
    unsigned int tail;
};

unsigned int ring_used(const struct ring *r)
{
    return (r->head - r->tail) & 15;
}

bool ring_put(struct ring *r, uint8_t b)
{
    if (ring_used(r) == 15)
        return false;
    r->data[r->head & 15] = b;
    r->head++;
    return true;
}

struct point {
    short x;
    short y;
};

/* Is the point inside the box around a triangle?
   reforge: corner[3] */
int inside_box(const struct point *corner, const struct point *p)
{
    int i;
    int x0 = corner[0].x, x1 = corner[0].x, y0 = corner[0].y, y1 = corner[0].y;
    for (i = 1; i < 3; i++) {
        x0 = corner[i].x < x0 ? corner[i].x : x0;
        x1 = corner[i].x > x1 ? corner[i].x : x1;
        y0 = corner[i].y < y0 ? corner[i].y : y0;
        y1 = corner[i].y > y1 ? corner[i].y : y1;
    }
    return p->x >= x0 && p->x <= x1 && p->y >= y0 && p->y <= y1;
}

struct rng {
    uint32_t state;
};

uint32_t rng_next(struct rng *r)
{
    uint32_t x = r->state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    r->state = x;
    return x;
}
