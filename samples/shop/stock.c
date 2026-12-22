/* What is on the shelves. Together with money.c and order.c this is one small program. */
#include "shop.h"

#define LIMIT 1000

int sold_out;

static int count; /* searches so far; order.c has another `count` */

/* Private, and order.c has another `clamp`. */
static int clamp(int x)
{
    return x < 0 ? 0 : x > LIMIT ? LIMIT : x;
}

/* reforge: s[n] n:0..8 */
int stock_find(const struct shelf *s, int n, int code)
{
    int i;
    count++;
    for (i = 0; i < n; i++)
        if (s[i].code == code)
            return i;
    return -1;
}

/* Takes up to `count` pieces and says how many there were.
   reforge: s[n] n:0..8 */
int stock_take(struct shelf *s, int n, int code, int count)
{
    int at = stock_find(s, n, code);
    count = clamp(count);
    if (at < 0 || s[at].count <= 0)
        return 0;
    if (count >= s[at].count) {
        count = s[at].count;
        sold_out++;
    }
    s[at].count -= count;
    return count;
}

/* reforge: s[n] n:0..8 */
int stock_value(const struct shelf *s, int n)
{
    int i, sum = 0;
    for (i = 0; i < n; i++)
        sum += clamp(s[i].count) * (s[i].price % 100000);
    return sum;
}
