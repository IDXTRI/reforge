#include "shop.h"

typedef struct {
    int pieces;
    int amount;
} wide; /* another `wide` than the one in money.c */

static int count = 100;

static int clamp(int x)
{
    return x > 9999 ? 9999 : x;
}

int order_number(void)
{
    return count++;
}

/* reforge: s[n] l[lines] n:0..8 lines:0..8 */
int order_total(struct shelf *s, int n, const struct line *l, int lines)
{
    wide sum = {0, 0};
    int i;
    for (i = 0; i < lines; i++) {
        int got = stock_take(s, n, l[i].code, l[i].count);
        int at = stock_find(s, n, l[i].code);
        if (at < 0)
            continue;
        sum.pieces += got;
        sum.amount += got * (clamp(s[at].price) % 10000);
    }
    if (sum.pieces == 0)
        return 0;
    order_number();
    return money_round(sum.amount + money_vat(sum.amount), 5);
}
