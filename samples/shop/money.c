#include "shop.h"

#define LIMIT 15 /* percent; another LIMIT than the one in stock.c */

typedef int64_t wide;

/* reforge: step:1..100 */
int money_round(int amount, int step)
{
    int rest = amount % step;
    return rest * 2 >= step ? amount - rest + step : amount - rest;
}

int money_vat(int amount)
{
    wide w = (wide)amount * LIMIT;
    return (int)((w + 50) / 100);
}
