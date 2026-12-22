#ifndef SHOP_H
#define SHOP_H

#include <stddef.h>
#include <stdint.h>

#define SHELVES 8

struct shelf {
    int code;
    int count;
    int price; /* in halalas */
};

struct line {
    int code;
    int count;
};

/* stock.c */
extern int sold_out;
int stock_find(const struct shelf *s, int n, int code);
int stock_take(struct shelf *s, int n, int code, int count);
int stock_value(const struct shelf *s, int n);

/* money.c */
int money_vat(int amount);
int money_round(int amount, int step);

/* order.c */
int order_total(struct shelf *s, int n, const struct line *l, int lines);
int order_number(void);

#endif
