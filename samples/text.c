/* C strings: a pointer, a loop, and a zero at the end. */
#include <stddef.h>
#include <string.h>

/* reforge: s:str */
size_t length(const char *s)
{
    const char *p = s;
    while (*p)
        p++;
    return p - s;
}

/* reforge: s:str */
int to_number(const char *s)
{
    int sign = 1, n = 0;
    if (s == NULL)
        return 0;
    while (*s == ' ' || *s == '\t')
        s++;
    if (*s == '-' || *s == '+') {
        if (*s == '-')
            sign = -1;
        s++;
    }
    while (*s >= '0' && *s <= '9')
        n = n * 10 + (*s++ - '0');
    return sign * n;
}

/* reforge: s:str */
void upper(char *s)
{
    int i;
    for (i = 0; s[i] != '\0'; i++) {
        if (s[i] >= 'a' && s[i] <= 'z')
            s[i] = s[i] - 'a' + 'A';
    }
}

/* reforge: s:str */
int is_palindrome(const char *s)
{
    int i = 0, j = (int)strlen(s) - 1;
    while (i < j) {
        if (s[i++] != s[j--])
            return 0;
    }
    return 1;
}

/* reforge: a:str b:str */
int compare(const char *a, const char *b)
{
    while (*a && *a == *b) {
        a++;
        b++;
    }
    return (unsigned char)*a - (unsigned char)*b;
}

/* reforge: s:str */
int count_words(const char *s)
{
    int words = 0, inside = 0;
    char c;
    while ((c = *s++) != '\0') {
        switch (c) {
        case ' ':
        case '\t':
        case '\n':
            inside = 0;
            break;
        default:
            if (!inside)
                words++;
            inside = 1;
            break;
        }
    }
    return words;
}

/* Copies at most cap - 1 characters and always ends with a zero.
   reforge: dst[cap] src:str */
size_t copy_text(char *dst, size_t cap, const char *src)
{
    size_t i;
    if (dst == NULL || src == NULL || cap == 0)
        return 0;
    for (i = 0; i + 1 < cap && src[i]; i++)
        dst[i] = src[i];
    dst[i] = '\0';
    return i;
}

static const char HEX[] = "0123456789abcdef";

/* reforge: in[n] out[n*2+1] */
void to_hex(const unsigned char *in, size_t n, char *out)
{
    while (n--) {
        *out++ = HEX[*in >> 4];
        *out++ = HEX[*in++ & 15];
    }
    *out = '\0';
}
