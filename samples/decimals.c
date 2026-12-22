/* Decimal numbers. Every bit of the answer is compared. */
#include <math.h>

double average(const int *a, int n)
{
    double s = 0;
    int i;
    for (i = 0; i < n; i++)
        s += a[i];
    return s / n;
}

float mix(float a, float b, float t)
{
    return a + (b - a) * t;
}

double length3(double x, double y, double z)
{
    return sqrt(x * x + y * y + z * z);
}

/* reforge: x:0..1000000 */
int round_up(double x)
{
    return (int)ceil(x);
}

/* `!(x > 0)` is not the same as `x <= 0`: it also catches "not a number". */
int to_byte(double x)
{
    if (!(x > 0))
        return 0;
    if (x >= 255)
        return 255;
    return (int)(x + 0.5);
}

/* Newton's way to a square root. */
float square_root(float x)
{
    float r = x > 1 ? x : 1;
    int i;
    if (!(x >= 0))
        return -1;
    for (i = 0; i < 20; i++)
        r = (r + x / r) * 0.5f;
    return r;
}

/* reforge: a[n*3] n:0..12 */
void scale_points(float *a, int n, float by)
{
    int i;
    for (i = 0; i < n * 3; i++)
        a[i] *= by;
}
