/* Linked into every test build of the C code.
   - calls a function and survives whatever it does
   - replaces malloc/free, so every mistake with heap memory is caught at once
   - counts which branches ran, and stops loops that never end */
#include <windows.h>
int _resetstkoflw(void); /* the header would have it come from a DLL */
#include <stdint.h>
#include <string.h>

#define API __declspec(dllexport)
enum { DOUBLE_FREE = 0xE0000001, OUT_OF_FUEL, BAD_FREE, TOO_MANY, ASSERT };

typedef struct {
    uint32_t code;  /* 0 when the call returned normally */
    uint32_t trap;  /* clang's number for the kind of undefined behaviour, or 255 */
    uint64_t addr;  /* the address that was touched */
    uint32_t heap;  /* 1 past the end, 2 before the start, 3 after free */
    uint32_t write;
    uint32_t leaks;
} Report;

/* How to read the answer. */
enum { RF_NUMBER, RF_DECIMAL };
/* Called after the function returned, while its memory still exists. */
typedef void (*Look)(void *with, uint64_t answer);

/* ---- branches and fuel ---- */
static uint32_t *guards, *guards_end;
static const uintptr_t *pcs;
static uint8_t seen[65536];
static uint32_t fresh;
static int64_t fuel = INT64_MAX;

void __sanitizer_cov_trace_pc_guard_init(uint32_t *a, uint32_t *b)
{
    if (guards)
        return;
    guards = a;
    guards_end = b;
    for (uint32_t i = 0; a + i < b; i++)
        a[i] = i < sizeof seen ? i : sizeof seen - 1;
}
void __sanitizer_cov_pcs_init(const uintptr_t *a, const uintptr_t *b)
{
    (void)b;
    if (!pcs)
        pcs = a;
}
void __sanitizer_cov_trace_pc_guard(uint32_t *g)
{
    if (!seen[*g]) {
        seen[*g] = 1;
        fresh++;
    }
    if (--fuel < 0)
        RaiseException(OUT_OF_FUEL, 0, 0, NULL);
}
/* Branch counts for the one function that starts at `f`. */
API uint32_t rf_branches(void *f, uint32_t *hit)
{
    uint32_t n = (uint32_t)(guards_end - guards), total = 0;
    *hit = 0;
    if (!pcs)
        return 0;
    for (uint32_t i = 0; i < n; i++) {
        if (!(pcs[2 * i + 1] & 1) || pcs[2 * i] != (uintptr_t)f)
            continue;
        do {
            total++;
            *hit += seen[i];
            i++;
        } while (i < n && !(pcs[2 * i + 1] & 1));
        break;
    }
    return total;
}
API uint32_t rf_fresh(void)
{
    uint32_t n = fresh;
    fresh = 0;
    return n;
}

/* ---- heap: every block gets its own pages, with no-man's-land around it ---- */
#define BLOCKS 1024
#define MOAT ((size_t)8 << 30) /* reserved address space, not real memory */
static struct { uint8_t *base, *p; size_t size, pages; int live; } block[BLOCKS];
static int blocks, at_start;
static uint8_t fill;

void *rf_malloc(size_t size)
{
    size_t pages = (size + 4095) / 4096 * 4096, align = 16;
    uint8_t *b, *p;
    if (size > 1u << 26)
        return NULL;
    if (pages == 0)
        pages = 4096;
    if (blocks == BLOCKS)
        RaiseException(TOO_MANY, 0, 0, NULL);
    b = VirtualAlloc(NULL, pages + 2 * MOAT, MEM_RESERVE, PAGE_NOACCESS);
    if (!b || !VirtualAlloc(b + MOAT, pages, MEM_COMMIT, PAGE_READWRITE))
        RaiseException(TOO_MANY, 0, 0, NULL);
    while (align > 1 && size % align)
        align /= 2;
    p = at_start ? b + MOAT : b + MOAT + pages - size;
    memset(b + MOAT, fill, pages);
    block[blocks].base = b;
    block[blocks].p = p;
    block[blocks].size = size;
    block[blocks].pages = pages;
    block[blocks++].live = 1;
    return p;
}
void *rf_calloc(size_t n, size_t s)
{
    void *p;
    if (s && n > SIZE_MAX / s)
        return NULL;
    p = rf_malloc(n * s);
    if (p)
        memset(p, 0, n * s);
    return p;
}
static struct { uint8_t *p; size_t size, n; uint8_t gone[256]; } given[4];
static int givens;
/* Memory the test made, which the function may treat as if it came from malloc. */
API void rf_give(uint8_t *p, size_t size, size_t n)
{
    if (!p)
        givens = 0;
    else if (givens < 4) {
        memset(&given[givens], 0, sizeof *given);
        given[givens].p = p;
        given[givens].size = size;
        given[givens++].n = n;
    }
}
/* The block that `p` points into: 0 none, 1 in use, 2 freed. */
API int rf_block(const uint8_t *p, uint8_t **start, size_t *size)
{
    for (int i = blocks; i-- > 0;)
        if (p >= block[i].p && p <= block[i].p + block[i].size) {
            *start = block[i].p;
            *size = block[i].size;
            return block[i].live ? 1 : 2;
        }
    return 0;
}
void rf_assert(const wchar_t *what, const wchar_t *file, unsigned line)
{
    (void)what, (void)file, (void)line;
    RaiseException(ASSERT, 0, 0, NULL);
}

void rf_free(void *p)
{
    if (!p)
        return;
    /* An element of a list that was passed in may be freed too. Its bytes are spoiled. */
    for (int i = 0; i < givens; i++) {
        size_t at = (size_t)((uint8_t *)p - given[i].p);
        if ((uint8_t *)p < given[i].p || at >= given[i].size * given[i].n || at % given[i].size)
            continue;
        if (at / given[i].size < sizeof given[i].gone && given[i].gone[at / given[i].size]++)
            RaiseException(DOUBLE_FREE, 0, 0, NULL);
        memset(p, 0xDD, given[i].size);
        return;
    }
    for (int i = blocks; i-- > 0;)
        if (block[i].p == p) {
            if (!block[i].live)
                RaiseException(DOUBLE_FREE, 0, 0, NULL);
            block[i].live = 0;
            VirtualFree(block[i].base + MOAT, block[i].pages, MEM_DECOMMIT);
            return;
        }
    RaiseException(BAD_FREE, 0, 0, NULL);
}

void *rf_realloc(void *p, size_t size)
{
    uint8_t *start;
    size_t old;
    void *q;
    if (!p)
        return rf_malloc(size);
    if (rf_block(p, &start, &old) != 1 || start != p)
        RaiseException(BAD_FREE, 0, 0, NULL);
    q = rf_malloc(size);
    if (q) {
        memcpy(q, p, old < size ? old : size);
        rf_free(p);
    }
    return q;
}

/* ---- the call ---- */
static int note(EXCEPTION_POINTERS *x, Report *r)
{
    const EXCEPTION_RECORD *e = x->ExceptionRecord;
    r->code = e->ExceptionCode;
    r->trap = 255;
    if (r->code == EXCEPTION_ILLEGAL_INSTRUCTION) {
        /* ud1 eax, [eax + kind]: how clang marks which check failed */
        const uint8_t *c = (const uint8_t *)x->ContextRecord->Rip;
        if (c[0] == 0x67 && c[1] == 0x0f && c[2] == 0xb9)
            r->trap = c[3] == 0x40 ? c[4] : 0;
    }
    if (r->code == EXCEPTION_ACCESS_VIOLATION) {
        uint8_t *a = (uint8_t *)e->ExceptionInformation[1];
        r->write = e->ExceptionInformation[0] == 1;
        r->addr = (uint64_t)a;
        for (int i = 0; i < blocks; i++)
            if (a >= block[i].base && a < block[i].base + block[i].pages + 2 * MOAT)
                r->heap = !block[i].live ? 3 : a < block[i].p ? 2 : 1;
    }
    return EXCEPTION_EXECUTE_HANDLER;
}

/* On Windows x64 every argument takes one 64-bit slot and the caller cleans up, so passing
   spare arguments is harmless. A call with `...` puts each of the first four in a whole-number
   register and in a floating-point one, so the function finds them wherever it looks. */
typedef uint64_t (*Any)(double, ...);
typedef double (*AnyDecimal)(double, ...);

API uint64_t rf_call(void *f, const uint64_t *bits, int64_t max_fuel, int start, int pattern,
                     int answer, Look look, void *with, Report *r)
{
    uint64_t v = 0;
    double a[12], d;
    memset(r, 0, sizeof *r);
    memcpy(a, bits, sizeof a);
    fuel = max_fuel;
    at_start = start;
    fill = (uint8_t)pattern;
    __try {
        if (answer == RF_DECIMAL) {
            d = ((AnyDecimal)f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11]);
            memcpy(&v, &d, sizeof v);
        } else {
            v = ((Any)f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11]);
        }
    }
    __except (note(GetExceptionInformation(), r)) {
        if (r->code == EXCEPTION_STACK_OVERFLOW)
            _resetstkoflw();
    }
    if (look && !r->code)
        look(with, v);
    for (int i = 0; i < blocks; i++) {
        r->leaks += block[i].live;
        VirtualFree(block[i].base, 0, MEM_RELEASE);
    }
    blocks = 0;
    fuel = INT64_MAX;
    return v;
}
