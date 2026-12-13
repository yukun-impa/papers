/* checker/prefix_kernel_b12.c (check_v8.py): copy of checker/prefix_kernel.c with MAXB raised from 10 to 12.
 * Original header:  Exact prefix kernel for check_v6.py (long-range-percolation-upper).
 *
 * Computes, for every bridge class c (a vector of 2b-1 pair counts per
 * offset) the integer
 *
 *     cost[c] = sum_{j=1..J} ceil( square_j * miss_j(c) / (SCALE * (total_j(c) - miss_j(c))) )
 *
 * with miss_j(c) = prod_o closed_{j,o}^{count_o}, total_j(c) = prod_o den_{j,o}^{count_o},
 * closed = den - opened, SCALE = 10^36.  This is exactly the integer that
 * check_v5.exact_bridge_costs returns; check_v6.py compares the two on every
 * run for a sample of classes and in test_check_v6.py for all classes.
 *
 * Everything is exact unsigned integer arithmetic: 64-bit limbs for the
 * products, 32-bit digits (Hacker's Delight divmnu, Knuth algorithm D) for
 * the division.  Any size violation aborts with a nonzero exit status.
 *
 * Input on stdin (all integers in lowercase hexadecimal without 0x unless
 * noted, whitespace separated):
 *   LRP6PREFIX 1
 *   b J C opened            (b, J, C decimal; opened hex)
 *   J lines: square den_0 ... den_{2b-2}
 *   C lines: count_0 ... count_{2b-2}  (decimal)
 * Output on stdout: C lines with cost[c] in hex, in input order, then
 *   OK C
 *
 * Build line (pinned in check_v6.py together with the SHA-256 of this file):
 *   cc -std=c11 -O2 -fopenmp -o prefix_kernel prefix_kernel.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

#define MAXB 12
#define MAXW (2 * MAXB - 1)
#define MAXPAIRS (MAXB * MAXB)
#define MAXL (MAXPAIRS + 8)       /* 64-bit limbs of any product used here */
#define ACCL 4                    /* 256-bit accumulators */
#define BLOCK 1024

static void die(const char *message) {
    fprintf(stderr, "prefix_kernel: %s\n", message);
    exit(2);
}

static int b, W, J;
static long C;
static uint64_t opened;
static uint64_t den[256 + 1][MAXW], closedv[256 + 1][MAXW];
static uint64_t square[256 + 1][ACCL];
static int square_len[256 + 1];
static unsigned char *counts;      /* C x W */
static long *order;
static uint64_t *acc;              /* C x ACCL */
static const uint64_t SCALE_LIMBS[2] = {0xb34b9f1000000000ULL, 0x00c097ce7bc90715ULL};

/* ---- parsing ---- */
static int read_hex(uint64_t *out, int max_limbs) {
    char buffer[512];
    if (scanf("%511s", buffer) != 1) die("unexpected end of input");
    size_t length = strlen(buffer);
    if (length == 0 || length >= 511) die("bad hex token");
    memset(out, 0, sizeof(uint64_t) * max_limbs);
    int bit = 0;
    for (size_t k = length; k-- > 0;) {
        char ch = buffer[k];
        uint64_t digit;
        if (ch >= '0' && ch <= '9') digit = (uint64_t)(ch - '0');
        else if (ch >= 'a' && ch <= 'f') digit = (uint64_t)(ch - 'a' + 10);
        else die("bad hex digit");
        if (digit) {
            if (bit / 64 >= max_limbs) die("hex value too large");
            out[bit / 64] |= digit << (bit % 64);
        }
        bit += 4;
    }
    int n = max_limbs;
    while (n > 0 && out[n - 1] == 0) n--;
    return n;
}

/* ---- 64-bit limb arithmetic, little endian, lengths normalized ---- */
static int mul_small(uint64_t *dst, const uint64_t *src, int n, uint64_t m) {
    u128 carry = 0;
    for (int i = 0; i < n; i++) {
        u128 t = (u128)src[i] * m + carry;
        dst[i] = (uint64_t)t;
        carry = t >> 64;
    }
    if (carry) {
        if (n >= MAXL) die("product overflow");
        dst[n++] = (uint64_t)carry;
    }
    while (n > 0 && dst[n - 1] == 0) n--;
    return n;
}

static int mul(uint64_t *dst, const uint64_t *x, int nx, const uint64_t *y, int ny) {
    if (nx + ny > MAXL + 8) die("product overflow");
    memset(dst, 0, sizeof(uint64_t) * (size_t)(nx + ny));
    for (int i = 0; i < nx; i++) {
        u128 carry = 0;
        for (int k = 0; k < ny; k++) {
            u128 t = (u128)x[i] * y[k] + dst[i + k] + carry;
            dst[i + k] = (uint64_t)t;
            carry = t >> 64;
        }
        dst[i + ny] = (uint64_t)carry;
    }
    int n = nx + ny;
    while (n > 0 && dst[n - 1] == 0) n--;
    return n;
}

/* dst = x - y, requires x > y */
static int sub(uint64_t *dst, const uint64_t *x, int nx, const uint64_t *y, int ny) {
    uint64_t borrow = 0;
    for (int i = 0; i < nx; i++) {
        uint64_t yi = i < ny ? y[i] : 0;
        uint64_t d = x[i] - yi;
        uint64_t b1 = x[i] < yi;
        uint64_t d2 = d - borrow;
        uint64_t b2 = d < borrow;
        dst[i] = d2;
        borrow = b1 | b2;
    }
    if (borrow) die("negative difference");
    int n = nx;
    while (n > 0 && dst[n - 1] == 0) n--;
    return n;
}

static int to_digits(uint32_t *out, const uint64_t *x, int n) {
    for (int i = 0; i < n; i++) {
        out[2 * i] = (uint32_t)x[i];
        out[2 * i + 1] = (uint32_t)(x[i] >> 32);
    }
    int m = 2 * n;
    while (m > 0 && out[m - 1] == 0) m--;
    return m;
}

static int nlz32(uint32_t x) {
    return x ? __builtin_clz(x) : 32;
}

/* Hacker's Delight divmnu (Knuth algorithm D), 32-bit digits.
 * q[0..m-n] = floor(u / v); returns 1 if the remainder is nonzero.
 * Requires m >= n >= 1 and v[n-1] != 0.  un, vn are scratch of m+1, n. */
static int divmnu(uint32_t *q, const uint32_t *u, const uint32_t *v, int m, int n,
                  uint32_t *un, uint32_t *vn) {
    const uint64_t base = 4294967296ULL;
    if (n == 1) {
        uint64_t k = 0;
        for (int j = m - 1; j >= 0; j--) {
            uint64_t t = k * base + u[j];
            q[j] = (uint32_t)(t / v[0]);
            k = t - (uint64_t)q[j] * v[0];
        }
        return k != 0;
    }
    int s = nlz32(v[n - 1]);
    for (int i = n - 1; i > 0; i--)
        vn[i] = s ? (v[i] << s) | (uint32_t)((uint64_t)v[i - 1] >> (32 - s)) : v[i];
    vn[0] = v[0] << s;
    un[m] = s ? (uint32_t)((uint64_t)u[m - 1] >> (32 - s)) : 0;
    for (int i = m - 1; i > 0; i--)
        un[i] = s ? (u[i] << s) | (uint32_t)((uint64_t)u[i - 1] >> (32 - s)) : u[i];
    un[0] = u[0] << s;
    for (int j = m - n; j >= 0; j--) {
        uint64_t num = (uint64_t)un[j + n] * base + un[j + n - 1];
        uint64_t qhat = num / vn[n - 1];
        uint64_t rhat = num - qhat * vn[n - 1];
        while (qhat >= base || qhat * vn[n - 2] > base * rhat + un[j + n - 2]) {
            qhat--;
            rhat += vn[n - 1];
            if (rhat >= base) break;
        }
        int64_t k = 0, t;
        for (int i = 0; i < n; i++) {
            uint64_t p = qhat * vn[i];
            t = (int64_t)un[i + j] - k - (int64_t)(p & 0xFFFFFFFFULL);
            un[i + j] = (uint32_t)t;
            k = (int64_t)(p >> 32) - (t >> 32);
        }
        t = (int64_t)un[j + n] - k;
        un[j + n] = (uint32_t)t;
        q[j] = (uint32_t)qhat;
        if (t < 0) {
            q[j]--;
            uint64_t carry = 0;
            for (int i = 0; i < n; i++) {
                uint64_t sum = (uint64_t)un[i + j] + vn[i] + carry;
                un[i + j] = (uint32_t)sum;
                carry = sum >> 32;
            }
            un[j + n] = (uint32_t)((uint64_t)un[j + n] + carry);
        }
    }
    for (int i = 0; i < n; i++)
        if (un[i]) return 1;
    return 0;
}

static int compare_classes(const void *left, const void *right) {
    long a = *(const long *)left, c = *(const long *)right;
    int cmp = memcmp(counts + a * W, counts + c * W, (size_t)W);
    if (cmp) return cmp;
    return (a > c) - (a < c);
}

typedef struct {
    uint64_t miss[MAXW][MAXL], total[MAXW][MAXL];
    int miss_len[MAXW], total_len[MAXW];
    uint64_t numer[2 * MAXL + 8], diff[MAXL], denom[2 * MAXL + 8];
    uint32_t u[4 * MAXL + 32], v[4 * MAXL + 32], q[4 * MAXL + 32], un[4 * MAXL + 33], vn[4 * MAXL + 32];
} Scratch;

static void add_quotient(uint64_t *target, const uint32_t *q, int qn, int round_up) {
    if (qn > 2 * ACCL) die("quotient too large");
    uint64_t add[ACCL] = {0};
    for (int i = 0; i < qn; i++) add[i / 2] |= (uint64_t)q[i] << (32 * (i % 2));
    u128 carry = round_up;
    for (int i = 0; i < ACCL; i++) {
        u128 t = (u128)target[i] + add[i] + carry;
        target[i] = (uint64_t)t;
        carry = t >> 64;
    }
    if (carry) die("accumulator overflow");
}

static void run_block(Scratch *s, long first, long last) {
    for (int j = 1; j <= J; j++) {
        const unsigned char *previous = NULL;
        for (long position = first; position < last; position++) {
            long index = order[position];
            const unsigned char *row = counts + index * W;
            int start = 0;
            if (previous)
                while (start < W && row[start] == previous[start]) start++;
            if (start == W) start = W - 1;  /* identical vectors cannot occur; recompute last */
            for (int o = start; o < W; o++) {
                const uint64_t *base_miss, *base_total;
                int base_miss_len, base_total_len;
                static const uint64_t one = 1;
                if (o == 0) {
                    base_miss = &one; base_miss_len = 1;
                    base_total = &one; base_total_len = 1;
                } else {
                    base_miss = s->miss[o - 1]; base_miss_len = s->miss_len[o - 1];
                    base_total = s->total[o - 1]; base_total_len = s->total_len[o - 1];
                }
                memcpy(s->miss[o], base_miss, sizeof(uint64_t) * (size_t)base_miss_len);
                memcpy(s->total[o], base_total, sizeof(uint64_t) * (size_t)base_total_len);
                int ml = base_miss_len, tl = base_total_len;
                for (int c = 0; c < row[o]; c++) {
                    ml = mul_small(s->miss[o], s->miss[o], ml, closedv[j][o]);
                    tl = mul_small(s->total[o], s->total[o], tl, den[j][o]);
                }
                s->miss_len[o] = ml;
                s->total_len[o] = tl;
            }
            previous = row;
            const uint64_t *miss = s->miss[W - 1], *total = s->total[W - 1];
            int ml = s->miss_len[W - 1], tl = s->total_len[W - 1];
            int nn = mul(s->numer, square[j], square_len[j], miss, ml);
            int dl = sub(s->diff, total, tl, miss, ml);
            if (dl == 0) die("zero denominator");
            int nd = mul(s->denom, SCALE_LIMBS, 2, s->diff, dl);
            int m = to_digits(s->u, s->numer, nn);
            int n = to_digits(s->v, s->denom, nd);
            uint64_t *target = acc + index * ACCL;
            if (m < n) {
                /* quotient 0, remainder nonzero iff numerator nonzero */
                add_quotient(target, s->q, 0, m > 0);
                continue;
            }
            int remainder = divmnu(s->q, s->u, s->v, m, n, s->un, s->vn);
            int qn = m - n + 1;
            while (qn > 0 && s->q[qn - 1] == 0) qn--;
            add_quotient(target, s->q, qn, remainder);
        }
    }
}

int main(void) {
    char magic[32];
    int format;
    if (scanf("%31s %d", magic, &format) != 2 || strcmp(magic, "LRP6PREFIX") || format != 1)
        die("bad header");
    if (scanf("%d %d %ld", &b, &J, &C) != 3) die("bad sizes");
    if (b < 1 || b > MAXB || J < 1 || J > 256 || C < 1 || C > 10000000) die("sizes out of range");
    W = 2 * b - 1;
    uint64_t tmp[MAXL];
    if (read_hex(tmp, 1) > 1) die("opened too large");
    opened = tmp[0];
    for (int j = 1; j <= J; j++) {
        square_len[j] = read_hex(square[j], ACCL);
        for (int o = 0; o < W; o++) {
            if (read_hex(tmp, 1) > 1) die("denominator too large");
            den[j][o] = tmp[0];
            if (den[j][o] <= opened) die("thinned bond probability is not below one");
            closedv[j][o] = den[j][o] - opened;
        }
    }
    counts = malloc((size_t)C * (size_t)W);
    order = malloc(sizeof(long) * (size_t)C);
    acc = calloc((size_t)C * ACCL, sizeof(uint64_t));
    if (!counts || !order || !acc) die("out of memory");
    for (long c = 0; c < C; c++) {
        int pairs = 0;
        for (int o = 0; o < W; o++) {
            int value;
            if (scanf("%d", &value) != 1) die("bad count");
            if (value < 0 || value > MAXB) die("count out of range");
            counts[c * W + o] = (unsigned char)value;
            pairs += value;
        }
        if (pairs < 1 || pairs > b * b) die("pair total out of range");
        order[c] = c;
    }
    char tail[8];
    if (scanf("%7s", tail) == 1) die("trailing input");
    qsort(order, (size_t)C, sizeof(long), compare_classes);
    long blocks = (C + BLOCK - 1) / BLOCK;
    int failed = 0;
#pragma omp parallel
    {
        Scratch *s = malloc(sizeof(Scratch));
        if (!s) {
#pragma omp atomic write
            failed = 1;
        } else {
#pragma omp for schedule(dynamic, 1)
            for (long k = 0; k < blocks; k++) {
                long first = k * BLOCK, last = first + BLOCK < C ? first + BLOCK : C;
                run_block(s, first, last);
            }
            free(s);
        }
    }
    if (failed) die("out of memory");
    for (long c = 0; c < C; c++) {
        const uint64_t *value = acc + c * ACCL;
        int top = ACCL - 1;
        while (top > 0 && value[top] == 0) top--;
        printf("%llx", (unsigned long long)value[top]);
        for (int i = top - 1; i >= 0; i--) printf("%016llx", (unsigned long long)value[i]);
        putchar('\n');
    }
    printf("OK %ld\n", C);
    return 0;
}
