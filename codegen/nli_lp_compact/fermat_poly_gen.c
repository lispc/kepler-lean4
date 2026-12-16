/*
 * fermat_poly_gen.c — Bit-Exact Pure-C Generator for `Kepler.Nli.Engines.FermatPoly`.
 *
 * Mirrors `lean/Kepler/Nli/Engines/FermatPoly/Core.lean` 100% bit-for-bit using
 * exact 2^-32 signed 128-bit fixed-point interval arithmetic (`IQ`), exact integer
 * polynomial ring `ZP6`, monomorphized Horner `shift6`, 20-op `coarseAbsC123`,
 * Order-0 even-power test (`checkBound0P6`), and Order-2 Gershgorin `QuadCert`
 * (`checkQuadP6`).
 *
 * Zero external libraries (only libc + libm), < 15 MB peak RSS, < 3s total wall time.
 *
 * Build: cc -O3 -Wall -Wextra -o fermat_poly_gen fermat_poly_gen.c -lm
 * Run:   ./fermat_poly_gen > seeds/fermat_poly_r3_seeds.json
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <assert.h>
#include <time.h>

typedef __int128 i128;

static const i128 PS32 = ((i128)1) << 32; /* 4294967296 */

/* Exact Euclidean floor/ceil division matching Lean's `Int.ediv` (`b > 0`). */
static inline i128 iFlDiv(i128 a, i128 b) {
    assert(b > 0);
    i128 q = a / b;
    i128 r = a % b;
    if (r < 0) q -= 1;
    return q;
}

static inline i128 iClDiv(i128 a, i128 b) {
    return -iFlDiv(-a, b);
}

static inline i128 pFl32(i128 n) { return iFlDiv(n, PS32); }
static inline i128 pCl32(i128 n) { return iClDiv(n, PS32); }

typedef struct { i128 lo, hi; } IQ;
typedef struct { int64_t n; uint64_t d; } QR; /* represents n / (d + 1) */

static const IQ IQ0 = {0, 0};
static const IQ IQ_RHO_SLOPE = {1449383421LL, 1449383439LL};
static const IQ IQ_R0 = {4294967296LL - 2LL * 1449383439LL, 4294967296LL - 2LL * 1449383421LL};

static inline int iqIsZero(IQ a) { return a.lo == 0 && a.hi == 0; }

static inline IQ iqRat(i128 num, i128 den) {
    IQ r = { iFlDiv(num * PS32, den), iClDiv(num * PS32, den) };
    return r;
}

static inline i128 qrDen(QR q) { return (i128)q.d + 1; }
static inline double qrToD(QR q) { return (double)q.n / (double)(q.d + 1); }

static inline int qrLe(QR a, QR b) { return (i128)a.n * qrDen(b) <= (i128)b.n * qrDen(a); }
static inline int qrLt(QR a, QR b) { return (i128)a.n * qrDen(b) <  (i128)b.n * qrDen(a); }
static inline int qrPosIccB(QR a, QR b) { return a.n > 0 && qrLe(a, b); }

static inline IQ iqQR(QR q) { return iqRat((i128)q.n, qrDen(q)); }

static inline IQ iqAdd(IQ a, IQ b) {
    if (iqIsZero(a)) return b;
    if (iqIsZero(b)) return a;
    IQ r = { a.lo + b.lo, a.hi + b.hi };
    return r;
}

static inline IQ iqSub(IQ a, IQ b) {
    IQ r = { a.lo - b.hi, a.hi - b.lo };
    return r;
}

static inline IQ iqMulInt(i128 k, IQ s) {
    if (k == 0) return IQ0;
    if (k >= 0) { IQ r = { k * s.lo, k * s.hi }; return r; }
    IQ r = { k * s.hi, k * s.lo };
    return r;
}

static inline IQ iqMulNN(IQ a, IQ s) {
    if (iqIsZero(a) || iqIsZero(s)) return IQ0;
    i128 lo = (a.lo >= 0) ? pFl32(a.lo * s.lo) : pFl32(a.lo * s.hi);
    i128 hi = (a.hi >= 0) ? pCl32(a.hi * s.hi) : pCl32(a.hi * s.lo);
    IQ r = { lo, hi };
    return r;
}

static inline IQ iqMul(IQ a, IQ b) {
    if (iqIsZero(a) || iqIsZero(b)) return IQ0;
    if (b.lo >= 0) {
        if (a.lo >= 0) { IQ r = { pFl32(a.lo * b.lo), pCl32(a.hi * b.hi) }; return r; }
        if (a.hi <= 0) { IQ r = { pFl32(a.lo * b.hi), pCl32(a.hi * b.lo) }; return r; }
        IQ r = { pFl32(a.lo * b.hi), pCl32(a.hi * b.hi) }; return r;
    } else if (b.hi <= 0) {
        if (a.lo >= 0) { IQ r = { pFl32(a.hi * b.lo), pCl32(a.lo * b.hi) }; return r; }
        if (a.hi <= 0) { IQ r = { pFl32(a.hi * b.hi), pCl32(a.lo * b.lo) }; return r; }
        IQ r = { pFl32(a.hi * b.lo), pCl32(a.lo * b.lo) }; return r;
    } else {
        if (a.lo >= 0) { IQ r = { pFl32(a.hi * b.lo), pCl32(a.hi * b.hi) }; return r; }
        if (a.hi <= 0) { IQ r = { pFl32(a.lo * b.hi), pCl32(a.lo * b.lo) }; return r; }
        i128 p1 = a.lo * b.hi, p2 = a.hi * b.lo;
        i128 q1 = a.lo * b.lo, q2 = a.hi * b.hi;
        IQ r = { pFl32(p1 < p2 ? p1 : p2), pCl32(q1 > q2 ? q1 : q2) };
        return r;
    }
}

static inline i128 iqAbs(IQ a) {
    i128 x = a.lo < 0 ? -a.lo : a.lo;
    i128 y = a.hi < 0 ? -a.hi : a.hi;
    return x > y ? x : y;
}

static inline i128 iqMid(IQ a) { return iFlDiv(a.lo + a.hi, 2); }
static inline i128 iqRad(IQ a) {
    i128 m = iqMid(a);
    i128 d1 = m - a.lo, d2 = a.hi - m;
    return d1 > d2 ? d1 : d2;
}

/* ============================================================================
 * Dense 6D Polynomial Grid matching nested `P6` (`5 x 7 x 7 x 7 x 5 x 5` = 42875)
 * Exact max degrees of `tot`: (x1:<=4, x2:<=6, x3:<=6, x4:<=6, x5:<=4, x6:<=4).
 * ============================================================================ */
#define D0 5
#define D1 7
#define D2 7
#define D3 7
#define D4 5
#define D5 5
#define NGRID (D0 * D1 * D2 * D3 * D4 * D5)

static inline int idx6(int i0, int i1, int i2, int i3, int i4, int i5) {
    return ((((i0 * D1 + i1) * D2 + i2) * D3 + i3) * D4 + i4) * D5 + i5;
}

/* Exact sparse integer polynomial for building `zC1, zC2, zC3, zQ0, zQ1`. */
typedef struct { int i0, i1, i2, i3, i4, i5; i128 c; } ZTerm;
typedef struct { int n; ZTerm *t; } ZPoly;

static i128 z_buf_a[NGRID], z_buf_b[NGRID], z_buf_c[NGRID];

static void z_zero(i128 *g) { memset(g, 0, sizeof(i128) * NGRID); }
static void z_add(i128 *dst, const i128 *a, const i128 *b) {
    for (int i = 0; i < NGRID; i++) dst[i] = a[i] + b[i];
}
static void z_sub(i128 *dst, const i128 *a, const i128 *b) {
    for (int i = 0; i < NGRID; i++) dst[i] = a[i] - b[i];
}
static void z_scale(i128 *dst, const i128 *a, i128 k) {
    for (int i = 0; i < NGRID; i++) dst[i] = a[i] * k;
}
static void z_mul(i128 *dst, const i128 *a, const i128 *b) {
    /* Extract non-zeros for fast exact multiplication */
    int na = 0, nb = 0;
    static int ia[2048], ib[2048];
    for (int i = 0; i < NGRID; i++) {
        if (a[i] != 0) ia[na++] = i;
        if (b[i] != 0) ib[nb++] = i;
    }
    assert(na < 2048 && nb < 2048);
    z_zero(dst);
    for (int p = 0; p < na; p++) {
        int u = ia[p]; i128 ca = a[u];
        int u5 = u % D5, r = u / D5;
        int u4 = r % D4; r /= D4;
        int u3 = r % D3; r /= D3;
        int u2 = r % D2; r /= D2;
        int u1 = r % D1; int u0 = r / D1;
        for (int q = 0; q < nb; q++) {
            int v = ib[q]; i128 cb = b[v];
            int v5 = v % D5, s = v / D5;
            int v4 = s % D4; s /= D4;
            int v3 = s % D3; s /= D3;
            int v2 = s % D2; s /= D2;
            int v1 = s % D1; int v0 = s / D1;
            int w0 = u0 + v0, w1 = u1 + v1, w2 = u2 + v2, w3 = u3 + v3, w4 = u4 + v4, w5 = u5 + v5;
            assert(w0 < D0 && w1 < D1 && w2 < D2 && w3 < D3 && w4 < D4 && w5 < D5);
            dst[idx6(w0, w1, w2, w3, w4, w5)] += ca * cb;
        }
    }
}

static ZPoly z_to_sparse(const i128 *g) {
    int cnt = 0;
    for (int i = 0; i < NGRID; i++) if (g[i] != 0) cnt++;
    ZPoly p; p.n = cnt; p.t = (ZTerm *)malloc(sizeof(ZTerm) * (cnt > 0 ? cnt : 1));
    int k = 0;
    for (int i0 = 0; i0 < D0; i0++)
    for (int i1 = 0; i1 < D1; i1++)
    for (int i2 = 0; i2 < D2; i2++)
    for (int i3 = 0; i3 < D3; i3++)
    for (int i4 = 0; i4 < D4; i4++)
    for (int i5 = 0; i5 < D5; i5++) {
        i128 c = g[idx6(i0, i1, i2, i3, i4, i5)];
        if (c != 0) {
            ZTerm t = { i0, i1, i2, i3, i4, i5, c };
            p.t[k++] = t;
        }
    }
    return p;
}

static ZPoly zC1, zC2, zC3, zQ0, zQ1, zDelta;

static void init_base_polys(void) {
    i128 *x1 = calloc(NGRID, sizeof(i128)), *x2 = calloc(NGRID, sizeof(i128)), *x3 = calloc(NGRID, sizeof(i128));
    i128 *x4 = calloc(NGRID, sizeof(i128)), *x5 = calloc(NGRID, sizeof(i128)), *x6 = calloc(NGRID, sizeof(i128));
    x1[idx6(1,0,0,0,0,0)] = 1; x2[idx6(0,1,0,0,0,0)] = 1; x3[idx6(0,0,1,0,0,0)] = 1;
    x4[idx6(0,0,0,1,0,0)] = 1; x5[idx6(0,0,0,0,1,0)] = 1; x6[idx6(0,0,0,0,0,1)] = 1;

    i128 *a1 = calloc(NGRID, sizeof(i128)), *a2 = calloc(NGRID, sizeof(i128)), *a3 = calloc(NGRID, sizeof(i128));
    i128 *S  = calloc(NGRID, sizeof(i128)), *Dp = calloc(NGRID, sizeof(i128)), *D  = calloc(NGRID, sizeof(i128));
    i128 *u  = calloc(NGRID, sizeof(i128)), *K2 = calloc(NGRID, sizeof(i128)), *K3 = calloc(NGRID, sizeof(i128));
    i128 *Dpx = calloc(NGRID, sizeof(i128)), *x4D = calloc(NGRID, sizeof(i128));
    i128 *t1 = calloc(NGRID, sizeof(i128)), *t2 = calloc(NGRID, sizeof(i128)), *t3 = calloc(NGRID, sizeof(i128));

    z_add(t1, x2, x3); z_sub(a1, t1, x4);
    z_add(t1, x1, x3); z_sub(a2, t1, x5);
    z_add(t1, x1, x2); z_sub(a3, t1, x6);

    z_add(S, x1, x2); z_add(S, S, x3); z_add(S, S, x4); z_add(S, S, x5); z_add(S, S, x6);

    /* Dp = (x5 - x3)*(x2 - x6) + x1*(S - 2*x1 - 3*x4) */
    z_sub(t1, x5, x3); z_sub(t2, x2, x6); z_mul(t3, t1, t2);
    z_scale(t1, x1, 2); z_sub(t2, S, t1); z_scale(t1, x4, 3); z_sub(t2, t2, t1);
    z_mul(t1, x1, t2); z_add(Dp, t3, t1);

    /* u = 4*x2*x3 - a1*a1 */
    z_mul(t1, x2, x3); z_scale(t1, t1, 4); z_mul(t2, a1, a1); z_sub(u, t1, t2);

    /* D = 4*x1*x2*x3 - x1*a1^2 - x2*a2^2 - x3*a3^2 + a1*a2*a3 */
    z_mul(t1, x2, x3); z_mul(t2, x1, t1); z_scale(D, t2, 4);
    z_mul(t1, a1, a1); z_mul(t2, x1, t1); z_sub(D, D, t2);
    z_mul(t1, a2, a2); z_mul(t2, x2, t1); z_sub(D, D, t2);
    z_mul(t1, a3, a3); z_mul(t2, x3, t1); z_sub(D, D, t2);
    z_mul(t1, a1, a2); z_mul(t2, t1, a3); z_add(D, D, t2);

    /* K2 = x3*(2*x3 + 3*x6 - S) + (x2 - x4)*(x1 - x5) */
    z_scale(t1, x3, 2); z_scale(t2, x6, 3); z_add(t1, t1, t2); z_sub(t1, t1, S); z_mul(K2, x3, t1);
    z_sub(t1, x2, x4); z_sub(t2, x1, x5); z_mul(t3, t1, t2); z_add(K2, K2, t3);

    /* K3 = x2*(2*x2 + 3*x5 - S) + (x3 - x4)*(x1 - x6) */
    z_scale(t1, x2, 2); z_scale(t2, x5, 3); z_add(t1, t1, t2); z_sub(t1, t1, S); z_mul(K3, x2, t1);
    z_sub(t1, x3, x4); z_sub(t2, x1, x6); z_mul(t3, t1, t2); z_add(K3, K3, t3);

    /* Dpx = D + x4*Dp, x4D = x4*D */
    z_mul(t1, x4, Dp); z_add(Dpx, D, t1);
    z_mul(x4D, x4, D);

    /* C1 = u*Dpx - 4*x4D*a1 */
    z_mul(t1, u, Dpx); z_mul(t2, x4D, a1); z_scale(t2, t2, 4); z_sub(z_buf_a, t1, t2);
    zC1 = z_to_sparse(z_buf_a);

    /* C2 = K2*Dpx + 2*x4D*a2 */
    z_mul(t1, K2, Dpx); z_mul(t2, x4D, a2); z_scale(t2, t2, 2); z_add(z_buf_a, t1, t2);
    zC2 = z_to_sparse(z_buf_a);

    /* C3 = K3*Dpx + 2*x4D*a3 */
    z_mul(t1, K3, Dpx); z_mul(t2, x4D, a3); z_scale(t2, t2, 2); z_add(z_buf_a, t1, t2);
    zC3 = z_to_sparse(z_buf_a);

    /* diffSq = x4^2 - (x2 - x3)^2 */
    z_mul(t1, x4, x4); z_sub(t2, x2, x3); z_mul(t3, t2, t2); z_sub(z_buf_b, t1, t3);
    z_mul(z_buf_a, z_buf_b, D); zQ0 = z_to_sparse(z_buf_a);
    z_mul(z_buf_c, z_buf_a, D); zQ1 = z_to_sparse(z_buf_c);
    zDelta = z_to_sparse(D);

    assert(zC1.n == 72 && zC2.n == 90 && zC3.n == 90 && zQ0.n == 76 && zQ1.n == 403);

    free(x1); free(x2); free(x3); free(x4); free(x5); free(x6);
    free(a1); free(a2); free(a3); free(S); free(Dp); free(D);
    free(u); free(K2); free(K3); free(Dpx); free(x4D);
    free(t1); free(t2); free(t3);
}

/* ============================================================================
 * Bit-Exact Mirror of `Core.lean`: `boxCW`, `boxEY`, `boxL4`, `boxXIQ`,
 * `diffSqNonnegB`, `coarseAbsC123`, `shift6`, `checkBound0P6`, `checkQuadP6`!
 * ============================================================================ */
static void boxCW(QR a, QR b, IQ *c, IQ *w) {
    i128 da = qrDen(a), db = qrDen(b);
    i128 xloN = (i128)a.n * a.n * db * db;
    i128 xhiN = (i128)b.n * b.n * da * da;
    i128 den = 2 * da * da * db * db;
    *c = iqRat(xloN + xhiN, den);
    *w = iqRat(xhiN - xloN, den);
}

static void boxEYAdd(QR aAdd, QR a, QR b, IQ *eyA, IQ *eyB) {
    i128 da = qrDen(a), db = qrDen(b);
    i128 sumN = (i128)a.n * db + (i128)b.n * da;
    i128 abLo = iFlDiv((i128)a.n * b.n * PS32, sumN);
    i128 abHi = iClDiv(sumN * PS32, 4 * da * db);
    IQ abIv = { abLo, abHi };
    IQ invSum = iqRat(da * db, sumN);
    IQ r0Add = iqAdd(IQ_R0, iqQR(aAdd));
    *eyA = iqMulNN(r0Add, abIv);
    *eyB = iqAdd(iqMulNN(r0Add, invSum), IQ_RHO_SLOPE);
}

static void boxL4(QR a, QR b, IQ *l4A, IQ *l4B) {
    i128 da = qrDen(a), db = qrDen(b);
    i128 sumN = (i128)a.n * db + (i128)b.n * da;
    *l4A = iqRat((i128)a.n * b.n, sumN);
    *l4B = iqRat(da * db, sumN);
}

static int diffSqNonnegB(QR a2, QR b2, QR a3, QR b3, QR a4) {
    i128 d2 = qrDen(b2), d3 = qrDen(a3), d4 = qrDen(a4);
    i128 lhs1 = ((i128)a4.n * a4.n * d3 * d3 + (i128)a3.n * a3.n * d4 * d4) * (d2 * d2);
    i128 rhs1 = ((i128)b2.n * b2.n) * (d4 * d4 * d3 * d3);
    i128 d2p = qrDen(a2), d3p = qrDen(b3);
    i128 lhs2 = ((i128)a4.n * a4.n * d2p * d2p + (i128)a2.n * a2.n * d4 * d4) * (d3p * d3p);
    i128 rhs2 = ((i128)b3.n * b3.n) * (d4 * d4 * d2p * d2p);
    return (rhs1 <= lhs1) && (rhs2 <= lhs2);
}

static IQ boxXIQ(QR a, QR b) {
    i128 da = qrDen(a), db = qrDen(b);
    IQ r = { iFlDiv((i128)a.n * a.n * PS32, da * da), iClDiv((i128)b.n * b.n * PS32, db * db) };
    return r;
}

static void coarseAbsC123(IQ x1, IQ x2, IQ x3, IQ x4, IQ x5, IQ x6, i128 *ac1, i128 *ac2, i128 *ac3) {
    IQ a1 = iqSub(iqAdd(x2, x3), x4);
    IQ a2 = iqSub(iqAdd(x1, x3), x5);
    IQ a3 = iqSub(iqAdd(x1, x2), x6);
    IQ S = iqAdd(iqAdd(iqAdd(x1, x2), x3), iqAdd(iqAdd(x4, x5), x6));
    IQ Dp = iqAdd(iqMul(iqSub(x5, x3), iqSub(x2, x6)),
                  iqMul(x1, iqSub(iqSub(S, iqMulInt(2, x1)), iqMulInt(3, x4))));
    IQ x23 = iqMul(x2, x3);
    IQ a1s = iqMul(a1, a1);
    IQ u = iqSub(iqMulInt(4, x23), a1s);
    IQ D = iqAdd(iqSub(iqSub(iqSub(iqMulInt(4, iqMul(x1, x23)), iqMul(x1, a1s)),
                             iqMul(x2, iqMul(a2, a2))),
                       iqMul(x3, iqMul(a3, a3))),
                 iqMul(iqMul(a1, a2), a3));
    IQ K2 = iqAdd(iqMul(x3, iqSub(iqAdd(iqMulInt(2, x3), iqMulInt(3, x6)), S)),
                  iqMul(iqSub(x2, x4), iqSub(x1, x5)));
    IQ K3 = iqAdd(iqMul(x2, iqSub(iqAdd(iqMulInt(2, x2), iqMulInt(3, x5)), S)),
                  iqMul(iqSub(x3, x4), iqSub(x1, x6)));
    IQ Dpx = iqAdd(D, iqMul(x4, Dp));
    IQ x4D = iqMul(x4, D);
    IQ C1 = iqSub(iqMul(u, Dpx), iqMul(iqMulInt(4, x4D), a1));
    IQ C2 = iqAdd(iqMul(K2, Dpx), iqMul(iqMulInt(2, x4D), a2));
    IQ C3 = iqAdd(iqMul(K3, Dpx), iqMul(iqMulInt(2, x4D), a3));
    *ac1 = iqAbs(C1); *ac2 = iqAbs(C2); *ac3 = iqAbs(C3);
}

/* Reusable heap buffers for 6D IQ grid (< 3 MB total!) */
static IQ *g_p1, *g_p2, *g_p3, *g_pin, *g_p, *g_q0, *g_q1, *g_tot, *g_tmp;

static void iq_grid_zero(IQ *g) { memset(g, 0, sizeof(IQ) * NGRID); }

static void iq_grid_add(IQ *dst, const IQ *a, const IQ *b) {
    for (int i = 0; i < NGRID; i++) dst[i] = iqAdd(a[i], b[i]);
}

static void iq_grid_scZ(IQ *dst, IQ s, const ZPoly *zp) {
    iq_grid_zero(dst);
    if (iqIsZero(s)) return;
    for (int k = 0; k < zp->n; k++) {
        ZTerm t = zp->t[k];
        dst[idx6(t.i0, t.i1, t.i2, t.i3, t.i4, t.i5)] = iqMulInt(t.c, s);
    }
}

static void iq_grid_mulLinZ(IQ *dst, int dim, IQ a, IQ b, const ZPoly *zp) {
    iq_grid_zero(dst);
    if (!iqIsZero(a)) {
        for (int k = 0; k < zp->n; k++) {
            ZTerm t = zp->t[k];
            dst[idx6(t.i0, t.i1, t.i2, t.i3, t.i4, t.i5)] = iqMulInt(t.c, a);
        }
    }
    if (!iqIsZero(b)) {
        for (int k = 0; k < zp->n; k++) {
            ZTerm t = zp->t[k];
            int j[6] = { t.i0, t.i1, t.i2, t.i3, t.i4, t.i5 };
            j[dim] += 1;
            int id = idx6(j[0], j[1], j[2], j[3], j[4], j[5]);
            dst[id] = iqAdd(dst[id], iqMulInt(t.c, b));
        }
    }
}

static void iq_grid_mulLinP3NN(IQ *dst, IQ l4A, IQ l4B, const IQ *pin) {
    iq_grid_zero(dst);
    for (int i0 = 0; i0 < D0; i0++)
    for (int i1 = 0; i1 < D1; i1++)
    for (int i2 = 0; i2 < D2; i2++)
    for (int i3 = 0; i3 < D3; i3++)
    for (int i4 = 0; i4 < D4; i4++)
    for (int i5 = 0; i5 < D5; i5++) {
        IQ v = pin[idx6(i0, i1, i2, i3, i4, i5)];
        if (iqIsZero(v)) continue;
        int id0 = idx6(i0, i1, i2, i3, i4, i5);
        dst[id0] = iqAdd(dst[id0], iqMulNN(v, l4A));
        if (i3 + 1 < D3) {
            int id1 = idx6(i0, i1, i2, i3 + 1, i4, i5);
            dst[id1] = iqAdd(dst[id1], iqMulNN(v, l4B));
        }
    }
}

/* Exact 1D Horner shift matching `shift1..shift6` (`shKM` + `iqIsZero w` foldr)! */
static void shift_dim(IQ *g, int dim, IQ c, IQ w) {
    const int dims[6] = { D0, D1, D2, D3, D4, D5 };
    const int strides[6] = {
        D1*D2*D3*D4*D5, D2*D3*D4*D5, D3*D4*D5, D4*D5, D5, 1
    };
    int L = dims[dim];
    int st = strides[dim];
    int outer = NGRID / (L * st);

    /* Iterate over every slice orthogonal to `dim`, updating each fiber of length `L`
       using the exact `shKM` / `foldr` order! */
    IQ buf[8], nxt[8];
    for (int o = 0; o < outer; o++) {
        int base_o = o * L * st;
        for (int inner = 0; inner < st; inner++) {
            int base = base_o + inner;
            int top = L - 1;
            while (top >= 0 && iqIsZero(g[base + top * st])) top--;
            if (top < 0) continue;
            if (iqIsZero(w)) {
                /* Exact `foldr (fun a acc => add a (scNN c acc)) 0` */
                IQ acc = IQ0;
                for (int k = top; k >= 0; k--) {
                    acc = iqAdd(g[base + k * st], iqMulNN(acc, c));
                }
                g[base] = acc;
                for (int k = 1; k <= top; k++) g[base + k * st] = IQ0;
            } else {
                /* Exact `shKM`: base `[a]` at `k = top`, then `k = top-1 .. 0` */
                buf[0] = g[base + top * st];
                int len = 1;
                for (int k = top - 1; k >= 0; k--) {
                    /* add (scNN c buf) (0 :: scNN w buf), then add a at index 0 */
                    nxt[0] = iqMulNN(buf[0], c);
                    for (int j = 1; j < len; j++) {
                        nxt[j] = iqAdd(iqMulNN(buf[j], c), iqMulNN(buf[j - 1], w));
                    }
                    nxt[len] = iqMulNN(buf[len - 1], w);
                    nxt[0] = iqAdd(g[base + k * st], nxt[0]);
                    len++;
                    for (int j = 0; j < len; j++) buf[j] = nxt[j];
                }
                for (int j = 0; j < len; j++) g[base + j * st] = buf[j];
                for (int j = len; j < L; j++) g[base + j * st] = IQ0;
            }
        }
    }
}

static inline i128 errTerm(int evenAll, IQ v) {
    if (evenAll) return v.lo < 0 ? -v.lo : 0;
    return iqAbs(v);
}

typedef struct {
    int ok0, okq;
    double margin0, marginq;
    double g_score[6];
} LeafEval;

static const int CYC_PERM[3][6] = {
    { 0, 1, 2, 3, 4, 5 },
    { 1, 2, 0, 4, 5, 3 },
    { 2, 0, 1, 5, 3, 4 }
};

/* Pick optimal rational `s0 = k / 4` near `sqrt(Delta(x_mid))`. */
static QR pick_s0(int slot, const QR lo[6], const QR hi[6]) {
    double xc[6];
    for (int k = 0; k < 6; k++) {
        int id = CYC_PERM[slot][k];
        double a = qrToD(lo[id]), b = qrToD(hi[id]);
        xc[k] = 0.5 * (a * a + b * b);
    }
    double D = 0.0;
    for (int k = 0; k < zDelta.n; k++) {
        ZTerm t = zDelta.t[k];
        double pr = (double)t.c;
        for (int j = 0; j < t.i0; j++) pr *= xc[0];
        for (int j = 0; j < t.i1; j++) pr *= xc[1];
        for (int j = 0; j < t.i2; j++) pr *= xc[2];
        for (int j = 0; j < t.i3; j++) pr *= xc[3];
        for (int j = 0; j < t.i4; j++) pr *= xc[4];
        for (int j = 0; j < t.i5; j++) pr *= xc[5];
        D += pr;
    }
    int64_t q4 = (D > 1.0) ? (int64_t)llround(sqrt(D) * 4.0) : 64;
    if (q4 < 4) q4 = 4;
    /* Reduce `q4 / 4` */
    uint64_t den = 4;
    while (den > 1 && (q4 % 2 == 0)) { q4 /= 2; den /= 2; }
    QR s0 = { q4, den - 1 };
    return s0;
}

static LeafEval eval_leaf_exact_adih(int slot, QR aDih, QR cLin, QR s0, const QR lo[6], const QR hi[6]) {
    LeafEval res;
    memset(&res, 0, sizeof(res));
    if (!(aDih.n >= 0 && cLin.n <= 0 && s0.n > 0)) return res;

    QR a[6], b[6];
    for (int k = 0; k < 6; k++) {
        int id = CYC_PERM[slot][k];
        a[k] = lo[id]; b[k] = hi[id];
        if (!qrPosIccB(a[k], b[k])) return res;
    }
    if (cLin.n != 0 && !diffSqNonnegB(a[1], b[1], a[2], b[2], a[3])) return res;

    QR z0 = { 0, 0 };
    QR aAdd[3] = { z0, z0, z0 };
    aAdd[(3 - slot) % 3] = aDih;

    IQ eyA[3], eyB[3];
    i128 mA[3], rA[3], mB[3], rB[3];
    for (int k = 0; k < 3; k++) {
        boxEYAdd(aAdd[k], a[k], b[k], &eyA[k], &eyB[k]);
        mA[k] = iqMid(eyA[k]); rA[k] = iqRad(eyA[k]);
        mB[k] = iqMid(eyB[k]); rB[k] = iqRad(eyB[k]);
    }
    IQ l4A, l4B;
    boxL4(a[3], b[3], &l4A, &l4B);

    IQ ma0 = { mA[0], mA[0] }, mb0 = { mB[0], mB[0] };
    IQ ma1 = { mA[1], mA[1] }, mb1 = { mB[1], mB[1] };
    IQ ma2 = { mA[2], mA[2] }, mb2 = { mB[2], mB[2] };
    iq_grid_mulLinZ(g_p1, 0, ma0, mb0, &zC1);
    iq_grid_mulLinZ(g_p2, 1, ma1, mb1, &zC2);
    iq_grid_mulLinZ(g_p3, 2, ma2, mb2, &zC3);
    iq_grid_add(g_tmp, g_p1, g_p2);
    iq_grid_add(g_pin, g_tmp, g_p3);
    iq_grid_mulLinP3NN(g_p, l4A, l4B, g_pin);
    if (cLin.n == 0) {
        memcpy(g_tot, g_p, sizeof(IQ) * NGRID);
    } else {
        i128 dc = qrDen(cLin), ds = qrDen(s0);
        IQ q0s = iqRat((i128)cLin.n * s0.n, 2 * dc * ds);
        IQ q1s = iqRat((i128)cLin.n * ds, 2 * dc * s0.n);
        iq_grid_scZ(g_q0, q0s, &zQ0);
        iq_grid_scZ(g_q1, q1s, &zQ1);
        iq_grid_add(g_tmp, g_q0, g_q1);
        iq_grid_add(g_tot, g_p, g_tmp);
    }

    IQ cc[6], ww[6];
    for (int k = 0; k < 6; k++) boxCW(a[k], b[k], &cc[k], &ww[k]);

    /* Shift inner-to-outer: dim 5 -> dim 0 (matches `shift6` verbatim!) */
    for (int d = 5; d >= 0; d--) shift_dim(g_tot, d, cc[d], ww[d]);

    IQ xiq[6];
    for (int k = 0; k < 6; k++) xiq[k] = boxXIQ(a[k], b[k]);
    i128 ac1, ac2, ac3;
    coarseAbsC123(xiq[0], xiq[1], xiq[2], xiq[3], xiq[4], xiq[5], &ac1, &ac2, &ac3);
    i128 d1 = rA[0] + pCl32(rB[0] * xiq[0].hi);
    i128 d2 = rA[1] + pCl32(rB[1] * xiq[1].hi);
    i128 d3 = rA[2] + pCl32(rB[2] * xiq[2].hi);
    i128 l4Hi = iqQR(b[3]).hi;
    i128 epsErr = pCl32(l4Hi * (pCl32(d1 * ac1) + pCl32(d2 * ac2) + pCl32(d3 * ac3)));

    /* Compute `a0`, `sumErrMinDeg 1`, `sumErrMinDeg 3`, and `quadCostCoord` */
    i128 a0 = g_tot[idx6(0,0,0,0,0,0)].lo;
    i128 err1 = 0, err3 = 0;
    for (int i0 = 0; i0 < D0; i0++)
    for (int i1 = 0; i1 < D1; i1++)
    for (int i2 = 0; i2 < D2; i2++)
    for (int i3 = 0; i3 < D3; i3++)
    for (int i4 = 0; i4 < D4; i4++)
    for (int i5 = 0; i5 < D5; i5++) {
        IQ v = g_tot[idx6(i0, i1, i2, i3, i4, i5)];
        if (iqIsZero(v)) continue;
        int deg = i0 + i1 + i2 + i3 + i4 + i5;
        if (deg == 0) continue;
        int ev = ((i0 | i1 | i2 | i3 | i4 | i5) & 1) == 0;
        i128 et = errTerm(ev, v);
        err1 += et;
        if (deg >= 3) err3 += et;
    }

    i128 qcost = 0;
    IQ gIQ[6], qdIQ[6];
    for (int i = 0; i < 6; i++) {
        int e[6] = {0}; e[i] = 1;
        gIQ[i] = g_tot[idx6(e[0], e[1], e[2], e[3], e[4], e[5])];
        e[i] = 2;
        qdIQ[i] = g_tot[idx6(e[0], e[1], e[2], e[3], e[4], e[5])];
    }
    for (int i = 0; i < 6; i++) {
        i128 gi = iqAbs(gIQ[i]);
        i128 off = 0;
        for (int j = 0; j < 6; j++) if (j != i) {
            int e[6] = {0}; e[i] = 1; e[j] = 1;
            off += iqAbs(g_tot[idx6(e[0], e[1], e[2], e[3], e[4], e[5])]);
        }
        i128 di = 2 * qdIQ[i].lo - off;
        i128 qc;
        if (0 < di && gi <= di) qc = iClDiv(gi * gi, 2 * di);
        else qc = gi - iFlDiv(di, 2);
        qcost += qc;
        /* Branching heuristic score in original coordinates! */
        int orig_dim = CYC_PERM[slot][i];
        res.g_score[orig_dim] = ((double)gi + 0.5 * (double)iqAbs(qdIQ[i]) + 0.25 * (double)off) / (double)PS32;
    }

    res.ok0 = (err1 + epsErr < a0);
    res.okq = (err3 + qcost + epsErr < a0);
    res.margin0 = (double)(a0 - err1 - epsErr) / (double)PS32;
    res.marginq = (double)(a0 - err3 - qcost - epsErr) / (double)PS32;
    return res;
}

/* ============================================================================
 * Clean Rational Cut & Recursive Branch-and-Bound Tree Builder
 * ============================================================================ */
static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b != 0) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static QR make_qr(int64_t num, uint64_t den) {
    assert(den > 0);
    uint64_t anum = (num < 0) ? (uint64_t)(-num) : (uint64_t)num;
    uint64_t g = gcd64(anum, den);
    num /= (int64_t)g;
    den /= g;
    QR q = { num, den - 1 };
    return q;
}

/* Pick a clean low-denominator rational cut strictly inside `(lo, hi)`. */
static QR clean_mid_cut(QR lo, QR hi) {
    double a = qrToD(lo), b = qrToD(hi);
    double mid = 0.5 * (a + b);
    /* Try clean denominators first: 25, 50, 100, 200, 400, 800, 1600, 3200, 10000 */
    const uint64_t dens[] = { 25, 50, 100, 200, 400, 800, 1600, 3200, 6400, 10000, 20000, 40000 };
    for (size_t i = 0; i < sizeof(dens)/sizeof(dens[0]); i++) {
        uint64_t D = dens[i];
        int64_t n = (int64_t)llround(mid * (double)D);
        QR c = make_qr(n, D);
        double cv = qrToD(c);
        if (qrLt(lo, c) && qrLt(c, hi) && (cv - a) > 0.30 * (b - a) && (b - cv) > 0.30 * (b - a)) {
            return c;
        }
    }
    /* Exact midpoint fallback */
    i128 da = qrDen(lo), db = qrDen(hi);
    i128 num = (i128)lo.n * db + (i128)hi.n * da;
    i128 den = 2 * da * db;
    return make_qr((int64_t)num, (uint64_t)den);
}

typedef struct Node {
    int kind; /* 0 = leaf, 1 = bisect, 2 = symPrune */
    QR s0;
    int useQuad;
    int dim;
    QR cut;
    struct Node *l, *r;
    int symA, symB;
} Node;

typedef struct {
    int slot;
    QR aDih;
    QR cLin;
    int symMode; /* 0 = none, 1 = [(1, 2)], 2 = [(2, 1)] */
    int max_leaves;
    int leaves, ord0, quad, syms, max_depth, failed;
} SolverCtx;

static Node *solve_rec(SolverCtx *ctx, const QR lo[6], const QR hi[6], int depth) {
    if (ctx->failed) return NULL;
    if (ctx->symMode == 1 && qrLt(hi[2], lo[1])) {
        ctx->syms++;
        Node *n = calloc(1, sizeof(Node));
        n->kind = 2; n->symA = 1; n->symB = 2;
        return n;
    }
    if (ctx->symMode == 2 && qrLt(hi[1], lo[2])) {
        ctx->syms++;
        Node *n = calloc(1, sizeof(Node));
        n->kind = 2; n->symA = 2; n->symB = 1;
        return n;
    }
    QR s0 = (ctx->cLin.n == 0) ? make_qr(16, 1) : pick_s0(ctx->slot, lo, hi);
    LeafEval ev = eval_leaf_exact_adih(ctx->slot, ctx->aDih, ctx->cLin, s0, lo, hi);
    if (ev.ok0 || ev.okq) {
        ctx->leaves++;
        if (ev.ok0) ctx->ord0++; else ctx->quad++;
        if (depth > ctx->max_depth) ctx->max_depth = depth;
        if (ctx->leaves > ctx->max_leaves) { ctx->failed = 1; return NULL; }
        Node *n = calloc(1, sizeof(Node));
        n->kind = 0; n->s0 = s0; n->useQuad = ev.ok0 ? 0 : 1;
        return n;
    }
    if (depth >= 18) { ctx->failed = 1; return NULL; }

    int best_d = -1;
    double best_sc = -1.0;
    for (int d = 0; d < 6; d++) {
        if (!qrLt(lo[d], hi[d])) continue;
        if (ev.g_score[d] > best_sc) { best_sc = ev.g_score[d]; best_d = d; }
    }
    if (best_d < 0) { ctx->failed = 1; return NULL; }

    QR cut = clean_mid_cut(lo[best_d], hi[best_d]);
    QR loL[6], hiL[6], loR[6], hiR[6];
    memcpy(loL, lo, sizeof(loL)); memcpy(hiL, hi, sizeof(hiL));
    memcpy(loR, lo, sizeof(loR)); memcpy(hiR, hi, sizeof(hiR));
    hiL[best_d] = cut;
    loR[best_d] = cut;

    Node *left = solve_rec(ctx, loL, hiL, depth + 1);
    Node *right = solve_rec(ctx, loR, hiR, depth + 1);
    if (ctx->failed || !left || !right) return NULL;

    Node *n = calloc(1, sizeof(Node));
    n->kind = 1; n->dim = best_d; n->cut = cut; n->l = left; n->r = right;
    return n;
}

static void print_qr_json(QR q) {
    printf("[%lld,%llu]", (long long)q.n, (unsigned long long)q.d);
}

static void print_tree_json(const Node *n) {
    if (n->kind == 0) {
        printf("[\"L\","); print_qr_json(n->s0); printf(",%d]", n->useQuad);
    } else if (n->kind == 2) {
        printf("[\"S\",%d,%d]", n->symA, n->symB);
    } else {
        printf("[\"B\",%d,", n->dim); print_qr_json(n->cut); printf(",");
        print_tree_json(n->l); printf(","); print_tree_json(n->r); printf("]");
    }
}

static void free_tree(Node *n) {
    if (!n) return;
    if (n->kind == 1) { free_tree(n->l); free_tree(n->r); }
    free(n);
}

typedef struct {
    const char *name;
    const char *wave;
    int slot;
    QR aDih;
    QR cLin;
    QR lo[6], hi[6];
    int symMode; /* 0 = none, 1 = [(1,2)], 2 = [(2,1)] */
    int useADihApi; /* 0 = checkFermatTree, 1 = checkFermatTreeADih */
    const char *outRelDir; /* NULL => default LpCompact/<wave> */
    const char *outNs;     /* NULL => default Kepler.Nli.LpCompact.<wave> */
    const char *modName;   /* NULL => default Cert_R3_<name> */
} TargetSpec;

int main(int argc, char **argv) {
    int json_mode = 0, nextwave_mode = 0, w3_y4_3_mode = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--json") == 0) json_mode = 1;
        if (strcmp(argv[i], "--nextwave") == 0) nextwave_mode = 1;
        if (strcmp(argv[i], "--w3-y4-3") == 0) w3_y4_3_mode = 1;
    }
    init_base_polys();
    g_p1  = malloc(sizeof(IQ) * NGRID);
    g_p2  = malloc(sizeof(IQ) * NGRID);
    g_p3  = malloc(sizeof(IQ) * NGRID);
    g_pin = malloc(sizeof(IQ) * NGRID);
    g_p   = malloc(sizeof(IQ) * NGRID);
    g_q0  = malloc(sizeof(IQ) * NGRID);
    g_q1  = malloc(sizeof(IQ) * NGRID);
    g_tot = malloc(sizeof(IQ) * NGRID);
    g_tmp = malloc(sizeof(IQ) * NGRID);

    /* Exact low-denominator rationals bracketing 2, 2.25, 2.26, 2.52, sqrt(8), 3.01 */
    const QR q0    = make_qr(0, 1);
    const QR q2    = make_qr(2, 1);
    const QR q225  = make_qr(9, 4);
    const QR q226  = make_qr(113, 50);
    const QR q252  = make_qr(63, 25);
    const QR q301  = make_qr(301, 100);
    const QR qS8Lo = make_qr(113137, 40000);
    const QR qS8Hi = make_qr(56569, 20000);

    /* Quick self-test against `NegCtl.lean`'s `bPos79` and `bPos3296`! */
    {
        QR loT[6] = { make_qr(2,1), make_qr(2,1), make_qr(2,1), make_qr(2,1), make_qr(63,25), make_qr(63,25) };
        QR hiT[6] = { make_qr(113,50), make_qr(113,50), make_qr(113,50), make_qr(113,50), make_qr(267,100), make_qr(267,100) };
        LeafEval ev = eval_leaf_exact_adih(1, q0, make_qr(-27, 100), make_qr(16, 1), loT, hiT);
        assert(ev.ok0 == 1);
        LeafEval evBad = eval_leaf_exact_adih(1, q0, make_qr(-1, 1), make_qr(16, 1), loT, hiT);
        assert(evBad.ok0 == 0 && evBad.okq == 0);
        QR q213 = make_qr(213, 100);
        QR lo32[6] = { q2, q2, q2, q2, q2, q2 };
        QR hi32[6] = { q213, q213, q213, q2, q213, q213 };
        LeafEval ev32 = eval_leaf_exact_adih(1, make_qr(313, 500), q0, make_qr(16, 1), lo32, hi32);
        assert(ev32.ok0 == 1);
        LeafEval ev32Bad = eval_leaf_exact_adih(1, make_qr(313, 500), make_qr(-1, 1), make_qr(16, 1), lo32, hi32);
        assert(ev32Bad.ok0 == 0 && ev32Bad.okq == 0);
    }

    const TargetSpec r3_targets[] = {
        { "C1_std6_uy2_6d", "W1", 0, q0, make_qr(-171, 1000),
          { q2, q2, q2, q2, q2, q2 }, { q252, q252, q252, q252, q252, q252 }, 1, 0, NULL, NULL, NULL },
        { "7931_uy2_6d_y5", "W2", 1, q0, make_qr(-27, 100),
          { q2, q2, q2, q2, q252, q252 }, { q252, q252, q252, q252, qS8Hi, qS8Hi }, 0, 0, NULL, NULL, NULL },
        { "7931_4d_252_252_y1ge226", "W2", 0, q0, make_qr(-37, 100),
          { q226, q2, q2, q2, q252, q252 }, { q252, q252, q252, q252, q252, q252 }, 1, 0, NULL, NULL, NULL },
        { "7931_4d_252_s8_y1ge226", "W2", 0, q0, make_qr(-37, 100),
          { q226, q2, q2, q2, q252, qS8Lo }, { q252, q252, q252, q252, q252, qS8Hi }, 0, 0, NULL, NULL, NULL },
        { "8248_uy2_6d_y4", "W2", 0, q0, make_qr(-6, 100),
          { q2, q2, q2, q252, q2, q2 }, { q252, q252, q252, qS8Hi, q252, q252 }, 1, 0, NULL, NULL, NULL },
        { "8248_uy2_5d_252", "W2", 1, q0, make_qr(-265, 1000),
          { q2, q2, q2, q252, q2, q2 }, { q252, q252, q252, q252, q252, q252 }, 0, 0, NULL, NULL, NULL },
        { "8248_uy2_5d_s8", "W2", 1, q0, make_qr(-265, 1000),
          { q2, q2, q2, qS8Lo, q2, q2 }, { q252, q252, q252, qS8Hi, q252, q252 }, 0, 0, NULL, NULL, NULL },
        { "7863_5d_y6le226", "W3", 1, q0, make_qr(-381, 1000),
          { q2, q2, q2, qS8Lo, q2, q2 }, { q252, q252, q252, qS8Hi, q252, q226 }, 0, 0, NULL, NULL, NULL },
        { "7863_5d_y2ge226_y6ge226", "W3", 1, q0, make_qr(-381, 1000),
          { q2, q226, q2, qS8Lo, q2, q226 }, { q252, q252, q252, qS8Hi, q252, q252 }, 0, 0, NULL, NULL, NULL }
    };

    const TargetSpec nextwave_targets[] = {
        /* #35 LP_SHARED_C1_225 (621 L -> 23 L, existing checkFermatTree!) */
        { "C1_225_uy2_6d", "W1", 0, q0, make_qr(-11, 50),
          { q2, q2, q2, q2, q2, q2 }, { q252, q252, q252, q225, q225, q225 }, 1, 0, NULL, NULL, NULL },
        /* #10 nliLp_3296257235 — 5D uy2_y5 on y4=2 with aDih=313/500, cLin=0 (51 L!) */
        { "3296_uy2_y5", "Tier1Diet", 1, make_qr(313, 500), q0,
          { q2, q2, q2, q2, q2, q2 }, { q252, q252, q252, q2, q252, q252 }, 0, 1,
          "lean/Kepler/Nli/Tier1Diet/L2Lp_3296", "Kepler.Nli.Tier1Diet.L2Lp_3296", "FermatUy2Y5" },
        /* #31 nliLp_1611600345x — 4D uy2_y4 on y5=y6=2 with aDih=0, cLin=0, symPairs=[(2,1)] (~10 L!) */
        { "1611_uy2_y4", "Tier1Diet", 0, q0, q0,
          { q2, q2, q2, q252, q2, q2 }, { q252, q252, q252, q301, q2, q2 }, 2, 1,
          "lean/Kepler/Nli/Tier1Diet/L2Lp_1611", "Kepler.Nli.Tier1Diet.L2Lp_1611", "FermatUy2Y4" }
    };

    const TargetSpec w3_y4_3_targets[] = {
        /* R2 Follow-up: 7863247282@y4=3 (`F54_pos_at_3`) retiring all 21 heavy 5451229371 shards */
        { "7863_y4_3_5d_y6le235", "W3", 1, q0, make_qr(-19, 50),
          { q2, q2, q2, make_qr(3, 1), q2, q2 }, { q252, q252, q252, make_qr(3, 1), q252, make_qr(47, 20) }, 0, 0, NULL, NULL, NULL },
        { "7863_y4_3_5d_y2ge222_y6ge235", "W3", 1, q0, make_qr(-19, 50),
          { q2, make_qr(111, 50), q2, make_qr(3, 1), q2, make_qr(47, 20) }, { q252, q252, q252, make_qr(3, 1), q252, q252 }, 0, 0, NULL, NULL, NULL }
    };

    const TargetSpec *targets = w3_y4_3_mode ? w3_y4_3_targets : (nextwave_mode ? nextwave_targets : r3_targets);
    const int ntargets = w3_y4_3_mode
        ? (int)(sizeof(w3_y4_3_targets) / sizeof(w3_y4_3_targets[0]))
        : (nextwave_mode
            ? (int)(sizeof(nextwave_targets) / sizeof(nextwave_targets[0]))
            : (int)(sizeof(r3_targets) / sizeof(r3_targets[0])));

    if (json_mode) printf("{\n  \"targets\": [\n");
    int total_leaves = 0;
    for (int i = 0; i < ntargets; i++) {
        clock_t t0 = clock();
        SolverCtx ctx = { targets[i].slot, targets[i].aDih, targets[i].cLin, targets[i].symMode, 1200, 0, 0, 0, 0, 0, 0 };
        Node *root = solve_rec(&ctx, targets[i].lo, targets[i].hi, 0);
        double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
        if (ctx.failed || !root) {
            fprintf(stderr, "FAILED target %s (leaves=%d)\n", targets[i].name, ctx.leaves);
            return 1;
        }
        total_leaves += ctx.leaves;
        fprintf(stderr, "%-30s [%s] L=%4d (ord0=%3d quad=%3d) sym=%2d d=%2d (%.3fs)\n",
                targets[i].name, targets[i].wave, ctx.leaves, ctx.ord0, ctx.quad, ctx.syms, ctx.max_depth, dt);
        if (json_mode) {
            const char *sym_s = (targets[i].symMode == 1) ? "[[1,2]]"
                              : (targets[i].symMode == 2) ? "[[2,1]]" : "[]";
            printf("    {\"name\":\"%s\",\"wave\":\"%s\",\"slot\":%d",
                   targets[i].name, targets[i].wave, targets[i].slot);
            if (targets[i].useADihApi) {
                printf(",\"useADih\":true,\"aDih\":"); print_qr_json(targets[i].aDih);
            }
            if (targets[i].outRelDir) printf(",\"outRelDir\":\"%s\"", targets[i].outRelDir);
            if (targets[i].outNs) printf(",\"outNs\":\"%s\"", targets[i].outNs);
            if (targets[i].modName) printf(",\"modName\":\"%s\"", targets[i].modName);
            printf(",\"cLin\":");
            print_qr_json(targets[i].cLin);
            printf(",\"symPairs\":%s,\"leaves\":%d,\"ord0\":%d,\"quad\":%d,\"lo\":[",
                   sym_s, ctx.leaves, ctx.ord0, ctx.quad);
            for (int d = 0; d < 6; d++) { if (d) printf(","); print_qr_json(targets[i].lo[d]); }
            printf("],\"hi\":[");
            for (int d = 0; d < 6; d++) { if (d) printf(","); print_qr_json(targets[i].hi[d]); }
            printf("],\"tree\":");
            print_tree_json(root);
            printf("}%s\n", (i + 1 < ntargets) ? "," : "");
        }
        free_tree(root);
    }
    if (json_mode) printf("  ]\n}\n");
    fprintf(stderr, "TOTAL FermatPoly leaves across all %d targets = %d\n", ntargets, total_leaves);
    return 0;
}
