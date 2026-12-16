/*
 * codegen/nli_rest_compact/fhb_m0_gen.c
 *
 * Bit-exact 2^56 Flat56 + FhbM0Core certificate generator for R5-PartB2:
 *   - 2 shared 0-atan 0-sqrt y1-derivative trees (V4-symmetric, rad2Gt2)
 *   - 8 FHBVYXZv2a m0 y1-pinned face trees (outer y1=2.52 + inner y1=2.605)
 *   - 8 QITNPEA5400790175a m0_M y1-pinned face trees (outer + inner)
 *   - 6 QITNPEA5400790175a m0_L y1-pinned face trees (outer + inner)
 *
 * Mirrors FlatCore.lean / Flat56Core.lean / FhbM0Core.lean bit-for-bit.
 * Usage:
 *   cc -O3 codegen/nli_rest_compact/fhb_m0_gen.c -lm -o /tmp/fhb_m0_gen
 *   /tmp/fhb_m0_gen codegen/nli_rest_compact/seeds/fhb_m0_r5b2_seeds.json
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <assert.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

static const i128 PS56 = ((i128)1) << 56;
static const i128 F_HALF_PI_LO = 113187804032455044LL;
static const i128 F_HALF_PI_HI = 113187804032455045LL;
static const i128 F_CAP2 = 46837436124653159LL;

typedef struct { i128 lo, hi; } FQI;
typedef struct { int64_t n; uint64_t d; } QR; /* n / (d + 1) */

static const FQI FQI0 = {0, 0};
static const FQI FQI1 = {((i128)1) << 56, ((i128)1) << 56};
static const FQI F_PI2    = {113187804032455044LL, 113187804032455045LL};
static const FQI F_PI4    = { 56593902016227522LL,  56593902016227523LL};
static const FQI F_8MM1   = {583424877518364384LL, 583424912509532049LL};
static const FQI F_4MM1PI = { 92854953177363685LL,  92854958754621464LL};
static const FQI F_GCHI0  = { 70255454806503499LL,  70255465132911015LL};
static const FQI F_GCHI1  = {  8968053024488273LL,   8968054909071502LL};

static inline i128 iFlDiv(i128 a, i128 b) {
    assert(b > 0);
    i128 q = a / b, r = a % b;
    if (r < 0) q -= 1;
    return q;
}
static inline i128 iClDiv(i128 a, i128 b) { return -iFlDiv(-a, b); }

static void mul_u128_u128(u128 a, u128 b, u128 *hi, u128 *lo) {
    uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64);
    uint64_t b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
    u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1, p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
    u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    *lo = (p00 & ((u128)UINT64_MAX)) | (mid << 64);
    *hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
}
static inline i128 mulFl56(i128 a, i128 b) {
    if (a == 0 || b == 0) return 0;
    int neg = 0; u128 ua, ub;
    if (a < 0) { neg ^= 1; ua = (u128)(-a); } else ua = (u128)a;
    if (b < 0) { neg ^= 1; ub = (u128)(-b); } else ub = (u128)b;
    u128 hi128, lo128; mul_u128_u128(ua, ub, &hi128, &lo128);
    u128 q = (lo128 >> 56) | (hi128 << (128 - 56));
    uint64_t rem = (uint64_t)(lo128 & (((u128)1 << 56) - 1));
    if (!neg) return (i128)q;
    return rem ? -(i128)(q + 1) : -(i128)q;
}
static inline i128 mulCl56(i128 a, i128 b) { return -mulFl56(-a, b); }

static i128 invFl56(i128 d) {
    assert(d > 0);
    u128 ud = (u128)d;
    u128 q1 = ((u128)1 << 56) / ud, r1 = ((u128)1 << 56) % ud;
    if (r1 < ((u128)1 << 72)) return (i128)((q1 << 56) + (r1 << 56) / ud);
    u128 q0 = 0, rem = r1;
    for (int i = 0; i < 56; i++) { rem <<= 1; q0 <<= 1; if (rem >= ud) { rem -= ud; q0 |= 1; } }
    return (i128)((q1 << 56) + q0);
}
static i128 invCl56(i128 d) {
    assert(d > 0);
    u128 ud = (u128)d;
    u128 q1 = ((u128)1 << 56) / ud, r1 = ((u128)1 << 56) % ud;
    u128 q0 = 0, rem = r1;
    if (r1 < ((u128)1 << 72)) { q0 = (r1 << 56) / ud; rem = (r1 << 56) % ud; }
    else { for (int i = 0; i < 56; i++) { rem <<= 1; q0 <<= 1; if (rem >= ud) { rem -= ud; q0 |= 1; } } }
    return (i128)((q1 << 56) + q0 + (rem != 0 ? 1 : 0));
}

static int cmp_q_den_2p168(u128 q, u128 d_hi, u128 d_lo) {
    u128 p1_hi, p1_lo; mul_u128_u128(q, d_lo, &p1_hi, &p1_lo);
    if (d_hi > 0 && q > (((u128)1 << 41) / d_hi + 1)) return 1;
    u128 tot_hi = q * d_hi + p1_hi, target_hi = (u128)1 << 40;
    if (tot_hi < target_hi) return -1;
    if (tot_hi > target_hi) return 1;
    return (p1_lo == 0) ? 0 : 1;
}
static void atanFirst_div(u128 r_abs, i128 *fl, i128 *cl) {
    u128 sq_hi, sq_lo; mul_u128_u128(r_abs, r_abs, &sq_hi, &sq_lo);
    u128 b112 = (u128)1 << 112, d_lo = sq_lo + b112, d_hi = sq_hi + (d_lo < sq_lo ? 1 : 0);
    u128 lo = 0, hi = (u128)1 << 56;
    while (lo < hi) {
        u128 mid = (lo + hi + 1) >> 1;
        if (cmp_q_den_2p168(mid, d_hi, d_lo) <= 0) lo = mid; else hi = mid - 1;
    }
    *fl = (i128)lo;
    *cl = (cmp_q_den_2p168(lo, d_hi, d_lo) == 0) ? (i128)lo : (i128)(lo + 1);
}

static inline int fqiIsZero(FQI a) { return a.lo == 0 && a.hi == 0; }
static inline FQI fAdd(FQI a, FQI b) {
    if (fqiIsZero(a)) return b;
    if (fqiIsZero(b)) return a;
    return (FQI){ a.lo + b.lo, a.hi + b.hi };
}
static inline FQI fNeg(FQI a) { return (FQI){ -a.hi, -a.lo }; }
static inline FQI fSub(FQI a, FQI b) {
    if (fqiIsZero(b)) return a;
    if (fqiIsZero(a)) return fNeg(b);
    return (FQI){ a.lo - b.hi, a.hi - b.lo };
}
static inline FQI fDbl(FQI a) { return (FQI){ a.lo + a.lo, a.hi + a.hi }; }
static inline i128 fIabs(FQI a) { return (a.hi <= -a.lo) ? -a.lo : a.hi; }
static inline i128 fMulUp(i128 w, i128 x) { return (w == 0 || x == 0) ? 0 : mulCl56(w, x); }
static inline FQI fMul(FQI a, FQI b) {
    if (fqiIsZero(a) || fqiIsZero(b)) return FQI0;
    if (b.lo >= 0) {
        if (a.lo >= 0) return (FQI){ mulFl56(a.lo, b.lo), mulCl56(a.hi, b.hi) };
        if (a.hi <= 0) return (FQI){ mulFl56(a.lo, b.hi), mulCl56(a.hi, b.lo) };
        return (FQI){ mulFl56(a.lo, b.hi), mulCl56(a.hi, b.hi) };
    } else if (b.hi <= 0) {
        if (a.lo >= 0) return (FQI){ mulFl56(a.hi, b.lo), mulCl56(a.lo, b.hi) };
        if (a.hi <= 0) return (FQI){ mulFl56(a.hi, b.hi), mulCl56(a.lo, b.lo) };
        return (FQI){ mulFl56(a.hi, b.lo), mulCl56(a.lo, b.lo) };
    } else {
        if (a.lo >= 0) return (FQI){ mulFl56(a.hi, b.lo), mulCl56(a.hi, b.hi) };
        if (a.hi <= 0) return (FQI){ mulFl56(a.lo, b.hi), mulCl56(a.lo, b.lo) };
        i128 p1 = mulFl56(a.lo, b.hi), p2 = mulFl56(a.hi, b.lo);
        i128 q1 = mulCl56(a.lo, b.lo), q2 = mulCl56(a.hi, b.hi);
        return (FQI){ p1 < p2 ? p1 : p2, q1 > q2 ? q1 : q2 };
    }
}
static inline FQI fInvPos(FQI a) { return (FQI){ invFl56(a.hi), invCl56(a.lo) }; }
static inline FQI fPackQR(QR q) {
    i128 den = (i128)q.d + 1, num = (i128)q.n * PS56;
    return (FQI){ iFlDiv(num, den), iClDiv(num, den) };
}
static inline i128 fPackQRUp(QR q) {
    i128 den = (i128)q.d + 1, num = (i128)q.n * PS56;
    return iClDiv(num, den);
}

static const FQI ATAN_COEF[10] = {
    {72057594037927936LL, 72057594037927936LL}, {24019198012642645LL, 24019198012642646LL},
    {14411518807585587LL, 14411518807585588LL}, {10293942005418276LL, 10293942005418277LL},
    {8006399337547548LL, 8006399337547549LL},   {6550690367084357LL, 6550690367084358LL},
    {5542891849071379LL, 5542891849071380LL},   {4803839602528529LL, 4803839602528530LL},
    {4238682002231055LL, 4238682002231056LL},   {3792504949364628LL, 3792504949364629LL}
};
static FQI fAtanPoly(int k, int m, FQI U) {
    if (m == 0) return FQI0;
    return fAdd(ATAN_COEF[k < 10 ? k : 9], fMul(fNeg(U), fAtanPoly(k + 1, m - 1, U)));
}
static i128 fAtanLoPoly(i128 s) { FQI S = {s, s}; return fMul(S, fAtanPoly(0, 10, fMul(S, S))).lo; }
static i128 fAtanHiPoly(i128 s) { FQI S = {s, s}; return fMul(S, fAtanPoly(0, 9, fMul(S, S))).hi; }
static i128 fAtanLoPt(i128 q) {
    if (PS56 <= q) return F_HALF_PI_LO - fAtanHiPoly(invCl56(q));
    if (0 <= q) return fAtanLoPoly(q);
    if (-PS56 <= q) return -fAtanHiPoly(-q);
    return fAtanLoPoly(invFl56(-q)) - F_HALF_PI_HI;
}
static i128 fAtanHiPt(i128 q) {
    if (PS56 <= q) return F_HALF_PI_HI - fAtanLoPoly(invFl56(q));
    if (0 <= q) return fAtanHiPoly(q);
    if (-PS56 <= q) return -fAtanLoPoly(-q);
    return fAtanHiPoly(invCl56(-q)) - F_HALF_PI_LO;
}
static FQI fAtanValue(FQI V) { return (FQI){ fAtanLoPt(V.lo), fAtanHiPt(V.hi) }; }
static int fAtanClassOK(FQI V) { return (-PS56 < V.lo && V.hi < PS56) || V.hi < -PS56 || PS56 < V.lo; }
static FQI fAtanFirst(FQI V) {
    i128 R = fIabs(V), lo, dummy, hi;
    atanFirst_div((u128)R, &lo, &dummy);
    u128 rmin = 0;
    if (!(V.lo <= 0 && 0 <= V.hi)) {
        u128 a = (u128)(V.lo < 0 ? -V.lo : V.lo), b = (u128)(V.hi < 0 ? -V.hi : V.hi);
        rmin = a < b ? a : b;
    }
    atanFirst_div(rmin, &dummy, &hi);
    return (FQI){ lo, hi };
}
static FQI fCapTight(FQI VB) {
    i128 R = fIabs(VB);
    i128 r2 = (VB.lo <= 0 && 0 <= VB.hi) ? 0 :
              (0 <= VB.lo ? mulFl56(VB.lo, VB.lo) : mulFl56(VB.hi, VB.hi));
    i128 b;
    if (R <= PS56) {
        i128 den = mulFl56(PS56 + mulFl56(R, R), PS56 + r2);
        u128 hi, lo; mul_u128_u128((u128)(2 * R), (u128)PS56, &hi, &lo);
        i128 q = iClDiv((i128)lo, den);
        b = q < F_CAP2 ? q : F_CAP2;
    } else {
        i128 q = invCl56(PS56 + r2);
        b = q < F_CAP2 ? q : F_CAP2;
    }
    return (FQI){ -b, b };
}

typedef struct { FQI c[6]; i128 w[6]; int a[6]; } FlatBox;
typedef struct { FQI v; FQI g[6]; FQI e[6][6]; int isConst; } Jet;

static inline Jet jConst(FQI v) { Jet r; memset(&r, 0, sizeof(r)); r.v = v; r.isConst = 1; return r; }
static inline Jet jCoord(const FlatBox *box, int k) {
    Jet r; memset(&r, 0, sizeof(r)); r.v = box->c[k]; if (box->a[k]) r.g[k] = FQI1; return r;
}
static inline i128 jRowSum(const FlatBox *box, const Jet *X, int i) {
    i128 s = 0; for (int j = 0; j < 6; j++) if (box->a[j]) s += fMulUp(box->w[j], fIabs(X->e[i][j])); return s;
}
static inline i128 jInfl(const FlatBox *box, const Jet *X) {
    if (X->isConst) return 0;
    i128 s1 = 0, s2 = 0;
    for (int i = 0; i < 6; i++) if (box->a[i]) {
        s1 += fMulUp(box->w[i], fIabs(X->g[i]));
        s2 += fMulUp(box->w[i], jRowSum(box, X, i));
    }
    return s1 + iClDiv(s2, 2);
}
static inline FQI jVB(const FlatBox *box, const Jet *X) {
    if (X->isConst) return X->v;
    i128 infl = jInfl(box, X);
    return (FQI){ X->v.lo - infl, X->v.hi + infl };
}
static inline void jPB(const FlatBox *box, const Jet *X, FQI p[6]) {
    for (int i = 0; i < 6; i++) {
        if (X->isConst || !box->a[i]) p[i] = FQI0;
        else { i128 s = jRowSum(box, X, i); p[i] = (FQI){ X->g[i].lo - s, X->g[i].hi + s }; }
    }
}
static Jet jAdd(const FlatBox *box, const Jet *A, const Jet *B) {
    if (A->isConst && B->isConst) return jConst(fAdd(A->v, B->v));
    if (B->isConst) { Jet r = *A; r.v = fAdd(A->v, B->v); return r; }
    if (A->isConst) { Jet r = *B; r.v = fAdd(A->v, B->v); return r; }
    Jet r; memset(&r, 0, sizeof(r)); r.v = fAdd(A->v, B->v);
    for (int i = 0; i < 6; i++) if (box->a[i]) {
        r.g[i] = fAdd(A->g[i], B->g[i]);
        for (int j = 0; j <= i; j++) if (box->a[j]) r.e[i][j] = r.e[j][i] = fAdd(A->e[i][j], B->e[i][j]);
    }
    return r;
}
static Jet jSub(const FlatBox *box, const Jet *A, const Jet *B) {
    if (A->isConst && B->isConst) return jConst(fSub(A->v, B->v));
    if (B->isConst) { Jet r = *A; r.v = fSub(A->v, B->v); return r; }
    Jet r; memset(&r, 0, sizeof(r)); r.v = fSub(A->v, B->v);
    for (int i = 0; i < 6; i++) if (box->a[i]) {
        r.g[i] = fSub(A->g[i], B->g[i]);
        for (int j = 0; j <= i; j++) if (box->a[j]) r.e[i][j] = r.e[j][i] = fSub(A->e[i][j], B->e[i][j]);
    }
    return r;
}
static Jet jMulK(const FlatBox *box, const Jet *A, FQI c) {
    Jet r; memset(&r, 0, sizeof(r)); r.v = fMul(A->v, c);
    for (int i = 0; i < 6; i++) if (box->a[i]) {
        r.g[i] = fMul(c, A->g[i]);
        for (int j = 0; j <= i; j++) if (box->a[j]) r.e[i][j] = r.e[j][i] = fMul(c, A->e[i][j]);
    }
    return r;
}
static Jet jSqr(const FlatBox *box, const Jet *A) {
    if (A->isConst) return jConst(fMul(A->v, A->v));
    FQI VA = jVB(box, A); FQI PA[6]; jPB(box, A, PA);
    Jet r; memset(&r, 0, sizeof(r)); r.v = fMul(A->v, A->v);
    for (int i = 0; i < 6; i++) if (box->a[i]) {
        r.g[i] = fDbl(fMul(A->v, A->g[i]));
        for (int j = 0; j <= i; j++) if (box->a[j])
            r.e[i][j] = r.e[j][i] = fDbl(fAdd(fMul(VA, A->e[i][j]), fMul(PA[i], PA[j])));
    }
    return r;
}
static Jet jMul(const FlatBox *box, const Jet *A, const Jet *B) {
    if (A->isConst && B->isConst) return jConst(fMul(A->v, B->v));
    if (B->isConst) return jMulK(box, A, B->v);
    if (A->isConst) return jMulK(box, B, A->v);
    FQI VA = jVB(box, A), VB = jVB(box, B);
    FQI PA[6], PB[6]; jPB(box, A, PA); jPB(box, B, PB);
    Jet r; memset(&r, 0, sizeof(r)); r.v = fMul(A->v, B->v);
    for (int i = 0; i < 6; i++) if (box->a[i]) {
        r.g[i] = fAdd(fMul(A->v, B->g[i]), fMul(B->v, A->g[i]));
        for (int j = 0; j <= i; j++) if (box->a[j]) {
            FQI t1 = fAdd(fMul(VA, B->e[i][j]), fMul(PB[i], PA[j]));
            FQI t2 = fAdd(fMul(VB, A->e[i][j]), fMul(PA[i], PB[j]));
            r.e[i][j] = r.e[j][i] = fAdd(t1, t2);
        }
    }
    return r;
}
static Jet jUnary(const FlatBox *box, const Jet *A, FQI uV, FQI uFv, FQI uFb, FQI uSb) {
    if (A->isConst) return jConst(uV);
    FQI PA[6]; jPB(box, A, PA);
    Jet r; memset(&r, 0, sizeof(r)); r.v = uV;
    for (int i = 0; i < 6; i++) if (box->a[i]) {
        r.g[i] = fMul(uFv, A->g[i]);
        for (int j = 0; j <= i; j++) if (box->a[j])
            r.e[i][j] = r.e[j][i] = fAdd(fMul(fMul(uSb, PA[j]), PA[i]), fMul(uFb, A->e[i][j]));
    }
    return r;
}
static int jInvPos(const FlatBox *box, const Jet *A, Jet *out) {
    if (A->isConst) { if (A->v.lo <= 0) return 0; *out = jConst(fInvPos(A->v)); return 1; }
    FQI VB = jVB(box, A);
    if (A->v.lo <= 0 || VB.lo <= 0) return 0;
    FQI invV = fInvPos(A->v), invB = fInvPos(VB), invB2 = fMul(invB, invB);
    *out = jUnary(box, A, invV, fNeg(fMul(invV, invV)), fNeg(invB2), fDbl(fMul(invB2, invB)));
    return 1;
}
static int jAtan(const FlatBox *box, const Jet *A, Jet *out) {
    if (!fAtanClassOK(A->v)) return 0;
    FQI VB = jVB(box, A);
    *out = jUnary(box, A, fAtanValue(A->v), fAtanFirst(A->v), fAtanFirst(VB), fCapTight(VB));
    return 1;
}
static int jSqrt(const FlatBox *box, const Jet *A, int64_t s_out[4], Jet *out) {
    FQI VB = jVB(box, A);
    if (A->v.lo <= 0 || VB.lo <= 0) return 0;
    double scale = (double)PS56;
    int64_t q0 = (int64_t)floor(sqrt((double)A->v.lo / scale) * 1e12) - 4;
    int64_t q1 = (int64_t)ceil(sqrt((double)A->v.hi / scale) * 1e12) + 4;
    int64_t q2 = (int64_t)floor(sqrt((double)VB.lo / scale) * 1e12) - 4;
    int64_t q3 = (int64_t)ceil(sqrt((double)VB.hi / scale) * 1e12) + 4;
    if (q0 <= 0 || q2 <= 0) return 0;
    i128 s0 = iFlDiv((i128)q0 * PS56, 1000000000000LL);
    i128 s1 = iClDiv((i128)q1 * PS56, 1000000000000LL);
    i128 s2 = iFlDiv((i128)q2 * PS56, 1000000000000LL);
    i128 s3 = iClDiv((i128)q3 * PS56, 1000000000000LL);
    u128 h1, l1, h2, l2;
    mul_u128_u128((u128)s0, (u128)s0, &h1, &l1); mul_u128_u128((u128)A->v.lo, (u128)PS56, &h2, &l2);
    if (h1 > h2 || (h1 == h2 && l1 > l2)) { q0 -= 10; s0 = iFlDiv((i128)q0 * PS56, 1000000000000LL); }
    mul_u128_u128((u128)A->v.hi, (u128)PS56, &h1, &l1); mul_u128_u128((u128)s1, (u128)s1, &h2, &l2);
    if (h1 > h2 || (h1 == h2 && l1 > l2)) { q1 += 10; s1 = iClDiv((i128)q1 * PS56, 1000000000000LL); }
    mul_u128_u128((u128)s2, (u128)s2, &h1, &l1); mul_u128_u128((u128)VB.lo, (u128)PS56, &h2, &l2);
    if (h1 > h2 || (h1 == h2 && l1 > l2)) { q2 -= 10; s2 = iFlDiv((i128)q2 * PS56, 1000000000000LL); }
    mul_u128_u128((u128)VB.hi, (u128)PS56, &h1, &l1); mul_u128_u128((u128)s3, (u128)s3, &h2, &l2);
    if (h1 > h2 || (h1 == h2 && l1 > l2)) { q3 += 10; s3 = iClDiv((i128)q3 * PS56, 1000000000000LL); }
    if (s0 <= 0 || s2 <= 0 || s0 > s1 || s2 > s3) return 0;
    /* Final strict check matching fSqrtBracket56 */
    mul_u128_u128((u128)s0, (u128)s0, &h1, &l1); mul_u128_u128((u128)A->v.lo, (u128)PS56, &h2, &l2);
    if (h1 > h2 || (h1 == h2 && l1 > l2)) return 0;
    mul_u128_u128((u128)A->v.hi, (u128)PS56, &h1, &l1); mul_u128_u128((u128)s1, (u128)s1, &h2, &l2);
    if (h1 > h2 || (h1 == h2 && l1 > l2)) return 0;
    mul_u128_u128((u128)s2, (u128)s2, &h1, &l1); mul_u128_u128((u128)VB.lo, (u128)PS56, &h2, &l2);
    if (h1 > h2 || (h1 == h2 && l1 > l2)) return 0;
    mul_u128_u128((u128)VB.hi, (u128)PS56, &h1, &l1); mul_u128_u128((u128)s3, (u128)s3, &h2, &l2);
    if (h1 > h2 || (h1 == h2 && l1 > l2)) return 0;
    FQI uV = {s0, s1}, uB = {s2, s3};
    FQI twoV1 = fDbl(uV), twoV2 = fDbl(uB), twoVB = fDbl(VB);
    if (twoV1.lo <= 0 || twoV2.lo <= 0 || twoVB.lo <= 0) return 0;
    FQI uFv = fInvPos(twoV1), uFb = fInvPos(twoV2), uSb = fNeg(fMul(uFb, fInvPos(twoVB)));
    *out = jUnary(box, A, uV, uFv, uFb, uSb);
    s_out[0] = q0; s_out[1] = q1; s_out[2] = q2; s_out[3] = q3;
    return 1;
}

typedef struct { QR gQ; int lm[6]; QR cC; } RestCfg;

static Jet jDx4(const FlatBox *box, const Jet x[6], const Jet *S,
                int i1, int i2, int i3, int i4, int i5, int i6) {
    Jet c2 = jConst((FQI){2*PS56, 2*PS56}), c3 = jConst((FQI){3*PS56, 3*PS56});
    Jet t0 = jSub(box, &x[i5], &x[i3]), t1 = jSub(box, &x[i2], &x[i6]), t2 = jMul(box, &t0, &t1);
    Jet t3 = jMul(box, &x[i1], &c2), t4 = jSub(box, S, &t3);
    Jet t5 = jMul(box, &x[i4], &c3), t6 = jSub(box, &t4, &t5), t7 = jMul(box, &x[i1], &t6);
    return jAdd(box, &t2, &t7);
}
static Jet jUps(const FlatBox *box, const Jet *xa, const Jet *xb, const Jet *xc) {
    Jet c4 = jConst((FQI){4*PS56, 4*PS56});
    Jet s = jAdd(box, xa, xb), amb = jSub(box, &s, xc);
    Jet ab = jMul(box, xa, xb), ab4 = jMul(box, &ab, &c4), amb2 = jSqr(box, &amb);
    return jSub(box, &ab4, &amb2);
}
static int jDihFromDx4(const FlatBox *box, const Jet *yEdge, const Jet *dx4, const Jet *twoSD, int sm, Jet *out) {
    Jet c0 = jConst(FQI0), c1 = jConst(FQI1), pi2 = jConst(F_PI2), pi4 = jConst(F_PI4);
    Jet ndx = jSub(box, &c0, dx4), den = jMul(box, yEdge, twoSD), iden;
    if (!jInvPos(box, &den, &iden)) return 0;
    Jet t = jMul(box, &ndx, &iden);
    if (sm == 0) {
        Jet at; if (!jAtan(box, &t, &at)) return 0;
        *out = jAdd(box, &pi2, &at); return 1;
    } else if (sm == 1) {
        Jet tp = jAdd(box, &t, &c1), tm = jSub(box, &c1, &t), itm;
        if (!jInvPos(box, &tm, &itm)) return 0;
        Jet u = jMul(box, &tp, &itm), at;
        if (!jAtan(box, &u, &at)) return 0;
        *out = jAdd(box, &pi4, &at); return 1;
    } else {
        Jet tm = jSub(box, &t, &c1), tp = jAdd(box, &t, &c1), itp;
        if (!jInvPos(box, &tp, &itp)) return 0;
        Jet u = jMul(box, &tm, &itp), at;
        if (!jAtan(box, &u, &at)) return 0;
        Jet p3 = jAdd(box, &pi2, &pi4);
        *out = jAdd(box, &p3, &at); return 1;
    }
}
static int eval_delta(const FlatBox *box, const Jet x[6], int64_t out_s[4], Jet *sqD, Jet *twoSqD) {
    Jet c2 = jConst((FQI){2*PS56, 2*PS56}), c4 = jConst((FQI){4*PS56, 4*PS56});
    Jet s12 = jAdd(box, &x[1], &x[2]), a1 = jSub(box, &s12, &x[3]);
    Jet s02 = jAdd(box, &x[0], &x[2]), a2 = jSub(box, &s02, &x[4]);
    Jet s01 = jAdd(box, &x[0], &x[1]), a3 = jSub(box, &s01, &x[5]);
    Jet x04 = jMul(box, &x[0], &c4), x12 = jMul(box, &x[1], &x[2]), p35 = jMul(box, &x04, &x12);
    Jet a1s = jSqr(box, &a1), xa1 = jMul(box, &x[0], &a1s), p38 = jSub(box, &p35, &xa1);
    Jet a2s = jSqr(box, &a2), xa2 = jMul(box, &x[1], &a2s), p41 = jSub(box, &p38, &xa2);
    Jet a3s = jSqr(box, &a3), xa3 = jMul(box, &x[2], &a3s), p44 = jSub(box, &p41, &xa3);
    Jet a12 = jMul(box, &a1, &a2), a123 = jMul(box, &a12, &a3), D = jAdd(box, &p44, &a123);
    if (!jSqrt(box, &D, out_s, sqD)) return 0;
    *twoSqD = jMul(box, sqD, &c2);
    return 1;
}
static Jet diffC_eval(const FlatBox *box, const RestCfg *cfg, const Jet y[6], int axis, int k) {
    Jet gQ = jConst(fPackQR(cfg->gQ)), h02 = jConst(fPackQR((QR){63, 24}));
    Jet gchi0 = jConst(F_GCHI0), gchi1 = jConst(F_GCHI1), c4m = jConst(F_4MM1PI);
    int lmk = cfg->lm[k], lma = cfg->lm[axis];
    if (lmk && lma) {
        Jet t0 = jMul(box, &gchi0, &gQ), t1 = jSub(box, &y[k], &y[axis]);
        return jMul(box, &t0, &t1);
    } else if (!lmk && !lma) {
        Jet t0 = jMul(box, &c4m, &gQ), t1 = jSub(box, &y[k], &y[axis]);
        return jMul(box, &t0, &t1);
    } else if (!lmk && lma) {
        Jet t0 = jSub(box, &y[k], &y[axis]), t1 = jMul(box, &gchi0, &t0);
        Jet t2 = jMul(box, &gchi1, &y[axis]), t3 = jSub(box, &y[k], &h02), t4 = jMul(box, &t2, &t3);
        Jet t5 = jAdd(box, &t1, &t4);
        return jMul(box, &gQ, &t5);
    } else {
        Jet t0 = jSub(box, &y[k], &y[axis]), t1 = jMul(box, &gchi0, &t0);
        Jet t2 = jMul(box, &gchi1, &y[k]), t3 = jSub(box, &h02, &y[axis]), t4 = jMul(box, &t2, &t3);
        Jet t5 = jAdd(box, &t1, &t4);
        return jMul(box, &gQ, &t5);
    }
}
static int eval_rest_deriv(const FlatBox *box, const RestCfg *cfg, int axis,
                           int *out_tag, int *out_has_sqrt, int64_t out_s[4], Jet *out_root) {
    static const int TBL[6][9] = {
        {3, 1,5, 2,4, 2,4, 1,5}, {4, 0,5, 2,3, 2,3, 0,5}, {5, 0,4, 1,3, 1,3, 0,4},
        {0, 1,2, 5,4, 4,5, 2,1}, {1, 0,2, 5,3, 3,5, 2,0}, {2, 0,1, 4,3, 3,4, 1,0}
    };
    Jet y[6], x[6];
    for (int i = 0; i < 6; i++) { y[i] = jCoord(box, i); x[i] = jSqr(box, &y[i]); }
    Jet s01 = jAdd(box, &x[0], &x[1]), s012 = jAdd(box, &s01, &x[2]);
    Jet s34 = jAdd(box, &x[3], &x[4]), s345 = jAdd(box, &s34, &x[5]);
    Jet S = jAdd(box, &s012, &s345);
    Jet sqD = jConst(FQI0), twoSqD = jConst(FQI0);
    int needSqrt = cfg->lm[axis];
    *out_has_sqrt = needSqrt;
    if (needSqrt) {
        if (!eval_delta(box, x, out_s, &sqD, &twoSqD)) return 0;
    } else {
        out_s[0] = out_s[1] = out_s[2] = out_s[3] = 0;
    }
    Jet dx[6];
    dx[0] = jDx4(box, x, &S, 3,2,4,0,5,1); dx[1] = jDx4(box, x, &S, 4,0,5,1,3,2);
    dx[2] = jDx4(box, x, &S, 5,0,4,2,3,1); dx[3] = jDx4(box, x, &S, 0,1,2,3,4,5);
    dx[4] = jDx4(box, x, &S, 1,2,0,4,5,3); dx[5] = jDx4(box, x, &S, 2,0,1,5,3,4);
    int opp=TBL[axis][0], a1=TBL[axis][1], a2=TBL[axis][2], da1=TBL[axis][3], da2=TBL[axis][4];
    int b1=TBL[axis][5], b2=TBL[axis][6], db1=TBL[axis][7], db2=TBL[axis][8];
    Jet dOpp = diffC_eval(box, cfg, y, axis, opp);
    Jet dA1  = diffC_eval(box, cfg, y, axis, a1), dA2 = diffC_eval(box, cfg, y, axis, a2);
    Jet dB1  = diffC_eval(box, cfg, y, axis, b1), dB2 = diffC_eval(box, cfg, y, axis, b2);
    Jet upsA = jUps(box, &x[axis], &x[a1], &x[a2]), upsB = jUps(box, &x[axis], &x[b1], &x[b2]);
    Jet iUpsA, iUpsB;
    if (!jInvPos(box, &upsA, &iUpsA)) return 0;
    if (!jInvPos(box, &upsB, &iUpsB)) return 0;
    QR g12q = { cfg->gQ.n, (cfg->gQ.d + 1) * 12 - 1 };
    Jet g12 = jConst(fPackQR(g12q)), c2 = jConst((FQI){2*PS56, 2*PS56});
    Jet r0 = jMul(box, &y[axis], &dx[axis]), r1 = jMul(box, &r0, &g12);
    Jet r2 = jMul(box, &dOpp, &y[opp]), r3 = jMul(box, &r2, &c2), r4 = jAdd(box, &r1, &r3);
    Jet r5 = jMul(box, &dA1, &y[a1]), r6 = jMul(box, &r5, &dx[da1]);
    Jet r7 = jMul(box, &dA2, &y[a2]), r8 = jMul(box, &r7, &dx[da2]);
    Jet r9 = jAdd(box, &r6, &r8), r11 = jMul(box, &r9, &iUpsA), r12 = jMul(box, &r11, &c2);
    Jet r13 = jSub(box, &r4, &r12);
    Jet r14 = jMul(box, &dB1, &y[b1]), r15 = jMul(box, &r14, &dx[db1]);
    Jet r16 = jMul(box, &dB2, &y[b2]), r17 = jMul(box, &r16, &dx[db2]);
    Jet r18 = jAdd(box, &r15, &r17), r20 = jMul(box, &r18, &iUpsB), r21 = jMul(box, &r20, &c2);
    Jet alg = jSub(box, &r13, &r21);
    if (!needSqrt) { *out_tag = 0; *out_root = alg; return 1; }
    int ok = 0, best_sm = 0; i128 best_w = 0; Jet best_d;
    for (int sm = 0; sm < 3; sm++) {
        Jet dih;
        if (jDihFromDx4(box, &y[axis], &dx[opp], &twoSqD, sm, &dih)) {
            i128 w = (dih.v.hi - dih.v.lo) + jInfl(box, &dih);
            if (!ok || w < best_w) { best_w = w; best_sm = sm; best_d = dih; ok = 1; }
        }
    }
    if (!ok) return 0;
    Jet negG = jConst(fPackQR((QR){-cfg->gQ.n, cfg->gQ.d})), gchi1 = jConst(F_GCHI1);
    Jet u1 = jMul(box, &gchi1, &negG), u2 = jMul(box, &sqD, &best_d), u3 = jMul(box, &u2, &u1);
    *out_tag = best_sm; *out_root = jAdd(box, &alg, &u3); return 1;
}
static int eval_rest_gamma4(const FlatBox *box, const RestCfg *cfg,
                            int *out_sig, int *out_has_sqrt, int64_t out_s[4], Jet *out_root) {
    static const int P[6][6] = {
        {0,1,2,3,4,5}, {1,2,0,4,5,3}, {2,0,1,5,3,4},
        {3,2,4,0,5,1}, {4,0,5,1,3,2}, {5,0,4,2,3,1}
    };
    *out_has_sqrt = 1;
    Jet y[6], x[6];
    for (int i = 0; i < 6; i++) { y[i] = jCoord(box, i); x[i] = jSqr(box, &y[i]); }
    Jet s01 = jAdd(box, &x[0], &x[1]), s012 = jAdd(box, &s01, &x[2]);
    Jet s34 = jAdd(box, &x[3], &x[4]), s345 = jAdd(box, &s34, &x[5]);
    Jet S = jAdd(box, &s012, &s345);
    Jet sqD, twoSqD;
    if (!eval_delta(box, x, out_s, &sqD, &twoSqD)) return 0;
    Jet dih[6]; int sig = 0;
    for (int k = 0; k < 6; k++) {
        Jet dx4 = jDx4(box, x, &S, P[k][0],P[k][1],P[k][2],P[k][3],P[k][4],P[k][5]);
        int ok = 0, best_sm = 0; i128 best_w = 0; Jet best_d;
        for (int sm = 0; sm < 3; sm++) {
            Jet cand;
            if (jDihFromDx4(box, &y[P[k][0]], &dx4, &twoSqD, sm, &cand)) {
                i128 w = (cand.v.hi - cand.v.lo) + jInfl(box, &cand);
                if (!ok || w < best_w) { best_w = w; best_sm = sm; best_d = cand; ok = 1; }
            }
        }
        if (!ok) return 0;
        dih[k] = best_d; sig |= (best_sm << (2 * k));
    }
    QR g12q = { cfg->gQ.n, (cfg->gQ.d + 1) * 12 - 1 };
    Jet g12 = jConst(fPackQR(g12q)), gQ = jConst(fPackQR(cfg->gQ));
    Jet negG = jConst(fPackQR((QR){-cfg->gQ.n, cfg->gQ.d}));
    Jet p8m = jConst(F_8MM1), p4m = jConst(F_4MM1PI), gchi0 = jConst(F_GCHI0), gchi1 = jConst(F_GCHI1);
    Jet t1 = jMul(box, &sqD, &g12), t3 = jMul(box, &p8m, &gQ);
    Jet acc = jAdd(box, &t1, &t3);
    for (int k = 0; k < 6; k++) {
        Jet w;
        if (!cfg->lm[k]) w = jMul(box, &p4m, &negG);
        else {
            Jet a = jMul(box, &y[k], &gchi1), b = jAdd(box, &gchi0, &a);
            w = jMul(box, &b, &negG);
        }
        Jet term = jMul(box, &dih[k], &w);
        acc = jAdd(box, &acc, &term);
    }
    if (cfg->cC.n != 0) {
        Jet cC = jConst(fPackQR(cfg->cC));
        acc = jAdd(box, &acc, &cC);
    }
    *out_sig = sig; *out_root = acc; return 1;
}

static int check_k2t(const FlatBox *box, const Jet *root) { return jInfl(box, root) < root->v.lo; }

/* 100% conservative pure-integer check matching FlatCore.lean pCheckQuadCert56! */
static int check_quad(const FlatBox *box, const Jet *root) {
    i128 tot = 0;
    for (int i = 0; i < 6; i++) {
        if (!box->a[i]) continue;
        i128 wi = box->w[i], Gi = fIabs(root->g[i]), off = 0;
        for (int j = 0; j < 6; j++) {
            if (j == i || !box->a[j]) continue;
            u128 hi, lo; mul_u128_u128((u128)fIabs(root->e[i][j]), (u128)box->w[j], &hi, &lo);
            if (hi != 0) return 0;
            off += iClDiv((i128)lo, wi);
        }
        i128 di = root->e[i][i].lo - off;
        /* Check Gi * PS56 <= di * wi without overflow */
        int interior = 0;
        if (di > 0) {
            u128 lhi, llo, rhi, rlo;
            mul_u128_u128((u128)Gi, (u128)PS56, &lhi, &llo);
            mul_u128_u128((u128)di, (u128)wi, &rhi, &rlo);
            if (lhi < rhi || (lhi == rhi && llo <= rlo)) interior = 1;
        }
        if (interior) {
            u128 hi, lo; mul_u128_u128((u128)Gi, (u128)Gi, &hi, &lo);
            if (hi != 0) return 0;
            tot += iClDiv((i128)lo, 2 * di);
        } else {
            i128 t1 = mulCl56(Gi, wi);
            /* Conservative upper bound on -floor(di * wi * wi / (2 * PS56^2)): */
            i128 t2;
            if (di >= 0) {
                i128 a = mulFl56(di, wi);
                i128 b = mulFl56(a, wi);
                t2 = -(iFlDiv(b, 2));
            } else {
                i128 a = mulCl56(-di, wi);
                i128 b = mulCl56(a, wi);
                t2 = iClDiv(b, 2) + 2;
            }
            tot += t1 + t2 + 4;
        }
    }
    return tot + 16 < root->v.lo;
}

/* Overflow-safe 128-bit exact rational arithmetic for boxes */
typedef struct { i128 n, d; } Rat;
static i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a; if (b < 0) b = -b;
    while (b) { i128 t = a % b; a = b; b = t; }
    return a ? a : 1;
}
static Rat rMake(i128 n, i128 d) { i128 g = gcd128(n, d); return (Rat){n/g, d/g}; }
static Rat rMid(Rat a, Rat b) { return rMake(a.n * b.d + b.n * a.d, 2 * a.d * b.d); }
static Rat rRad(Rat a, Rat b) { return rMake(b.n * a.d - a.n * b.d, 2 * a.d * b.d); }
static int rEq(Rat a, Rat b) { return a.n * b.d == b.n * a.d; }
static int rLe(Rat a, Rat b) { return a.n * b.d <= b.n * a.d; }
static QR rToQR(Rat a) {
    assert(a.d >= 1 && a.n <= INT64_MAX && a.n >= INT64_MIN && a.d <= (i128)INT64_MAX);
    return (QR){(int64_t)a.n, (uint64_t)(a.d - 1)};
}
static double rToD(Rat a) { return (double)a.n / (double)a.d; }

static int check_rad2Gt2(const Rat lo[6]) {
    double x[6]; for (int i = 0; i < 6; i++) { double y = rToD(lo[i]); x[i] = y * y; }
    double p14=x[0]*x[3], p25=x[1]*x[4], p36=x[2]*x[5];
    double sAll=x[0]+x[1]+x[2]+x[3]+x[4]+x[5];
    double delta = p14*(sAll-2*x[0]-2*x[3]) + p25*(sAll-2*x[1]-2*x[4]) + p36*(sAll-2*x[2]-2*x[5])
                 - x[1]*x[2]*x[3] - x[0]*x[2]*x[4] - x[0]*x[1]*x[5] - x[3]*x[4]*x[5];
    double rho = 2*(p14*p25 + p14*p36 + p25*p36) - p14*p14 - p25*p25 - p36*p36;
    return (rho - 8.0 * delta) > 1e-5;
}
static int check_eta126LtAt(Rat y1Hi, const Rat hi[6]) {
    double a = rToD(y1Hi), b = rToD(hi[1]), c = rToD(hi[5]);
    double xa = fmin(8.0, a*a), xb = fmin(8.0, b*b), xc = fmin(8.0, c*c);
    double ups = 2*(xa*xb + xa*xc + xb*xc) - xa*xa - xb*xb - xc*xc;
    return (xa*xb*xc - (4489.0/2500.0)*ups) < -1e-5;
}
static int check_innerSkip(Rat cut, const Rat hi[6]) {
    return rLe(hi[1], cut) && rLe(hi[5], cut);
}

static FlatBox make_box(const Rat lo[6], const Rat hi[6]) {
    FlatBox b;
    for (int i = 0; i < 6; i++) {
        b.c[i] = fPackQR(rToQR(rMid(lo[i], hi[i])));
        b.w[i] = fPackQRUp(rToQR(rRad(lo[i], hi[i])));
        b.a[i] = (b.w[i] > 0);
    }
    return b;
}

/* AST Node for JSON export */
enum { ND_LEAF=0, ND_RAD2=1, ND_ETA=2, ND_SKIP=3, ND_BISECT=4, ND_Z2=5, ND_V4=6 };
typedef struct Node {
    int kind;
    int dag_idx;
    int leaf_kind; /* 0=k2t, 1=quad */
    int tag;
    int has_sqrt;
    int64_t sq[4];
    int dim;
    Rat cut;
    int z2_mode; /* 0=p15, 1=p24 */
    struct Node *ch[7];
} Node;

static Node *alloc_node(int kind) {
    Node *n = (Node *)calloc(1, sizeof(Node));
    assert(n);
    n->kind = kind;
    return n;
}
static void free_node(Node *n) {
    if (!n) return;
    for (int i = 0; i < 7; i++) free_node(n->ch[i]);
    free(n);
}

typedef struct {
    RestCfg cfg;
    int ndags;
    int dag_kind[4];
    int use_rad2, use_eta, use_skip;
    Rat eta_y1Hi, inner_cut;
    int symGrp; /* 0=id, 1=v4, 2=z2_15_24 */
    int leaves, corners, failed, max_leaves;
} Task;

static Node *solve_rec(Task *T, const Rat lo[6], const Rat hi[6], int depth) {
    if (T->failed) return NULL;
    if (T->use_skip && check_innerSkip(T->inner_cut, hi)) { T->corners++; return alloc_node(ND_SKIP); }
    if (T->use_rad2 && check_rad2Gt2(lo)) { T->corners++; return alloc_node(ND_RAD2); }
    if (T->use_eta && check_eta126LtAt(T->eta_y1Hi, hi)) { T->corners++; return alloc_node(ND_ETA); }
    FlatBox box = make_box(lo, hi);
    Jet best_root; int have_root = 0; double best_ratio = -1e18;
    for (int d = 0; d < T->ndags; d++) {
        int tag = 0, has_sq = 0; int64_t s[4] = {0}; Jet root;
        int ok = (T->dag_kind[d] < 6)
            ? eval_rest_deriv(&box, &T->cfg, T->dag_kind[d], &tag, &has_sq, s, &root)
            : eval_rest_gamma4(&box, &T->cfg, &tag, &has_sq, s, &root);
        if (!ok) continue;
        int lk = -1;
        if (check_k2t(&box, &root)) lk = 0;
        else if (check_quad(&box, &root)) lk = 1;
        if (lk >= 0) {
            T->leaves++;
            Node *n = alloc_node(ND_LEAF);
            n->dag_idx = d; n->leaf_kind = lk; n->tag = tag; n->has_sqrt = has_sq;
            for (int i = 0; i < 4; i++) n->sq[i] = s[i];
            return n;
        }
        double infl = (double)jInfl(&box, &root) / (double)PS56 + 1e-12;
        double ratio = ((double)root.v.lo / (double)PS56) / infl;
        if (!have_root || ratio > best_ratio) { best_root = root; best_ratio = ratio; have_root = 1; }
    }
    if (depth >= 24 || T->leaves >= T->max_leaves) { T->failed = 1; return NULL; }
    int best_d = -1; double best_sc = -1.0;
    for (int d = 0; d < 6; d++) {
        if (!box.a[d]) continue;
        double w = (double)box.w[d] / (double)PS56;
        double sc = w;
        if (have_root) {
            double g = (double)fIabs(best_root.g[d]) / (double)PS56;
            double e = (double)jRowSum(&box, &best_root, d) / (double)PS56;
            sc = w * (g + 0.5 * e + 1e-6);
        }
        if (sc > best_sc) { best_sc = sc; best_d = d; }
    }
    if (best_d < 0) { T->failed = 1; return NULL; }
    if (T->symGrp == 1 && (best_d == 1 || best_d == 2 || best_d == 4 || best_d == 5) &&
        rEq(lo[1],lo[2]) && rEq(lo[1],lo[4]) && rEq(lo[1],lo[5]) &&
        rEq(hi[1],hi[2]) && rEq(hi[1],hi[4]) && rEq(hi[1],hi[5]) && box.a[1]) {
        Rat m = rMid(lo[1], hi[1]);
        static const int C[7][4] = {{0,0,0,0},{0,0,0,1},{0,0,1,1},{0,1,0,1},{0,1,1,0},{0,1,1,1},{1,1,1,1}};
        Node *n = alloc_node(ND_V4);
        for (int k = 0; k < 7; k++) {
            Rat nlo[6], nhi[6]; memcpy(nlo, lo, sizeof(nlo)); memcpy(nhi, hi, sizeof(nhi));
            int ax[4] = {1,2,4,5};
            for (int j = 0; j < 4; j++) { if (C[k][j]) nlo[ax[j]] = m; else nhi[ax[j]] = m; }
            n->ch[k] = solve_rec(T, nlo, nhi, depth + 1);
            if (T->failed) { free_node(n); return NULL; }
        }
        return n;
    }
    if (T->symGrp == 2 && (best_d == 1 || best_d == 2 || best_d == 4 || best_d == 5) &&
        rEq(lo[1],lo[5]) && rEq(hi[1],hi[5]) && rEq(lo[2],lo[4]) && rEq(hi[2],hi[4])) {
        int ia = (best_d == 1 || best_d == 5) ? 1 : 2;
        int ib = (ia == 1) ? 5 : 4;
        if (box.a[ia]) {
            Rat m = rMid(lo[ia], hi[ia]);
            int P[3][2] = {{0,0},{0,1},{1,1}};
            Node *n = alloc_node(ND_Z2);
            n->z2_mode = (ia == 1) ? 0 : 1;
            for (int k = 0; k < 3; k++) {
                Rat nlo[6], nhi[6]; memcpy(nlo, lo, sizeof(nlo)); memcpy(nhi, hi, sizeof(nhi));
                if (P[k][0]) nlo[ia] = m; else nhi[ia] = m;
                if (P[k][1]) nlo[ib] = m; else nhi[ib] = m;
                n->ch[k] = solve_rec(T, nlo, nhi, depth + 1);
                if (T->failed) { free_node(n); return NULL; }
            }
            return n;
        }
    }
    Rat cut = rMid(lo[best_d], hi[best_d]);
    Rat loL[6], hiL[6], loR[6], hiR[6];
    memcpy(loL, lo, sizeof(loL)); memcpy(hiL, hi, sizeof(hiL));
    memcpy(loR, lo, sizeof(loR)); memcpy(hiR, hi, sizeof(hiR));
    hiL[best_d] = cut; loR[best_d] = cut;
    Node *n = alloc_node(ND_BISECT);
    n->dim = best_d; n->cut = cut;
    n->ch[0] = solve_rec(T, loL, hiL, depth + 1);
    if (T->failed) { free_node(n); return NULL; }
    n->ch[1] = solve_rec(T, loR, hiR, depth + 1);
    if (T->failed) { free_node(n); return NULL; }
    return n;
}

static void emit_rat(FILE *f, Rat r) {
    fprintf(f, "[%lld,%lld]", (long long)r.n, (long long)r.d);
}
static void emit_node(FILE *f, const Node *n) {
    if (n->kind == ND_LEAF) {
        fprintf(f, "[\"L\",%d,%d,%d,[", n->dag_idx, n->leaf_kind, n->tag);
        if (n->has_sqrt) {
            for (int i = 0; i < 4; i++) {
                if (i) fputc(',', f);
                Rat sr = rMake(n->sq[i], 1000000000000LL);
                emit_rat(f, sr);
            }
        }
        fprintf(f, "]]");
    } else if (n->kind == ND_RAD2) {
        fprintf(f, "[\"R\"]");
    } else if (n->kind == ND_ETA) {
        fprintf(f, "[\"E\"]");
    } else if (n->kind == ND_SKIP) {
        fprintf(f, "[\"S\"]");
    } else if (n->kind == ND_BISECT) {
        fprintf(f, "[\"B\",%d,", n->dim);
        emit_rat(f, n->cut);
        fputc(',', f); emit_node(f, n->ch[0]);
        fputc(',', f); emit_node(f, n->ch[1]);
        fputc(']', f);
    } else if (n->kind == ND_Z2) {
        fprintf(f, "[\"Z\",%d,", n->z2_mode);
        emit_node(f, n->ch[0]); fputc(',', f);
        emit_node(f, n->ch[1]); fputc(',', f);
        emit_node(f, n->ch[2]); fputc(']', f);
    } else if (n->kind == ND_V4) {
        fprintf(f, "[\"V\"");
        for (int k = 0; k < 7; k++) { fputc(',', f); emit_node(f, n->ch[k]); }
        fputc(']', f);
    }
}

static int first_entry = 1;
static int total_leaves = 0, total_corners = 0;

static void emit_entry(FILE *f, const char *name, const char *mode,
                       RestCfg cfg, int nd, const int *dk,
                       int use_r, int use_e, Rat ehi, int use_s, Rat cut, int sym,
                       const Rat lo[6], const Rat hi[6]) {
    Task T = {0};
    T.cfg = cfg; T.ndags = nd; memcpy(T.dag_kind, dk, nd * sizeof(int));
    T.use_rad2 = use_r; T.use_eta = use_e; T.eta_y1Hi = ehi;
    T.use_skip = use_s; T.inner_cut = cut; T.symGrp = sym; T.max_leaves = 1500;
    Node *root = solve_rec(&T, lo, hi, 0);
    fprintf(stderr, "%-24s ok=%d leaves=%3d corners=%3d\n", name, !T.failed, T.leaves, T.corners);
    assert(!T.failed && root != NULL);
    total_leaves += T.leaves; total_corners += T.corners;
    if (!first_entry) fprintf(f, ",\n");
    first_entry = 0;
    fprintf(f, "  {\"name\":\"%s\",\"mode\":\"%s\",\"gQ\":[%lld,%llu],\"lm\":[%d,%d,%d,%d,%d,%d],\"cC\":[%lld,%llu],\"dags\":[",
            name, mode, (long long)cfg.gQ.n, (unsigned long long)cfg.gQ.d,
            cfg.lm[0],cfg.lm[1],cfg.lm[2],cfg.lm[3],cfg.lm[4],cfg.lm[5],
            (long long)cfg.cC.n, (unsigned long long)cfg.cC.d);
    for (int i = 0; i < nd; i++) { if (i) fputc(',', f); fprintf(f, "%d", dk[i]); }
    fprintf(f, "],\"use_rad2\":%d,\"eta_y1hi\":", use_r);
    if (use_e) emit_rat(f, ehi); else fprintf(f, "null");
    fprintf(f, ",\"inner_cut\":");
    if (use_s) emit_rat(f, cut); else fprintf(f, "null");
    fprintf(f, ",\"sym\":%d,\"leaves\":%d,\"corners\":%d,\"lo\":[", sym, T.leaves, T.corners);
    for (int i = 0; i < 6; i++) { if (i) fputc(',', f); emit_rat(f, lo[i]); }
    fprintf(f, "],\"hi\":[");
    for (int i = 0; i < 6; i++) { if (i) fputc(',', f); emit_rat(f, hi[i]); }
    fprintf(f, "],\"tree\":");
    emit_node(f, root);
    fprintf(f, "}");
    free_node(root);
}

int main(int argc, char **argv) {
    const char *out_path = (argc >= 2) ? argv[1] : "/tmp/fhb_m0_r5b2_seeds.json";
    FILE *f = fopen(out_path, "w");
    assert(f);
    Rat q2 = rMake(2,1), qHmLo = rMake(4927,2000), qHmHi = rMake(15397,6250);
    Rat q252 = rMake(63,25), qHp = rMake(6627,2500), qS8 = rMake(22627417, 8000000);
    Rat qCut = rMake(421,200), qY1In = rMake(521,200);

    fprintf(f, "{\"version\":1,\"entries\":[\n");

    /* 1. Shared 0-atan 0-sqrt y1-deriv trees (RestTree / checkRestTreeFlat56, V4, rad2Gt2) */
    {
        RestCfg cLo = { {1,0}, {0,1,1,1,1,1}, {0,0} };
        RestCfg cHi = { {1,0}, {0,1,1,0,1,1}, {0,0} };
        int dk0[1] = {0};
        emit_entry(f, "y1deriv_y4le252", "rest", cLo, 1, dk0, 1, 0, qHp, 0, qCut, 1,
                   (Rat[6]){q252,q2,q2,q2,q2,q2}, (Rat[6]){qHp,qHmHi,qHmHi,q252,qHmHi,qHmHi});
        emit_entry(f, "y1deriv_y4ge252", "rest", cHi, 1, dk0, 1, 0, qHp, 0, qCut, 1,
                   (Rat[6]){q252,q2,q2,q252,q2,q2}, (Rat[6]){qHp,qHmHi,qHmHi,qS8,qHmHi,qHmHi});
    }

    /* 2. FHBVYXZv2a m0 y1-pinned faces (outer y1=2.52 + inner y1=2.605) */
    {
        RestCfg cFhb = { {1,0}, {0,1,1,1,1,1}, {-57, 9999} };
        int dk1[3]={2,4,6}, dk2[2]={4,6}, dk3[2]={3,6}, dk4[1]={6};
        emit_entry(f, "fhb_out_s1", "fhb", cFhb, 3, dk1, 1, 1, qHp, 1, qCut, 2,
                   (Rat[6]){q252,q2,q2,q2,q2,q2}, (Rat[6]){q252,qHmHi,qHmHi,qHmHi,qHmHi,qHmHi});
        emit_entry(f, "fhb_out_s2", "fhb", cFhb, 2, dk2, 1, 1, qHp, 1, qCut, 0,
                   (Rat[6]){q252,q2,q2,q2,q2,q2}, (Rat[6]){q252,qHmHi,q2,qHmHi,qHmHi,qHmHi});
        emit_entry(f, "fhb_out_s3", "fhb", cFhb, 2, dk3, 1, 1, qHp, 1, qCut, 2,
                   (Rat[6]){q252,q2,q2,q2,q2,q2}, (Rat[6]){q252,qHmHi,q2,qHmHi,q2,qHmHi});
        emit_entry(f, "fhb_out_s4", "fhb", cFhb, 1, dk4, 1, 1, qHp, 1, qCut, 2,
                   (Rat[6]){q252,q2,q2,q2,q2,q2}, (Rat[6]){q252,qHmHi,q2,q2,q2,qHmHi});
        emit_entry(f, "fhb_in_s1", "fhb", cFhb, 3, dk1, 1, 1, qHp, 0, qCut, 2,
                   (Rat[6]){qY1In,q2,q2,q2,q2,q2}, (Rat[6]){qY1In,qCut,qHmHi,qHmHi,qHmHi,qCut});
        emit_entry(f, "fhb_in_s2", "fhb", cFhb, 2, dk2, 1, 1, qHp, 0, qCut, 0,
                   (Rat[6]){qY1In,q2,q2,q2,q2,q2}, (Rat[6]){qY1In,qCut,q2,qHmHi,qHmHi,qCut});
        emit_entry(f, "fhb_in_s3", "fhb", cFhb, 2, dk3, 1, 1, qHp, 0, qCut, 2,
                   (Rat[6]){qY1In,q2,q2,q2,q2,q2}, (Rat[6]){qY1In,qCut,q2,qHmHi,q2,qCut});
        emit_entry(f, "fhb_in_s4", "fhb", cFhb, 1, dk4, 1, 1, qHp, 0, qCut, 2,
                   (Rat[6]){qY1In,q2,q2,q2,q2,q2}, (Rat[6]){qY1In,qCut,q2,q2,q2,qCut});
    }

    /* 3. 5400790175a m0_M y1-pinned faces */
    {
        RestCfg c54M = { {1,1}, {0,1,1,1,1,1}, {-107, 9999} };
        int dk1[2]={2,4}, dk2[1]={4}, dk3[2]={3,6}, dk4[1]={6};
        emit_entry(f, "m54_out_s1", "fhb", c54M, 2, dk1, 1, 1, qHp, 1, qCut, 2,
                   (Rat[6]){q252,q2,q2,qHmLo,q2,q2}, (Rat[6]){q252,qHmHi,qHmHi,q252,qHmHi,qHmHi});
        emit_entry(f, "m54_out_s2", "fhb", c54M, 1, dk2, 1, 1, qHp, 1, qCut, 0,
                   (Rat[6]){q252,q2,q2,qHmLo,q2,q2}, (Rat[6]){q252,qHmHi,q2,q252,qHmHi,qHmHi});
        emit_entry(f, "m54_out_s3", "fhb", c54M, 2, dk3, 1, 1, qHp, 1, qCut, 2,
                   (Rat[6]){q252,q2,q2,qHmLo,q2,q2}, (Rat[6]){q252,qHmHi,q2,q252,q2,qHmHi});
        emit_entry(f, "m54_out_s4", "fhb", c54M, 1, dk4, 1, 1, qHp, 1, qCut, 2,
                   (Rat[6]){q252,q2,q2,qHmLo,q2,q2}, (Rat[6]){q252,qHmHi,q2,qHmLo,q2,qHmHi});
        emit_entry(f, "m54_in_s1", "fhb", c54M, 2, dk1, 1, 1, qHp, 0, qCut, 2,
                   (Rat[6]){qY1In,q2,q2,qHmLo,q2,q2}, (Rat[6]){qY1In,qCut,qHmHi,q252,qHmHi,qCut});
        emit_entry(f, "m54_in_s2", "fhb", c54M, 1, dk2, 1, 1, qHp, 0, qCut, 0,
                   (Rat[6]){qY1In,q2,q2,qHmLo,q2,q2}, (Rat[6]){qY1In,qCut,q2,q252,qHmHi,qCut});
        emit_entry(f, "m54_in_s3", "fhb", c54M, 2, dk3, 1, 1, qHp, 0, qCut, 2,
                   (Rat[6]){qY1In,q2,q2,qHmLo,q2,q2}, (Rat[6]){qY1In,qCut,q2,q252,q2,qCut});
        emit_entry(f, "m54_in_s4", "fhb", c54M, 1, dk4, 1, 1, qHp, 0, qCut, 2,
                   (Rat[6]){qY1In,q2,q2,qHmLo,q2,q2}, (Rat[6]){qY1In,qCut,q2,qHmLo,q2,qCut});
    }

    /* 4. 5400790175a m0_L y1-pinned faces */
    {
        RestCfg c54L = { {1,1}, {0,1,1,0,1,1}, {-107, 9999} };
        int dk1[2]={2,4}, dk2[1]={4}, dk3[2]={3,6};
        emit_entry(f, "l54_out_s1", "fhb", c54L, 2, dk1, 1, 1, qHp, 1, qCut, 2,
                   (Rat[6]){q252,q2,q2,q252,q2,q2}, (Rat[6]){q252,qHmHi,qHmHi,qS8,qHmHi,qHmHi});
        emit_entry(f, "l54_out_s2", "fhb", c54L, 1, dk2, 1, 1, qHp, 1, qCut, 0,
                   (Rat[6]){q252,q2,q2,q252,q2,q2}, (Rat[6]){q252,qHmHi,q2,qS8,qHmHi,qHmHi});
        emit_entry(f, "l54_out_s3", "fhb", c54L, 2, dk3, 1, 1, qHp, 1, qCut, 2,
                   (Rat[6]){q252,q2,q2,q252,q2,q2}, (Rat[6]){q252,qHmHi,q2,qS8,q2,qHmHi});
        emit_entry(f, "l54_in_s1", "fhb", c54L, 2, dk1, 1, 1, qHp, 0, qCut, 2,
                   (Rat[6]){qY1In,q2,q2,q252,q2,q2}, (Rat[6]){qY1In,qCut,qHmHi,qS8,qHmHi,qCut});
        emit_entry(f, "l54_in_s2", "fhb", c54L, 1, dk2, 1, 1, qHp, 0, qCut, 0,
                   (Rat[6]){qY1In,q2,q2,q252,q2,q2}, (Rat[6]){qY1In,qCut,q2,qS8,qHmHi,qCut});
        emit_entry(f, "l54_in_s3", "fhb", c54L, 2, dk3, 1, 1, qHp, 0, qCut, 2,
                   (Rat[6]){qY1In,q2,q2,q252,q2,q2}, (Rat[6]){qY1In,qCut,q2,qS8,q2,qCut});
    }

    fprintf(f, "\n]}\n");
    fclose(f);
    fprintf(stderr, "TOTAL: %d leaves, %d corners -> %s\n", total_leaves, total_corners, out_path);
    return 0;
}
