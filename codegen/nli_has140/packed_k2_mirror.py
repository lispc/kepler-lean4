#!/usr/bin/env python3
"""packed_k2_mirror.py — Polymorphic (arbitrary dim n) bit-exact 2^-96 Python mirror
of Lean 4.32.2's Kepler.Text.TaylorCert.PackedFuseSymK2.pCheckFuseSymK2.

Faithfully mirrors:
  - Fixed-point scale pS = 2^96 (PInt / PQI)
  - Tag 0: const (exact QR -> packQI)
  - Tag 1: var k (c_k -> packQI, g_k = 1)
  - Tag 2: add
  - Tag 3: sub
  - Tag 4: mul with exact pjConstB constant dispatch (pMulJetK vs pMulJetS)
  - Tag 5: inv (pInvJetS) with dInvOK(A.v) && dInvOK(pVB(wp, A))
  - Tag 6: sqrt (pSqrtJetS) with dSqrtOK(A.v, V1) && dSqrtOK(pVB, V2)
           && pScaleTwoOK(V1) && pScaleTwoOK(V2) && pScaleTwoPOK(pVB),
           using exact pSqFactor / pSqFactorP / pSqSecond = -((2V)^-1 * (2W)^-1)
  - Tag 7: lit7 transcendental bracket (2^-96 PQI table matching G3Lit7 / HOL26)
  - Tag 11: wide atan (pAtanNativeJetSX) with pAtanClassOK(A.v)
  - Tag 12: tight band atan (pAtanNativeJetST) with pAtanBandOK(A.v)
  - Terminal: pSlackOk(wp, root) <=> pInfl(wp, root) < root.v.lo
  - Well-formedness check pjWfB on every node
"""
import math
from fractions import Fraction as F

S = 96
PS = 1 << S
P_ONE = PS
P_NEG_ONE = -PS
P_TWO = 2 * PS
P_FOUR_FIFTHS_C = (4 * PS + 4) // 5
P_NEG_FOUR_FIFTHS_C = -P_FOUR_FIFTHS_C

# Exact Lean PackedAtanValueW / PackedAtanValueX constants
P_HALF_PI_LO = 124451306656115542615156257110
P_HALF_PI_HI = 124451306656115542615552397924
P_PI4_LO = (314159265358979323846 * PS) // (4 * 10**20)
P_PI4_HI = (314159265358979323847 * PS + 4 * 10**20 - 1) // (4 * 10**20)
P_CAP2 = (13 * PS + 19) // 20  # ceil(13/20 * pS) = pCap2

def p_floor_frac(q: F) -> int:
    return (q.numerator << S) // q.denominator

def p_ceil_frac(q: F) -> int:
    return -((-(q.numerator << S)) // q.denominator)

def pqi_from_frac(lo: F, hi: F):
    return (p_floor_frac(lo), p_ceil_frac(hi))

def p_dyadic_floor(num: int, den: int) -> int:
    return (num * PS) // den

def p_dyadic_ceil(num: int, den: int) -> int:
    return (num * PS + den - 1) // den

def p_mul_lo(a: int, b: int) -> int:
    return (a * b) >> S

def p_mul_hi(a: int, b: int) -> int:
    return -((-(a * b)) >> S)

def p_quot_up(a: int, b: int) -> int:
    # b > 0, ceil((a * PS) / b)
    assert b > 0
    return -((-(a * PS)) // b)

def pqi_add(A, B):
    return (A[0] + B[0], A[1] + B[1])

def pqi_sub(A, B):
    return (A[0] - B[1], A[1] - B[0])

def pqi_neg(A):
    return (-A[1], -A[0])

def pqi_abs_up(A) -> int:
    return max(-A[0], A[1])

def pqi_mul(A, B):
    al, ah = A; bl, bh = B
    p1 = al * bl; p2 = al * bh; p3 = ah * bl; p4 = ah * bh
    return (min(p1, p2, p3, p4) >> S, -((-max(p1, p2, p3, p4)) >> S))

def p_inv_pos_lo(q: int) -> int:
    return (PS * PS) // q

def p_inv_pos_hi(q: int) -> int:
    return (PS * PS + q - 1) // q

def pqi_inv(A):
    al, ah = A
    if al > 0:
        return (p_inv_pos_lo(ah), p_inv_pos_hi(al))
    elif ah < 0:
        # Mirror PackedExt.pInv = packQI I.toQI.inv:
        # I.toQI.inv = [1/ah, 1/al] (both negative since al <= ah < 0)
        # floor(PS * (-1/(-ah))) = -ceil(PS*PS / (-ah))
        # ceil(PS * (-1/(-al)))  = -floor(PS*PS / (-al))
        return (-p_inv_pos_hi(-ah), -p_inv_pos_lo(-al))
    return None

def d_inv_ok(A) -> bool:
    return A[0] > 0 or A[1] < 0

def p_scale_two_ok_qr(V_lo: F, V_hi: F) -> bool:
    p2 = pqi_from_frac(2 * V_lo, 2 * V_hi)
    return d_inv_ok(p2)

def p_scale_two_pok(W) -> bool:
    # packQI (QI.scale dTwo W.toQI) = (2*W[0], 2*W[1]) exact on grid!
    return d_inv_ok((2 * W[0], 2 * W[1]))

# Precompute atanCoefP(k) = packQI(1/(2k+1))
_ATAN_COEF_P = [pqi_from_frac(F(1, 2 * k + 1), F(1, 2 * k + 1)) for k in range(12)]

def _atan_poly_p(k: int, m: int, U):
    if m == 0:
        return (0, 0)
    sub = _atan_poly_p(k + 1, m - 1, U)
    return pqi_add(_ATAN_COEF_P[k], pqi_mul(pqi_neg(U), sub))

def p_atan_lo_poly(s_n: int) -> int:
    S_pqi = (s_n, s_n)
    U = pqi_mul(S_pqi, S_pqi)
    return pqi_mul(S_pqi, _atan_poly_p(0, 10, U))[0]

def p_atan_hi_poly(s_n: int) -> int:
    S_pqi = (s_n, s_n)
    U = pqi_mul(S_pqi, S_pqi)
    return pqi_mul(S_pqi, _atan_poly_p(0, 9, U))[1]

def p_atan_lo_pt(q: int) -> int:
    if q >= P_ONE:
        return P_HALF_PI_LO - p_atan_hi_poly(p_inv_pos_hi(q))
    elif q >= 0:
        return p_atan_lo_poly(q)
    elif q >= P_NEG_ONE:
        return -p_atan_hi_poly(-q)
    else:
        # branch 4: pAtanLoB4 q = pAtanLoPoly (pRecipNegLo q) - pHalfPiHiP
        r_lo = (PS * PS) // (-q)
        return p_atan_lo_poly(r_lo) - P_HALF_PI_HI

def p_atan_hi_pt(q: int) -> int:
    if q >= P_ONE:
        return P_HALF_PI_HI - p_atan_lo_poly(p_inv_pos_lo(q))
    elif q >= 0:
        return p_atan_hi_poly(q)
    elif q >= P_NEG_ONE:
        return -p_atan_lo_poly(-q)
    else:
        r_hi = (PS * PS + (-q) - 1) // (-q)
        return p_atan_hi_poly(r_hi) - P_HALF_PI_LO

def p_atan_value_px(V):
    return (p_atan_lo_pt(V[0]), p_atan_hi_pt(V[1]))

def p_atan_lo_pt_t(q: int) -> int:
    if q >= 0:
        if 5 * q >= 4 * PS and q <= PS:
            v_hi = p_dyadic_ceil(PS - q, q + PS)
            return P_PI4_LO - p_atan_hi_poly(v_hi)
        return p_atan_lo_pt(q)
    else:
        m = -q
        if 5 * m >= 4 * PS and m <= PS:
            v_lo = p_dyadic_floor(PS - m, m + PS)
            return p_atan_lo_poly(v_lo) - P_PI4_HI
        return p_atan_lo_pt(q)

def p_atan_hi_pt_t(q: int) -> int:
    if q >= 0:
        if 5 * q >= 4 * PS and q <= PS:
            v_lo = p_dyadic_floor(PS - q, q + PS)
            return P_PI4_HI - p_atan_lo_poly(v_lo)
        return p_atan_hi_pt(q)
    else:
        m = -q
        if 5 * m >= 4 * PS and m <= PS:
            v_hi = p_dyadic_ceil(PS - m, m + PS)
            return p_atan_hi_poly(v_hi) - P_PI4_LO
        return p_atan_hi_pt(q)

def p_atan_value_pt(V):
    return (p_atan_lo_pt_t(V[0]), p_atan_hi_pt_t(V[1]))

def p_atan_class_ok(V) -> bool:
    lo, hi = V
    return (P_NEG_ONE < lo and hi < P_ONE) or (hi < P_NEG_ONE) or (P_ONE < lo)

def p_atan_band_ok(V) -> bool:
    lo, hi = V
    return (P_NEG_ONE < lo and hi < P_NEG_FOUR_FIFTHS_C) or (P_FOUR_FIFTHS_C < lo and hi < P_ONE)

def p_atan_first_raw(V):
    """Exact mirror of packQI (atanFirstRaw V.toQI) = [(1+R^2)^-1, (1+r^2)^-1]."""
    lo, hi = V
    if lo <= 0 <= hi:
        r2_num = 0
    elif lo > 0:
        r2_num = lo * lo
    else:
        r2_num = hi * hi
    R = max(-lo, hi)
    R2_num = R * R
    # 1 / (1 + R^2/PS^2) = PS^2 / (PS^2 + R2_num)
    PS2 = PS * PS
    flo = (PS2 * PS) // (PS2 + R2_num)
    fhi = (PS2 * PS + (PS2 + r2_num) - 1) // (PS2 + r2_num)
    return (flo, fhi)

def p_cap_tight(V):
    """Bit-exact mirror of PackedAtanTightNative.pCapTight."""
    lo, hi = V
    R = max(max(lo, -lo), max(hi, -hi))
    if lo <= 0 <= hi:
        r2 = 0
    elif lo >= 0:
        r2 = p_mul_lo(lo, lo)
    else:
        r2 = p_mul_lo(hi, hi)
    if R <= P_ONE:
        den = p_mul_lo(P_ONE + p_mul_lo(R, R), P_ONE + r2)
        B = min(p_quot_up(R + R, den), P_CAP2)
    else:
        B = min(p_quot_up(P_ONE, P_ONE + r2), P_CAP2)
    return (-B, B)

def sqrt_bracket_qr(lo_p: int, hi_p: int, den: int = 10**12):
    """Compute exact QR brackets V = [n_lo/den, n_hi/den] satisfying dSqrtOK(A, V)."""
    assert lo_p > 0 and lo_p <= hi_p
    # Need n_lo > 0 and (n_lo/den)^2 <= lo_p / PS  <=> n_lo^2 * PS <= lo_p * den^2
    # Wait: dSqrtOK checks V.lo^2 <= A.lo and A.hi <= V.hi^2!
    rhs_lo = lo_p * den * den
    n_lo = math.isqrt(rhs_lo >> S)
    while (n_lo * n_lo) << S > rhs_lo:
        n_lo -= 1
    while ((n_lo + 1) * (n_lo + 1)) << S <= rhs_lo:
        n_lo += 1
    rhs_hi = hi_p * den * den
    q_ceil = (rhs_hi + PS - 1) >> S
    n_hi = math.isqrt(q_ceil)
    while (n_hi * n_hi) << S < rhs_hi:
        n_hi += 1
    assert n_lo > 0 and n_lo <= n_hi
    assert (n_lo * n_lo) << S <= rhs_lo
    assert rhs_hi <= (n_hi * n_hi) << S
    return F(n_lo, den), F(n_hi, den)

# ---- Polymorphic PJet n (lower-triangle indexing k = i*(i+1)//2 + j for j <= i) ----
class PJetEnv:
    def __init__(self, n: int):
        self.n = n
        self.ntri = n * (n + 1) // 2
        self.idx = [[(i * (i + 1) // 2 + j) if j <= i else (j * (j + 1) // 2 + i)
                     for j in range(n)] for i in range(n)]
        self.zero_g = [(0, 0)] * n
        self.zero_e = [(0, 0)] * self.ntri

    def const(self, V):
        return (V, self.zero_g, self.zero_e, True)

    def var(self, k: int, c_pqi):
        g = list(self.zero_g)
        g[k] = (P_ONE, P_ONE)
        return (c_pqi, g, self.zero_e, False)

    def wf(self, A) -> bool:
        v, g, e, _ = A
        if v[0] > v[1]: return False
        for gi in g:
            if gi[0] > gi[1]: return False
        for ek in e:
            if ek[0] > ek[1]: return False
        return True

    def infl(self, wp, A) -> int:
        v, g, e, is_c = A
        if is_c: return 0
        n = self.n
        lin = 0
        for i in range(n):
            lin += p_mul_hi(wp[i], pqi_abs_up(g[i]))
        quad = 0
        k = 0
        for i in range(n):
            wi = wp[i]
            for j in range(i + 1):
                term = p_mul_hi(p_mul_hi(wi, wp[j]), pqi_abs_up(e[k]))
                quad += term if i == j else (2 * term)
                k += 1
        return lin + ((quad + 1) >> 1)

    def vb(self, wp, A):
        if A[3]: return A[0]
        inf = self.infl(wp, A)
        return (A[0][0] - inf, A[0][1] + inf)

    def pb(self, wp, A):
        if A[3]: return self.zero_g
        v, g, e, _ = A
        n = self.n; idx = self.idx
        out = []
        for i in range(n):
            row = idx[i]
            s = 0
            for j in range(n):
                s += p_mul_hi(wp[j], pqi_abs_up(e[row[j]]))
            out.append((g[i][0] - s, g[i][1] + s))
        return out

    def add(self, A, B):
        return (
            pqi_add(A[0], B[0]),
            [pqi_add(a, b) for a, b in zip(A[1], B[1])],
            [pqi_add(a, b) for a, b in zip(A[2], B[2])],
            A[3] and B[3],
        )

    def sub(self, A, B):
        return (
            pqi_sub(A[0], B[0]),
            [pqi_sub(a, b) for a, b in zip(A[1], B[1])],
            [pqi_sub(a, b) for a, b in zip(A[2], B[2])],
            A[3] and B[3],
        )

    def mul(self, wp, A, B):
        # Exact mirror of PackedFuseSymK2 tag-4 pjConstB dispatch!
        if B[3]:
            bv = B[0]
            return (
                pqi_mul(A[0], bv),
                [pqi_mul(bv, ag) for ag in A[1]],
                [pqi_mul(bv, ae) for ae in A[2]],
                A[3],
            )
        if A[3]:
            av = A[0]
            return (
                pqi_mul(B[0], av),
                [pqi_mul(av, bg) for bg in B[1]],
                [pqi_mul(av, be) for be in B[2]],
                B[3],
            )
        n = self.n
        v = pqi_mul(A[0], B[0])
        g = [pqi_add(pqi_mul(A[1][i], B[0]), pqi_mul(A[0], B[1][i])) for i in range(n)]
        vA = self.vb(wp, A); vB = self.vb(wp, B)
        pA = self.pb(wp, A); pB = self.pb(wp, B)
        e = []
        k = 0
        for i in range(n):
            pAi = pA[i]; pBi = pB[i]
            for j in range(i + 1):
                t1 = pqi_add(pqi_mul(A[2][k], vB), pqi_mul(pAi, pB[j]))
                t2 = pqi_add(pqi_mul(pA[j], pBi), pqi_mul(vA, B[2][k]))
                e.append(pqi_add(t1, t2))
                k += 1
        return (v, g, e, False)

    def inv(self, wp, A):
        vB = self.vb(wp, A)
        if not (d_inv_ok(A[0]) and d_inv_ok(vB)):
            return None
        inv_v = pqi_inv(A[0])
        inv_vb = pqi_inv(vB)
        if inv_v is None or inv_vb is None:
            return None
        d1_v = pqi_neg(pqi_mul(inv_v, inv_v))
        n = self.n
        g = [pqi_mul(d1_v, A[1][i]) for i in range(n)]
        inv_vb2 = pqi_mul(inv_vb, inv_vb)
        d1_vb = pqi_neg(inv_vb2)
        d2_vb = pqi_mul((P_TWO, P_TWO), pqi_mul(inv_vb2, inv_vb))
        pA = self.pb(wp, A)
        e = []
        k = 0
        for i in range(n):
            pAi = pA[i]
            for j in range(i + 1):
                e.append(pqi_add(pqi_mul(pqi_mul(d2_vb, pA[j]), pAi), pqi_mul(d1_vb, A[2][k])))
                k += 1
        return (inv_v, g, e, A[3])

    def sqrt(self, wp, A):
        vB = self.vb(wp, A)
        if not (A[0][0] > 0 and vB[0] > 0):
            return None
        s0, s1 = sqrt_bracket_qr(A[0][0], A[0][1])
        s2, s3 = sqrt_bracket_qr(vB[0], vB[1])
        if not (p_scale_two_ok_qr(s0, s1) and p_scale_two_ok_qr(s2, s3) and p_scale_two_pok(vB)):
            return None
        # Mirror PackedExt.pSqFactor / pSqFactorP / pSqSecond EXACTLY:
        # pSqFactor V1 = pInv(packQI(2*V1))
        # pSqFactorP vB = pInv(packQI(2*vB))
        # pSqSecond V2 vB = - (pSqFactor V2 * pSqFactorP vB)
        sq_v = pqi_from_frac(s0, s1)
        f1_v = pqi_inv(pqi_from_frac(2 * s0, 2 * s1))
        f1_vb = pqi_inv(pqi_from_frac(2 * s2, 2 * s3))
        f1_w = pqi_inv((2 * vB[0], 2 * vB[1]))
        if f1_v is None or f1_vb is None or f1_w is None:
            return None
        f2_vb = pqi_neg(pqi_mul(f1_vb, f1_w))
        n = self.n
        g = [pqi_mul(f1_v, A[1][i]) for i in range(n)]
        pA = self.pb(wp, A)
        e = []
        k = 0
        for i in range(n):
            pAi = pA[i]
            for j in range(i + 1):
                e.append(pqi_add(pqi_mul(pqi_mul(f2_vb, pA[j]), pAi), pqi_mul(f1_vb, A[2][k])))
                k += 1
        return (sq_v, g, e, A[3]), (s0, s1, s2, s3)

    def atan_wide(self, wp, A, allow_tag12: bool = True):
        """Evaluate tag 12 if pAtanBandOK else tag 11 if pAtanClassOK."""
        if allow_tag12 and p_atan_band_ok(A[0]):
            v = p_atan_value_pt(A[0])
            tag = 12
        elif p_atan_class_ok(A[0]):
            v = p_atan_value_px(A[0])
            tag = 11
        else:
            return None
        vB = self.vb(wp, A)
        UFv = p_atan_first_raw(A[0])
        UFb = p_atan_first_raw(vB)
        CT = p_cap_tight(vB)
        n = self.n
        g = [pqi_mul(UFv, A[1][i]) for i in range(n)]
        pA = self.pb(wp, A)
        e = []
        k = 0
        for i in range(n):
            pAi = pA[i]
            for j in range(i + 1):
                e.append(pqi_add(pqi_mul(pqi_mul(CT, pA[j]), pAi), pqi_mul(UFb, A[2][k])))
                k += 1
        return (v, g, e, A[3]), tag

    def eval_dag(self, dag, lit7_table, box_fracs, allow_tag12: bool = True):
        """Evaluate a DAG on exact Fraction box [(lo_i, hi_i), ...].
        Returns (passed, slack_p, root_vb_lo, root_v, sqrt_qrs, atan_tags, fail_reason)."""
        cq = [(lo + hi) / 2 for lo, hi in box_fracs]
        wq = [(hi - lo) / 2 for lo, hi in box_fracs]
        c_pqi = [pqi_from_frac(c, c) for c in cq]
        wp = [p_ceil_frac(w) for w in wq]
        vals = []
        sqrt_qrs = {}
        atan_tags = {}
        for idx, node in enumerate(dag):
            op = node[0]
            if op == 0:
                r = self.const(node[3])
            elif op == 1:
                r = self.var(node[1], c_pqi[node[1]])
            elif op == 2:
                r = self.add(vals[node[1]], vals[node[2]])
            elif op == 3:
                r = self.sub(vals[node[1]], vals[node[2]])
            elif op == 4:
                r = self.mul(wp, vals[node[1]], vals[node[2]])
            elif op == 5:
                r = self.inv(wp, vals[node[1]])
                if r is None:
                    return False, None, None, None, None, None, f"inv_guard@{idx}"
            elif op == 6:
                out = self.sqrt(wp, vals[node[1]])
                if out is None:
                    return False, None, None, None, None, None, f"sqrt_guard@{idx}"
                r, sqr = out
                sqrt_qrs[idx] = sqr
            elif op == 7:
                r = self.const(lit7_table[node[3]])
            elif op == 11:
                out = self.atan_wide(wp, vals[node[1]], allow_tag12=allow_tag12)
                if out is None:
                    return False, None, None, None, None, None, f"atan_guard@{idx}"
                r, tag = out
                atan_tags[idx] = tag
            else:
                raise ValueError(f"Unknown op {op}")
            if not self.wf(r):
                return False, None, None, None, None, None, f"wf_fail@{idx}"
            vals.append(r)
        root = vals[-1]
        inf = self.infl(wp, root)
        slack = root[0][0] - inf
        passed = slack > 0
        return passed, slack, root[0][0] - inf, root[0], sqrt_qrs, atan_tags, ("ok" if passed else "slack<=0")


# ---- Transcendental 2^-96 constants (exact, derived from HOL26 / 35-digit pi) ----
def compute_exact_lit7_constants():
    # Exact 35-digit pi bracket -> matches G3Lit7.lean / HOL26
    PI_LO_F = F(31415926535897932384626433832795028, 10**34)
    PI_HI_F = F(31415926535897932384626433832795029, 10**34)
    PI = pqi_from_frac(PI_LO_F, PI_HI_F)
    PI2 = pqi_from_frac(PI_LO_F / 2, PI_HI_F / 2)

    def pqi_sqrt_exact(A):
        al, ah = A
        lo = math.isqrt(al << S)
        t = ah << S
        hi = math.isqrt(t)
        if hi * hi < t: hi += 1
        return (lo, hi)

    SQRT8 = pqi_sqrt_exact((8 * PS, 8 * PS))
    SQRT2 = pqi_sqrt_exact((2 * PS, 2 * PS))
    INV_SQRT8 = pqi_inv(SQRT8)

    # 128-bit sound atan(1/sqrt(8))
    B128 = 1 << 128
    def atan_pos_128(u_lo_128, u_hi_128):
        # 1/sqrt(8) ~ 0.35355: 24-term alternating series is exact to >120 bits!
        def eval_lo(u):
            u2l = (u * u) >> 128
            u2h = -((-(u * u)) >> 128)
            acc = 0; pl = u; ph = u
            for k in range(30):  # even count -> lower bound
                d = 2 * k + 1
                if k % 2 == 0: acc += pl // d
                else: acc -= (ph + d - 1) // d
                pl = (pl * u2l) >> 128
                ph = -((-(ph * u2h)) >> 128)
            return acc
        def eval_hi(u):
            u2l = (u * u) >> 128
            u2h = -((-(u * u)) >> 128)
            acc = 0; pl = u; ph = u
            for k in range(31):  # odd count -> upper bound
                d = 2 * k + 1
                if k % 2 == 0: acc += (ph + d - 1) // d
                else: acc -= pl // d
                pl = (pl * u2l) >> 128
                ph = -((-(ph * u2h)) >> 128)
            return acc
        return (eval_lo(u_lo_128) >> 32, -((-eval_hi(u_hi_128)) >> 32))

    ATAN_INV_S8 = atan_pos_128(INV_SQRT8[0] << 32, INV_SQRT8[1] << 32)
    ARCCOS_THIRD = pqi_sub(PI2, ATAN_INV_S8)
    SOL0 = pqi_sub((3 * ARCCOS_THIRD[0], 3 * ARCCOS_THIRD[1]), PI)
    TAU0 = pqi_sub((4 * PI[0], 4 * PI[1]), (20 * SOL0[0], 20 * SOL0[1]))
    MM1 = pqi_mul(pqi_mul(SOL0, SQRT8), pqi_inv(TAU0))
    MM2 = pqi_mul(pqi_mul(pqi_sub((6 * SOL0[0], 6 * SOL0[1]), PI), SQRT2),
                  pqi_inv((6 * TAU0[0], 6 * TAU0[1])))

    # Derived constants needed for 2D base face and 6D derivative Q(y):
    C_4MM1_PI = pqi_mul((4 * MM1[0], 4 * MM1[1]), pqi_inv(PI))
    C_8MM2_PI = pqi_mul((8 * MM2[0], 8 * MM2[1]), pqi_inv(PI))
    C_25 = pqi_mul(C_8MM2_PI, pqi_from_frac(F(25, 13), F(25, 13)))
    C_63 = pqi_mul(C_8MM2_PI, pqi_from_frac(F(63, 13), F(63, 13)))
    C_SOL = pqi_sub(C_4MM1_PI, C_63)
    # 2D base face constants:
    # gamma4(y1, 2.01, 2, y4, 2, 2) = sqrt(Delta)/12 + 8*mm1
    #   - (4*mm1/pi)*(3*pi/2 + atan_m1 + atan_m4)
    #   - (4*mm1/pi - 8*mm2/pi * 51/52) * dih2
    #   - (4*mm1/pi - 8*mm2/pi) * (dih3 + dih5 + dih6)
    # Note: 8*mm1 - (4*mm1/pi)*(3*pi/2) = 8*mm1 - 6*mm1 = 2*mm1 !! (EXACT PI CANCELLATION!!)
    TWO_MM1 = (2 * MM1[0], 2 * MM1[1])
    C_DIH2 = pqi_sub(C_4MM1_PI, pqi_mul(C_8MM2_PI, pqi_from_frac(F(51, 52), F(51, 52))))
    C_DIH356 = pqi_sub(C_4MM1_PI, C_8MM2_PI)
    return {
        "PI": PI, "PI2": PI2, "MM1": MM1, "MM2": MM2,
        "C_4MM1_PI": C_4MM1_PI, "C_8MM2_PI": C_8MM2_PI,
        "C_25": C_25, "C_63": C_63, "C_SOL": C_SOL,
        "TWO_MM1": TWO_MM1, "C_DIH2": C_DIH2, "C_DIH356": C_DIH356,
    }

if __name__ == "__main__":
    lit7 = compute_exact_lit7_constants()
    for k, (lo, hi) in lit7.items():
        print(f"  {k:10s}: [{lo/PS:.15f}, {hi/PS:.15f}]  width={(hi-lo)/PS:.3e}")
