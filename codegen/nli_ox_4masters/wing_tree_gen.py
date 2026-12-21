"""Self-contained pure-`Nat` `AA1` `WingSplitTree` builder for `emit_ox_4masters.py`.

Mirrors `WingAA1Core` and `WingDerivAA1Core` bit-for-bit using pure Python arbitrary-precision
integers (`2^56` fixed-point `AASN` + exact `Fraction` midpoints matching `OxI.qrMid`).
Zero external dependencies, zero hardcoded paths.
"""
from __future__ import annotations

import math
from fractions import Fraction as F

PS = 72057594037927936  # 2^56
PSSQ = PS * PS
FOUR_PSSQ = 4 * PSSQ
FOUR_PCUBE = 4 * PS * PS * PS


def qr_from_frac(f: F) -> tuple[int, int]:
    return (f.numerator, f.denominator - 1)


def qr_mid(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    fa = F(a[0], a[1] + 1)
    fb = F(b[0], b[1] + 1)
    return qr_from_frac((fa + fb) / 2)


def qr_rad(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    fa = F(a[0], a[1] + 1)
    fb = F(b[0], b[1] + 1)
    return qr_from_frac((fb - fa) / 2)


def qr_mid_compact(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    m = qr_mid(a, b)
    if m[1] <= 262144:
        return m
    fa = F(a[0], a[1] + 1)
    fb = F(b[0], b[1] + 1)
    fm = F(m[0], m[1] + 1)
    num = int(fm * 65536)
    for cnum in (num, num + 1):
        fc = F(cnum, 65536)
        if fa <= fc <= fb:
            return (cnum, 65535)
    return m


def _trunc_shift(x: int, k: int) -> int:
    return (x >> k) if x >= 0 else -((-x) >> k)


def _ceil_shift56(n: int) -> int:
    return 0 if n == 0 else (n >> 56) + 1


def _ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


class _AA:
    __slots__ = ("c", "a", "e")

    def __init__(self, c: int, a: tuple[int, ...] | None, e: int):
        self.c = c
        self.a = a
        self.e = e


_AA_4MM1PI = _AA(92854955965992574, None, 2788628890)
_AA_GCHI0 = _AA(70255459969707257, None, 5163203758)
_AA_GCHI1 = _AA(8968053966779887, None, 942291615)
_AA_NEG_HALF = _AA(-(1 << 55), None, 0)
_AA_NEG_ONE = _AA(-PS, None, 0)


def _aa_pos(x: _AA) -> bool:
    r = x.e if x.a is None else x.e + sum(abs(v) for v in x.a)
    return x.c >= r + 1


def _aa_lohi(x: _AA) -> tuple[int, int]:
    r = x.e if x.a is None else x.e + sum(abs(v) for v in x.a)
    return x.c - r, x.c + r


def _aa_pack_qr(q: tuple[int, int]) -> _AA:
    n, d = q
    den = d + 1
    if n >= 0:
        q0, r0 = divmod(n * PS, den)
        return _AA(q0, None, 0 if r0 == 0 else 1)
    q0, r0 = divmod((-n) * PS, den)
    return _AA(-q0, None, 0 if r0 == 0 else 1)


def _aa_pack_qr_up(q: tuple[int, int]) -> int:
    n, d = q
    return 0 if n < 0 else _ceil_div(n << 56, d + 1)


def _aa_mk_axis(i: int, c: int, v: int, e: int) -> _AA:
    lst = [0] * 6
    lst[i] = v
    return _AA(c, tuple(lst), e)


def _aa_var_and_sqr(i: int, lo: tuple[int, int], hi: tuple[int, int]) -> tuple[_AA, _AA]:
    mid = _aa_pack_qr(qr_mid(lo, hi))
    w = _aa_pack_qr_up(qr_rad(lo, hi))
    c, e = mid.c, mid.e
    w2 = w * w
    half_w2 = w2 >> 1
    c2 = _trunc_shift(c * c, 56) + (w2 >> 57)
    lin = _trunc_shift(2 * c * w, 56)
    err = 3 + _ceil_shift56(2 * abs(c) * e + 2 * w * e + e * e) + _ceil_shift56(half_w2)
    return _aa_mk_axis(i, c, w, e), _aa_mk_axis(i, c2, lin, err)


def _aa_s2(x: _AA) -> _AA:
    return _AA(2 * x.c, None if x.a is None else tuple(2 * v for v in x.a), 2 * x.e)


def _aa_s3(x: _AA) -> _AA:
    return _AA(3 * x.c, None if x.a is None else tuple(3 * v for v in x.a), 3 * x.e)


def _aa_s4(x: _AA) -> _AA:
    return _AA(4 * x.c, None if x.a is None else tuple(4 * v for v in x.a), 4 * x.e)


def _aa_sn4(x: _AA) -> _AA:
    return _AA(-4 * x.c, None if x.a is None else tuple(-4 * v for v in x.a), 4 * x.e)


def _aa_add(x: _AA, y: _AA) -> _AA:
    if x.a is None and y.a is None:
        return _AA(x.c + y.c, None, x.e + y.e)
    if x.a is None:
        return _AA(x.c + y.c, y.a, x.e + y.e)
    if y.a is None:
        return _AA(x.c + y.c, x.a, x.e + y.e)
    return _AA(x.c + y.c, tuple(a + b for a, b in zip(x.a, y.a)), x.e + y.e)


def _aa_sub(x: _AA, y: _AA) -> _AA:
    if x.a is None and y.a is None:
        return _AA(x.c - y.c, None, x.e + y.e)
    if x.a is None:
        return _AA(x.c - y.c, tuple(-b for b in y.a), x.e + y.e)
    if y.a is None:
        return _AA(x.c - y.c, x.a, x.e + y.e)
    return _AA(x.c - y.c, tuple(a - b for a, b in zip(x.a, y.a)), x.e + y.e)


def _aa_mul(x: _AA, y: _AA) -> _AA:
    if x.a is None and y.a is None:
        nl = abs(x.c) * y.e + abs(y.c) * x.e + x.e * y.e
        return _AA(_trunc_shift(x.c * y.c, 56), None, 1 + _ceil_shift56(nl))
    if x.a is None:
        ry = y.e + sum(abs(v) for v in y.a)
        nl = abs(x.c) * y.e + x.e * (abs(y.c) + ry)
        return _AA(_trunc_shift(x.c * y.c, 56), tuple(_trunc_shift(x.c * v, 56) for v in y.a), 7 + _ceil_shift56(nl))
    if y.a is None:
        return _aa_mul(y, x)
    rx = x.e + sum(abs(v) for v in x.a)
    ry = y.e + sum(abs(v) for v in y.a)
    nl = abs(x.c) * y.e + abs(y.c) * x.e + rx * ry
    a = tuple(_trunc_shift(x.c * yk + y.c * xk, 56) for xk, yk in zip(x.a, y.a))
    return _AA(_trunc_shift(x.c * y.c, 56), a, 7 + _ceil_shift56(nl))


def _aa_sqr(x: _AA) -> _AA:
    if x.a is None:
        nl = 2 * abs(x.c) * x.e + x.e * x.e
        return _AA(_trunc_shift(x.c * x.c, 56), None, 1 + _ceil_shift56(nl))
    rlin = sum(abs(v) for v in x.a)
    rlin2 = rlin * rlin
    c = ((abs(x.c) * abs(x.c)) >> 56) + (rlin2 >> 57)
    a = tuple(_trunc_shift(2 * x.c * v, 56) for v in x.a)
    nl = 2 * abs(x.c) * x.e + 2 * rlin * x.e + x.e * x.e
    return _AA(c, a, 8 + _ceil_shift56(nl) + _ceil_shift56(rlin2 >> 1))


def _aa_inv_pos(x: _AA) -> _AA | None:
    l, h = _aa_lohi(x)
    if l <= 0:
        return None
    if x.a is None:
        lo = PSSQ // h
        hi = _ceil_div(PSSQ, l)
        mid = (lo + hi) >> 1
        return _AA(mid, None, hi - mid)
    lh = l + h
    a_neg = _ceil_div(FOUR_PCUBE, lh * lh)
    g_lo = FOUR_PSSQ // lh
    g_hi = max(_ceil_div(PSSQ, l) + _ceil_shift56(a_neg * l), _ceil_div(PSSQ, h) + _ceil_shift56(a_neg * h))
    mid = (g_lo + g_hi) >> 1
    c1 = mid + _trunc_shift(-a_neg * x.c, 56)
    b = tuple(_trunc_shift(-a_neg * v, 56) for v in x.a)
    return _AA(c1, b, (g_hi - mid) + 7 + _ceil_shift56(a_neg * x.e))


def _aa_sqrt_const(x: _AA) -> _AA | None:
    l, h = _aa_lohi(x)
    if l <= 0:
        return None
    slo = math.isqrt(l * PS)
    shi = math.isqrt(h * PS) + 1
    if slo == 0:
        return None
    mid = (slo + shi) >> 1
    return _AA(mid, None, shi - mid)


def _aa_sqrt_pos(x: _AA) -> _AA | None:
    if x.a is None:
        return _aa_sqrt_const(x)
    l, h = _aa_lohi(x)
    if l <= 0:
        return None
    slo = math.isqrt(l * PS)
    shi = math.isqrt(h * PS) + 1
    if slo == 0:
        return None
    k = PSSQ // (slo + shi)
    if k == 0:
        return None
    clo = _ceil_div(k * slo * slo, PSSQ)
    chi = _ceil_div(k * shi * shi, PSSQ)
    if clo > slo or chi > shi:
        return None
    glo = min(slo - clo, shi - chi)
    ghi = _ceil_div(PSSQ, 4 * k)
    if glo > ghi:
        return None
    mid = (glo + ghi) >> 1
    c1 = mid + _trunc_shift(k * x.c, 56)
    b = tuple(_trunc_shift(k * v, 56) for v in x.a)
    return _AA(c1, b, (ghi - mid) + 7 + _ceil_shift56(k * x.e))


def _pick_dim(ro: _AA | None, lo: list[tuple[int, int]], hi: list[tuple[int, int]]) -> int:
    if ro is not None and ro.a is not None:
        vals = [abs(v) for v in ro.a]
    else:
        vals = [_aa_pack_qr_up(qr_rad(lo[i], hi[i])) for i in range(6)]
    return max(range(6), key=lambda i: (vals[i], i))


def _geom(lo: list[tuple[int, int]], hi: list[tuple[int, int]]):
    ys, xs = [], []
    for i in range(6):
        yi, xi = _aa_var_and_sqr(i, lo[i], hi[i])
        ys.append(yi)
        xs.append(xi)
    y0, y1, y2, y3, y4, y5 = ys
    x0, x1, x2, x3, x4, x5 = xs
    t18 = _aa_sub(_aa_add(x1, x2), x3)
    t22 = _aa_sub(_aa_add(x0, x2), x4)
    t25 = _aa_add(x0, x1)
    t26 = _aa_sub(t25, x5)
    d31 = _aa_mul(_aa_s4(x0), _aa_mul(x1, x2))
    D = _aa_add(
        _aa_sub(_aa_sub(_aa_sub(d31, _aa_mul(x0, _aa_sqr(t18))), _aa_mul(x1, _aa_sqr(t22))), _aa_mul(x2, _aa_sqr(t26))),
        _aa_mul(_aa_mul(t18, t22), t26),
    )
    S = _aa_add(_aa_add(t25, x2), _aa_add(_aa_add(x3, x4), x5))
    dX0 = _aa_add(_aa_mul(_aa_sub(x5, x4), _aa_sub(x2, x1)), _aa_mul(x3, _aa_sub(_aa_sub(S, _aa_s2(x3)), _aa_s3(x0))))
    dX1 = _aa_add(_aa_mul(_aa_sub(x3, x5), _aa_sub(x0, x2)), _aa_mul(x4, _aa_sub(_aa_sub(S, _aa_s2(x4)), _aa_s3(x1))))
    dX2 = _aa_add(_aa_mul(_aa_sub(x3, x4), _aa_sub(x0, x1)), _aa_mul(x5, _aa_sub(_aa_sub(S, _aa_s2(x5)), _aa_s3(x2))))
    dX3 = _aa_add(_aa_mul(_aa_sub(x4, x2), _aa_sub(x1, x5)), _aa_mul(x0, _aa_sub(_aa_sub(S, _aa_s2(x0)), _aa_s3(x3))))
    dX4 = _aa_add(_aa_mul(_aa_sub(x5, x0), _aa_sub(x2, x3)), _aa_mul(x1, _aa_sub(_aa_sub(S, _aa_s2(x1)), _aa_s3(x4))))
    dX5 = _aa_add(_aa_mul(_aa_sub(x3, x1), _aa_sub(x0, x4)), _aa_mul(x2, _aa_sub(_aa_sub(S, _aa_s2(x2)), _aa_s3(x5))))
    return ys, xs, D, (dX0, dX1, dX2, dX3, dX4, dX5)


def eval_d2_wing(g_half: bool, lm: list[bool], cB_q: tuple[int, int], lo: list[tuple[int, int]], hi: list[tuple[int, int]]) -> _AA | None:
    negG = _AA_NEG_HALF if g_half else _AA_NEG_ONE
    ng0 = _aa_mul(_AA_GCHI0, negG)
    dc1 = _aa_mul(_AA_GCHI1, negG)
    twoDc1 = _aa_add(dc1, dc1)
    cm = _aa_mul(_AA_4MM1PI, negG)
    cB = _aa_pack_qr(cB_q)
    ng0B = _aa_add(ng0, cB)
    cmB = _aa_add(cm, cB)
    cVol = _aa_pack_qr((1, 23) if g_half else (1, 11))
    ys, xs, D, (dX0, dX1, dX2, dX3, _dX4, dX5) = _geom(lo, hi)
    y0, y1, y2, y3, y4, y5 = ys
    x0, x1, x2, x3, x4, x5 = xs
    abA, acA, bcA = _aa_add(y1, y0), _aa_add(y1, y5), _aa_add(y0, y5)
    Ua = _aa_mul(_aa_mul(_aa_add(abA, y5), _aa_sub(abA, y5)), _aa_mul(_aa_sub(acA, y0), _aa_sub(bcA, y1)))
    abB, acB, bcB = _aa_add(y1, y2), _aa_add(y1, y3), _aa_add(y2, y3)
    Ub = _aa_mul(_aa_mul(_aa_add(abB, y3), _aa_sub(abB, y3)), _aa_mul(_aa_sub(acB, y2), _aa_sub(bcB, y1)))
    invUa, invUb, invD = _aa_inv_pos(Ua), _aa_inv_pos(Ub), _aa_inv_pos(D)
    if invUa is None or invUb is None or invD is None:
        return None
    c1 = _aa_add(ng0, _aa_mul(y1, dc1))
    cm2_0 = _aa_sub(ng0B, _aa_mul(y0, dc1)) if lm[0] else _aa_sub(cmB, _aa_mul(y0, twoDc1))
    cd0 = _aa_add(_aa_mul(ng0, _aa_sub(y1, y0)), _aa_mul(cB, y1)) if lm[0] else _aa_sub(_aa_mul(cmB, y1), _aa_mul(c1, y0))
    cm2_2 = _aa_sub(ng0, _aa_mul(y2, dc1))
    cd2 = _aa_mul(ng0, _aa_sub(y1, y2))
    cm2_3 = _aa_sub(ng0, _aa_mul(y3, dc1)) if lm[3] else _aa_sub(cm, _aa_mul(y3, twoDc1))
    cd3 = _aa_mul(ng0, _aa_sub(y1, y3)) if lm[3] else _aa_sub(_aa_mul(cm, y1), _aa_mul(c1, y3))
    cm2_4 = _aa_sub(ng0, _aa_mul(y4, dc1))
    cd4 = _aa_mul(ng0, _aa_sub(y1, y4))
    cm2_5 = _aa_sub(ng0, _aa_mul(y5, dc1))
    cd5 = _aa_mul(ng0, _aa_sub(y1, y5))
    opp = _aa_mul(cd4, y4)
    termA = _aa_mul(_aa_add(_aa_mul(_aa_mul(cd0, y0), dX2), _aa_mul(_aa_mul(cd5, y5), dX3)), invUa)
    termB = _aa_mul(_aa_add(_aa_mul(_aa_mul(cd2, y2), dX0), _aa_mul(_aa_mul(cd3, y3), dX5)), invUb)
    y1dX1 = _aa_mul(y1, dX1)
    alg1 = _aa_add(_aa_mul(y1dX1, cVol), _aa_s2(_aa_sub(_aa_sub(opp, termA), termB)))
    twoY1 = _aa_s2(y1)
    ddX0 = _aa_mul(twoY1, _aa_sub(_aa_add(x3, x4), x5))
    ddX1 = _aa_sn4(_aa_mul(y1, x4))
    ddX2 = _aa_mul(twoY1, _aa_sub(_aa_add(x5, x4), x3))
    ddX3 = _aa_mul(twoY1, _aa_sub(_aa_add(x0, x4), x2))
    ddX5 = _aa_mul(twoY1, _aa_sub(_aa_add(x2, x4), x0))
    fourY1 = _aa_s4(y1)
    dUa = _aa_mul(fourY1, _aa_sub(_aa_add(x0, x5), x1))
    dUb = _aa_mul(fourY1, _aa_sub(_aa_add(x2, x3), x1))
    mOpp = _aa_mul(cm2_4, y4)
    mDnA = _aa_add(_aa_mul(y0, _aa_add(_aa_mul(cm2_0, dX2), _aa_mul(cd0, ddX2))), _aa_mul(y5, _aa_add(_aa_mul(cm2_5, dX3), _aa_mul(cd5, ddX3))))
    mDnB = _aa_add(_aa_mul(y2, _aa_add(_aa_mul(cm2_2, dX0), _aa_mul(cd2, ddX0))), _aa_mul(y3, _aa_add(_aa_mul(cm2_3, dX5), _aa_mul(cd3, ddX5))))
    mDTermA = _aa_mul(_aa_sub(mDnA, _aa_mul(termA, dUa)), invUa)
    mDTermB = _aa_mul(_aa_sub(mDnB, _aa_mul(termB, dUb)), invUb)
    mAlg1 = _aa_add(_aa_mul(_aa_add(dX1, _aa_mul(y1, ddX1)), cVol), _aa_s2(_aa_sub(_aa_sub(mOpp, mDTermA), mDTermB)))
    return _aa_sub(_aa_mul(alg1, _aa_mul(y1dX1, invD)), mAlg1)


def eval_d4_full(g_half: bool, lm: list[bool], cB_q: tuple[int, int], lo: list[tuple[int, int]], hi: list[tuple[int, int]]) -> _AA | None:
    negG = _AA_NEG_HALF if g_half else _AA_NEG_ONE
    ng0 = _aa_mul(_AA_GCHI0, negG)
    dc1 = _aa_mul(_AA_GCHI1, negG)
    cm = _aa_mul(_AA_4MM1PI, negG)
    cB = _aa_pack_qr(cB_q)
    cVol = _aa_pack_qr((1, 23) if g_half else (1, 11))
    ys, _xs, D, (_dX0, dX1, dX2, dX3, dX4, dX5) = _geom(lo, hi)
    y0, y1, y2, y3, y4, y5 = ys
    abA, acA, bcA = _aa_add(y3, y1), _aa_add(y3, y2), _aa_add(y1, y2)
    Ua = _aa_mul(_aa_mul(_aa_add(abA, y2), _aa_sub(abA, y2)), _aa_mul(_aa_sub(acA, y1), _aa_sub(bcA, y3)))
    abB, acB, bcB = _aa_add(y3, y4), _aa_add(y3, y5), _aa_add(y4, y5)
    Ub = _aa_mul(_aa_mul(_aa_add(abB, y5), _aa_sub(abB, y5)), _aa_mul(_aa_sub(acB, y4), _aa_sub(bcB, y3)))
    invUa, invUb, sD = _aa_inv_pos(Ua), _aa_inv_pos(Ub), _aa_sqrt_const(D)
    if invUa is None or invUb is None or sD is None:
        return None
    c = [_aa_add(ng0, _aa_mul(ys[k], dc1)) if lm[k] else cm for k in range(6)]
    c[0] = _aa_add(c[0], cB)
    opp = _aa_mul(_aa_sub(_aa_mul(c[0], y3), _aa_mul(c[3], y0)), y0)
    nA = _aa_add(_aa_mul(_aa_mul(_aa_sub(_aa_mul(c[1], y3), _aa_mul(c[3], y1)), y1), dX5),
                 _aa_mul(_aa_mul(_aa_sub(_aa_mul(c[2], y3), _aa_mul(c[3], y2)), y2), dX4))
    nB = _aa_add(_aa_mul(_aa_mul(_aa_sub(_aa_mul(c[4], y3), _aa_mul(c[3], y4)), y4), dX2),
                 _aa_mul(_aa_mul(_aa_sub(_aa_mul(c[5], y3), _aa_mul(c[3], y5)), y5), dX1))
    alg4 = _aa_add(_aa_mul(_aa_mul(y3, dX3), cVol), _aa_s2(_aa_sub(_aa_sub(opp, _aa_mul(nA, invUa)), _aa_mul(nB, invUb))))
    bf = _aa_add(_aa_mul(y3, _aa_pack_qr((62500, 106928))), _aa_pack_qr((-157500, 106928)))
    return _aa_add(alg4, _aa_mul(bf, sD))


def eval_d2_deriv(g_half: bool, lm: list[bool], cB_q: tuple[int, int], cBb_q: tuple[int, int], lo: list[tuple[int, int]], hi: list[tuple[int, int]]) -> _AA | None:
    negG = _AA_NEG_HALF if g_half else _AA_NEG_ONE
    ng0 = _aa_mul(_AA_GCHI0, negG)
    dc1 = _aa_mul(_AA_GCHI1, negG)
    cm = _aa_mul(_AA_4MM1PI, negG)
    cB = _aa_pack_qr(cB_q)
    cBb = _aa_pack_qr(cBb_q)
    cVol = _aa_pack_qr((1, 23) if g_half else (1, 11))
    ys, _xs, D, (dX0, dX1, dX2, dX3, dX4, dX5) = _geom(lo, hi)
    y0, y1, y2, y3, y4, y5 = ys
    abA, acA, bcA = _aa_add(y1, y0), _aa_add(y1, y5), _aa_add(y0, y5)
    Ua = _aa_mul(_aa_mul(_aa_add(abA, y5), _aa_sub(abA, y5)), _aa_mul(_aa_sub(acA, y0), _aa_sub(bcA, y1)))
    abB, acB, bcB = _aa_add(y1, y2), _aa_add(y1, y3), _aa_add(y2, y3)
    Ub = _aa_mul(_aa_mul(_aa_add(abB, y3), _aa_sub(abB, y3)), _aa_mul(_aa_sub(acB, y2), _aa_sub(bcB, y1)))
    invUa, invUb, sD = _aa_inv_pos(Ua), _aa_inv_pos(Ub), _aa_sqrt_pos(D)
    if invUa is None or invUb is None or sD is None:
        return None
    invsD, invy1 = _aa_inv_pos(sD), _aa_inv_pos(y1)
    if invsD is None or invy1 is None:
        return None
    t = _aa_mul(_aa_sub(_AA(0, None, 0), dX4), _aa_mul(_AA(1 << 55, None, 0), _aa_mul(invsD, invy1)))
    _, th = _aa_lohi(t)
    # Conservative upper bound on pi/2 + atan(t_hi) matching siAtanValue56K
    ahi = int((math.pi / 2 + math.atan(th / PS)) * PS) + 256
    dih_hi = _AA(ahi, None, 0)
    mkC = lambda lmk, yk: _aa_add(ng0, _aa_mul(yk, dc1)) if lmk else cm
    c1 = mkC(lm[1], y1)
    mkCd = lambda lmk, yk: _aa_mul(ng0, _aa_sub(y1, yk)) if (lm[1] and lmk) else _aa_sub(_aa_mul(mkC(lmk, yk), y1), _aa_mul(c1, yk))
    c0B = _aa_add(mkC(lm[0], y0), cB)
    cd0 = _aa_sub(_aa_mul(c0B, y1), _aa_mul(c1, y0))
    cd2 = mkCd(lm[2], y2)
    cd3 = mkCd(lm[3], y3)
    cd4 = mkCd(lm[4], y4)
    cd5 = mkCd(lm[5], y5)
    opp = _aa_mul(cd4, y4)
    nA = _aa_add(_aa_mul(_aa_mul(cd0, y0), dX2), _aa_mul(_aa_mul(cd5, y5), dX3))
    nB = _aa_add(_aa_mul(_aa_mul(cd2, y2), dX0), _aa_mul(_aa_mul(cd3, y3), dX5))
    alg2 = _aa_add(_aa_mul(_aa_mul(y1, dX1), cVol), _aa_s2(_aa_sub(_aa_sub(opp, _aa_mul(nA, invUa)), _aa_mul(nB, invUb))))
    return _aa_add(alg2, _aa_mul(_aa_add(cBb, _aa_mul(dih_hi, dc1)), sD))


def expand_d2_cover_tree(tr, leaves_q, g_half: bool, lm: list[bool], cB_q: tuple[int, int]):
    """Convert a `build_tree` cover tree into an explicit zero-waste `WingSplitTree`."""
    def exp_leaf(lo, hi, d):
        r = eval_d2_wing(g_half, lm, cB_q, lo, hi)
        if r is not None and _aa_pos(r):
            return ("leaf",)
        if d == 0:
            raise RuntimeError(f"d2 leaf failed AA1 depth 4: {lo}..{hi}")
        dim = _pick_dim(r, lo, hi)
        mid = qr_mid(lo[dim], hi[dim])
        lh = list(hi); lh[dim] = mid
        rl = list(lo); rl[dim] = mid
        return ("node", dim, mid, exp_leaf(lo, lh, d - 1), exp_leaf(rl, hi, d - 1))

    def walk(node, clo, chi):
        if node[0] == "cert":
            return exp_leaf(clo, chi, 4)
        _, dim, cut, l, r = node
        mid = qr_from_frac(cut)
        lh = list(chi); lh[dim] = mid
        rl = list(clo); rl[dim] = mid
        return ("node", dim, mid, walk(l, clo, lh), walk(r, rl, chi))

    rlo, rhi = leaves_q
    return walk(tr, rlo, rhi)


def build_d4_tree(g_half: bool, lm: list[bool], cB_q: tuple[int, int], rlo: list[tuple[int, int]], rhi: list[tuple[int, int]]):
    def rec(lo, hi, d):
        r = eval_d4_full(g_half, lm, cB_q, lo, hi)
        if r is not None and _aa_pos(r):
            return ("leaf",)
        if d == 0:
            raise RuntimeError(f"d4Full failed AA1: {lo}..{hi}")
        dim = _pick_dim(r, lo, hi)
        mid = qr_mid_compact(lo[dim], hi[dim])
        lh = list(hi); lh[dim] = mid
        rl = list(lo); rl[dim] = mid
        return ("node", dim, mid, rec(lo, lh, d - 1), rec(rl, hi, d - 1))
    return rec(rlo, rhi, 8)


def build_d1_tree(g_half: bool, lm: list[bool], cB_q: tuple[int, int], cBb_q: tuple[int, int], rlo: list[tuple[int, int]], rhi: list[tuple[int, int]]):
    def rec(lo, hi, d):
        r = eval_d2_deriv(g_half, lm, cB_q, cBb_q, lo, hi)
        if r is not None and _aa_pos(r):
            return ("leaf",)
        if d == 0:
            raise RuntimeError(f"d1 failed AA1: {lo}..{hi}")
        best = None
        for i in range(6):
            if lo[i] == hi[i]:
                continue
            mid = qr_mid_compact(lo[i], hi[i])
            lh = list(hi); lh[i] = mid
            rl = list(lo); rl[i] = mid
            r1 = eval_d2_deriv(g_half, lm, cB_q, cBb_q, lo, lh)
            r2 = eval_d2_deriv(g_half, lm, cB_q, cBb_q, rl, hi)
            if r1 is None or r2 is None:
                continue
            if _aa_pos(r1) and _aa_pos(r2):
                best = (10**30, i, mid)
                break
            l1, l2 = _aa_lohi(r1)[0], _aa_lohi(r2)[0]
            # Prefer closing one child immediately (0 penalty), else maximize sum of negative shortfalls
            score = min(l1, 0) + min(l2, 0)
            if best is None or score > best[0]:
                best = (score, i, mid)
        if best is None:
            raise RuntimeError(f"d1 no valid split: {lo}..{hi}")
        _, dim, mid = best
        lh = list(hi); lh[dim] = mid
        rl = list(lo); rl[dim] = mid
        return ("node", dim, mid, rec(lo, lh, d - 1), rec(rl, hi, d - 1))
    return rec(rlo, rhi, 30)


def tree_leaf_count(t) -> int:
    return 1 if t[0] == "leaf" else tree_leaf_count(t[3]) + tree_leaf_count(t[4])


def fmt_wing_tree(t) -> str:
    if t[0] == "leaf":
        return ".leaf"
    _, dim, (n, d), l, r = t
    return f"(.node {dim} ⟨({n} : Int), {d}⟩ {fmt_wing_tree(l)} {fmt_wing_tree(r)})"
