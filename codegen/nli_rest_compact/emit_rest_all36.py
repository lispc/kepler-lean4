#!/usr/bin/env python3
"""Zero-Mathlib Compact `Rest + Tsk` Certificate Emitter (`codegen/nli_rest_compact/emit_rest_all36.py`).

Self-contained emitter for ALL 36 open `Rest` (34) + `Tsk` (2) nonlinear inequality debts
plus all 4 shared lemmas (`40` pre-solved, disk-audited `RestCompact-L2plus-v1` JSON packs,
bundled in `codegen/nli_rest_compact/seeds/certs_json.tar.gz`).

Supports:
- `--engine flat56` (default): bridges onto `RestCompact.Flat56Core` (`LpCompact.FlatCore`
  `2^56` flat 28-field `FlatJet6`, active-coord skip, hoisted `fInv`/`fSqr`, pure-`Int`
  `fSqrtBracket56`, `pCheckDualChol56`) with `set_option Elab.async false` on all shards.
- `--engine l2plus`: emits `RestCompact.Core` (`2^-96` packed jets) shards.
- `--l2plus-trees <CertId>:<tree_id> ...` (or `--l2plus-certs <CertId> ...`): automatic
  per-tree / per-cert fallback to `l2plus` while exporting unified `checkRestTreeAny`
  (`{t_id}_ok_any`) so downstream assembly never changes a single line!
- 100% offline materialization directly from `seeds/certs_json.tar.gz` (ZERO hardcoded
  author-local paths) + deterministic `manifest_rest_all36.sha256` verification.
"""

from __future__ import annotations

import argparse
import json
import math
import re
import sys
import tarfile
import tempfile
from fractions import Fraction as F
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from codegen.lib import emit  # noqa: E402

GENERATOR_ID = "codegen/nli_rest_compact/emit_rest_all36.py"
DEFAULT_SEEDS_TAR = SCRIPT_DIR / "seeds" / "certs_json.tar.gz"
FLAT56_IMPORT = "Kepler.Nli.Engines.RestCompact.Flat56Core"
ANALYTIC56_IMPORT = "Kepler.Nli.Engines.RestCompact.Analytic56Core"
G3ANALYTIC_IMPORT = "Kepler.Nli.Engines.RestCompact.Gamma3fAnalytic56Core"
L2PLUS_IMPORT = "Kepler.Nli.Engines.RestCompact.Core"
SCALE_SQRT = 10**12

DIH_PERMS = [
    (0, 1, 2, 3, 4, 5),
    (1, 2, 0, 4, 5, 3),
    (2, 0, 1, 5, 3, 4),
    (3, 2, 4, 0, 5, 1),
    (4, 0, 5, 1, 3, 2),
    (5, 0, 4, 2, 3, 1),
]

CG_MAP = {
    "rad2>2": ".rad2Gt2",
    "rad2<2": ".rad2Lt2",
    "eta126>": ".eta126Gt",
    "eta126<": ".eta126Lt",
    "eta126>2": ".eta126Gt2",
    "eta135>": ".eta135Gt",
}

SYM_MAP = {
    "ID": ".id",
    "V4": ".v4",
    "Z2_12_45": ".z2_12_45",
    "Z2_14_25": ".z2_14_25",
    "Z2_15_24": ".z2_15_24",
}

Z2_PAIR_TO_MODE = {
    (1, 2): ".p12",
    (4, 5): ".p45",
    (1, 4): ".p14",
    (2, 5): ".p25",
    (1, 5): ".p15",
    (2, 4): ".p24",
}


# =========================================================================
# 1. Bit-Exact Packed-Jet Mirror (`2^-56` FlatCore & `2^-96` L2+) for `sqrt`
# =========================================================================

class JetArith:
    def __init__(self, bits: int, flat_err: bool):
        self.bits = bits
        self.ps = 1 << bits
        self.flat_err = flat_err

    def pfloor(self, x: int) -> int:
        return x >> self.bits

    def pceil(self, x: int) -> int:
        return -((-x) >> self.bits)

    def pack_qr_lo(self, q: F) -> int:
        return (q.numerator * self.ps) // q.denominator

    def pack_qr_hi(self, q: F) -> int:
        return -((-q.numerator * self.ps) // q.denominator)

    def pqi_add(self, a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        return (a[0] + b[0], a[1] + b[1])

    def pqi_sub(self, a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        return (a[0] - b[1], a[1] - b[0])

    def pqi_mul(self, a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
        al, ah = a
        bl, bh = b
        if (al == 0 and ah == 0) or (bl == 0 and bh == 0):
            return (0, 0)
        if 0 <= bl:
            if 0 <= al:
                return (self.pfloor(al * bl), self.pceil(ah * bh))
            elif ah <= 0:
                return (self.pfloor(al * bh), self.pceil(ah * bl))
            else:
                return (self.pfloor(al * bh), self.pceil(ah * bh))
        elif bh <= 0:
            if 0 <= al:
                return (self.pfloor(ah * bl), self.pceil(al * bh))
            elif ah <= 0:
                return (self.pfloor(ah * bh), self.pceil(al * bl))
            else:
                return (self.pfloor(ah * bl), self.pceil(al * bl))
        else:
            if 0 <= al:
                return (self.pfloor(ah * bl), self.pceil(ah * bh))
            elif ah <= 0:
                return (self.pfloor(al * bh), self.pceil(al * bl))
            else:
                return (self.pfloor(min(al * bh, ah * bl)), self.pceil(max(al * bl, ah * bh)))

    def pqi_abs_max(self, a: tuple[int, int]) -> int:
        return max(-a[0], a[1])

    def pjet_cst(self, q: F) -> dict:
        v = (self.pack_qr_lo(q), self.pack_qr_hi(q))
        return {"v": v, "g": [(0, 0)] * 6, "e": [[(0, 0)] * 6 for _ in range(6)], "const": True}

    def pjet_var(self, k: int, cq: list[F]) -> dict:
        v = (self.pack_qr_lo(cq[k]), self.pack_qr_hi(cq[k]))
        g = [(self.ps, self.ps) if i == k else (0, 0) for i in range(6)]
        return {"v": v, "g": g, "e": [[(0, 0)] * 6 for _ in range(6)], "const": False}

    def pjet_add(self, A: dict, B: dict) -> dict:
        v = self.pqi_add(A["v"], B["v"])
        g = [self.pqi_add(A["g"][i], B["g"][i]) for i in range(6)]
        e = [[self.pqi_add(A["e"][i][j], B["e"][i][j]) for j in range(6)] for i in range(6)]
        return {"v": v, "g": g, "e": e, "const": A["const"] and B["const"]}

    def pjet_sub(self, A: dict, B: dict) -> dict:
        v = self.pqi_sub(A["v"], B["v"])
        g = [self.pqi_sub(A["g"][i], B["g"][i]) for i in range(6)]
        e = [[self.pqi_sub(A["e"][i][j], B["e"][i][j]) for j in range(6)] for i in range(6)]
        return {"v": v, "g": g, "e": e, "const": A["const"] and B["const"]}

    def pjet_pPB(self, wp: list[int], A: dict, i: int) -> tuple[int, int]:
        lo, hi = A["g"][i]
        for j in range(6):
            wj = wp[j]
            if wj > 0:
                eij = A["e"][i][j] if j <= i else A["e"][j][i]
                am = self.pqi_abs_max(eij)
                m = 0 if am == 0 else self.pceil(am * wj)
                lo -= m
                hi += m
        return (lo, hi)

    def pjet_pVB(self, wp: list[int], A: dict) -> tuple[int, int]:
        if A["const"]:
            return A["v"]
        lo, hi = A["v"]
        lin = 0
        for i in range(6):
            wi = wp[i]
            if wi > 0:
                am = self.pqi_abs_max(A["g"][i])
                if am > 0:
                    lin += self.pceil(am * wi)
        quad = 0
        if self.flat_err:
            for i in range(6):
                wi = wp[i]
                if wi <= 0:
                    continue
                row = 0
                for j in range(6):
                    wj = wp[j]
                    if wj <= 0:
                        continue
                    eij = A["e"][i][j] if j <= i else A["e"][j][i]
                    am = self.pqi_abs_max(eij)
                    if am > 0:
                        row += self.pceil(wj * am)
                if row > 0:
                    quad += self.pceil(wi * row)
        else:
            for i in range(6):
                wi = wp[i]
                if wi <= 0:
                    continue
                for j in range(6):
                    wj = wp[j]
                    if wj <= 0:
                        continue
                    eij = A["e"][i][j] if j <= i else A["e"][j][i]
                    quad += self.pceil(self.pceil(self.pqi_abs_max(eij) * wi) * wj)
        half_q = (quad + 1) >> 1
        rad = lin + half_q
        return (lo - rad, hi + rad)

    def pjet_mul(self, wp: list[int], A: dict, B: dict) -> dict:
        if B["const"]:
            bv = B["v"]
            v = self.pqi_mul(A["v"], bv)
            g = [self.pqi_mul(bv, A["g"][i]) for i in range(6)]
            e = [[self.pqi_mul(bv, A["e"][i][j] if j <= i else A["e"][j][i]) for j in range(6)] for i in range(6)]
            return {"v": v, "g": g, "e": e, "const": A["const"]}
        if A["const"]:
            return self.pjet_mul(wp, B, A)
        VA = self.pjet_pVB(wp, A)
        VB = self.pjet_pVB(wp, B)
        PA = [self.pjet_pPB(wp, A, i) for i in range(6)]
        PB = [self.pjet_pPB(wp, B, i) for i in range(6)]
        v = self.pqi_mul(A["v"], B["v"])
        g = [self.pqi_add(self.pqi_mul(A["v"], B["g"][i]), self.pqi_mul(B["v"], A["g"][i])) for i in range(6)]
        e = [[(0, 0)] * 6 for _ in range(6)]
        for i in range(6):
            for j in range(i + 1):
                t1 = self.pqi_add(self.pqi_mul(VA, B["e"][i][j]), self.pqi_mul(PB[i], PA[j]))
                t2 = self.pqi_add(self.pqi_mul(VB, A["e"][i][j]), self.pqi_mul(PA[i], PB[j]))
                s = self.pqi_add(t1, t2)
                e[i][j] = s
                e[j][i] = s
        return {"v": v, "g": g, "e": e, "const": False}

    def sqrt_brackets_from_pqi(self, I: tuple[int, int]) -> tuple[F, F]:
        ilo, ihi = I
        assert ilo > 0, f"Non-positive sqrt argument lower bound: {ilo}"
        S2 = SCALE_SQRT * SCALE_SQRT
        n_lo = math.isqrt((ilo * S2) // self.ps)
        while n_lo * n_lo * self.ps > ilo * S2:
            n_lo -= 1
        assert n_lo > 0
        num_hi = (ihi * S2 + self.ps - 1) // self.ps
        n_hi = math.isqrt(num_hi)
        while n_hi * n_hi * self.ps < ihi * S2:
            n_hi += 1
        return F(n_lo, SCALE_SQRT), F(n_hi, SCALE_SQRT)

    def pqi_neg(self, a: tuple[int, int]) -> tuple[int, int]:
        return (-a[1], -a[0])

    def pqi_dbl(self, a: tuple[int, int]) -> tuple[int, int]:
        return (a[0] + a[0], a[1] + a[1])

    def pqi_inf(self, v: tuple[int, int], r: int) -> tuple[int, int]:
        return v if r == 0 else (v[0] - r, v[1] + r)

    def zt_mul(self, a: int, w: int) -> int:
        return 0 if a == 0 else ((a * w) >> self.bits) + 1

    def compute_delta6_sqrt4_analytic(self, lo: list[F], hi: list[F]) -> list[F]:
        cq = [(lo[i] + hi[i]) / 2 for i in range(6)]
        wq = [(hi[i] - lo[i]) / 2 for i in range(6)]
        add, sub, dbl, mul = self.pqi_add, self.pqi_sub, self.pqi_dbl, self.pqi_mul
        y = [(self.pack_qr_lo(c), self.pack_qr_hi(c)) for c in cq]
        w = [self.pack_qr_hi(wi) for wi in wq]
        Y = [self.pqi_inf(y[i], w[i]) for i in range(6)]
        x = [mul(y[i], y[i]) for i in range(6)]
        X = [mul(Y[i], Y[i]) for i in range(6)]
        S = add(add(add(x[0], x[1]), x[2]), add(add(x[3], x[4]), x[5]))
        SX = add(add(add(X[0], X[1]), X[2]), add(add(X[3], X[4]), X[5]))

        def mk_dx_v(x1, x2, x3, x4, x5, x6, Sv):
            return add(mul(sub(x5, x3), sub(x2, x6)), mul(x1, sub(sub(Sv, dbl(x1)), add(dbl(x4), x4))))

        def yij(i, j):
            return dbl(dbl(mul(Y[i], Y[j])))

        dxv = [
            mk_dx_v(x[3], x[2], x[4], x[0], x[5], x[1], S),
            mk_dx_v(x[4], x[0], x[5], x[1], x[3], x[2], S),
            mk_dx_v(x[5], x[0], x[4], x[2], x[3], x[1], S),
            mk_dx_v(x[0], x[1], x[2], x[3], x[4], x[5], S),
            mk_dx_v(x[1], x[2], x[0], x[4], x[5], x[3], S),
            mk_dx_v(x[2], x[0], x[1], x[5], x[3], x[4], S),
        ]
        a1 = sub(add(x[1], x[2]), x[3])
        a2 = sub(add(x[0], x[2]), x[4])
        a3 = sub(add(x[0], x[1]), x[5])
        Dv = add(sub(sub(sub(dbl(dbl(mul(x[0], mul(x[1], x[2])))),
                             mul(x[0], mul(a1, a1))),
                         mul(x[1], mul(a2, a2))),
                     mul(x[2], mul(a3, a3))),
                 mul(mul(a1, a2), a3))
        g = [dbl(mul(y[i], dxv[i])) for i in range(6)]
        h00 = sub(dbl(mk_dx_v(X[3], X[2], X[4], X[0], X[5], X[1], SX)), dbl(dbl(dbl(mul(X[0], X[3])))))
        h10 = mul(yij(1, 0), sub(add(X[3], X[4]), X[5]))
        h11 = sub(dbl(mk_dx_v(X[4], X[0], X[5], X[1], X[3], X[2], SX)), dbl(dbl(dbl(mul(X[1], X[4])))))
        h20 = mul(yij(2, 0), sub(add(X[3], X[5]), X[4]))
        h21 = mul(yij(2, 1), sub(add(X[4], X[5]), X[3]))
        h22 = sub(dbl(mk_dx_v(X[5], X[0], X[4], X[2], X[3], X[1], SX)), dbl(dbl(dbl(mul(X[2], X[5])))))
        h30 = mul(yij(3, 0), sub(add(add(add(X[1], X[2]), X[4]), X[5]), add(dbl(X[0]), dbl(X[3]))))
        h31 = mul(yij(3, 1), sub(add(X[0], X[4]), X[2]))
        h32 = mul(yij(3, 2), sub(add(X[0], X[5]), X[1]))
        h33 = sub(dbl(mk_dx_v(X[0], X[1], X[2], X[3], X[4], X[5], SX)), dbl(dbl(dbl(mul(X[3], X[0])))))
        h40 = mul(yij(4, 0), sub(add(X[1], X[3]), X[2]))
        h41 = mul(yij(4, 1), sub(add(add(add(X[0], X[2]), X[3]), X[5]), add(dbl(X[1]), dbl(X[4]))))
        h42 = mul(yij(4, 2), sub(add(X[1], X[5]), X[0]))
        h43 = mul(yij(4, 3), sub(add(X[0], X[1]), X[5]))
        h44 = sub(dbl(mk_dx_v(X[1], X[2], X[0], X[4], X[5], X[3], SX)), dbl(dbl(dbl(mul(X[4], X[1])))))
        h50 = mul(yij(5, 0), sub(add(X[2], X[3]), X[1]))
        h51 = mul(yij(5, 1), sub(add(X[2], X[4]), X[0]))
        h52 = mul(yij(5, 2), sub(add(add(add(X[0], X[1]), X[3]), X[4]), add(dbl(X[2]), dbl(X[5]))))
        h53 = mul(yij(5, 3), sub(add(X[0], X[2]), X[4]))
        h54 = mul(yij(5, 4), sub(add(X[1], X[2]), X[3]))
        h55 = sub(dbl(mk_dx_v(X[2], X[0], X[1], X[5], X[3], X[4], SX)), dbl(dbl(dbl(mul(X[5], X[2])))))
        H = [
            [h00, h10, h20, h30, h40, h50],
            [h10, h11, h21, h31, h41, h51],
            [h20, h21, h22, h32, h42, h52],
            [h30, h31, h32, h33, h43, h53],
            [h40, h41, h42, h43, h44, h54],
            [h50, h51, h52, h53, h54, h55],
        ]
        zm = self.zt_mul
        # match exact Nat.add association in aCalcVBPB
        r = []
        for i in range(6):
            a = [self.pqi_abs_max(H[i][j]) for j in range(6)]
            ri = ((zm(a[0], w[0]) + zm(a[1], w[1])) + (zm(a[2], w[2]) + zm(a[3], w[3]))) + (zm(a[4], w[4]) + zm(a[5], w[5]))
            r.append(ri)
        ag = [self.pqi_abs_max(g[i]) for i in range(6)]
        gl = ((zm(ag[0], w[0]) + zm(ag[1], w[1])) + (zm(ag[2], w[2]) + zm(ag[3], w[3]))) + (zm(ag[4], w[4]) + zm(ag[5], w[5]))
        q = ((zm(r[0], w[0]) + zm(r[1], w[1])) + (zm(r[2], w[2]) + zm(r[3], w[3]))) + (zm(r[4], w[4]) + zm(r[5], w[5]))
        vb = self.pqi_inf(Dv, gl + ((q + 1) >> 1))
        s0, s1 = self.sqrt_brackets_from_pqi(Dv)
        s2, s3 = self.sqrt_brackets_from_pqi(vb)
        return [s0, s1, s2, s3]

    def compute_delta3_sqrt4_g3analytic(self, lo: list[F], hi: list[F]) -> list[F]:
        """Exact mirror of `Gamma3fAnalytic56Core.evalGamma3fAJ`'s `dMid`/`dBox`."""
        cq = [(lo[i] + hi[i]) / 2 for i in range(6)]
        wq = [(hi[i] - lo[i]) / 2 for i in range(6)]
        y = [(self.pack_qr_lo(c), self.pack_qr_hi(c)) for c in cq]
        w = [self.pack_qr_hi(wq[i]) for i in range(6)]
        add, sub, dbl, mul = self.pqi_add, self.pqi_sub, self.pqi_dbl, self.pqi_mul
        inf = self.pqi_inf
        y0, y1, y2 = y[0], y[1], y[5]
        w0, w1, w2 = w[0], w[1], w[5]
        Y0, Y1, Y2 = inf(y0, w0), inf(y1, w1), inf(y2, w2)
        x0, x1, x2 = mul(y0, y0), mul(y1, y1), mul(y2, y2)
        X0, X1, X2 = mul(Y0, Y0), mul(Y1, Y1), mul(Y2, Y2)
        uMid = sub(dbl(add(add(mul(x0, x1), mul(x0, x2)), mul(x1, x2))),
                   add(add(mul(x0, x0), mul(x1, x1)), mul(x2, x2)))
        dMid = sub(dbl(uMid), mul(mul(x0, x1), x2))
        s01v = sub(add(X1, X2), X0)
        s12v = sub(add(X0, X2), X1)
        s23v = sub(add(X0, X1), X2)
        dD0v = sub(dbl(dbl(s01v)), mul(X1, X2))
        dD1v = sub(dbl(dbl(s12v)), mul(X0, X2))
        dD2v = sub(dbl(dbl(s23v)), mul(X0, X1))
        Dp0B = dbl(mul(Y0, dD0v))
        Dp1B = dbl(mul(Y1, dD1v))
        Dp2B = dbl(mul(Y2, dD2v))
        zm = self.zt_mul
        rad = (zm(self.pqi_abs_max(Dp0B), w0) + zm(self.pqi_abs_max(Dp1B), w1)) + zm(self.pqi_abs_max(Dp2B), w2)
        dBox = inf(dMid, rad)
        s0, s1 = self.sqrt_brackets_from_pqi(dMid)
        s2, s3 = self.sqrt_brackets_from_pqi(dBox)
        return [s0, s1, s2, s3]

    def compute_sqrt4(self, kind: str, lo: list[F], hi: list[F]) -> list[F]:
        cq = [(lo[i] + hi[i]) / 2 for i in range(6)]
        wq = [(hi[i] - lo[i]) / 2 for i in range(6)]
        wp = [self.pack_qr_hi(w) for w in wq]
        c4 = self.pjet_cst(F(4))
        y = [self.pjet_var(i, cq) for i in range(6)]
        x = [self.pjet_mul(wp, y[i], y[i]) for i in range(6)]

        if kind == "delta6" and getattr(self, "analytic", False):
            return self.compute_delta6_sqrt4_analytic(lo, hi)
        if kind == "delta3" and getattr(self, "g3analytic", False):
            return self.compute_delta3_sqrt4_g3analytic(lo, hi)
        if kind == "delta6":
            a1 = self.pjet_sub(self.pjet_add(x[1], x[2]), x[3])
            a2 = self.pjet_sub(self.pjet_add(x[0], x[2]), x[4])
            a3 = self.pjet_sub(self.pjet_add(x[0], x[1]), x[5])
            p0 = self.pjet_mul(wp, self.pjet_mul(wp, x[0], c4), self.pjet_mul(wp, x[1], x[2]))
            t1 = self.pjet_mul(wp, x[0], self.pjet_mul(wp, a1, a1))
            t2 = self.pjet_mul(wp, x[1], self.pjet_mul(wp, a2, a2))
            t3 = self.pjet_mul(wp, x[2], self.pjet_mul(wp, a3, a3))
            t4 = self.pjet_mul(wp, self.pjet_mul(wp, a1, a2), a3)
            target = self.pjet_add(self.pjet_sub(self.pjet_sub(self.pjet_sub(p0, t1), t2), t3), t4)
        elif kind == "delta3":
            c2 = self.pjet_cst(F(2))
            c2p2 = self.pjet_add(c2, c2)
            xa, xb, xc = x[0], x[1], x[5]
            a1 = self.pjet_sub(c2p2, xa)
            a2 = self.pjet_sub(c2p2, xb)
            a3 = self.pjet_sub(c2p2, xc)
            p0 = self.pjet_mul(wp, self.pjet_mul(wp, c2, c4), self.pjet_mul(wp, c2, c2))
            t1 = self.pjet_mul(wp, c2, self.pjet_mul(wp, a1, a1))
            t2 = self.pjet_mul(wp, c2, self.pjet_mul(wp, a2, a2))
            t3 = self.pjet_mul(wp, c2, self.pjet_mul(wp, a3, a3))
            t4 = self.pjet_mul(wp, self.pjet_mul(wp, a1, a2), a3)
            target = self.pjet_add(self.pjet_sub(self.pjet_sub(self.pjet_sub(p0, t1), t2), t3), t4)
        elif kind == "ups12":
            def mk_ups(xa, xb, xc):
                amb = self.pjet_sub(self.pjet_add(xa, xb), xc)
                return self.pjet_sub(self.pjet_mul(wp, self.pjet_mul(wp, xa, xb), c4), self.pjet_mul(wp, amb, amb))
            u1 = mk_ups(x[0], x[1], x[5])
            u2 = mk_ups(x[0], x[2], x[4])
            target = self.pjet_mul(wp, u1, u2)
        else:
            raise ValueError(f"Unknown sqrt kind: {kind}")

        s0, s1 = self.sqrt_brackets_from_pqi(target["v"])
        vb = self.pjet_pVB(wp, target)
        s2, s3 = self.sqrt_brackets_from_pqi(vb)
        return [s0, s1, s2, s3]


ARITH_FLAT56 = JetArith(bits=56, flat_err=True)
ARITH_ANALYTIC56 = JetArith(bits=56, flat_err=True)
ARITH_ANALYTIC56.analytic = True
ARITH_G3ANALYTIC = JetArith(bits=56, flat_err=True)
ARITH_G3ANALYTIC.g3analytic = True
ARITH_L2PLUS = JetArith(bits=96, flat_err=False)


def choose_gamma4_sig(lo: list[F], hi: list[F]) -> int:
    y = [0.5 * float(lo[i] + hi[i]) for i in range(6)]
    x = [v * v for v in y]
    d = (x[0]*x[3]*(-x[0]+x[1]+x[2]-x[3]+x[4]+x[5]) +
         x[1]*x[4]*(x[0]-x[1]+x[2]+x[3]-x[4]+x[5]) +
         x[2]*x[5]*(x[0]+x[1]-x[2]+x[3]+x[4]-x[5]) -
         x[1]*x[2]*x[3] - x[0]*x[2]*x[4] - x[0]*x[1]*x[5] - x[3]*x[4]*x[5])
    if d <= 0:
        return 0
    sD2 = 2.0 * math.sqrt(d)
    S = sum(x)
    sig = 0
    for k, (i1, i2, i3, i4, i5, i6) in enumerate(DIH_PERMS):
        dx4 = (x[i5] - x[i3]) * (x[i2] - x[i6]) + x[i1] * (S - 2*x[i1] - 3*x[i4])
        t = -dx4 / (y[i1] * sD2)
        if t < -0.35:
            sig |= (1 << (2 * k))
        elif t > 0.35:
            sig |= (2 << (2 * k))
    return sig


# =========================================================================
# 2. Exact DFS Contiguous Cover Tree Reconstruction (521 / 521 Verified!)
# =========================================================================

def box_vol(lo: list[F], hi: list[F]) -> F:
    v = F(1)
    for a, b in zip(lo, hi):
        if b > a:
            v *= (b - a)
    return v


def box_subset(lo: list[F], hi: list[F], rlo: list[F], rhi: list[F]) -> bool:
    return all(rlo[i] <= lo[i] and hi[i] <= rhi[i] for i in range(6))


def split_v4_16_to_7(lo: list[F], hi: list[F]):
    m = (lo[1] + hi[1]) / 2
    specs = [
        ((0, 0, 0, 0), 1), ((0, 0, 0, 1), 4), ((0, 0, 1, 1), 2),
        ((0, 1, 0, 1), 2), ((0, 1, 1, 0), 2), ((0, 1, 1, 1), 4), ((1, 1, 1, 1), 1),
    ]
    out = []
    for bits, cm in specs:
        clo, chi = list(lo), list(hi)
        for idx_b, ax in enumerate((1, 2, 4, 5)):
            if bits[idx_b] == 0:
                chi[ax] = m
            else:
                clo[ax] = m
        out.append((clo, chi, cm))
    return out


def split_pair_sym(lo: list[F], hi: list[F], ia: int, ib: int):
    m = (lo[ia] + hi[ia]) / 2
    c1_lo, c1_hi = list(lo), list(hi); c1_hi[ia] = m; c1_hi[ib] = m
    c2_lo, c2_hi = list(lo), list(hi); c2_hi[ia] = m; c2_lo[ib] = m
    c3_lo, c3_hi = list(lo), list(hi); c3_lo[ia] = m; c3_lo[ib] = m
    return [(c1_lo, c1_hi, 1), (c2_lo, c2_hi, 2), (c3_lo, c3_hi, 1)]


def sym_perms_of(sym_group: str):
    if sym_group == "V4":
        return [(0, 2, 1, 3, 5, 4), (0, 4, 5, 3, 1, 2), (0, 5, 4, 3, 2, 1)]
    if sym_group == "Z2_12_45":
        return [(0, 2, 1, 3, 5, 4)]
    if sym_group == "Z2_14_25":
        return [(0, 4, 5, 3, 1, 2)]
    if sym_group == "Z2_15_24":
        return [(0, 5, 4, 3, 2, 1)]
    return []


def partition_contiguous(leaves, subs, mult: F):
    buckets = []
    pos = 0
    n = len(leaves)
    for slo, shi, cm in subs:
        target = mult * cm * box_vol(slo, shi)
        acc = F(0)
        start = pos
        while pos < n and acc < target:
            lf = leaves[pos]
            if not box_subset(lf["lo_f"], lf["hi_f"], slo, shi):
                return None
            acc += lf["vol_m"]
            pos += 1
        if acc != target or pos == start:
            return None
        buckets.append(leaves[start:pos])
    if pos != n:
        return None
    return buckets


def reconstruct_tree(rlo: list[F], rhi: list[F], leaves: list[dict], sym_perms, mult: F = F(1)):
    if len(leaves) == 1 and leaves[0]["lo_f"] == rlo and leaves[0]["hi_f"] == rhi and leaves[0]["m_f"] == mult:
        return {"op": "leaf", "box": (rlo, rhi), "lf": leaves[0]}

    active = [k for k in range(6) if rhi[k] > rlo[k]]

    # 1. concaveSplit FIRST
    for k in active:
        w = rhi[k] - rlo[k]
        nlo1, nhi1 = list(rlo), list(rhi); nhi1[k] = rlo[k]
        nlo2, nhi2 = list(rlo), list(rhi); nlo2[k] = rhi[k]
        bks = partition_contiguous(leaves, [(nlo1, nhi1, w / 2), (nlo2, nhi2, w / 2)], mult)
        if bks is not None:
            c1 = reconstruct_tree(nlo1, nhi1, bks[0], sym_perms, mult * (w / 2))
            if c1 is not None:
                c2 = reconstruct_tree(nlo2, nhi2, bks[1], sym_perms, mult * (w / 2))
                if c2 is not None:
                    return {"op": "concaveSplit", "box": (rlo, rhi), "dim": k, "lo": c1, "hi": c2}

    # 2. V4 16->7 split
    has_p1 = (0, 2, 1, 3, 5, 4) in sym_perms and rlo[1] == rlo[2] and rhi[1] == rhi[2] and rlo[4] == rlo[5] and rhi[4] == rhi[5]
    has_p2 = (0, 4, 5, 3, 1, 2) in sym_perms and rlo[1] == rlo[4] and rhi[1] == rhi[4] and rlo[2] == rlo[5] and rhi[2] == rhi[5]
    has_p3 = (0, 5, 4, 3, 2, 1) in sym_perms and rlo[1] == rlo[5] and rhi[1] == rhi[5] and rlo[2] == rlo[4] and rhi[2] == rhi[4]
    if has_p1 and has_p2 and has_p3 and rhi[1] > rlo[1]:
        subs = split_v4_16_to_7(rlo, rhi)
        bks = partition_contiguous(leaves, subs, mult)
        if bks is not None:
            chs = [reconstruct_tree(subs[i][0], subs[i][1], bks[i], sym_perms, mult * subs[i][2]) for i in range(7)]
            if all(c is not None for c in chs):
                return {"op": "v4Split", "box": (rlo, rhi), "chs": chs}

    # 3. Z2 pair sym split
    z2_candidates = []
    if has_p1: z2_candidates.extend([(1, 2), (4, 5)])
    if has_p2: z2_candidates.extend([(1, 4), (2, 5)])
    if has_p3: z2_candidates.extend([(1, 5), (2, 4)])
    seen_p = set()
    for ia, ib in z2_candidates:
        if (ia, ib) in seen_p or rhi[ia] <= rlo[ia]:
            continue
        seen_p.add((ia, ib))
        subs = split_pair_sym(rlo, rhi, ia, ib)
        bks = partition_contiguous(leaves, subs, mult)
        if bks is not None:
            chs = [reconstruct_tree(subs[i][0], subs[i][1], bks[i], sym_perms, mult * subs[i][2]) for i in range(3)]
            if all(c is not None for c in chs):
                return {"op": "z2Split", "box": (rlo, rhi), "ia": ia, "ib": ib, "chs": chs}

    # 4. Ordinary midpoint bisect
    for k in active:
        mid = (rlo[k] + rhi[k]) / 2
        lo1, hi1 = list(rlo), list(rhi); hi1[k] = mid
        lo2, hi2 = list(rlo), list(rhi); lo2[k] = mid
        bks = partition_contiguous(leaves, [(lo1, hi1, 1), (lo2, hi2, 1)], mult)
        if bks is not None:
            c1 = reconstruct_tree(lo1, hi1, bks[0], sym_perms, mult)
            if c1 is not None:
                c2 = reconstruct_tree(lo2, hi2, bks[1], sym_perms, mult)
                if c2 is not None:
                    return {"op": "bisect", "box": (rlo, rhi), "dim": k, "cut": mid, "l": c1, "r": c2}

    # 5. monoPin LAST
    for k in active:
        w = rhi[k] - rlo[k]
        if all(lf["lo_f"][k] == rlo[k] and lf["hi_f"][k] == rlo[k] for lf in leaves):
            nlo, nhi = list(rlo), list(rhi); nhi[k] = rlo[k]
            ch = reconstruct_tree(nlo, nhi, leaves, sym_perms, mult * w)
            if ch is not None:
                return {"op": "monoPin", "box": (rlo, rhi), "dim": k, "toHi": False, "ch": ch}
        if all(lf["lo_f"][k] == rhi[k] and lf["hi_f"][k] == rhi[k] for lf in leaves):
            nlo, nhi = list(rlo), list(rhi); nlo[k] = rhi[k]
            ch = reconstruct_tree(nlo, nhi, leaves, sym_perms, mult * w)
            if ch is not None:
                return {"op": "monoPin", "box": (rlo, rhi), "dim": k, "toHi": True, "ch": ch}
    return None


# =========================================================================
# 3. Lean Literal Formatting Helpers
# =========================================================================

def qr_lit(q: F) -> str:
    q = F(q)
    return f"⟨({q.numerator} : Int), {q.denominator - 1}⟩"


def vec6_lit(qs: list[F]) -> str:
    assert len(qs) == 6
    return "vec6 " + " ".join(qr_lit(q) for q in qs)


def vec6_bool_lit(bs: list[bool]) -> str:
    assert len(bs) == 6
    return "vec6 " + " ".join("true" if b else "false" for b in bs)


def box_lit(lo: list[F], hi: list[F]) -> str:
    return f"⟨{vec6_lit(lo)}, {vec6_lit(hi)}⟩"


def sqrt_list_lit(qs: list[F]) -> str:
    if not qs:
        return "[]"
    return "[" + ", ".join(qr_lit(q) for q in qs) + "]"


def safe_ident(s: str) -> str:
    out = re.sub(r"[^A-Za-z0-9_]", "_", s)
    if not out or out[0].isdigit():
        out = "t_" + out
    return out


def cos_rat_bound(angle_q: F, greater: bool) -> F:
    cv = math.cos(float(angle_q))
    S = 10**14
    if greater:
        return F(math.floor(cv * S) - 2, S)
    else:
        return F(math.ceil(cv * S) + 2, S)


# =========================================================================
# 4. Per-Tree DAG Table & Node Evaluation Cost / Formatting
# =========================================================================

class TreeEmitCtx:
    def __init__(self, tree_json: dict, engine: str = "flat56"):
        self.tr = tree_json
        self.engine = engine
        if engine == "analytic56":
            self.arith = ARITH_ANALYTIC56
            self.check_fn = "checkRestTreeAnalytic56"
        elif engine == "g3analytic":
            self.arith = ARITH_G3ANALYTIC
            self.check_fn = "checkGamma3fTree"
        elif engine == "flat56":
            self.arith = ARITH_FLAT56
            self.check_fn = "checkRestTreeFlat56"
        else:
            self.arith = ARITH_L2PLUS
            self.check_fn = "checkRestTree"
        self.formula = tree_json["formula"]
        self.lm_mask = tree_json.get("lm_mask")
        self.cgs = list(tree_json.get("corner_guards", []))
        self.ords = [tuple(p) for p in tree_json.get("order_guards", [])]
        self.sym_group = tree_json.get("sym_group", "ID")
        used_disjs: list[str] = []
        for lf in tree_json["leaves"]:
            if lf["k"] in ("k2t", "qc", "dchol"):
                d = lf["d"]
                if d not in used_disjs:
                    used_disjs.append(d)
        self.disj_names = used_disjs
        self.disj_idx = {d: i for i, d in enumerate(used_disjs)}

    def dag_spec_info(self, dname: str) -> tuple[str, str | None]:
        ft = self.formula["type"]
        if ft == "gamma4":
            w = int(self.formula["w"])
            gQ = F(1, w)
            cB = F(self.formula["cB"])
            cC = F(self.formula["cC"])
            hb = bool(self.formula.get("has_bump", False))
            lm = [bool(x) for x in self.lm_mask]
            cfg_s = (
                f"⟨{qr_lit(gQ)}, ({vec6_bool_lit(lm)}), {qr_lit(cB)}, "
                f"{qr_lit(cC)}, {'true' if hb else 'false'}⟩"
            )
            c_n2_raw = self.formula.get("c_norm2hh")
            if c_n2_raw is not None and F(c_n2_raw) != 0:
                c_n2 = F(c_n2_raw)
                if dname in ("F>0", "H>0"):
                    return (f"mkRestGamma4BallNodes ({cfg_s}) {qr_lit(c_n2)}", "delta6")
                if dname.startswith("d") and dname[1:].isdigit():
                    ax = int(dname[1:]) - 1
                    return (f"mkRestDerivBallNodes ⟨{ax}, by decide⟩ ({cfg_s}) {qr_lit(c_n2)}", "delta6")
                raise ValueError(f"Unknown gamma4-ball disjunct: {dname}")
            if dname in ("F>0", "H>0"):
                return (f"mkRestGamma4Nodes ({cfg_s})", "delta6")
            if dname.startswith("d") and dname[1:].isdigit():
                ax = int(dname[1:]) - 1
                need_sqrt = lm[ax] or (hb and ax in (0, 3))
                return (f"mkRestDerivNodes ⟨{ax}, by decide⟩ ({cfg_s})", "delta6" if need_sqrt else None)
            raise ValueError(f"Unknown gamma4 disjunct: {dname}")
        elif ft == "gamma3f":
            lm1 = bool(self.lm_mask[0])
            cC = F(self.formula["cC"])
            return (
                f"mkGamma3fNodes {'true' if lm1 else 'false'} {qr_lit(F(0))} {qr_lit(cC)}",
                "delta3",
            )
        elif ft == "g3fun":
            lm1 = bool(self.lm_mask[0])
            cC = F(self.formula["cC"])
            return (
                f"mkGamma3fNodes {'true' if lm1 else 'false'} {qr_lit(F(8, 1000))} {qr_lit(cC)}",
                "delta3",
            )
        elif ft == "cos_dih":
            if ">" in dname:
                ang = F(dname.split(">")[1])
                cc = cos_rat_bound(ang, True)
                return (f"fun _ sqrts => mkCosDihCmpNodes {qr_lit(cc)} true sqrts", "ups12")
            elif "<" in dname:
                ang = F(dname.split("<")[1])
                cc = cos_rat_bound(ang, False)
                return (f"fun _ sqrts => mkCosDihCmpNodes {qr_lit(cc)} false sqrts", "ups12")
            raise ValueError(f"Unknown cos_dih disjunct: {dname}")
        raise ValueError(f"Unknown formula type: {ft}")

    def analytic_spec_expr(self, dname: str) -> tuple[str, str | None]:
        ft = self.formula["type"]
        if ft == "gamma4":
            w = int(self.formula["w"])
            gQ = F(1, w)
            cB = F(self.formula["cB"])
            cC = F(self.formula["cC"])
            hb = bool(self.formula.get("has_bump", False))
            lm = [bool(x) for x in self.lm_mask]
            cfg_s = (
                f"⟨{qr_lit(gQ)}, ({vec6_bool_lit(lm)}), {qr_lit(cB)}, "
                f"{qr_lit(cC)}, {'true' if hb else 'false'}⟩"
            )
            c_n2_raw = self.formula.get("c_norm2hh")
            if c_n2_raw is not None and F(c_n2_raw) != 0:
                c_n2 = F(c_n2_raw)
                if dname in ("F>0", "H>0"):
                    return (f".gamma4Ball ({cfg_s}) {qr_lit(c_n2)}", "delta6")
                if dname.startswith("d") and dname[1:].isdigit():
                    ax = int(dname[1:]) - 1
                    return (f".derivBall ⟨{ax}, by decide⟩ ({cfg_s}) {qr_lit(c_n2)}", "delta6")
                raise ValueError(f"Unknown gamma4-ball disjunct: {dname}")
            if dname in ("F>0", "H>0"):
                return (f".gamma4 ({cfg_s})", "delta6")
            if dname.startswith("d") and dname[1:].isdigit():
                ax = int(dname[1:]) - 1
                need_sqrt = lm[ax] or (hb and ax in (0, 3))
                return (f".deriv ⟨{ax}, by decide⟩ ({cfg_s})", "delta6" if need_sqrt else None)
            raise ValueError(f"Unknown gamma4 disjunct: {dname}")
        expr, sk = self.dag_spec_info(dname)
        return (f".dag ({expr})", sk)

    def emit_header_decls(self, prefix: str) -> tuple[list[str], str, str, str, str]:
        decls: list[str] = []
        dag_names: list[str] = []
        if self.engine == "g3analytic":
            ft = self.formula["type"]
            lm1 = bool(self.lm_mask[0])
            cSub = F(0) if ft == "gamma3f" else F(8, 1000)
            cC = F(self.formula["cC"])
            dags_nm = f"{'true' if lm1 else 'false'} {qr_lit(cSub)} {qr_lit(cC)}"
        elif self.engine == "analytic56":
            for idx, dname in enumerate(self.disj_names):
                expr, _ = self.analytic_spec_expr(dname)
                nm = f"{prefix}_dag{idx}"
                dag_names.append(nm)
                decls.append(f"noncomputable def {nm} : RestAnalyticSpec := {expr}")
            dags_nm = f"{prefix}_dags"
            decls.append(
                f"noncomputable def {dags_nm} : List RestAnalyticSpec := ["
                + ", ".join(dag_names) + "]"
            )
        else:
            for idx, dname in enumerate(self.disj_names):
                expr, _ = self.dag_spec_info(dname)
                nm = f"{prefix}_dag{idx}"
                dag_names.append(nm)
                decls.append(f"noncomputable def {nm} : Nat → List QR → List (NNode 6) := {expr}")
            dags_nm = f"{prefix}_dags"
            decls.append(
                f"noncomputable def {dags_nm} : List (Nat → List QR → List (NNode 6)) := ["
                + ", ".join(dag_names) + "]"
            )
        cgs_s = "[" + ", ".join(CG_MAP[c] for c in self.cgs) + "]"
        ords_s = "[" + ", ".join(f"(⟨{a}, by decide⟩, ⟨{b}, by decide⟩)" for a, b in self.ords) + "]"
        sym_s = SYM_MAP[self.sym_group]
        return decls, dags_nm, cgs_s, ords_s, sym_s

    def single_step_tags_and_sqrts(self, lo: list[F], hi: list[F]) -> tuple[int, list[F]]:
        assert len(self.disj_names) == 1
        dname = self.disj_names[0]
        _, skind = self.dag_spec_info(dname)
        sqrts = self.arith.compute_sqrt4(skind, lo, hi) if skind is not None else []
        ft = self.formula["type"]
        if ft == "gamma4" and dname.startswith("d") and dname[1:].isdigit():
            ax = int(dname[1:]) - 1
            if self.lm_mask[ax]:
                sig = choose_gamma4_sig(lo, hi)
                return ((sig >> (2 * ax)) & 3), sqrts
        elif ft == "gamma4" and dname in ("F>0", "H>0"):
            return choose_gamma4_sig(lo, hi), sqrts
        return 0, sqrts

    def format_node(self, node: dict, indent: int = 2) -> str:
        pad = " " * indent
        op = node["op"]
        if op == "leaf":
            lf = node["lf"]
            k = lf["k"]
            if k == "cor":
                return f"{pad}.corner {CG_MAP[lf['d']]}"
            if k == "ord":
                parts = lf["d"].split("<")
                a = int(parts[0][1:]) - 1
                b = int(parts[1][1:]) - 1
                return f"{pad}.ord {a} {b}"
            dname = lf["d"]
            didx = self.disj_idx[dname]
            _, skind = self.dag_spec_info(dname)
            sqrts = self.arith.compute_sqrt4(skind, lf["lo_f"], lf["hi_f"]) if skind is not None else []
            sig = int(lf.get("s", 0))
            if k == "k2t":
                core = f".k2t {sig} {sqrt_list_lit(sqrts)}"
            elif k == "qc":
                core = f".quad {sig} {sqrt_list_lit(sqrts)}"
            elif k == "dchol":
                lam = lf["lam"]
                lam_t = tuple(int(v) for v in lam)
                lam_s = "vec6Nat " + " ".join(str(v) for v in lam_t)
                core = f".dualChol {sig} {sqrt_list_lit(sqrts)} ({lam_s})"
                if (
                    self.engine == "analytic56"
                    and self.tr.get("tree_id") == "m0_y1pin_d1"
                    and lam_t == (0, 27961, 34319, 0, 72851, 41938)
                ):
                    # Analytic56 Hessian differs by ~0.001 on e21/e11 vs Flat56 on this tight box;
                    # one axis-5 midpoint bisect closes both halves with the same lam (0 engine edits).
                    cut5 = (lf["lo_f"][5] + lf["hi_f"][5]) / 2
                    core = f".bisect 5 {qr_lit(cut5)} (\n{pad} {core}) (\n{pad} {core})"
            else:
                raise ValueError(f"Unknown leaf kind: {k}")
            if len(self.disj_names) == 1:
                return f"{pad}{core}"
            return f"{pad}.disj {didx} ({core})"
        if op == "bisect":
            l_s = self.format_node(node["l"], indent + 1)
            r_s = self.format_node(node["r"], indent + 1)
            return f"{pad}.bisect {node['dim']} {qr_lit(node['cut'])} (\n{l_s}) (\n{r_s})"
        if op == "v4Split":
            cs = [self.format_node(c, indent + 1) for c in node["chs"]]
            return f"{pad}.v4Split " + " ".join(f"(\n{s})" for s in cs)
        if op == "z2Split":
            mode = Z2_PAIR_TO_MODE[(node["ia"], node["ib"])]
            cs = [self.format_node(c, indent + 1) for c in node["chs"]]
            return f"{pad}.z2Split {mode} " + " ".join(f"(\n{s})" for s in cs)
        if op == "monoPin":
            tags, sqrts = self.single_step_tags_and_sqrts(*node["box"])
            ch_s = self.format_node(node["ch"], indent + 1)
            th = "true" if node["toHi"] else "false"
            return f"{pad}.monoPin {node['dim']} {th} {tags} {sqrt_list_lit(sqrts)} (\n{ch_s})"
        if op == "concaveSplit":
            tags, sqrts = self.single_step_tags_and_sqrts(*node["box"])
            lo_s = self.format_node(node["lo"], indent + 1)
            hi_s = self.format_node(node["hi"], indent + 1)
            return f"{pad}.concaveSplit {node['dim']} {tags} {sqrt_list_lit(sqrts)} (\n{lo_s}) (\n{hi_s})"
        raise ValueError(f"Unknown op: {op}")


def node_jet_cost(node: dict) -> int:
    op = node["op"]
    if op == "leaf":
        lf = node["lf"]
        if lf["k"] not in ("k2t", "qc", "dchol"):
            return 0
        cls = lf.get("c", "g4")
        if cls == "g4":
            return 4
        if cls == "g3":
            return 3
        if cls == "deriv1":
            return 2
        return 1
    if op == "bisect":
        return node_jet_cost(node["l"]) + node_jet_cost(node["r"])
    if op in ("v4Split", "z2Split"):
        return sum(node_jet_cost(c) for c in node["chs"])
    if op == "monoPin":
        return 2 + node_jet_cost(node["ch"])
    if op == "concaveSplit":
        return 2 + node_jet_cost(node["lo"]) + node_jet_cost(node["hi"])
    return 0


def node_total_leaves(node: dict) -> int:
    op = node["op"]
    if op == "leaf":
        return 1
    if op == "bisect":
        return node_total_leaves(node["l"]) + node_total_leaves(node["r"])
    if op in ("v4Split", "z2Split"):
        return sum(node_total_leaves(c) for c in node["chs"])
    if op == "monoPin":
        return node_total_leaves(node["ch"])
    if op == "concaveSplit":
        return node_total_leaves(node["lo"]) + node_total_leaves(node["hi"])
    return 0


# =========================================================================
# 5. Micro-Batched Proof Emission (Materialized `CBox6` + `decide +kernel`)
# =========================================================================

def emit_microbatched_tree(
    ctx: TreeEmitCtx,
    tree_root: dict,
    prefix: str,
    dags_nm: str,
    cgs_s: str,
    ords_s: str,
    sym_s: str,
    max_batch_evals: int = 8,
) -> tuple[list[str], str, str, str]:
    chk = ctx.check_fn
    lines: list[str] = []
    counter = [0]

    def emit_sub(node: dict) -> tuple[str, str, str]:
        idx = counter[0]
        counter[0] += 1
        b_nm = f"{prefix}_b{idx}"
        t_nm = f"{prefix}_t{idx}"
        h_nm = f"{prefix}_ok{idx}"
        lo, hi = node["box"]
        lines.append(f"noncomputable def {b_nm} : CBox6 := {box_lit(lo, hi)}")

        cost = node_jet_cost(node)
        tot = node_total_leaves(node)
        if (cost <= max_batch_evals and tot <= 24) or node["op"] == "leaf":
            body = ctx.format_node(node, 2)
            lines.append(f"noncomputable def {t_nm} : RestTree :=\n{body}")
            lines.append(
                f"theorem {h_nm} : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {b_nm} {t_nm} = true := "
                "by decide +kernel"
            )
            return b_nm, t_nm, h_nm

        op = node["op"]
        if op == "bisect":
            bL, tL, hL = emit_sub(node["l"])
            bR, tR, hR = emit_sub(node["r"])
            lines.append(
                f"noncomputable def {t_nm} : RestTree := .bisect {node['dim']} {qr_lit(node['cut'])} {tL} {tR}"
            )
            lines.append(
                f"theorem {h_nm} : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {b_nm} {t_nm} = true :=\n"
                f"  {chk}_bisect_eq {bL} {bR} (by decide +kernel) {hL} {hR}"
            )
            return b_nm, t_nm, h_nm

        if op == "v4Split":
            subs = [emit_sub(c) for c in node["chs"]]
            bs = " ".join(s[0] for s in subs)
            ts = " ".join(s[1] for s in subs)
            hs = " ".join(s[2] for s in subs)
            lines.append(f"noncomputable def {t_nm} : RestTree := .v4Split {ts}")
            lines.append(
                f"theorem {h_nm} : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {b_nm} {t_nm} = true :=\n"
                f"  {chk}_v4Split_eq {bs} (by decide +kernel) {hs}"
            )
            return b_nm, t_nm, h_nm

        if op == "z2Split":
            mode = Z2_PAIR_TO_MODE[(node["ia"], node["ib"])]
            subs = [emit_sub(c) for c in node["chs"]]
            bs = " ".join(s[0] for s in subs)
            ts = " ".join(s[1] for s in subs)
            hs = " ".join(s[2] for s in subs)
            lines.append(f"noncomputable def {t_nm} : RestTree := .z2Split {mode} {ts}")
            lines.append(
                f"theorem {h_nm} : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {b_nm} {t_nm} = true :=\n"
                f"  {chk}_z2Split_eq {bs} (by decide +kernel) {hs}"
            )
            return b_nm, t_nm, h_nm

        if op == "monoPin":
            tags, sqrts = ctx.single_step_tags_and_sqrts(*node["box"])
            th = "true" if node["toHi"] else "false"
            bC, tC, hC = emit_sub(node["ch"])
            lines.append(
                f"noncomputable def {t_nm} : RestTree := .monoPin {node['dim']} {th} {tags} {sqrt_list_lit(sqrts)} {tC}"
            )
            lines.append(
                f"theorem {h_nm} : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {b_nm} {t_nm} = true :=\n"
                f"  {chk}_monoPin_eq {bC} (by decide +kernel) {hC}"
            )
            return b_nm, t_nm, h_nm

        if op == "concaveSplit":
            tags, sqrts = ctx.single_step_tags_and_sqrts(*node["box"])
            bLo, tLo, hLo = emit_sub(node["lo"])
            bHi, tHi, hHi = emit_sub(node["hi"])
            lines.append(
                f"noncomputable def {t_nm} : RestTree := .concaveSplit {node['dim']} {tags} {sqrt_list_lit(sqrts)} {tLo} {tHi}"
            )
            lines.append(
                f"theorem {h_nm} : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {b_nm} {t_nm} = true :=\n"
                f"  {chk}_concaveSplit_eq {bLo} {bHi} (by decide +kernel) {hLo} {hHi}"
            )
            return b_nm, t_nm, h_nm

        raise ValueError(f"Unknown op: {op}")

    b_top, t_top, h_top = emit_sub(tree_root)
    return lines, b_top, t_top, h_top


# =========================================================================
# 6. Sub-Tree Sharding & Cert Pack Emission
# =========================================================================

def split_node_for_shards(node: dict, max_shard_evals: int, max_shard_leaves: int = 120) -> tuple[dict, list[dict]]:
    sub_shards: list[dict] = []

    def rec(n: dict) -> dict:
        cost = node_jet_cost(n)
        tot = node_total_leaves(n)
        op = n["op"]
        if (cost <= max_shard_evals and tot <= max_shard_leaves) or op == "leaf":
            sid = len(sub_shards)
            sub_shards.append({"id": sid, "node": n, "cost": cost, "leaves": tot})
            return {"op": "shardRef", "id": sid, "box": n["box"]}
        if op == "bisect":
            return {"op": "bisect", "box": n["box"], "dim": n["dim"], "cut": n["cut"],
                    "l": rec(n["l"]), "r": rec(n["r"])}
        if op == "v4Split":
            return {"op": "v4Split", "box": n["box"], "chs": [rec(c) for c in n["chs"]]}
        if op == "z2Split":
            return {"op": "z2Split", "box": n["box"], "ia": n["ia"], "ib": n["ib"],
                    "chs": [rec(c) for c in n["chs"]]}
        if op == "monoPin":
            return {"op": "monoPin", "box": n["box"], "dim": n["dim"], "toHi": n["toHi"],
                    "ch": rec(n["ch"])}
        if op == "concaveSplit":
            return {"op": "concaveSplit", "box": n["box"], "dim": n["dim"],
                    "lo": rec(n["lo"]), "hi": rec(n["hi"])}
        raise ValueError(f"Unknown op: {op}")

    disp = rec(node)
    return disp, sub_shards


def emit_dispatch_tree(
    ctx: TreeEmitCtx,
    disp: dict,
    prefix: str,
    dags_nm: str,
    cgs_s: str,
    ords_s: str,
    sym_s: str,
    ref_map: dict[int, tuple[str, str, str]],
) -> tuple[list[str], str, str, str]:
    chk = ctx.check_fn
    lines: list[str] = []
    counter = [0]

    def rec(n: dict) -> tuple[str, str, str]:
        op = n["op"]
        if op == "shardRef":
            return ref_map[n["id"]]
        idx = counter[0]
        counter[0] += 1
        b_nm = f"{prefix}_db{idx}"
        t_nm = f"{prefix}_dt{idx}"
        h_nm = f"{prefix}_dok{idx}"
        lo, hi = n["box"]
        lines.append(f"noncomputable def {b_nm} : CBox6 := {box_lit(lo, hi)}")
        if op == "bisect":
            bL, tL, hL = rec(n["l"])
            bR, tR, hR = rec(n["r"])
            lines.append(f"noncomputable def {t_nm} : RestTree := .bisect {n['dim']} {qr_lit(n['cut'])} {tL} {tR}")
            lines.append(
                f"theorem {h_nm} : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {b_nm} {t_nm} = true :=\n"
                f"  {chk}_bisect_eq {bL} {bR} (by decide +kernel) {hL} {hR}"
            )
            return b_nm, t_nm, h_nm
        if op == "v4Split":
            subs = [rec(c) for c in n["chs"]]
            bs = " ".join(s[0] for s in subs)
            ts = " ".join(s[1] for s in subs)
            hs = " ".join(s[2] for s in subs)
            lines.append(f"noncomputable def {t_nm} : RestTree := .v4Split {ts}")
            lines.append(
                f"theorem {h_nm} : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {b_nm} {t_nm} = true :=\n"
                f"  {chk}_v4Split_eq {bs} (by decide +kernel) {hs}"
            )
            return b_nm, t_nm, h_nm
        if op == "z2Split":
            mode = Z2_PAIR_TO_MODE[(n["ia"], n["ib"])]
            subs = [rec(c) for c in n["chs"]]
            bs = " ".join(s[0] for s in subs)
            ts = " ".join(s[1] for s in subs)
            hs = " ".join(s[2] for s in subs)
            lines.append(f"noncomputable def {t_nm} : RestTree := .z2Split {mode} {ts}")
            lines.append(
                f"theorem {h_nm} : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {b_nm} {t_nm} = true :=\n"
                f"  {chk}_z2Split_eq {bs} (by decide +kernel) {hs}"
            )
            return b_nm, t_nm, h_nm
        if op == "monoPin":
            tags, sqrts = ctx.single_step_tags_and_sqrts(*n["box"])
            th = "true" if n["toHi"] else "false"
            bC, tC, hC = rec(n["ch"])
            lines.append(f"noncomputable def {t_nm} : RestTree := .monoPin {n['dim']} {th} {tags} {sqrt_list_lit(sqrts)} {tC}")
            lines.append(
                f"theorem {h_nm} : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {b_nm} {t_nm} = true :=\n"
                f"  {chk}_monoPin_eq {bC} (by decide +kernel) {hC}"
            )
            return b_nm, t_nm, h_nm
        if op == "concaveSplit":
            tags, sqrts = ctx.single_step_tags_and_sqrts(*n["box"])
            bLo, tLo, hLo = rec(n["lo"])
            bHi, tHi, hHi = rec(n["hi"])
            lines.append(f"noncomputable def {t_nm} : RestTree := .concaveSplit {n['dim']} {tags} {sqrt_list_lit(sqrts)} {tLo} {tHi}")
            lines.append(
                f"theorem {h_nm} : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {b_nm} {t_nm} = true :=\n"
                f"  {chk}_concaveSplit_eq {bLo} {bHi} (by decide +kernel) {hLo} {hHi}"
            )
            return b_nm, t_nm, h_nm
        raise ValueError(f"Unknown dispatch op: {op}")

    b_top, t_top, h_top = rec(disp)
    return lines, b_top, t_top, h_top


# Exact 1-bisection leaf refinements (4 retained leaves; 5 Target A entries retired to ConcavAA1)
# where `Core.lean`'s unsorted `(axis, a1, a2)` `upsX` order shifts the Hessian bound by
# ~1e-4 relative to sorted-triple `upsX`. Each split turns 1 borderline leaf into 2 pure
# `k2t` leaves with large positive margins (+0.06 to +1.60), preserving 100% `flat56`!
DEFAULT_LEAF_REFINEMENTS: dict[tuple[str, str, int], int] = {
    ("nliRestFHBVYXZv2a", "m1_s2_d5F", 34): 4,
    ("nliRestFHBVYXZv2a", "m1_s2_d5F", 43): 4,
    ("nliRestFHBVYXZv2a", "m0_s2_d5F", 207): 4,
    ("nliRestZTGIJCF4_1_0_0_1", "b0_2_p24_f5", 0): 4,
}


def emit_cert_pack(
    json_path: Path,
    lean_root: Path,
    ns_prefix: str = "Kepler.Nli.RestCompact",
    engine: str = "flat56",
    l2plus_trees: set[str] | None = None,
    max_shard_evals: int = 600,
    max_batch_evals: int = 8,
    max_shard_leaves: int = 400,
    max_shard_lines: int = 1400,
    fold_max_lines: int = 1700,
) -> tuple[list[str], dict]:
    raw_bytes = json_path.read_bytes()
    in_sha = emit.sha256_bytes(raw_bytes)
    data = json.loads(raw_bytes.decode("utf-8"))
    trees = data.get("trees", [])
    cert_id = data.get("id") or data.get("decl")
    # Note: R5-PartB2 (`FhbM0Core`, `manifest_fhb_m0.sha256`) retired the 6D `m0_*` trees for
    # `nliRestFHBVYXZv2a` and `nliRestQITNPEA5400790175a`; skip them before packing/emission.
    fhb_m0_retired = {"nliRestFHBVYXZv2a", "nliRestQITNPEA5400790175a"}
    if cert_id in fhb_m0_retired:
        trees = [tr for tr in trees if not tr["tree_id"].startswith("m0_")]
    # Note: T4a (`ConcavAA1{Core,Sound}` + `ConcavCerts`) retired Target A 6D->0D shards
    # (`nliTskRIBCYXUsym`, `nliTskIYOUOBFsym`; 14 shards / 8,923 LOC)
    # and V6c retired unused `nliRestQITNPEAv24003532128` (1 shard).
    concav_aa1_retired = {"nliTskRIBCYXUsym", "nliTskIYOUOBFsym", "nliRestQITNPEAv24003532128"}
    if cert_id in concav_aa1_retired:
        return [], {"trees": 0, "flat56_trees": 0, "l2plus_trees": 0, "shards": 0}
    if not trees:
        return [], {"trees": 0, "flat56_trees": 0, "l2plus_trees": 0, "shards": 0}

    l2plus_trees = l2plus_trees or set()
    cert_mod = safe_ident(cert_id)
    ns_dir = Path(*ns_prefix.split("."))
    shards_dir = lean_root / ns_dir / "Shards"
    shards_dir.mkdir(parents=True, exist_ok=True)

    parsed_trees = []
    n_f56 = 0
    n_l2p = 0
    for tr in trees:
        t_id = safe_ident(tr["tree_id"])
        t_key = f"{cert_id}:{tr['tree_id']}"
        t_key_safe = f"{cert_mod}:{t_id}"
        if engine == "l2plus" or t_key in l2plus_trees or t_key_safe in l2plus_trees:
            t_eng = "l2plus"
        elif engine == "g3analytic" and tr["formula"]["type"] in ("gamma3f", "g3fun"):
            t_eng = "g3analytic"
        elif engine in ("analytic56", "g3analytic"):
            t_eng = "analytic56"
        else:
            t_eng = "flat56"
        if t_eng in ("flat56", "analytic56", "g3analytic"):
            n_f56 += 1
        else:
            n_l2p += 1
        rlo = [F(x) for x in tr["box_lo"]]
        rhi = [F(x) for x in tr["box_hi"]]
        lvs = []
        for idx, lf in enumerate(tr["leaves"]):
            rdim = DEFAULT_LEAF_REFINEMENTS.get((cert_id, tr["tree_id"], idx))
            if rdim is not None:
                lo_f = [F(x) for x in lf["lo"]]
                hi_f = [F(x) for x in lf["hi"]]
                mid = (lo_f[rdim] + hi_f[rdim]) / 2
                for is_hi in (False, True):
                    lf2 = {k: v for k, v in lf.items() if k != "lam"}
                    lf2["k"] = "k2t"
                    nlo = list(lo_f)
                    nhi = list(hi_f)
                    if is_hi:
                        nlo[rdim] = mid
                    else:
                        nhi[rdim] = mid
                    lf2["lo_f"] = nlo
                    lf2["hi_f"] = nhi
                    lf2["m_f"] = F(lf["m"])
                    lf2["vol_m"] = lf2["m_f"] * box_vol(nlo, nhi)
                    lvs.append(lf2)
            else:
                lf2 = dict(lf)
                lf2["lo_f"] = [F(x) for x in lf["lo"]]
                lf2["hi_f"] = [F(x) for x in lf["hi"]]
                lf2["m_f"] = F(lf["m"])
                lf2["vol_m"] = lf2["m_f"] * box_vol(lf2["lo_f"], lf2["hi_f"])
                lvs.append(lf2)
        root_node = reconstruct_tree(rlo, rhi, lvs, sym_perms_of(tr.get("sym_group", "ID")))
        assert root_node is not None, f"Tree reconstruction FAILED on {cert_id}/{tr['tree_id']}"
        ctx = TreeEmitCtx(tr, engine=t_eng)
        def _has_mc(n: dict) -> bool:
            op = n["op"]
            if op in ("monoPin", "concaveSplit"):
                return True
            if op == "bisect":
                return _has_mc(n["l"]) or _has_mc(n["r"])
            if op in ("v4Split", "z2Split"):
                return any(_has_mc(c) for c in n["chs"])
            return False
        if _has_mc(root_node):
            if not any(lf["k"] == "ord" for lf in lvs):
                ctx.ords = []
            if not any(lf["k"] == "cor" for lf in lvs):
                ctx.cgs = []
        hdr_decls, dags_nm, cgs_s, ords_s, sym_s = ctx.emit_header_decls(t_id)
        parsed_trees.append((tr, ctx, t_id, rlo, rhi, root_node, hdr_decls, dags_nm, cgs_s, ords_s, sym_s))

    has_flat56_tree = any(item[1].engine == "flat56" for item in parsed_trees)
    has_analytic56_tree = any(item[1].engine == "analytic56" for item in parsed_trees)
    if engine == "g3analytic":
        top_imports = [G3ANALYTIC_IMPORT] + ([ANALYTIC56_IMPORT] if has_analytic56_tree else []) + ([FLAT56_IMPORT] if has_flat56_tree else [])
    elif engine == "analytic56":
        top_imports = [ANALYTIC56_IMPORT]
    else:
        top_imports = [FLAT56_IMPORT]
    # 1. Try folding small certs directly into `<CertId>.lean` if <= fold_max_lines
    top_fqn = f"{ns_prefix}.Shards.{cert_mod}"
    folded_lines: list[str] = [
        emit.make_header(GENERATOR_ID, in_sha, note=f"Zero-Mathlib folded RestCompact cert for {cert_id}").rstrip("\n"),
        *[f"import {imp}" for imp in top_imports],
        "",
    ]
    if cert_mod == "SH_D1_M0_MSSSSS":
        # Preserve empty `_S00` namespace at top level so tracked `SharedW0.lean` opens cleanly without edits.
        folded_lines.extend([
            f"namespace {ns_prefix}.Shards.SH_D1_M0_MSSSSS_S00",
            f"end {ns_prefix}.Shards.SH_D1_M0_MSSSSS_S00",
            "",
        ])
    folded_lines.extend([
        f"namespace {top_fqn}",
        "",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)",
        "open Kepler.Nli.Engines.LpCompact (vec6Nat)",
        "open Kepler.Nli.Engines.RestCompact",
        "",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 4000000",
        "",
    ])
    for tr, ctx, t_id, rlo, rhi, root_node, hdr_decls, dags_nm, cgs_s, ords_s, sym_s in parsed_trees:
        be = max_batch_evals if ctx.engine in ("flat56", "analytic56", "g3analytic") else min(max_batch_evals, 4)
        folded_lines.extend(hdr_decls)
        mlines, _, t_top, h_top = emit_microbatched_tree(
            ctx, root_node, f"{t_id}_p0", dags_nm, cgs_s, ords_s, sym_s, max_batch_evals=be
        )
        folded_lines.extend(mlines)
        chk = ctx.check_fn
        rbox_lit = box_lit(rlo, rhi)
        folded_lines.append(f"noncomputable def {t_id}_box : CBox6 := {rbox_lit}")
        folded_lines.append(f"noncomputable abbrev {t_id}_tree : RestTree := {t_top}")
        folded_lines.append(
            f"theorem {t_id}_ok : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {t_id}_box {t_id}_tree = true := {h_top}"
        )
        if ctx.engine == "g3analytic":
            folded_lines.append(
                f"theorem {t_id}_ok_any : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {t_id}_box {t_id}_tree = true := {t_id}_ok"
            )
        elif ctx.engine != "analytic56":
            any_ctor = "Or.inl" if ctx.engine == "flat56" else "Or.inr"
            folded_lines.append(
                f"theorem {t_id}_ok_any : checkRestTreeAny {dags_nm} {cgs_s} {ords_s} {sym_s} {t_id}_box {t_id}_tree := {any_ctor} {t_id}_ok"
            )
        folded_lines.append("")
    folded_lines.extend([f"end {top_fqn}", ""])
    folded_src = "\n".join(folded_lines)
    if (folded_src.count("\n") + 1) <= fold_max_lines:
        top_path = shards_dir / f"{cert_mod}.lean"
        emit.write_lean_file(top_path, folded_src, max_lines=2000, require_header=True, forbid_heavy_imports=True)
        stats = {
            "trees": len(trees),
            "flat56_trees": n_f56,
            "l2plus_trees": n_l2p,
            "shards": 0,
        }
        return [str(top_path.relative_to(lean_root))], stats

    # 2. Sharded emission for larger certs: `<CertId>_Defs.lean` + packed `<CertId>_Snn.lean` + `<CertId>.lean`
    defs_mod = f"{cert_mod}_Defs"
    defs_fqn = f"{ns_prefix}.Shards.{defs_mod}"
    defs_lines: list[str] = [
        emit.make_header(GENERATOR_ID, in_sha, note=f"Zero-Mathlib DAG defs for {cert_id}").rstrip("\n"),
        *[f"import {imp}" for imp in top_imports],
        "",
        f"namespace {defs_fqn}",
        "",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)",
        "open Kepler.Nli.Engines.RestCompact",
        "",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "",
    ]
    tree_meta: dict[str, tuple[str, str, str, str]] = {}
    tree_specs = []
    flat_work: list[dict] = []
    for tr, ctx, t_id, rlo, rhi, root_node, hdr_decls, dags_nm, cgs_s, ords_s, sym_s in parsed_trees:
        defs_lines.extend(hdr_decls)
        tree_meta[t_id] = (dags_nm, cgs_s, ords_s, sym_s)
        se = max_shard_evals if ctx.engine in ("flat56", "analytic56", "g3analytic") else min(max_shard_evals, 68)
        be = max_batch_evals if ctx.engine in ("flat56", "analytic56", "g3analytic") else min(max_batch_evals, 4)
        disp, subs = split_node_for_shards(root_node, se, max_shard_leaves=max_shard_leaves)
        tree_specs.append((tr, ctx, t_id, disp, subs))
        for sub in subs:
            sub_id = sub["id"]
            pfx = f"{t_id}_p{sub_id}"
            mlines, b_top, t_top, h_top = emit_microbatched_tree(
                ctx, sub["node"], pfx, dags_nm, cgs_s, ords_s, sym_s,
                max_batch_evals=be,
            )
            nloc = sum(x.count("\n") + 1 for x in mlines) + 1
            flat_work.append({
                "t_id": t_id,
                "ctx": ctx,
                "engine": ctx.engine,
                "max_shard_evals": se,
                "max_batch_evals": be,
                "sub_id": sub_id,
                "node": sub["node"],
                "cost": sub["cost"],
                "leaves": sub["leaves"],
                "mlines": mlines,
                "b_top": b_top,
                "t_top": t_top,
                "h_top": h_top,
                "nloc": nloc,
            })
    defs_lines.extend(["", f"end {defs_fqn}", ""])

    # 3. Bin-pack work items (keeping flat56 and l2plus items in separate shards, bounded by evals, leaves & lines)
    fold_defs_into_s00 = (engine == "g3analytic")
    fold_last_into_top = (engine == "g3analytic" or cert_mod == "nliRestGLFVCVK4")

    if fold_defs_into_s00:
        # Balanced 2-way LPT partition by LOC (keeps both `_S00` and `<CertId>` <= 1,600 LOC)
        if len(flat_work) <= 1:
            shard_groups = [flat_work]
        else:
            b0: list[tuple[int, dict]] = []
            b1: list[tuple[int, dict]] = []
            l0, l1 = 0, 0
            for orig_idx, item in sorted(enumerate(flat_work), key=lambda p: (-p[1]["nloc"], p[0])):
                if l0 <= l1:
                    b0.append((orig_idx, item)); l0 += item["nloc"]
                else:
                    b1.append((orig_idx, item)); l1 += item["nloc"]
            b0.sort(key=lambda p: p[0])
            b1.sort(key=lambda p: p[0])
            shard_groups = [[x[1] for x in b0], [x[1] for x in b1]]
    else:
        shard_groups: list[list[dict]] = []
        cur_grp: list[dict] = []
        cur_cost = 0
        cur_lvs = 0
        cur_lines = 24
        cur_eng = None
        for item in flat_work:
            se = item["max_shard_evals"]
            eng_grp = "l2plus" if item["engine"] == "l2plus" else "fast56"
            if cur_grp and (
                eng_grp != cur_eng
                or cur_cost + item["cost"] > se
                or cur_lvs + item["leaves"] > max_shard_leaves
                or cur_lines + item["nloc"] > max_shard_lines
            ):
                shard_groups.append(cur_grp)
                cur_grp = []
                cur_cost = 0
                cur_lvs = 0
                cur_lines = 24
                cur_eng = None
            cur_grp.append(item)
            cur_cost += item["cost"]
            cur_lvs += item["leaves"]
            cur_lines += item["nloc"]
            cur_eng = eng_grp
        if cur_grp:
            shard_groups.append(cur_grp)

    emitted_rel: list[str] = []
    if not fold_defs_into_s00:
        defs_path = shards_dir / f"{defs_mod}.lean"
        emit.write_lean_file(defs_path, "\n".join(defs_lines), max_lines=2000, require_header=True, forbid_heavy_imports=True)
        emitted_rel.append(str(defs_path.relative_to(lean_root)))

    inlined_top_grp: list[dict] = []
    if fold_last_into_top and len(shard_groups) >= 2:
        inlined_top_grp = shard_groups.pop()

    shard_mods: list[str] = []
    ref_lookup: dict[tuple[str, int], tuple[str, str, str]] = {}

    for sidx, grp in enumerate(shard_groups):
        s_mod = f"{cert_mod}_S{sidx:02d}"
        s_eng = grp[0]["engine"]
        shard_mods.append(s_mod)
        mod_fqn = f"{ns_prefix}.Shards.{s_mod}"
        if fold_defs_into_s00 and sidx == 0:
            body_lines: list[str] = [
                emit.make_header(
                    GENERATOR_ID, in_sha,
                    note=f"Zero-Mathlib RestCompact ({s_eng}) defs + shard 1/{len(shard_groups) + (1 if inlined_top_grp else 0)} for {cert_id}",
                ).rstrip("\n"),
                *[f"import {imp}" for imp in top_imports],
                "",
                *defs_lines[len(top_imports) + 2 :],
                f"namespace {mod_fqn}",
                "",
                "open OxI",
                "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)",
                "open Kepler.Nli.Engines.LpCompact (vec6Nat)",
                "open Kepler.Nli.Engines.RestCompact",
                f"open {defs_fqn}",
                "",
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxRecDepth 200000",
                "set_option maxHeartbeats 4000000",
                "",
            ]
        else:
            body_lines = [
                emit.make_header(
                    GENERATOR_ID, in_sha,
                    note=f"Zero-Mathlib RestCompact ({s_eng}) shard {sidx + 1}/{len(shard_groups)} for {cert_id}",
                ).rstrip("\n"),
                f"import {defs_fqn}",
                "",
                f"namespace {mod_fqn}",
                "",
                "open OxI",
                "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)",
                "open Kepler.Nli.Engines.LpCompact (vec6Nat)",
                "open Kepler.Nli.Engines.RestCompact",
                f"open {defs_fqn}",
                "",
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxRecDepth 200000",
                "set_option maxHeartbeats 4000000",
                "",
            ]
        for item in grp:
            t_id = item["t_id"]
            sub_id = item["sub_id"]
            body_lines.extend(item["mlines"])
            body_lines.append("")
            ref_lookup[(t_id, sub_id)] = (
                f"{mod_fqn}.{item['b_top']}",
                f"{mod_fqn}.{item['t_top']}",
                f"{mod_fqn}.{item['h_top']}",
            )
        body_lines.extend([f"end {mod_fqn}", ""])
        out_path = shards_dir / f"{s_mod}.lean"
        emit.write_lean_file(out_path, "\n".join(body_lines), max_lines=2000, require_header=True, forbid_heavy_imports=True)
        emitted_rel.append(str(out_path.relative_to(lean_root)))

    # 4. Zero-Mathlib per-cert aggregator `<CertId>.lean` exporting `_box`, `_tree`, `_ok`, `_ok_any`
    for item in inlined_top_grp:
        ref_lookup[(item["t_id"], item["sub_id"])] = (
            item["b_top"],
            item["t_top"],
            item["h_top"],
        )
    used_shard_fqns = {
        ref_lookup[(t_id, sub["id"])][0].rsplit(".", 1)[0]
        for _, _, t_id, _, subs in tree_specs
        for sub in subs
        if "." in ref_lookup[(t_id, sub["id"])][0]
    }
    top_lines: list[str] = [
        emit.make_header(GENERATOR_ID, in_sha, note=f"Zero-Mathlib aggregator for {cert_id}").rstrip("\n"),
    ]
    if not fold_defs_into_s00:
        top_lines.append(f"import {defs_fqn}")
    for s_mod in shard_mods:
        s_fqn = f"{ns_prefix}.Shards.{s_mod}"
        if s_fqn in used_shard_fqns or (fold_defs_into_s00 and s_mod.endswith("_S00")):
            top_lines.append(f"import {s_fqn}")
    top_lines.extend([
        "",
        f"namespace {top_fqn}",
        "",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6)",
        "open Kepler.Nli.Engines.LpCompact (vec6Nat)",
        "open Kepler.Nli.Engines.RestCompact",
        f"open {defs_fqn}",
        "",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 4000000",
        "",
    ])
    for item in inlined_top_grp:
        top_lines.extend(item["mlines"])
        top_lines.append("")
    for tr, ctx, t_id, disp, subs in tree_specs:
        dags_nm, cgs_s, ords_s, sym_s = tree_meta[t_id]
        rmap = {sub["id"]: ref_lookup[(t_id, sub["id"])] for sub in subs}
        dlines, b_top, t_top, h_top = emit_dispatch_tree(ctx, disp, t_id, dags_nm, cgs_s, ords_s, sym_s, rmap)
        top_lines.extend(dlines)
        chk = ctx.check_fn
        rbox_lit = box_lit([F(x) for x in tr["box_lo"]], [F(x) for x in tr["box_hi"]])
        top_lines.append(f"noncomputable def {t_id}_box : CBox6 := {rbox_lit}")
        top_lines.append(f"noncomputable abbrev {t_id}_tree : RestTree := {t_top}")
        top_lines.append(
            f"theorem {t_id}_ok : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {t_id}_box {t_id}_tree = true := {h_top}"
        )
        if ctx.engine == "g3analytic":
            top_lines.append(
                f"theorem {t_id}_ok_any : {chk} {dags_nm} {cgs_s} {ords_s} {sym_s} {t_id}_box {t_id}_tree = true := {t_id}_ok"
            )
        elif ctx.engine != "analytic56":
            any_ctor = "Or.inl" if ctx.engine == "flat56" else "Or.inr"
            top_lines.append(
                f"theorem {t_id}_ok_any : checkRestTreeAny {dags_nm} {cgs_s} {ords_s} {sym_s} {t_id}_box {t_id}_tree := {any_ctor} {t_id}_ok"
            )
        top_lines.append("")
    top_lines.extend([f"end {top_fqn}", ""])
    top_path = shards_dir / f"{cert_mod}.lean"
    emit.write_lean_file(top_path, "\n".join(top_lines), max_lines=2000, require_header=True, forbid_heavy_imports=True)
    emitted_rel.append(str(top_path.relative_to(lean_root)))

    stats = {
        "trees": len(trees),
        "flat56_trees": n_f56,
        "l2plus_trees": n_l2p,
        "shards": len(shard_mods),
    }
    return emitted_rel, stats


def main():
    ap = argparse.ArgumentParser(
        description="Self-contained RestCompact Flat56/L2+ emitter for ALL 36 Rest+Tsk debts + 4 shared lemmas."
    )
    ap.add_argument("--seeds-tar", type=Path, default=DEFAULT_SEEDS_TAR,
                    help="Path to bundled certs_json.tar.gz seed archive")
    ap.add_argument("--certs-dir", type=Path, default=None,
                    help="Optional unpacked certs_json directory (overrides --seeds-tar)")
    ap.add_argument("--lean-root", type=Path, default=REPO_ROOT / "lean",
                    help="Target lean/ source root")
    ap.add_argument("--wave", type=str, default="ALL", help="Wave filter (W0, W1, W2, W3, or ALL)")
    ap.add_argument("--only", type=str, nargs="*", default=None, help="Optional list of cert IDs/decls to emit")
    ap.add_argument("--ns-prefix", type=str, default="Kepler.Nli.RestCompact")
    ap.add_argument("--engine", type=str, choices=("flat56", "analytic56", "g3analytic", "l2plus"), default="flat56")
    ap.add_argument("--l2plus-trees", type=str, nargs="*", default=[],
                    help="Specific <CertId>:<tree_id> entries to emit with l2plus fallback")
    ap.add_argument("--l2plus-certs", type=str, nargs="*", default=[],
                    help="Specific <CertId> packs to emit entirely with l2plus fallback")
    ap.add_argument("--max-shard-evals", type=int, default=600)
    ap.add_argument("--max-batch-evals", type=int, default=8)
    ap.add_argument("--max-shard-leaves", type=int, default=400)
    ap.add_argument("--max-shard-lines", type=int, default=1400)
    ap.add_argument("--fold-max-lines", type=int, default=1700)
    ap.add_argument("--manifest", type=Path, default=None)
    args = ap.parse_args()

    l2_trees = set(args.l2plus_trees)
    l2_certs = set(args.l2plus_certs)

    def run_on_dir(certs_dir: Path) -> None:
        all_emitted: list[str] = []
        tot_f56_trees = 0
        tot_l2p_trees = 0
        tot_shards = 0
        for p in sorted(certs_dir.glob("*.json")):
            if p.name == "manifest.json":
                continue
            d = json.loads(p.read_text(encoding="utf-8"))
            cid = d.get("id") or d.get("decl")
            if args.only is not None and cid not in args.only:
                continue
            if args.only is None and args.wave != "ALL" and d.get("wave") != args.wave:
                continue
            if args.engine == "l2plus" or cid in l2_certs:
                c_eng = "l2plus"
            elif args.engine == "g3analytic":
                c_eng = "g3analytic"
            elif args.engine == "analytic56":
                c_eng = "analytic56"
            else:
                c_eng = "flat56"
            rels, st = emit_cert_pack(
                p, args.lean_root, args.ns_prefix,
                engine=c_eng,
                l2plus_trees=l2_trees,
                max_shard_evals=args.max_shard_evals,
                max_batch_evals=args.max_batch_evals,
                max_shard_leaves=args.max_shard_leaves,
                max_shard_lines=args.max_shard_lines,
                fold_max_lines=args.fold_max_lines,
            )
            all_emitted.extend(rels)
            tot_f56_trees += st["flat56_trees"]
            tot_l2p_trees += st["l2plus_trees"]
            tot_shards += st["shards"]
            if rels:
                print(
                    f"  emitted {cid:32s}: {st['shards']:2d} sub-shard(s) "
                    f"[{st['flat56_trees']} flat56 / {st['l2plus_trees']} l2plus trees] ({len(rels)} files)"
                )

        # Cross-cert tiny-shard consolidation for analytic56 full runs:
        #   1) Fold `nliRestZTGIJCF4_1_0_0_0_Defs` (69L) into `nliRestGLFVCVK4_Defs` (265L -> 334L, -1 mod).
        #   2) Pack the 3 fast standalone certs (`SH_D1_M0_MSSSSS`, `nliRestZTGIJCF4_0_0_1_1`,
        #      `nliRestQITNPEA1_1_1`; total ~1,355L, ~9.7s) into `nliRestQITNPEA1_1_1.lean` (-2 mods).
        if args.only is None and args.engine == "analytic56":
            ns_dir = Path(*args.ns_prefix.split("."))
            shards_dir = args.lean_root / ns_dir / "Shards"

            def strip_header_and_imports(text: str) -> str:
                out_l: list[str] = []
                in_body = False
                for ln in text.splitlines():
                    if not in_body:
                        s = ln.strip()
                        if not s or s.startswith("--") or s.startswith("import "):
                            continue
                        in_body = True
                    out_l.append(ln)
                return "\n".join(out_l) + "\n"

            glf_defs = shards_dir / "nliRestGLFVCVK4_Defs.lean"
            ztg_defs = shards_dir / "nliRestZTGIJCF4_1_0_0_0_Defs.lean"
            if glf_defs.is_file() and ztg_defs.is_file():
                merged_defs = glf_defs.read_text(encoding="utf-8").rstrip() + "\n\n" + strip_header_and_imports(
                    ztg_defs.read_text(encoding="utf-8")
                )
                emit.write_lean_file(glf_defs, merged_defs, max_lines=2000, require_header=True, forbid_heavy_imports=True)
                ztg_defs.unlink()
                ztg_defs_rel = str(ztg_defs.relative_to(args.lean_root))
                all_emitted = [r for r in all_emitted if r != ztg_defs_rel]
                old_imp = f"import {args.ns_prefix}.Shards.nliRestZTGIJCF4_1_0_0_0_Defs"
                new_imp = f"import {args.ns_prefix}.Shards.nliRestGLFVCVK4_Defs"
                for nm in ("nliRestZTGIJCF4_1_0_0_0_S00.lean", "nliRestZTGIJCF4_1_0_0_0_S01.lean", "nliRestZTGIJCF4_1_0_0_0.lean"):
                    p_ztg = shards_dir / nm
                    if p_ztg.is_file():
                        txt = p_ztg.read_text(encoding="utf-8").replace(old_imp, new_imp)
                        emit.write_lean_file(p_ztg, txt, max_lines=2000, require_header=True, forbid_heavy_imports=True)

            p_sh = shards_dir / "SH_D1_M0_MSSSSS.lean"
            p_z0 = shards_dir / "nliRestZTGIJCF4_0_0_1_1.lean"
            p_q1 = shards_dir / "nliRestQITNPEA1_1_1.lean"
            if p_sh.is_file() and p_z0.is_file() and p_q1.is_file():
                merged_fast = (
                    p_q1.read_text(encoding="utf-8").rstrip()
                    + "\n\n"
                    + strip_header_and_imports(p_sh.read_text(encoding="utf-8")).rstrip()
                    + "\n\n"
                    + strip_header_and_imports(p_z0.read_text(encoding="utf-8"))
                )
                emit.write_lean_file(p_q1, merged_fast, max_lines=2000, require_header=True, forbid_heavy_imports=True)
                rm_rels = {str(p_sh.relative_to(args.lean_root)), str(p_z0.relative_to(args.lean_root))}
                p_sh.unlink()
                p_z0.unlink()
                all_emitted = [r for r in all_emitted if r not in rm_rels]

        if args.manifest is not None:
            repo_rels = [f"lean/{r}" for r in all_emitted]
            repo_base = args.lean_root.resolve().parent
            cnt = emit.write_manifest(args.manifest, repo_rels, repo_base)
            checked, errs = emit.verify_manifest(args.manifest, repo_base)
            assert not errs and checked == cnt, f"Manifest verify failed: {errs}"
            print(f"Manifest {args.manifest}: {checked} files verified PASS")
        print(
            f"Total emitted zero-Mathlib shard files: {len(all_emitted)} "
            f"({tot_shards} sub-shards; {tot_f56_trees} flat56 trees, {tot_l2p_trees} l2plus trees)"
        )

    if args.certs_dir is not None:
        run_on_dir(args.certs_dir)
    else:
        with tempfile.TemporaryDirectory() as td:
            with tarfile.open(args.seeds_tar, "r:gz") as tf:
                tf.extractall(td)
            cdir = Path(td) / "certs_json"
            if not cdir.is_dir():
                cdir = Path(td)
            run_on_dir(cdir)


if __name__ == "__main__":
    main()
