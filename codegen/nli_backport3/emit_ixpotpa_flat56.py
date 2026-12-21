#!/usr/bin/env python3
"""Zero-Mathlib Analytic Emitter for `bank_IXPOTPA` (`codegen/nli_backport3/emit_ixpotpa_flat56.py`).

Reuses `Kepler.Nli.Engines.RestCompact.Gamma3fAnalytic56Core.evalGamma3fAJ` on coords `(0, 1, 5)`
(swapping seed dim `2 <-> 5`) together with a pure-`SI` 3-var analytic `evalIxEtaAJ` for
`2500 * x0 * x1 * x5 - 4489 * upsX(x0, x1, x5)` (0 `sqrt`, 0 `atan`, 0 `div`).

Generates:
1. `IxpotpaFlat56Core.lean`: zero-Mathlib `evalIxEtaAJ`, `checkIxDisjTree`, and legacy `mk_eta`.
2. `IxpotpaFlat56Cert.lean`: batched `by decide +kernel` certificates for all 4 3D zones.
3. `IxpotpaFlat56Fold.lean`: `evalIxEtaAJ_encl` + `disj2_of_ixTree` + `zone_disj_*`.
"""
from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path


def load_emit_lib(repo_root: Path):
    sys.path.insert(0, str(repo_root))
    from codegen.lib import emit  # type: ignore
    return emit


GENERATOR_ID = "codegen/nli_backport3/emit_ixpotpa_flat56.py"


def qr_lit(q: F) -> str:
    q = F(q)
    return f"⟨({q.numerator} : Int), {q.denominator - 1}⟩"


def vec6_lit(qs: list[F]) -> str:
    return "vec6 " + " ".join(qr_lit(q) for q in qs)


def box_lit(box: list[tuple[F, F]]) -> str:
    return f"⟨{vec6_lit([a for a, _ in box])}, {vec6_lit([b for _, b in box])}⟩"


def swap_dim_25(d: int) -> int:
    if d == 2:
        return 5
    if d == 5:
        return 2
    return d


def swap_box_25(box: list[tuple[F, F]]) -> list[tuple[F, F]]:
    b = list(box)
    b[2], b[5] = b[5], b[2]
    return b


def _iadd(a, b): return (a[0] + b[0], a[1] + b[1])
def _isub(a, b): return (a[0] - b[1], a[1] - b[0])
def _imul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def widen_g3_sqrts(box: list[tuple[F, F]], t: dict) -> dict:
    """Widen `[s2, s3]` hints in `disj 0` leaves to cover `Gamma3fAnalytic56Core`'s `g1BoxOf` `dBox`."""
    import math
    k = t["kind"]
    if k == "bisect":
        d = t["dim"]; cut = F(t["cut"])
        bL = list(box); bL[d] = (box[d][0], cut)
        bR = list(box); bR[d] = (cut, box[d][1])
        return {**t, "l": widen_g3_sqrts(bL, t["l"]), "r": widen_g3_sqrts(bR, t["r"])}
    if k == "disj" and t["dagIdx"] == 0 and t["leaf"]["kind"] == "k2t":
        x0, x1, x2 = box[0], box[1], box[5]
        yc = [(a + b) / 2 for a, b in (x0, x1, x2)]
        w = [(b - a) / 2 for a, b in (x0, x1, x2)]
        xc = [y * y for y in yc]
        u = 2 * (xc[0] * xc[1] + xc[0] * xc[2] + xc[1] * xc[2]) - (xc[0] ** 2 + xc[1] ** 2 + xc[2] ** 2)
        dMid = 2 * u - xc[0] * xc[1] * xc[2]
        Y = [x0, x1, x2]
        X = [(a * a, b * b) for a, b in Y]
        dD0 = _isub(_imul((F(4), F(4)), _isub(_iadd(X[1], X[2]), X[0])), _imul(X[1], X[2]))
        dD1 = _isub(_imul((F(4), F(4)), _isub(_iadd(X[0], X[2]), X[1])), _imul(X[0], X[2]))
        dD2 = _isub(_imul((F(4), F(4)), _isub(_iadd(X[0], X[1]), X[2])), _imul(X[0], X[1]))
        Dp0 = _imul((F(2), F(2)), _imul(Y[0], dD0))
        Dp1 = _imul((F(2), F(2)), _imul(Y[1], dD1))
        Dp2 = _imul((F(2), F(2)), _imul(Y[2], dD2))
        rad = sum(max(abs(p[0]), abs(p[1])) * wi for p, wi in zip((Dp0, Dp1, Dp2), w))
        lo = dMid - rad; hi = dMid + rad
        # Pad by 2^-38 ~ 3.6e-12 relative (well above 56-bit rounding) using exact scale 10^12
        S = 10**12
        S2 = S * S
        pad = F(1, 10**7)
        lo_p = max(F(1, 100), lo - pad)
        hi_p = hi + pad
        s2_n = math.isqrt((lo_p.numerator * S2) // lo_p.denominator)
        s3_q, s3_r = divmod(hi_p.numerator * S2, hi_p.denominator)
        s3_n = math.isqrt(s3_q + (1 if s3_r else 0)) + 1
        old_sq = t["leaf"]["sqrts"]
        new_sq = [old_sq[0], old_sq[1], str(F(s2_n, S)), str(F(s3_n, S))]
        return {**t, "leaf": {**t["leaf"], "sqrts": new_sq}}
    return t


def remap_tree_25(t: dict) -> dict:
    k = t["kind"]
    if k == "k2t":
        return t
    if k == "disj":
        return {"kind": "disj", "dagIdx": t["dagIdx"], "leaf": remap_tree_25(t["leaf"])}
    if k == "symPrune":
        return {"kind": "symPrune", "a": swap_dim_25(t["a"]), "b": swap_dim_25(t["b"])}
    if k == "bisect":
        return {
            "kind": "bisect",
            "dim": swap_dim_25(t["dim"]),
            "cut": t["cut"],
            "l": remap_tree_25(t["l"]),
            "r": remap_tree_25(t["r"]),
        }
    raise ValueError(f"Unknown tree kind {k}")


def emit_tree_expr(t: dict, indent: str = "  ") -> str:
    k = t["kind"]
    if k == "k2t":
        sq = "[" + ", ".join(qr_lit(F(s)) for s in t["sqrts"]) + "]"
        return f".k2t {t['tags']} {sq}"
    if k == "disj":
        return f".disj {t['dagIdx']} ({emit_tree_expr(t['leaf'], indent)})"
    if k == "symPrune":
        return f".symPrune {t['a']} {t['b']}"
    if k == "bisect":
        l_s = emit_tree_expr(t["l"], indent + " ")
        r_s = emit_tree_expr(t["r"], indent + " ")
        return f".bisect {t['dim']} {qr_lit(F(t['cut']))} (\n{indent}{l_s}) (\n{indent}{r_s})"
    raise ValueError(f"Unknown tree kind {k}")


def emit_eta_dag(nodes: list[list]) -> str:
    lines = ["noncomputable def mk_eta (_tags : Nat) (_sqrts : List QR) : List (NNode 6) := ["]
    n = len(nodes)
    for idx, (op, a, b, qstr) in enumerate(nodes):
        comma = "," if idx + 1 < n else ""
        if op == 0:
            s = f"mkc {qr_lit(F(qstr))}"
        elif op == 1:
            s = f"mk1 {a}"
        elif op in (2, 3, 4):
            s = f"mk2 {op} {a} {b}"
        else:
            raise ValueError(f"Unsupported eta op {op}")
        lines.append(f"    {s}{comma}")
    lines.append("  ]")
    return "\n".join(lines)


CORE_BODY = """noncomputable def mk1 (k : Nat) : NNode 6 := mk2 1 k 0

/-! ## Pure-`SI` 3-Var Analytic `SJet56` Evaluator for `etaY^2 > 1.34^2` on coords `(0, 1, 5)` -/

noncomputable def ixC2500 : SI := siPackQR56K ⟨2500, 0⟩
noncomputable def ixC4489 : SI := siPackQR56K ⟨4489, 0⟩
noncomputable def ixC8978 : SI := siPackQR56K ⟨8978, 0⟩
noncomputable def ixC3 : SI := siPackQR56K ⟨3, 0⟩
noncomputable def ixC4 : SI := siPackQR56K ⟨4, 0⟩

noncomputable def evalIxEtaAJ (box : SBox56) : SJet56 :=
  let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c5
  let Y0 := ziInfA y0 box.w.w0; let Y1 := ziInfA y1 box.w.w1; let Y2 := ziInfA y2 box.w.w5
  let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
  let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
  let u := siSubK (siDblK (siAddK (siAddK (siMul56K x0 x1) (siMul56K x0 x2)) (siMul56K x1 x2)))
                  (siAddK (siAddK (siMul56K x0 x0) (siMul56K x1 x1)) (siMul56K x2 x2))
  let v := siSubK (siMul56K ixC2500 (siMul56K (siMul56K x0 x1) x2)) (siMul56K ixC4489 u)
  let gOf (ya xa xb xc : SI) : SI :=
    siDblK (siMul56K ya (siSubK (siMul56K ixC2500 (siMul56K xb xc))
                                (siMul56K ixC8978 (siSubK (siAddK xb xc) xa))))
  let hiiOf (Xa Xb Xc : SI) : SI :=
    siDblK (siSubK (siMul56K ixC2500 (siMul56K Xb Xc))
                   (siMul56K ixC8978 (siSubK (siAddK Xb Xc) (siMul56K ixC3 Xa))))
  let hijOf (Ya Yb Xc : SI) : SI :=
    siMul56K (siMul56K ixC4 (siMul56K Ya Yb)) (siSubK (siMul56K ixC2500 Xc) ixC8978)
  ajToSJet box ⟨v,
    ⟨gOf y0 x0 x1 x2, gOf y1 x1 x0 x2, .zero, .zero, .zero, gOf y2 x2 x0 x1⟩,
    ⟨hiiOf X0 X1 X2, hijOf Y1 Y0 X2, hiiOf X1 X0 X2,
     .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero,
     hijOf Y2 Y0 X1, hijOf Y2 Y1 X0, .zero, .zero, .zero, hiiOf X2 X0 X1⟩⟩

@[expose] noncomputable def checkIxDisjTree (m1 : Bool) (cC : QR) (symPairs : List (Fin 6 × Fin 6)) :
    CBox6 → LpTreeL2Plus → Bool
  | cur, .disj 0 (.k2t _ sqrts) =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match evalGamma3fAJ m1 ⟨1, 124⟩ cC sqrts box with
         | some root => sSlackOk56 box root
         | none => false)
  | cur, .disj 1 (.k2t _ _) =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         sSlackOk56 box (evalIxEtaAJ box))
  | cur, .symPrune a b => memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkIxDisjTree m1 cC symPairs (boxSplitLeft cur dim cut) l &&
      checkIxDisjTree m1 cC symPairs (boxSplitRight cur dim cut) r
  | _, _ => false

theorem checkIx_bisect_eq {m1 : Bool} {cC : QR} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkIxDisjTree m1 cC symPairs (boxSplitLeft cur dim cut) l = true)
    (hr : checkIxDisjTree m1 cC symPairs (boxSplitRight cur dim cut) r = true) :
    checkIxDisjTree m1 cC symPairs cur (.bisect dim cut l r) = true := by
  simp only [checkIxDisjTree, Bool.and_eq_true]
  exact ⟨⟨(Bool.and_eq_true _ _).mp hc, hl⟩, hr⟩
"""


FOLD_PREAMBLE = """/-! ## Exact Target & Soundness of `evalIxEtaAJ` + `checkIxDisjTree` -/

noncomputable def ixEtaTarget (x : Fin 6 → ℝ) : ℝ :=
  let x1 := x 0 * x 0; let y := x 1 * x 1; let z := x 5 * x 5
  let ups := 2 * (x1 * y + x1 * z + y * z) - (x1 * x1 + y * y + z * z)
  2500 * (x1 * y * z) - 4489 * ups

private theorem ixC2500_mem : siMem ixC2500 (2500 : ℝ) :=
  by simpa [ixC2500, qrToQ_def] using siMem_packQR56K ⟨2500, 0⟩
private theorem ixC4489_mem : siMem ixC4489 (4489 : ℝ) :=
  by simpa [ixC4489, qrToQ_def] using siMem_packQR56K ⟨4489, 0⟩
private theorem ixC8978_mem : siMem ixC8978 (8978 : ℝ) :=
  by simpa [ixC8978, qrToQ_def] using siMem_packQR56K ⟨8978, 0⟩
private theorem ixC3_mem : siMem ixC3 (3 : ℝ) :=
  by simpa [ixC3, qrToQ_def] using siMem_packQR56K ⟨3, 0⟩
private theorem ixC4_mem : siMem ixC4 (4 : ℝ) :=
  by simpa [ixC4, qrToQ_def] using siMem_packQR56K ⟨4, 0⟩

private theorem siMem_eq_ix {s : SI} {a b : ℝ} (h : siMem s a) (he : a = b) : siMem s b :=
  he ▸ h

private theorem siMem_zero_ix : siMem .zero (0 : ℝ) := by
  unfold siMem; simp

private theorem hasFDerivAt_coord6_ix (k : Fin 6) (x : Fin 6 → ℝ) :
    HasFDerivAt (fun y : Fin 6 → ℝ => y k) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).hasFDerivAt

private theorem hasFDerivAt_sq6_ix (k : Fin 6) (x : Fin 6 → ℝ) :
    HasFDerivAt (fun y : Fin 6 → ℝ => y k * y k) ((2 * x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k) x := by
  have h := (hasFDerivAt_coord6_ix k x).mul (hasFDerivAt_coord6_ix k x)
  exact h.congr_fderiv (by ext v; simp; ring)

private theorem ixEta_p1 (i : Fin 6) (x : Fin 6 → ℝ) :
    partial1 i ixEtaTarget x = match i.val with
      | 0 => 2 * x 0 * (2500 * ((x 1 * x 1) * (x 5 * x 5)) - 8978 * ((x 1 * x 1) + (x 5 * x 5) - (x 0 * x 0)))
      | 1 => 2 * x 1 * (2500 * ((x 0 * x 0) * (x 5 * x 5)) - 8978 * ((x 0 * x 0) + (x 5 * x 5) - (x 1 * x 1)))
      | 5 => 2 * x 5 * (2500 * ((x 0 * x 0) * (x 1 * x 1)) - 8978 * ((x 0 * x 0) + (x 1 * x 1) - (x 5 * x 5)))
      | _ => 0 := by
  have s := hasFDerivAt_sq6_ix
  have h01 := (s 0 x).mul (s 1 x)
  have h05 := (s 0 x).mul (s 5 x)
  have h15 := (s 1 x).mul (s 5 x)
  have h00 := (s 0 x).mul (s 0 x)
  have h11 := (s 1 x).mul (s 1 x)
  have h55 := (s 5 x).mul (s 5 x)
  have hu := (((h01.add h05).add h15).const_mul 2).sub ((h00.add h11).add h55)
  have hraw := ((h01.mul (s 5 x)).const_mul 2500).sub (hu.const_mul 4489)
  have hd : HasFDerivAt ixEtaTarget _ x := hraw.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by
      unfold ixEtaTarget
      dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply])
  unfold partial1; rw [hd.fderiv]
  fin_cases i
  · simp [ContinuousLinearMap.proj, coord]; ring
  · simp [ContinuousLinearMap.proj, coord]; ring
  · simp [ContinuousLinearMap.proj, coord]
  · simp [ContinuousLinearMap.proj, coord]
  · simp [ContinuousLinearMap.proj, coord]
  · simp [ContinuousLinearMap.proj, coord]; ring

private theorem evalIxEtaAJ_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    SActiveEncl (mkSBox56 b) b ixEtaTarget (evalIxEtaAJ (mkSBox56 b)) := by
  have hb := mkSBox56_ok hv
  have hY : ∀ (k : Fin 6) x, boxMemV2 b x →
      siMem (ziInfA ((mkSBox56 b).c.get k) ((mkSBox56 b).w.get k)) (x k) :=
    fun k x hx => siMem_ziInfA (hb.c_mem k) (sBoxOk_delta_bound hb hx k)
  have hX : ∀ (k : Fin 6) x, boxMemV2 b x →
      siMem (siMul56K (ziInfA ((mkSBox56 b).c.get k) ((mkSBox56 b).w.get k))
                      (ziInfA ((mkSBox56 b).c.get k) ((mkSBox56 b).w.get k))) (x k * x k) :=
    fun k x hx => siMem_mul56K (hY k x hx) (hY k x hx)
  have hx : ∀ k : Fin 6, siMem (siMul56K ((mkSBox56 b).c.get k) ((mkSBox56 b).c.get k))
      (boxMidV2 b k * boxMidV2 b k) := fun k => siMem_mul56K (hb.c_mem k) (hb.c_mem k)
  have hgM : ∀ {ya xa xb xc : SI} {yar xar xbr xcr : ℝ},
      siMem ya yar → siMem xa xar → siMem xb xbr → siMem xc xcr →
      siMem (siDblK (siMul56K ya (siSubK (siMul56K ixC2500 (siMul56K xb xc))
                                         (siMul56K ixC8978 (siSubK (siAddK xb xc) xa)))))
        (2 * yar * (2500 * (xbr * xcr) - 8978 * (xbr + xcr - xar))) :=
    fun hy ha hb' hc => siMem_eq_ix
      (siMem_dblK (siMem_mul56K hy (siMem_subK (siMem_mul56K ixC2500_mem (siMem_mul56K hb' hc))
        (siMem_mul56K ixC8978_mem (siMem_subK (siMem_addK hb' hc) ha))))) (by ring)
  have hhiiM : ∀ {Xa Xb Xc : SI} {xar xbr xcr : ℝ},
      siMem Xa xar → siMem Xb xbr → siMem Xc xcr →
      siMem (siDblK (siSubK (siMul56K ixC2500 (siMul56K Xb Xc))
                            (siMul56K ixC8978 (siSubK (siAddK Xb Xc) (siMul56K ixC3 Xa)))))
        (2 * (2500 * (xbr * xcr) - 8978 * (xbr + xcr - 3 * xar))) :=
    fun ha hb' hc => siMem_eq_ix
      (siMem_dblK (siMem_subK (siMem_mul56K ixC2500_mem (siMem_mul56K hb' hc))
        (siMem_mul56K ixC8978_mem (siMem_subK (siMem_addK hb' hc) (siMem_mul56K ixC3_mem ha))))) (by ring)
  have hhijM : ∀ {Ya Yb Xc : SI} {yar ybr xcr : ℝ},
      siMem Ya yar → siMem Yb ybr → siMem Xc xcr →
      siMem (siMul56K (siMul56K ixC4 (siMul56K Ya Yb)) (siSubK (siMul56K ixC2500 Xc) ixC8978))
        (4 * yar * ybr * (2500 * xcr - 8978)) :=
    fun ha hb' hc => siMem_eq_ix
      (siMem_mul56K (siMem_mul56K ixC4_mem (siMem_mul56K ha hb'))
        (siMem_subK (siMem_mul56K ixC2500_mem hc) ixC8978_mem)) (by ring)
  have hA : AEncl b ixEtaTarget
      ⟨siSubK (siMul56K ixC2500 (siMul56K (siMul56K (siMul56K (mkSBox56 b).c.c0 (mkSBox56 b).c.c0) (siMul56K (mkSBox56 b).c.c1 (mkSBox56 b).c.c1)) (siMul56K (mkSBox56 b).c.c5 (mkSBox56 b).c.c5)))
              (siMul56K ixC4489 (siSubK (siDblK (siAddK (siAddK (siMul56K (siMul56K (mkSBox56 b).c.c0 (mkSBox56 b).c.c0) (siMul56K (mkSBox56 b).c.c1 (mkSBox56 b).c.c1)) (siMul56K (siMul56K (mkSBox56 b).c.c0 (mkSBox56 b).c.c0) (siMul56K (mkSBox56 b).c.c5 (mkSBox56 b).c.c5))) (siMul56K (siMul56K (mkSBox56 b).c.c1 (mkSBox56 b).c.c1) (siMul56K (mkSBox56 b).c.c5 (mkSBox56 b).c.c5)))) (siAddK (siAddK (siMul56K (siMul56K (mkSBox56 b).c.c0 (mkSBox56 b).c.c0) (siMul56K (mkSBox56 b).c.c0 (mkSBox56 b).c.c0)) (siMul56K (siMul56K (mkSBox56 b).c.c1 (mkSBox56 b).c.c1) (siMul56K (mkSBox56 b).c.c1 (mkSBox56 b).c.c1))) (siMul56K (siMul56K (mkSBox56 b).c.c5 (mkSBox56 b).c.c5) (siMul56K (mkSBox56 b).c.c5 (mkSBox56 b).c.c5))))),
       ⟨siDblK (siMul56K (mkSBox56 b).c.c0 (siSubK (siMul56K ixC2500 (siMul56K (siMul56K (mkSBox56 b).c.c1 (mkSBox56 b).c.c1) (siMul56K (mkSBox56 b).c.c5 (mkSBox56 b).c.c5))) (siMul56K ixC8978 (siSubK (siAddK (siMul56K (mkSBox56 b).c.c1 (mkSBox56 b).c.c1) (siMul56K (mkSBox56 b).c.c5 (mkSBox56 b).c.c5)) (siMul56K (mkSBox56 b).c.c0 (mkSBox56 b).c.c0))))),
        siDblK (siMul56K (mkSBox56 b).c.c1 (siSubK (siMul56K ixC2500 (siMul56K (siMul56K (mkSBox56 b).c.c0 (mkSBox56 b).c.c0) (siMul56K (mkSBox56 b).c.c5 (mkSBox56 b).c.c5))) (siMul56K ixC8978 (siSubK (siAddK (siMul56K (mkSBox56 b).c.c0 (mkSBox56 b).c.c0) (siMul56K (mkSBox56 b).c.c5 (mkSBox56 b).c.c5)) (siMul56K (mkSBox56 b).c.c1 (mkSBox56 b).c.c1))))),
        .zero, .zero, .zero,
        siDblK (siMul56K (mkSBox56 b).c.c5 (siSubK (siMul56K ixC2500 (siMul56K (siMul56K (mkSBox56 b).c.c0 (mkSBox56 b).c.c0) (siMul56K (mkSBox56 b).c.c1 (mkSBox56 b).c.c1))) (siMul56K ixC8978 (siSubK (siAddK (siMul56K (mkSBox56 b).c.c0 (mkSBox56 b).c.c0) (siMul56K (mkSBox56 b).c.c1 (mkSBox56 b).c.c1)) (siMul56K (mkSBox56 b).c.c5 (mkSBox56 b).c.c5)))))⟩,
       ⟨siDblK (siSubK (siMul56K ixC2500 (siMul56K (siMul56K (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1) (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1)) (siMul56K (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5) (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5)))) (siMul56K ixC8978 (siSubK (siAddK (siMul56K (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1) (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1)) (siMul56K (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5) (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5))) (siMul56K ixC3 (siMul56K (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0) (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0)))))),
        siMul56K (siMul56K ixC4 (siMul56K (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1) (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0))) (siSubK (siMul56K ixC2500 (siMul56K (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5) (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5))) ixC8978),
        siDblK (siSubK (siMul56K ixC2500 (siMul56K (siMul56K (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0) (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0)) (siMul56K (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5) (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5)))) (siMul56K ixC8978 (siSubK (siAddK (siMul56K (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0) (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0)) (siMul56K (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5) (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5))) (siMul56K ixC3 (siMul56K (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1) (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1)))))),
        .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero,
        siMul56K (siMul56K ixC4 (siMul56K (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5) (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0))) (siSubK (siMul56K ixC2500 (siMul56K (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1) (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1))) ixC8978),
        siMul56K (siMul56K ixC4 (siMul56K (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5) (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1))) (siSubK (siMul56K ixC2500 (siMul56K (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0) (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0))) ixC8978),
        .zero, .zero, .zero,
        siDblK (siSubK (siMul56K ixC2500 (siMul56K (siMul56K (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0) (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0)) (siMul56K (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1) (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1)))) (siMul56K ixC8978 (siSubK (siAddK (siMul56K (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0) (ziInfA (mkSBox56 b).c.c0 (mkSBox56 b).w.w0)) (siMul56K (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1) (ziInfA (mkSBox56 b).c.c1 (mkSBox56 b).w.w1))) (siMul56K ixC3 (siMul56K (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5) (ziInfA (mkSBox56 b).c.c5 (mkSBox56 b).w.w5))))))⟩⟩ := by
    refine ⟨hv, fun x _ => by unfold ixEtaTarget; fun_prop, ?_, ?_, ?_⟩
    · unfold ixEtaTarget
      exact siMem_eq_ix
        (siMem_subK (siMem_mul56K ixC2500_mem (siMem_mul56K (siMem_mul56K (hx 0) (hx 1)) (hx 5)))
          (siMem_mul56K ixC4489_mem (siMem_subK (siMem_dblK (siMem_addK (siMem_addK (siMem_mul56K (hx 0) (hx 1)) (siMem_mul56K (hx 0) (hx 5))) (siMem_mul56K (hx 1) (hx 5))))
            (siMem_addK (siMem_addK (siMem_mul56K (hx 0) (hx 0)) (siMem_mul56K (hx 1) (hx 1))) (siMem_mul56K (hx 5) (hx 5)))))) (by ring)
    · intro i; rw [ixEta_p1 i (boxMidV2 b)]
      fin_cases i
      · exact hgM (hb.c_mem 0) (hx 0) (hx 1) (hx 5)
      · exact hgM (hb.c_mem 1) (hx 1) (hx 0) (hx 5)
      · exact siMem_zero_ix
      · exact siMem_zero_ix
      · exact siMem_zero_ix
      · exact hgM (hb.c_mem 5) (hx 5) (hx 0) (hx 1)
    · intro i j ξ hξ
      have s := hasFDerivAt_sq6_ix; have c := hasFDerivAt_coord6_ix
      unfold partial2; rw [show (fun y => partial1 i ixEtaTarget y) = _ from funext (ixEta_p1 i)]
      fin_cases i
      · have hd := (((c 0 ξ).const_mul 2).mul ((((s 1 ξ).mul (s 5 ξ)).const_mul 2500).sub ((((s 1 ξ).add (s 5 ξ)).sub (s 0 ξ)).const_mul 8978))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply])
        have hd_t : HasFDerivAt (fun y : Fin 6 → ℝ => 2 * y 0 * (2500 * (y 1 * y 1 * (y 5 * y 5)) - 8978 * (y 1 * y 1 + y 5 * y 5 - y 0 * y 0))) _ ξ := hd
        have hf_eq : (fun x : Fin 6 → ℝ => match (0 : Nat) with
          | 0 => 2 * x 0 * (2500 * (x 1 * x 1 * (x 5 * x 5)) - 8978 * (x 1 * x 1 + x 5 * x 5 - x 0 * x 0))
          | 1 => 2 * x 1 * (2500 * (x 0 * x 0 * (x 5 * x 5)) - 8978 * (x 0 * x 0 + x 5 * x 5 - x 1 * x 1))
          | 5 => 2 * x 5 * (2500 * (x 0 * x 0 * (x 1 * x 1)) - 8978 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
          | _ => 0) = fun y => 2 * y 0 * (2500 * (y 1 * y 1 * (y 5 * y 5)) - 8978 * (y 1 * y 1 + y 5 * y 5 - y 0 * y 0)) := rfl
        rw [hf_eq, hd_t.fderiv]
        fin_cases j
        · exact siMem_eq_ix (hhiiM (hX 0 ξ hξ) (hX 1 ξ hξ) (hX 5 ξ hξ)) (by simp [ContinuousLinearMap.proj, coord]; ring)
        · exact siMem_eq_ix (hhijM (hY 1 ξ hξ) (hY 0 ξ hξ) (hX 5 ξ hξ)) (by simp [ContinuousLinearMap.proj, coord]; ring)
        · simp [ContinuousLinearMap.proj, coord]; exact siMem_zero_ix
        · simp [ContinuousLinearMap.proj, coord]; exact siMem_zero_ix
        · simp [ContinuousLinearMap.proj, coord]; exact siMem_zero_ix
        · exact siMem_eq_ix (hhijM (hY 5 ξ hξ) (hY 0 ξ hξ) (hX 1 ξ hξ)) (by simp [ContinuousLinearMap.proj, coord]; ring)
      · have hd := (((c 1 ξ).const_mul 2).mul ((((s 0 ξ).mul (s 5 ξ)).const_mul 2500).sub ((((s 0 ξ).add (s 5 ξ)).sub (s 1 ξ)).const_mul 8978))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply])
        have hd_t : HasFDerivAt (fun y : Fin 6 → ℝ => 2 * y 1 * (2500 * (y 0 * y 0 * (y 5 * y 5)) - 8978 * (y 0 * y 0 + y 5 * y 5 - y 1 * y 1))) _ ξ := hd
        have hf_eq : (fun x : Fin 6 → ℝ => match (1 : Nat) with
          | 0 => 2 * x 0 * (2500 * (x 1 * x 1 * (x 5 * x 5)) - 8978 * (x 1 * x 1 + x 5 * x 5 - x 0 * x 0))
          | 1 => 2 * x 1 * (2500 * (x 0 * x 0 * (x 5 * x 5)) - 8978 * (x 0 * x 0 + x 5 * x 5 - x 1 * x 1))
          | 5 => 2 * x 5 * (2500 * (x 0 * x 0 * (x 1 * x 1)) - 8978 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
          | _ => 0) = fun y => 2 * y 1 * (2500 * (y 0 * y 0 * (y 5 * y 5)) - 8978 * (y 0 * y 0 + y 5 * y 5 - y 1 * y 1)) := rfl
        rw [hf_eq, hd_t.fderiv]
        fin_cases j
        · exact siMem_eq_ix (hhijM (hY 1 ξ hξ) (hY 0 ξ hξ) (hX 5 ξ hξ)) (by simp [ContinuousLinearMap.proj, coord]; ring)
        · exact siMem_eq_ix (hhiiM (hX 1 ξ hξ) (hX 0 ξ hξ) (hX 5 ξ hξ)) (by simp [ContinuousLinearMap.proj, coord]; ring)
        · simp [ContinuousLinearMap.proj, coord]; exact siMem_zero_ix
        · simp [ContinuousLinearMap.proj, coord]; exact siMem_zero_ix
        · simp [ContinuousLinearMap.proj, coord]; exact siMem_zero_ix
        · exact siMem_eq_ix (hhijM (hY 5 ξ hξ) (hY 1 ξ hξ) (hX 0 ξ hξ)) (by simp [ContinuousLinearMap.proj, coord]; ring)
      · simp only [fderiv_const_apply]; fin_cases j <;> exact siMem_zero_ix
      · simp only [fderiv_const_apply]; fin_cases j <;> exact siMem_zero_ix
      · simp only [fderiv_const_apply]; fin_cases j <;> exact siMem_zero_ix
      · have hd := (((c 5 ξ).const_mul 2).mul ((((s 0 ξ).mul (s 1 ξ)).const_mul 2500).sub ((((s 0 ξ).add (s 1 ξ)).sub (s 5 ξ)).const_mul 8978))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply])
        have hd_t : HasFDerivAt (fun y : Fin 6 → ℝ => 2 * y 5 * (2500 * (y 0 * y 0 * (y 1 * y 1)) - 8978 * (y 0 * y 0 + y 1 * y 1 - y 5 * y 5))) _ ξ := hd
        have hf_eq : (fun x : Fin 6 → ℝ => match (5 : Nat) with
          | 0 => 2 * x 0 * (2500 * (x 1 * x 1 * (x 5 * x 5)) - 8978 * (x 1 * x 1 + x 5 * x 5 - x 0 * x 0))
          | 1 => 2 * x 1 * (2500 * (x 0 * x 0 * (x 5 * x 5)) - 8978 * (x 0 * x 0 + x 5 * x 5 - x 1 * x 1))
          | 5 => 2 * x 5 * (2500 * (x 0 * x 0 * (x 1 * x 1)) - 8978 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
          | _ => 0) = fun y => 2 * y 5 * (2500 * (y 0 * y 0 * (y 1 * y 1)) - 8978 * (y 0 * y 0 + y 1 * y 1 - y 5 * y 5)) := rfl
        rw [hf_eq, hd_t.fderiv]
        fin_cases j
        · exact siMem_eq_ix (hhijM (hY 5 ξ hξ) (hY 0 ξ hξ) (hX 1 ξ hξ)) (by simp [ContinuousLinearMap.proj, coord]; ring)
        · exact siMem_eq_ix (hhijM (hY 5 ξ hξ) (hY 1 ξ hξ) (hX 0 ξ hξ)) (by simp [ContinuousLinearMap.proj, coord]; ring)
        · simp [ContinuousLinearMap.proj, coord]; exact siMem_zero_ix
        · simp [ContinuousLinearMap.proj, coord]; exact siMem_zero_ix
        · simp [ContinuousLinearMap.proj, coord]; exact siMem_zero_ix
        · exact siMem_eq_ix (hhiiM (hX 5 ξ hξ) (hX 0 ξ hξ) (hX 1 ξ hξ)) (by simp [ContinuousLinearMap.proj, coord]; ring)
  simpa [evalIxEtaAJ] using hA.toSActiveEncl

theorem disj2_of_ixTree (m1 : Bool) (cC : OxI.QR) (symPairs : List (Fin 6 × Fin 6))
    (root : CBox6) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 5)
    (hchk : checkIxDisjTree m1 cC symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < gamma3fTarget m1 (qrToQ ⟨1, 124⟩ : ℝ) (qrToQ cC : ℝ) x ∨ 0 < ixEtaTarget x := by
  have go : ∀ (t : LpTreeL2Plus) (cur : CBox6),
      (∀ y, (tBox cur).mem y → (tBox root).mem y) →
      checkIxDisjTree m1 cC symPairs cur t = true →
      ∀ y, (tBox cur).mem y → (∀ p ∈ symPairs, y p.1 ≤ y p.2) →
        0 < gamma3fTarget m1 (qrToQ ⟨1, 124⟩ : ℝ) (qrToQ cC : ℝ) y ∨ 0 < ixEtaTarget y := by
    intro t; induction t with
    | disj dagIdx leaf =>
      intro cur hsub hc y hy _
      cases dagIdx with
      | zero =>
        cases leaf with
        | k2t _ sqrts =>
          unfold checkIxDisjTree at hc
          cases hv : boxValidB cur.lo cur.hi with
          | false => simp [hv] at hc
          | true =>
            simp only [hv] at hc
            cases hr : evalGamma3fAJ m1 ⟨1, 124⟩ cC sqrts (mkSBox56 cur) with
            | none => simp [hr] at hc
            | some r =>
              simp only [hr] at hc
              left
              exact sSlackOk56_pos (mkSBox56_ok hv)
                (evalGamma3fAJ_encl hv m1 ⟨1, 124⟩ cC sqrts (fun z hz => hpos z (hsub z hz)) hr) hc y hy
        | _ => simp [checkIxDisjTree] at hc
      | succ d =>
        cases d with
        | zero =>
          cases leaf with
          | k2t _ _ =>
            unfold checkIxDisjTree at hc
            cases hv : boxValidB cur.lo cur.hi with
            | false => simp [hv] at hc
            | true =>
              simp only [hv] at hc
              right
              exact sSlackOk56_pos (mkSBox56_ok hv) (evalIxEtaAJ_encl hv) hc y hy
          | _ => simp [checkIxDisjTree] at hc
        | succ _ => simp [checkIxDisjTree] at hc
    | symPrune a b =>
      intro cur _ hc y hy hsym
      simp only [checkIxDisjTree, Bool.and_eq_true] at hc
      obtain ⟨hmem, hlt⟩ := hc
      obtain ⟨p, hp_m, hp_eq⟩ := List.any_eq_true.mp hmem
      simp only [Bool.and_eq_true, beq_iff_eq] at hp_eq
      have hpa : p.1 = a := hp_eq.1
      have hpb : p.2 = b := hp_eq.2
      have hle : y a ≤ y b := by simpa [hpa, hpb] using hsym p hp_m
      have hltR : (Kepler.Nli.Engines.OxCompact.qrVal (cur.hi b) : ℝ) < (Kepler.Nli.Engines.OxCompact.qrVal (cur.lo a) : ℝ) := by
        exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_lt (cur.hi b) (cur.lo a)).mp hlt
      have hya : (Kepler.Nli.Engines.OxCompact.qrVal (cur.lo a) : ℝ) ≤ y a := (hy a).1
      have hyb : y b ≤ (Kepler.Nli.Engines.OxCompact.qrVal (cur.hi b) : ℝ) := (hy b).2
      linarith
    | bisect dim cut l r ihl ihr =>
      intro cur hsub hc y hy hsym
      simp only [checkIxDisjTree, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hlo_c, hc_hi⟩, hcL⟩, hcR⟩ := hc
      have hlo_cR : (Kepler.Nli.Engines.OxCompact.qrVal (cur.lo dim) : ℝ) ≤ (Kepler.Nli.Engines.OxCompact.qrVal cut : ℝ) := by
        exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le (cur.lo dim) cut).mp hlo_c
      have hc_hiR : (Kepler.Nli.Engines.OxCompact.qrVal cut : ℝ) ≤ (Kepler.Nli.Engines.OxCompact.qrVal (cur.hi dim) : ℝ) := by
        exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le cut (cur.hi dim)).mp hc_hi
      by_cases hle : y dim ≤ (Kepler.Nli.Engines.OxCompact.qrVal cut : ℝ)
      · exact ihl (boxSplitLeft cur dim cut) (fun z hz => hsub z (fun i => by
          have hz' := hz i; by_cases hi : i = dim
          · subst hi; simp only [tBox, boxSplitLeft, ↓reduceIte] at hz' ⊢
            exact ⟨hz'.1, le_trans hz'.2 hc_hiR⟩
          · simp only [tBox, boxSplitLeft, hi, ↓reduceIte] at hz' ⊢; exact hz')) hcL y (fun i => by
          have hy' := hy i; by_cases hi : i = dim
          · subst hi; simp only [tBox, boxSplitLeft, ↓reduceIte] at hy' ⊢
            exact ⟨hy'.1, hle⟩
          · simp only [tBox, boxSplitLeft, hi, ↓reduceIte] at hy' ⊢; exact hy') hsym
      · exact ihr (boxSplitRight cur dim cut) (fun z hz => hsub z (fun i => by
          have hz' := hz i; by_cases hi : i = dim
          · subst hi; simp only [tBox, boxSplitRight, ↓reduceIte] at hz' ⊢
            exact ⟨le_trans hlo_cR hz'.1, hz'.2⟩
          · simp only [tBox, boxSplitRight, hi, ↓reduceIte] at hz' ⊢; exact hz')) hcR y (fun i => by
          have hy' := hy i; by_cases hi : i = dim
          · subst hi; simp only [tBox, boxSplitRight, ↓reduceIte] at hy' ⊢
            exact ⟨le_of_not_ge hle, hy'.2⟩
          · simp only [tBox, boxSplitRight, hi, ↓reduceIte] at hy' ⊢; exact hy') hsym
    | _ => intro _ _ hc; simp [checkIxDisjTree] at hc
  exact go tree root (fun _ h => h) hchk
"""


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit analytic Ixpotpa Core + Cert + Fold Lean modules.")
    ap.add_argument("--repo-root", type=Path, required=True)
    ap.add_argument("--seed-json", type=Path, default=Path(__file__).resolve().parent / "seeds/ixpotpa_flat56_seeds.json")
    ap.add_argument("--out-dir", type=Path, required=True)
    args = ap.parse_args()

    emit = load_emit_lib(args.repo_root)
    seed_sha = emit.sha256_file(args.seed_json)
    data = json.loads(args.seed_json.read_text(encoding="utf-8"))

    args.out_dir.mkdir(parents=True, exist_ok=True)
    header = emit.make_header(
        GENERATOR_ID,
        seed_sha,
        note="Zero-Mathlib analytic Gamma3f+IxEta certs for bank_IXPOTPA on coords (0, 1, 5)",
    )

    eta_info = data["dags"]["eta"]

    # 1. IxpotpaFlat56Core.lean
    core_parts = [
        header,
        "import Kepler.Nli.Engines.RestCompact.Gamma3fAnalytic56Core\n",
        "namespace Kepler.Nli.Backport3.IxpotpaFlat56Core\n",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6 mk2 mkc boxValidB boxSplitLeft boxSplitRight)",
        "open Kepler.Nli.Engines.LpCompact",
        "open Kepler.Nli.Engines.RestCompact\n",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000\n",
        CORE_BODY,
        emit_eta_dag(eta_info["nodes"]),
        "\nend Kepler.Nli.Backport3.IxpotpaFlat56Core\n",
    ]
    core_src = "\n".join(core_parts)
    emit.write_lean_file(
        args.out_dir / "IxpotpaFlat56Core.lean",
        core_src,
        max_lines=2000,
        require_header=True,
        forbid_heavy_imports=True,
    )
    print(f"Emitted IxpotpaFlat56Core.lean ({len(core_src.splitlines())} lines)")

    # 2. IxpotpaFlat56Cert.lean (batched `decide +kernel`, dim 2 <-> 5)
    def count_eval_leaves(t: dict) -> int:
        k = t["kind"]
        if k == "bisect":
            return count_eval_leaves(t["l"]) + count_eval_leaves(t["r"])
        if k == "symPrune":
            return 0
        return 1

    cert_parts = [
        header,
        "import Kepler.Nli.Backport3.IxpotpaFlat56Core\n",
        "namespace Kepler.Nli.Backport3.IxpotpaFlat56Cert\n",
        "open OxI",
        "open Kepler.Nli.Engines.OxCompact (vec6 CBox6 boxSplitLeft boxSplitRight)",
        "open Kepler.Nli.Engines.LpCompact",
        "open Kepler.Nli.Backport3.IxpotpaFlat56Core\n",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 16000000\n",
        "def ixSymPairs : List (Fin 6 × Fin 6) := [(1, 5)]\n",
    ]
    MAX_BATCH_LEAVES = 16
    for zname, zinfo in data["certs"].items():
        m_val = zinfo["m"]
        m_bool = "true" if m_val == 1 else "false"
        c_tgt = F(zinfo["c_tgt"])
        c_neg = -c_tgt
        box = swap_box_25([(F(a), F(b)) for a, b in zinfo["box"]])
        tree25 = widen_g3_sqrts(box, remap_tree_25(zinfo["tree"]))
        cert_parts.append(f"def cTgt_{zname} : QR := {qr_lit(c_tgt)}")
        cert_parts.append(f"noncomputable def box_{zname} : CBox6 := {box_lit(box)}")

        batch_defs: list[str] = []
        batch_thms: list[str] = []
        batch_counter = [0]

        def build_batched(node: dict, box_expr: str) -> tuple[str, str]:
            if node["kind"] != "bisect" or count_eval_leaves(node) <= MAX_BATCH_LEAVES:
                idx = batch_counter[0]
                batch_counter[0] += 1
                tname = f"tree_{zname}_b{idx}"
                pname = f"cert_{zname}_b{idx}"
                batch_defs.append(
                    f"noncomputable def {tname} : LpTreeL2Plus :=\n  {emit_tree_expr(node)}"
                )
                batch_thms.append(
                    f"private theorem {pname} : checkIxDisjTree {m_bool} ({qr_lit(c_neg)}) ixSymPairs "
                    f"{box_expr} {tname} = true := by decide +kernel"
                )
                return tname, pname
            dim = node["dim"]
            cut_s = qr_lit(F(node["cut"]))
            l_box = f"(boxSplitLeft {box_expr} {dim} {cut_s})"
            r_box = f"(boxSplitRight {box_expr} {dim} {cut_s})"
            l_tree, l_pf = build_batched(node["l"], l_box)
            r_tree, r_pf = build_batched(node["r"], r_box)
            t_expr = f"(.bisect {dim} {cut_s} {l_tree} {r_tree})"
            p_expr = f"(checkIx_bisect_eq (by decide +kernel) {l_pf} {r_pf})"
            return t_expr, p_expr

        root_tree_expr, root_pf_expr = build_batched(tree25, f"box_{zname}")
        cert_parts.extend(batch_defs)
        cert_parts.append(f"noncomputable def tree_{zname} : LpTreeL2Plus :=\n  {root_tree_expr}")
        cert_parts.extend(batch_thms)
        cert_parts.append(
            f"theorem cert_{zname} : checkIxDisjTree {m_bool} ({qr_lit(c_neg)}) ixSymPairs "
            f"box_{zname} tree_{zname} = true :=\n  {root_pf_expr}\n"
        )
    cert_parts.append("end Kepler.Nli.Backport3.IxpotpaFlat56Cert\n")
    cert_src = "\n".join(cert_parts)
    emit.write_lean_file(
        args.out_dir / "IxpotpaFlat56Cert.lean",
        cert_src,
        max_lines=2000,
        require_header=True,
        forbid_heavy_imports=True,
    )
    print(f"Emitted IxpotpaFlat56Cert.lean ({len(cert_src.splitlines())} lines)")

    # 3. IxpotpaFlat56Fold.lean
    fold_parts = [
        header,
        "import Kepler.Nli.Backport3.IxpotpaFlat56Cert",
        "import Kepler.Nli.Engines.RestCompact.Gamma3fAnalytic56Sound\n",
        "namespace Kepler.Nli.Backport3.IxpotpaFlat56Fold\n",
        "open Kepler.Text",
        "open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ_def boxValidB boxSplitLeft boxSplitRight)",
        "open Kepler.Nli.Engines.OxCompact.Partial2",
        "open Kepler.Nli.Engines.LpCompact",
        "open Kepler.Nli.Engines.LpCompact.V2Sound",
        "open Kepler.Nli.Engines.RestCompact",
        "open Kepler.Nli.Backport3.IxpotpaFlat56Core",
        "open Kepler.Nli.Backport3.IxpotpaFlat56Cert\n",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 400000\n",
        FOLD_PREAMBLE,
    ]
    for zname, zinfo in data["certs"].items():
        m_val = zinfo["m"]
        m_bool = "true" if m_val == 1 else "false"
        c_tgt = F(zinfo["c_tgt"])
        c_neg = -c_tgt
        fold_parts.append(
            f"theorem zone_disj_{zname} (x : Fin 6 → ℝ) (hx : (tBox box_{zname}).mem x) (hle : x 1 ≤ x 5) :\n"
            f"    0 < gamma3fTarget {m_bool} (qrToQ ⟨1, 124⟩ : ℝ) (qrToQ ({qr_lit(c_neg)}) : ℝ) x ∨ 0 < ixEtaTarget x :=\n"
            f"  disj2_of_ixTree {m_bool} ({qr_lit(c_neg)}) ixSymPairs box_{zname} tree_{zname}\n"
            f"    (fun y hy => by\n"
            f"      have h0 := (hy 0).1; have h1 := (hy 1).1; have h5 := (hy 5).1\n"
            f"      simp only [tBox, box_{zname}, vec6, qrToQ_def] at h0 h1 h5; norm_num at h0 h1 h5\n"
            f"      exact ⟨by linarith, by linarith, by linarith⟩)\n"
            f"    cert_{zname} x hx (fun p hp => by simp only [ixSymPairs, List.mem_singleton] at hp; subst hp; exact hle)\n"
        )
    fold_parts.append("end Kepler.Nli.Backport3.IxpotpaFlat56Fold\n")
    fold_src = "\n".join(fold_parts)
    emit.write_lean_file(
        args.out_dir / "IxpotpaFlat56Fold.lean",
        fold_src,
        max_lines=2000,
        require_header=True,
        forbid_heavy_imports=False,
    )
    print(f"Emitted IxpotpaFlat56Fold.lean ({len(fold_src.splitlines())} lines)")


if __name__ == "__main__":
    main()
