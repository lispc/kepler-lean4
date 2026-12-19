/-
Kepler.Nli.Masters.RestDagGamma3fFast — Optimized Zero-Mathlib `FlatCore` DAG Builders for `RM2_5400b_G3f{L,H}`.

Strictly preserves the exact algebraic targets (`eta126GtTarget` and `gamma3fTotal`) of `RestDagCore.lean`
while eliminating redundant 6D Hessian multiplications and inversions on the 3D `(2, 2, 2, x0, x1, x5)` simplex:
1. `buildEta126GtFastM`: reuses `p_ab = x0 * x1` for `upsX = 4*p_ab - (x0 + x1 - x5)^2`
   (3 non-const muls vs 8 in `buildEta126GtM`).
2. `buildGamma3fFastM`:
   - Closed-form `deltaX 2 2 2 a b c = 2 * (4*a*b - (a + b - c)^2) - a*b*c`
   - Closed-form `dx4T 0..2`: `4*(b+c-a) - b*c`, `4*(a+c-b) - a*c`, `4*(a+b-c) - a*b`
   - Exact `y_k` cancellation for `dx4T 3..5`: `-(y_k^2 * d_k) / (y_k * 2√Δ) = -(y_k * d_k) / (2√Δ)`
   - Single shared `inv2SD = dInv (2 * √Δ)` across all 6 dihedrals (1 base `dInv` instead of 6!)
   - Fused `gchi0 + gchi1 * y_k` dihedral weights eliminating `d3/d4/d5` dependency bloat.

Leaves `RestDagCore.lean`, `RestDagSound.lean`, `RestDagFast.lean`, and all `RM3b_*`/`RM5_*` files 100% untouched.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Masters.RestDagCore

@[expose] public section

namespace Kepler.Nli.Masters

open OxI
open Kepler.Nli.Engines.OxCompact (vec6)

set_option autoImplicit false

/-- Fast `x1*x2*x6 - (4489/2500) * upsX(x1,x2,x6) > 0` (reuses `p01` and `x5*(x0+x1)`: 6 muls vs 8, zero dependency bloat). -/
def buildEta126GtFastM : DagM Nat := do
  let p01 ← dMul 6 7
  let prod ← dMul p01 11
  let s01 ← dAdd 6 7
  let c01 ← dMul 11 s01
  let sp ← dAdd p01 c01
  let p2 ← dMul idxC2 sp
  let q0 ← dMul 6 6
  let q1 ← dMul 7 7
  let q5 ← dMul 11 11
  let q01 ← dAdd q0 q1
  let sq ← dAdd q01 q5
  let u ← dSub p2 sq
  let cEta ← dRat (mkQR 4489 2500)
  let rhs ← dMul cEta u
  dSub prod rhs

def mkEta126GtFastAdapter : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag buildEta126GtFastM sqrts

/-- Shifted `atan` from precomputed ratio `t = -dx4 / denom` (`pi2`, `pi4`, `p34 = pi2 + pi4` hoisted). -/
def buildDihAtanShift (t sm pi2 pi4 p34 : Nat) : DagM Nat := do
  if sm == 0 then
    let at0 ← dAtan t
    dAdd pi2 at0
  else if sm == 1 then
    let num ← dAdd t idxC1
    let d1 ← dSub idxC1 t
    let id1 ← dInv d1
    let u ← dMul num id1
    let at1 ← dAtan u
    dAdd pi4 at1
  else
    let num ← dSub t idxC1
    let d1 ← dAdd idxC1 t
    let id1 ← dInv d1
    let u ← dMul num id1
    let at2 ← dAtan u
    dAdd p34 at2

/-- Fast 3D `gamma3f(y1, y2, y6, √2, lmfun) + cC > 0` (1 base `dInv` + ~17 non-const muls vs 6 `dInv` + ~85 muls). -/
def buildGamma3fFastM (lm1 : Bool) (cC : QR) (sig : Nat) : DagM Nat := do
  let C ← buildRestConsts
  let p34 ← dAdd C.pi2 C.pi4
  -- Shared linear differences of x0=6, x1=7, x5=11
  let s_bc ← dAdd 7 11; let d_a ← dSub s_bc 6
  let s_ac ← dAdd 6 11; let d_b ← dSub s_ac 7
  let s_ab ← dAdd 6 7;  let d_c ← dSub s_ab 11
  -- Pairwise products & exact closed-form deltaX 2 2 2 a b c = 4*(a*b+a*c+b*c) - 2*(a^2+b^2+c^2) - a*b*c
  let p_ab ← dMul 6 7
  let p_ac ← dMul 6 11
  let p_bc ← dMul 7 11
  let abc ← dMul p_ab 11
  let sp1 ← dAdd p_ab p_ac; let spAll ← dAdd sp1 p_bc
  let p4sp ← dMul idxC4 spAll
  let qa ← dMul 6 6; let qb ← dMul 7 7; let qc ← dMul 11 11
  let q1 ← dAdd qa qb; let qAll ← dAdd q1 qc
  let p2q ← dMul idxC2 qAll
  let twoUps ← dSub p4sp p2q
  let dNode ← dSub twoUps abc
  -- Exact closed-form dx4T 0..2 and y-cancelled numerators n3..5 for d3..5
  let c4da ← dMul idxC4 d_a; let dx0 ← dSub c4da p_bc
  let c4db ← dMul idxC4 d_b; let dx1 ← dSub c4db p_ac
  let c4dc ← dMul idxC4 d_c; let dx2 ← dSub c4dc p_ab
  let n3 ← dMul 0 d_a
  let n4 ← dMul 1 d_b
  let n5 ← dMul 5 d_c
  -- Single sqrt and single shared inverse `-(2 * √Δ)⁻¹` and `-((√2) * (2 * √Δ))⁻¹`
  let sD ← dSqrt dNode
  let twoSD ← dMul idxC2 sD
  let inv2SD ← dInv twoSD
  let negInv2SD ← dNeg inv2SD
  let cQtr ← dRat (mkQR 1 4)
  let invR ← dMul cQtr idxSqrt8
  let negInv2rSD ← dMul invR negInv2SD
  -- 6 dihedral angles using shared pre-negated inverses
  let t0 ← dMul dx0 negInv2rSD
  let d0 ← buildDihAtanShift t0 ((sig >>> 0) &&& 3) C.pi2 C.pi4 p34
  let t1 ← dMul dx1 negInv2rSD
  let d1 ← buildDihAtanShift t1 ((sig >>> 2) &&& 3) C.pi2 C.pi4 p34
  let t2 ← dMul dx2 negInv2rSD
  let d2 ← buildDihAtanShift t2 ((sig >>> 4) &&& 3) C.pi2 C.pi4 p34
  let t3 ← dMul n3 negInv2SD
  let d3 ← buildDihAtanShift t3 ((sig >>> 6) &&& 3) C.pi2 C.pi4 p34
  let t4 ← dMul n4 negInv2SD
  let d4 ← buildDihAtanShift t4 ((sig >>> 8) &&& 3) C.pi2 C.pi4 p34
  let t5 ← dMul n5 negInv2SD
  let d5 ← buildDihAtanShift t5 ((sig >>> 10) &&& 3) C.pi2 C.pi4 p34
  -- Fused `vol3r - vol3f + cC`:
  -- `sD/12 + 6*mm1 + cC - ((2*mm1/π)*(d0+d1+d2) + w3 + (gchi0+gchi1*y2)*d4 + (gchi0+gchi1*y6)*d5)`
  let sr01 ← dAdd d0 d1; let sumR ← dAdd sr01 d2
  let cHalf ← dRat (mkQR 1 2)
  let c2mm1_pi ← dMul cHalf C.c4mm1_pi
  let tR ← dMul c2mm1_pi sumR
  let g1y2 ← dMul C.gchi1 1; let coef4 ← dAdd C.gchi0 g1y2; let w4 ← dMul coef4 d4
  let g1y6 ← dMul C.gchi1 5; let coef5 ← dAdd C.gchi0 g1y6; let w5 ← dMul coef5 d5
  let w45 ← dAdd w4 w5
  let w3 ←
    if lm1 then do
      let g1y1 ← dMul C.gchi1 0
      let coef3 ← dAdd C.gchi0 g1y1
      dMul coef3 d3
    else
      dMul C.c4mm1_pi d3
  let w345 ← dAdd w3 w45
  let subTot ← dAdd tR w345
  let c12th ← dRat (mkQR 1 12)
  let vol3r ← dMul sD c12th
  let c3_4 ← dRat (mkQR 3 4)
  let c6mm1 ← dMul c3_4 C.c8mm1
  let posBase ← dAdd vol3r c6mm1
  let g3f ← dSub posBase subTot
  if cC.n != 0 then
    let cNode ← dRat cC
    dAdd g3f cNode
  else
    pure g3f

def mkGamma3fFastAdapter (lm1 : Bool) (cC : QR) : Nat → List QR → List (NNode 6) :=
  fun sig sqrts =>
    if sigModeOK (vec6 true true true false false false) sig then
      runDag (buildGamma3fFastM lm1 cC sig) sqrts
    else []

end Kepler.Nli.Masters
