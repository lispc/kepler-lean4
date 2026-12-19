/-
Kepler.Nli.Masters.RestDagFast — Optimized Zero-Mathlib `FlatCore` DAG Builders for RM3b & RM5.

Strictly preserves the exact algebraic targets of `RestDagCore.lean` while cutting redundant
non-constant `SI` Hessian multiplications by ~2x–2.8x:
1. `buildRad2Gt2FastM`: uses `buildDeltaOnly` instead of `buildDeltaAndDxs` (eliminates 84 dead
   `dx4` nodes; 47 -> 17 non-const muls, 146 -> 62 nodes).
2. `buildDeltaAndDxsFast`: computes all 15 pairwise products `x_i * x_j` ONCE, shares `s1/s2/s3`
   and pairwise sums `p03+p14 / p03+p25 / p14+p25`, computes `dx0..dx5` with only 6 extra muls
   (instead of 30 redundant muls in 6× `buildDx4Perm`), and exposes the pair table for `upsX`.
3. `buildUpsFast`: `4 * p_ab - (a + b - c)^2` using the cached pair `p_ab` (1 `dSqr` + 1 const
   mul instead of 6 non-const muls/sqrs per face!).
4. `buildSchlafliFastM`: uses `buildDeltaAndDxsFast`, `buildUpsFast`, and hoists `cG`, `ch0`.

Leaves `RestDagCore.lean`, `RestDagSound.lean`, and all `RM2_*` files 100% untouched.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Masters.RestDagCore

@[expose] public section

namespace Kepler.Nli.Masters

open OxI
open Kepler.Nli.Engines.OxCompact (vec6)

set_option autoImplicit false

/-- Cached 15 pairwise products `p_{i,j} = x_i * x_j` (`i < j`). -/
structure PairProds where
  p01 : Nat
  p02 : Nat
  p03 : Nat
  p04 : Nat
  p05 : Nat
  p12 : Nat
  p13 : Nat
  p14 : Nat
  p15 : Nat
  p23 : Nat
  p24 : Nat
  p25 : Nat
  p34 : Nat
  p35 : Nat
  p45 : Nat

def PairProds.get (P : PairProds) (a b : Nat) : Nat :=
  let (i, j) := if a ≤ b then (a, b) else (b, a)
  match i, j with
  | 0, 1 => P.p01 | 0, 2 => P.p02 | 0, 3 => P.p03 | 0, 4 => P.p04 | 0, 5 => P.p05
  | 1, 2 => P.p12 | 1, 3 => P.p13 | 1, 4 => P.p14 | 1, 5 => P.p15
  | 2, 3 => P.p23 | 2, 4 => P.p24 | 2, 5 => P.p25
  | 3, 4 => P.p34 | 3, 5 => P.p35
  | _, _ => P.p45

/-- Shared `deltaX` + all 6 `dx4_by_dih` + `dxs` + 15 pair table (28 non-const muls vs 40). -/
def buildDeltaAndDxsFast (xs : Fin 6 → Nat) :
    DagM (Nat × (Fin 6 → Nat) × (Fin 6 → Nat) × PairProds) := do
  let x0 := xs 0; let x1 := xs 1; let x2 := xs 2
  let x3 := xs 3; let x4 := xs 4; let x5 := xs 5
  -- 15 pairwise products (each computed exactly ONCE)
  let p01 ← dMul x0 x1; let p02 ← dMul x0 x2; let p03 ← dMul x0 x3
  let p04 ← dMul x0 x4; let p05 ← dMul x0 x5; let p12 ← dMul x1 x2
  let p13 ← dMul x1 x3; let p14 ← dMul x1 x4; let p15 ← dMul x1 x5
  let p23 ← dMul x2 x3; let p24 ← dMul x2 x4; let p25 ← dMul x2 x5
  let p34 ← dMul x3 x4; let p35 ← dMul x3 x5; let p45 ← dMul x4 x5
  -- 3 shared linear combinations s1, s2, s3
  let a12 ← dAdd x1 x2; let a45 ← dAdd x4 x5; let a1245 ← dAdd a12 a45
  let a03 ← dAdd x0 x3; let s1 ← dSub a1245 a03
  let a02 ← dAdd x0 x2; let a35 ← dAdd x3 x5; let a0235 ← dAdd a02 a35
  let a14 ← dAdd x1 x4; let s2 ← dSub a0235 a14
  let a01 ← dAdd x0 x1; let a34 ← dAdd x3 x4; let a0134 ← dAdd a01 a34
  let a25 ← dAdd x2 x5; let s3 ← dSub a0134 a25
  -- deltaX (7 muls)
  let t1 ← dMul p03 s1; let t2 ← dMul p14 s2; let t3 ← dMul p25 s3
  let m1 ← dMul p12 x3; let m2 ← dMul p02 x4; let m3 ← dMul p01 x5; let m4 ← dMul p34 x5
  let t12 ← dAdd t1 t2; let t123 ← dAdd t12 t3
  let m12 ← dAdd m1 m2; let m34 ← dAdd m3 m4; let mAll ← dAdd m12 m34
  let dNode ← dSub t123 mAll
  -- 3 shared opposite-pair sums for dx0..dx5
  let q1425 ← dAdd p14 p25
  let q0325 ← dAdd p03 p25
  let q0314 ← dAdd p03 p14
  -- 6 dx4_by_dih (only 6 muls total!)
  let d0a ← dMul x0 s1; let d0p ← dAdd d0a q1425; let d0n1 ← dAdd p12 p03; let d0n ← dAdd d0n1 p45; let dx0 ← dSub d0p d0n
  let d1a ← dMul x1 s2; let d1p ← dAdd d1a q0325; let d1n1 ← dAdd p02 p14; let d1n ← dAdd d1n1 p35; let dx1 ← dSub d1p d1n
  let d2a ← dMul x2 s3; let d2p ← dAdd d2a q0314; let d2n1 ← dAdd p01 p25; let d2n ← dAdd d2n1 p34; let dx2 ← dSub d2p d2n
  let d3a ← dMul x3 s1; let d3p ← dAdd d3a q1425; let d3n1 ← dAdd p24 p03; let d3n ← dAdd d3n1 p15; let dx3 ← dSub d3p d3n
  let d4a ← dMul x4 s2; let d4p ← dAdd d4a q0325; let d4n1 ← dAdd p05 p14; let d4n ← dAdd d4n1 p23; let dx4 ← dSub d4p d4n
  let d5a ← dMul x5 s3; let d5p ← dAdd d5a q0314; let d5n1 ← dAdd p04 p25; let d5n ← dAdd d5n1 p13; let dx5 ← dSub d5p d5n
  let dxByDih : Fin 6 → Nat := vec6 dx0 dx1 dx2 dx3 dx4 dx5
  let dxs : Fin 6 → Nat := vec6 dx3 dx4 dx5 dx0 dx1 dx2
  let P : PairProds := ⟨p01, p02, p03, p04, p05, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45⟩
  pure (dNode, dxByDih, dxs, P)

/-- `upsX(x_a, x_b, x_c) = 4 * p_{ab} - (x_a + x_b - x_c)^2` (1 `dSqr` + 1 const mul!). -/
def buildUpsFast (P : PairProds) (ia ib ic : Nat) : DagM Nat := do
  let xa := 6 + ia; let xb := 6 + ib; let xc := 6 + ic
  let sab ← dAdd xa xb
  let sabc ← dSub sab xc
  let sq ← dMul sabc sabc
  let p4 ← dMul idxC4 (P.get ia ib)
  dSub p4 sq

/-- Fast `H(x) = rhoX(x) - 8 * deltaX(x)` (62 nodes / 17 non-const muls vs 146 / 47). -/
def buildRad2Gt2FastM : DagM Nat := do
  let p14 ← dMul 6 9
  let p25 ← dMul 7 10
  let p36 ← dMul 8 11
  let a1 ← dMul p14 p25; let a2 ← dMul p14 p36; let a3 ← dMul p25 p36
  let s1 ← dAdd a1 a2; let s2 ← dAdd s1 a3; let pos ← dMul idxC2 s2
  let q1 ← dMul p14 p14; let q2 ← dMul p25 p25; let q3 ← dMul p36 p36
  let sq1 ← dAdd q1 q2; let sqAll ← dAdd sq1 q3
  let rho ← dSub pos sqAll
  let dNode ← buildDeltaOnly (vec6 6 7 8 9 10 11)
  let c8 ← dRat (mkQR 8 1)
  let d8 ← dMul c8 dNode
  dSub rho d8

def mkRad2Gt2FastAdapter : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag buildRad2Gt2FastM sqrts

/-- Hoisted `buildDiffC` reusing pre-emitted `cG`, `ch0`, `c4g`, `g0g`. -/
def buildDiffCFast (C : RestConsts) (cG ch0 c4g g0g : Nat) (lmMask : Fin 6 → Bool) (axis k : Fin 6) : DagM Nat := do
  if lmMask k && lmMask axis then
    let d ← dSub k.val axis.val
    dMul g0g d
  else if !lmMask k && !lmMask axis then
    let d ← dSub k.val axis.val
    dMul c4g d
  else if !lmMask k && lmMask axis then
    let d1 ← dSub k.val axis.val
    let t1 ← dMul C.gchi0 d1
    let ga ← dMul C.gchi1 axis.val
    let d2 ← dSub k.val ch0
    let t2 ← dMul ga d2
    let s ← dAdd t1 t2
    dMul cG s
  else
    let d1 ← dSub k.val axis.val
    let t1 ← dMul C.gchi0 d1
    let gk ← dMul C.gchi1 k.val
    let d2 ← dSub ch0 axis.val
    let t2 ← dMul gk d2
    let s ← dAdd t1 t2
    dMul cG s

/-- Fast Schläfli derivative reusing `buildDeltaAndDxsFast`, `buildUpsFast`, and hoisted constants. -/
def buildSchlafliFastM (axis : Fin 6) (w : Nat) (lmMask : Fin 6 → Bool) (sm : Nat) : DagM Nat := do
  let C ← buildRestConsts
  let (dNode, dxByDih, dxs, P) ← buildDeltaAndDxsFast (vec6 6 7 8 9 10 11)
  let cG ← dRat (mkQR 1 w)
  let cNegG ← dRat (mkQR (-1) w)
  let ch0 ← dRat (mkQR 63 25)
  let c4g ← dMul C.c4mm1_pi cG
  let g0g ← dMul C.gchi0 cG
  let ydx ← dMul axis.val (dxs axis)
  let cG12 ← dRat (mkQR 1 (12 * w))
  let mut acc ← dMul ydx cG12
  let mut faces : List ((Nat × Nat × Nat) × List Nat) := []
  for k in List.finRange 6 do
    if k != axis then
      let diffC ← buildDiffCFast C cG ch0 c4g g0g lmMask axis k
      match schlafliSlotInfo axis k with
      | none =>
          let dk ← dMul diffC k.val
          let t ← dMul dk idxC2
          acc ← dAdd acc t
      | some (face, dxEdge) =>
          let ndc ← dNeg diffC
          let ndck ← dMul ndc k.val
          let term ← dMul ndck (dxs dxEdge)
          if faces.any (fun p => p.1 == face) then
            faces := faces.map (fun p => if p.1 == face then (p.1, p.2 ++ [term]) else p)
          else
            faces := faces ++ [(face, [term])]
  for (face, terms) in faces do
    match terms with
    | [] => pure ()
    | t0 :: ts =>
        let mut sNum := t0
        for t in ts do
          sNum ← dAdd sNum t
        let (ia, ib, ic) := face
        let u ← buildUpsFast P ia ib ic
        let uInv ← dInv u
        let p1 ← dMul sNum uInv
        let p2 ← dMul p1 idxC2
        acc ← dAdd acc p2
  if lmMask axis then
    let sD ← dSqrt dNode
    let twoSD ← dMul idxC2 sD
    let dihA ← buildDihFromDx4 axis.val (dxByDih axis) twoSD sm C.pi2 C.pi4
    let sdDih ← dMul sD dihA
    let gc ← dMul C.gchi1 cNegG
    let t ← dMul sdDih gc
    acc ← dAdd acc t
  pure acc

def mkSchlafliFastAdapter (axis : Fin 6) (w : Nat) (lmMask : Fin 6 → Bool) :
    Nat → List QR → List (NNode 6) :=
  fun sm sqrts => if sm ≤ 1 then runDag (buildSchlafliFastM axis w lmMask sm) sqrts else []

end Kepler.Nli.Masters
