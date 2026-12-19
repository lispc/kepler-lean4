/-
Kepler.Nli.Engines.RestCompact.Analytic56Core — Zero-Mathlib Analytic `SJet56` Engine for `RestCompact`.

STRICT ZERO-MATHLIB MODULE: imports ONLY `RestCompact.Core` and `LpCompact.FlatCore`
(both pure `Init`, zero Mathlib).

Replaces 177-node generic `NNode 6` DAG interpretation (`mkRestDerivNodes` / `mkRestGamma4Nodes`
+ `sFuseNodes56B16K`) with exact closed-form `2^56` `SJet56` evaluation:
1. Analytic `dx_0..dx_5` and `Delta` sharing `(y_i, Y_i, x_i, X_i, 4*Y_i*Y_j)`.
2. Exact 3-var `invUps3` and branch-free face multipliers `mulAJ3_{015,024,123,345}`.
3. Branch-free 1-var (`mulAJ1_0..5`) and 2-var (`mulAJ2_ij`) multipliers.
4. Möbius-cancelled dihedral evaluation (`sm = 0, 1, 2`): 1 `inv` + 1 `mul` instead of 2+2!
5. Root conversion `ajToSJet` reuses `sSlackOk56`, `sCheckQuadCert56`, `sCheckDualChol56`,
   `sCheckMonoDir56`, `sCheckConcave56` untouched.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.RestCompact.Core
public import Kepler.Nli.Engines.LpCompact.FlatCore

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact (SBox56 SJet56 SHess6 SRow012 SRow3 SRow4 SRow5 SVec6 SI
  siAddK siSubK siNegK siDblK siMul56K siInvPos56K siPackQR56K
  siAtanValue56K siAtanFirst56K siCapTight56K siSqrtBr56K
  boxPinFace cbox_ext oxLit7S56 sEvalRoot56 sSlackOk56
  sCheckQuadCert56 sCheckDualChol56 sCheckMonoDir56 sCheckConcave56 mkSBox56)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-! ## 1. Flat Zero-`Option` Jet Structures (`FG`, `FH`, `AJ`, `J3`) -/

structure FG where
  g0 : SI
  g1 : SI
  g2 : SI
  g3 : SI
  g4 : SI
  g5 : SI

structure FH where
  h00 : SI
  h10 : SI
  h11 : SI
  h20 : SI
  h21 : SI
  h22 : SI
  h30 : SI
  h31 : SI
  h32 : SI
  h33 : SI
  h40 : SI
  h41 : SI
  h42 : SI
  h43 : SI
  h44 : SI
  h50 : SI
  h51 : SI
  h52 : SI
  h53 : SI
  h54 : SI
  h55 : SI

structure AJ where
  v : SI
  g : FG
  h : FH

structure J3 where
  v : SI
  ga : SI
  gb : SI
  gc : SI
  haa : SI
  hba : SI
  hbb : SI
  hca : SI
  hcb : SI
  hcc : SI

def fgZero : FG := ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩
def fhZero : FH := ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero,
                    .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

def fgGet (g : FG) (i : Fin 6) : SI :=
  match i.val with | 0 => g.g0 | 1 => g.g1 | 2 => g.g2 | 3 => g.g3 | 4 => g.g4 | _ => g.g5

def fhGet (h : FH) (i j : Fin 6) : SI :=
  match i.val, j.val with
  | 0, 0 => h.h00
  | 1, 0 | 0, 1 => h.h10 | 1, 1 => h.h11
  | 2, 0 | 0, 2 => h.h20 | 2, 1 | 1, 2 => h.h21 | 2, 2 => h.h22
  | 3, 0 | 0, 3 => h.h30 | 3, 1 | 1, 3 => h.h31 | 3, 2 | 2, 3 => h.h32 | 3, 3 => h.h33
  | 4, 0 | 0, 4 => h.h40 | 4, 1 | 1, 4 => h.h41 | 4, 2 | 2, 4 => h.h42 | 4, 3 | 3, 4 => h.h43 | 4, 4 => h.h44
  | 5, 0 | 0, 5 => h.h50 | 5, 1 | 1, 5 => h.h51 | 5, 2 | 2, 5 => h.h52 | 5, 3 | 3, 5 => h.h53 | 5, 4 | 4, 5 => h.h54 | _, _ => h.h55

/-- Convert flat `AJ` to `SJet56` at the root (exact zero-cost leaf reuse). -/
def ajToSJet (box : SBox56) (A : AJ) : SJet56 :=
  let g := A.g; let h := A.h
  .full A.v ⟨g.g0, g.g1, g.g2, g.g3, g.g4, g.g5⟩
    ⟨⟨h.h00, h.h10, h.h11, h.h20, h.h21, h.h22⟩,
     if box.a.a3 then some ⟨h.h30, h.h31, h.h32, h.h33⟩ else none,
     if box.a.a4 then some ⟨h.h40, h.h41, h.h42, h.h43, h.h44⟩ else none,
     if box.a.a5 then some ⟨h.h50, h.h51, h.h52, h.h53, h.h54, h.h55⟩ else none⟩

/-! ## 2. Exact Zero-Skipping Inflation & Core `AJ` Combinators -/

@[inline] def ziAbsA (a : SI) : Nat :=
  SI.casesOn a 0 (fun _ b => b) (fun a _ => a) (fun a b => Bool.casesOn (Nat.ble a b) a b)

@[inline] def ziInfA (v : SI) (r : Nat) : SI :=
  Bool.casesOn (Nat.beq r 0)
    (SI.casesOn v (.mix r r)
      (fun a b => Bool.casesOn (Nat.ble r a) (.mix (Nat.sub r a) (Nat.add b r)) (.pos (Nat.sub a r) (Nat.add b r)))
      (fun a b => Bool.casesOn (Nat.ble r b) (.mix (Nat.add a r) (Nat.sub r b)) (.neg (Nat.add a r) (Nat.sub b r)))
      (fun a b => .mix (Nat.add a r) (Nat.add b r)))
    v

@[inline] def ztMulA (a w : Nat) : Nat :=
  Bool.casesOn (Nat.beq a 0) (Nat.add (Nat.shiftRight (Nat.mul a w) 56) 1) 0

@[inline] def fgNeg (g : FG) : FG :=
  ⟨siNegK g.g0, siNegK g.g1, siNegK g.g2, siNegK g.g3, siNegK g.g4, siNegK g.g5⟩

@[inline] def fgDbl (g : FG) : FG :=
  ⟨siDblK g.g0, siDblK g.g1, siDblK g.g2, siDblK g.g3, siDblK g.g4, siDblK g.g5⟩

@[inline] def fhNeg (h : FH) : FH :=
  ⟨siNegK h.h00, siNegK h.h10, siNegK h.h11, siNegK h.h20, siNegK h.h21, siNegK h.h22,
   siNegK h.h30, siNegK h.h31, siNegK h.h32, siNegK h.h33,
   siNegK h.h40, siNegK h.h41, siNegK h.h42, siNegK h.h43, siNegK h.h44,
   siNegK h.h50, siNegK h.h51, siNegK h.h52, siNegK h.h53, siNegK h.h54, siNegK h.h55⟩

def aNeg (A : AJ) : AJ := ⟨siNegK A.v, fgNeg A.g, fhNeg A.h⟩

def aAdd (A B : AJ) : AJ :=
  let ag := A.g; let bg := B.g; let ah := A.h; let bh := B.h
  ⟨siAddK A.v B.v,
   ⟨siAddK ag.g0 bg.g0, siAddK ag.g1 bg.g1, siAddK ag.g2 bg.g2, siAddK ag.g3 bg.g3, siAddK ag.g4 bg.g4, siAddK ag.g5 bg.g5⟩,
   ⟨siAddK ah.h00 bh.h00, siAddK ah.h10 bh.h10, siAddK ah.h11 bh.h11, siAddK ah.h20 bh.h20, siAddK ah.h21 bh.h21, siAddK ah.h22 bh.h22,
    siAddK ah.h30 bh.h30, siAddK ah.h31 bh.h31, siAddK ah.h32 bh.h32, siAddK ah.h33 bh.h33,
    siAddK ah.h40 bh.h40, siAddK ah.h41 bh.h41, siAddK ah.h42 bh.h42, siAddK ah.h43 bh.h43, siAddK ah.h44 bh.h44,
    siAddK ah.h50 bh.h50, siAddK ah.h51 bh.h51, siAddK ah.h52 bh.h52, siAddK ah.h53 bh.h53, siAddK ah.h54 bh.h54, siAddK ah.h55 bh.h55⟩⟩

def aSub (A B : AJ) : AJ :=
  let ag := A.g; let bg := B.g; let ah := A.h; let bh := B.h
  ⟨siSubK A.v B.v,
   ⟨siSubK ag.g0 bg.g0, siSubK ag.g1 bg.g1, siSubK ag.g2 bg.g2, siSubK ag.g3 bg.g3, siSubK ag.g4 bg.g4, siSubK ag.g5 bg.g5⟩,
   ⟨siSubK ah.h00 bh.h00, siSubK ah.h10 bh.h10, siSubK ah.h11 bh.h11, siSubK ah.h20 bh.h20, siSubK ah.h21 bh.h21, siSubK ah.h22 bh.h22,
    siSubK ah.h30 bh.h30, siSubK ah.h31 bh.h31, siSubK ah.h32 bh.h32, siSubK ah.h33 bh.h33,
    siSubK ah.h40 bh.h40, siSubK ah.h41 bh.h41, siSubK ah.h42 bh.h42, siSubK ah.h43 bh.h43, siSubK ah.h44 bh.h44,
    siSubK ah.h50 bh.h50, siSubK ah.h51 bh.h51, siSubK ah.h52 bh.h52, siSubK ah.h53 bh.h53, siSubK ah.h54 bh.h54, siSubK ah.h55 bh.h55⟩⟩

def aMulK (A : AJ) (k : SI) : AJ :=
  let ag := A.g; let ah := A.h
  ⟨siMul56K A.v k,
   ⟨siMul56K ag.g0 k, siMul56K ag.g1 k, siMul56K ag.g2 k, siMul56K ag.g3 k, siMul56K ag.g4 k, siMul56K ag.g5 k⟩,
   ⟨siMul56K ah.h00 k, siMul56K ah.h10 k, siMul56K ah.h11 k, siMul56K ah.h20 k, siMul56K ah.h21 k, siMul56K ah.h22 k,
    siMul56K ah.h30 k, siMul56K ah.h31 k, siMul56K ah.h32 k, siMul56K ah.h33 k,
    siMul56K ah.h40 k, siMul56K ah.h41 k, siMul56K ah.h42 k, siMul56K ah.h43 k, siMul56K ah.h44 k,
    siMul56K ah.h50 k, siMul56K ah.h51 k, siMul56K ah.h52 k, siMul56K ah.h53 k, siMul56K ah.h54 k, siMul56K ah.h55 k⟩⟩

@[inline] def aDbl (A : AJ) : AJ :=
  let ag := A.g; let ah := A.h
  ⟨siDblK A.v, fgDbl ag,
   ⟨siDblK ah.h00, siDblK ah.h10, siDblK ah.h11, siDblK ah.h20, siDblK ah.h21, siDblK ah.h22,
    siDblK ah.h30, siDblK ah.h31, siDblK ah.h32, siDblK ah.h33,
    siDblK ah.h40, siDblK ah.h41, siDblK ah.h42, siDblK ah.h43, siDblK ah.h44,
    siDblK ah.h50, siDblK ah.h51, siDblK ah.h52, siDblK ah.h53, siDblK ah.h54, siDblK ah.h55⟩⟩

def aCalcVBPB (box : SBox56) (A : AJ) : SI × FG :=
  let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
  let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
  let h := A.h; let g := A.g
  let a00 := ziAbsA h.h00; let a10 := ziAbsA h.h10; let a11 := ziAbsA h.h11
  let a20 := ziAbsA h.h20; let a21 := ziAbsA h.h21; let a22 := ziAbsA h.h22
  let a30 := ziAbsA h.h30; let a31 := ziAbsA h.h31; let a32 := ziAbsA h.h32; let a33 := ziAbsA h.h33
  let a40 := ziAbsA h.h40; let a41 := ziAbsA h.h41; let a42 := ziAbsA h.h42; let a43 := ziAbsA h.h43; let a44 := ziAbsA h.h44
  let a50 := ziAbsA h.h50; let a51 := ziAbsA h.h51; let a52 := ziAbsA h.h52; let a53 := ziAbsA h.h53; let a54 := ziAbsA h.h54; let a55 := ziAbsA h.h55
  let r0 := Nat.add (Nat.add (Nat.add (ztMulA a00 w0) (ztMulA a10 w1)) (Nat.add (ztMulA a20 w2) (ztMulA a30 w3))) (Nat.add (ztMulA a40 w4) (ztMulA a50 w5))
  let r1 := Nat.add (Nat.add (Nat.add (ztMulA a10 w0) (ztMulA a11 w1)) (Nat.add (ztMulA a21 w2) (ztMulA a31 w3))) (Nat.add (ztMulA a41 w4) (ztMulA a51 w5))
  let r2 := Nat.add (Nat.add (Nat.add (ztMulA a20 w0) (ztMulA a21 w1)) (Nat.add (ztMulA a22 w2) (ztMulA a32 w3))) (Nat.add (ztMulA a42 w4) (ztMulA a52 w5))
  let r3 := Nat.add (Nat.add (Nat.add (ztMulA a30 w0) (ztMulA a31 w1)) (Nat.add (ztMulA a32 w2) (ztMulA a33 w3))) (Nat.add (ztMulA a43 w4) (ztMulA a53 w5))
  let r4 := Nat.add (Nat.add (Nat.add (ztMulA a40 w0) (ztMulA a41 w1)) (Nat.add (ztMulA a42 w2) (ztMulA a43 w3))) (Nat.add (ztMulA a44 w4) (ztMulA a54 w5))
  let r5 := Nat.add (Nat.add (Nat.add (ztMulA a50 w0) (ztMulA a51 w1)) (Nat.add (ztMulA a52 w2) (ztMulA a53 w3))) (Nat.add (ztMulA a54 w4) (ztMulA a55 w5))
  let gl := Nat.add (Nat.add (Nat.add (ztMulA (ziAbsA g.g0) w0) (ztMulA (ziAbsA g.g1) w1)) (Nat.add (ztMulA (ziAbsA g.g2) w2) (ztMulA (ziAbsA g.g3) w3))) (Nat.add (ztMulA (ziAbsA g.g4) w4) (ztMulA (ziAbsA g.g5) w5))
  let q := Nat.add (Nat.add (Nat.add (ztMulA r0 w0) (ztMulA r1 w1)) (Nat.add (ztMulA r2 w2) (ztMulA r3 w3))) (Nat.add (ztMulA r4 w4) (ztMulA r5 w5))
  (ziInfA A.v (Nat.add gl (Nat.shiftRight (Nat.add q 1) 1)),
   ⟨ziInfA g.g0 r0, ziInfA g.g1 r1, ziInfA g.g2 r2, ziInfA g.g3 r3, ziInfA g.g4 r4, ziInfA g.g5 r5⟩)

@[inline] def meFA (VA VB ae be pai paj pbi pbj : SI) : SI :=
  siAddK (siAddK (siMul56K be VA) (siMul56K pbi paj)) (siAddK (siMul56K ae VB) (siMul56K pai pbj))

def aMulWith (A B : AJ) (VA : SI) (PA : FG) (VB : SI) (PB : FG) : AJ :=
  let av := A.v; let bv := B.v; let ag := A.g; let bg := B.g; let ah := A.h; let bh := B.h
  ⟨siMul56K av bv,
   ⟨siAddK (siMul56K bg.g0 av) (siMul56K ag.g0 bv), siAddK (siMul56K bg.g1 av) (siMul56K ag.g1 bv),
    siAddK (siMul56K bg.g2 av) (siMul56K ag.g2 bv), siAddK (siMul56K bg.g3 av) (siMul56K ag.g3 bv),
    siAddK (siMul56K bg.g4 av) (siMul56K ag.g4 bv), siAddK (siMul56K bg.g5 av) (siMul56K ag.g5 bv)⟩,
   ⟨meFA VA VB ah.h00 bh.h00 PA.g0 PA.g0 PB.g0 PB.g0, meFA VA VB ah.h10 bh.h10 PA.g1 PA.g0 PB.g1 PB.g0, meFA VA VB ah.h11 bh.h11 PA.g1 PA.g1 PB.g1 PB.g1,
    meFA VA VB ah.h20 bh.h20 PA.g2 PA.g0 PB.g2 PB.g0, meFA VA VB ah.h21 bh.h21 PA.g2 PA.g1 PB.g2 PB.g1, meFA VA VB ah.h22 bh.h22 PA.g2 PA.g2 PB.g2 PB.g2,
    meFA VA VB ah.h30 bh.h30 PA.g3 PA.g0 PB.g3 PB.g0, meFA VA VB ah.h31 bh.h31 PA.g3 PA.g1 PB.g3 PB.g1, meFA VA VB ah.h32 bh.h32 PA.g3 PA.g2 PB.g3 PB.g2, meFA VA VB ah.h33 bh.h33 PA.g3 PA.g3 PB.g3 PB.g3,
    meFA VA VB ah.h40 bh.h40 PA.g4 PA.g0 PB.g4 PB.g0, meFA VA VB ah.h41 bh.h41 PA.g4 PA.g1 PB.g4 PB.g1, meFA VA VB ah.h42 bh.h42 PA.g4 PA.g2 PB.g4 PB.g2, meFA VA VB ah.h43 bh.h43 PA.g4 PA.g3 PB.g4 PB.g3, meFA VA VB ah.h44 bh.h44 PA.g4 PA.g4 PB.g4 PB.g4,
    meFA VA VB ah.h50 bh.h50 PA.g5 PA.g0 PB.g5 PB.g0, meFA VA VB ah.h51 bh.h51 PA.g5 PA.g1 PB.g5 PB.g1, meFA VA VB ah.h52 bh.h52 PA.g5 PA.g2 PB.g5 PB.g2, meFA VA VB ah.h53 bh.h53 PA.g5 PA.g3 PB.g5 PB.g3, meFA VA VB ah.h54 bh.h54 PA.g5 PA.g4 PB.g5 PB.g4, meFA VA VB ah.h55 bh.h55 PA.g5 PA.g5 PB.g5 PB.g5⟩⟩

def aUnary (A : AJ) (PA : FG) (uV uFv uFb uSb : SI) : AJ :=
  let g := A.g; let h := A.h
  let s0 := siMul56K PA.g0 uSb; let s1 := siMul56K PA.g1 uSb; let s2 := siMul56K PA.g2 uSb
  let s3 := siMul56K PA.g3 uSb; let s4 := siMul56K PA.g4 uSb; let s5 := siMul56K PA.g5 uSb
  ⟨uV,
   ⟨siMul56K g.g0 uFv, siMul56K g.g1 uFv, siMul56K g.g2 uFv, siMul56K g.g3 uFv, siMul56K g.g4 uFv, siMul56K g.g5 uFv⟩,
   ⟨siAddK (siMul56K s0 PA.g0) (siMul56K h.h00 uFb), siAddK (siMul56K s0 PA.g1) (siMul56K h.h10 uFb), siAddK (siMul56K s1 PA.g1) (siMul56K h.h11 uFb),
    siAddK (siMul56K s0 PA.g2) (siMul56K h.h20 uFb), siAddK (siMul56K s1 PA.g2) (siMul56K h.h21 uFb), siAddK (siMul56K s2 PA.g2) (siMul56K h.h22 uFb),
    siAddK (siMul56K s0 PA.g3) (siMul56K h.h30 uFb), siAddK (siMul56K s1 PA.g3) (siMul56K h.h31 uFb), siAddK (siMul56K s2 PA.g3) (siMul56K h.h32 uFb), siAddK (siMul56K s3 PA.g3) (siMul56K h.h33 uFb),
    siAddK (siMul56K s0 PA.g4) (siMul56K h.h40 uFb), siAddK (siMul56K s1 PA.g4) (siMul56K h.h41 uFb), siAddK (siMul56K s2 PA.g4) (siMul56K h.h42 uFb), siAddK (siMul56K s3 PA.g4) (siMul56K h.h43 uFb), siAddK (siMul56K s4 PA.g4) (siMul56K h.h44 uFb),
    siAddK (siMul56K s0 PA.g5) (siMul56K h.h50 uFb), siAddK (siMul56K s1 PA.g5) (siMul56K h.h51 uFb), siAddK (siMul56K s2 PA.g5) (siMul56K h.h52 uFb), siAddK (siMul56K s3 PA.g5) (siMul56K h.h53 uFb), siAddK (siMul56K s4 PA.g5) (siMul56K h.h54 uFb), siAddK (siMul56K s5 PA.g5) (siMul56K h.h55 uFb)⟩⟩

def aInvPos (box : SBox56) (A : AJ) : Option AJ :=
  let (VB, PA) := aCalcVBPB box A
  Option.casesOn (siInvPos56K A.v) none fun iv =>
  Option.casesOn (siInvPos56K VB) none fun ib =>
  let ib2 := siMul56K ib ib
  some (aUnary A PA iv (siNegK (siMul56K iv iv)) (siNegK ib2) (siDblK (siMul56K ib2 ib)))

def aSqrt (box : SBox56) (p0 p1 p2 p3 : QR) (A : AJ) : Option AJ :=
  let (VB, PA) := aCalcVBPB box A
  Option.casesOn (siSqrtBr56K A.v p0 p1) none fun uV =>
  Option.casesOn (siSqrtBr56K VB p2 p3) none fun uB =>
  Option.casesOn (siInvPos56K (siDblK uV)) none fun uFv =>
  Option.casesOn (siInvPos56K (siDblK uB)) none fun uFb =>
  Option.casesOn (siInvPos56K (siDblK VB)) none fun i2VB =>
  some (aUnary A PA uV uFv uFb (siNegK (siMul56K uFb i2VB)))

def aAtan (box : SBox56) (A : AJ) : AJ :=
  let (VB, PA) := aCalcVBPB box A
  aUnary A PA (siAtanValue56K A.v) (siAtanFirst56K A.v) (siAtanFirst56K VB) (siCapTight56K VB)

/-! ## 3. Exact 3-Var `invUps3` & Branch-Free `mulAJ3` / `mulAJ2` / `mulAJ1` -/

def invUps3 (wa wb wc : Nat) (ya yb yc Ya Yb Yc xa xb xc Xa Xb Xc : SI) :
    Option (J3 × SI × SI × SI × SI) :=
  let v := siSubK (siDblK (siDblK (siMul56K xa xb))) (let s := siSubK (siAddK xa xb) xc; siMul56K s s)
  let ga := siDblK (siDblK (siMul56K ya (siSubK (siAddK xb xc) xa)))
  let gb := siDblK (siDblK (siMul56K yb (siSubK (siAddK xa xc) xb)))
  let gc := siDblK (siDblK (siMul56K yc (siSubK (siAddK xa xb) xc)))
  let haa := siDblK (siDblK (siSubK (siAddK Xb Xc) (siAddK (siDblK Xa) Xa)))
  let hbb := siDblK (siDblK (siSubK (siAddK Xa Xc) (siAddK (siDblK Xb) Xb)))
  let hcc := siDblK (siDblK (siSubK (siAddK Xa Xb) (siAddK (siDblK Xc) Xc)))
  let hab := siDblK (siDblK (siDblK (siMul56K Ya Yb)))
  let hac := siDblK (siDblK (siDblK (siMul56K Ya Yc)))
  let hbc := siDblK (siDblK (siDblK (siMul56K Yb Yc)))
  let ra := Nat.add (Nat.add (ztMulA (ziAbsA haa) wa) (ztMulA (ziAbsA hab) wb)) (ztMulA (ziAbsA hac) wc)
  let rb := Nat.add (Nat.add (ztMulA (ziAbsA hab) wa) (ztMulA (ziAbsA hbb) wb)) (ztMulA (ziAbsA hbc) wc)
  let rc := Nat.add (Nat.add (ztMulA (ziAbsA hac) wa) (ztMulA (ziAbsA hbc) wb)) (ztMulA (ziAbsA hcc) wc)
  let pa := ziInfA ga ra; let pb := ziInfA gb rb; let pc := ziInfA gc rc
  let gl := Nat.add (Nat.add (ztMulA (ziAbsA ga) wa) (ztMulA (ziAbsA gb) wb)) (ztMulA (ziAbsA gc) wc)
  let q := Nat.add (Nat.add (ztMulA ra wa) (ztMulA rb wb)) (ztMulA rc wc)
  let vb := ziInfA v (Nat.add gl (Nat.shiftRight (Nat.add q 1) 1))
  Option.casesOn (siInvPos56K v) none fun iv =>
  Option.casesOn (siInvPos56K vb) none fun ib =>
  let ib2 := siMul56K ib ib
  let uFv := siNegK (siMul56K iv iv)
  let uFb := siNegK ib2
  let uSb := siDblK (siMul56K ib2 ib)
  let sa := siMul56K pa uSb; let sb := siMul56K pb uSb; let sc := siMul56K pc uSb
  let j : J3 :=
    ⟨iv, siMul56K ga uFv, siMul56K gb uFv, siMul56K gc uFv,
     siAddK (siMul56K sa pa) (siMul56K haa uFb),
     siAddK (siMul56K sa pb) (siMul56K hab uFb),
     siAddK (siMul56K sb pb) (siMul56K hbb uFb),
     siAddK (siMul56K sa pc) (siMul56K hac uFb),
     siAddK (siMul56K sb pc) (siMul56K hbc uFb),
     siAddK (siMul56K sc pc) (siMul56K hcc uFb)⟩
  let ria := Nat.add (Nat.add (ztMulA (ziAbsA j.haa) wa) (ztMulA (ziAbsA j.hba) wb)) (ztMulA (ziAbsA j.hca) wc)
  let rib := Nat.add (Nat.add (ztMulA (ziAbsA j.hba) wa) (ztMulA (ziAbsA j.hbb) wb)) (ztMulA (ziAbsA j.hcb) wc)
  let ric := Nat.add (Nat.add (ztMulA (ziAbsA j.hca) wa) (ztMulA (ziAbsA j.hcb) wb)) (ztMulA (ziAbsA j.hcc) wc)
  let gl2 := Nat.add (Nat.add (ztMulA (ziAbsA j.ga) wa) (ztMulA (ziAbsA j.gb) wb)) (ztMulA (ziAbsA j.gc) wc)
  let q2 := Nat.add (Nat.add (ztMulA ria wa) (ztMulA rib wb)) (ztMulA ric wc)
  some (j, ziInfA iv (Nat.add gl2 (Nat.shiftRight (Nat.add q2 1) 1)),
        ziInfA j.ga ria, ziInfA j.gb rib, ziInfA j.gc ric)

def mulAJ3_015 (A : AJ) (VA : SI) (PA : FG) (B : J3) (VB : SI) (pa pb pc : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h; let bv := B.v
  ⟨siMul56K av bv,
   ⟨siAddK (siMul56K B.ga av) (siMul56K ag.g0 bv), siAddK (siMul56K B.gb av) (siMul56K ag.g1 bv), siMul56K ag.g2 bv, siMul56K ag.g3 bv, siMul56K ag.g4 bv, siAddK (siMul56K B.gc av) (siMul56K ag.g5 bv)⟩,
   ⟨siAddK (siAddK (siMul56K ah.h00 VB) (siMul56K B.haa VA)) (siDblK (siMul56K pa PA.g0)),
    siAddK (siAddK (siMul56K ah.h10 VB) (siMul56K B.hba VA)) (siAddK (siMul56K pb PA.g0) (siMul56K PA.g1 pa)),
    siAddK (siAddK (siMul56K ah.h11 VB) (siMul56K B.hbb VA)) (siDblK (siMul56K pb PA.g1)),
    siAddK (siMul56K ah.h20 VB) (siMul56K PA.g2 pa),
    siAddK (siMul56K ah.h21 VB) (siMul56K PA.g2 pb),
    siMul56K ah.h22 VB,
    siAddK (siMul56K ah.h30 VB) (siMul56K PA.g3 pa),
    siAddK (siMul56K ah.h31 VB) (siMul56K PA.g3 pb),
    siMul56K ah.h32 VB,
    siMul56K ah.h33 VB,
    siAddK (siMul56K ah.h40 VB) (siMul56K PA.g4 pa),
    siAddK (siMul56K ah.h41 VB) (siMul56K PA.g4 pb),
    siMul56K ah.h42 VB,
    siMul56K ah.h43 VB,
    siMul56K ah.h44 VB,
    siAddK (siAddK (siMul56K ah.h50 VB) (siMul56K B.hca VA)) (siAddK (siMul56K pc PA.g0) (siMul56K PA.g5 pa)),
    siAddK (siAddK (siMul56K ah.h51 VB) (siMul56K B.hcb VA)) (siAddK (siMul56K pc PA.g1) (siMul56K PA.g5 pb)),
    siAddK (siMul56K ah.h52 VB) (siMul56K pc PA.g2),
    siAddK (siMul56K ah.h53 VB) (siMul56K pc PA.g3),
    siAddK (siMul56K ah.h54 VB) (siMul56K pc PA.g4),
    siAddK (siAddK (siMul56K ah.h55 VB) (siMul56K B.hcc VA)) (siDblK (siMul56K pc PA.g5))⟩⟩

def mulAJ3_024 (A : AJ) (VA : SI) (PA : FG) (B : J3) (VB : SI) (pa pb pc : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h; let bv := B.v
  ⟨siMul56K av bv,
   ⟨siAddK (siMul56K B.ga av) (siMul56K ag.g0 bv), siMul56K ag.g1 bv, siAddK (siMul56K B.gb av) (siMul56K ag.g2 bv), siMul56K ag.g3 bv, siAddK (siMul56K B.gc av) (siMul56K ag.g4 bv), siMul56K ag.g5 bv⟩,
   ⟨siAddK (siAddK (siMul56K ah.h00 VB) (siMul56K B.haa VA)) (siDblK (siMul56K pa PA.g0)),
    siAddK (siMul56K ah.h10 VB) (siMul56K PA.g1 pa),
    siMul56K ah.h11 VB,
    siAddK (siAddK (siMul56K ah.h20 VB) (siMul56K B.hba VA)) (siAddK (siMul56K pb PA.g0) (siMul56K PA.g2 pa)),
    siAddK (siMul56K ah.h21 VB) (siMul56K pb PA.g1),
    siAddK (siAddK (siMul56K ah.h22 VB) (siMul56K B.hbb VA)) (siDblK (siMul56K pb PA.g2)),
    siAddK (siMul56K ah.h30 VB) (siMul56K PA.g3 pa),
    siMul56K ah.h31 VB,
    siAddK (siMul56K ah.h32 VB) (siMul56K PA.g3 pb),
    siMul56K ah.h33 VB,
    siAddK (siAddK (siMul56K ah.h40 VB) (siMul56K B.hca VA)) (siAddK (siMul56K pc PA.g0) (siMul56K PA.g4 pa)),
    siAddK (siMul56K ah.h41 VB) (siMul56K pc PA.g1),
    siAddK (siAddK (siMul56K ah.h42 VB) (siMul56K B.hcb VA)) (siAddK (siMul56K pc PA.g2) (siMul56K PA.g4 pb)),
    siAddK (siMul56K ah.h43 VB) (siMul56K pc PA.g3),
    siAddK (siAddK (siMul56K ah.h44 VB) (siMul56K B.hcc VA)) (siDblK (siMul56K pc PA.g4)),
    siAddK (siMul56K ah.h50 VB) (siMul56K PA.g5 pa),
    siMul56K ah.h51 VB,
    siAddK (siMul56K ah.h52 VB) (siMul56K PA.g5 pb),
    siMul56K ah.h53 VB,
    siAddK (siMul56K ah.h54 VB) (siMul56K PA.g5 pc),
    siMul56K ah.h55 VB⟩⟩

def mulAJ3_123 (A : AJ) (VA : SI) (PA : FG) (B : J3) (VB : SI) (pa pb pc : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h; let bv := B.v
  ⟨siMul56K av bv,
   ⟨siMul56K ag.g0 bv, siAddK (siMul56K B.ga av) (siMul56K ag.g1 bv), siAddK (siMul56K B.gb av) (siMul56K ag.g2 bv), siAddK (siMul56K B.gc av) (siMul56K ag.g3 bv), siMul56K ag.g4 bv, siMul56K ag.g5 bv⟩,
   ⟨siMul56K ah.h00 VB,
    siAddK (siMul56K ah.h10 VB) (siMul56K pa PA.g0),
    siAddK (siAddK (siMul56K ah.h11 VB) (siMul56K B.haa VA)) (siDblK (siMul56K pa PA.g1)),
    siAddK (siMul56K ah.h20 VB) (siMul56K pb PA.g0),
    siAddK (siAddK (siMul56K ah.h21 VB) (siMul56K B.hba VA)) (siAddK (siMul56K pb PA.g1) (siMul56K PA.g2 pa)),
    siAddK (siAddK (siMul56K ah.h22 VB) (siMul56K B.hbb VA)) (siDblK (siMul56K pb PA.g2)),
    siAddK (siMul56K ah.h30 VB) (siMul56K pc PA.g0),
    siAddK (siAddK (siMul56K ah.h31 VB) (siMul56K B.hca VA)) (siAddK (siMul56K pc PA.g1) (siMul56K PA.g3 pa)),
    siAddK (siAddK (siMul56K ah.h32 VB) (siMul56K B.hcb VA)) (siAddK (siMul56K pc PA.g2) (siMul56K PA.g3 pb)),
    siAddK (siAddK (siMul56K ah.h33 VB) (siMul56K B.hcc VA)) (siDblK (siMul56K pc PA.g3)),
    siMul56K ah.h40 VB,
    siAddK (siMul56K ah.h41 VB) (siMul56K PA.g4 pa),
    siAddK (siMul56K ah.h42 VB) (siMul56K PA.g4 pb),
    siAddK (siMul56K ah.h43 VB) (siMul56K PA.g4 pc),
    siMul56K ah.h44 VB,
    siMul56K ah.h50 VB,
    siAddK (siMul56K ah.h51 VB) (siMul56K PA.g5 pa),
    siAddK (siMul56K ah.h52 VB) (siMul56K PA.g5 pb),
    siAddK (siMul56K ah.h53 VB) (siMul56K PA.g5 pc),
    siMul56K ah.h54 VB,
    siMul56K ah.h55 VB⟩⟩

def mulAJ3_345 (A : AJ) (VA : SI) (PA : FG) (B : J3) (VB : SI) (pa pb pc : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h; let bv := B.v
  ⟨siMul56K av bv,
   ⟨siMul56K ag.g0 bv, siMul56K ag.g1 bv, siMul56K ag.g2 bv, siAddK (siMul56K B.ga av) (siMul56K ag.g3 bv), siAddK (siMul56K B.gb av) (siMul56K ag.g4 bv), siAddK (siMul56K B.gc av) (siMul56K ag.g5 bv)⟩,
   ⟨siMul56K ah.h00 VB,
    siMul56K ah.h10 VB,
    siMul56K ah.h11 VB,
    siMul56K ah.h20 VB,
    siMul56K ah.h21 VB,
    siMul56K ah.h22 VB,
    siAddK (siMul56K ah.h30 VB) (siMul56K pa PA.g0),
    siAddK (siMul56K ah.h31 VB) (siMul56K pa PA.g1),
    siAddK (siMul56K ah.h32 VB) (siMul56K pa PA.g2),
    siAddK (siAddK (siMul56K ah.h33 VB) (siMul56K B.haa VA)) (siDblK (siMul56K pa PA.g3)),
    siAddK (siMul56K ah.h40 VB) (siMul56K pb PA.g0),
    siAddK (siMul56K ah.h41 VB) (siMul56K pb PA.g1),
    siAddK (siMul56K ah.h42 VB) (siMul56K pb PA.g2),
    siAddK (siAddK (siMul56K ah.h43 VB) (siMul56K B.hba VA)) (siAddK (siMul56K pb PA.g3) (siMul56K PA.g4 pa)),
    siAddK (siAddK (siMul56K ah.h44 VB) (siMul56K B.hbb VA)) (siDblK (siMul56K pb PA.g4)),
    siAddK (siMul56K ah.h50 VB) (siMul56K pc PA.g0),
    siAddK (siMul56K ah.h51 VB) (siMul56K pc PA.g1),
    siAddK (siMul56K ah.h52 VB) (siMul56K pc PA.g2),
    siAddK (siAddK (siMul56K ah.h53 VB) (siMul56K B.hca VA)) (siAddK (siMul56K pc PA.g3) (siMul56K PA.g5 pa)),
    siAddK (siAddK (siMul56K ah.h54 VB) (siMul56K B.hcb VA)) (siAddK (siMul56K pc PA.g4) (siMul56K PA.g5 pb)),
    siAddK (siAddK (siMul56K ah.h55 VB) (siMul56K B.hcc VA)) (siDblK (siMul56K pc PA.g5))⟩⟩

def mulAJ2_01 (A : AJ) (VA : SI) (PA : FG) (bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siAddK (siMul56K bga av) (siMul56K ag.g0 bv), siAddK (siMul56K bgb av) (siMul56K ag.g1 bv), siMul56K ag.g2 bv, siMul56K ag.g3 bv, siMul56K ag.g4 bv, siMul56K ag.g5 bv⟩,
   ⟨siAddK (siAddK (siMul56K ah.h00 bvb) (siMul56K bhaa VA)) (siDblK (siMul56K bpa PA.g0)), siAddK (siAddK (siMul56K ah.h10 bvb) (siMul56K bhba VA)) (siAddK (siMul56K bpb PA.g0) (siMul56K PA.g1 bpa)), siAddK (siAddK (siMul56K ah.h11 bvb) (siMul56K bhbb VA)) (siDblK (siMul56K bpb PA.g1)), siAddK (siMul56K ah.h20 bvb) (siMul56K PA.g2 bpa), siAddK (siMul56K ah.h21 bvb) (siMul56K PA.g2 bpb), siMul56K ah.h22 bvb, siAddK (siMul56K ah.h30 bvb) (siMul56K PA.g3 bpa), siAddK (siMul56K ah.h31 bvb) (siMul56K PA.g3 bpb), siMul56K ah.h32 bvb, siMul56K ah.h33 bvb,
    siAddK (siMul56K ah.h40 bvb) (siMul56K PA.g4 bpa), siAddK (siMul56K ah.h41 bvb) (siMul56K PA.g4 bpb), siMul56K ah.h42 bvb, siMul56K ah.h43 bvb, siMul56K ah.h44 bvb, siAddK (siMul56K ah.h50 bvb) (siMul56K PA.g5 bpa), siAddK (siMul56K ah.h51 bvb) (siMul56K PA.g5 bpb), siMul56K ah.h52 bvb, siMul56K ah.h53 bvb, siMul56K ah.h54 bvb, siMul56K ah.h55 bvb⟩⟩

def mulAJ2_02 (A : AJ) (VA : SI) (PA : FG) (bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siAddK (siMul56K bga av) (siMul56K ag.g0 bv), siMul56K ag.g1 bv, siAddK (siMul56K bgb av) (siMul56K ag.g2 bv), siMul56K ag.g3 bv, siMul56K ag.g4 bv, siMul56K ag.g5 bv⟩,
   ⟨siAddK (siAddK (siMul56K ah.h00 bvb) (siMul56K bhaa VA)) (siDblK (siMul56K bpa PA.g0)), siAddK (siMul56K ah.h10 bvb) (siMul56K PA.g1 bpa), siMul56K ah.h11 bvb, siAddK (siAddK (siMul56K ah.h20 bvb) (siMul56K bhba VA)) (siAddK (siMul56K bpb PA.g0) (siMul56K PA.g2 bpa)), siAddK (siMul56K ah.h21 bvb) (siMul56K bpb PA.g1), siAddK (siAddK (siMul56K ah.h22 bvb) (siMul56K bhbb VA)) (siDblK (siMul56K bpb PA.g2)), siAddK (siMul56K ah.h30 bvb) (siMul56K PA.g3 bpa), siMul56K ah.h31 bvb, siAddK (siMul56K ah.h32 bvb) (siMul56K PA.g3 bpb), siMul56K ah.h33 bvb,
    siAddK (siMul56K ah.h40 bvb) (siMul56K PA.g4 bpa), siMul56K ah.h41 bvb, siAddK (siMul56K ah.h42 bvb) (siMul56K PA.g4 bpb), siMul56K ah.h43 bvb, siMul56K ah.h44 bvb, siAddK (siMul56K ah.h50 bvb) (siMul56K PA.g5 bpa), siMul56K ah.h51 bvb, siAddK (siMul56K ah.h52 bvb) (siMul56K PA.g5 bpb), siMul56K ah.h53 bvb, siMul56K ah.h54 bvb, siMul56K ah.h55 bvb⟩⟩

def mulAJ2_04 (A : AJ) (VA : SI) (PA : FG) (bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siAddK (siMul56K bga av) (siMul56K ag.g0 bv), siMul56K ag.g1 bv, siMul56K ag.g2 bv, siMul56K ag.g3 bv, siAddK (siMul56K bgb av) (siMul56K ag.g4 bv), siMul56K ag.g5 bv⟩,
   ⟨siAddK (siAddK (siMul56K ah.h00 bvb) (siMul56K bhaa VA)) (siDblK (siMul56K bpa PA.g0)), siAddK (siMul56K ah.h10 bvb) (siMul56K PA.g1 bpa), siMul56K ah.h11 bvb, siAddK (siMul56K ah.h20 bvb) (siMul56K PA.g2 bpa), siMul56K ah.h21 bvb, siMul56K ah.h22 bvb, siAddK (siMul56K ah.h30 bvb) (siMul56K PA.g3 bpa), siMul56K ah.h31 bvb, siMul56K ah.h32 bvb, siMul56K ah.h33 bvb,
    siAddK (siAddK (siMul56K ah.h40 bvb) (siMul56K bhba VA)) (siAddK (siMul56K bpb PA.g0) (siMul56K PA.g4 bpa)), siAddK (siMul56K ah.h41 bvb) (siMul56K bpb PA.g1), siAddK (siMul56K ah.h42 bvb) (siMul56K bpb PA.g2), siAddK (siMul56K ah.h43 bvb) (siMul56K bpb PA.g3), siAddK (siAddK (siMul56K ah.h44 bvb) (siMul56K bhbb VA)) (siDblK (siMul56K bpb PA.g4)), siAddK (siMul56K ah.h50 bvb) (siMul56K PA.g5 bpa), siMul56K ah.h51 bvb, siMul56K ah.h52 bvb, siMul56K ah.h53 bvb, siAddK (siMul56K ah.h54 bvb) (siMul56K PA.g5 bpb), siMul56K ah.h55 bvb⟩⟩

def mulAJ2_05 (A : AJ) (VA : SI) (PA : FG) (bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siAddK (siMul56K bga av) (siMul56K ag.g0 bv), siMul56K ag.g1 bv, siMul56K ag.g2 bv, siMul56K ag.g3 bv, siMul56K ag.g4 bv, siAddK (siMul56K bgb av) (siMul56K ag.g5 bv)⟩,
   ⟨siAddK (siAddK (siMul56K ah.h00 bvb) (siMul56K bhaa VA)) (siDblK (siMul56K bpa PA.g0)), siAddK (siMul56K ah.h10 bvb) (siMul56K PA.g1 bpa), siMul56K ah.h11 bvb, siAddK (siMul56K ah.h20 bvb) (siMul56K PA.g2 bpa), siMul56K ah.h21 bvb, siMul56K ah.h22 bvb, siAddK (siMul56K ah.h30 bvb) (siMul56K PA.g3 bpa), siMul56K ah.h31 bvb, siMul56K ah.h32 bvb, siMul56K ah.h33 bvb,
    siAddK (siMul56K ah.h40 bvb) (siMul56K PA.g4 bpa), siMul56K ah.h41 bvb, siMul56K ah.h42 bvb, siMul56K ah.h43 bvb, siMul56K ah.h44 bvb, siAddK (siAddK (siMul56K ah.h50 bvb) (siMul56K bhba VA)) (siAddK (siMul56K bpb PA.g0) (siMul56K PA.g5 bpa)), siAddK (siMul56K ah.h51 bvb) (siMul56K bpb PA.g1), siAddK (siMul56K ah.h52 bvb) (siMul56K bpb PA.g2), siAddK (siMul56K ah.h53 bvb) (siMul56K bpb PA.g3), siAddK (siMul56K ah.h54 bvb) (siMul56K bpb PA.g4), siAddK (siAddK (siMul56K ah.h55 bvb) (siMul56K bhbb VA)) (siDblK (siMul56K bpb PA.g5))⟩⟩

def mulAJ2_12 (A : AJ) (VA : SI) (PA : FG) (bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siMul56K ag.g0 bv, siAddK (siMul56K bga av) (siMul56K ag.g1 bv), siAddK (siMul56K bgb av) (siMul56K ag.g2 bv), siMul56K ag.g3 bv, siMul56K ag.g4 bv, siMul56K ag.g5 bv⟩,
   ⟨siMul56K ah.h00 bvb, siAddK (siMul56K ah.h10 bvb) (siMul56K bpa PA.g0), siAddK (siAddK (siMul56K ah.h11 bvb) (siMul56K bhaa VA)) (siDblK (siMul56K bpa PA.g1)), siAddK (siMul56K ah.h20 bvb) (siMul56K bpb PA.g0), siAddK (siAddK (siMul56K ah.h21 bvb) (siMul56K bhba VA)) (siAddK (siMul56K bpb PA.g1) (siMul56K PA.g2 bpa)), siAddK (siAddK (siMul56K ah.h22 bvb) (siMul56K bhbb VA)) (siDblK (siMul56K bpb PA.g2)), siMul56K ah.h30 bvb, siAddK (siMul56K ah.h31 bvb) (siMul56K PA.g3 bpa), siAddK (siMul56K ah.h32 bvb) (siMul56K PA.g3 bpb), siMul56K ah.h33 bvb,
    siMul56K ah.h40 bvb, siAddK (siMul56K ah.h41 bvb) (siMul56K PA.g4 bpa), siAddK (siMul56K ah.h42 bvb) (siMul56K PA.g4 bpb), siMul56K ah.h43 bvb, siMul56K ah.h44 bvb, siMul56K ah.h50 bvb, siAddK (siMul56K ah.h51 bvb) (siMul56K PA.g5 bpa), siAddK (siMul56K ah.h52 bvb) (siMul56K PA.g5 bpb), siMul56K ah.h53 bvb, siMul56K ah.h54 bvb, siMul56K ah.h55 bvb⟩⟩

def mulAJ2_13 (A : AJ) (VA : SI) (PA : FG) (bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siMul56K ag.g0 bv, siAddK (siMul56K bga av) (siMul56K ag.g1 bv), siMul56K ag.g2 bv, siAddK (siMul56K bgb av) (siMul56K ag.g3 bv), siMul56K ag.g4 bv, siMul56K ag.g5 bv⟩,
   ⟨siMul56K ah.h00 bvb, siAddK (siMul56K ah.h10 bvb) (siMul56K bpa PA.g0), siAddK (siAddK (siMul56K ah.h11 bvb) (siMul56K bhaa VA)) (siDblK (siMul56K bpa PA.g1)), siMul56K ah.h20 bvb, siAddK (siMul56K ah.h21 bvb) (siMul56K PA.g2 bpa), siMul56K ah.h22 bvb, siAddK (siMul56K ah.h30 bvb) (siMul56K bpb PA.g0), siAddK (siAddK (siMul56K ah.h31 bvb) (siMul56K bhba VA)) (siAddK (siMul56K bpb PA.g1) (siMul56K PA.g3 bpa)), siAddK (siMul56K ah.h32 bvb) (siMul56K bpb PA.g2), siAddK (siAddK (siMul56K ah.h33 bvb) (siMul56K bhbb VA)) (siDblK (siMul56K bpb PA.g3)),
    siMul56K ah.h40 bvb, siAddK (siMul56K ah.h41 bvb) (siMul56K PA.g4 bpa), siMul56K ah.h42 bvb, siAddK (siMul56K ah.h43 bvb) (siMul56K PA.g4 bpb), siMul56K ah.h44 bvb, siMul56K ah.h50 bvb, siAddK (siMul56K ah.h51 bvb) (siMul56K PA.g5 bpa), siMul56K ah.h52 bvb, siAddK (siMul56K ah.h53 bvb) (siMul56K PA.g5 bpb), siMul56K ah.h54 bvb, siMul56K ah.h55 bvb⟩⟩

def mulAJ2_15 (A : AJ) (VA : SI) (PA : FG) (bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siMul56K ag.g0 bv, siAddK (siMul56K bga av) (siMul56K ag.g1 bv), siMul56K ag.g2 bv, siMul56K ag.g3 bv, siMul56K ag.g4 bv, siAddK (siMul56K bgb av) (siMul56K ag.g5 bv)⟩,
   ⟨siMul56K ah.h00 bvb, siAddK (siMul56K ah.h10 bvb) (siMul56K bpa PA.g0), siAddK (siAddK (siMul56K ah.h11 bvb) (siMul56K bhaa VA)) (siDblK (siMul56K bpa PA.g1)), siMul56K ah.h20 bvb, siAddK (siMul56K ah.h21 bvb) (siMul56K PA.g2 bpa), siMul56K ah.h22 bvb, siMul56K ah.h30 bvb, siAddK (siMul56K ah.h31 bvb) (siMul56K PA.g3 bpa), siMul56K ah.h32 bvb, siMul56K ah.h33 bvb,
    siMul56K ah.h40 bvb, siAddK (siMul56K ah.h41 bvb) (siMul56K PA.g4 bpa), siMul56K ah.h42 bvb, siMul56K ah.h43 bvb, siMul56K ah.h44 bvb, siAddK (siMul56K ah.h50 bvb) (siMul56K bpb PA.g0), siAddK (siAddK (siMul56K ah.h51 bvb) (siMul56K bhba VA)) (siAddK (siMul56K bpb PA.g1) (siMul56K PA.g5 bpa)), siAddK (siMul56K ah.h52 bvb) (siMul56K bpb PA.g2), siAddK (siMul56K ah.h53 bvb) (siMul56K bpb PA.g3), siAddK (siMul56K ah.h54 bvb) (siMul56K bpb PA.g4), siAddK (siAddK (siMul56K ah.h55 bvb) (siMul56K bhbb VA)) (siDblK (siMul56K bpb PA.g5))⟩⟩

def mulAJ2_23 (A : AJ) (VA : SI) (PA : FG) (bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siMul56K ag.g0 bv, siMul56K ag.g1 bv, siAddK (siMul56K bga av) (siMul56K ag.g2 bv), siAddK (siMul56K bgb av) (siMul56K ag.g3 bv), siMul56K ag.g4 bv, siMul56K ag.g5 bv⟩,
   ⟨siMul56K ah.h00 bvb, siMul56K ah.h10 bvb, siMul56K ah.h11 bvb, siAddK (siMul56K ah.h20 bvb) (siMul56K bpa PA.g0), siAddK (siMul56K ah.h21 bvb) (siMul56K bpa PA.g1), siAddK (siAddK (siMul56K ah.h22 bvb) (siMul56K bhaa VA)) (siDblK (siMul56K bpa PA.g2)), siAddK (siMul56K ah.h30 bvb) (siMul56K bpb PA.g0), siAddK (siMul56K ah.h31 bvb) (siMul56K bpb PA.g1), siAddK (siAddK (siMul56K ah.h32 bvb) (siMul56K bhba VA)) (siAddK (siMul56K bpb PA.g2) (siMul56K PA.g3 bpa)), siAddK (siAddK (siMul56K ah.h33 bvb) (siMul56K bhbb VA)) (siDblK (siMul56K bpb PA.g3)),
    siMul56K ah.h40 bvb, siMul56K ah.h41 bvb, siAddK (siMul56K ah.h42 bvb) (siMul56K PA.g4 bpa), siAddK (siMul56K ah.h43 bvb) (siMul56K PA.g4 bpb), siMul56K ah.h44 bvb, siMul56K ah.h50 bvb, siMul56K ah.h51 bvb, siAddK (siMul56K ah.h52 bvb) (siMul56K PA.g5 bpa), siAddK (siMul56K ah.h53 bvb) (siMul56K PA.g5 bpb), siMul56K ah.h54 bvb, siMul56K ah.h55 bvb⟩⟩

def mulAJ2_24 (A : AJ) (VA : SI) (PA : FG) (bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siMul56K ag.g0 bv, siMul56K ag.g1 bv, siAddK (siMul56K bga av) (siMul56K ag.g2 bv), siMul56K ag.g3 bv, siAddK (siMul56K bgb av) (siMul56K ag.g4 bv), siMul56K ag.g5 bv⟩,
   ⟨siMul56K ah.h00 bvb, siMul56K ah.h10 bvb, siMul56K ah.h11 bvb, siAddK (siMul56K ah.h20 bvb) (siMul56K bpa PA.g0), siAddK (siMul56K ah.h21 bvb) (siMul56K bpa PA.g1), siAddK (siAddK (siMul56K ah.h22 bvb) (siMul56K bhaa VA)) (siDblK (siMul56K bpa PA.g2)), siMul56K ah.h30 bvb, siMul56K ah.h31 bvb, siAddK (siMul56K ah.h32 bvb) (siMul56K PA.g3 bpa), siMul56K ah.h33 bvb,
    siAddK (siMul56K ah.h40 bvb) (siMul56K bpb PA.g0), siAddK (siMul56K ah.h41 bvb) (siMul56K bpb PA.g1), siAddK (siAddK (siMul56K ah.h42 bvb) (siMul56K bhba VA)) (siAddK (siMul56K bpb PA.g2) (siMul56K PA.g4 bpa)), siAddK (siMul56K ah.h43 bvb) (siMul56K bpb PA.g3), siAddK (siAddK (siMul56K ah.h44 bvb) (siMul56K bhbb VA)) (siDblK (siMul56K bpb PA.g4)), siMul56K ah.h50 bvb, siMul56K ah.h51 bvb, siAddK (siMul56K ah.h52 bvb) (siMul56K PA.g5 bpa), siMul56K ah.h53 bvb, siAddK (siMul56K ah.h54 bvb) (siMul56K PA.g5 bpb), siMul56K ah.h55 bvb⟩⟩

def mulAJ2_34 (A : AJ) (VA : SI) (PA : FG) (bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siMul56K ag.g0 bv, siMul56K ag.g1 bv, siMul56K ag.g2 bv, siAddK (siMul56K bga av) (siMul56K ag.g3 bv), siAddK (siMul56K bgb av) (siMul56K ag.g4 bv), siMul56K ag.g5 bv⟩,
   ⟨siMul56K ah.h00 bvb, siMul56K ah.h10 bvb, siMul56K ah.h11 bvb, siMul56K ah.h20 bvb, siMul56K ah.h21 bvb, siMul56K ah.h22 bvb, siAddK (siMul56K ah.h30 bvb) (siMul56K bpa PA.g0), siAddK (siMul56K ah.h31 bvb) (siMul56K bpa PA.g1), siAddK (siMul56K ah.h32 bvb) (siMul56K bpa PA.g2), siAddK (siAddK (siMul56K ah.h33 bvb) (siMul56K bhaa VA)) (siDblK (siMul56K bpa PA.g3)),
    siAddK (siMul56K ah.h40 bvb) (siMul56K bpb PA.g0), siAddK (siMul56K ah.h41 bvb) (siMul56K bpb PA.g1), siAddK (siMul56K ah.h42 bvb) (siMul56K bpb PA.g2), siAddK (siAddK (siMul56K ah.h43 bvb) (siMul56K bhba VA)) (siAddK (siMul56K bpb PA.g3) (siMul56K PA.g4 bpa)), siAddK (siAddK (siMul56K ah.h44 bvb) (siMul56K bhbb VA)) (siDblK (siMul56K bpb PA.g4)), siMul56K ah.h50 bvb, siMul56K ah.h51 bvb, siMul56K ah.h52 bvb, siAddK (siMul56K ah.h53 bvb) (siMul56K PA.g5 bpa), siAddK (siMul56K ah.h54 bvb) (siMul56K PA.g5 bpb), siMul56K ah.h55 bvb⟩⟩

def mulAJ2_35 (A : AJ) (VA : SI) (PA : FG) (bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siMul56K ag.g0 bv, siMul56K ag.g1 bv, siMul56K ag.g2 bv, siAddK (siMul56K bga av) (siMul56K ag.g3 bv), siMul56K ag.g4 bv, siAddK (siMul56K bgb av) (siMul56K ag.g5 bv)⟩,
   ⟨siMul56K ah.h00 bvb, siMul56K ah.h10 bvb, siMul56K ah.h11 bvb, siMul56K ah.h20 bvb, siMul56K ah.h21 bvb, siMul56K ah.h22 bvb, siAddK (siMul56K ah.h30 bvb) (siMul56K bpa PA.g0), siAddK (siMul56K ah.h31 bvb) (siMul56K bpa PA.g1), siAddK (siMul56K ah.h32 bvb) (siMul56K bpa PA.g2), siAddK (siAddK (siMul56K ah.h33 bvb) (siMul56K bhaa VA)) (siDblK (siMul56K bpa PA.g3)),
    siMul56K ah.h40 bvb, siMul56K ah.h41 bvb, siMul56K ah.h42 bvb, siAddK (siMul56K ah.h43 bvb) (siMul56K PA.g4 bpa), siMul56K ah.h44 bvb, siAddK (siMul56K ah.h50 bvb) (siMul56K bpb PA.g0), siAddK (siMul56K ah.h51 bvb) (siMul56K bpb PA.g1), siAddK (siMul56K ah.h52 bvb) (siMul56K bpb PA.g2), siAddK (siAddK (siMul56K ah.h53 bvb) (siMul56K bhba VA)) (siAddK (siMul56K bpb PA.g3) (siMul56K PA.g5 bpa)), siAddK (siMul56K ah.h54 bvb) (siMul56K bpb PA.g4), siAddK (siAddK (siMul56K ah.h55 bvb) (siMul56K bhbb VA)) (siDblK (siMul56K bpb PA.g5))⟩⟩

def mulAJ2_45 (A : AJ) (VA : SI) (PA : FG) (bv bga bgb bvb bpa bpb bhaa bhba bhbb : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siMul56K ag.g0 bv, siMul56K ag.g1 bv, siMul56K ag.g2 bv, siMul56K ag.g3 bv, siAddK (siMul56K bga av) (siMul56K ag.g4 bv), siAddK (siMul56K bgb av) (siMul56K ag.g5 bv)⟩,
   ⟨siMul56K ah.h00 bvb, siMul56K ah.h10 bvb, siMul56K ah.h11 bvb, siMul56K ah.h20 bvb, siMul56K ah.h21 bvb, siMul56K ah.h22 bvb, siMul56K ah.h30 bvb, siMul56K ah.h31 bvb, siMul56K ah.h32 bvb, siMul56K ah.h33 bvb,
    siAddK (siMul56K ah.h40 bvb) (siMul56K bpa PA.g0), siAddK (siMul56K ah.h41 bvb) (siMul56K bpa PA.g1), siAddK (siMul56K ah.h42 bvb) (siMul56K bpa PA.g2), siAddK (siMul56K ah.h43 bvb) (siMul56K bpa PA.g3), siAddK (siAddK (siMul56K ah.h44 bvb) (siMul56K bhaa VA)) (siDblK (siMul56K bpa PA.g4)), siAddK (siMul56K ah.h50 bvb) (siMul56K bpb PA.g0), siAddK (siMul56K ah.h51 bvb) (siMul56K bpb PA.g1), siAddK (siMul56K ah.h52 bvb) (siMul56K bpb PA.g2), siAddK (siMul56K ah.h53 bvb) (siMul56K bpb PA.g3), siAddK (siAddK (siMul56K ah.h54 bvb) (siMul56K bhba VA)) (siAddK (siMul56K bpb PA.g4) (siMul56K PA.g5 bpa)), siAddK (siAddK (siMul56K ah.h55 bvb) (siMul56K bhbb VA)) (siDblK (siMul56K bpb PA.g5))⟩⟩

def mulAJ1_0 (A : AJ) (VA : SI) (PA : FG) (bv bg bvb bp bh : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siAddK (siMul56K bg av) (siMul56K ag.g0 bv), siMul56K ag.g1 bv, siMul56K ag.g2 bv, siMul56K ag.g3 bv, siMul56K ag.g4 bv, siMul56K ag.g5 bv⟩,
   ⟨siAddK (siAddK (siMul56K ah.h00 bvb) (siMul56K bh VA)) (siDblK (siMul56K bp PA.g0)), siAddK (siMul56K ah.h10 bvb) (siMul56K PA.g1 bp), siMul56K ah.h11 bvb, siAddK (siMul56K ah.h20 bvb) (siMul56K PA.g2 bp), siMul56K ah.h21 bvb, siMul56K ah.h22 bvb, siAddK (siMul56K ah.h30 bvb) (siMul56K PA.g3 bp), siMul56K ah.h31 bvb, siMul56K ah.h32 bvb, siMul56K ah.h33 bvb,
    siAddK (siMul56K ah.h40 bvb) (siMul56K PA.g4 bp), siMul56K ah.h41 bvb, siMul56K ah.h42 bvb, siMul56K ah.h43 bvb, siMul56K ah.h44 bvb, siAddK (siMul56K ah.h50 bvb) (siMul56K PA.g5 bp), siMul56K ah.h51 bvb, siMul56K ah.h52 bvb, siMul56K ah.h53 bvb, siMul56K ah.h54 bvb, siMul56K ah.h55 bvb⟩⟩

def mulAJ1_1 (A : AJ) (VA : SI) (PA : FG) (bv bg bvb bp bh : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siMul56K ag.g0 bv, siAddK (siMul56K bg av) (siMul56K ag.g1 bv), siMul56K ag.g2 bv, siMul56K ag.g3 bv, siMul56K ag.g4 bv, siMul56K ag.g5 bv⟩,
   ⟨siMul56K ah.h00 bvb, siAddK (siMul56K ah.h10 bvb) (siMul56K bp PA.g0), siAddK (siAddK (siMul56K ah.h11 bvb) (siMul56K bh VA)) (siDblK (siMul56K bp PA.g1)), siMul56K ah.h20 bvb, siAddK (siMul56K ah.h21 bvb) (siMul56K PA.g2 bp), siMul56K ah.h22 bvb, siMul56K ah.h30 bvb, siAddK (siMul56K ah.h31 bvb) (siMul56K PA.g3 bp), siMul56K ah.h32 bvb, siMul56K ah.h33 bvb,
    siMul56K ah.h40 bvb, siAddK (siMul56K ah.h41 bvb) (siMul56K PA.g4 bp), siMul56K ah.h42 bvb, siMul56K ah.h43 bvb, siMul56K ah.h44 bvb, siMul56K ah.h50 bvb, siAddK (siMul56K ah.h51 bvb) (siMul56K PA.g5 bp), siMul56K ah.h52 bvb, siMul56K ah.h53 bvb, siMul56K ah.h54 bvb, siMul56K ah.h55 bvb⟩⟩

def mulAJ1_2 (A : AJ) (VA : SI) (PA : FG) (bv bg bvb bp bh : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siMul56K ag.g0 bv, siMul56K ag.g1 bv, siAddK (siMul56K bg av) (siMul56K ag.g2 bv), siMul56K ag.g3 bv, siMul56K ag.g4 bv, siMul56K ag.g5 bv⟩,
   ⟨siMul56K ah.h00 bvb, siMul56K ah.h10 bvb, siMul56K ah.h11 bvb, siAddK (siMul56K ah.h20 bvb) (siMul56K bp PA.g0), siAddK (siMul56K ah.h21 bvb) (siMul56K bp PA.g1), siAddK (siAddK (siMul56K ah.h22 bvb) (siMul56K bh VA)) (siDblK (siMul56K bp PA.g2)), siMul56K ah.h30 bvb, siMul56K ah.h31 bvb, siAddK (siMul56K ah.h32 bvb) (siMul56K PA.g3 bp), siMul56K ah.h33 bvb,
    siMul56K ah.h40 bvb, siMul56K ah.h41 bvb, siAddK (siMul56K ah.h42 bvb) (siMul56K PA.g4 bp), siMul56K ah.h43 bvb, siMul56K ah.h44 bvb, siMul56K ah.h50 bvb, siMul56K ah.h51 bvb, siAddK (siMul56K ah.h52 bvb) (siMul56K PA.g5 bp), siMul56K ah.h53 bvb, siMul56K ah.h54 bvb, siMul56K ah.h55 bvb⟩⟩

def mulAJ1_3 (A : AJ) (VA : SI) (PA : FG) (bv bg bvb bp bh : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siMul56K ag.g0 bv, siMul56K ag.g1 bv, siMul56K ag.g2 bv, siAddK (siMul56K bg av) (siMul56K ag.g3 bv), siMul56K ag.g4 bv, siMul56K ag.g5 bv⟩,
   ⟨siMul56K ah.h00 bvb, siMul56K ah.h10 bvb, siMul56K ah.h11 bvb, siMul56K ah.h20 bvb, siMul56K ah.h21 bvb, siMul56K ah.h22 bvb, siAddK (siMul56K ah.h30 bvb) (siMul56K bp PA.g0), siAddK (siMul56K ah.h31 bvb) (siMul56K bp PA.g1), siAddK (siMul56K ah.h32 bvb) (siMul56K bp PA.g2), siAddK (siAddK (siMul56K ah.h33 bvb) (siMul56K bh VA)) (siDblK (siMul56K bp PA.g3)),
    siMul56K ah.h40 bvb, siMul56K ah.h41 bvb, siMul56K ah.h42 bvb, siAddK (siMul56K ah.h43 bvb) (siMul56K PA.g4 bp), siMul56K ah.h44 bvb, siMul56K ah.h50 bvb, siMul56K ah.h51 bvb, siMul56K ah.h52 bvb, siAddK (siMul56K ah.h53 bvb) (siMul56K PA.g5 bp), siMul56K ah.h54 bvb, siMul56K ah.h55 bvb⟩⟩

def mulAJ1_4 (A : AJ) (VA : SI) (PA : FG) (bv bg bvb bp bh : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siMul56K ag.g0 bv, siMul56K ag.g1 bv, siMul56K ag.g2 bv, siMul56K ag.g3 bv, siAddK (siMul56K bg av) (siMul56K ag.g4 bv), siMul56K ag.g5 bv⟩,
   ⟨siMul56K ah.h00 bvb, siMul56K ah.h10 bvb, siMul56K ah.h11 bvb, siMul56K ah.h20 bvb, siMul56K ah.h21 bvb, siMul56K ah.h22 bvb, siMul56K ah.h30 bvb, siMul56K ah.h31 bvb, siMul56K ah.h32 bvb, siMul56K ah.h33 bvb,
    siAddK (siMul56K ah.h40 bvb) (siMul56K bp PA.g0), siAddK (siMul56K ah.h41 bvb) (siMul56K bp PA.g1), siAddK (siMul56K ah.h42 bvb) (siMul56K bp PA.g2), siAddK (siMul56K ah.h43 bvb) (siMul56K bp PA.g3), siAddK (siAddK (siMul56K ah.h44 bvb) (siMul56K bh VA)) (siDblK (siMul56K bp PA.g4)), siMul56K ah.h50 bvb, siMul56K ah.h51 bvb, siMul56K ah.h52 bvb, siMul56K ah.h53 bvb, siAddK (siMul56K ah.h54 bvb) (siMul56K PA.g5 bp), siMul56K ah.h55 bvb⟩⟩

def mulAJ1_5 (A : AJ) (VA : SI) (PA : FG) (bv bg bvb bp bh : SI) : AJ :=
  let av := A.v; let ag := A.g; let ah := A.h
  ⟨siMul56K av bv, ⟨siMul56K ag.g0 bv, siMul56K ag.g1 bv, siMul56K ag.g2 bv, siMul56K ag.g3 bv, siMul56K ag.g4 bv, siAddK (siMul56K bg av) (siMul56K ag.g5 bv)⟩,
   ⟨siMul56K ah.h00 bvb, siMul56K ah.h10 bvb, siMul56K ah.h11 bvb, siMul56K ah.h20 bvb, siMul56K ah.h21 bvb, siMul56K ah.h22 bvb, siMul56K ah.h30 bvb, siMul56K ah.h31 bvb, siMul56K ah.h32 bvb, siMul56K ah.h33 bvb,
    siMul56K ah.h40 bvb, siMul56K ah.h41 bvb, siMul56K ah.h42 bvb, siMul56K ah.h43 bvb, siMul56K ah.h44 bvb, siAddK (siMul56K ah.h50 bvb) (siMul56K bp PA.g0), siAddK (siMul56K ah.h51 bvb) (siMul56K bp PA.g1), siAddK (siMul56K ah.h52 bvb) (siMul56K bp PA.g2), siAddK (siMul56K ah.h53 bvb) (siMul56K bp PA.g3), siAddK (siMul56K ah.h54 bvb) (siMul56K bp PA.g4), siAddK (siAddK (siMul56K ah.h55 bvb) (siMul56K bh VA)) (siDblK (siMul56K bp PA.g5))⟩⟩

/-! ## 4. Analytic `dx_0..dx_5` and `Delta` -/

@[inline] def mkDxV (x1 x2 x3 x4 x5 x6 S : SI) : SI :=
  siAddK (siMul56K (siSubK x5 x3) (siSubK x2 x6))
    (siMul56K x1 (siSubK (siSubK S (siDblK x1)) (siAddK (siDblK x4) x4)))

def mkDx0A (y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S
    y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI) : AJ :=
  let v := mkDxV x3 x2 x4 x0 x5 x1 S
  let d0 := siNegK (siDblK x3)
  let d1 := siSubK (siAddK (x3) (x4)) (x5)
  let d2 := siSubK (siAddK (x3) (x5)) (x4)
  let d3 := siSubK (siAddK (siAddK (siAddK (x1) (x2)) (x4)) (x5)) (siAddK (siDblK x0) (siDblK x3))
  let d4 := siSubK (siAddK (x1) (x3)) (x2)
  let d5 := siSubK (siAddK (x2) (x3)) (x1)
  let D0 := siNegK (siDblK X3)
  let D1 := siSubK (siAddK (X3) (X4)) (X5)
  let D2 := siSubK (siAddK (X3) (X5)) (X4)
  let D3 := siSubK (siAddK (siAddK (siAddK (X1) (X2)) (X4)) (X5)) (siAddK (siDblK X0) (siDblK X3))
  let D4 := siSubK (siAddK (X1) (X3)) (X2)
  let D5 := siSubK (siAddK (X2) (X3)) (X1)
  ⟨v, ⟨siDblK (siMul56K y0 d0), siDblK (siMul56K y1 d1), siDblK (siMul56K y2 d2),
       siDblK (siMul56K y3 d3), siDblK (siMul56K y4 d4), siDblK (siMul56K y5 d5)⟩,
      ⟨siDblK D0, .zero, siDblK D1, .zero, .zero, siDblK D2,
       siNegK (siDblK y30), y31, y32, siSubK (siDblK D3) (siDblK (siDblK (siDblK X3))),
       .zero, y41, siNegK y42, y43, siDblK D4,
       .zero, siNegK y51, y52, y53, .zero, siDblK D5⟩⟩

def mkDx1A (y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S
    y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI) : AJ :=
  let v := mkDxV x4 x0 x5 x1 x3 x2 S
  let d0 := siSubK (siAddK (x3) (x4)) (x5)
  let d1 := siNegK (siDblK x4)
  let d2 := siSubK (siAddK (x4) (x5)) (x3)
  let d3 := siSubK (siAddK (x0) (x4)) (x2)
  let d4 := siSubK (siAddK (siAddK (siAddK (x0) (x2)) (x3)) (x5)) (siAddK (siDblK x1) (siDblK x4))
  let d5 := siSubK (siAddK (x2) (x4)) (x0)
  let D0 := siSubK (siAddK (X3) (X4)) (X5)
  let D1 := siNegK (siDblK X4)
  let D2 := siSubK (siAddK (X4) (X5)) (X3)
  let D3 := siSubK (siAddK (X0) (X4)) (X2)
  let D4 := siSubK (siAddK (siAddK (siAddK (X0) (X2)) (X3)) (X5)) (siAddK (siDblK X1) (siDblK X4))
  let D5 := siSubK (siAddK (X2) (X4)) (X0)
  ⟨v, ⟨siDblK (siMul56K y0 d0), siDblK (siMul56K y1 d1), siDblK (siMul56K y2 d2),
       siDblK (siMul56K y3 d3), siDblK (siMul56K y4 d4), siDblK (siMul56K y5 d5)⟩,
      ⟨siDblK D0, .zero, siDblK D1, .zero, .zero, siDblK D2,
       y30, .zero, siNegK y32, siDblK D3,
       y40, siNegK (siDblK y41), y42, y43, siSubK (siDblK D4) (siDblK (siDblK (siDblK X4))),
       siNegK y50, .zero, y52, .zero, y54, siDblK D5⟩⟩

def mkDx2A (y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S
    y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI) : AJ :=
  let v := mkDxV x5 x0 x4 x2 x3 x1 S
  let d0 := siSubK (siAddK (x3) (x5)) (x4)
  let d1 := siSubK (siAddK (x4) (x5)) (x3)
  let d2 := siNegK (siDblK x5)
  let d3 := siSubK (siAddK (x0) (x5)) (x1)
  let d4 := siSubK (siAddK (x1) (x5)) (x0)
  let d5 := siSubK (siAddK (siAddK (siAddK (x0) (x1)) (x3)) (x4)) (siAddK (siDblK x2) (siDblK x5))
  let D0 := siSubK (siAddK (X3) (X5)) (X4)
  let D1 := siSubK (siAddK (X4) (X5)) (X3)
  let D2 := siNegK (siDblK X5)
  let D3 := siSubK (siAddK (X0) (X5)) (X1)
  let D4 := siSubK (siAddK (X1) (X5)) (X0)
  let D5 := siSubK (siAddK (siAddK (siAddK (X0) (X1)) (X3)) (X4)) (siAddK (siDblK X2) (siDblK X5))
  ⟨v, ⟨siDblK (siMul56K y0 d0), siDblK (siMul56K y1 d1), siDblK (siMul56K y2 d2),
       siDblK (siMul56K y3 d3), siDblK (siMul56K y4 d4), siDblK (siMul56K y5 d5)⟩,
      ⟨siDblK D0, .zero, siDblK D1, .zero, .zero, siDblK D2,
       y30, siNegK y31, .zero, siDblK D3,
       siNegK y40, y41, .zero, .zero, siDblK D4,
       y50, y51, siNegK (siDblK y52), y53, y54, siSubK (siDblK D5) (siDblK (siDblK (siDblK X5)))⟩⟩

def mkDx3A (y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S
    y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI) : AJ :=
  let v := mkDxV x0 x1 x2 x3 x4 x5 S
  let d0 := siSubK (siAddK (siAddK (siAddK (x1) (x2)) (x4)) (x5)) (siAddK (siDblK x0) (siDblK x3))
  let d1 := siSubK (siAddK (x0) (x4)) (x2)
  let d2 := siSubK (siAddK (x0) (x5)) (x1)
  let d3 := siNegK (siDblK x0)
  let d4 := siSubK (siAddK (x0) (x1)) (x5)
  let d5 := siSubK (siAddK (x0) (x2)) (x4)
  let D0 := siSubK (siAddK (siAddK (siAddK (X1) (X2)) (X4)) (X5)) (siAddK (siDblK X0) (siDblK X3))
  let D1 := siSubK (siAddK (X0) (X4)) (X2)
  let D2 := siSubK (siAddK (X0) (X5)) (X1)
  let D3 := siNegK (siDblK X0)
  let D4 := siSubK (siAddK (X0) (X1)) (X5)
  let D5 := siSubK (siAddK (X0) (X2)) (X4)
  ⟨v, ⟨siDblK (siMul56K y0 d0), siDblK (siMul56K y1 d1), siDblK (siMul56K y2 d2),
       siDblK (siMul56K y3 d3), siDblK (siMul56K y4 d4), siDblK (siMul56K y5 d5)⟩,
      ⟨siSubK (siDblK D0) (siDblK (siDblK (siDblK X0))), y10, siDblK D1, y20, siNegK y21, siDblK D2,
       siNegK (siDblK y30), .zero, .zero, siDblK D3,
       y40, y41, .zero, .zero, siDblK D4,
       y50, .zero, y52, .zero, siNegK y54, siDblK D5⟩⟩

def mkDx4A (y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S
    y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI) : AJ :=
  let v := mkDxV x1 x2 x0 x4 x5 x3 S
  let d0 := siSubK (siAddK (x1) (x3)) (x2)
  let d1 := siSubK (siAddK (siAddK (siAddK (x0) (x2)) (x3)) (x5)) (siAddK (siDblK x1) (siDblK x4))
  let d2 := siSubK (siAddK (x1) (x5)) (x0)
  let d3 := siSubK (siAddK (x0) (x1)) (x5)
  let d4 := siNegK (siDblK x1)
  let d5 := siSubK (siAddK (x1) (x2)) (x3)
  let D0 := siSubK (siAddK (X1) (X3)) (X2)
  let D1 := siSubK (siAddK (siAddK (siAddK (X0) (X2)) (X3)) (X5)) (siAddK (siDblK X1) (siDblK X4))
  let D2 := siSubK (siAddK (X1) (X5)) (X0)
  let D3 := siSubK (siAddK (X0) (X1)) (X5)
  let D4 := siNegK (siDblK X1)
  let D5 := siSubK (siAddK (X1) (X2)) (X3)
  ⟨v, ⟨siDblK (siMul56K y0 d0), siDblK (siMul56K y1 d1), siDblK (siMul56K y2 d2),
       siDblK (siMul56K y3 d3), siDblK (siMul56K y4 d4), siDblK (siMul56K y5 d5)⟩,
      ⟨siDblK D0, y10, siSubK (siDblK D1) (siDblK (siDblK (siDblK X1))), siNegK y20, y21, siDblK D2,
       y30, y31, .zero, siDblK D3,
       .zero, siNegK (siDblK y41), .zero, .zero, siDblK D4,
       .zero, y51, y52, siNegK y53, .zero, siDblK D5⟩⟩

def mkDx5A (y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S
    y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI) : AJ :=
  let v := mkDxV x2 x0 x1 x5 x3 x4 S
  let d0 := siSubK (siAddK (x2) (x3)) (x1)
  let d1 := siSubK (siAddK (x2) (x4)) (x0)
  let d2 := siSubK (siAddK (siAddK (siAddK (x0) (x1)) (x3)) (x4)) (siAddK (siDblK x2) (siDblK x5))
  let d3 := siSubK (siAddK (x0) (x2)) (x4)
  let d4 := siSubK (siAddK (x1) (x2)) (x3)
  let d5 := siNegK (siDblK x2)
  let D0 := siSubK (siAddK (X2) (X3)) (X1)
  let D1 := siSubK (siAddK (X2) (X4)) (X0)
  let D2 := siSubK (siAddK (siAddK (siAddK (X0) (X1)) (X3)) (X4)) (siAddK (siDblK X2) (siDblK X5))
  let D3 := siSubK (siAddK (X0) (X2)) (X4)
  let D4 := siSubK (siAddK (X1) (X2)) (X3)
  let D5 := siNegK (siDblK X2)
  ⟨v, ⟨siDblK (siMul56K y0 d0), siDblK (siMul56K y1 d1), siDblK (siMul56K y2 d2),
       siDblK (siMul56K y3 d3), siDblK (siMul56K y4 d4), siDblK (siMul56K y5 d5)⟩,
      ⟨siDblK D0, siNegK y10, siDblK D1, y20, y21, siSubK (siDblK D2) (siDblK (siDblK (siDblK X2))),
       y30, .zero, y32, siDblK D3,
       .zero, y41, y42, siNegK y43, siDblK D4,
       .zero, .zero, siNegK (siDblK y52), .zero, .zero, siDblK D5⟩⟩

def mkDeltaA (y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    dx0v dx1v dx2v dx3v dx4v dx5v
    y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI) : AJ :=
  let a1 := siSubK (siAddK x1 x2) x3; let a2 := siSubK (siAddK x0 x2) x4; let a3 := siSubK (siAddK x0 x1) x5
  let Dv := siAddK (siSubK (siSubK (siSubK (siDblK (siDblK (siMul56K x0 (siMul56K x1 x2))))
    (siMul56K x0 (siMul56K a1 a1))) (siMul56K x1 (siMul56K a2 a2))) (siMul56K x2 (siMul56K a3 a3)))
    (siMul56K (siMul56K a1 a2) a3)
  let SX := siAddK (siAddK (siAddK X0 X1) X2) (siAddK (siAddK X3 X4) X5)
  ⟨Dv,
   ⟨siDblK (siMul56K y0 dx0v), siDblK (siMul56K y1 dx1v), siDblK (siMul56K y2 dx2v),
    siDblK (siMul56K y3 dx3v), siDblK (siMul56K y4 dx4v), siDblK (siMul56K y5 dx5v)⟩,
   ⟨siSubK (siDblK (mkDxV X3 X2 X4 X0 X5 X1 SX)) (siDblK (siDblK (siDblK (siMul56K X0 X3)))),
    siMul56K y10 (siSubK (siAddK (X3) (X4)) (X5)),
    siSubK (siDblK (mkDxV X4 X0 X5 X1 X3 X2 SX)) (siDblK (siDblK (siDblK (siMul56K X1 X4)))),
    siMul56K y20 (siSubK (siAddK (X3) (X5)) (X4)),
    siMul56K y21 (siSubK (siAddK (X4) (X5)) (X3)),
    siSubK (siDblK (mkDxV X5 X0 X4 X2 X3 X1 SX)) (siDblK (siDblK (siDblK (siMul56K X2 X5)))),
    siMul56K y30 (siSubK (siAddK (siAddK (siAddK (X1) (X2)) (X4)) (X5)) (siAddK (siDblK X0) (siDblK X3))),
    siMul56K y31 (siSubK (siAddK (X0) (X4)) (X2)),
    siMul56K y32 (siSubK (siAddK (X0) (X5)) (X1)),
    siSubK (siDblK (mkDxV X0 X1 X2 X3 X4 X5 SX)) (siDblK (siDblK (siDblK (siMul56K X3 X0)))),
    siMul56K y40 (siSubK (siAddK (X1) (X3)) (X2)),
    siMul56K y41 (siSubK (siAddK (siAddK (siAddK (X0) (X2)) (X3)) (X5)) (siAddK (siDblK X1) (siDblK X4))),
    siMul56K y42 (siSubK (siAddK (X1) (X5)) (X0)),
    siMul56K y43 (siSubK (siAddK (X0) (X1)) (X5)),
    siSubK (siDblK (mkDxV X1 X2 X0 X4 X5 X3 SX)) (siDblK (siDblK (siDblK (siMul56K X4 X1)))),
    siMul56K y50 (siSubK (siAddK (X2) (X3)) (X1)),
    siMul56K y51 (siSubK (siAddK (X2) (X4)) (X0)),
    siMul56K y52 (siSubK (siAddK (siAddK (siAddK (X0) (X1)) (X3)) (X4)) (siAddK (siDblK X2) (siDblK X5))),
    siMul56K y53 (siSubK (siAddK (X0) (X2)) (X4)),
    siMul56K y54 (siSubK (siAddK (X1) (X2)) (X3)),
    siSubK (siDblK (mkDxV X2 X0 X1 X5 X3 X4 SX)) (siDblK (siDblK (siDblK (siMul56K X5 X2))))⟩⟩

/-! ## 5. Exact `oxLit7` Constants & Möbius-Cancelled Dihedral Helper -/

def aPi2 : SI := .pos 113187804032455044 113187804032455045
def aPi4 : SI := .pos 56593902016227522 56593902016227523
def a8Mm1 : SI := .pos 583424877518364384 583424912509532049
def a4Mm1Pi : SI := .pos 92854953177363685 92854958754621464
def aGchi0 : SI := .pos 70255454806503499 70255465132911015
def aGchi1 : SI := .pos 8968053024488273 8968054909071502
def aOne : SI := .pos 72057594037927936 72057594037927936
def aC1_12 : SI := siPackQR56K ⟨1, 11⟩
def aC63_25 : SI := siPackQR56K ⟨63, 24⟩
def aCHalf : SI := siPackQR56K ⟨1, 1⟩
def aC63_50 : SI := siPackQR56K ⟨63, 49⟩
def aCBump : SI := siPackQR56K ⟨125000, 106928⟩
def aC2hP : SI := siPackQR56K ⟨6627, 2499⟩
def aC2hMHi : SI := siPackQR56K ⟨15397, 6249⟩
def aCTwo : SI := .pos 144115188075855872 144115188075855872

/-- Möbius-cancelled dihedral jet `dihYPerm k` using `sD` (`sqrt Delta`), `sD_vb`, `sD_pb`, and `dx_opp`:
- `sm = 0`: `pi/2 + atan(-dx_opp / (2 * y_k * sD))` (1 inv + 1 mul)
- `sm = 1`: `pi/4 + atan((2 * y_k * sD - dx_opp) / (2 * y_k * sD + dx_opp))` (1 inv + 1 mul)
- `sm = 2`: `3*pi/4 + atan((-dx_opp - 2 * y_k * sD) / (2 * y_k * sD - dx_opp))` (1 inv + 1 mul). -/
def mulByYk (k : Nat) (Yk yk : SI) (A : AJ) (VA : SI) (PA : FG) : AJ :=
  match k with
  | 0 => mulAJ1_0 A VA PA yk aOne Yk aOne .zero
  | 1 => mulAJ1_1 A VA PA yk aOne Yk aOne .zero
  | 2 => mulAJ1_2 A VA PA yk aOne Yk aOne .zero
  | 3 => mulAJ1_3 A VA PA yk aOne Yk aOne .zero
  | 4 => mulAJ1_4 A VA PA yk aOne Yk aOne .zero
  | _ => mulAJ1_5 A VA PA yk aOne Yk aOne .zero

def evalDihMobius (box : SBox56) (k : Nat) (yk Yk : SI) (sD : AJ) (sD_vb : SI) (sD_pb : FG)
    (dxOpp : AJ) (sm : Nat) : Option AJ :=
  let den0 := mulByYk k Yk yk (aDbl sD) (siDblK sD_vb) (fgDbl sD_pb)
  match sm % 4 with
  | 0 =>
      Option.casesOn (aInvPos box den0) none fun iD =>
      let (ivb, ipb) := aCalcVBPB box iD
      let (dvb, dpb) := aCalcVBPB box dxOpp
      let t := aMulWith (aNeg dxOpp) iD (siNegK dvb) (fgNeg dpb) ivb ipb
      let atn := aAtan box t
      some ⟨siAddK aPi2 atn.v, atn.g, atn.h⟩
  | 1 =>
      let num := aSub den0 dxOpp
      let den := aAdd den0 dxOpp
      Option.casesOn (aInvPos box den) none fun iD =>
      let (nvb, npb) := aCalcVBPB box num
      let (ivb, ipb) := aCalcVBPB box iD
      let u := aMulWith num iD nvb npb ivb ipb
      let atn := aAtan box u
      some ⟨siAddK aPi4 atn.v, atn.g, atn.h⟩
  | _ =>
      let num := aSub (aNeg dxOpp) den0
      let den := aSub den0 dxOpp
      Option.casesOn (aInvPos box den) none fun iD =>
      let (nvb, npb) := aCalcVBPB box num
      let (ivb, ipb) := aCalcVBPB box iD
      let u := aMulWith num iD nvb npb ivb ipb
      let atn := aAtan box u
      some ⟨siAddK (siAddK aPi2 aPi4) atn.v, atn.g, atn.h⟩

/-! ## 6. General `evalRestDerivAnalytic56` & `evalRestGamma4Analytic56` -/

/-- Branch-free dispatch for `dx * (y_k * diffC(cfg, axis, k))` (pure 2-var multiplier!). -/
def mulDxBy2Term (_box : SBox56) (cfg : RestFormulaCfg) (axis k : Fin 6)
    (ya Ya : SI) (waN : Nat) (yk Yk : SI) (wkN : Nat) (gQ cB : SI)
    (dx : AJ) (dvb : SI) (dpb : FG) : AJ :=
  let lma := cfg.lmMask axis
  let lmk := cfg.lmMask k
  -- f(y_k, y_a) = y_k * (diffC_core(y_k, y_a) + (if k=0 then cB*y_a else 0) - (if a=0 then cB*y_k else 0))
  -- Exact value, grad, box-grad, box-hess for the 2-var polynomial!
  let (dV, dgK, dgA, dhKK, dhKA, dhAA, dpK, dpA) :=
    let g0q := siMul56K aGchi0 gQ
    let g1q := siMul56K aGchi1 gQ
    let (v0, gk0, ga0, hkk0, hka0, haa0, pk0, pa0) :=
      if lmk && lma then
        (siMul56K g0q (siSubK yk ya), g0q, siNegK g0q, SI.zero, SI.zero, SI.zero, g0q, siNegK g0q)
      else if !lmk && !lma then
        let c4q := siMul56K a4Mm1Pi gQ
        (siMul56K c4q (siSubK yk ya), c4q, siNegK c4q, SI.zero, SI.zero, SI.zero, c4q, siNegK c4q)
      else if !lmk && lma then
        let dk := siSubK yk aC63_25
        let dK := siSubK Yk aC63_25
        (siAddK (siMul56K g0q (siSubK yk ya)) (siMul56K (siMul56K g1q ya) dk),
         siAddK g0q (siMul56K g1q ya),
         siAddK (siNegK g0q) (siMul56K g1q dk),
         SI.zero, g1q, SI.zero,
         siAddK g0q (siMul56K g1q Ya),
         siAddK (siNegK g0q) (siMul56K g1q dK))
      else
        let da := siSubK aC63_25 ya
        let dA := siSubK aC63_25 Ya
        (siAddK (siMul56K g0q (siSubK yk ya)) (siMul56K (siMul56K g1q yk) da),
         siAddK g0q (siMul56K g1q da),
         siSubK (siNegK g0q) (siMul56K g1q yk),
         SI.zero, siNegK g1q, SI.zero,
         siAddK g0q (siMul56K g1q dA),
         siSubK (siNegK g0q) (siMul56K g1q Yk))
    let (v1, gk1, ga1, pk1, pa1) :=
      if k.val == 0 && cfg.cB.n != 0 then (siAddK v0 (siMul56K cB ya), gk0, siAddK ga0 cB, pk0, siAddK pa0 cB)
      else (v0, gk0, ga0, pk0, pa0)
    let (v2, gk2, ga2, pk2, pa2) :=
      if axis.val == 0 && cfg.cB.n != 0 then (siSubK v1 (siMul56K cB yk), siSubK gk1 cB, ga1, siSubK pk1 cB, pa1)
      else (v1, gk1, ga1, pk1, pa1)
    (v2, gk2, ga2, hkk0, hka0, haa0, pk2, pa2)
  -- Multiply by y_k:
  let v := siMul56K dV yk
  let gk := siAddK (siMul56K dgK yk) dV
  let ga := siMul56K dgA yk
  let hkk := siDblK dpK
  let hka := siAddK (siMul56K dhKA Yk) dpA
  let haa : SI := .zero
  let pk := siAddK (siMul56K dpK Yk) (ziInfA dV (Nat.add (ztMulA (ziAbsA dpK) wkN) (ztMulA (ziAbsA dpA) waN)))
  let pa := siMul56K dpA Yk
  let vb := ziInfA v (Nat.add (ztMulA (ziAbsA pk) wkN) (ztMulA (ziAbsA pa) waN))
  match axis.val, k.val with
  | 0, 1 => mulAJ2_01 dx dvb dpb v ga gk vb pa pk haa hka hkk
  | 0, 2 => mulAJ2_02 dx dvb dpb v ga gk vb pa pk haa hka hkk
  | 0, 4 => mulAJ2_04 dx dvb dpb v ga gk vb pa pk haa hka hkk
  | 0, 5 => mulAJ2_05 dx dvb dpb v ga gk vb pa pk haa hka hkk
  | 1, 0 => mulAJ2_01 dx dvb dpb v gk ga vb pk pa hkk hka haa
  | 1, 2 => mulAJ2_12 dx dvb dpb v ga gk vb pa pk haa hka hkk
  | 1, 3 => mulAJ2_13 dx dvb dpb v ga gk vb pa pk haa hka hkk
  | 1, 5 => mulAJ2_15 dx dvb dpb v ga gk vb pa pk haa hka hkk
  | 2, 0 => mulAJ2_02 dx dvb dpb v gk ga vb pk pa hkk hka haa
  | 2, 1 => mulAJ2_12 dx dvb dpb v gk ga vb pk pa hkk hka haa
  | 2, 3 => mulAJ2_23 dx dvb dpb v ga gk vb pa pk haa hka hkk
  | 2, 4 => mulAJ2_24 dx dvb dpb v ga gk vb pa pk haa hka hkk
  | 3, 1 => mulAJ2_13 dx dvb dpb v gk ga vb pk pa hkk hka haa
  | 3, 2 => mulAJ2_23 dx dvb dpb v gk ga vb pk pa hkk hka haa
  | 3, 4 => mulAJ2_34 dx dvb dpb v ga gk vb pa pk haa hka hkk
  | 3, 5 => mulAJ2_35 dx dvb dpb v ga gk vb pa pk haa hka hkk
  | 4, 0 => mulAJ2_04 dx dvb dpb v gk ga vb pk pa hkk hka haa
  | 4, 2 => mulAJ2_24 dx dvb dpb v gk ga vb pk pa hkk hka haa
  | 4, 3 => mulAJ2_34 dx dvb dpb v gk ga vb pk pa hkk hka haa
  | 4, 5 => mulAJ2_45 dx dvb dpb v ga gk vb pa pk haa hka hkk
  | 5, 0 => mulAJ2_05 dx dvb dpb v gk ga vb pk pa hkk hka haa
  | 5, 1 => mulAJ2_15 dx dvb dpb v gk ga vb pk pa hkk hka haa
  | 5, 3 => mulAJ2_35 dx dvb dpb v gk ga vb pk pa hkk hka haa
  | 5, 4 => mulAJ2_45 dx dvb dpb v gk ga vb pk pa hkk hka haa
  | _, _ => dx

/-- Exact 2-var jet for `2 * diffC(cfg, axis, opp) * y_opp`. -/
def mkOppTermAJ (cfg : RestFormulaCfg) (axis opp : Fin 6) (ya Ya yk Yk gQ cB : SI) : AJ :=
  let lma := cfg.lmMask axis; let lmk := cfg.lmMask opp
  let g0q := siMul56K aGchi0 gQ; let g1q := siMul56K aGchi1 gQ
  let (dV, dgK, dgA, dhKA, dpK, dpA) :=
    let (v0, gk0, ga0, hka0, pk0, pa0) :=
      if lmk && lma then (siMul56K g0q (siSubK yk ya), g0q, siNegK g0q, SI.zero, g0q, siNegK g0q)
      else if !lmk && !lma then
        let c4q := siMul56K a4Mm1Pi gQ
        (siMul56K c4q (siSubK yk ya), c4q, siNegK c4q, SI.zero, c4q, siNegK c4q)
      else if !lmk && lma then
        let dk := siSubK yk aC63_25
        let dK := siSubK Yk aC63_25
        (siAddK (siMul56K g0q (siSubK yk ya)) (siMul56K (siMul56K g1q ya) dk),
         siAddK g0q (siMul56K g1q ya), siAddK (siNegK g0q) (siMul56K g1q dk), g1q,
         siAddK g0q (siMul56K g1q Ya),
         siAddK (siNegK g0q) (siMul56K g1q dK))
      else
        let da := siSubK aC63_25 ya
        let dA := siSubK aC63_25 Ya
        (siAddK (siMul56K g0q (siSubK yk ya)) (siMul56K (siMul56K g1q yk) da),
         siAddK g0q (siMul56K g1q da), siSubK (siNegK g0q) (siMul56K g1q yk), siNegK g1q,
         siAddK g0q (siMul56K g1q dA),
         siSubK (siNegK g0q) (siMul56K g1q Yk))
    let (v1, gk1, ga1, pk1, pa1) :=
      if opp.val == 0 && cfg.cB.n != 0 then (siAddK v0 (siMul56K cB ya), gk0, siAddK ga0 cB, pk0, siAddK pa0 cB)
      else (v0, gk0, ga0, pk0, pa0)
    let (v2, gk2, ga2, pk2, pa2) :=
      if axis.val == 0 && cfg.cB.n != 0 then (siSubK v1 (siMul56K cB yk), siSubK gk1 cB, ga1, siSubK pk1 cB, pa1)
      else (v1, gk1, ga1, pk1, pa1)
    (v2, gk2, ga2, hka0, pk2, pa2)
  let v := siDblK (siMul56K dV yk)
  let gk := siDblK (siAddK (siMul56K dgK yk) dV)
  let ga := siDblK (siMul56K dgA yk)
  let hkk := siDblK (siDblK dpK)
  let hka := siDblK (siAddK (siMul56K dhKA Yk) dpA)
  let gSet (i : Nat) := if i == opp.val then gk else if i == axis.val then ga else .zero
  let hSet (i j : Nat) :=
    if i == opp.val && j == opp.val then hkk
    else if (i == opp.val && j == axis.val) || (i == axis.val && j == opp.val) then hka
    else .zero
  ⟨v, ⟨gSet 0, gSet 1, gSet 2, gSet 3, gSet 4, gSet 5⟩,
      ⟨hSet 0 0, hSet 1 0, hSet 1 1, hSet 2 0, hSet 2 1, hSet 2 2, hSet 3 0, hSet 3 1, hSet 3 2, hSet 3 3,
       hSet 4 0, hSet 4 1, hSet 4 2, hSet 4 3, hSet 4 4, hSet 5 0, hSet 5 1, hSet 5 2, hSet 5 3, hSet 5 4, hSet 5 5⟩⟩

/-- General analytic evaluator for `restDerivTarget axis cfg` (ALL 6 axes, ALL `RestFormulaCfg`). -/
def evalRestDerivAJ (axis : Fin 6) (cfg : RestFormulaCfg) (sm : Nat) (sq : List QR) (box : SBox56) : Option AJ :=
  let (s0, s1, s2, s3) := unpackSqrt4 sq
  let gQ := siPackQR56K cfg.gQ
  let g12 := siPackQR56K (cfg.gQ.mul ⟨1, 11⟩)
  let cB := siPackQR56K cfg.cB
  let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
  let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
  let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
  let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
  let Y0 := ziInfA y0 w0; let Y1 := ziInfA y1 w1; let Y2 := ziInfA y2 w2
  let Y3 := ziInfA y3 w3; let Y4 := ziInfA y4 w4; let Y5 := ziInfA y5 w5
  let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
  let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
  let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
  let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
  let S := siAddK (siAddK (siAddK x0 x1) x2) (siAddK (siAddK x3 x4) x5)
  let y10 := siDblK (siDblK (siMul56K Y1 Y0))
  let y20 := siDblK (siDblK (siMul56K Y2 Y0)); let y21 := siDblK (siDblK (siMul56K Y2 Y1))
  let y30 := siDblK (siDblK (siMul56K Y3 Y0)); let y31 := siDblK (siDblK (siMul56K Y3 Y1)); let y32 := siDblK (siDblK (siMul56K Y3 Y2))
  let y40 := siDblK (siDblK (siMul56K Y4 Y0)); let y41 := siDblK (siDblK (siMul56K Y4 Y1)); let y42 := siDblK (siDblK (siMul56K Y4 Y2)); let y43 := siDblK (siDblK (siMul56K Y4 Y3))
  let y50 := siDblK (siDblK (siMul56K Y5 Y0)); let y51 := siDblK (siDblK (siMul56K Y5 Y1)); let y52 := siDblK (siDblK (siMul56K Y5 Y2)); let y53 := siDblK (siDblK (siMul56K Y5 Y3)); let y54 := siDblK (siDblK (siMul56K Y5 Y4))
  let dx0 := mkDx0A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx1 := mkDx1A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx2 := mkDx2A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx3 := mkDx3A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx4 := mkDx4A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx5 := mkDx5A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let gety (k : Nat) := match k with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ => y5
  let getY (k : Nat) := match k with | 0 => Y0 | 1 => Y1 | 2 => Y2 | 3 => Y3 | 4 => Y4 | _ => Y5
  let getw (k : Nat) := match k with | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4 | _ => w5
  let getx (k : Nat) := match k with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5
  let getX (k : Nat) := match k with | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | _ => X5
  let getdx (k : Nat) := match k with | 0 => dx0 | 1 => dx1 | 2 => dx2 | 3 => dx3 | 4 => dx4 | _ => dx5
  let finOf (k : Nat) : Fin 6 := ⟨k % 6, Nat.mod_lt k (by decide)⟩
  let (opp, a1, a2, da1, da2, b1, b2, db1, db2) := schlafliAxisTable axis
  let ya := gety axis.val; let Ya := getY axis.val; let wa := getw axis.val
  let mulFace (k1 k2 : Nat) (sum : AJ) : Option AJ :=
    let (svb, spb) := aCalcVBPB box sum
    let (i0, i1, i2) :=
      if axis.val < k1 then if k1 < k2 then (axis.val, k1, k2) else (axis.val, k2, k1)
      else if k2 < k1 then (k2, k1, axis.val)
      else if axis.val < k2 then (k1, axis.val, k2) else (k1, k2, axis.val)
    Option.casesOn (invUps3 (getw i0) (getw i1) (getw i2)
      (gety i0) (gety i1) (gety i2) (getY i0) (getY i1) (getY i2)
      (getx i0) (getx i1) (getx i2) (getX i0) (getX i1) (getX i2)) none fun (inv, ivb, p0, p1, p2) =>
    match i0, i1, i2 with
    | 0, 1, 5 => some (mulAJ3_015 sum svb spb inv ivb p0 p1 p2)
    | 0, 2, 4 => some (mulAJ3_024 sum svb spb inv ivb p0 p1 p2)
    | 1, 2, 3 => some (mulAJ3_123 sum svb spb inv ivb p0 p1 p2)
    | _, _, _ => some (mulAJ3_345 sum svb spb inv ivb p0 p1 p2)
  let dxA := getdx axis.val
  let (dxA_vb, dxA_pb) := aCalcVBPB box dxA
  let tVol := aMulK (mulByYk axis.val Ya ya dxA dxA_vb dxA_pb) g12
  let tOpp := mkOppTermAJ cfg axis (finOf opp) ya Ya (gety opp) (getY opp) gQ cB
  let mkTerm (k dk : Nat) :=
    let (dvb, dpb) := aCalcVBPB box (getdx dk)
    mulDxBy2Term box cfg axis (finOf k) ya Ya wa (gety k) (getY k) (getw k) gQ cB (getdx dk) dvb dpb
  let sumA := aAdd (mkTerm a1 da1) (mkTerm a2 da2)
  let sumB := aAdd (mkTerm b1 db1) (mkTerm b2 db2)
  Option.casesOn (mulFace a1 a2 sumA) none fun fA =>
  Option.casesOn (mulFace b1 b2 sumB) none fun fB =>
  let alg := aSub (aSub (aAdd tVol tOpp) (aDbl fA)) (aDbl fB)
  let needSqrt := cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))
  if !needSqrt then some alg
  else
    let D := mkDeltaA y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
      dx0.v dx1.v dx2.v dx3.v dx4.v dx5.v
      y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
    Option.casesOn (aSqrt box s0 s1 s2 s3 D) none fun sD =>
    let (sD_vb, sD_pb) := aCalcVBPB box sD
    Option.casesOn
      (if !cfg.lmMask axis then some alg
       else
         Option.casesOn (evalDihMobius box axis.val ya Ya sD sD_vb sD_pb (getdx opp) sm) none fun dih =>
         let (dh_vb, dh_pb) := aCalcVBPB box dih
         some (aAdd alg (aMulK (aMulWith sD dih sD_vb sD_pb dh_vb dh_pb) (siMul56K aGchi1 (siNegK gQ)))))
      none fun acc =>
    if cfg.hasBump && (axis.val == 0 || axis.val == 3) then
      let coef := if axis.val == 0 then siNegK aCBump else aCBump
      let bV := siMul56K (siSubK (siMul56K ya aCHalf) aC63_50) coef
      let bG := siMul56K aCHalf coef
      let bVB := siMul56K (siSubK (siMul56K Ya aCHalf) aC63_50) coef
      let bt := match axis.val with
        | 0 => mulAJ1_0 sD sD_vb sD_pb bV bG bVB bG .zero
        | _ => mulAJ1_3 sD sD_vb sD_pb bV bG bVB bG .zero
      some (aAdd acc bt)
    else some acc

/-- General analytic evaluator for `restGamma4Target cfg` (ALL `RestFormulaCfg`). -/
def evalRestGamma4AJ (cfg : RestFormulaCfg) (sig : Nat) (sq : List QR) (box : SBox56) : Option AJ :=
  let (s0, s1, s2, s3) := unpackSqrt4 sq
  let gQ := siPackQR56K cfg.gQ
  let negG := siNegK gQ
  let g12 := siPackQR56K (cfg.gQ.mul ⟨1, 11⟩)
  let cB := siPackQR56K cfg.cB
  let cC := siPackQR56K cfg.cC
  let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
  let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
  let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
  let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
  let Y0 := ziInfA y0 w0; let Y1 := ziInfA y1 w1; let Y2 := ziInfA y2 w2
  let Y3 := ziInfA y3 w3; let Y4 := ziInfA y4 w4; let Y5 := ziInfA y5 w5
  let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
  let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
  let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
  let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
  let S := siAddK (siAddK (siAddK x0 x1) x2) (siAddK (siAddK x3 x4) x5)
  let y10 := siDblK (siDblK (siMul56K Y1 Y0))
  let y20 := siDblK (siDblK (siMul56K Y2 Y0)); let y21 := siDblK (siDblK (siMul56K Y2 Y1))
  let y30 := siDblK (siDblK (siMul56K Y3 Y0)); let y31 := siDblK (siDblK (siMul56K Y3 Y1)); let y32 := siDblK (siDblK (siMul56K Y3 Y2))
  let y40 := siDblK (siDblK (siMul56K Y4 Y0)); let y41 := siDblK (siDblK (siMul56K Y4 Y1)); let y42 := siDblK (siDblK (siMul56K Y4 Y2)); let y43 := siDblK (siDblK (siMul56K Y4 Y3))
  let y50 := siDblK (siDblK (siMul56K Y5 Y0)); let y51 := siDblK (siDblK (siMul56K Y5 Y1)); let y52 := siDblK (siDblK (siMul56K Y5 Y2)); let y53 := siDblK (siDblK (siMul56K Y5 Y3)); let y54 := siDblK (siDblK (siMul56K Y5 Y4))
  let dx0 := mkDx0A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx1 := mkDx1A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx2 := mkDx2A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx3 := mkDx3A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx4 := mkDx4A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let dx5 := mkDx5A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  let D := mkDeltaA y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    dx0.v dx1.v dx2.v dx3.v dx4.v dx5.v
    y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  Option.casesOn (aSqrt box s0 s1 s2 s3 D) none fun sD =>
  let (sD_vb, sD_pb) := aCalcVBPB box sD
  let addTerm (k : Fin 6) (yk Yk : SI) (dxOpp : AJ) (acc : AJ) : Option AJ :=
    let sm := (sig / (Nat.pow 4 k.val)) % 4
    Option.casesOn (evalDihMobius box k.val yk Yk sD sD_vb sD_pb dxOpp sm) none fun dih =>
    let wJet : AJ :=
      if !cfg.lmMask k then
        let c0 := siMul56K a4Mm1Pi negG
        let c := if k.val == 0 && cfg.cB.n != 0 then siAddK c0 cB else c0
        aMulK dih c
      else
        let c0 := siMul56K (siAddK aGchi0 (siMul56K yk aGchi1)) negG
        let c := if k.val == 0 && cfg.cB.n != 0 then siAddK c0 cB else c0
        let cg := siMul56K aGchi1 negG
        let c0B := siMul56K (siAddK aGchi0 (siMul56K Yk aGchi1)) negG
        let cB' := if k.val == 0 && cfg.cB.n != 0 then siAddK c0B cB else c0B
        let (dh_vb, dh_pb) := aCalcVBPB box dih
        match k.val with
        | 0 => mulAJ1_0 dih dh_vb dh_pb c cg cB' cg .zero
        | 1 => mulAJ1_1 dih dh_vb dh_pb c cg cB' cg .zero
        | 2 => mulAJ1_2 dih dh_vb dh_pb c cg cB' cg .zero
        | 3 => mulAJ1_3 dih dh_vb dh_pb c cg cB' cg .zero
        | 4 => mulAJ1_4 dih dh_vb dh_pb c cg cB' cg .zero
        | _ => mulAJ1_5 dih dh_vb dh_pb c cg cB' cg .zero
    some (aAdd acc wJet)
  let sDg := aMulK sD g12
  let acc0 : AJ := ⟨siAddK sDg.v (siMul56K a8Mm1 gQ), sDg.g, sDg.h⟩
  Option.casesOn (addTerm 0 y0 Y0 dx3 acc0) none fun a0 =>
  Option.casesOn (addTerm 1 y1 Y1 dx4 a0) none fun a1 =>
  Option.casesOn (addTerm 2 y2 Y2 dx5 a1) none fun a2 =>
  Option.casesOn (addTerm 3 y3 Y3 dx0 a2) none fun a3 =>
  Option.casesOn (addTerm 4 y4 Y4 dx1 a3) none fun a4 =>
  Option.casesOn (addTerm 5 y5 Y5 dx2 a4) none fun a5 =>
  let a6 : AJ :=
    if !cfg.hasBump then a5
    else
      let d0 := siSubK (siMul56K y0 aCHalf) aC63_50
      let d3 := siSubK (siMul56K y3 aCHalf) aC63_50
      let bv := siMul56K (siSubK (siMul56K d3 d3) (siMul56K d0 d0)) aCBump
      let bg0 := siNegK (siMul56K d0 aCBump)
      let bg3 := siMul56K d3 aCBump
      let bh := siMul56K aCHalf aCBump
      let g := a5.g; let h := a5.h
      ⟨siAddK a5.v bv, ⟨siAddK g.g0 bg0, g.g1, g.g2, siAddK g.g3 bg3, g.g4, g.g5⟩,
       ⟨siSubK h.h00 bh, h.h10, h.h11, h.h20, h.h21, h.h22,
        h.h30, h.h31, h.h32, siAddK h.h33 bh,
        h.h40, h.h41, h.h42, h.h43, h.h44,
        h.h50, h.h51, h.h52, h.h53, h.h54, h.h55⟩⟩
  let out : AJ := if cfg.cC.n == 0 then a6 else ⟨siAddK a6.v cC, a6.g, a6.h⟩
  some out

/-- Ball-augmented `gamma4` for `GLFVCVK4` Part E1. -/
def evalRestGamma4BallAJ (cfg : RestFormulaCfg) (cBall : QR) (sig : Nat) (sq : List QR) (box : SBox56) : Option AJ :=
  Option.casesOn (evalRestGamma4AJ cfg sig sq box) none fun g4 =>
  let cb := siPackQR56K cBall
  let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
  let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
  let d1 := siSubK y1 aCTwo; let d2 := siSubK y2 aCTwo; let d3 := siSubK y3 aCTwo
  let d4 := siSubK y4 aCTwo; let d5 := siSubK y5 aCTwo
  let sumSq := siAddK (siAddK (siAddK (siMul56K d1 d1) (siMul56K d2 d2)) (siMul56K d3 d3))
                      (siAddK (siMul56K d4 d4) (siMul56K d5 d5))
  let bd := siSubK (siMul56K (siSubK aC2hP y0) (siSubK y0 aC2hMHi)) sumSq
  let bv := siMul56K bd cb
  let bg0 := siMul56K (siSubK (siAddK aC2hP aC2hMHi) (siDblK y0)) cb
  let neg2cb := siNegK (siDblK cb)
  let g := g4.g; let h := g4.h
  some ⟨siAddK g4.v bv,
    ⟨siAddK g.g0 bg0, siAddK g.g1 (siMul56K d1 neg2cb), siAddK g.g2 (siMul56K d2 neg2cb),
     siAddK g.g3 (siMul56K d3 neg2cb), siAddK g.g4 (siMul56K d4 neg2cb), siAddK g.g5 (siMul56K d5 neg2cb)⟩,
    ⟨siAddK h.h00 neg2cb, h.h10, siAddK h.h11 neg2cb, h.h20, h.h21, siAddK h.h22 neg2cb,
     h.h30, h.h31, h.h32, siAddK h.h33 neg2cb, h.h40, h.h41, h.h42, h.h43, siAddK h.h44 neg2cb,
     h.h50, h.h51, h.h52, h.h53, h.h54, siAddK h.h55 neg2cb⟩⟩

/-- Ball-augmented Schläfli derivative for `GLFVCVK4` Part E1. -/
def evalRestDerivBallAJ (axis : Fin 6) (cfg : RestFormulaCfg) (cBall : QR) (sm : Nat) (sq : List QR) (box : SBox56) : Option AJ :=
  let (s0, s1, s2, s3) := unpackSqrt4 sq
  Option.casesOn (evalRestDerivAJ axis cfg sm sq box) none fun drv =>
  let y0 := box.c.c0; let y1 := box.c.c1; let y2 := box.c.c2
  let y3 := box.c.c3; let y4 := box.c.c4; let y5 := box.c.c5
  let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
  let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
  let Y0 := ziInfA y0 w0; let Y1 := ziInfA y1 w1; let Y2 := ziInfA y2 w2
  let Y3 := ziInfA y3 w3; let Y4 := ziInfA y4 w4; let Y5 := ziInfA y5 w5
  let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
  let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
  let X0 := siMul56K Y0 Y0; let X1 := siMul56K Y1 Y1; let X2 := siMul56K Y2 Y2
  let X3 := siMul56K Y3 Y3; let X4 := siMul56K Y4 Y4; let X5 := siMul56K Y5 Y5
  let S := siAddK (siAddK (siAddK x0 x1) x2) (siAddK (siAddK x3 x4) x5)
  let y10 := siDblK (siDblK (siMul56K Y1 Y0))
  let y20 := siDblK (siDblK (siMul56K Y2 Y0)); let y21 := siDblK (siDblK (siMul56K Y2 Y1))
  let y30 := siDblK (siDblK (siMul56K Y3 Y0)); let y31 := siDblK (siDblK (siMul56K Y3 Y1)); let y32 := siDblK (siDblK (siMul56K Y3 Y2))
  let y40 := siDblK (siDblK (siMul56K Y4 Y0)); let y41 := siDblK (siDblK (siMul56K Y4 Y1)); let y42 := siDblK (siDblK (siMul56K Y4 Y2)); let y43 := siDblK (siDblK (siMul56K Y4 Y3))
  let y50 := siDblK (siDblK (siMul56K Y5 Y0)); let y51 := siDblK (siDblK (siMul56K Y5 Y1)); let y52 := siDblK (siDblK (siMul56K Y5 Y2)); let y53 := siDblK (siDblK (siMul56K Y5 Y3)); let y54 := siDblK (siDblK (siMul56K Y5 Y4))
  let dx0v := mkDxV x3 x2 x4 x0 x5 x1 S; let dx1v := mkDxV x4 x0 x5 x1 x3 x2 S
  let dx2v := mkDxV x5 x0 x4 x2 x3 x1 S; let dx3v := mkDxV x0 x1 x2 x3 x4 x5 S
  let dx4v := mkDxV x1 x2 x0 x4 x5 x3 S; let dx5v := mkDxV x2 x0 x1 x5 x3 x4 S
  let D := mkDeltaA y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
    dx0v dx1v dx2v dx3v dx4v dx5v y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54
  Option.casesOn (aSqrt box s0 s1 s2 s3 D) none fun sD =>
  let (sD_vb, sD_pb) := aCalcVBPB box sD
  let c2b := siPackQR56K (cBall.mul ⟨2, 0⟩)
  let ya := match axis.val with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ => y5
  let Ya := match axis.val with | 0 => Y0 | 1 => Y1 | 2 => Y2 | 3 => Y3 | 4 => Y4 | _ => Y5
  let bv := siMul56K (siSubK ya aCTwo) c2b
  let bVB := siMul56K (siSubK Ya aCTwo) c2b
  let pen := match axis.val with
    | 0 => mulAJ1_0 sD sD_vb sD_pb bv c2b bVB c2b .zero
    | 1 => mulAJ1_1 sD sD_vb sD_pb bv c2b bVB c2b .zero
    | 2 => mulAJ1_2 sD sD_vb sD_pb bv c2b bVB c2b .zero
    | 3 => mulAJ1_3 sD sD_vb sD_pb bv c2b bVB c2b .zero
    | 4 => mulAJ1_4 sD sD_vb sD_pb bv c2b bVB c2b .zero
    | _ => mulAJ1_5 sD sD_vb sD_pb bv c2b bVB c2b .zero
  some (aSub drv pen)

/-! ## 7. Spec Descriptor & Drop-In `checkRestTreeAnalytic56` -/

inductive RestAnalyticSpec where
  | gamma4 (cfg : RestFormulaCfg)
  | deriv (axis : Fin 6) (cfg : RestFormulaCfg)
  | gamma4Ball (cfg : RestFormulaCfg) (cBall : QR)
  | derivBall (axis : Fin 6) (cfg : RestFormulaCfg) (cBall : QR)
  | dag (mk : Nat → List QR → List (NNode 6))

def RestAnalyticSpec.eval (sp : RestAnalyticSpec) (tags : Nat) (sqrts : List QR) (box : SBox56) :
    Option SJet56 :=
  match sp with
  | .gamma4 cfg => Option.map (ajToSJet box) (evalRestGamma4AJ cfg tags sqrts box)
  | .deriv axis cfg => Option.map (ajToSJet box) (evalRestDerivAJ axis cfg tags sqrts box)
  | .gamma4Ball cfg cBall => Option.map (ajToSJet box) (evalRestGamma4BallAJ cfg cBall tags sqrts box)
  | .derivBall axis cfg cBall => Option.map (ajToSJet box) (evalRestDerivBallAJ axis cfg cBall tags sqrts box)
  | .dag mk => sEvalRoot56 true oxLit7S56 box (mk tags sqrts)

def checkRestLeafAnalytic56 (sp : RestAnalyticSpec) (cur : CBox6) : RestTree → Bool
  | .k2t tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sp.eval tags sqrts box with
         | some root => sSlackOk56 box root
         | none => false)
  | .quad tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sp.eval tags sqrts box with
         | some root => sCheckQuadCert56 box root
         | none => false)
  | .dualChol tags sqrts lam =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sp.eval tags sqrts box with
         | some root => sCheckDualChol56 box root lam
         | none => false)
  | _ => false

def checkRestMonoStepAnalytic56 (sp : RestAnalyticSpec)
    (cur : CBox6) (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur
     match sp.eval tags sqrts box with
     | some root => sCheckMonoDir56 box root dim toHi
     | none => false)

def checkRestConcaveStepAnalytic56 (sp : RestAnalyticSpec)
    (cur : CBox6) (dim : Fin 6) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur
     match sp.eval tags sqrts box with
     | some root => sCheckConcave56 box root dim
     | none => false)

def checkRestTreeAnalytic56
    (specs : List RestAnalyticSpec)
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind) : CBox6 → RestTree → Bool
  | cur, .k2t tags sqrts =>
      match specs[0]? with
      | some sp => checkRestLeafAnalytic56 sp cur (.k2t tags sqrts)
      | none => false
  | cur, .quad tags sqrts =>
      match specs[0]? with
      | some sp => checkRestLeafAnalytic56 sp cur (.quad tags sqrts)
      | none => false
  | cur, .dualChol tags sqrts lam =>
      match specs[0]? with
      | some sp => checkRestLeafAnalytic56 sp cur (.dualChol tags sqrts lam)
      | none => false
  | cur, .disj dagIdx leaf =>
      match specs[dagIdx]? with
      | some sp => checkRestLeafAnalytic56 sp cur leaf
      | none => false
  | cur, .corner cg =>
      memCornerGuard cgs cg && boxValidB cur.lo cur.hi && checkCornerGuardB cg cur
  | cur, .ord a b =>
      memOrdGuard ords a b && checkOrdGuardB a b cur
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkRestTreeAnalytic56 specs cgs ords symGrp (boxSplitLeft cur dim cut) l &&
      checkRestTreeAnalytic56 specs cgs ords symGrp (boxSplitRight cur dim cut) r
  | cur, .v4Split t0000 t0001 t0011 t0101 t0110 t0111 t1111 =>
      (symGrp == .v4) && boxValidB cur.lo cur.hi && boxV4SymB cur &&
      checkRestTreeAnalytic56 specs cgs ords symGrp (boxSplitV4 cur false false false false) t0000 &&
      checkRestTreeAnalytic56 specs cgs ords symGrp (boxSplitV4 cur false false false true)  t0001 &&
      checkRestTreeAnalytic56 specs cgs ords symGrp (boxSplitV4 cur false false true  true)  t0011 &&
      checkRestTreeAnalytic56 specs cgs ords symGrp (boxSplitV4 cur false true  false true)  t0101 &&
      checkRestTreeAnalytic56 specs cgs ords symGrp (boxSplitV4 cur false true  true  false) t0110 &&
      checkRestTreeAnalytic56 specs cgs ords symGrp (boxSplitV4 cur false true  true  true)  t0111 &&
      checkRestTreeAnalytic56 specs cgs ords symGrp (boxSplitV4 cur true  true  true  true)  t1111
  | cur, .z2Split mode t00 t01 t11 =>
      let (ia, ib) := mode.pair
      mode.allowedIn symGrp && boxValidB cur.lo cur.hi && boxPermSymB mode.perm cur &&
      checkRestTreeAnalytic56 specs cgs ords symGrp (boxSplitPair cur ia ib false false) t00 &&
      checkRestTreeAnalytic56 specs cgs ords symGrp (boxSplitPair cur ia ib false true)  t01 &&
      checkRestTreeAnalytic56 specs cgs ords symGrp (boxSplitPair cur ia ib true  true)  t11
  | cur, .monoPin dim toHi tags sqrts child =>
      match specs, cgs, ords with
      | [sp], [], [] =>
          if checkRestMonoStepAnalytic56 sp cur dim toHi tags sqrts then
            checkRestTreeAnalytic56 [sp] [] [] symGrp (boxPinFace cur dim toHi) child
          else false
      | _, _, _ => false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match specs, cgs, ords with
      | [sp], [], [] =>
          if checkRestConcaveStepAnalytic56 sp cur dim tags sqrts then
            checkRestTreeAnalytic56 [sp] [] [] symGrp (boxPinFace cur dim false) loChild &&
            checkRestTreeAnalytic56 [sp] [] [] symGrp (boxPinFace cur dim true)  hiChild
          else false
      | _, _, _ => false

/-! ## 8. Micro-Batching Composition Lemmas (Pure `Init`, Zero Mathlib) -/

theorem checkRestTreeAnalytic56_bisect_eq
    {specs : List RestAnalyticSpec}
    {cgs : List CornerGuardKind} {ords : List (Fin 6 × Fin 6)} {symGrp : SymGroupKind}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : RestTree}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkRestTreeAnalytic56 specs cgs ords symGrp bL l = true)
    (hr : checkRestTreeAnalytic56 specs cgs ords symGrp bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkRestTreeAnalytic56 specs cgs ords symGrp cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkRestTreeAnalytic56, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkRestTreeAnalytic56_v4Split_eq
    {specs : List RestAnalyticSpec}
    {cgs : List CornerGuardKind} {ords : List (Fin 6 × Fin 6)} {symGrp : SymGroupKind}
    {cur : CBox6} {t0 t1 t2 t3 t4 t5 t6 : RestTree}
    (b0 b1 b2 b3 b4 b5 b6 : CBox6)
    (hpre : ((symGrp == .v4) && boxValidB cur.lo cur.hi && boxV4SymB cur) = true)
    (h0 : checkRestTreeAnalytic56 specs cgs ords symGrp b0 t0 = true)
    (h1 : checkRestTreeAnalytic56 specs cgs ords symGrp b1 t1 = true)
    (h2 : checkRestTreeAnalytic56 specs cgs ords symGrp b2 t2 = true)
    (h3 : checkRestTreeAnalytic56 specs cgs ords symGrp b3 t3 = true)
    (h4 : checkRestTreeAnalytic56 specs cgs ords symGrp b4 t4 = true)
    (h5 : checkRestTreeAnalytic56 specs cgs ords symGrp b5 t5 = true)
    (h6 : checkRestTreeAnalytic56 specs cgs ords symGrp b6 t6 = true)
    (hb0 : b0 = boxSplitV4 cur false false false false := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb1 : b1 = boxSplitV4 cur false false false true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb2 : b2 = boxSplitV4 cur false false true  true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb3 : b3 = boxSplitV4 cur false true  false true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb4 : b4 = boxSplitV4 cur false true  true  false := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb5 : b5 = boxSplitV4 cur false true  true  true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb6 : b6 = boxSplitV4 cur true  true  true  true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkRestTreeAnalytic56 specs cgs ords symGrp cur (.v4Split t0 t1 t2 t3 t4 t5 t6) = true := by
  subst hb0; subst hb1; subst hb2; subst hb3; subst hb4; subst hb5; subst hb6
  simp only [checkRestTreeAnalytic56, Bool.and_eq_true] at hpre ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨hpre, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

theorem checkRestTreeAnalytic56_z2Split_eq
    {specs : List RestAnalyticSpec}
    {cgs : List CornerGuardKind} {ords : List (Fin 6 × Fin 6)} {symGrp : SymGroupKind}
    {cur : CBox6} {mode : Z2SplitMode} {t00 t01 t11 : RestTree}
    (b00 b01 b11 : CBox6)
    (hpre : (mode.allowedIn symGrp && boxValidB cur.lo cur.hi && boxPermSymB mode.perm cur) = true)
    (h00 : checkRestTreeAnalytic56 specs cgs ords symGrp b00 t00 = true)
    (h01 : checkRestTreeAnalytic56 specs cgs ords symGrp b01 t01 = true)
    (h11 : checkRestTreeAnalytic56 specs cgs ords symGrp b11 t11 = true)
    (hb00 : b00 = boxSplitPair cur mode.pair.1 mode.pair.2 false false := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb01 : b01 = boxSplitPair cur mode.pair.1 mode.pair.2 false true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb11 : b11 = boxSplitPair cur mode.pair.1 mode.pair.2 true  true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkRestTreeAnalytic56 specs cgs ords symGrp cur (.z2Split mode t00 t01 t11) = true := by
  subst hb00; subst hb01; subst hb11
  simp only [checkRestTreeAnalytic56, Bool.and_eq_true] at hpre ⊢
  exact ⟨⟨⟨hpre, h00⟩, h01⟩, h11⟩

theorem checkRestTreeAnalytic56_monoPin_eq
    {sp : RestAnalyticSpec} {symGrp : SymGroupKind}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool}
    {tags : Nat} {sqrts : List QR} {child : RestTree}
    (bC : CBox6)
    (hstep : checkRestMonoStepAnalytic56 sp cur dim toHi tags sqrts = true)
    (hch : checkRestTreeAnalytic56 [sp] [] [] symGrp bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkRestTreeAnalytic56 [sp] [] [] symGrp cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC
  unfold checkRestTreeAnalytic56; dsimp only
  rw [ite_eq_left hstep]; exact hch

theorem checkRestTreeAnalytic56_concaveSplit_eq
    {sp : RestAnalyticSpec} {symGrp : SymGroupKind}
    {cur : CBox6} {dim : Fin 6}
    {tags : Nat} {sqrts : List QR} {loChild hiChild : RestTree}
    (bLo bHi : CBox6)
    (hstep : checkRestConcaveStepAnalytic56 sp cur dim tags sqrts = true)
    (hlo : checkRestTreeAnalytic56 [sp] [] [] symGrp bLo loChild = true)
    (hhi : checkRestTreeAnalytic56 [sp] [] [] symGrp bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkRestTreeAnalytic56 [sp] [] [] symGrp cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi
  unfold checkRestTreeAnalytic56; dsimp only
  rw [ite_eq_left hstep]; simp only [Bool.and_eq_true]
  exact ⟨hlo, hhi⟩

end Kepler.Nli.Engines.RestCompact
