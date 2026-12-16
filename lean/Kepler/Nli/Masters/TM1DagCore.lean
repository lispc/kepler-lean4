/-
Kepler.Nli.Masters.TM1DagCore — Zero-Mathlib `FlatCore` DAG Builders for TM1 (`M_T11_BOXB13`: 13 -> 1).
Exact node-for-node mirror of `gen_tm1_seeds.py` and `gen_tm1_secondary.py`.
Imports ONLY `Kepler.Nli.Masters.RestDagCore` (pure `Init`, zero Mathlib).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Masters.RestDagCore

@[expose] public section

namespace Kepler.Nli.Masters

open OxI
open Kepler.Nli.Engines.OxCompact (vec6)
open Kepler.Nli.Engines.LpCompact (lpPreludeNodes lpDeltaBlock mkEulerTaumNodes mkEulerTaumAdapter)

set_option autoImplicit false

/-- Rational polynomial entry for 3D `P_3D(u1, u2, u3)` (`(a, b, c, coeff)`). -/
abbrev Mono3Entry := Nat × Nat × Nat × QR

/-- Rational polynomial entry for 5D `Q5(u1, u2, u3, u5, u6)` (`(e1, e2, e3, e5, e6, coeff)`). -/
abbrev Q5Entry := Nat × Nat × Nat × Nat × Nat × QR

/-- Helper: integer power `u^e` (`e ∈ {0..4}`) given precomputed `(u, u^2, u^3, u^4)`. -/
def powSel (p1 p2 p3 p4 : Nat) : Nat → Option Nat
  | 1 => some p1
  | 2 => some p2
  | 3 => some p3
  | 4 => some p4
  | _ => none

/-- Exact `P_3D(y1, y2, y3)` in `u_i = (50/13) * (y_i - 113/50)`. -/
def buildPoly3DM (mono3 : List Mono3Entry) : DagM Nat := do
  let cMid ← dRat (mkQR 113 50)
  let cInvR ← dRat (mkQR 50 13)
  let mkU (yi : Nat) : DagM (Nat × Nat × Nat × Nat) := do
    let d ← dSub yi cMid
    let u ← dMul cInvR d
    let u2 ← dMul u u
    let u3 ← dMul u2 u
    let u4 ← dMul u2 u2
    pure (u, u2, u3, u4)
  let p0 ← mkU 0
  let p1 ← mkU 1
  let p2 ← mkU 2
  let mut acc : Option Nat := none
  for (a, b, c, cq) in mono3 do
    if cq.n != 0 then
      let mut term ← dRat cq
      if let some pa := powSel p0.1 p0.2.1 p0.2.2.1 p0.2.2.2 a then term ← dMul term pa
      if let some pb := powSel p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 b then term ← dMul term pb
      if let some pc := powSel p2.1 p2.2.1 p2.2.2.1 p2.2.2.2 c then term ← dMul term pc
      acc ← match acc with
        | none => pure (some term)
        | some prev => do let s ← dAdd prev term; pure (some s)
  match acc with
  | some r => pure r
  | none => pure idxC0

/-- Exact `Q5(i1, i2, i3, i5, i6)` in `(y1-2, y2-2, y3-2, y5-3.01, y6-3.01)`. -/
def buildQ5M (q5 : List Q5Entry) (i1 i2 i3 i5 i6 : Nat) : DagM Nat := do
  let c301 ← dRat (mkQR 301 100)
  let mkP (yi cLo : Nat) : DagM (Nat × Nat × Nat) := do
    let u ← dSub yi cLo
    let u2 ← dMul u u
    let u3 ← dMul u2 u
    pure (u, u2, u3)
  let p0 ← mkP i1 idxC2
  let p1 ← mkP i2 idxC2
  let p2 ← mkP i3 idxC2
  let p3 ← mkP i5 c301
  let p4 ← mkP i6 c301
  let psel (p : Nat × Nat × Nat) : Nat → Option Nat
    | 1 => some p.1 | 2 => some p.2.1 | 3 => some p.2.2 | _ => none
  let mut acc : Option Nat := none
  for (e1, e2, e3, e5, e6, cf) in q5 do
    if cf.n != 0 then
      let mut term ← dRat cf
      if let some v := psel p0 e1 then term ← dMul term v
      if let some v := psel p1 e2 then term ← dMul term v
      if let some v := psel p2 e3 then term ← dMul term v
      if let some v := psel p3 e5 then term ← dMul term v
      if let some v := psel p4 e6 then term ← dMul term v
      acc ← match acc with
        | none => pure (some term)
        | some prev => do let s ← dAdd prev term; pure (some s)
  match acc with
  | some r => pure r
  | none => pure idxC0

/-- Exact `∫_{3.01}^{i5Hi} Q5(i1, i2, i3, t, i6Fix) dt` in compact Horner form
(skipping `e6 > 0` when `i6Fix = none`, i.e., `y6 = 3.01`). -/
def buildIntQ5StepM (q5 : List Q5Entry) (i1 i2 i3 i5Hi : Nat) (i6Fix : Option Nat) : DagM Nat := do
  let c301 ← dRat (mkQR 301 100)
  let mkP (yi cLo : Nat) : DagM (Nat × Nat × Nat) := do
    let u ← dSub yi cLo
    let u2 ← dMul u u
    let u3 ← dMul u2 u
    pure (u, u2, u3)
  let p0 ← mkP i1 idxC2
  let p1 ← mkP i2 idxC2
  let p2 ← mkP i3 idxC2
  let tNode ← dSub i5Hi c301
  let p4Opt : Option (Nat × Nat × Nat) ← match i6Fix with
    | none => pure none
    | some j6 => pure (some (← mkP j6 c301))
  let psel (p : Nat × Nat × Nat) : Nat → Option Nat
    | 1 => some p.1 | 2 => some p.2.1 | 3 => some p.2.2 | _ => none
  let mut acc : Option Nat := none
  for e5 in [3, 2, 1, 0] do
    let mut bucket : Option Nat := none
    for (e1, e2, e3, me5, e6, cf) in q5 do
      if cf.n != 0 && me5 == e5 && (i6Fix.isSome || e6 == 0) then
        -- Exact cf / (e5 + 1)
        let cfDiv : QR := ⟨cf.n, (cf.d + 1) * (e5 + 1) - 1⟩
        let mut term ← dRat cfDiv
        if let some v := psel p0 e1 then term ← dMul term v
        if let some v := psel p1 e2 then term ← dMul term v
        if let some v := psel p2 e3 then term ← dMul term v
        if let some p4 := p4Opt then
          if let some v := psel p4 e6 then term ← dMul term v
        bucket ← match bucket with
          | none => pure (some term)
          | some prev => do let s ← dAdd prev term; pure (some s)
    acc ← match acc, bucket with
      | none, b => pure b
      | some a, none => do let s ← dMul a tNode; pure (some s)
      | some a, some b => do
          let atN ← dMul a tNode
          let s ← dAdd b atN
          pure (some s)
  match acc with
  | some a => dMul tNode a
  | none => pure idxC0

/-- Exact 0-`atan` algebraic lower bound `taum_lb = P_3D(y1,y2,y3) + int1(y5) + int2(y6)`. -/
def buildTaumLbM (mono3 : List Mono3Entry) (q5 : List Q5Entry) : DagM Nat := do
  let p3 ← buildPoly3DM mono3
  let int1 ← buildIntQ5StepM q5 0 1 2 4 none
  let int2 ← buildIntQ5StepM q5 0 2 1 5 (some 4)
  let s ← dAdd int1 int2
  dAdd p3 s

def buildDelta126H0M : DagM Nat := do
  let c4h02 ← dRat (mkQR 63504 10000)
  buildDeltaOnly (vec6 6 7 c4h02 idxC4 idxC4 11)

def buildDelta135H0M : DagM Nat := do
  let c4h02 ← dRat (mkQR 63504 10000)
  buildDeltaOnly (vec6 6 c4h02 8 idxC4 10 idxC4)

/-- `mu_y(a, b, c) = 0.012 + 0.07*(2.52 - a) + 0.01*(5.04 - b - c)`. -/
def buildMuYM (cConst : QR) (ib ic : Nat) : DagM Nat := do
  let c0 ← dRat cConst
  let c1 ← dRat (mkQR 1 100)
  let s ← dAdd ib ic
  let p ← dMul c1 s
  dSub c0 p

def buildMud126_2M : DagM Nat := do
  let d ← buildDeltaOnly (vec6 6 7 idxC4 idxC4 idxC4 11)
  let sd ← dSqrt d
  -- a = 2 => cConst = 0.012 + 0.07*0.52 + 0.01*5.04 = 988/10000 = 247/2500
  let mu ← buildMuYM (mkQR 247 2500) 0 1
  dMul mu sd

def buildMud135_2M : DagM Nat := do
  let d ← buildDeltaOnly (vec6 6 idxC4 8 idxC4 10 idxC4)
  let sd ← dSqrt d
  let mu ← buildMuYM (mkQR 247 2500) 0 2
  dMul mu sd

/-- Concave secant lower bound for `mud126_2h0` on `delta126_h0 ∈ [20, 260]` (0-`sqrt`!). -/
def buildMud126_2h0SecM : DagM Nat := do
  let d ← buildDelta126H0M
  let c20 ← dRat (mkQR 20 1)
  let dm20 ← dSub d c20
  let cSlope ← dRat (mkQR 97 2000)
  let prod ← dMul cSlope dm20
  let c447 ← dRat (mkQR 447 100)
  let sLb ← dAdd c447 prod
  -- a = 2.52 => cConst = 0.012 + 0.01*5.04 = 624/10000 = 39/625
  let mu ← buildMuYM (mkQR 39 625) 0 1
  dMul mu sLb

/-- Concave secant lower bound for `mud135_2h0` on `delta135_h0 ∈ [20, 260]` (0-`sqrt`!). -/
def buildMud135_2h0SecM : DagM Nat := do
  let d ← buildDelta135H0M
  let c20 ← dRat (mkQR 20 1)
  let dm20 ← dSub d c20
  let cSlope ← dRat (mkQR 97 2000)
  let prod ← dMul cSlope dm20
  let c447 ← dRat (mkQR 447 100)
  let sLb ← dAdd c447 prod
  let mu ← buildMuYM (mkQR 39 625) 0 2
  dMul mu sLb

/-- `flatTerm2(dVal, ixa, ixb, ixl)` = `(sol0 * 25/13) * (sqrt(edge2_flatD_x1) - 63/25)`.
When `secantY1 = true`, replaces `sqrt(x1) - 2.52` with the concave lower bound `(1/4)*(x1 - 6.3504)`
valid on `x1 ∈ [2.14, 6.3504]` (saves 1 `sqrt` so `B_1008` has only 3 `sqrt`s!). -/
def buildFlatTerm2M (dVal : QR) (ixa ixb ixl : Nat) (secantY1 : Bool := false) : DagM Nat := do
  let c8 ← dRat (mkQR 8 1)
  let c16 ← dRat (mkQR 16 1)
  let sab ← dAdd ixa ixb
  let sabl ← dSub sab ixl
  let sabl8 ← dAdd sabl c8
  let negB ← dMul ixl sabl8
  let sbl ← dAdd ixb ixl; let d1 ← dSub sbl ixa; let p1 ← dMul ixa d1; let ta ← dMul idxC4 p1
  let sal ← dAdd ixa ixl; let d2 ← dSub sal ixb; let p2 ← dMul ixb d2; let tb ← dMul idxC4 p2
  let pab ← dMul ixa ixb; let tab ← dMul pab ixl
  let t16 ← dMul c16 ixl
  let tabSum ← dAdd ta tb; let tneg ← dAdd tab t16
  let delta0 ← dSub tabSum tneg
  let cd ← dRat dVal
  let cNode ← dSub cd delta0
  let nb2 ← dMul negB negB
  let lc ← dMul ixl cNode; let c4lc ← dMul idxC4 lc
  let disc ← dSub nb2 c4lc
  let sDisc ← dSqrt disc
  let num ← dAdd negB sDisc
  let den ← dMul idxC2 ixl; let invDen ← dInv den
  let x1 ← dMul num invDen
  let dy ←
    if secantY1 then do
      let cQuarter ← dRat (mkQR 21 100)
      let c63504 ← dRat (mkQR 63504 10000)
      let dx ← dSub x1 c63504
      dMul cQuarter dx
    else do
      let y1 ← dSqrt x1
      let c63_25 ← dRat (mkQR 63 25)
      dSub y1 c63_25
  let c25_13 ← dRat (mkQR 25 13)
  let scale ← dMul idxSol0 c25_13
  dMul scale dy

/-- `(0.012 + 0.01*(5.04 - y1 - y3)) * 4.47 = 0.0624*4.47 - 0.0447*(y1 + y3)`. -/
def buildLin135M : DagM Nat := do
  -- 0.0624 * 4.47 = (39/625) * (447/100) = 17433 / 62500
  let c0 ← dRat (mkQR 17433 62500)
  let c1 ← dRat (mkQR 447 10000)
  let s ← dAdd 0 2
  let p ← dMul c1 s
  dSub c0 p

/-! ### Adapters for `checkLpTreeFlat56` -/

def zeroVec6 : Fin 6 → QR := vec6 qrZero qrZero qrZero qrZero qrZero qrZero

/-- `TM1 3D 3665`: `taum - 0.541 > 0` (reuses `mkEulerTaumNodes` with `sig ≤ 1` guard!). -/
def mkTm1_3665Adapter : Nat → List QR → List (NNode 6)
  | sig, [s0, s1, s2, s3] =>
      if 1 < sig then []
      else mkEulerTaumNodes qrZero (mkQR (-541) 1000) zeroVec6 sig s0 s1 s2 s3
  | _, _ => []

/-- `TM1 3D P_3D`: `taum - P_3D(y1, y2, y3) > 0` (extends `mkEulerTaumNodes` with `sig ≤ 1` guard!). -/
def mkTm1_TaumMinusP3DAdapter (mono3 : List Mono3Entry) : Nat → List QR → List (NNode 6)
  | sig, [s0, s1, s2, s3] =>
      if 1 < sig then []
      else
        let base := mkEulerTaumNodes qrZero qrZero zeroVec6 sig s0 s1 s2 s3
        runDagFrom base (fun taumIdx => do
          let p3 ← buildPoly3DM mono3
          dSub taumIdx p3) []
  | _, _ => []

/-- `TM1 Q5_slope`: `num1(rho2,rho3,rho1,xrr135,xrr126,xrr234)*y2*y5 - Q5*2*xrr135*(16-xrr135)*sqrt(deltaY) > 0`. -/
def mkTm1_Q5SlopeAdapter (q5 : List Q5Entry) : Nat → List QR → List (NNode 6)
  | _, [s0, s1, s2, s3] =>
      let base := lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24
      runDagFrom base (fun _ => do
        let sDelta : Nat := 45
        let xrrN (a b c : Nat) : DagM Nat := do
          let xa := 6 + a; let xb := 6 + b; let xc := 6 + c
          let sab ← dAdd xa xb; let d ← dSub sab xc; let num ← dMul idxC4 d
          let pab ← dMul a b; let ipab ← dInv pab; let q ← dMul num ipab
          let c8 ← dRat (mkQR 8 1)
          dSub c8 q
        let v4 ← xrrN 1 2 3
        let v5 ← xrrN 0 2 4
        let v6 ← xrrN 0 1 5
        let r1 ← dRho 0; let r2 ← dRho 1; let r3 ← dRho 2
        let c8 ← dRat (mkQR 8 1); let c16 ← dRat (mkQR 16 1)
        let v5sq ← dMul v5 v5; let p1 ← dMul v5sq r2
        let dv64 ← dSub v6 v4; let dr31 ← dSub r3 r1; let dprod ← dMul dv64 dr31; let p2 ← dMul c8 dprod
        let t16r2 ← dMul c16 r2
        let v6m8 ← dSub v6 c8; let tv6 ← dMul v6m8 r3
        let v4m8 ← dSub v4 c8; let tv4 ← dMul v4m8 r1
        let tv46 ← dAdd tv6 tv4; let qIn ← dAdd t16r2 tv46
        let p3 ← dMul v5 qIn
        let p12 ← dAdd p1 p2; let p123 ← dSub p12 p3
        let cNeg4 ← dRat (mkQR (-4) 1)
        let num1Val ← dMul cNeg4 p123
        let ny2 ← dMul num1Val 1; let lhs ← dMul ny2 4
        let q5Val ← buildQ5M q5 0 1 2 4 5
        let c16m ← dSub c16 v5; let d1 ← dMul c16m sDelta; let d2 ← dMul v5 d1; let den ← dMul idxC2 d2
        let rhs ← dMul q5Val den
        dSub lhs rhs) []
  | _, _ => []

def mkTm1_Q5PosAdapter (q5 : List Q5Entry) : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (buildQ5M q5 0 1 2 4 5) sqrts

def mkTm1_D126Gt0Adapter : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag buildDelta126H0M sqrts

def mkTm1_D126Lt0Adapter : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do let d ← buildDelta126H0M; dNeg d) sqrts

def mkTm1_D126Gt20Adapter : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do let d ← buildDelta126H0M; let c20 ← dRat (mkQR 20 1); dSub d c20) sqrts

def mkTm1_D126Lt20Adapter : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do let c20 ← dRat (mkQR 20 1); let d ← buildDelta126H0M; dSub c20 d) sqrts

def mkTm1_D135Gt20Adapter : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do let d ← buildDelta135H0M; let c20 ← dRat (mkQR 20 1); dSub d c20) sqrts

def mkTm1_D135Lt20Adapter : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do let c20 ← dRat (mkQR 20 1); let d ← buildDelta135H0M; dSub c20 d) sqrts

def mkTm1_D135Lt260Adapter : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do let c260 ← dRat (mkQR 260 1); let d ← buildDelta135H0M; dSub c260 d) sqrts

def mkTm1_5708MainAdapter (mono3 : List Mono3Entry) (q5 : List Q5Entry) : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do
    let lb ← buildTaumLbM mono3 q5
    let c ← dRat (mkQR 563 1000)
    dSub lb c) sqrts

def mkTm1_5546MainAdapter : Nat → List QR → List (NNode 6)
  | sig, s0 :: s1 :: s2 :: s3 :: rem =>
      if 1 < sig then []
      else
        let base := mkEulerTaumNodes qrZero (mkQR (-496) 1000) zeroVec6 sig s0 s1 s2 s3
        runDagFrom base (fun ti => do
          let ft ← buildFlatTerm2M qrZero 6 7 11
          dAdd ti ft) rem
  | _, _ => []

def mkTm1_7903MainAdapter (mono3 : List Mono3Entry) (q5 : List Q5Entry) : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do
    let lb ← buildTaumLbM mono3 q5
    let m ← buildMud126_2M
    let s1 ← dAdd lb m
    let s2 ← dSub s1 idxSol0
    let c ← dRat (mkQR 496 1000)
    dSub s2 c) sqrts

def mkTm1_2320MainAdapter (mono3 : List Mono3Entry) (q5 : List Q5Entry) : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do
    let lb ← buildTaumLbM mono3 q5
    let m ← buildMud135_2M
    let s1 ← dAdd lb m
    let s2 ← dSub s1 idxSol0
    let c ← dRat (mkQR 563 1000)
    dSub s2 c) sqrts

def mkTm1_7997MainAdapter (mono3 : List Mono3Entry) (q5 : List Q5Entry) : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do
    let lb ← buildTaumLbM mono3 q5
    let m1 ← buildMud126_2M
    let m2 ← buildMud135_2M
    let m12 ← dAdd m1 m2
    let s1 ← dAdd lb m12
    let twoSol ← dMul idxC2 idxSol0
    let s2 ← dSub s1 twoSol
    let c ← dRat (mkQR 616 1000)
    dSub s2 c) sqrts

def mkTm1_5429MainAdapter (mono3 : List Mono3Entry) (q5 : List Q5Entry) : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do
    let lb ← buildTaumLbM mono3 q5
    let m ← buildMud135_2M
    let s1 ← dAdd lb m
    let s2 ← dSub s1 idxSol0
    let c ← dRat (mkQR 616 1000)
    dSub s2 c) sqrts

def mkTm1_2565MainAdapter (mono3 : List Mono3Entry) (q5 : List Q5Entry) : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do
    let lb ← buildTaumLbM mono3 q5
    let ft ← buildFlatTerm2M qrZero 6 7 11
    let m ← buildMud135_2M
    let fm ← dAdd ft m
    let s1 ← dAdd lb fm
    let s2 ← dSub s1 idxSol0
    let c ← dRat (mkQR 616 1000)
    dSub s2 c) sqrts

def mkTm1_1948MainAdapter (mono3 : List Mono3Entry) (q5 : List Q5Entry) : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do
    let lb ← buildTaumLbM mono3 q5
    let ft ← buildFlatTerm2M qrZero 6 7 11
    let m ← buildMud135_2h0SecM
    let fm ← dAdd ft m
    let s1 ← dAdd lb fm
    let c ← dRat (mkQR 616 1000)
    dSub s1 c) sqrts

def mkTm1_8875MainAdapter (mono3 : List Mono3Entry) (q5 : List Q5Entry) : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do
    let lb ← buildTaumLbM mono3 q5
    let ft ← buildFlatTerm2M (mkQR 20 1) 6 8 10
    let ln ← buildLin135M
    let m ← buildMud126_2h0SecM
    let lm ← dAdd ln m
    let flm ← dAdd ft lm
    let s1 ← dAdd lb flm
    let c ← dRat (mkQR 616 1000)
    dSub s1 c) sqrts

def mkTm1_1586LbAdapter (mono3 : List Mono3Entry) (q5 : List Q5Entry) : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do
    let lb ← buildTaumLbM mono3 q5
    let ft ← buildFlatTerm2M (mkQR 20 1) 6 8 10
    let ln ← buildLin135M
    let fl ← dAdd ft ln
    let s1 ← dAdd lb fl
    let c ← dRat (mkQR 616 1000)
    dSub s1 c) sqrts

def mkTm1_1586ExactAdapter : Nat → List QR → List (NNode 6)
  | sig, s0 :: s1 :: s2 :: s3 :: rem =>
      if 1 < sig then []
      else
        let base := mkEulerTaumNodes qrZero (mkQR (-616) 1000) zeroVec6 sig s0 s1 s2 s3
        runDagFrom base (fun ti => do
          let ft ← buildFlatTerm2M (mkQR 20 1) 6 8 10
          let ln ← buildLin135M
          let fl ← dAdd ft ln
          dAdd ti fl) rem
  | _, _ => []

def mkTm1_1008MainAdapter (mono3 : List Mono3Entry) (q5 : List Q5Entry) : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag (do
    let lb ← buildTaumLbM mono3 q5
    let c705 ← dRat (mkQR 705 1000)
    let ft135 ← buildFlatTerm2M (mkQR 20 1) 6 8 10
    let sft135 ← dMul c705 ft135
    let ln ← buildLin135M
    let ft126 ← buildFlatTerm2M qrZero 6 7 11 true
    let lf ← dAdd ln ft126
    let s2 ← dAdd sft135 lf
    let s1 ← dAdd lb s2
    let c ← dRat (mkQR 616 1000)
    dSub s1 c) sqrts

end Kepler.Nli.Masters
