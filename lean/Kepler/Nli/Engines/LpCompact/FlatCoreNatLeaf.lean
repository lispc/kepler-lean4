/-
Kepler.Nli.Engines.LpCompact.FlatCoreNatLeaf — Zero-Mathlib Pure-`Nat` Leaf Evaluators.

Pure-`Nat` sign-magnitude (`SN`) implementations of `sCheckDualChol56`, `sCheckQuadCert56`,
and `sCheckMonoDir56` operating directly on `SBox56` and `SJet56` (ZERO `sJetToFlatJet6`,
ZERO `Int`, ZERO `List.finRange 6` foldls, single-pass symmetric off-diagonal & `Nat.shiftRight`).

Soundness is proved in `Kepler.Nli.Engines.LpCompact.FlatCoreNatLeafEq` and wired into
`Kepler.Nli.Engines.LpCompact.FlatCoreSound` and `Kepler.Nli.Engines.RestCompact.Flat56Sound`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCoreV2

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 400000

def sVecZeroN : SVec6 := ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩

/-! ## 1. Pure-`Nat` Sign-Magnitude Integer `SN` -/

inductive SN where
  | pos (n : Nat)
  | neg (n : Nat)

@[inline] def snZero : SN := .pos 0

@[inline] def snAdd : SN → SN → SN
  | .pos a, .pos b => .pos (Nat.add a b)
  | .neg a, .neg b => .neg (Nat.add a b)
  | .pos a, .neg b =>
    match Nat.ble b a with
    | true => .pos (Nat.sub a b)
    | false => .neg (Nat.sub b a)
  | .neg a, .pos b =>
    match Nat.ble a b with
    | true => .pos (Nat.sub b a)
    | false => .neg (Nat.sub a b)

@[inline] def snSub : SN → SN → SN
  | .pos a, .pos b =>
    match Nat.ble b a with
    | true => .pos (Nat.sub a b)
    | false => .neg (Nat.sub b a)
  | .neg a, .neg b =>
    match Nat.ble a b with
    | true => .pos (Nat.sub b a)
    | false => .neg (Nat.sub a b)
  | .pos a, .neg b => .pos (Nat.add a b)
  | .neg a, .pos b => .neg (Nat.add a b)

@[inline] def snMul : SN → SN → SN
  | .pos a, .pos b => .pos (Nat.mul a b)
  | .neg a, .neg b => .pos (Nat.mul a b)
  | .pos a, .neg b => .neg (Nat.mul a b)
  | .neg a, .pos b => .neg (Nat.mul a b)

@[inline] def snMulNat (x : SN) (k : Nat) : SN :=
  match x with
  | .pos a => .pos (Nat.mul a k)
  | .neg a => .neg (Nat.mul a k)

@[inline] def snAbs : SN → Nat
  | .pos a => a
  | .neg a => a

/-- Floor division `floor(x / d)` for `d > 0`. -/
def snFloorDivPos (x : SN) (d : Nat) : SN :=
  match x with
  | .pos a => .pos (Nat.div a d)
  | .neg a =>
    let q := Nat.div a d
    match Nat.beq (Nat.mod a d) 0 with
    | true => .neg q
    | false => .neg (Nat.add q 1)

/-- Floor division by `2^56`. -/
def snFloorShift56 (x : SN) : SN :=
  match x with
  | .pos a => .pos (Nat.shiftRight a 56)
  | .neg a =>
    let q := Nat.shiftRight a 56
    match Nat.beq (Nat.land a 72057594037927935) 0 with
    | true => .neg q
    | false => .neg (Nat.add q 1)

/-- Simultaneous `(floor(x / 2^28), ceil(x / 2^28))` in ONE shift. -/
def snFloorCeil28 (x : SN) : SN × SN :=
  match x with
  | .pos a =>
    let q := Nat.shiftRight a 28
    match Nat.beq (Nat.land a 268435455) 0 with
    | true => (.pos q, .pos q)
    | false => (.pos q, .pos (Nat.add q 1))
  | .neg a =>
    let q := Nat.shiftRight a 28
    match Nat.beq (Nat.land a 268435455) 0 with
    | true => (.neg q, .neg q)
    | false => (.neg (Nat.add q 1), .neg q)

/-- Simultaneous `(floor(x / 2^56), ceil(x / 2^56))` in ONE shift. -/
def snFloorCeil56 (x : SN) : SN × SN :=
  match x with
  | .pos a =>
    let q := Nat.shiftRight a 56
    match Nat.beq (Nat.land a 72057594037927935) 0 with
    | true => (.pos q, .pos q)
    | false => (.pos q, .pos (Nat.add q 1))
  | .neg a =>
    let q := Nat.shiftRight a 56
    match Nat.beq (Nat.land a 72057594037927935) 0 with
    | true => (.neg q, .neg q)
    | false => (.neg (Nat.add q 1), .neg q)

/-- `max 0 (a - b)` as `Nat`. -/
@[inline] def snSubPos (a b : SN) : Nat :=
  match snSub a b with
  | .pos n => n
  | .neg _ => 0

/-- `max 0 (max (target - sLo) (sHi - target))` as `Nat`. -/
def snBracketRes (target sLo sHi : SN) : Nat :=
  let d1 := snSubPos target sLo
  let d2 := snSubPos sHi target
  match Nat.ble d1 d2 with
  | true => d2
  | false => d1

@[inline] def snNatCeilDiv (a b : Nat) : Nat :=
  match Nat.beq a 0 with
  | true => 0
  | false => Nat.div (Nat.add (Nat.sub a 1) b) b

@[inline] def snNatCeilShift56 (a : Nat) : Nat :=
  match Nat.beq a 0 with
  | true => 0
  | false => Nat.add (Nat.shiftRight (Nat.sub a 1) 56) 1

@[inline] def snNatCeilShift113 (a : Nat) : Nat :=
  match Nat.beq a 0 with
  | true => 0
  | false => Nat.add (Nat.shiftRight (Nat.sub a 1) 113) 1

@[inline] def siLoSN : SI → SN
  | .zero => .pos 0
  | .pos a _ => .pos a
  | .neg a _ => .neg a
  | .mix a _ => .neg a

/-- Exact `(floor((lo + hi)/2), max (m - lo) (hi - m))` directly on `SI`. -/
def siMidRad : SI → SN × Nat
  | .zero => (.pos 0, 0)
  | .pos a b =>
    let m := Nat.shiftRight (Nat.add a b) 1
    let r := Nat.shiftRight (Nat.add (Nat.sub b a) 1) 1
    (.pos m, r)
  | .neg a b =>
    let m := Nat.shiftRight (Nat.add (Nat.add a b) 1) 1
    let r := Nat.shiftRight (Nat.add (Nat.sub a b) 1) 1
    (.neg m, r)
  | .mix a b =>
    let r := Nat.shiftRight (Nat.add (Nat.add a b) 1) 1
    match Nat.ble a b with
    | true => (.pos (Nat.shiftRight (Nat.sub b a) 1), r)
    | false => (.neg (Nat.shiftRight (Nat.add (Nat.sub a b) 1) 1), r)

def snSubT (a b : SN) (d : Nat) : SN :=
  snFloorShift56 (snMulNat (snMul a b) d)

@[inline] def snToPosNat? : SN → Option Nat
  | .pos n => match Nat.beq n 0 with | true => none | false => some n
  | .neg _ => none

/-! ## 2. Pure-`Nat` `sCheckDualChol56` Directly on `SBox56` + `SJet56` -/

def sCholCheckCosts
    (vLo : Nat)
    (act0 act1 act2 act3 act4 act5 : Bool)
    (w0 w1 w2 w3 w4 w5 : Nat)
    (lam0 lam1 lam2 lam3 lam4 lam5 : Nat)
    (a00 a11 a22 a33 a44 a55 : SN)
    (a10 a20 a21 a30 a31 a32 a40 a41 a42 a43 a50 a51 a52 a53 a54 : SN)
    (g0 g1 g2 g3 g4 g5 : SN)
    (rg0 rg1 rg2 rg3 rg4 rg5 : Nat)
    (d0 d1 d2 d3 d4 d5 : Nat)
    (l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 : SN)
    (y1 y2 y3 y4 y5 : SN)
    (p10L p10H p20L p20H p21L p21H p30L p30H p31L p31H p32L p32H
     p40L p40H p41L p41H p42L p42H p43L p43H
     p50L p50H p51L p51H p52L p52H p53L p53H p54L p54H : SN) : Bool :=
  let lin0 := match act0 with | true => snNatCeilShift56 (Nat.mul rg0 w0) | false => 0
  let lin1 := match act1 with
    | true =>
      let r := snBracketRes g1 (snAdd p10L y1) (snAdd p10H y1)
      snNatCeilShift56 (Nat.mul (Nat.add r rg1) w1)
    | false => 0
  let lin2 := match act2 with
    | true =>
      let r := snBracketRes g2 (snAdd (snAdd p20L p21L) y2) (snAdd (snAdd p20H p21H) y2)
      snNatCeilShift56 (Nat.mul (Nat.add r rg2) w2)
    | false => 0
  let lin3 := match act3 with
    | true =>
      let r := snBracketRes g3 (snAdd (snAdd (snAdd p30L p31L) p32L) y3)
        (snAdd (snAdd (snAdd p30H p31H) p32H) y3)
      snNatCeilShift56 (Nat.mul (Nat.add r rg3) w3)
    | false => 0
  let lin4 := match act4 with
    | true =>
      let r := snBracketRes g4 (snAdd (snAdd (snAdd (snAdd p40L p41L) p42L) p43L) y4)
        (snAdd (snAdd (snAdd (snAdd p40H p41H) p42H) p43H) y4)
      snNatCeilShift56 (Nat.mul (Nat.add r rg4) w4)
    | false => 0
  let lin5 := match act5 with
    | true =>
      let r := snBracketRes g5 (snAdd (snAdd (snAdd (snAdd (snAdd p50L p51L) p52L) p53L) p54L) y5)
        (snAdd (snAdd (snAdd (snAdd (snAdd p50H p51H) p52H) p53H) p54H) y5)
      snNatCeilShift56 (Nat.mul (Nat.add r rg5) w5)
    | false => 0
  let totLin := Nat.add (Nat.add (Nat.add lin0 lin1) (Nat.add lin2 lin3)) (Nat.add lin4 lin5)
  let q0 := match act0 with | true => let ay := snAbs g0; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d0) | false => 0
  let q1 := match act1 with | true => let ay := snAbs y1; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d1) | false => 0
  let q2 := match act2 with | true => let ay := snAbs y2; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d2) | false => 0
  let q3 := match act3 with | true => let ay := snAbs y3; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d3) | false => 0
  let q4 := match act4 with | true => let ay := snAbs y4; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d4) | false => 0
  let q5 := match act5 with | true => let ay := snAbs y5; snNatCeilDiv (Nat.mul ay ay) (Nat.mul 2 d5) | false => 0
  let totQ := Nat.add (Nat.add (Nat.add q0 q1) (Nat.add q2 q3)) (Nat.add q4 q5)
  match Nat.ble vLo (Nat.add totLin totQ) with
  | true => false
  | false =>
    let fcT (a b : SN) (d : Nat) : SN × SN := snFloorCeil56 (snMulNat (snMul a b) d)
    let fcL (a : SN) (d : Nat) : SN × SN := snFloorCeil28 (snMulNat a d)
    let r10 := match act1 with | true => (match act0 with | true => (let (lo, hi) := fcL l10 d0; snBracketRes a10 lo hi) | false => 0) | false => 0
    let r20 := match act2 with | true => (match act0 with | true => (let (lo, hi) := fcL l20 d0; snBracketRes a20 lo hi) | false => 0) | false => 0
    let r21 := match act2 with
      | true => match act1 with
        | true =>
          let (lo0, hi0) := match act0 with | true => fcT l20 l10 d0 | false => (snZero, snZero)
          let (lo1, hi1) := fcL l21 d1
          snBracketRes a21 (snAdd lo0 lo1) (snAdd hi0 hi1)
        | false => 0
      | false => 0
    let r30 := match act3 with | true => (match act0 with | true => (let (lo, hi) := fcL l30 d0; snBracketRes a30 lo hi) | false => 0) | false => 0
    let r31 := match act3 with
      | true => match act1 with
        | true =>
          let (lo0, hi0) := match act0 with | true => fcT l30 l10 d0 | false => (snZero, snZero)
          let (lo1, hi1) := fcL l31 d1
          snBracketRes a31 (snAdd lo0 lo1) (snAdd hi0 hi1)
        | false => 0
      | false => 0
    let r32 := match act3 with
      | true => match act2 with
        | true =>
          let (lo0, hi0) := match act0 with | true => fcT l30 l20 d0 | false => (snZero, snZero)
          let (lo1, hi1) := match act1 with | true => fcT l31 l21 d1 | false => (snZero, snZero)
          let (lo2, hi2) := fcL l32 d2
          snBracketRes a32 (snAdd (snAdd lo0 lo1) lo2) (snAdd (snAdd hi0 hi1) hi2)
        | false => 0
      | false => 0
    let r40 := match act4 with | true => (match act0 with | true => (let (lo, hi) := fcL l40 d0; snBracketRes a40 lo hi) | false => 0) | false => 0
    let r41 := match act4 with
      | true => match act1 with
        | true =>
          let (lo0, hi0) := match act0 with | true => fcT l40 l10 d0 | false => (snZero, snZero)
          let (lo1, hi1) := fcL l41 d1
          snBracketRes a41 (snAdd lo0 lo1) (snAdd hi0 hi1)
        | false => 0
      | false => 0
    let r42 := match act4 with
      | true => match act2 with
        | true =>
          let (lo0, hi0) := match act0 with | true => fcT l40 l20 d0 | false => (snZero, snZero)
          let (lo1, hi1) := match act1 with | true => fcT l41 l21 d1 | false => (snZero, snZero)
          let (lo2, hi2) := fcL l42 d2
          snBracketRes a42 (snAdd (snAdd lo0 lo1) lo2) (snAdd (snAdd hi0 hi1) hi2)
        | false => 0
      | false => 0
    let r43 := match act4 with
      | true => match act3 with
        | true =>
          let (lo0, hi0) := match act0 with | true => fcT l40 l30 d0 | false => (snZero, snZero)
          let (lo1, hi1) := match act1 with | true => fcT l41 l31 d1 | false => (snZero, snZero)
          let (lo2, hi2) := match act2 with | true => fcT l42 l32 d2 | false => (snZero, snZero)
          let (lo3, hi3) := fcL l43 d3
          snBracketRes a43 (snAdd (snAdd (snAdd lo0 lo1) lo2) lo3) (snAdd (snAdd (snAdd hi0 hi1) hi2) hi3)
        | false => 0
      | false => 0
    let r50 := match act5 with | true => (match act0 with | true => (let (lo, hi) := fcL l50 d0; snBracketRes a50 lo hi) | false => 0) | false => 0
    let r51 := match act5 with
      | true => match act1 with
        | true =>
          let (lo0, hi0) := match act0 with | true => fcT l50 l10 d0 | false => (snZero, snZero)
          let (lo1, hi1) := fcL l51 d1
          snBracketRes a51 (snAdd lo0 lo1) (snAdd hi0 hi1)
        | false => 0
      | false => 0
    let r52 := match act5 with
      | true => match act2 with
        | true =>
          let (lo0, hi0) := match act0 with | true => fcT l50 l20 d0 | false => (snZero, snZero)
          let (lo1, hi1) := match act1 with | true => fcT l51 l21 d1 | false => (snZero, snZero)
          let (lo2, hi2) := fcL l52 d2
          snBracketRes a52 (snAdd (snAdd lo0 lo1) lo2) (snAdd (snAdd hi0 hi1) hi2)
        | false => 0
      | false => 0
    let r53 := match act5 with
      | true => match act3 with
        | true =>
          let (lo0, hi0) := match act0 with | true => fcT l50 l30 d0 | false => (snZero, snZero)
          let (lo1, hi1) := match act1 with | true => fcT l51 l31 d1 | false => (snZero, snZero)
          let (lo2, hi2) := match act2 with | true => fcT l52 l32 d2 | false => (snZero, snZero)
          let (lo3, hi3) := fcL l53 d3
          snBracketRes a53 (snAdd (snAdd (snAdd lo0 lo1) lo2) lo3) (snAdd (snAdd (snAdd hi0 hi1) hi2) hi3)
        | false => 0
      | false => 0
    let r54 := match act5 with
      | true => match act4 with
        | true =>
          let (lo0, hi0) := match act0 with | true => fcT l50 l40 d0 | false => (snZero, snZero)
          let (lo1, hi1) := match act1 with | true => fcT l51 l41 d1 | false => (snZero, snZero)
          let (lo2, hi2) := match act2 with | true => fcT l52 l42 d2 | false => (snZero, snZero)
          let (lo3, hi3) := match act3 with | true => fcT l53 l43 d3 | false => (snZero, snZero)
          let (lo4, hi4) := fcL l54 d4
          snBracketRes a54 (snAdd (snAdd (snAdd (snAdd lo0 lo1) lo2) lo3) lo4)
            (snAdd (snAdd (snAdd (snAdd hi0 hi1) hi2) hi3) hi4)
        | false => 0
      | false => 0
    let sqC (l : SN) (d : Nat) : Nat := let a := snAbs l; snNatCeilShift56 (Nat.mul (Nat.mul a a) d)
    let sh0 := match act0 with
      | false => 0
      | true =>
        let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 w1) w0) (snNatCeilDiv (Nat.mul r20 w2) w0))
          (snNatCeilDiv (Nat.mul r30 w3) w0)) (snNatCeilDiv (Nat.mul r40 w4) w0)) (snNatCeilDiv (Nat.mul r50 w5) w0)
        let def0 := snSubPos (.pos (Nat.add d0 mOff)) a00
        snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam0 def0) w0) w0)
    let sh1 := match act1 with
      | false => 0
      | true =>
        let mDiag := Nat.add (match act0 with | true => sqC l10 d0 | false => 0) d1
        let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 w0) w1) (snNatCeilDiv (Nat.mul r21 w2) w1))
          (snNatCeilDiv (Nat.mul r31 w3) w1)) (snNatCeilDiv (Nat.mul r41 w4) w1)) (snNatCeilDiv (Nat.mul r51 w5) w1)
        let def1 := snSubPos (.pos (Nat.add mDiag mOff)) a11
        snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam1 def1) w1) w1)
    let sh2 := match act2 with
      | false => 0
      | true =>
        let mDiag := Nat.add (Nat.add (match act0 with | true => sqC l20 d0 | false => 0) (match act1 with | true => sqC l21 d1 | false => 0)) d2
        let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r20 w0) w2) (snNatCeilDiv (Nat.mul r21 w1) w2))
          (snNatCeilDiv (Nat.mul r32 w3) w2)) (snNatCeilDiv (Nat.mul r42 w4) w2)) (snNatCeilDiv (Nat.mul r52 w5) w2)
        let def2 := snSubPos (.pos (Nat.add mDiag mOff)) a22
        snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam2 def2) w2) w2)
    let sh3 := match act3 with
      | false => 0
      | true =>
        let mDiag := Nat.add (Nat.add (Nat.add (match act0 with | true => sqC l30 d0 | false => 0) (match act1 with | true => sqC l31 d1 | false => 0))
          (match act2 with | true => sqC l32 d2 | false => 0)) d3
        let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r30 w0) w3) (snNatCeilDiv (Nat.mul r31 w1) w3))
          (snNatCeilDiv (Nat.mul r32 w2) w3)) (snNatCeilDiv (Nat.mul r43 w4) w3)) (snNatCeilDiv (Nat.mul r53 w5) w3)
        let def3 := snSubPos (.pos (Nat.add mDiag mOff)) a33
        snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam3 def3) w3) w3)
    let sh4 := match act4 with
      | false => 0
      | true =>
        let mDiag := Nat.add (Nat.add (Nat.add (Nat.add (match act0 with | true => sqC l40 d0 | false => 0) (match act1 with | true => sqC l41 d1 | false => 0))
          (match act2 with | true => sqC l42 d2 | false => 0)) (match act3 with | true => sqC l43 d3 | false => 0)) d4
        let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r40 w0) w4) (snNatCeilDiv (Nat.mul r41 w1) w4))
          (snNatCeilDiv (Nat.mul r42 w2) w4)) (snNatCeilDiv (Nat.mul r43 w3) w4)) (snNatCeilDiv (Nat.mul r54 w5) w4)
        let def4 := snSubPos (.pos (Nat.add mDiag mOff)) a44
        snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam4 def4) w4) w4)
    let sh5 := match act5 with
      | false => 0
      | true =>
        let mDiag := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (match act0 with | true => sqC l50 d0 | false => 0) (match act1 with | true => sqC l51 d1 | false => 0))
          (match act2 with | true => sqC l52 d2 | false => 0)) (match act3 with | true => sqC l53 d3 | false => 0)) (match act4 with | true => sqC l54 d4 | false => 0)) d5
        let mOff := Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r50 w0) w5) (snNatCeilDiv (Nat.mul r51 w1) w5))
          (snNatCeilDiv (Nat.mul r52 w2) w5)) (snNatCeilDiv (Nat.mul r53 w3) w5)) (snNatCeilDiv (Nat.mul r54 w4) w5)
        let def5 := snSubPos (.pos (Nat.add mDiag mOff)) a55
        snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add lam5 def5) w5) w5)
    let totSh := Nat.add (Nat.add (Nat.add sh0 sh1) (Nat.add sh2 sh3)) (Nat.add sh4 sh5)
    Nat.ble (Nat.add (Nat.add (Nat.add totLin totSh) totQ) 1) vLo

def sCheckDualChol56 (box : SBox56) (root : SJet56) (lam1024 : Fin 6 → Nat) : Bool :=
  match root.val with
  | .pos vLo _ =>
    let act0 := box.a.a0; let act1 := box.a.a1; let act2 := box.a.a2
    let act3 := box.a.a3; let act4 := box.a.a4; let act5 := box.a.a5
    let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
    let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
    let g := match root with | .const _ => sVecZeroN | .lin _ g => g | .full _ g _ => g
    let e := match root with | .full _ _ e => e | _ => sHessZero
    let r012 := e.r012
    let r3 := match e.r3 with | some r => r | none => sRow3Zero
    let r4 := match e.r4 with | some r => r | none => sRow4Zero
    let r5 := match e.r5 with | some r => r | none => sRow5Zero
    let (a10, hr10) := match act1 with | true => (match act0 with | true => siMidRad r012.e10 | false => (snZero, 0)) | false => (snZero, 0)
    let (a20, hr20) := match act2 with | true => (match act0 with | true => siMidRad r012.e20 | false => (snZero, 0)) | false => (snZero, 0)
    let (a21, hr21) := match act2 with | true => (match act1 with | true => siMidRad r012.e21 | false => (snZero, 0)) | false => (snZero, 0)
    let (a30, hr30) := match act3 with | true => (match act0 with | true => siMidRad r3.e30 | false => (snZero, 0)) | false => (snZero, 0)
    let (a31, hr31) := match act3 with | true => (match act1 with | true => siMidRad r3.e31 | false => (snZero, 0)) | false => (snZero, 0)
    let (a32, hr32) := match act3 with | true => (match act2 with | true => siMidRad r3.e32 | false => (snZero, 0)) | false => (snZero, 0)
    let (a40, hr40) := match act4 with | true => (match act0 with | true => siMidRad r4.e40 | false => (snZero, 0)) | false => (snZero, 0)
    let (a41, hr41) := match act4 with | true => (match act1 with | true => siMidRad r4.e41 | false => (snZero, 0)) | false => (snZero, 0)
    let (a42, hr42) := match act4 with | true => (match act2 with | true => siMidRad r4.e42 | false => (snZero, 0)) | false => (snZero, 0)
    let (a43, hr43) := match act4 with | true => (match act3 with | true => siMidRad r4.e43 | false => (snZero, 0)) | false => (snZero, 0)
    let (a50, hr50) := match act5 with | true => (match act0 with | true => siMidRad r5.e50 | false => (snZero, 0)) | false => (snZero, 0)
    let (a51, hr51) := match act5 with | true => (match act1 with | true => siMidRad r5.e51 | false => (snZero, 0)) | false => (snZero, 0)
    let (a52, hr52) := match act5 with | true => (match act2 with | true => siMidRad r5.e52 | false => (snZero, 0)) | false => (snZero, 0)
    let (a53, hr53) := match act5 with | true => (match act3 with | true => siMidRad r5.e53 | false => (snZero, 0)) | false => (snZero, 0)
    let (a54, hr54) := match act5 with | true => (match act4 with | true => siMidRad r5.e54 | false => (snZero, 0)) | false => (snZero, 0)
    let off0 := match act0 with
      | false => 0
      | true => Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul hr10 w1) w0) (snNatCeilDiv (Nat.mul hr20 w2) w0))
        (snNatCeilDiv (Nat.mul hr30 w3) w0)) (snNatCeilDiv (Nat.mul hr40 w4) w0)) (snNatCeilDiv (Nat.mul hr50 w5) w0)
    let off1 := match act1 with
      | false => 0
      | true => Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul hr10 w0) w1) (snNatCeilDiv (Nat.mul hr21 w2) w1))
        (snNatCeilDiv (Nat.mul hr31 w3) w1)) (snNatCeilDiv (Nat.mul hr41 w4) w1)) (snNatCeilDiv (Nat.mul hr51 w5) w1)
    let off2 := match act2 with
      | false => 0
      | true => Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul hr20 w0) w2) (snNatCeilDiv (Nat.mul hr21 w1) w2))
        (snNatCeilDiv (Nat.mul hr32 w3) w2)) (snNatCeilDiv (Nat.mul hr42 w4) w2)) (snNatCeilDiv (Nat.mul hr52 w5) w2)
    let off3 := match act3 with
      | false => 0
      | true => Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul hr30 w0) w3) (snNatCeilDiv (Nat.mul hr31 w1) w3))
        (snNatCeilDiv (Nat.mul hr32 w2) w3)) (snNatCeilDiv (Nat.mul hr43 w4) w3)) (snNatCeilDiv (Nat.mul hr53 w5) w3)
    let off4 := match act4 with
      | false => 0
      | true => Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul hr40 w0) w4) (snNatCeilDiv (Nat.mul hr41 w1) w4))
        (snNatCeilDiv (Nat.mul hr42 w2) w4)) (snNatCeilDiv (Nat.mul hr43 w3) w4)) (snNatCeilDiv (Nat.mul hr54 w5) w4)
    let off5 := match act5 with
      | false => 0
      | true => Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul hr50 w0) w5) (snNatCeilDiv (Nat.mul hr51 w1) w5))
        (snNatCeilDiv (Nat.mul hr52 w2) w5)) (snNatCeilDiv (Nat.mul hr53 w3) w5)) (snNatCeilDiv (Nat.mul hr54 w4) w5)
    let lam0 := Nat.mul (lam1024 0) 70368744177664
    let lam1 := Nat.mul (lam1024 1) 70368744177664
    let lam2 := Nat.mul (lam1024 2) 70368744177664
    let lam3 := Nat.mul (lam1024 3) 70368744177664
    let lam4 := Nat.mul (lam1024 4) 70368744177664
    let lam5 := Nat.mul (lam1024 5) 70368744177664
    let a00 := match act0 with | true => snAdd (snSub (siLoSN r012.e00) (.pos off0)) (.pos lam0) | false => snZero
    let a11 := match act1 with | true => snAdd (snSub (siLoSN r012.e11) (.pos off1)) (.pos lam1) | false => snZero
    let a22 := match act2 with | true => snAdd (snSub (siLoSN r012.e22) (.pos off2)) (.pos lam2) | false => snZero
    let a33 := match act3 with | true => snAdd (snSub (siLoSN r3.e33) (.pos off3)) (.pos lam3) | false => snZero
    let a44 := match act4 with | true => snAdd (snSub (siLoSN r4.e44) (.pos off4)) (.pos lam4) | false => snZero
    let a55 := match act5 with | true => snAdd (snSub (siLoSN r5.e55) (.pos off5)) (.pos lam5) | false => snZero
    match (match act0 with | true => snToPosNat? a00 | false => some 1) with
    | none => false
    | some d0 =>
      let l10 := match act0 with | true => (match act1 with | true => snFloorDivPos (snMulNat a10 268435456) d0 | false => snZero) | false => snZero
      let l20 := match act0 with | true => (match act2 with | true => snFloorDivPos (snMulNat a20 268435456) d0 | false => snZero) | false => snZero
      let l30 := match act0 with | true => (match act3 with | true => snFloorDivPos (snMulNat a30 268435456) d0 | false => snZero) | false => snZero
      let l40 := match act0 with | true => (match act4 with | true => snFloorDivPos (snMulNat a40 268435456) d0 | false => snZero) | false => snZero
      let l50 := match act0 with | true => (match act5 with | true => snFloorDivPos (snMulNat a50 268435456) d0 | false => snZero) | false => snZero
      let d1s := match act1 with | true => snSub a11 (match act0 with | true => snSubT l10 l10 d0 | false => snZero) | false => .pos 1
      match (match act1 with | true => snToPosNat? d1s | false => some 1) with
      | none => false
      | some d1 =>
        let l21 := match act1 with | true => (match act2 with | true => snFloorDivPos (snMulNat (snSub a21 (match act0 with | true => snSubT l20 l10 d0 | false => snZero)) 268435456) d1 | false => snZero) | false => snZero
        let l31 := match act1 with | true => (match act3 with | true => snFloorDivPos (snMulNat (snSub a31 (match act0 with | true => snSubT l30 l10 d0 | false => snZero)) 268435456) d1 | false => snZero) | false => snZero
        let l41 := match act1 with | true => (match act4 with | true => snFloorDivPos (snMulNat (snSub a41 (match act0 with | true => snSubT l40 l10 d0 | false => snZero)) 268435456) d1 | false => snZero) | false => snZero
        let l51 := match act1 with | true => (match act5 with | true => snFloorDivPos (snMulNat (snSub a51 (match act0 with | true => snSubT l50 l10 d0 | false => snZero)) 268435456) d1 | false => snZero) | false => snZero
        let d2s := match act2 with | true => snSub (snSub a22 (match act0 with | true => snSubT l20 l20 d0 | false => snZero)) (match act1 with | true => snSubT l21 l21 d1 | false => snZero) | false => .pos 1
        match (match act2 with | true => snToPosNat? d2s | false => some 1) with
        | none => false
        | some d2 =>
          let l32 := match act2 with | true => (match act3 with | true => snFloorDivPos (snMulNat (snSub (snSub a32 (match act0 with | true => snSubT l30 l20 d0 | false => snZero)) (match act1 with | true => snSubT l31 l21 d1 | false => snZero)) 268435456) d2 | false => snZero) | false => snZero
          let l42 := match act2 with | true => (match act4 with | true => snFloorDivPos (snMulNat (snSub (snSub a42 (match act0 with | true => snSubT l40 l20 d0 | false => snZero)) (match act1 with | true => snSubT l41 l21 d1 | false => snZero)) 268435456) d2 | false => snZero) | false => snZero
          let l52 := match act2 with | true => (match act5 with | true => snFloorDivPos (snMulNat (snSub (snSub a52 (match act0 with | true => snSubT l50 l20 d0 | false => snZero)) (match act1 with | true => snSubT l51 l21 d1 | false => snZero)) 268435456) d2 | false => snZero) | false => snZero
          let d3s := match act3 with | true => snSub (snSub (snSub a33 (match act0 with | true => snSubT l30 l30 d0 | false => snZero)) (match act1 with | true => snSubT l31 l31 d1 | false => snZero)) (match act2 with | true => snSubT l32 l32 d2 | false => snZero) | false => .pos 1
          match (match act3 with | true => snToPosNat? d3s | false => some 1) with
          | none => false
          | some d3 =>
            let l43 := match act3 with | true => (match act4 with | true => snFloorDivPos (snMulNat (snSub (snSub (snSub a43 (match act0 with | true => snSubT l40 l30 d0 | false => snZero)) (match act1 with | true => snSubT l41 l31 d1 | false => snZero)) (match act2 with | true => snSubT l42 l32 d2 | false => snZero)) 268435456) d3 | false => snZero) | false => snZero
            let l53 := match act3 with | true => (match act5 with | true => snFloorDivPos (snMulNat (snSub (snSub (snSub a53 (match act0 with | true => snSubT l50 l30 d0 | false => snZero)) (match act1 with | true => snSubT l51 l31 d1 | false => snZero)) (match act2 with | true => snSubT l52 l32 d2 | false => snZero)) 268435456) d3 | false => snZero) | false => snZero
            let d4s := match act4 with | true => snSub (snSub (snSub (snSub a44 (match act0 with | true => snSubT l40 l40 d0 | false => snZero)) (match act1 with | true => snSubT l41 l41 d1 | false => snZero)) (match act2 with | true => snSubT l42 l42 d2 | false => snZero)) (match act3 with | true => snSubT l43 l43 d3 | false => snZero) | false => .pos 1
            match (match act4 with | true => snToPosNat? d4s | false => some 1) with
            | none => false
            | some d4 =>
              let l54 := match act4 with | true => (match act5 with | true => snFloorDivPos (snMulNat (snSub (snSub (snSub (snSub a54 (match act0 with | true => snSubT l50 l40 d0 | false => snZero)) (match act1 with | true => snSubT l51 l41 d1 | false => snZero)) (match act2 with | true => snSubT l52 l42 d2 | false => snZero)) (match act3 with | true => snSubT l53 l43 d3 | false => snZero)) 268435456) d4 | false => snZero) | false => snZero
              let d5s := match act5 with | true => snSub (snSub (snSub (snSub (snSub a55 (match act0 with | true => snSubT l50 l50 d0 | false => snZero)) (match act1 with | true => snSubT l51 l51 d1 | false => snZero)) (match act2 with | true => snSubT l52 l52 d2 | false => snZero)) (match act3 with | true => snSubT l53 l53 d3 | false => snZero)) (match act4 with | true => snSubT l54 l54 d4 | false => snZero) | false => .pos 1
              match (match act5 with | true => snToPosNat? d5s | false => some 1) with
              | none => false
              | some d5 =>
                let (g0, rg0) := match act0 with | true => siMidRad g.p0 | false => (snZero, 0)
                let (g1, rg1) := match act1 with | true => siMidRad g.p1 | false => (snZero, 0)
                let (g2, rg2) := match act2 with | true => siMidRad g.p2 | false => (snZero, 0)
                let (g3, rg3) := match act3 with | true => siMidRad g.p3 | false => (snZero, 0)
                let (g4, rg4) := match act4 with | true => siMidRad g.p4 | false => (snZero, 0)
                let (g5, rg5) := match act5 with | true => siMidRad g.p5 | false => (snZero, 0)
                let (p10L, p10H) := match act0 with | true => (match act1 with | true => snFloorCeil28 (snMul l10 g0) | false => (snZero, snZero)) | false => (snZero, snZero)
                let y1 := match act1 with | true => snSub g1 p10L | false => snZero
                let (p20L, p20H) := match act0 with | true => (match act2 with | true => snFloorCeil28 (snMul l20 g0) | false => (snZero, snZero)) | false => (snZero, snZero)
                let (p21L, p21H) := match act1 with | true => (match act2 with | true => snFloorCeil28 (snMul l21 y1) | false => (snZero, snZero)) | false => (snZero, snZero)
                let y2 := match act2 with | true => snSub (snSub g2 p20L) p21L | false => snZero
                let (p30L, p30H) := match act0 with | true => (match act3 with | true => snFloorCeil28 (snMul l30 g0) | false => (snZero, snZero)) | false => (snZero, snZero)
                let (p31L, p31H) := match act1 with | true => (match act3 with | true => snFloorCeil28 (snMul l31 y1) | false => (snZero, snZero)) | false => (snZero, snZero)
                let (p32L, p32H) := match act2 with | true => (match act3 with | true => snFloorCeil28 (snMul l32 y2) | false => (snZero, snZero)) | false => (snZero, snZero)
                let y3 := match act3 with | true => snSub (snSub (snSub g3 p30L) p31L) p32L | false => snZero
                let (p40L, p40H) := match act0 with | true => (match act4 with | true => snFloorCeil28 (snMul l40 g0) | false => (snZero, snZero)) | false => (snZero, snZero)
                let (p41L, p41H) := match act1 with | true => (match act4 with | true => snFloorCeil28 (snMul l41 y1) | false => (snZero, snZero)) | false => (snZero, snZero)
                let (p42L, p42H) := match act2 with | true => (match act4 with | true => snFloorCeil28 (snMul l42 y2) | false => (snZero, snZero)) | false => (snZero, snZero)
                let (p43L, p43H) := match act3 with | true => (match act4 with | true => snFloorCeil28 (snMul l43 y3) | false => (snZero, snZero)) | false => (snZero, snZero)
                let y4 := match act4 with | true => snSub (snSub (snSub (snSub g4 p40L) p41L) p42L) p43L | false => snZero
                let (p50L, p50H) := match act0 with | true => (match act5 with | true => snFloorCeil28 (snMul l50 g0) | false => (snZero, snZero)) | false => (snZero, snZero)
                let (p51L, p51H) := match act1 with | true => (match act5 with | true => snFloorCeil28 (snMul l51 y1) | false => (snZero, snZero)) | false => (snZero, snZero)
                let (p52L, p52H) := match act2 with | true => (match act5 with | true => snFloorCeil28 (snMul l52 y2) | false => (snZero, snZero)) | false => (snZero, snZero)
                let (p53L, p53H) := match act3 with | true => (match act5 with | true => snFloorCeil28 (snMul l53 y3) | false => (snZero, snZero)) | false => (snZero, snZero)
                let (p54L, p54H) := match act4 with | true => (match act5 with | true => snFloorCeil28 (snMul l54 y4) | false => (snZero, snZero)) | false => (snZero, snZero)
                let y5 := match act5 with | true => snSub (snSub (snSub (snSub (snSub g5 p50L) p51L) p52L) p53L) p54L | false => snZero
                sCholCheckCosts vLo act0 act1 act2 act3 act4 act5 w0 w1 w2 w3 w4 w5
                  lam0 lam1 lam2 lam3 lam4 lam5
                  a00 a11 a22 a33 a44 a55
                  a10 a20 a21 a30 a31 a32 a40 a41 a42 a43 a50 a51 a52 a53 a54
                  g0 g1 g2 g3 g4 g5 rg0 rg1 rg2 rg3 rg4 rg5
                  d0 d1 d2 d3 d4 d5
                  l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54
                  y1 y2 y3 y4 y5
                  p10L p10H p20L p20H p21L p21H p30L p30H p31L p31H p32L p32H
                  p40L p40H p41L p41H p42L p42H p43L p43H
                  p50L p50H p51L p51H p52L p52H p53L p53H p54L p54H
  | _ => false

/-! ## 3. Pure-`Nat` `sCheckQuadCert56` & `sCheckMonoDir56` -/

def sQuadCostOne (act : Bool) (wi : Nat) (gi eii : SI) (off : Nat) : SN :=
  match act with
  | false => snZero
  | true =>
    let Gi := siAbsK gi
    let di := snSub (siLoSN eii) (.pos off)
    match di with
    | .pos d =>
      match Nat.beq d 0 with
      | false =>
        match Nat.ble (Nat.mul Gi 72057594037927936) (Nat.mul d wi) with
        | true => .pos (snNatCeilDiv (Nat.mul Gi Gi) (Nat.mul 2 d))
        | false =>
          snSub (.pos (snNatCeilShift56 (Nat.mul Gi wi))) (.pos (Nat.shiftRight (Nat.mul (Nat.mul d wi) wi) 113))
      | true => .pos (snNatCeilShift56 (Nat.mul Gi wi))
    | .neg d =>
      .pos (Nat.add (snNatCeilShift56 (Nat.mul Gi wi)) (snNatCeilShift113 (Nat.mul (Nat.mul d wi) wi)))

def sCheckQuadCert56 (box : SBox56) (root : SJet56) : Bool :=
  match root.val with
  | .pos vLo _ =>
    let act0 := box.a.a0; let act1 := box.a.a1; let act2 := box.a.a2
    let act3 := box.a.a3; let act4 := box.a.a4; let act5 := box.a.a5
    let w0 := box.w.w0; let w1 := box.w.w1; let w2 := box.w.w2
    let w3 := box.w.w3; let w4 := box.w.w4; let w5 := box.w.w5
    let g := match root with | .const _ => sVecZeroN | .lin _ g => g | .full _ g _ => g
    let e := match root with | .full _ _ e => e | _ => sHessZero
    let r012 := e.r012
    let r3 := match e.r3 with | some r => r | none => sRow3Zero
    let r4 := match e.r4 with | some r => r | none => sRow4Zero
    let r5 := match e.r5 with | some r => r | none => sRow5Zero
    let h10 := match act1 with | true => (match act0 with | true => siAbsK r012.e10 | false => 0) | false => 0
    let h20 := match act2 with | true => (match act0 with | true => siAbsK r012.e20 | false => 0) | false => 0
    let h21 := match act2 with | true => (match act1 with | true => siAbsK r012.e21 | false => 0) | false => 0
    let h30 := match act3 with | true => (match act0 with | true => siAbsK r3.e30 | false => 0) | false => 0
    let h31 := match act3 with | true => (match act1 with | true => siAbsK r3.e31 | false => 0) | false => 0
    let h32 := match act3 with | true => (match act2 with | true => siAbsK r3.e32 | false => 0) | false => 0
    let h40 := match act4 with | true => (match act0 with | true => siAbsK r4.e40 | false => 0) | false => 0
    let h41 := match act4 with | true => (match act1 with | true => siAbsK r4.e41 | false => 0) | false => 0
    let h42 := match act4 with | true => (match act2 with | true => siAbsK r4.e42 | false => 0) | false => 0
    let h43 := match act4 with | true => (match act3 with | true => siAbsK r4.e43 | false => 0) | false => 0
    let h50 := match act5 with | true => (match act0 with | true => siAbsK r5.e50 | false => 0) | false => 0
    let h51 := match act5 with | true => (match act1 with | true => siAbsK r5.e51 | false => 0) | false => 0
    let h52 := match act5 with | true => (match act2 with | true => siAbsK r5.e52 | false => 0) | false => 0
    let h53 := match act5 with | true => (match act3 with | true => siAbsK r5.e53 | false => 0) | false => 0
    let h54 := match act5 with | true => (match act4 with | true => siAbsK r5.e54 | false => 0) | false => 0
    let off0 := match act0 with | false => 0 | true => Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h10 w1) w0) (snNatCeilDiv (Nat.mul h20 w2) w0)) (snNatCeilDiv (Nat.mul h30 w3) w0)) (snNatCeilDiv (Nat.mul h40 w4) w0)) (snNatCeilDiv (Nat.mul h50 w5) w0)
    let off1 := match act1 with | false => 0 | true => Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h10 w0) w1) (snNatCeilDiv (Nat.mul h21 w2) w1)) (snNatCeilDiv (Nat.mul h31 w3) w1)) (snNatCeilDiv (Nat.mul h41 w4) w1)) (snNatCeilDiv (Nat.mul h51 w5) w1)
    let off2 := match act2 with | false => 0 | true => Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h20 w0) w2) (snNatCeilDiv (Nat.mul h21 w1) w2)) (snNatCeilDiv (Nat.mul h32 w3) w2)) (snNatCeilDiv (Nat.mul h42 w4) w2)) (snNatCeilDiv (Nat.mul h52 w5) w2)
    let off3 := match act3 with | false => 0 | true => Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h30 w0) w3) (snNatCeilDiv (Nat.mul h31 w1) w3)) (snNatCeilDiv (Nat.mul h32 w2) w3)) (snNatCeilDiv (Nat.mul h43 w4) w3)) (snNatCeilDiv (Nat.mul h53 w5) w3)
    let off4 := match act4 with | false => 0 | true => Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h40 w0) w4) (snNatCeilDiv (Nat.mul h41 w1) w4)) (snNatCeilDiv (Nat.mul h42 w2) w4)) (snNatCeilDiv (Nat.mul h43 w3) w4)) (snNatCeilDiv (Nat.mul h54 w5) w4)
    let off5 := match act5 with | false => 0 | true => Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul h50 w0) w5) (snNatCeilDiv (Nat.mul h51 w1) w5)) (snNatCeilDiv (Nat.mul h52 w2) w5)) (snNatCeilDiv (Nat.mul h53 w3) w5)) (snNatCeilDiv (Nat.mul h54 w4) w5)
    let c0 := sQuadCostOne act0 w0 g.p0 r012.e00 off0
    let c1 := sQuadCostOne act1 w1 g.p1 r012.e11 off1
    let c2 := sQuadCostOne act2 w2 g.p2 r012.e22 off2
    let c3 := sQuadCostOne act3 w3 g.p3 r3.e33 off3
    let c4 := sQuadCostOne act4 w4 g.p4 r4.e44 off4
    let c5 := sQuadCostOne act5 w5 g.p5 r5.e55 off5
    match snAdd (snAdd (snAdd c0 c1) (snAdd c2 c3)) (snAdd c4 c5) with
    | .pos tot => Nat.ble (Nat.add tot 1) vLo
    | .neg tot => match Nat.beq tot 0 with | true => Nat.ble 1 vLo | false => true
  | _ => false

def sCheckMonoDir56 (box : SBox56) (root : SJet56) (dim : Fin 6) (toHi : Bool) : Bool :=
  let act := match dim.val with
    | 0 => box.a.a0 | 1 => box.a.a1 | 2 => box.a.a2
    | 3 => box.a.a3 | 4 => box.a.a4 | _ => box.a.a5
  match act with
  | false => false
  | true =>
    let pb := sPB56 box root
    let p := match dim.val with
      | 0 => pb.p0 | 1 => pb.p1 | 2 => pb.p2
      | 3 => pb.p3 | 4 => pb.p4 | _ => pb.p5
    match toHi with
    | true => match p with | .zero => true | .neg _ _ => true | .pos _ b => Nat.beq b 0 | .mix _ b => Nat.beq b 0
    | false => match p with | .zero => true | .pos _ _ => true | .neg a _ => Nat.beq a 0 | .mix a _ => Nat.beq a 0

end Kepler.Nli.Engines.LpCompact
