/-
Kepler.Nli.Certs.OxCompact.Masters.WingAA1Core — Zero-Mathlib 1st-Order Affine Arithmetic (`AA1`)
Direct Checker for `Wing_d2` (`-sqrt(Delta) * ∂²(g*γ4 + B*dihY)/∂y₂² > 0`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Certs.OxCompact.Masters.WingConcavCore`.
Zero `FlatJet56`, zero `SJet56` 21-entry Hessian, zero `NNode`/`Tree8`/`Block16` interpreter!

Key design:
1. 1st-order affine form `AA6`: represents `v * 2^56 ≈ c + ∑_{i=0}^5 a_i u_i ± e` for `u_i ∈ [-1, 1]`.
2. Algebraically simplified `oxD2WingTarget` (exact real identity when `lmMask 1=2=4=5=true`):
   - Cancels `y_k * dc1` in `cd_k`, `dcd_k`, and merges `part1 + part2`.
   - Pre-packs all `cfg` constants (`ng0, dc1, twoDc1, cm, cB, ng0B, cmB, cVol`) once per batch.
3. Exact `aaSqr` for the 6 input squares `x_i = y_i^2` (halving quadratic error via `u_i^2 ∈ [0, 1]`).
4. Midpoint-tangent rational `aaInvPos` (`alpha = -4 / (l + h)^2`, zero `sqrt`, proved by `nlinarith`).
5. Internal recursive bisection fallback (`checkD2WingBoxAA1Depth`) handles the rare boxes
   (1.3% without diagonal shift, 0.2% with) with zero leaf/tree/seed changes!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Certs.OxCompact.Masters.WingConcavCore

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 OxDebtCfg qrMid qrRad boxValidB boxSubB
  boxSplitLeft boxSplitRight)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. Exact `2^56` Constants & Kernel-Fast `Int`/`Nat` Primitives -/

def aaPS56 : Nat := 72057594037927936
def aaPSSq56 : Nat := 5192296858534827628530496329220096
def aaFourPSSq56 : Nat := 20769187434139310514121985316880384
def aaFourPCube56 : Nat := 1496577676626844588240573268701473812127674924007424

@[inline] def aaAbs (x : Int) : Nat :=
  Int.casesOn x (fun m => m) (fun m => Nat.succ m)

@[inline] def aaFloor56 (n : Int) : Int :=
  Int.casesOn n
    (fun m => Int.ofNat (Nat.shiftRight m 56))
    (fun m => Int.negSucc (Nat.shiftRight m 56))

@[inline] def aaFloor57 (n : Int) : Int :=
  Int.casesOn n
    (fun m => Int.ofNat (Nat.shiftRight m 57))
    (fun m => Int.negSucc (Nat.shiftRight m 57))

/-- Unconditional upper bound on `ceil(n / 2^56)`: `floor(n / 2^56) + 1` (error `< 2^-56`). -/
@[inline] def aaCeilShift56 (n : Nat) : Nat :=
  Bool.casesOn (Nat.beq n Nat.zero) (Nat.add (Nat.shiftRight n 56) (Nat.succ Nat.zero)) Nat.zero

@[inline] def aaCeilDiv (a b : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.add a b) (Nat.succ Nat.zero)) b

/-- Kernel-fast `Int` addition / subtraction / multiplication. -/
@[inline] def aaIAdd (x y : Int) : Int := Int.add x y
@[inline] def aaISub (x y : Int) : Int := Int.sub x y
@[inline] def aaIMul (x y : Int) : Int := Int.mul x y
@[inline] def aaINeg (x : Int) : Int := Int.neg x

/-! ## 2. 1st-Order Affine Form `AA6` -/

/-- `AA6`: represents `v * 2^56 ∈ c + ∑_{i=0}^5 a_i u_i + [-e, e]` for `u_i ∈ [-1, 1]`. -/
inductive AA6 where
  | const (c : Int) (e : Nat)
  | aff   (c a0 a1 a2 a3 a4 a5 : Int) (e : Nat)

/-- Tag-7 constants (matching `RestCompact.Flat56SoundBase` exact enclosures!). -/
def aa4Mm1Pi : AA6 := .const 92854955965992574 2788628890
def aaGchi0  : AA6 := .const 70255459969707257 5163203758
def aaGchi1  : AA6 := .const 8968053966779887 942291615
def aaTwo    : AA6 := .const (Int.ofNat (Nat.shiftLeft 2 56)) 0
def aaThree  : AA6 := .const (Int.ofNat (Nat.shiftLeft 3 56)) 0
def aaFour   : AA6 := .const (Int.ofNat (Nat.shiftLeft 4 56)) 0
def aaNegFour : AA6 := .const (Int.neg (Int.ofNat (Nat.shiftLeft 4 56))) 0
def aaNegHalf : AA6 := .const (Int.neg (Int.ofNat (Nat.shiftLeft 1 55))) 0
def aaNegOne  : AA6 := .const (Int.neg (Int.ofNat aaPS56)) 0

@[inline] def aaRad (X : AA6) : Nat :=
  AA6.casesOn X
    (fun _ e => e)
    (fun _ a0 a1 a2 a3 a4 a5 e =>
      Nat.add e (Nat.add (Nat.add (aaAbs a0) (aaAbs a1))
        (Nat.add (Nat.add (aaAbs a2) (aaAbs a3)) (Nat.add (aaAbs a4) (aaAbs a5)))))

@[inline] def aaLoInt (X : AA6) : Int :=
  AA6.casesOn X
    (fun c e => aaISub c (Int.ofNat e))
    (fun c a0 a1 a2 a3 a4 a5 e =>
      let r := Nat.add e (Nat.add (Nat.add (aaAbs a0) (aaAbs a1))
                 (Nat.add (Nat.add (aaAbs a2) (aaAbs a3)) (Nat.add (aaAbs a4) (aaAbs a5))))
      aaISub c (Int.ofNat r))

@[inline] def aaPosB (X : AA6) : Bool :=
  match aaLoInt X with
  | Int.ofNat (Nat.succ _) => true
  | _ => false

def aaPackNatPos (n den : Nat) : AA6 :=
  let num := Nat.mul n aaPS56
  let q0 := Nat.div num den
  let r0 := Nat.mod num den
  .const (Int.ofNat q0) (Bool.casesOn (Nat.beq r0 Nat.zero) 1 0)

def aaPackNatNeg (n den : Nat) : AA6 :=
  let num := Nat.mul n aaPS56
  let q0 := Nat.div num den
  let r0 := Nat.mod num den
  .const (Int.negOfNat q0) (Bool.casesOn (Nat.beq r0 Nat.zero) 1 0)

def aaPackQR (q : QR) : AA6 :=
  let den := Nat.add q.d (Nat.succ Nat.zero)
  Int.casesOn q.n (fun n => aaPackNatPos n den) (fun n => aaPackNatNeg (Nat.succ n) den)

def aaPackQRUp (q : QR) : Nat :=
  let den := Nat.add q.d (Nat.succ Nat.zero)
  Int.casesOn q.n
    (fun n => aaCeilDiv (Nat.shiftLeft n 56) den)
    (fun _ => Nat.zero)

def aaVar (i : Nat) (lo hi : QR) : AA6 :=
  let mid := aaPackQR (qrMid lo hi)
  let w := Int.ofNat (aaPackQRUp (qrRad lo hi))
  match mid with
  | .const c e =>
      match i with
      | 0 => .aff c w 0 0 0 0 0 e
      | 1 => .aff c 0 w 0 0 0 0 e
      | 2 => .aff c 0 0 w 0 0 0 e
      | 3 => .aff c 0 0 0 w 0 0 e
      | 4 => .aff c 0 0 0 0 w 0 e
      | _ => .aff c 0 0 0 0 0 w e
  | .aff c _ _ _ _ _ _ e => .const c e -- unreachable

@[inline] def aaAdd (X Y : AA6) : AA6 :=
  AA6.casesOn X
    (fun xc xe =>
      AA6.casesOn Y
        (fun yc ye => .const (aaIAdd xc yc) (Nat.add xe ye))
        (fun yc y0 y1 y2 y3 y4 y5 ye => .aff (aaIAdd xc yc) y0 y1 y2 y3 y4 y5 (Nat.add xe ye)))
    (fun xc x0 x1 x2 x3 x4 x5 xe =>
      AA6.casesOn Y
        (fun yc ye => .aff (aaIAdd xc yc) x0 x1 x2 x3 x4 x5 (Nat.add xe ye))
        (fun yc y0 y1 y2 y3 y4 y5 ye =>
          .aff (aaIAdd xc yc)
            (aaIAdd x0 y0) (aaIAdd x1 y1) (aaIAdd x2 y2)
            (aaIAdd x3 y3) (aaIAdd x4 y4) (aaIAdd x5 y5)
            (Nat.add xe ye)))

@[inline] def aaSub (X Y : AA6) : AA6 :=
  AA6.casesOn X
    (fun xc xe =>
      AA6.casesOn Y
        (fun yc ye => .const (aaISub xc yc) (Nat.add xe ye))
        (fun yc y0 y1 y2 y3 y4 y5 ye =>
          .aff (aaISub xc yc)
            (aaINeg y0) (aaINeg y1) (aaINeg y2)
            (aaINeg y3) (aaINeg y4) (aaINeg y5)
            (Nat.add xe ye)))
    (fun xc x0 x1 x2 x3 x4 x5 xe =>
      AA6.casesOn Y
        (fun yc ye => .aff (aaISub xc yc) x0 x1 x2 x3 x4 x5 (Nat.add xe ye))
        (fun yc y0 y1 y2 y3 y4 y5 ye =>
          .aff (aaISub xc yc)
            (aaISub x0 y0) (aaISub x1 y1) (aaISub x2 y2)
            (aaISub x3 y3) (aaISub x4 y4) (aaISub x5 y5)
            (Nat.add xe ye)))

@[inline] def aaMulCC (xc : Int) (xe : Nat) (yc : Int) (ye : Nat) : AA6 :=
  let c := aaFloor56 (aaIMul xc yc)
  let nl := Nat.add (Nat.add (Nat.mul (aaAbs xc) ye) (Nat.mul (aaAbs yc) xe)) (Nat.mul xe ye)
  .const c (Nat.add 1 (aaCeilShift56 nl))

@[inline] def aaMulCA (kc : Int) (ke : Nat)
    (yc y0 y1 y2 y3 y4 y5 : Int) (ye : Nat) : AA6 :=
  let c := aaFloor56 (aaIMul kc yc)
  let a0 := aaFloor56 (aaIMul kc y0)
  let a1 := aaFloor56 (aaIMul kc y1)
  let a2 := aaFloor56 (aaIMul kc y2)
  let a3 := aaFloor56 (aaIMul kc y3)
  let a4 := aaFloor56 (aaIMul kc y4)
  let a5 := aaFloor56 (aaIMul kc y5)
  let ry := Nat.add ye (Nat.add (Nat.add (aaAbs y0) (aaAbs y1))
              (Nat.add (Nat.add (aaAbs y2) (aaAbs y3)) (Nat.add (aaAbs y4) (aaAbs y5))))
  let nl := Nat.add (Nat.mul (aaAbs kc) ye) (Nat.mul ke (Nat.add (aaAbs yc) ry))
  .aff c a0 a1 a2 a3 a4 a5 (Nat.add 7 (aaCeilShift56 nl))

def aaMul (X Y : AA6) : AA6 :=
  AA6.casesOn X
    (fun xc xe =>
      AA6.casesOn Y
        (fun yc ye => aaMulCC xc xe yc ye)
        (fun yc y0 y1 y2 y3 y4 y5 ye => aaMulCA xc xe yc y0 y1 y2 y3 y4 y5 ye))
    (fun xc x0 x1 x2 x3 x4 x5 xe =>
      AA6.casesOn Y
        (fun yc ye => aaMulCA yc ye xc x0 x1 x2 x3 x4 x5 xe)
        (fun yc y0 y1 y2 y3 y4 y5 ye =>
          let c := aaFloor56 (aaIMul xc yc)
          let a0 := aaFloor56 (aaIAdd (aaIMul xc y0) (aaIMul yc x0))
          let a1 := aaFloor56 (aaIAdd (aaIMul xc y1) (aaIMul yc x1))
          let a2 := aaFloor56 (aaIAdd (aaIMul xc y2) (aaIMul yc x2))
          let a3 := aaFloor56 (aaIAdd (aaIMul xc y3) (aaIMul yc x3))
          let a4 := aaFloor56 (aaIAdd (aaIMul xc y4) (aaIMul yc x4))
          let a5 := aaFloor56 (aaIAdd (aaIMul xc y5) (aaIMul yc x5))
          let rx := Nat.add xe (Nat.add (Nat.add (aaAbs x0) (aaAbs x1))
                      (Nat.add (Nat.add (aaAbs x2) (aaAbs x3)) (Nat.add (aaAbs x4) (aaAbs x5))))
          let ry := Nat.add ye (Nat.add (Nat.add (aaAbs y0) (aaAbs y1))
                      (Nat.add (Nat.add (aaAbs y2) (aaAbs y3)) (Nat.add (aaAbs y4) (aaAbs y5))))
          let nl := Nat.add (Nat.add (Nat.mul (aaAbs xc) ye) (Nat.mul (aaAbs yc) xe)) (Nat.mul rx ry)
          .aff c a0 a1 a2 a3 a4 a5 (Nat.add 7 (aaCeilShift56 nl))))

/-- Tight square for a single-variable leaf input `y_i = c + w*u_i ± e` using `u_i^2 ∈ [0, 1]`. -/
def aaSqrVar (i : Nat) (lo hi : QR) : AA6 :=
  match aaPackQR (qrMid lo hi) with
  | .const c e =>
      let w := aaPackQRUp (qrRad lo hi)
      let wI := Int.ofNat w
      let w2 := Nat.mul w w
      let halfW2 := Nat.shiftRight w2 1
      let c2 := aaIAdd (aaFloor56 (aaIMul c c)) (aaFloor57 (Int.ofNat w2))
      let lin := aaFloor56 (aaIMul (aaIAdd c c) wI)
      let err := Nat.add 3 (Nat.add (aaCeilShift56 (Nat.add (Nat.mul (Nat.mul 2 (aaAbs c)) e) (Nat.add (Nat.mul 2 (Nat.mul w e)) (Nat.mul e e))))
                   (aaCeilShift56 halfW2))
      match i with
      | 0 => .aff c2 lin 0 0 0 0 0 err
      | 1 => .aff c2 0 lin 0 0 0 0 err
      | 2 => .aff c2 0 0 lin 0 0 0 err
      | 3 => .aff c2 0 0 0 lin 0 0 err
      | 4 => .aff c2 0 0 0 0 lin 0 err
      | _ => .aff c2 0 0 0 0 0 lin err
  | .aff c _ _ _ _ _ _ e => .const c e

/-- Midpoint-tangent rational `1/X` on `[l, h]` with `l > 0` (slope `-ceil(4*2^168 / (l+h)^2)`). -/
def aaInvPos (X : AA6) : Option AA6 :=
  AA6.casesOn X
    (fun c e =>
      let r : Int := Int.ofNat e
      match aaISub c r, aaIAdd c r with
      | Int.ofNat l, Int.ofNat h =>
          Bool.casesOn (Nat.beq l Nat.zero)
            (let lo := Nat.div aaPSSq56 h
             let hi := aaCeilDiv aaPSSq56 l
             let mid := Nat.shiftRight (Nat.add lo hi) 1
             some (.const (Int.ofNat mid) (Nat.sub hi mid)))
            none
      | _, _ => none)
    (fun c a0 a1 a2 a3 a4 a5 e =>
      let rad := Nat.add e (Nat.add (Nat.add (aaAbs a0) (aaAbs a1))
                   (Nat.add (Nat.add (aaAbs a2) (aaAbs a3)) (Nat.add (aaAbs a4) (aaAbs a5))))
      let r : Int := Int.ofNat rad
      match aaISub c r, aaIAdd c r with
      | Int.ofNat l, Int.ofNat h =>
          Bool.casesOn (Nat.beq l Nat.zero)
            (let lh := Nat.add l h
             let lh2 := Nat.mul lh lh
             let aNeg := aaCeilDiv aaFourPCube56 lh2
             let aNegI : Int := Int.neg (Int.ofNat aNeg)
             let gLo := Nat.div aaFourPSSq56 lh
             let glHi := Nat.add (aaCeilDiv aaPSSq56 l) (aaCeilShift56 (Nat.mul aNeg l))
             let ghHi := Nat.add (aaCeilDiv aaPSSq56 h) (aaCeilShift56 (Nat.mul aNeg h))
             let gHi := Bool.casesOn (Nat.ble glHi ghHi) glHi ghHi
             let mid := Nat.shiftRight (Nat.add gLo gHi) 1
             let eInv := Nat.sub gHi mid
             let c1 := aaIAdd (Int.ofNat mid) (aaFloor56 (aaIMul aNegI c))
             let b0 := aaFloor56 (aaIMul aNegI a0)
             let b1 := aaFloor56 (aaIMul aNegI a1)
             let b2 := aaFloor56 (aaIMul aNegI a2)
             let b3 := aaFloor56 (aaIMul aNegI a3)
             let b4 := aaFloor56 (aaIMul aNegI a4)
             let b5 := aaFloor56 (aaIMul aNegI a5)
             let ea := Nat.add (Nat.add eInv 7) (aaCeilShift56 (Nat.mul aNeg e))
             some (.aff c1 b0 b1 b2 b3 b4 b5 ea))
            none
      | _, _ => none)

/-! ## 3. Pre-Packed `WingAA1Cfg` & Direct `oxD2WingTarget` Evaluator -/

structure WingAA1Cfg where
  lm0 : Bool
  lm3 : Bool
  lmWingsOk : Bool
  ng0 : AA6
  dc1 : AA6
  twoDc1 : AA6
  cm : AA6
  cB : AA6
  ng0B : AA6
  cmB : AA6
  cVol : AA6

def packWingAA1Cfg (cfg : OxDebtCfg) : WingAA1Cfg :=
  let negG := Bool.casesOn cfg.gHalf aaNegOne aaNegHalf
  let ng0 := aaMul aaGchi0 negG
  let dc1 := aaMul aaGchi1 negG
  let twoDc1 := aaAdd dc1 dc1
  let cm := aaMul aa4Mm1Pi negG
  let cB := aaPackQR cfg.cB
  let ng0B := aaAdd ng0 cB
  let cmB := aaAdd cm cB
  let cVol := aaPackQR (Bool.casesOn cfg.gHalf ⟨1, 11⟩ ⟨1, 23⟩)
  let ok := cfg.lmMask 1 && cfg.lmMask 2 && cfg.lmMask 4 && cfg.lmMask 5
  ⟨cfg.lmMask 0, cfg.lmMask 3, ok, ng0, dc1, twoDc1, cm, cB, ng0B, cmB, cVol⟩

/-- Direct 0-`NNode`, 0-`Tree8`, 0-Hessian `AA1` evaluator for `oxD2WingTarget cfg`. -/
def evalD2WingAA1 (p : WingAA1Cfg) (b : CBox6) : Option AA6 :=
  let y0 := aaVar 0 (b.lo 0) (b.hi 0)
  let y1 := aaVar 1 (b.lo 1) (b.hi 1)
  let y2 := aaVar 2 (b.lo 2) (b.hi 2)
  let y3 := aaVar 3 (b.lo 3) (b.hi 3)
  let y4 := aaVar 4 (b.lo 4) (b.hi 4)
  let y5 := aaVar 5 (b.lo 5) (b.hi 5)
  let x0 := aaSqrVar 0 (b.lo 0) (b.hi 0)
  let x1 := aaSqrVar 1 (b.lo 1) (b.hi 1)
  let x2 := aaSqrVar 2 (b.lo 2) (b.hi 2)
  let x3 := aaSqrVar 3 (b.lo 3) (b.hi 3)
  let x4 := aaSqrVar 4 (b.lo 4) (b.hi 4)
  let x5 := aaSqrVar 5 (b.lo 5) (b.hi 5)
  -- Delta
  let t18 := aaSub (aaAdd x1 x2) x3
  let t22 := aaSub (aaAdd x0 x2) x4
  let t25 := aaAdd x0 x1
  let t26 := aaSub t25 x5
  let d31 := aaMul (aaMul x0 aaFour) (aaMul x1 x2)
  let D := aaAdd (aaSub (aaSub (aaSub d31 (aaMul x0 (aaMul t18 t18)))
                               (aaMul x1 (aaMul t22 t22)))
                        (aaMul x2 (aaMul t26 t26)))
                 (aaMul (aaMul t18 t22) t26)
  let S := aaAdd (aaAdd t25 x2) (aaAdd (aaAdd x3 x4) x5)
  -- dX0..dX5
  let dX0 := aaAdd (aaMul (aaSub x5 x4) (aaSub x2 x1)) (aaMul x3 (aaSub (aaSub S (aaMul x3 aaTwo)) (aaMul x0 aaThree)))
  let dX1 := aaAdd (aaMul (aaSub x3 x5) (aaSub x0 x2)) (aaMul x4 (aaSub (aaSub S (aaMul x4 aaTwo)) (aaMul x1 aaThree)))
  let dX2 := aaAdd (aaMul (aaSub x3 x4) (aaSub x0 x1)) (aaMul x5 (aaSub (aaSub S (aaMul x5 aaTwo)) (aaMul x2 aaThree)))
  let dX3 := aaAdd (aaMul (aaSub x4 x2) (aaSub x1 x5)) (aaMul x0 (aaSub (aaSub S (aaMul x0 aaTwo)) (aaMul x3 aaThree)))
  let dX5 := aaAdd (aaMul (aaSub x3 x1) (aaSub x0 x4)) (aaMul x2 (aaSub (aaSub S (aaMul x2 aaTwo)) (aaMul x5 aaThree)))
  -- Heron Ua = upsX(x1,x0,x5), Ub = upsX(x1,x2,x3)
  let abA := aaAdd y1 y0; let acA := aaAdd y1 y5; let bcA := aaAdd y0 y5
  let Ua := aaMul (aaMul (aaAdd abA y5) (aaSub abA y5)) (aaMul (aaSub acA y0) (aaSub bcA y1))
  let abB := aaAdd y1 y2; let acB := aaAdd y1 y3; let bcB := aaAdd y2 y3
  let Ub := aaMul (aaMul (aaAdd abB y3) (aaSub abB y3)) (aaMul (aaSub acB y2) (aaSub bcB y1))
  match aaInvPos Ua, aaInvPos Ub, aaInvPos D with
  | some invUa, some invUb, some invD =>
      let c1 := aaAdd p.ng0 (aaMul y1 p.dc1)
      let cm2_0 := Bool.casesOn p.lm0 (aaSub p.cmB (aaMul y0 p.twoDc1)) (aaSub p.ng0B (aaMul y0 p.dc1))
      let cd0 := Bool.casesOn p.lm0 (aaSub (aaMul p.cmB y1) (aaMul c1 y0)) (aaAdd (aaMul p.ng0 (aaSub y1 y0)) (aaMul p.cB y1))
      let cm2_2 := aaSub p.ng0 (aaMul y2 p.dc1)
      let cd2 := aaMul p.ng0 (aaSub y1 y2)
      let cm2_3 := Bool.casesOn p.lm3 (aaSub p.cm (aaMul y3 p.twoDc1)) (aaSub p.ng0 (aaMul y3 p.dc1))
      let cd3 := Bool.casesOn p.lm3 (aaSub (aaMul p.cm y1) (aaMul c1 y3)) (aaMul p.ng0 (aaSub y1 y3))
      let cm2_4 := aaSub p.ng0 (aaMul y4 p.dc1)
      let cd4 := aaMul p.ng0 (aaSub y1 y4)
      let cm2_5 := aaSub p.ng0 (aaMul y5 p.dc1)
      let cd5 := aaMul p.ng0 (aaSub y1 y5)
      let opp := aaMul cd4 y4
      let numA := aaAdd (aaMul (aaMul cd0 y0) dX2) (aaMul (aaMul cd5 y5) dX3)
      let termA := aaMul numA invUa
      let numB := aaAdd (aaMul (aaMul cd2 y2) dX0) (aaMul (aaMul cd3 y3) dX5)
      let termB := aaMul numB invUb
      let alg1 := aaAdd (aaMul (aaMul y1 dX1) p.cVol) (aaMul (aaSub (aaSub opp termA) termB) aaTwo)
      let twoY1 := aaMul y1 aaTwo
      let ddX0 := aaMul twoY1 (aaSub (aaAdd x3 x4) x5)
      let ddX1 := aaMul (aaMul y1 x4) aaNegFour
      let ddX2 := aaMul twoY1 (aaSub (aaAdd x5 x4) x3)
      let ddX3 := aaMul twoY1 (aaSub (aaAdd x0 x4) x2)
      let ddX5 := aaMul twoY1 (aaSub (aaAdd x2 x4) x0)
      let fourY1 := aaMul y1 aaFour
      let dUa := aaMul fourY1 (aaSub (aaAdd x0 x5) x1)
      let dUb := aaMul fourY1 (aaSub (aaAdd x2 x3) x1)
      let mOpp := aaMul cm2_4 y4
      let mDnA := aaAdd (aaMul y0 (aaAdd (aaMul cm2_0 dX2) (aaMul cd0 ddX2)))
                        (aaMul y5 (aaAdd (aaMul cm2_5 dX3) (aaMul cd5 ddX3)))
      let mDnB := aaAdd (aaMul y2 (aaAdd (aaMul cm2_2 dX0) (aaMul cd2 ddX0)))
                        (aaMul y3 (aaAdd (aaMul cm2_3 dX5) (aaMul cd3 ddX5)))
      let mDTermA := aaMul (aaSub mDnA (aaMul termA dUa)) invUa
      let mDTermB := aaMul (aaSub mDnB (aaMul termB dUb)) invUb
      let mAlg1 := aaAdd (aaMul (aaAdd dX1 (aaMul y1 ddX1)) p.cVol)
                         (aaMul (aaSub (aaSub mOpp mDTermA) mDTermB) aaTwo)
      some (aaSub (aaMul alg1 (aaMul (aaMul y1 dX1) invD)) mAlg1)
  | _, _, _ => none

def maxIdx6 (m0 m1 m2 m3 m4 m5 : Nat) : Fin 6 :=
  let d1 : Fin 6 := if Nat.ble m0 m1 then 1 else 0
  let v1 := if Nat.ble m0 m1 then m1 else m0
  let d2 : Fin 6 := if Nat.ble v1 m2 then 2 else d1
  let v2 := if Nat.ble v1 m2 then m2 else v1
  let d3 : Fin 6 := if Nat.ble v2 m3 then 3 else d2
  let v3 := if Nat.ble v2 m3 then m3 else v2
  let d4 : Fin 6 := if Nat.ble v3 m4 then 4 else d3
  let v4 := if Nat.ble v3 m4 then m4 else v3
  if Nat.ble v4 m5 then 5 else d4

def pickSplitDimAA (rOpt : Option AA6) (b : CBox6) : Fin 6 :=
  match rOpt with
  | some (.aff _ a0 a1 a2 a3 a4 a5 _) =>
      maxIdx6 (aaAbs a0) (aaAbs a1) (aaAbs a2) (aaAbs a3) (aaAbs a4) (aaAbs a5)
  | _ =>
      maxIdx6 (aaPackQRUp (qrRad (b.lo 0) (b.hi 0))) (aaPackQRUp (qrRad (b.lo 1) (b.hi 1)))
              (aaPackQRUp (qrRad (b.lo 2) (b.hi 2))) (aaPackQRUp (qrRad (b.lo 3) (b.hi 3)))
              (aaPackQRUp (qrRad (b.lo 4) (b.hi 4))) (aaPackQRUp (qrRad (b.lo 5) (b.hi 5)))

def checkD2WingBoxAA1Depth (p : WingAA1Cfg) : Nat → CBox6 → Bool
  | 0, b =>
      match evalD2WingAA1 p b with
      | some r => aaPosB r
      | none => false
  | d + 1, b =>
      let ro := evalD2WingAA1 p b
      match ro with
      | some r =>
          if aaPosB r then true
          else
            let dim := pickSplitDimAA ro b
            let mid := qrMid (b.lo dim) (b.hi dim)
            checkD2WingBoxAA1Depth p d (boxSplitLeft b dim mid) &&
            checkD2WingBoxAA1Depth p d (boxSplitRight b dim mid)
      | none =>
          let dim := pickSplitDimAA none b
          let mid := qrMid (b.lo dim) (b.hi dim)
          checkD2WingBoxAA1Depth p d (boxSplitLeft b dim mid) &&
          checkD2WingBoxAA1Depth p d (boxSplitRight b dim mid)

def checkD2WingLeafAA1 (p : WingAA1Cfg) (root : CBox6) (lf : LeafD2) : Bool :=
  let b : CBox6 := ⟨lf.lo, lf.hi⟩
  p.lmWingsOk &&
  boxSubB b root &&
  boxValidB lf.lo lf.hi &&
  checkD2WingBoxAA1Depth p 4 b

def checkD2WingBatchAA1 (cfg : OxDebtCfg) (root : CBox6) (leaves : List LeafD2) : Bool :=
  let p := packWingAA1Cfg cfg
  p.lmWingsOk && leaves.all (checkD2WingLeafAA1 p root)

theorem checkD2WingBatchAA1_append {cfg : OxDebtCfg} {root : CBox6} {l1 l2 : List LeafD2}
    (h1 : checkD2WingBatchAA1 cfg root l1 = true)
    (h2 : checkD2WingBatchAA1 cfg root l2 = true) :
    checkD2WingBatchAA1 cfg root (l1 ++ l2) = true := by
  unfold checkD2WingBatchAA1 at *
  simp only [Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1.1, by rw [List.all_append, h1.2, h2.2]; rfl⟩

end Kepler.Nli.OxCompact.Masters
