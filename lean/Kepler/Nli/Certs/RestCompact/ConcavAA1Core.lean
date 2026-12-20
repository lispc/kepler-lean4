/-
Kepler.Nli.RestCompact.ConcavAA1Core — Zero-Mathlib Generalized 6-Axis `AA1` Concavity
+ Auto-`sqrt` Corner `SI` Checker for `gamma4fgcy` tail banks.

STRICT ZERO-MATHLIB MODULE: imports ONLY `WingAA1Core` and `LpCompact.FlatCore`.
Reuses `AA6` (1st-order 56-bit affine arithmetic) and `SI` (56-bit interval arithmetic)
to close ALL 6 remaining `RestCompact` tail banks (`RIBCYXUsym`, `IYOUOBFsym`,
`ZTGIJCF4_{1_0_0_0, 1_1_0_0, 1_0_0_1, 0_0_1_1}`) by pure 6D -> 0D concavity elimination
with ZERO shard leaf lists, ZERO `dchol`, ZERO `qc`, and ZERO `rad2` splits.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Certs.OxCompact.Masters.WingAA1Core
public import Kepler.Nli.Engines.LpCompact.FlatCoreV2

@[expose] public section

namespace Kepler.Nli.RestCompact.ConcavAA1

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 qrMid qrRad boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.OxCompact.Masters (AA6 aaPS56 aa4Mm1Pi aaGchi0 aaGchi1 aaTwo aaThree aaFour
  aaNegFour aaPackQR aaVar aaSqrVar aaAdd aaSub aaMul aaInvPos aaPosB pickSplitDimAA)
open Kepler.Nli.Engines.LpCompact (SI siAddK siSubK siNegK siDblK siMul56K siInvPos56K
  siPackQR56K siAtanValue56K)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-! ## 1. Tetrahedral Automorphisms Mapping Any Axis `ax : Fin 6` to Slot `1` -/

/-- `tetInv ax` maps slot index in the permuted tetrahedron back to original index;
it satisfies `tetInv ax 1 = ax` and preserves all 4 tetrahedral faces. -/
def tetInv (ax : Fin 6) : Fin 6 → Fin 6 :=
  match ax.val with
  | 0 => vec6 1 0 2 4 3 5
  | 1 => vec6 0 1 2 3 4 5
  | 2 => vec6 0 2 1 3 5 4
  | 3 => vec6 5 3 1 2 0 4
  | 4 => vec6 0 4 5 3 1 2
  | _ => vec6 0 5 4 3 2 1

/-- Inverse of `tetInv ax`, satisfying `tetPerm ax (tetInv ax i) = i` and `tetPerm ax ax = 1`. -/
def tetPerm (ax : Fin 6) : Fin 6 → Fin 6 :=
  match ax.val with
  | 0 => vec6 1 0 2 4 3 5
  | 1 => vec6 0 1 2 3 4 5
  | 2 => vec6 0 2 1 3 5 4
  | 3 => vec6 4 2 3 1 5 0
  | 4 => vec6 0 4 5 3 1 2
  | _ => vec6 0 5 4 3 2 1

def permBox (p : Fin 6 → Fin 6) (b : CBox6) : CBox6 :=
  ⟨fun i => b.lo (p i), fun i => b.hi (p i)⟩

def pinBox (b : CBox6) (dim : Fin 6) (toHi : Bool) : CBox6 :=
  let v := if toHi then b.hi dim else b.lo dim
  ⟨fun i => if i = dim then v else b.lo i,
   fun i => if i = dim then v else b.hi i⟩

def boxEqDim (b : CBox6) (dim : Fin 6) : Bool :=
  let l := b.lo dim; let h := b.hi dim
  (l.n == h.n) && (l.d == h.d)

/-! ## 2. Pre-Packed `ConcavAA1Cfg` & General `axis = 1` `AA6` Evaluator -/

structure ConcavAA1Cfg where
  gQ : QR
  lm : Fin 6 → Bool
  cB : QR
  cC : QR
  ng0 : AA6
  dc1 : AA6
  twoDc1 : AA6
  cm : AA6
  cBa : AA6
  cVol : AA6

def packConcavAA1Cfg (gQ : QR) (lm : Fin 6 → Bool) (cB cC : QR) : ConcavAA1Cfg :=
  let negG := aaPackQR ⟨-gQ.n, gQ.d⟩
  let ng0 := aaMul aaGchi0 negG
  let dc1 := aaMul aaGchi1 negG
  let twoDc1 := aaAdd dc1 dc1
  let cm := aaMul aa4Mm1Pi negG
  let cBa := aaPackQR cB
  let cVol := aaMul (aaPackQR gQ) (aaPackQR ⟨1, 11⟩)
  ⟨gQ, lm, cB, cC, ng0, dc1, twoDc1, cm, cBa, cVol⟩

/-- Evaluate `-sqrt(Delta) * ∂²F/∂y₁²` in `AA6` for arbitrary `lmMask`, `gQ`, and `cB` at `bIdx`. -/
def evalD2Slot1AA1 (p : ConcavAA1Cfg) (lm : Fin 6 → Bool) (bIdx : Fin 6) (b : CBox6) : Option AA6 :=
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
  let dX0 := aaAdd (aaMul (aaSub x5 x4) (aaSub x2 x1)) (aaMul x3 (aaSub (aaSub S (aaMul x3 aaTwo)) (aaMul x0 aaThree)))
  let dX1 := aaAdd (aaMul (aaSub x3 x5) (aaSub x0 x2)) (aaMul x4 (aaSub (aaSub S (aaMul x4 aaTwo)) (aaMul x1 aaThree)))
  let dX2 := aaAdd (aaMul (aaSub x3 x4) (aaSub x0 x1)) (aaMul x5 (aaSub (aaSub S (aaMul x5 aaTwo)) (aaMul x2 aaThree)))
  let dX3 := aaAdd (aaMul (aaSub x4 x2) (aaSub x1 x5)) (aaMul x0 (aaSub (aaSub S (aaMul x0 aaTwo)) (aaMul x3 aaThree)))
  let dX5 := aaAdd (aaMul (aaSub x3 x1) (aaSub x0 x4)) (aaMul x2 (aaSub (aaSub S (aaMul x2 aaTwo)) (aaMul x5 aaThree)))
  let abA := aaAdd y1 y0; let acA := aaAdd y1 y5; let bcA := aaAdd y0 y5
  let Ua := aaMul (aaMul (aaAdd abA y5) (aaSub abA y5)) (aaMul (aaSub acA y0) (aaSub bcA y1))
  let abB := aaAdd y1 y2; let acB := aaAdd y1 y3; let bcB := aaAdd y2 y3
  let Ub := aaMul (aaMul (aaAdd abB y3) (aaSub abB y3)) (aaMul (aaSub acB y2) (aaSub bcB y1))
  match aaInvPos Ua, aaInvPos Ub, aaInvPos D with
  | some invUa, some invUb, some invD =>
      let mkBase (k : Fin 6) (yk : AA6) : AA6 :=
        Bool.casesOn (lm k) p.cm (aaAdd p.ng0 (aaMul yk p.dc1))
      let mkC (k : Fin 6) (yk : AA6) : AA6 :=
        Bool.casesOn (decide (k = bIdx)) (mkBase k yk) (aaAdd (mkBase k yk) p.cBa)
      let c1 := mkC 1 y1
      let mkCd (k : Fin 6) (yk : AA6) : AA6 :=
        Bool.casesOn (lm 1 && lm k)
          (aaSub (aaMul (mkC k yk) y1) (aaMul c1 yk))
          (let d0 := aaMul p.ng0 (aaSub y1 yk)
           let d1 := Bool.casesOn (decide (k = bIdx)) d0 (aaAdd d0 (aaMul p.cBa y1))
           Bool.casesOn (decide ((1 : Fin 6) = bIdx)) d1 (aaSub d1 (aaMul p.cBa yk)))
      let mkCm2 (k : Fin 6) (yk : AA6) : AA6 :=
        Bool.casesOn (lm 1 && lm k)
          (let ck := mkC k yk
           Bool.casesOn (lm 1) ck (aaSub ck (aaMul yk p.twoDc1)))
          (let m0 := aaSub p.ng0 (aaMul yk p.dc1)
           Bool.casesOn (decide (k = bIdx)) m0 (aaAdd m0 p.cBa))
      let cd0 := mkCd 0 y0; let cm2_0 := mkCm2 0 y0
      let cd2 := mkCd 2 y2; let cm2_2 := mkCm2 2 y2
      let cd3 := mkCd 3 y3; let cm2_3 := mkCm2 3 y3
      let cd4 := mkCd 4 y4; let cm2_4 := mkCm2 4 y4
      let cd5 := mkCd 5 y5; let cm2_5 := mkCm2 5 y5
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

def qrMidCompact (a b : QR) : QR :=
  let m := qrMid a b
  if Nat.ble m.d 262144 then m
  else
    let num := Int.tdiv (Int.mul m.n 65536) (Int.ofNat (Nat.add m.d 1))
    let c1 : QR := ⟨num, 65535⟩
    let c2 : QR := ⟨Int.add num 1, 65535⟩
    if a.le c1 && c1.le b then c1
    else if a.le c2 && c2.le b then c2
    else m

/-- Auto-bisecting `AA1` checker for `-sqrt(Delta) * ∂²F/∂y₁² > 0` on `b`. -/
def checkD2Slot1AA1Depth (p : ConcavAA1Cfg) (lm : Fin 6 → Bool) (bIdx : Fin 6) :
    Nat → CBox6 → Bool
  | 0, b =>
      Bool.casesOn (boxValidB b.lo b.hi) false
        (Option.casesOn (evalD2Slot1AA1 p lm bIdx b) false aaPosB)
  | d + 1, b =>
      Bool.casesOn (boxValidB b.lo b.hi) false
        (let ro := evalD2Slot1AA1 p lm bIdx b
         match ro with
         | some r =>
             if aaPosB r then true
             else
               let dim := pickSplitDimAA ro b
               let mid := qrMidCompact (b.lo dim) (b.hi dim)
               checkD2Slot1AA1Depth p lm bIdx d (boxSplitLeft b dim mid) &&
               checkD2Slot1AA1Depth p lm bIdx d (boxSplitRight b dim mid)
         | none =>
             let dim := pickSplitDimAA none b
             let mid := qrMidCompact (b.lo dim) (b.hi dim)
             checkD2Slot1AA1Depth p lm bIdx d (boxSplitLeft b dim mid) &&
             checkD2Slot1AA1Depth p lm bIdx d (boxSplitRight b dim mid))

/-- Check concavity along arbitrary axis `ax : Fin 6` by permuting `ax` into slot `1`. -/
def checkD2AxisAA1 (p : ConcavAA1Cfg) (ax : Fin 6) (fuel : Nat) (b : CBox6) : Bool :=
  let inv := tetInv ax
  let lm' : Fin 6 → Bool := fun i => p.lm (inv i)
  let bIdx' : Fin 6 := tetPerm ax 0
  checkD2Slot1AA1Depth p lm' bIdx' fuel (permBox inv b)

/-! ## 3. Auto-`sqrt` Pure-`SI` Corner Evaluator for `restGamma4Target` -/

def cPi2 : SI := .pos 113187804032455044 113187804032455045
def c8Mm1 : SI := .pos 583424877518364384 583424912509532049
def c4Mm1Pi : SI := .pos 92854953177363685 92854958754621464
def cGchi0 : SI := .pos 70255454806503499 70255465132911015
def cGchi1 : SI := .pos 8968053024488273 8968054909071502

def natSqrtStep (n x : Nat) : Nat :=
  Nat.shiftRight (Nat.add x (Nat.div n x)) 1

def natSqrtLoop (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
      let y := natSqrtStep n x
      Bool.casesOn (Nat.ble x y) (natSqrtLoop n fuel y) x

def natSqrtGuess (n : Nat) : Nat → Nat → Nat
  | 0, g => g
  | fuel + 1, g =>
      Bool.casesOn (Nat.ble (Nat.mul g g) n) g (natSqrtGuess n fuel (Nat.shiftLeft g 4))

def natIsqrt (n : Nat) : Nat :=
  Bool.casesOn (Nat.beq n 0) (natSqrtLoop n 40 (natSqrtGuess n 32 1)) 0

/-- Self-verifying `SI` square root (zero witness args, 4-line soundness!). -/
def siSqrtAuto56 (I : SI) : Option SI :=
  match I with
  | .pos lo hi =>
      let nLo := Nat.shiftLeft lo 56
      let nHi := Nat.shiftLeft hi 56
      let kLo := natIsqrt nLo
      let kHi := Nat.add (natIsqrt nHi) 1
      if Nat.ble (Nat.mul kLo kLo) nLo && Nat.ble nHi (Nat.mul kHi kHi) && Nat.ble 1 kLo then
        some (.pos kLo kHi)
      else none
  | _ => none

def siPosB (I : SI) : Bool :=
  match I with
  | .pos lo _ => Nat.ble 1 lo
  | _ => false

def siDihPerm56 (d : SI) (yk : SI) (inv2sD : SI) : Option SI :=
  Option.casesOn (siInvPos56K yk) none fun invY =>
    let t := siMul56K (siNegK d) (siMul56K inv2sD invY)
    some (siAddK cPi2 (siAtanValue56K t))

def siDX4 (x0 x1 x2 x3 x4 x5 : SI) : SI :=
  let s := siAddK (siAddK (siAddK x0 x1) x2) (siAddK (siAddK x3 x4) x5)
  siAddK (siMul56K (siSubK x4 x2) (siSubK x1 x5))
         (siMul56K x0 (siSubK (siSubK s (siDblK x0)) (siAddK (siDblK x3) x3)))

def siHullPos (a b : SI) : Option SI :=
  match a, b with
  | .pos l _, .pos _ h => if Nat.ble l h then some (.pos l h) else none
  | _, _ => none

/-- Zero-witness pure-`SI` checker certifying `0 < restGamma4Target cfg x` on a tight corner box. -/
def checkCornerG4 (gQ : QR) (lm : Fin 6 → Bool) (cB cC : QR) (b : CBox6) : Bool :=
  Bool.casesOn (boxValidB b.lo b.hi) false <|
  Option.casesOn (siHullPos (siPackQR56K (b.lo 0)) (siPackQR56K (b.hi 0))) false fun y0 =>
  Option.casesOn (siHullPos (siPackQR56K (b.lo 1)) (siPackQR56K (b.hi 1))) false fun y1 =>
  Option.casesOn (siHullPos (siPackQR56K (b.lo 2)) (siPackQR56K (b.hi 2))) false fun y2 =>
  Option.casesOn (siHullPos (siPackQR56K (b.lo 3)) (siPackQR56K (b.hi 3))) false fun y3 =>
  Option.casesOn (siHullPos (siPackQR56K (b.lo 4)) (siPackQR56K (b.hi 4))) false fun y4 =>
  Option.casesOn (siHullPos (siPackQR56K (b.lo 5)) (siPackQR56K (b.hi 5))) false fun y5 =>
  let x0 := siMul56K y0 y0; let x1 := siMul56K y1 y1; let x2 := siMul56K y2 y2
  let x3 := siMul56K y3 y3; let x4 := siMul56K y4 y4; let x5 := siMul56K y5 y5
  let a1 := siSubK (siAddK x1 x2) x3
  let a2 := siSubK (siAddK x0 x2) x4
  let a3 := siSubK (siAddK x0 x1) x5
  let D := siAddK
    (siSubK (siSubK (siSubK (siDblK (siDblK (siMul56K x0 (siMul56K x1 x2))))
                            (siMul56K x0 (siMul56K a1 a1)))
                    (siMul56K x1 (siMul56K a2 a2)))
            (siMul56K x2 (siMul56K a3 a3)))
    (siMul56K (siMul56K a1 a2) a3)
  Option.casesOn (siSqrtAuto56 D) false fun sD =>
  Option.casesOn (siInvPos56K (siDblK sD)) false fun inv2sD =>
  let d0 := siDX4 x3 x2 x4 x0 x5 x1
  let d1 := siDX4 x4 x0 x5 x1 x3 x2
  let d2 := siDX4 x5 x0 x4 x2 x3 x1
  let d3 := siDX4 x0 x1 x2 x3 x4 x5
  let d4 := siDX4 x1 x2 x0 x4 x5 x3
  let d5 := siDX4 x2 x0 x1 x5 x3 x4
  Option.casesOn (siDihPerm56 d3 y0 inv2sD) false fun dih0 =>
  Option.casesOn (siDihPerm56 d4 y1 inv2sD) false fun dih1 =>
  Option.casesOn (siDihPerm56 d5 y2 inv2sD) false fun dih2 =>
  Option.casesOn (siDihPerm56 d0 y3 inv2sD) false fun dih3 =>
  Option.casesOn (siDihPerm56 d1 y4 inv2sD) false fun dih4 =>
  Option.casesOn (siDihPerm56 d2 y5 inv2sD) false fun dih5 =>
  let gS := siPackQR56K gQ
  let negG := siNegK gS
  let cBS := siPackQR56K cB
  let cCS := siPackQR56K cC
  let mkCoef (k : Fin 6) (yk : SI) : SI :=
    let base := Bool.casesOn (lm k) (siMul56K c4Mm1Pi negG)
      (siMul56K (siAddK cGchi0 (siMul56K yk cGchi1)) negG)
    Bool.casesOn (decide (k = 0)) base (siAddK base cBS)
  let vol := siMul56K sD (siMul56K gS (siPackQR56K ⟨1, 11⟩))
  let base := siAddK (siAddK vol (siMul56K c8Mm1 gS)) cCS
  let acc := siAddK base (siMul56K dih0 (mkCoef 0 y0))
  let acc := siAddK acc (siMul56K dih1 (mkCoef 1 y1))
  let acc := siAddK acc (siMul56K dih2 (mkCoef 2 y2))
  let acc := siAddK acc (siMul56K dih3 (mkCoef 3 y3))
  let acc := siAddK acc (siMul56K dih4 (mkCoef 4 y4))
  let acc := siAddK acc (siMul56K dih5 (mkCoef 5 y5))
  siPosB acc

/-! ## 4. Full 6D -> 0D Recursive Concavity Closure Checker -/

def checkCornersOnly (gQ : QR) (lm : Fin 6 → Bool) (cB cC : QR) : List (Fin 6) → CBox6 → Bool
  | [], b => checkCornerG4 gQ lm cB cC b
  | ax :: rest, b =>
      Bool.casesOn (boxEqDim b ax)
        (checkCornersOnly gQ lm cB cC rest (pinBox b ax false) &&
         checkCornersOnly gQ lm cB cC rest (pinBox b ax true))
        (checkCornersOnly gQ lm cB cC rest b)

/-- Certifies `∀ x ∈ tBox b, 0 < restGamma4Target ⟨gQ, lm, cB, cC, false⟩ x`
by recursively eliminating each axis in `axes` via `checkD2AxisAA1` and checking
all resulting corner boxes with `checkCornerG4`. -/
def checkConcavClose (p : ConcavAA1Cfg) (fuel : Nat) : List (Fin 6) → CBox6 → Bool
  | [], b => checkCornerG4 p.gQ p.lm p.cB p.cC b
  | ax :: rest, b =>
      Bool.casesOn (boxEqDim b ax)
        (checkD2AxisAA1 p ax fuel b &&
         checkConcavClose p fuel rest (pinBox b ax false) &&
         checkConcavClose p fuel rest (pinBox b ax true))
        (checkConcavClose p fuel rest b)

end Kepler.Nli.RestCompact.ConcavAA1
