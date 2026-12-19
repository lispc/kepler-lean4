/-
Kepler.Nli.LpCompact.W1.CosElimFast — Compact Zero-Mathlib `CosElim` DAG Builder.

Replaces the 6-chained degree-11 Horner Taylor `-sin(t)` polynomial in `mkCosElimNodes`
(7 non-const muls, 5 const muls, 19 nodes) and the 6-term affine expansion with:
1. Wing-symmetric affine bundling `Lc0 - pi/2 + y4 + c1*y1 + cW*(y2 + y3 + y5 + y6)`
   (cuts 4 const muls to 1 const mul).
2. Degree-7 Horner Taylor `-sin(t) = t * (-1 + t^2*(1/6 + t^2*(-1/120 + t^2/5040)))`
   (cuts 2 `ka=2 x ka=2` Hessian multiplications = ~192 `si_mul`s per leaf, `rem <= |t|^9 / 9!`).
3. Optional degree-5 Horner Taylor (`deg5 = true`, cuts 3 `ka=2 x ka=2` muls, `rem <= |t|^7 / 7!`).

Strictly zero-Mathlib; leaves `Core.lean` and `BridgesBase.lean` untouched.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCore

@[expose] public section

namespace Kepler.Nli.LpCompact.W1

open OxI
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks)
open Kepler.Nli.Engines.LpCompact (lpPreludeNodes upsBlock d4Block)

set_option autoImplicit false

/-- Builds 0-`atan`, 0-`inv`, 0-`Delta` wing-symmetric `slot=0, negSign=false` CosElim DAG
for `L(y) = Lc0 + c1*y1 + cW*(y2+y3+y5+y6) + y4 < dihY y1 y2 y3 y4 y5 y6`. -/
def mkCosElimSym7Nodes (deg5 : Bool) (Lc0 c1 cW remQ : QR)
    (u0 u1 u2 u3 v0 v1 v2 v3 : QR) : List (NNode 6) :=
  let p0 := lpPreludeNodes                     -- 0..23
  -- 24..35: t = (Lc0 - pi/2) + y4 + c1*y1 + cW*(y2+y3+y5+y6)
  let bT : List (NNode 6) := [
    mkc Lc0,         -- 24: Lc0
    mk2 3 24 17,     -- 25: Lc0 - pi/2
    mk2 2 25 3,      -- 26: Lc0 - pi/2 + y4
    mkc c1,          -- 27: c1
    mk2 4 0 27,      -- 28: c1 * y1
    mk2 2 26 28,     -- 29: Lc0 - pi/2 + y4 + c1*y1
    mk2 2 1 2,       -- 30: y2 + y3
    mk2 2 4 5,       -- 31: y5 + y6
    mk2 2 30 31,     -- 32: y2 + y3 + y5 + y6
    mkc cW,          -- 33: cW
    mk2 4 32 33,     -- 34: cW * (y2 + y3 + y5 + y6)
    mk2 2 29 34      -- 35: t
  ]
  -- 36..: Horner Taylor polynomial for `-sin(t)` minus `remQ`
  let bPoly : List (NNode 6) :=
    if deg5 then
      [ mk2 4 35 35,       -- 36: t2
        mkc ⟨-1, 119⟩,     -- 37: -1/120
        mk2 4 36 37,       -- 38: -t2/120
        mkc ⟨1, 5⟩,        -- 39: 1/6
        mk2 2 39 38,       -- 40: 1/6 - t2/120
        mk2 4 36 40,       -- 41: t2*(1/6 - t2/120)
        mkc ⟨-1, 0⟩,       -- 42: -1
        mk2 2 42 41,       -- 43: -1 + t2*(...)
        mk2 4 35 43,       -- 44: -sin_poly5(t)
        mkc remQ,          -- 45: remQ
        mk2 3 44 45 ]      -- 46: cos_lb
    else
      [ mk2 4 35 35,       -- 36: t2
        mkc ⟨1, 5039⟩,     -- 37: 1/5040
        mk2 4 36 37,       -- 38: t2/5040
        mkc ⟨-1, 119⟩,     -- 39: -1/120
        mk2 2 39 38,       -- 40: -1/120 + t2/5040
        mk2 4 36 40,       -- 41: t2*(...)
        mkc ⟨1, 5⟩,        -- 42: 1/6
        mk2 2 42 41,       -- 43: 1/6 + t2*(...)
        mk2 4 36 43,       -- 44: t2*(...)
        mkc ⟨-1, 0⟩,       -- 45: -1
        mk2 2 45 44,       -- 46: -1 + t2*(...)
        mk2 4 35 46,       -- 47: -sin_poly7(t)
        mkc remQ,          -- 48: remQ
        mk2 3 47 48 ]      -- 49: cos_lb
  let cosIdx := 35 + bPoly.length
  let b1 := 36 + bPoly.length
  let bu1 := upsBlock 6 7 11 b1;       let u1Idx := b1 + 5
  let bu2 := upsBlock 6 8 10 (b1 + 6); let u2Idx := b1 + 11
  let b2 := b1 + 12
  let bSu : List (NNode 6) := [
    mks u1Idx u0 u1 u2 u3,       -- b2+0: sqrt(u126)
    mks u2Idx v0 v1 v2 v3,       -- b2+1: sqrt(u135)
    mk2 4 b2 (b2+1)              -- b2+2: sqrt(u126)*sqrt(u135)
  ]
  let suIdx := b2 + 2
  let b3 := b2 + 3
  let bS : List (NNode 6) := [
    mk2 2 6 7, mk2 2 b3 8, mk2 2 9 10, mk2 2 (b3+2) 11, mk2 2 (b3+1) (b3+3)
  ]
  let idxS := b3 + 4
  let b4 := b3 + 5
  let bd4 := d4Block 6 7 8 9 10 11 idxS b4
  let d4Idx := b4 + 8
  let b5 := b4 + 9
  let bRoot : List (NNode 6) := [
    mk2 4 cosIdx suIdx,
    mk2 3 b5 d4Idx
  ]
  p0 ++ bT ++ bPoly ++ bu1 ++ bu2 ++ bSu ++ bS ++ bd4 ++ bRoot

def mkCosElimSymFastAdapter (deg5 : Bool) (Lc0 c1 cW remQ : QR) :
    Nat → List QR → List (NNode 6)
  | _, [u0, u1, u2, u3, v0, v1, v2, v3] => mkCosElimSym7Nodes deg5 Lc0 c1 cW remQ u0 u1 u2 u3 v0 v1 v2 v3
  | _, _ => []

end Kepler.Nli.LpCompact.W1
