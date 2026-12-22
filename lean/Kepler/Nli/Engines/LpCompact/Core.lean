/-
Kepler.Nli.Engines.LpCompact.Core — Zero-Mathlib Shared LP Compact Engine Core.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.OxCompact.Core`
(which itself imports ONLY `Kepler.OxIsland.PackedFastDefs`, pure `Init`).
All legacy signed-`Int` `FQI` evaluators (`pEvalRoot`, `pCheckQuadCert`, `pCheckMonoDir`,
`pCheckConcave`, `pCheckDualChol`, `checkLpTreeL2Plus`) have been retired.

Contents:
1. Integer rounding helpers (`pFloorDiv`, `pCeilDiv`), `vec6Nat`, `boxPinFace`, `memSymPair`, `cbox_ext`.
2. Linear pruning guards (`LpGuard`, `guardInterval`, `guardPrunedB`, `guardActiveB`,
   `guardMonoSafeB`, `guardConcSafeB`) and recursive cover tree `LpTreeL2Plus`.
3. Shared LP prelude & reusable DAG blocks + 12 parametric DAG builders & adapters
   (`mkCleanDeriv`, `mkDirtyDeriv`, `mkEulerTaum`, `mkCosElim`, `mkRhazimCos`, `mkSolTan`,
   `mkMOnly`, `mkMu`, `mkUy2`, `mkCleanDerivLin`, `mkPureConc`, `mkSimplexConc`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.OxCompact.Core

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 mk2 mkc mks mk7)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. Pure-`Init` Arithmetic & Vector Helpers -/

/-- Exact floor division `⌊a / b⌋` for `b > 0` (`Int.ediv` is Euclidean floor). -/
def pFloorDiv (a b : Int) : Int := a.ediv b

/-- Exact ceiling division `⌈a / b⌉` for `b > 0`. -/
def pCeilDiv (a b : Int) : Int := (a + b - 1).ediv b


/-- Pure-`Init` 6-element `Nat` vector constructor for `lam1024` shifts. -/
def vec6Nat (a0 a1 a2 a3 a4 a5 : Nat) : Fin 6 → Nat :=
  vec6 a0 a1 a2 a3 a4 a5

/-! ## 3. Generic helper `boxPinFace` & `memSymPair` -/

/-- Pin coordinate `d` of box `b` to its lower (`toHi = false`) or upper (`toHi = true`) face. -/
def boxPinFace (b : CBox6) (d : Fin 6) (toHi : Bool) : CBox6 :=
  let v := if toHi then b.hi d else b.lo d
  ⟨fun i => if i = d then v else b.lo i, fun i => if i = d then v else b.hi i⟩

/-- Check that `(a, b)` is one of the allowed WLOG symmetry pairs `x a ≤ x b`. -/
def memSymPair (pairs : List (Fin 6 × Fin 6)) (a b : Fin 6) : Bool :=
  pairs.any (fun p => p.1 == a && p.2 == b)

/-! ## 4. Shared LP prelude & reusable DAG blocks -/

/-- 24-node lightweight LP prelude (ZERO `Delta`, ZERO `sqrt`):
- `0..5`: `y0..y5`
- `6..11`: `x0..x5 = y_i^2`
- `12..16`: `0, 1, 2, 3, 4`
- `17..23`: tag-7 constants `pi/2, pi/4, pi, sol0, const1, rhoSlope, sqrt8`. -/
def lpPreludeNodes : List (NNode 6) := [
  mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0,
  mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5,
  mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
  mk7 0, mk7 1, mk7 2, mk7 3, mk7 4, mk7 5, mk7 6
]

/-- 27-node Euler `Delta`, `sqrt(Delta)`, `S = sum x_i`, and `2*sqrt(Delta)` block
appended at `base = 24`:
- `base+1`: `a1 = x1+x2-x3`
- `base+5`: `a2 = x0+x2-x4`
- `base+9`: `a3 = x0+x1-x5`
- `base+20`: `Delta`
- `base+21`: `sqrt(Delta)`
- `base+25`: `S = x0+x1+x2+x3+x4+x5`
- `base+26`: `2*sqrt(Delta)`. -/
def lpDeltaBlock (s0 s1 s2 s3 : QR) (base : Nat) : List (NNode 6) := [
  mk2 2 7 8,                   -- base+0: x1+x2
  mk2 3 base 9,                -- base+1: a1 = x1+x2-x3
  mk2 4 (base+1) (base+1),     -- base+2: a1^2
  mk2 4 6 (base+2),            -- base+3: x0*a1^2
  mk2 2 6 8,                   -- base+4: x0+x2
  mk2 3 (base+4) 10,           -- base+5: a2 = x0+x2-x4
  mk2 4 (base+5) (base+5),     -- base+6: a2^2
  mk2 4 7 (base+6),            -- base+7: x1*a2^2
  mk2 2 6 7,                   -- base+8: x0+x1
  mk2 3 (base+8) 11,           -- base+9: a3 = x0+x1-x5
  mk2 4 (base+9) (base+9),     -- base+10: a3^2
  mk2 4 8 (base+10),           -- base+11: x2*a3^2
  mk2 4 6 16,                  -- base+12: x0*4
  mk2 4 7 8,                   -- base+13: x1*x2
  mk2 4 (base+12) (base+13),   -- base+14: 4*x0*x1*x2
  mk2 3 (base+14) (base+3),    -- base+15
  mk2 3 (base+15) (base+7),    -- base+16
  mk2 3 (base+16) (base+11),   -- base+17
  mk2 4 (base+1) (base+5),     -- base+18: a1*a2
  mk2 4 (base+18) (base+9),    -- base+19: a1*a2*a3
  mk2 2 (base+17) (base+19),   -- base+20: Delta
  mks (base+20) s0 s1 s2 s3,   -- base+21: sqrt(Delta)
  mk2 2 9 10,                  -- base+22: x3+x4
  mk2 2 (base+22) 11,          -- base+23: x3+x4+x5
  mk2 2 (base+8) 8,            -- base+24: x0+x1+x2
  mk2 2 (base+24) (base+23),   -- base+25: S
  mk2 4 (base+21) 14           -- base+26: 2*sqrt(Delta)
]

/-- Cyclic 3-slot permutation for `dih1/dih2/dih3` (also used by `CleanDeriv` / `DirtyDeriv`). -/
def cycPerm (k : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  match k with
  | 0 => (0, 1, 2, 3, 4, 5)
  | 1 => (1, 2, 0, 4, 5, 3)
  | _ => (2, 0, 1, 5, 3, 4)

/-- 3-state Möbius dihedral block (`tag = 0` plain, `1` `shift_lo`, `2` `shift_hi`).
Assumes `lpPreludeNodes ++ lpDeltaBlock` sits at indices `0..50` (`S = 49`, `2*sqrt(Delta) = 50`). -/
def lpDihBlock (k tag base : Nat) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm k
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let core : List (NNode 6) := [
    mk2 3 x5 x3,               -- base+0: x5 - x3
    mk2 3 x2 x6,               -- base+1: x2 - x6
    mk2 4 base (base+1),       -- base+2: (x5-x3)*(x2-x6)
    mk2 4 x4 15,               -- base+3: x4*3
    mk2 4 x1 14,               -- base+4: x1*2
    mk2 3 49 (base+4),         -- base+5: S - 2*x1
    mk2 3 (base+5) (base+3),   -- base+6: S - 2*x1 - 3*x4
    mk2 4 x1 (base+6),         -- base+7: x1*(S - 2*x1 - 3*x4)
    mk2 2 (base+2) (base+7),   -- base+8: deltaX4
    mk2 3 12 (base+8),         -- base+9: -deltaX4
    mk2 4 i1 50,               -- base+10: y_{i1} * (2*sqrt(Delta))
    mk2 5 (base+10) 0,         -- base+11: inv(denom)
    mk2 4 (base+9) (base+11)   -- base+12: t = -deltaX4 / (2*y_{i1}*sqrt(Delta))
  ]
  if tag == 0 then
    core ++ [mk2 11 (base+12) 0, mk2 2 17 (base+13)]
  else if tag == 1 then
    core ++ [
      mk2 2 (base+12) 13,        -- base+13: t + 1
      mk2 3 13 (base+12),        -- base+14: 1 - t
      mk2 5 (base+14) 0,         -- base+15: inv(1 - t)
      mk2 4 (base+13) (base+15), -- base+16: u = (t+1)/(1-t)
      mk2 11 (base+16) 0,        -- base+17: atan(u)
      mk2 2 18 (base+17)         -- base+18: pi/4 + atan(u)
    ]
  else
    core ++ [
      mk2 3 (base+12) 13,        -- base+13: t - 1
      mk2 2 (base+12) 13,        -- base+14: t + 1
      mk2 5 (base+14) 0,         -- base+15: inv(t + 1)
      mk2 4 (base+13) (base+15), -- base+16: u = (t-1)/(t+1)
      mk2 11 (base+16) 0,        -- base+17: atan(u)
      mk2 4 18 15,               -- base+18: (pi/4) * 3
      mk2 2 (base+18) (base+17)  -- base+19: 3*pi/4 + atan(u)
    ]

/-- Helper: `xrr(ya, yb, yc) = 4 * (yc^2 - (ya - yb)^2) * inv(ya * yb)` (8 nodes, result at `base+7`). -/
def xrrBlock (ya yb yc base : Nat) : List (NNode 6) := [
  mk2 3 ya yb,                -- base+0: ya - yb
  mk2 4 base base,            -- base+1: (ya - yb)^2
  mk2 3 (6 + yc) (base+1),    -- base+2: yc^2 - (ya - yb)^2
  mk2 4 (base+2) 16,          -- base+3: (yc^2 - (ya - yb)^2) * 4
  mk2 4 ya yb,                -- base+4: ya * yb
  mk2 5 (base+4) 0,           -- base+5: inv(ya * yb)
  mk2 4 (base+3) (base+5)     -- base+6: xrr(ya, yb, yc)
]

/-- Helper: `rho(y_i) = 1 + (y_i - 2) * rhoSlope` (3 nodes, result at `base+2`). -/
def rhoBlock (yi base : Nat) : List (NNode 6) := [
  mk2 3 yi 14,                -- base+0: y_i - 2
  mk2 4 base 22,              -- base+1: (y_i - 2) * rhoSlope
  mk2 2 13 (base+1)           -- base+2: 1 + (y_i - 2) * rhoSlope
]

/-- Helper: `upsX(xa, xb, xc) = 4*(xa*xb) - (xa + xb - xc)^2` (6 nodes, result at `base+5`). -/
def upsBlock (xa xb xc base : Nat) : List (NNode 6) := [
  mk2 2 xa xb,                -- base+0: xa + xb
  mk2 3 base xc,              -- base+1: xa + xb - xc
  mk2 4 (base+1) (base+1),    -- base+2: (xa + xb - xc)^2
  mk2 4 xa xb,                -- base+3: xa * xb
  mk2 4 (base+3) 16,          -- base+4: (xa * xb) * 4
  mk2 3 (base+4) (base+2)     -- base+5: upsX(xa, xb, xc)
]

/-- Helper: `deltaX4` using `S` at index `idxS` (9 nodes, result at `base+8`). -/
def d4Block (x1 x2 x3 x4 x5 x6 idxS base : Nat) : List (NNode 6) := [
  mk2 3 x5 x3,                -- base+0: x5 - x3
  mk2 3 x2 x6,                -- base+1: x2 - x6
  mk2 4 base (base+1),        -- base+2: (x5 - x3)*(x2 - x6)
  mk2 4 x4 15,                -- base+3: x4 * 3
  mk2 4 x1 14,                -- base+4: x1 * 2
  mk2 3 idxS (base+4),        -- base+5: S - 2*x1
  mk2 3 (base+5) (base+3),    -- base+6: S - 2*x1 - 3*x4
  mk2 4 x1 (base+6),          -- base+7: x1 * (S - 2*x1 - 3*x4)
  mk2 2 (base+2) (base+7)     -- base+8: deltaX4
]

/-! ## 5. Parametric DAG Builder 1: `mkCleanDerivNodes` (0-`atan`, 0-`sqrt` `num1`) -/

/-- Builds `±num1(e1, e2, e3, u, v, w)` for clean slot `slot ∈ {0=y4, 1=y5, 2=y6}` of `taumCombo aDih`. -/
def mkCleanDerivNodes (slot : Fin 3) (negate : Bool) (aDih : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm slot.val
  let p0 := lpPreludeNodes                    -- len 24
  let bu := xrrBlock i2 i3 i4 24              -- 24..30, u = 30
  let bv := xrrBlock i1 i3 i5 31              -- 31..37, v = 37
  let bw := xrrBlock i1 i2 i6 38              -- 38..44, w = 44
  let br1 := rhoBlock i1 45                   -- 45..47, r1 = 47
  let br2 := rhoBlock i2 48                   -- 48..50, r2 = 50
  let br3 := rhoBlock i3 51                   -- 51..53, r3 = 53
  -- Add `aDih` to whichever rotated rho corresponds to original slot 0:
  let ba : List (NNode 6) := [
    mkc aDih,                                 -- 54: aDih
    mk2 2 (if i1 == 0 then 47 else if i2 == 0 then 50 else 53) 54 -- 55: rho(y0) + aDih
  ]
  let e1 := if i1 == 0 then 55 else 47
  let e2 := if i2 == 0 then 55 else 50
  let e3 := if i3 == 0 then 55 else 53
  -- 56..73: N = 4 * (u * ((16 - u)*e1 - (8 - v)*e2 - (8 - w)*e3) - 8 * (v - w) * (e2 - e3))
  let body : List (NNode 6) := [
    mkc ⟨8, 0⟩,             -- 56: 8
    mkc ⟨16, 0⟩,            -- 57: 16
    mk2 3 57 30,            -- 58: 16 - u
    mk2 3 56 37,            -- 59: 8 - v
    mk2 3 56 44,            -- 60: 8 - w
    mk2 4 58 e1,            -- 61: (16 - u) * e1
    mk2 4 59 e2,            -- 62: (8 - v) * e2
    mk2 4 60 e3,            -- 63: (8 - w) * e3
    mk2 3 61 62,            -- 64
    mk2 3 64 63,            -- 65: (16 - u)*e1 - (8 - v)*e2 - (8 - w)*e3
    mk2 4 30 65,            -- 66: u * (...)
    mk2 3 37 44,            -- 67: v - w
    mk2 3 e2 e3,            -- 68: e2 - e3
    mk2 4 67 68,            -- 69: (v - w)*(e2 - e3)
    mk2 4 69 56,            -- 70: (v - w)*(e2 - e3) * 8
    mk2 3 66 70,            -- 71: inner
    mk2 4 71 16             -- 72: num1
  ]
  let tail : List (NNode 6) := if negate then [mk2 3 12 72] else []
  p0 ++ bu ++ bv ++ bw ++ br1 ++ br2 ++ br3 ++ ba ++ body ++ tail

/-! ## 6. Parametric DAG Builder 2: `mkDirtyDerivNodes` (1-`atan`, 1-`sqrt` dirty `y1/y2/y3`) -/

/-- Builds `± ∂(taum + aDih * dihY)/∂y_{kDirty+1}` for `kDirty ∈ {0=y1, 1=y2, 2=y3}`. -/
def mkDirtyDerivNodes (kDirty : Fin 3) (negate : Bool) (aDih : QR) (tag : Nat)
    (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm kDirty.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let p0 := lpPreludeNodes                     -- 0..23
  let bd := lpDeltaBlock s0 s1 s2 s3 24        -- 24..50 (sqrtD = 45, S = 49, 2*sqrtD = 50)
  let bdih := lpDihBlock kDirty.val tag 51     -- 51..(51+len-1)
  let dihIdx := 51 + bdih.length - 1
  let b := 51 + bdih.length
  -- b+0: rhoSlope * dih_k
  let bAtan : List (NNode 6) := [mk2 4 dihIdx 22]
  let b1 := b + 1
  -- b1..b1+5: u126 = ups(x1, x2, x6); b1+6..b1+11: u135 = ups(x1, x3, x5)
  let bu1 := upsBlock x1 x2 x6 b1              -- res = b1+5
  let u126Idx := b1 + 5
  let bu2 := upsBlock x1 x3 x5 (b1 + 6)        -- res = b1+11
  let u135Idx := b1 + 11
  let b2 := b1 + 12
  -- b2+0: inv(u126), b2+1: inv(u135)
  let bInvU : List (NNode 6) := [mk2 5 u126Idx 0, mk2 5 u135Idx 0]
  let invU126 := b2; let invU135 := b2 + 1
  let b3 := b2 + 2
  -- d4_1, d4_2, d4_3 (9 nodes each)
  let bd41 := d4Block x1 x2 x3 x4 x5 x6 49 b3;        let d41 := b3 + 8
  let bd42 := d4Block x2 x3 x1 x5 x6 x4 49 (b3 + 9);  let d42 := b3 + 17
  let bd43 := d4Block x3 x1 x2 x6 x4 x5 49 (b3 + 18); let d43 := b3 + 26
  let b4 := b3 + 27
  -- Algebraic numerators g1_num, g2_num, g3_num (29 nodes):
  let bG : List (NNode 6) := [
    mk2 4 x1 15,                 -- b4+0: 3*x1
    mk2 4 x4 15,                 -- b4+1: 3*x4
    mk2 3 49 b4,                 -- b4+2: S - 3*x1
    mk2 3 (b4+2) (b4+1),         -- b4+3: dd4_1 = S - 3*x1 - 3*x4
    mk2 3 12 (b4+3),             -- b4+4: -dd4_1
    mk2 2 x2 x6,                 -- b4+5: x2 + x6
    mk2 3 (b4+5) x1,             -- b4+6: x2 + x6 - x1
    mk2 4 (b4+6) invU126,        -- b4+7: (x2+x6-x1)/u126
    mk2 2 x3 x5,                 -- b4+8: x3 + x5
    mk2 3 (b4+8) x1,             -- b4+9: x3 + x5 - x1
    mk2 4 (b4+9) invU135,        -- b4+10: (x3+x5-x1)/u135
    mk2 2 (b4+7) (b4+10),        -- b4+11
    mk2 4 d41 (b4+11),           -- b4+12
    mk2 2 (b4+4) (b4+12),        -- b4+13: g1_num
    mk2 5 i2 0,                  -- b4+14: inv(y2)
    mk2 4 i1 (b4+14),            -- b4+15: y1 / y2
    mk2 3 x2 x3,                 -- b4+16: x2 - x3
    mk2 2 (b4+16) x4,            -- b4+17: x2 - x3 + x4
    mk2 3 12 (b4+17),            -- b4+18: -(x2 - x3 + x4)
    mk2 4 d42 (b4+7),            -- b4+19: d4_2 * (x2+x6-x1)/u126
    mk2 2 (b4+18) (b4+19),       -- b4+20
    mk2 4 (b4+15) (b4+20),       -- b4+21: g2_num
    mk2 5 i3 0,                  -- b4+22: inv(y3)
    mk2 4 i1 (b4+22),            -- b4+23: y1 / y3
    mk2 3 x3 x2,                 -- b4+24: x3 - x2
    mk2 2 (b4+24) x4,            -- b4+25: x3 - x2 + x4
    mk2 3 12 (b4+25),            -- b4+26: -(x3 - x2 + x4)
    mk2 4 d43 (b4+10),           -- b4+27: d4_3 * (x3+x5-x1)/u135
    mk2 2 (b4+26) (b4+27),       -- b4+28
    mk2 4 (b4+23) (b4+28)        -- b4+29: g3_num
  ]
  let g1Idx := b4 + 13; let g2Idx := b4 + 21; let g3Idx := b4 + 29
  let b5 := b4 + 30
  let br1 := rhoBlock i1 b5;       let r1 := b5 + 2
  let br2 := rhoBlock i2 (b5 + 3); let r2 := b5 + 5
  let br3 := rhoBlock i3 (b5 + 6); let r3 := b5 + 8
  let b6 := b5 + 9
  let ba : List (NNode 6) := [
    mkc aDih,                                 -- b6+0: aDih
    mk2 2 (if i1 == 0 then r1 else if i2 == 0 then r2 else r3) b6 -- b6+1: rho(y0) + aDih
  ]
  let e1 := if i1 == 0 then b6 + 1 else r1
  let e2 := if i2 == 0 then b6 + 1 else r2
  let e3 := if i3 == 0 then b6 + 1 else r3
  let b7 := b6 + 2
  let bFin : List (NNode 6) := [
    mk2 4 e1 g1Idx,              -- b7+0: e1*g1_num
    mk2 4 e2 g2Idx,              -- b7+1: e2*g2_num
    mk2 2 b7 (b7+1),             -- b7+2
    mk2 4 e3 g3Idx,              -- b7+3: e3*g3_num
    mk2 2 (b7+2) (b7+3),         -- b7+4: num_sum
    mk2 5 45 0,                  -- b7+5: inv(sqrtD)
    mk2 4 (b7+4) (b7+5),         -- b7+6: alg
    mk2 2 b (b7+6)               -- b7+7: tot = rhoSlope*dih_k + alg
  ]
  let tail : List (NNode 6) := if negate then [mk2 3 12 (b7+7)] else []
  p0 ++ bd ++ bdih ++ bAtan ++ bu1 ++ bu2 ++ bInvU ++ bd41 ++ bd42 ++ bd43 ++
    bG ++ br1 ++ br2 ++ br3 ++ ba ++ bFin ++ tail

/-! ## 7. Parametric DAG Builder 3: `mkEulerTaumNodes` (Euler-factored `taumCombo + affine`) -/

/-- Structural-recursion helper for `appendAffineTerms` (reduces in kernel `decide` with zero `WellFounded.fix`). -/
def appendAffineAux (cy : Fin 6 → QR) : Nat → Nat → Nat → Nat → List (NNode 6)
  | 0, _, _, _ => []
  | fuel + 1, k, accIdx, base =>
      if h : k < 6 then
        let c := cy ⟨k, h⟩
        if c.n == 0 then
          appendAffineAux cy fuel (k + 1) accIdx base
        else
          let blk : List (NNode 6) := [
            mkc c,                   -- base+0: c_k
            mk2 4 k base,            -- base+1: y_k * c_k (const right)
            mk2 2 accIdx (base+1)    -- base+2: acc + c_k * y_k
          ]
          blk ++ appendAffineAux cy fuel (k + 1) (base + 2) (base + 3)
      else []

/-- Append `c_k * y_k` terms for nonzero `cy k` onto accumulator `accIdx`. -/
def appendAffineTerms (cy : Fin 6 → QR) (k : Nat) (accIdx base : Nat) : List (NNode 6) :=
  appendAffineAux cy (6 - k) k accIdx base

/-- Builds Euler-factored `taum + aDih * dihY + c0 + ∑ cy_k * y_k`:
`2 * atan(sqrt(Delta) / (2*eulerA)) + w1*dih1 + w2*dih2 + w3*dih3 - sol0 + c0 + ∑ cy_k * y_k`,
with per-dihedral Möbius tags `t0 = sig % 4`, `t1 = (sig / 4) % 4`, `t2 = (sig / 16) % 4`. -/
def mkEulerTaumNodes (aDih c0 : QR) (cy : Fin 6 → QR) (sig : Nat)
    (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let t0 := sig % 4
  let t1 := (sig / 4) % 4
  let t2 := (sig / 16) % 4
  let p0 := lpPreludeNodes                     -- 0..23
  let bd := lpDeltaBlock s0 s1 s2 s3 24        -- 24..50 (a1=25, a2=29, a3=33, sqrtD=45, S=49, 2*sqrtD=50)
  -- 51..61: sol = 2 * atan(sqrtD * inv(2*eulerA))
  let bSol : List (NNode 6) := [
    mk2 4 1 2,                   -- 51: y1*y2
    mk2 4 0 51,                  -- 52: y0*y1*y2
    mk2 4 52 14,                 -- 53: 2*y0*y1*y2
    mk2 4 0 25,                  -- 54: y0*a1
    mk2 4 1 29,                  -- 55: y1*a2
    mk2 2 54 55,                 -- 56: y0*a1 + y1*a2
    mk2 4 2 33,                  -- 57: y2*a3
    mk2 2 56 57,                 -- 58: y0*a1 + y1*a2 + y2*a3
    mk2 2 53 58,                 -- 59: 2*eulerA
    mk2 5 59 0,                  -- 60: inv(2*eulerA)
    mk2 4 45 60,                 -- 61: sqrtD * inv(2*eulerA)
    mk2 11 61 0,                 -- 62: atan(...)
    mk2 4 62 14                  -- 63: sol = 2*atan(...)
  ]
  let b0 := 64
  let d0 := lpDihBlock 0 t0 b0;  let idx0 := b0 + d0.length - 1
  let b1 := b0 + d0.length
  let d1 := lpDihBlock 1 t1 b1;  let idx1 := b1 + d1.length - 1
  let b2 := b1 + d1.length
  let d2 := lpDihBlock 2 t2 b2;  let idx2 := b2 + d2.length - 1
  let b := b2 + d2.length
  -- Assemble taumCombo + c0:
  let bTail : List (NNode 6) := [
    mk2 3 0 14,                  -- b+0: y0 - 2
    mk2 4 b 22,                  -- b+1: (y0 - 2) * rhoSlope
    mkc aDih,                    -- b+2: aDih
    mk2 2 (b+1) (b+2),           -- b+3: w1 = (y0 - 2)*rhoSlope + aDih
    mk2 3 1 14,                  -- b+4: y1 - 2
    mk2 4 (b+4) 22,              -- b+5: w2 = (y1 - 2)*rhoSlope
    mk2 3 2 14,                  -- b+6: y2 - 2
    mk2 4 (b+6) 22,              -- b+7: w3 = (y2 - 2)*rhoSlope
    mk2 4 idx0 (b+3),            -- b+8: dih1 * w1
    mk2 4 idx1 (b+5),            -- b+9: dih2 * w2
    mk2 2 (b+8) (b+9),           -- b+10: dih1*w1 + dih2*w2
    mk2 4 idx2 (b+7),            -- b+11: dih3 * w3
    mk2 2 (b+10) (b+11),         -- b+12: weighted dih sum
    mk2 2 63 (b+12),             -- b+13: sol + weighted dih sum
    mk2 3 (b+13) 20,             -- b+14: taum + aDih*dih1
    mkc c0,                      -- b+15: c0
    mk2 2 (b+14) (b+15)          -- b+16: taum + aDih*dih1 + c0
  ]
  let bAff := appendAffineTerms cy 0 (b + 16) (b + 17)
  p0 ++ bd ++ bSol ++ d0 ++ d1 ++ d2 ++ bTail ++ bAff

/-! ## 8. Parametric DAG Builder 4: `mkCosElimNodes` (0-`atan`, 0-`inv`, 0-`Delta` `-sin(L - pi/2)`) -/

/-- Permutation for `dihY` (`0`), `dih2Y` (`1`), `dih3Y` (`2`). -/
def dihSlotPerm (slot : Fin 3) : Nat × Nat × Nat × Nat × Nat × Nat :=
  match slot.val with
  | 0 => (0, 1, 2, 3, 4, 5)
  | 1 => (1, 0, 2, 4, 3, 5)
  | _ => (2, 0, 1, 5, 3, 4)

/-- Builds 0-`atan`, 0-`inv`, 0-`Delta` cosine-eliminated DAG for `±dih_slot(y) + affine > 0`:
- `negSign = false`: `cos_lb(L(y)) * sqrt(u126) * sqrt(u135) - deltaX4`
- `negSign = true`:  `deltaX4 - cos_ub(L(y)) * sqrt(u126) * sqrt(u135)`
where `cos(L) = -sin(L - pi/2)` is bounded by its degree-11 Horner Taylor polynomial `∓ remQ`. -/
def mkCosElimNodes (dihSlot : Fin 3) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR)
    (u0 u1 u2 u3 v0 v1 v2 v3 : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := dihSlotPerm dihSlot
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let p0 := lpPreludeNodes                     -- 0..23
  -- 24..25: Lc0 - pi/2, then append ∑ Ly_k * y_k
  let bT0 : List (NNode 6) := [
    mkc Lc0,                     -- 24: Lc0
    mk2 3 24 17                  -- 25: Lc0 - pi/2
  ]
  let bTAff := appendAffineTerms Ly 0 25 26
  let tIdx := 25 + bTAff.length
  let b := 26 + bTAff.length
  -- Degree-11 Horner polynomial for `-sin(t) = t * (-1 + t^2*(1/6 + ... + t^2*(1/39916800)))`:
  let bPoly : List (NNode 6) := [
    mk2 4 tIdx tIdx,             -- b+0: t2 = t*t
    mkc ⟨1, 39916799⟩,           -- b+1: 1/11!
    mk2 4 b (b+1),               -- b+2
    mkc ⟨-1, 362879⟩,            -- b+3: -1/9!
    mk2 2 (b+3) (b+2),           -- b+4
    mk2 4 b (b+4),               -- b+5
    mkc ⟨1, 5039⟩,               -- b+6: 1/7!
    mk2 2 (b+6) (b+5),           -- b+7
    mk2 4 b (b+7),               -- b+8
    mkc ⟨-1, 119⟩,               -- b+9: -1/5!
    mk2 2 (b+9) (b+8),           -- b+10
    mk2 4 b (b+10),              -- b+11
    mkc ⟨1, 5⟩,                  -- b+12: 1/3!
    mk2 2 (b+12) (b+11),         -- b+13
    mk2 4 b (b+13),              -- b+14
    mkc ⟨-1, 0⟩,                 -- b+15: -1
    mk2 2 (b+15) (b+14),         -- b+16
    mk2 4 tIdx (b+16),           -- b+17: -sin_poly11(t)
    mkc remQ,                    -- b+18: remQ
    if negSign then mk2 2 (b+17) (b+18) else mk2 3 (b+17) (b+18) -- b+19: cos_bnd
  ]
  let cosIdx := b + 19
  let b1 := b + 20
  let bu1 := upsBlock x1 x2 x6 b1;        let u1Idx := b1 + 5
  let bu2 := upsBlock x1 x3 x5 (b1 + 6);  let u2Idx := b1 + 11
  let b2 := b1 + 12
  let bSu : List (NNode 6) := [
    mks u1Idx u0 u1 u2 u3,       -- b2+0: sqrt(u126)
    mks u2Idx v0 v1 v2 v3,       -- b2+1: sqrt(u135)
    mk2 4 b2 (b2+1)              -- b2+2: su = sqrt(u126) * sqrt(u135)
  ]
  let suIdx := b2 + 2
  let b3 := b2 + 3
  -- S = x0+x1+x2+x3+x4+x5 (5 nodes), then d4Block (9 nodes)
  let bS : List (NNode 6) := [
    mk2 2 6 7,                   -- b3+0
    mk2 2 b3 8,                  -- b3+1
    mk2 2 9 10,                  -- b3+2
    mk2 2 (b3+2) 11,             -- b3+3
    mk2 2 (b3+1) (b3+3)          -- b3+4: S
  ]
  let idxS := b3 + 4
  let b4 := b3 + 5
  let bd4 := d4Block x1 x2 x3 x4 x5 x6 idxS b4
  let d4Idx := b4 + 8
  let b5 := b4 + 9
  let bRoot : List (NNode 6) := [
    mk2 4 cosIdx suIdx,          -- b5+0: cos_bnd * su
    if negSign then mk2 3 d4Idx b5 else mk2 3 b5 d4Idx -- b5+1: root!
  ]
  p0 ++ bT0 ++ bTAff ++ bPoly ++ bu1 ++ bu2 ++ bSu ++ bS ++ bd4 ++ bRoot

/-! ## 9. Standard `mkNodes` adapters -/

def mkCleanDerivAdapter (slot : Fin 3) (negate : Bool) (aDih : QR) :
    Nat → List QR → List (NNode 6) :=
  fun _ _ => mkCleanDerivNodes slot negate aDih

def mkDirtyDerivAdapter (kDirty : Fin 3) (negate : Bool) (aDih : QR) :
    Nat → List QR → List (NNode 6)
  | tag, [s0, s1, s2, s3] => mkDirtyDerivNodes kDirty negate aDih tag s0 s1 s2 s3
  | _, _ => []

def mkEulerTaumAdapter (aDih c0 : QR) (cy : Fin 6 → QR) :
    Nat → List QR → List (NNode 6)
  | sig, [s0, s1, s2, s3] => mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3
  | _, _ => []

def mkCosElimAdapter (dihSlot : Fin 3) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR) :
    Nat → List QR → List (NNode 6)
  | _, [u0, u1, u2, u3, v0, v1, v2, v3] =>
      mkCosElimNodes dihSlot negSign Lc0 Ly remQ u0 u1 u2 u3 v0 v1 v2 v3
  | _, _ => []

/-! ## 10. Batch-composition lemmas (pure `Init`, zero Mathlib) for `< 500 MB` RSS cert shards -/

theorem cbox_ext {b1 b2 : CBox6}
    (h0 : b1.lo 0 = b2.lo 0) (h1 : b1.lo 1 = b2.lo 1) (h2 : b1.lo 2 = b2.lo 2)
    (h3 : b1.lo 3 = b2.lo 3) (h4 : b1.lo 4 = b2.lo 4) (h5 : b1.lo 5 = b2.lo 5)
    (g0 : b1.hi 0 = b2.hi 0) (g1 : b1.hi 1 = b2.hi 1) (g2 : b1.hi 2 = b2.hi 2)
    (g3 : b1.hi 3 = b2.hi 3) (g4 : b1.hi 4 = b2.hi 4) (g5 : b1.hi 5 = b2.hi 5) :
    b1 = b2 := by
  cases b1; cases b2; congr 1
  · funext ⟨i, hi⟩
    match i with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
    | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
  · funext ⟨i, hi⟩
    match i with
    | 0 => exact g0 | 1 => exact g1 | 2 => exact g2
    | 3 => exact g3 | 4 => exact g4 | 5 => exact g5

/-! ## 2. Linear Guards & `LpTreeL2Plus` Cover Tree Checker -/

/-- Affine guard `c0 + ∑ cy_i * y_i > 0` pruning inactive regions (e.g. `6.25 - (y4+y5+y6) > 0`). -/
structure LpGuard where
  c0 : QR
  cy : Fin 6 → QR

/-- Exact rational interval `[lo_v, hi_v]` enclosing `g.c0 + ∑ g.cy i * y i` on box `b`. -/
def guardInterval (g : LpGuard) (b : CBox6) : QR × QR :=
  (List.finRange 6).foldl (fun (acc : QR × QR) (i : Fin 6) =>
    let c := g.cy i
    if 0 < c.n then (acc.1.add (c.mul (b.lo i)), acc.2.add (c.mul (b.hi i)))
    else if c.n < 0 then (acc.1.add (c.mul (b.hi i)), acc.2.add (c.mul (b.lo i)))
    else acc) (g.c0, g.c0)

/-- True when `0 < lo_v`, proving `g.c0 + ∑ g.cy i * y i > 0` everywhere on `b`. -/
def guardPrunedB (g : LpGuard) (b : CBox6) : Bool :=
  (⟨0, 0⟩ : QR).lt (guardInterval g b).1

/-- True when `hi_v ≤ 0`, proving `g.c0 + ∑ g.cy i * y i ≤ 0` everywhere on `b`. -/
def guardActiveB (g : LpGuard) (b : CBox6) : Bool :=
  (guardInterval g b).2.le ⟨0, 0⟩

/-- Safety check for `monoPin` under an optional linear guard: pinning coordinate `dim`
toward `lo` (`toHi=false`) or `hi` (`toHi=true`) must preserve `guardVal ≤ 0`. -/
def guardMonoSafeB (og : Option LpGuard) (b : CBox6) (dim : Fin 6) (toHi : Bool) : Bool :=
  match og with
  | none => true
  | some g =>
      guardActiveB g b ||
      (if toHi then decide ((g.cy dim).n ≤ 0) else decide (0 ≤ (g.cy dim).n))

/-- Safety check for `concaveSplit` under an optional linear guard. -/
def guardConcSafeB (og : Option LpGuard) (b : CBox6) (dim : Fin 6) : Bool :=
  match og with
  | none => true
  | some g => guardActiveB g b || ((g.cy dim).n == 0)

/-- Extended L2+ recursive cover tree supporting `k2t`, `quad`, `dualChol`, `disj`
(pointwise Fermat disjunctions), `bisect`, `monoPin`, `concaveSplit`, `symPrune`,
and `guardPrune`. -/
inductive LpTreeL2Plus where
  | k2t (tags : Nat) (sqrts : List QR) : LpTreeL2Plus
  | quad (tags : Nat) (sqrts : List QR) : LpTreeL2Plus
  | dualChol (tags : Nat) (sqrts : List QR) (lam : Fin 6 → Nat) : LpTreeL2Plus
  | disj (dagIdx : Nat) (leaf : LpTreeL2Plus) : LpTreeL2Plus
  | bisect (dim : Fin 6) (cut : QR) (l r : LpTreeL2Plus) : LpTreeL2Plus
  | monoPin (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) (child : LpTreeL2Plus) : LpTreeL2Plus
  | concaveSplit (dim : Fin 6) (tags : Nat) (sqrts : List QR) (loChild hiChild : LpTreeL2Plus) : LpTreeL2Plus
  | symPrune (a b : Fin 6) : LpTreeL2Plus
  | guardPrune : LpTreeL2Plus

/-! ## 3. Shared L2+ DAG Building Blocks (Bit-for-bit `lp_compact_l2plus_dags.py` mirror) -/

/-- Exact `d.scale(q, a)` block: `q = 1` -> `[]`; `q = -1` -> `[neg a]`; else `[mkc q, mul a c]`. -/
def scaleBlock (q : QR) (a base : Nat) : List (NNode 6) :=
  if q.n == Int.ofNat (q.d + 1) then []
  else if q.n == -Int.ofNat (q.d + 1) then [mk2 3 12 a]
  else [mkc q, mk2 4 a base]

/-- Result node index of `scaleBlock q a base`. -/
def scaleIdx (q : QR) (a base : Nat) : Nat :=
  if q.n == Int.ofNat (q.d + 1) then a
  else if q.n == -Int.ofNat (q.d + 1) then base
  else base + 1

/-- 18-node degree-11 Horner `-sin(t)` block matching `LpDag.neg_sin_poly11` bit-for-bit
(result at `base + 17`). -/
def negSinPoly11Block (tIdx base : Nat) : List (NNode 6) := [
  mk2 4 tIdx tIdx,             -- base+0: t2
  mkc ⟨1, 39916799⟩,           -- base+1: 1/11!
  mkc ⟨-1, 362879⟩,            -- base+2: -1/9!
  mk2 4 base (base+1),         -- base+3: t2 * (1/11!)
  mk2 2 (base+2) (base+3),     -- base+4
  mkc ⟨1, 5039⟩,               -- base+5: 1/7!
  mk2 4 base (base+4),         -- base+6
  mk2 2 (base+5) (base+6),     -- base+7
  mkc ⟨-1, 119⟩,               -- base+8: -1/5!
  mk2 4 base (base+7),         -- base+9
  mk2 2 (base+8) (base+9),     -- base+10
  mkc ⟨1, 5⟩,                  -- base+11: 1/3!
  mk2 4 base (base+10),        -- base+12
  mk2 2 (base+11) (base+12),   -- base+13
  mkc ⟨-1, 0⟩,                 -- base+14: -1
  mk2 4 base (base+13),        -- base+15
  mk2 2 (base+14) (base+15),   -- base+16
  mk2 4 tIdx (base+16)         -- base+17: negSinPoly11(t)
]

/-- 31-node degree-10 `cos(u)` and degree-9 `sin(u)` Horner block matching `mk_sol_tan_nodes`
bit-for-bit (`cos_u` at `base + 16`, `sin_u` at `base + 30`). -/
def cosSinPolyBlock (uIdx base : Nat) : List (NNode 6) := [
  mk2 4 uIdx uIdx,             -- base+0: u2
  mkc ⟨-1, 3628799⟩,           -- base+1: -1/10!
  mkc ⟨1, 40319⟩,              -- base+2: 1/8!
  mk2 4 base (base+1),         -- base+3
  mk2 2 (base+2) (base+3),     -- base+4
  mkc ⟨-1, 719⟩,               -- base+5: -1/6!
  mk2 4 base (base+4),         -- base+6
  mk2 2 (base+5) (base+6),     -- base+7
  mkc ⟨1, 23⟩,                 -- base+8: 1/4!
  mk2 4 base (base+7),         -- base+9
  mk2 2 (base+8) (base+9),     -- base+10
  mkc ⟨-1, 1⟩,                 -- base+11: -1/2
  mk2 4 base (base+10),        -- base+12
  mk2 2 (base+11) (base+12),   -- base+13
  mkc ⟨1, 0⟩,                  -- base+14: 1
  mk2 4 base (base+13),        -- base+15
  mk2 2 (base+14) (base+15),   -- base+16: cosPoly10(u)
  mkc ⟨1, 362879⟩,             -- base+17: 1/9!
  mkc ⟨-1, 5039⟩,              -- base+18: -1/7!
  mk2 4 base (base+17),        -- base+19
  mk2 2 (base+18) (base+19),   -- base+20
  mkc ⟨1, 119⟩,                -- base+21: 1/5!
  mk2 4 base (base+20),        -- base+22
  mk2 2 (base+21) (base+22),   -- base+23
  mkc ⟨-1, 5⟩,                 -- base+24: -1/3!
  mk2 4 base (base+23),        -- base+25
  mk2 2 (base+24) (base+25),   -- base+26
  mkc ⟨1, 0⟩,                  -- base+27: 1
  mk2 4 base (base+26),        -- base+28
  mk2 2 (base+27) (base+28),   -- base+29
  mk2 4 uIdx (base+29)         -- base+30: sinPoly9(u)
]

/-- 15-node `Delta` from `(x1, x2, x3, a1, a2, a3)` matching `_build_delta_from_a` bit-for-bit
(result at `base + 14`). -/
def deltaFromABlock (x1 x2 x3 a1 a2 a3 base : Nat) : List (NNode 6) := [
  mk2 4 x1 16,                 -- base+0: x1 * 4
  mk2 4 x2 x3,                 -- base+1: x2 * x3
  mk2 4 base (base+1),         -- base+2: p0 = 4*x1*x2*x3
  mk2 4 a1 a1,                 -- base+3: a1^2
  mk2 4 x1 (base+3),           -- base+4: x1*a1^2
  mk2 3 (base+2) (base+4),     -- base+5
  mk2 4 a2 a2,                 -- base+6: a2^2
  mk2 4 x2 (base+6),           -- base+7: x2*a2^2
  mk2 3 (base+5) (base+7),     -- base+8
  mk2 4 a3 a3,                 -- base+9: a3^2
  mk2 4 x3 (base+9),           -- base+10: x3*a3^2
  mk2 3 (base+8) (base+10),    -- base+11
  mk2 4 a1 a2,                 -- base+12: a1*a2
  mk2 4 (base+12) a3,          -- base+13: a1*a2*a3
  mk2 2 (base+11) (base+13)    -- base+14: Delta
]

/-- Output indices produced by `mMpBlock slot aDih` appended directly after `lpPreludeNodes` (`base = 24`). -/
structure MMpLayout where
  nodes : List (NNode 6)
  a1 : Nat
  a2 : Nat
  a3 : Nat
  idxS : Nat
  d42 : Nat
  d43 : Nat
  u : Nat
  up : Nat
  idxM : Nat
  idxMp : Nat
  nextBase : Nat

/-- Shared `(a1, a2, a3, S, d4_2, d4_3, u, up, M, Mp)` block matching `_build_M_Mp_block`
bit-for-bit when appended at index 24 after `lpPreludeNodes`. -/
def mMpBlock (slot : Fin 3) (aDih : QR := ⟨0, 0⟩) : MMpLayout :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm slot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  -- 24..34: a1=25, a2=27, a3=29, S=34
  let bHead : List (NNode 6) := [
    mk2 2 x2 x3, mk2 3 24 x4,          -- 24, 25: a1
    mk2 2 x1 x3, mk2 3 26 x5,          -- 26, 27: a2
    mk2 2 x1 x2, mk2 3 28 x6,          -- 28, 29: a3
    mk2 2 x1 x2, mk2 2 30 x3,          -- 30, 31: x1+x2+x3
    mk2 2 x4 x5, mk2 2 32 x6,          -- 32, 33: x4+x5+x6
    mk2 2 31 33                        -- 34: S
  ]
  -- 35..43: d4_2 (43), 44..52: d4_3 (52)
  let bd42 := d4Block x2 x3 x1 x5 x6 x4 34 35
  let bd43 := d4Block x3 x1 x2 x6 x4 x5 34 44
  -- 53..57: u = 4*(x2*x3) - a1^2 (56), up = 2*a1 (57)
  let bU : List (NNode 6) := [
    mk2 4 x2 x3,          -- 53
    mk2 4 16 53,          -- 54: 4*(x2*x3)
    mk2 4 25 25,          -- 55: a1^2
    mk2 3 54 55,          -- 56: u
    mk2 4 14 25           -- 57: up = 2*a1
  ]
  -- 58..66: r1=60, r2=63, r3=66
  let br1 := rhoBlock i1 58
  let br2 := rhoBlock i2 61
  let br3 := rhoBlock i3 64
  -- Optional aDih adjustment (if aDih != 0)
  let (ba, e1, e2, e3, b) : List (NNode 6) × Nat × Nat × Nat × Nat :=
    if aDih.n == 0 then ([], 60, 63, 66, 67)
    else
      let r0 := if i1 == 0 then 60 else if i2 == 0 then 63 else 66
      ([mkc aDih, mk2 2 r0 67],
       if i1 == 0 then 68 else 60,
       if i2 == 0 then 68 else 63,
       if i3 == 0 then 68 else 66,
       69)
  -- b..b+29: c1_coef, e2y3, e3y2, M (b+17), Mp (b+29)
  let bMMp : List (NNode 6) := [
    mk2 4 i2 i3,               -- b+0: y2*y3
    mk2 4 i1 b,                -- b+1: y1*(y2*y3)
    mk2 4 e1 (b+1),            -- b+2: e1*(y1*(y2*y3))
    mk2 4 14 (b+2),            -- b+3: c1_coef = 2*(e1*(y1*(y2*y3)))
    mk2 4 e2 i3,               -- b+4: e2y3
    mk2 4 e3 i2,               -- b+5: e3y2
    mk2 4 (b+3) 56,            -- b+6: c1_coef * u
    mk2 4 43 25,               -- b+7: d4_2 * a1
    mk2 4 29 56,               -- b+8: a3 * u
    mk2 3 (b+7) (b+8),         -- b+9: d4_2*a1 - a3*u
    mk2 4 (b+4) (b+9),         -- b+10: e2y3 * (...)
    mk2 4 52 25,               -- b+11: d4_3 * a1
    mk2 4 27 56,               -- b+12: a2 * u
    mk2 3 (b+11) (b+12),       -- b+13: d4_3*a1 - a2*u
    mk2 4 (b+5) (b+13),        -- b+14: e3y2 * (...)
    mk2 2 (b+10) (b+14),       -- b+15
    mk2 2 (b+6) (b+15),        -- b+16: M
    mk2 4 (b+3) 57,            -- b+17: c1_coef * up
    mk2 4 29 25,               -- b+18: a3 * a1
    mk2 2 (b+18) 43,           -- b+19: a3*a1 + d4_2
    mk2 4 (b+4) (b+19),        -- b+20: e2y3 * (...)
    mk2 3 (b+17) (b+20),       -- b+21
    mk2 4 27 25,               -- b+22: a2 * a1
    mk2 2 (b+22) 52,           -- b+23: a2*a1 + d4_3
    mk2 4 (b+5) (b+23),        -- b+24: e3y2 * (...)
    mk2 3 (b+21) (b+24)        -- b+25: Mp
  ]
  { nodes := bHead ++ bd42 ++ bd43 ++ bU ++ br1 ++ br2 ++ br3 ++ ba ++ bMMp
    a1 := 25, a2 := 27, a3 := 29, idxS := 34, d42 := 43, d43 := 52,
    u := 56, up := 57, idxM := b + 16, idxMp := b + 25, nextBase := b + 26 }

/-! ## 4. The 8 New Parametric L2+ DAG Builders (ZERO New Tag-7 Constants!) -/

/-- L2+ DAG Builder 1: `mkRhazimCosNodes` (0-`atan`, 0-`Delta`, uses `negSinPoly11`). -/
def mkRhazimCosNodes (rhSlot : Fin 3) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR)
    (u0 u1 u2 u3 v0 v1 v2 v3 : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm rhSlot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let p0 := lpPreludeNodes                         -- 0..23
  let bL0 : List (NNode 6) := [mkc Lc0]            -- 24: Lc0
  let bLAff := appendAffineTerms Ly 0 24 25
  let idxL := 24 + bLAff.length
  let b0 := 25 + bLAff.length
  let bRho := rhoBlock i1 b0                       -- b0..b0+2, rho = b0+2
  let bT : List (NNode 6) := [
    mk2 5 (b0+2) 0,            -- b0+3: inv(rho)
    mk2 4 idxL (b0+3),         -- b0+4: L / rho
    mk2 3 (b0+4) 17            -- b0+5: t = L/rho - pi/2
  ]
  let tIdx := b0 + 5
  let b1 := b0 + 6
  let bPoly := negSinPoly11Block tIdx b1           -- b1..b1+17, ns = b1+17
  let bCos : List (NNode 6) := [
    mkc remQ,                                      -- b1+18: remQ
    if negSign then mk2 2 (b1+17) (b1+18) else mk2 3 (b1+17) (b1+18) -- b1+19: cos_bnd
  ]
  let cosIdx := b1 + 19
  let b2 := b1 + 20
  let bu1 := upsBlock x1 x2 x6 b2;        let u1Idx := b2 + 5
  let bu2 := upsBlock x1 x3 x5 (b2 + 6);  let u2Idx := b2 + 11
  let b3 := b2 + 12
  let bSu : List (NNode 6) := [
    mks u1Idx u0 u1 u2 u3,     -- b3+0: sqrt(u1)
    mks u2Idx v0 v1 v2 v3,     -- b3+1: sqrt(u2)
    mk2 4 b3 (b3+1)            -- b3+2: su
  ]
  let suIdx := b3 + 2
  let b4 := b3 + 3
  let bS : List (NNode 6) := [
    mk2 2 6 7,                 -- b4+0
    mk2 2 b4 8,                -- b4+1
    mk2 2 9 10,                -- b4+2
    mk2 2 (b4+2) 11,           -- b4+3
    mk2 2 (b4+1) (b4+3)        -- b4+4: S
  ]
  let idxS := b4 + 4
  let b5 := b4 + 5
  let bd4 := d4Block x1 x2 x3 x4 x5 x6 idxS b5
  let d4Idx := b5 + 8
  let b6 := b5 + 9
  let bRoot : List (NNode 6) := [
    mk2 4 cosIdx suIdx,        -- b6+0: prod
    if negSign then mk2 3 d4Idx b6 else mk2 3 b6 d4Idx -- b6+1: root
  ]
  p0 ++ bL0 ++ bLAff ++ bRho ++ bT ++ bPoly ++ bCos ++ bu1 ++ bu2 ++ bSu ++ bS ++ bd4 ++ bRoot

/-- L2+ DAG Builder 2: `mkSolTanNodes` (0-`atan`, 0-`inv`, `cosPoly10` & `sinPoly9` around `0`).
When `useSq = true`, `sqrts` is ignored (0 `sqrt` nodes); when `useSq = false`, uses `s0..s3`. -/
def mkSolTanNodes (negSign useSq : Bool) (uc0 : QR) (uy : Fin 6 → QR) (remQ : QR)
    (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let p0 := lpPreludeNodes                         -- 0..23
  let bU0 : List (NNode 6) := [mkc uc0]            -- 24: uc0
  let bUAff := appendAffineTerms uy 0 24 25
  let uIdx := 24 + bUAff.length
  let b := 25 + bUAff.length
  let bCS := cosSinPolyBlock uIdx b                -- b..b+30, cos=b+16, sin=b+30
  let cosIdx := b + 16; let sinIdx := b + 30
  let b1 := b + 31
  -- b1..b1+5: a1=b1+1, a2=b1+3, a3=b1+5
  let bA : List (NNode 6) := [
    mk2 2 7 8, mk2 3 b1 9,          -- b1+0, b1+1: a1
    mk2 2 6 8, mk2 3 (b1+2) 10,     -- b1+2, b1+3: a2
    mk2 2 6 7, mk2 3 (b1+4) 11      -- b1+4, b1+5: a3
  ]
  let b2 := b1 + 6
  let bDel := deltaFromABlock 6 7 8 (b1+1) (b1+3) (b1+5) b2  -- b2..b2+14, delta=b2+14
  let delIdx := b2 + 14
  let b3 := b2 + 15
  -- b3..b3+9: two_ea = b3+8, rq = b3+9
  let bEA : List (NNode 6) := [
    mk2 4 1 2,                      -- b3+0: y1*y2
    mk2 4 0 b3,                     -- b3+1: y0*(y1*y2)
    mk2 4 (b3+1) 14,                -- b3+2: 2*y0*y1*y2
    mk2 4 0 (b1+1),                 -- b3+3: y0*a1
    mk2 4 1 (b1+3),                 -- b3+4: y1*a2
    mk2 2 (b3+3) (b3+4),            -- b3+5
    mk2 4 2 (b1+5),                 -- b3+6: y2*a3
    mk2 2 (b3+5) (b3+6),            -- b3+7
    mk2 2 (b3+2) (b3+7),            -- b3+8: two_ea
    mkc remQ                        -- b3+9: remQ
  ]
  let eaIdx := b3 + 8; let rqIdx := b3 + 9
  let b4 := b3 + 10
  let bTail : List (NNode 6) :=
    if useSq then
      if !negSign then [
        mk2 4 eaIdx eaIdx,          -- b4+0: ea2
        mk2 3 cosIdx rqIdx,         -- b4+1: cl = cos_u - rem
        mk2 2 sinIdx rqIdx,         -- b4+2: su = sin_u + rem
        mk2 4 (b4+1) (b4+1),        -- b4+3: cl^2
        mk2 4 delIdx (b4+3),        -- b4+4: delta * cl^2
        mk2 4 (b4+2) (b4+2),        -- b4+5: su^2
        mk2 4 b4 (b4+5),            -- b4+6: ea2 * su^2
        mk2 3 (b4+4) (b4+6)         -- b4+7: root
      ] else [
        mk2 4 eaIdx eaIdx,          -- b4+0: ea2
        mk2 2 cosIdx rqIdx,         -- b4+1: cu = cos_u + rem
        mk2 3 sinIdx rqIdx,         -- b4+2: sl = sin_u - rem
        mk2 4 (b4+2) (b4+2),        -- b4+3: sl^2
        mk2 4 b4 (b4+3),            -- b4+4: ea2 * sl^2
        mk2 4 (b4+1) (b4+1),        -- b4+5: cu^2
        mk2 4 delIdx (b4+5),        -- b4+6: delta * cu^2
        mk2 3 (b4+4) (b4+6)         -- b4+7: root
      ]
    else
      if !negSign then [
        mks delIdx s0 s1 s2 s3,     -- b4+0: sd = sqrt(delta)
        mk2 3 cosIdx rqIdx,         -- b4+1: cl
        mk2 2 sinIdx rqIdx,         -- b4+2: su
        mk2 4 b4 (b4+1),            -- b4+3: sd * cl
        mk2 4 eaIdx (b4+2),         -- b4+4: two_ea * su
        mk2 3 (b4+3) (b4+4)         -- b4+5: root
      ] else [
        mks delIdx s0 s1 s2 s3,     -- b4+0: sd = sqrt(delta)
        mk2 2 cosIdx rqIdx,         -- b4+1: cu
        mk2 3 sinIdx rqIdx,         -- b4+2: sl
        mk2 4 eaIdx (b4+2),         -- b4+3: two_ea * sl
        mk2 4 b4 (b4+1),            -- b4+4: sd * cu
        mk2 3 (b4+3) (b4+4)         -- b4+5: root
      ]
  p0 ++ bU0 ++ bUAff ++ bCS ++ bA ++ bDel ++ bEA ++ bTail

/-- L2+ DAG Builder 3: `mkMOnlyNodes` (`-M'(x4) > 0`, pure polynomial, 0-Delta, 0-u, 0-inv, 0-sqrt). -/
def mkMOnlyNodes (slot : Fin 3) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm slot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let p0 := lpPreludeNodes                         -- 0..23
  let bHead : List (NNode 6) := [
    mk2 2 x2 x3, mk2 3 24 x4,          -- 24, 25: a1
    mk2 2 x1 x3, mk2 3 26 x5,          -- 26, 27: a2
    mk2 2 x1 x2, mk2 3 28 x6,          -- 28, 29: a3
    mk2 2 x1 x2, mk2 2 30 x3,          -- 30, 31
    mk2 2 x4 x5, mk2 2 32 x6,          -- 32, 33
    mk2 2 31 33                        -- 34: S
  ]
  let bd42 := d4Block x2 x3 x1 x5 x6 x4 34 35      -- 35..43, d4_2 = 43
  let bd43 := d4Block x3 x1 x2 x6 x4 x5 34 44      -- 44..52, d4_3 = 52
  let bUp : List (NNode 6) := [mk2 4 14 25]        -- 53: up = 2*a1
  let br1 := rhoBlock i1 54                        -- 54..56, e1 = 56
  let br2 := rhoBlock i2 57                        -- 57..59, e2 = 59
  let br3 := rhoBlock i3 60                        -- 60..62, e3 = 62
  let bTail : List (NNode 6) := [
    mk2 4 i2 i3,               -- 63: y2*y3
    mk2 4 i1 63,               -- 64: y1*(y2*y3)
    mk2 4 56 64,               -- 65: e1*(y1*y2*y3)
    mk2 4 14 65,               -- 66: c1_coef
    mk2 4 66 53,               -- 67: c1_coef * up
    mk2 4 59 i3,               -- 68: e2*y3
    mk2 4 29 25,               -- 69: a3*a1
    mk2 2 69 43,               -- 70: a3*a1 + d4_2
    mk2 4 68 70,               -- 71
    mk2 3 67 71,               -- 72
    mk2 4 62 i2,               -- 73: e3*y2
    mk2 4 27 25,               -- 74: a2*a1
    mk2 2 74 52,               -- 75: a2*a1 + d4_3
    mk2 4 73 75,               -- 76
    mk2 3 72 76,               -- 77: Mp
    mk2 3 12 77                -- 78: -Mp
  ]
  p0 ++ bHead ++ bd42 ++ bd43 ++ bUp ++ br1 ++ br2 ++ br3 ++ bTail

/-- L2+ DAG Builder 4: `mkMuNodes` (cancellation-free `M/u` weighted unimodality).
- `cLin = 0`: pure polynomial `M*u' - M'*u > 0` (0-Delta, 0-inv, 0-sqrt)
- `cLin ≠ 0`: `2*(M*u' - M'*u)/u + cLin * y2*y3*u*(Delta - x4*Delta')/(y4^3 * sqrt(Delta)) > 0`. -/
def mkMuNodes (slot : Fin 3) (cLin : QR) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, _, _) := cycPerm slot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3; let x4 := 6 + i4
  let p0 := lpPreludeNodes
  let m := mMpBlock slot ⟨0, 0⟩
  let b := m.nextBase
  -- b..b+2: mu_num = M*up - Mp*u (b+2)
  let bMuNum : List (NNode 6) := [
    mk2 4 m.idxM m.up,         -- b+0: M*up
    mk2 4 m.idxMp m.u,         -- b+1: Mp*u
    mk2 3 b (b+1)              -- b+2: mu_num
  ]
  if cLin.n == 0 then
    p0 ++ m.nodes ++ bMuNum
  else
    let b1 := b + 3
    let bDel := deltaFromABlock x1 x2 x3 m.a1 m.a2 m.a3 b1   -- b1..b1+14, D = b1+14
    let delIdx := b1 + 14
    let b2 := b1 + 15
    -- b2..b2+29: Dm, sD, y4_3, lhs, rhs_raw
    let bDm : List (NNode 6) := [
      mk2 3 x2 x3,             -- b2+0: x2m3
      mk2 2 x2 x3,             -- b2+1: x2p3
      mk2 4 x4 x4,             -- b2+2: x4^2
      mk2 4 b2 b2,             -- b2+3: x2m3^2
      mk2 3 (b2+2) (b2+3),     -- b2+4: x4^2 - x2m3^2
      mk2 4 x1 (b2+4),         -- b2+5: x1*(x4^2 - x2m3^2)
      mk2 4 m.a2 m.a2,         -- b2+6: a2^2
      mk2 4 x2 (b2+6),         -- b2+7: x2*a2^2
      mk2 3 (b2+5) (b2+7),     -- b2+8
      mk2 4 m.a3 m.a3,         -- b2+9: a3^2
      mk2 4 x3 (b2+9),         -- b2+10: x3*a3^2
      mk2 3 (b2+8) (b2+10),    -- b2+11
      mk2 4 m.a2 m.a3,         -- b2+12: a2*a3
      mk2 4 (b2+1) (b2+12),    -- b2+13: x2p3*(a2*a3)
      mk2 2 (b2+11) (b2+13),   -- b2+14: Dm = Delta - x4*Delta'
      mks delIdx s0 s1 s2 s3,  -- b2+15: sD = sqrt(D)
      mk2 4 i4 x4,             -- b2+16: y4_3 = y4*x4
      mk2 4 14 (b+2),          -- b2+17: 2*mu_num
      mk2 5 m.u 0,             -- b2+18: inv(u)
      mk2 4 (b2+17) (b2+18),   -- b2+19: lhs = 2*mu_num / u
      mk2 4 i2 i3,             -- b2+20: y2*y3
      mk2 4 (b2+20) m.u,       -- b2+21: (y2*y3)*u
      mk2 4 (b2+16) (b2+15),   -- b2+22: y4_3 * sD
      mk2 5 (b2+22) 0,         -- b2+23: inv(y4_3 * sD)
      mk2 4 (b2+14) (b2+23),   -- b2+24: Dm / (y4_3 * sD)
      mk2 4 (b2+21) (b2+24)    -- b2+25: rhs_raw
    ]
    let lhsIdx := b2 + 19; let rhsRaw := b2 + 25
    let b3 := b2 + 26
    let bSc := scaleBlock cLin rhsRaw b3
    let rhsIdx := scaleIdx cLin rhsRaw b3
    p0 ++ m.nodes ++ bMuNum ++ bDel ++ bDm ++ bSc ++ [mk2 2 lhsIdx rhsIdx]

/-- L2+ DAG Builder 5: `mkUy2Nodes` (cancellation-free `u/y4^2` weighted unimodality). -/
def mkUy2Nodes (slot : Fin 3) (cLin : QR) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm slot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let p0 := lpPreludeNodes
  let m := mMpBlock slot ⟨0, 0⟩
  let b := m.nextBase
  let bDel := deltaFromABlock x1 x2 x3 m.a1 m.a2 m.a3 b      -- b..b+14, D = b+14
  let delIdx := b + 14
  let b1 := b + 15
  let bDp := d4Block x1 x2 x3 x4 x5 x6 m.idxS b1             -- b1..b1+8, Dp = b1+8
  let dpIdx := b1 + 8
  let b2 := b1 + 9
  let bCore : List (NNode 6) := [
    mk2 5 delIdx 0,            -- b2+0: inv(D)
    mk2 4 dpIdx b2,            -- b2+1: Dp / D
    mk2 4 x4 (b2+1),           -- b2+2: x4 * (Dp / D)
    mk2 2 13 (b2+2),           -- b2+3: m_coef = 1 + x4*Dp/D
    mk2 4 m.idxM (b2+3),       -- b2+4: M * m_coef
    mk2 4 14 x4,               -- b2+5: 2 * x4
    mk2 4 (b2+5) m.idxMp,      -- b2+6: (2*x4) * Mp
    mk2 3 (b2+4) (b2+6)        -- b2+7: res
  ]
  let resIdx := b2 + 7
  if cLin.n == 0 then
    p0 ++ m.nodes ++ bDel ++ bDp ++ bCore
  else
    let b3 := b2 + 8
    let bCT : List (NNode 6) := [
      mk2 3 x2 x3,             -- b3+0: x2m3
      mk2 4 x4 x4,             -- b3+1: x4^2
      mk2 4 b3 b3,             -- b3+2: x2m3^2
      mk2 3 (b3+1) (b3+2),     -- b3+3: diff_sq
      mks delIdx s0 s1 s2 s3,  -- b3+4: sD
      mk2 4 i2 i3,             -- b3+5: y2*y3
      mk2 5 i4 0,              -- b3+6: inv(y4)
      mk2 4 (b3+3) (b3+6),     -- b3+7: diff_sq / y4
      mk2 4 (b3+5) (b3+7),     -- b3+8: (y2*y3)*(diff_sq/y4)
      mk2 4 (b3+8) (b3+4)      -- b3+9: c_raw
    ]
    let cRaw := b3 + 9
    let b4 := b3 + 10
    -- Exact `2 * cLin`: reduce `(2*n)/(d+1)` if `(d+1)` is even so `2 * (-1/2) = -1` matches `scaleBlock`!
    let twoCLin : QR :=
      if (cLin.d + 1) % 2 == 0 then ⟨cLin.n, (cLin.d + 1) / 2 - 1⟩
      else ⟨2 * cLin.n, cLin.d⟩
    let bSc := scaleBlock twoCLin cRaw b4
    let cTerm := scaleIdx twoCLin cRaw b4
    p0 ++ m.nodes ++ bDel ++ bDp ++ bCore ++ bCT ++ bSc ++ [mk2 2 resIdx cTerm]

/-- L2+ DAG Builder 6: `mkCleanDerivLinNodes` (`±(y4*M + cLin*y2*y3*u*sqrt(Delta))`). -/
def mkCleanDerivLinNodes (slot : Fin 3) (negate : Bool) (cLin aDih : QR)
    (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let (i1, i2, i3, i4, _, _) := cycPerm slot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let p0 := lpPreludeNodes
  let m := mMpBlock slot aDih
  if cLin.n == 0 then
    let tail := if negate then [mk2 3 12 m.idxM] else []
    p0 ++ m.nodes ++ tail
  else
    let b := m.nextBase
    let bDel := deltaFromABlock x1 x2 x3 m.a1 m.a2 m.a3 b    -- b..b+14, D = b+14
    let delIdx := b + 14
    let b1 := b + 15
    let bMid : List (NNode 6) := [
      mks delIdx s0 s1 s2 s3,  -- b1+0: sD
      mk2 4 i4 m.idxM,         -- b1+1: y4 * M
      mk2 4 i2 i3,             -- b1+2: y2 * y3
      mk2 4 (b1+2) m.u,        -- b1+3: (y2*y3)*u
      mk2 4 (b1+3) b1          -- b1+4: (y2*y3*u)*sD
    ]
    let y4M := b1 + 1; let cRaw := b1 + 4
    let b2 := b1 + 5
    let bSc := scaleBlock cLin cRaw b2
    let cTerm := scaleIdx cLin cRaw b2
    let resIdx := b2 + bSc.length
    let bAdd : List (NNode 6) := [mk2 2 y4M cTerm]
    let tail : List (NNode 6) := if negate then [mk2 3 12 resIdx] else []
    p0 ++ m.nodes ++ bDel ++ bMid ++ bSc ++ bAdd ++ tail

/-- L2+ DAG Builder 7: `mkPureConcNodes` (`M*(x4*(2*u'/u + Delta'/Delta) - 1) - 2*x4*M'`). -/
def mkPureConcNodes (slot : Fin 3) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm slot.val
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let p0 := lpPreludeNodes
  let m := mMpBlock slot ⟨0, 0⟩
  let b := m.nextBase
  let bDel := deltaFromABlock x1 x2 x3 m.a1 m.a2 m.a3 b      -- b..b+14, D = b+14
  let delIdx := b + 14
  let b1 := b + 15
  let bDp := d4Block x1 x2 x3 x4 x5 x6 m.idxS b1             -- b1..b1+8, Dp = b1+8
  let dpIdx := b1 + 8
  let b2 := b1 + 9
  let bTail : List (NNode 6) := [
    mk2 4 14 m.up,             -- b2+0: 2*up
    mk2 5 m.u 0,               -- b2+1: inv(u)
    mk2 4 b2 (b2+1),           -- b2+2: 2*up/u
    mk2 5 delIdx 0,            -- b2+3: inv(D)
    mk2 4 dpIdx (b2+3),        -- b2+4: Dp/D
    mk2 2 (b2+2) (b2+4),       -- b2+5: 2*up/u + Dp/D
    mk2 4 x4 (b2+5),           -- b2+6: x4*(...)
    mk2 3 (b2+6) 13,           -- b2+7: coef = x4*(...) - 1
    mk2 4 m.idxM (b2+7),       -- b2+8: M*coef
    mk2 4 14 x4,               -- b2+9: 2*x4
    mk2 4 (b2+9) m.idxMp,      -- b2+10: 2*x4*Mp
    mk2 3 (b2+8) (b2+10)       -- b2+11: root
  ]
  p0 ++ m.nodes ++ bDel ++ bDp ++ bTail

/-- L2+ DAG Builder 8: `mkSimplexConcNodes` (0-`atan`, 0-`sqrt` simplex directional concavity
on `y4 = 25/4 - y5 - y6`, matching `mk_simplex_conc_nodes` bit-for-bit). -/
def mkSimplexConcNodes : List (NNode 6) :=
  let p0 := lpPreludeNodes                         -- 0..23
  -- 24..33: y4_sub = 26, x4_sub = 27, a1 = 29, a2 = 31, a3 = 33
  let bInit : List (NNode 6) := [
    mkc ⟨25, 3⟩,               -- 24: 25/4
    mk2 3 24 4,                -- 25: 25/4 - y5
    mk2 3 25 5,                -- 26: y4_sub
    mk2 4 26 26,               -- 27: x4_sub
    mk2 2 7 8, mk2 3 28 27,    -- 28, 29: a1 = x2+x3-x4_sub
    mk2 2 6 8, mk2 3 30 10,    -- 30, 31: a2 = x1+x3-x5
    mk2 2 6 7, mk2 3 32 11     -- 32, 33: a3 = x1+x2-x6
  ]
  -- 34..48: D = 48
  let bDel := deltaFromABlock 6 7 8 29 31 33 34
  -- 49..54: invD = 49, S = 54
  let bS : List (NNode 6) := [
    mk2 5 48 0,                -- 49: invD
    mk2 2 6 7,                 -- 50: x1+x2
    mk2 2 50 8,                -- 51: x1+x2+x3
    mk2 2 27 10,               -- 52: x4_sub+x5
    mk2 2 52 11,               -- 53: x4_sub+x5+x6
    mk2 2 51 53                -- 54: S
  ]
  -- 55..63: d4_1=63, 64..72: d4_2=72, 73..81: d4_3=81
  let bd41 := d4Block 6 7 8 27 10 11 54 55
  let bd42 := d4Block 7 8 6 10 11 27 54 64
  let bd43 := d4Block 8 6 7 11 27 10 54 73
  -- 82..90: e1=84, e2=87, e3=90
  let br1 := rhoBlock 0 82
  let br2 := rhoBlock 1 85
  let br3 := rhoBlock 2 88
  -- 91..157: u4, M4, Mp4, dM4_dx5, t44_num, t45_num, t44_45 (= 157)
  let bPart4 : List (NNode 6) := [
    mk2 4 7 8,                 -- 91: x2*x3
    mk2 4 16 91,               -- 92: 4*(x2*x3)
    mk2 4 29 29,               -- 93: a1^2
    mk2 3 92 93,               -- 94: u4
    mk2 4 14 29,               -- 95: up4 = 2*a1
    mk2 5 94 0,                -- 96: inv_u4
    mk2 4 1 2,                 -- 97: y2*y3
    mk2 4 0 97,                -- 98: y1*(y2*y3)
    mk2 4 84 98,               -- 99: e1*(y1*y2*y3)
    mk2 4 14 99,               -- 100: c1_4
    mk2 4 100 94,              -- 101: c1_4 * u4
    mk2 4 87 2,                -- 102: e2*y3
    mk2 4 72 29,               -- 103: d4_2 * a1
    mk2 4 33 94,               -- 104: a3 * u4
    mk2 3 103 104,             -- 105
    mk2 4 102 105,             -- 106
    mk2 4 90 1,                -- 107: e3*y2
    mk2 4 81 29,               -- 108: d4_3 * a1
    mk2 4 31 94,               -- 109: a2 * u4
    mk2 3 108 109,             -- 110
    mk2 4 107 110,             -- 111
    mk2 2 106 111,             -- 112
    mk2 2 101 112,             -- 113: M4
    mk2 4 100 95,              -- 114: c1_4 * up4
    mk2 4 87 2,                -- 115: e2*y3
    mk2 4 33 29,               -- 116: a3*a1
    mk2 2 116 72,              -- 117: a3*a1 + d4_2
    mk2 4 115 117,             -- 118
    mk2 3 114 118,             -- 119
    mk2 4 90 1,                -- 120: e3*y2
    mk2 4 31 29,               -- 121: a2*a1
    mk2 2 121 81,              -- 122: a2*a1 + d4_3
    mk2 4 120 122,             -- 123
    mk2 3 119 123,             -- 124: Mp4
    mk2 4 7 2,                 -- 125: x2*y3
    mk2 4 14 125,              -- 126: 2*(x2*y3)
    mk2 4 1 2,                 -- 127: y2*y3
    mk2 4 90 127,              -- 128: e3*(y2*y3)
    mk2 4 14 128,              -- 129: 2*(e3*(y2*y3))
    mk2 4 87 29,               -- 130: e2*a1
    mk2 3 129 130,             -- 131
    mk2 4 126 131,             -- 132: dM4_dx5
    mk2 4 14 95,               -- 133: 2*up4
    mk2 4 133 96,              -- 134: 2*up4/u4
    mk2 4 63 49,               -- 135: d4_1/D
    mk2 2 134 135,             -- 136
    mk2 4 27 136,              -- 137: x4*(...)
    mk2 3 137 13,              -- 138: x4*(...) - 1
    mk2 4 113 138,             -- 139: M4*(...)
    mk2 4 14 27,               -- 140: 2*x4
    mk2 4 140 124,             -- 141: 2*x4*Mp4
    mk2 3 139 141,             -- 142: t44_num
    mk2 4 26 4,                -- 143: y4*y5
    mk2 4 16 143,              -- 144: 4*(y4*y5)
    mk2 4 72 49,               -- 145: d4_2/D
    mk2 4 113 145,             -- 146: M4*(d4_2/D)
    mkc ⟨1, 1⟩,                -- 147: 1/2
    mk2 4 146 147,             -- 148: (M4*d4_2/D)*(1/2)
    mk2 3 132 148,             -- 149: dM4_dx5 - 1/2*M4*d4_2/D
    mk2 4 144 149,             -- 150: t45_num
    mk2 2 142 150,             -- 151: t44_num + t45_num
    mk2 4 1 94,                -- 152: y2*u4
    mk2 5 152 0,               -- 153: inv(y2*u4)
    mk2 4 151 153              -- 154: t44_45
  ]
  -- 155..204: u5, M5, Mp5, t55_num, t55, root (= 203)
  let bPart5 : List (NNode 6) := [
    mk2 4 8 6,                 -- 155: x3*x1
    mk2 4 16 155,              -- 156: 4*(x3*x1)
    mk2 4 31 31,               -- 157: a2^2
    mk2 3 156 157,             -- 158: u5
    mk2 4 14 31,               -- 159: up5 = 2*a2
    mk2 5 158 0,               -- 160: inv_u5
    mk2 4 2 0,                 -- 161: y3*y1
    mk2 4 1 161,               -- 162: y2*(y3*y1)
    mk2 4 87 162,              -- 163: e2*(y2*y3*y1)
    mk2 4 14 163,              -- 164: c1_5
    mk2 4 164 158,             -- 165: c1_5 * u5
    mk2 4 90 0,                -- 166: e3*y1
    mk2 4 81 31,               -- 167: d4_3 * a2
    mk2 4 29 158,              -- 168: a1 * u5
    mk2 3 167 168,             -- 169
    mk2 4 166 169,             -- 170
    mk2 4 84 2,                -- 171: e1*y3
    mk2 4 63 31,               -- 172: d4_1 * a2
    mk2 4 33 158,              -- 173: a3 * u5
    mk2 3 172 173,             -- 174
    mk2 4 171 174,             -- 175
    mk2 2 170 175,             -- 176
    mk2 2 165 176,             -- 177: M5
    mk2 4 164 159,             -- 178: c1_5 * up5
    mk2 4 90 0,                -- 179: e3*y1
    mk2 4 29 31,               -- 180: a1*a2
    mk2 2 180 81,              -- 181: a1*a2 + d4_3
    mk2 4 179 181,             -- 182
    mk2 3 178 182,             -- 183
    mk2 4 84 2,                -- 184: e1*y3
    mk2 4 33 31,               -- 185: a3*a2
    mk2 2 185 63,              -- 186: a3*a2 + d4_1
    mk2 4 184 186,             -- 187
    mk2 3 183 187,             -- 188: Mp5
    mk2 4 14 159,              -- 189: 2*up5
    mk2 4 189 160,             -- 190: 2*up5/u5
    mk2 4 72 49,               -- 191: d4_2/D
    mk2 2 190 191,             -- 192
    mk2 4 10 192,              -- 193: x5*(...)
    mk2 3 193 13,              -- 194: x5*(...) - 1
    mk2 4 177 194,             -- 195: M5*(...)
    mk2 4 14 10,               -- 196: 2*x5
    mk2 4 196 188,             -- 197: 2*x5*Mp5
    mk2 3 195 197,             -- 198: t55_num
    mk2 4 0 158,               -- 199: y1*u5
    mk2 5 199 0,               -- 200: inv(y1*u5)
    mk2 4 198 200,             -- 201: t55
    mk2 2 154 201              -- 202: t44_45 + t55
  ]
  p0 ++ bInit ++ bDel ++ bS ++ bd41 ++ bd42 ++ bd43 ++ br1 ++ br2 ++ br3 ++ bPart4 ++ bPart5

/-! ## 5. Standard `mkNodes` Adapters -/

def mkRhazimCosAdapter (rhSlot : Fin 3) (negSign : Bool) (Lc0 : QR) (Ly : Fin 6 → QR) (remQ : QR) :
    Nat → List QR → List (NNode 6)
  | _, [u0, u1, u2, u3, v0, v1, v2, v3] =>
      mkRhazimCosNodes rhSlot negSign Lc0 Ly remQ u0 u1 u2 u3 v0 v1 v2 v3
  | _, _ => []

def mkSolTanAdapter (negSign useSq : Bool) (uc0 : QR) (uy : Fin 6 → QR) (remQ : QR) :
    Nat → List QR → List (NNode 6)
  | _, [] => if useSq then mkSolTanNodes negSign true uc0 uy remQ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ else []
  | _, [s0, s1, s2, s3] => if !useSq then mkSolTanNodes negSign false uc0 uy remQ s0 s1 s2 s3 else []
  | _, _ => []

def mkMOnlyAdapter (slot : Fin 3) : Nat → List QR → List (NNode 6) :=
  fun _ _ => mkMOnlyNodes slot

def mkMuAdapter (slot : Fin 3) (cLin : QR) : Nat → List QR → List (NNode 6)
  | _, [] => if cLin.n == 0 then mkMuNodes slot cLin ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ else []
  | _, [s0, s1, s2, s3] => if cLin.n != 0 then mkMuNodes slot cLin s0 s1 s2 s3 else []
  | _, _ => []

def mkUy2Adapter (slot : Fin 3) (cLin : QR) : Nat → List QR → List (NNode 6)
  | _, [] => if cLin.n == 0 then mkUy2Nodes slot cLin ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ else []
  | _, [s0, s1, s2, s3] => if cLin.n != 0 then mkUy2Nodes slot cLin s0 s1 s2 s3 else []
  | _, _ => []

def mkCleanDerivLinAdapter (slot : Fin 3) (negate : Bool) (cLin aDih : QR) :
    Nat → List QR → List (NNode 6)
  | _, [] => if cLin.n == 0 then mkCleanDerivLinNodes slot negate cLin aDih ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ else []
  | _, [s0, s1, s2, s3] => if cLin.n != 0 then mkCleanDerivLinNodes slot negate cLin aDih s0 s1 s2 s3 else []
  | _, _ => []

def mkPureConcAdapter (slot : Fin 3) : Nat → List QR → List (NNode 6) :=
  fun _ _ => mkPureConcNodes slot

def mkSimplexConcAdapter : Nat → List QR → List (NNode 6) :=
  fun _ _ => mkSimplexConcNodes

end Kepler.Nli.Engines.LpCompact
