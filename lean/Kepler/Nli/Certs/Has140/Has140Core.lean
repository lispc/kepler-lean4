/-
Kepler.Nli.Has140.Has140Core — Unified 3D-`Flat56` Zero-Mathlib Core for ALL 35 `Has140` Triples.

Strictly ZERO-Mathlib (`Init` + `LpCompact.FlatCore` only; 0 `Mathlib`, 0 `Kepler.Text.*`).
Upgrades `Has140` from legacy `2^-96` `CPJet3` (`PackedFuseSymK2`) onto the unified `2^-56`
`Kepler.Nli.Engines.LpCompact.FlatCore` (`FlatJet6` with active-coordinate skip on coords 3..5,
hoisted `fSqr`/`fInv`, pure-`Int` `fSqrtBracket56`, and `pSlackOk56`/`pCheckQuadCert56`/`pCheckDualChol56`).

Preserves the exact `CQR`, `CBox3`, `StripSlot`, `StripParams`, `SymGuard`, `SymMode`,
`LeafCert3D`, `CoverTree3D`, `checkTreeRec`, `checkStripTree` API across all 35 `Cert*.lean`
modules (including `Backport3.Cert111`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; pure `Init` only.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCore

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace Kepler.Nli.Has140.Core

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 boxValidB mk2 mkc mks mk7)
open Kepler.Nli.Engines.LpCompact (mkSBox56 sEvalRoot56 lpLit7S56 sSlackOk56 sCheckQuadCert56
  sCheckDualChol56 vec6Nat)

/-! ## 1. Exact offset-denominator rationals `CQR` and conversion to `OxI.QR` -/

/-- Exact rational `n / (d + 1)`. -/
structure CQR where
  n : Int
  d : Nat
  deriving DecidableEq, Repr

def cZero : CQR := ⟨0, 0⟩
def cOne : CQR := ⟨1, 0⟩
def cTwo : CQR := ⟨2, 0⟩

namespace CQR

def add (a b : CQR) : CQR :=
  ⟨a.n * ((b.d : Int) + 1) + b.n * ((a.d : Int) + 1), (a.d + 1) * (b.d + 1) - 1⟩

def sub (a b : CQR) : CQR :=
  ⟨a.n * ((b.d : Int) + 1) - b.n * ((a.d : Int) + 1), (a.d + 1) * (b.d + 1) - 1⟩

def neg (a : CQR) : CQR := ⟨-a.n, a.d⟩

def mul (a b : CQR) : CQR := ⟨a.n * b.n, (a.d + 1) * (b.d + 1) - 1⟩

def le (a b : CQR) : Bool :=
  decide (a.n * ((b.d : Int) + 1) ≤ b.n * ((a.d : Int) + 1))

def lt (a b : CQR) : Bool :=
  decide (a.n * ((b.d : Int) + 1) < b.n * ((a.d : Int) + 1))

end CQR

@[inline] def cqrToOxQR (q : CQR) : OxI.QR := ⟨q.n, q.d⟩

/-! ## 2. Parameterized 3D strip specification and `OxI.NNode 6` DAG builders -/

/-- One affine-flattened slot:
- `y_long(ya, yb) = c0 + c1 * (ya + yb)`
- `D_lb(ya, yb) = dSol * sol0 + muY(2, ya, yb) * (s0 + s1 * (ya + yb))`
  where `muY(2, ya, yb) = 988/10000 - (1/100)*(ya + yb)`. -/
structure StripSlot where
  c0 : CQR
  c1 : CQR
  dSol : CQR
  s0 : CQR
  s1 : CQR
  deriving DecidableEq, Repr

/-- Complete parameter specification of a 3D flattened strip (shared across ALL 35 triples). -/
structure StripParams where
  st234 : StripSlot
  st126 : StripSlot
  st135 : StripSlot
  thresh : CQR := ⟨712, 999⟩
  deriving DecidableEq, Repr

/-- Shared 24-node prefix computing `y1, y2, y3, y4, y6, y5` and `x1..x6`.
Key indices: `0=y1, 1=y2, 2=y3, 3=y2+y3, 7=y4, 8=y1+y2, 12=y6, 13=y1+y3, 17=y5`,
`18=x1, 19=x2, 20=x3, 21=x4, 22=x5, 23=x6`. -/
def mkPrefixDagFlat6 (p : StripParams) : List (NNode 6) := [
  mk2 1 0 0,                         -- 0: y1
  mk2 1 1 0,                         -- 1: y2
  mk2 1 2 0,                         -- 2: y3
  mk2 2 1 2,                         -- 3: y2 + y3
  mkc (cqrToOxQR p.st234.c0),        -- 4: c0_234
  mkc (cqrToOxQR p.st234.c1),        -- 5: c1_234
  mk2 4 5 3,                         -- 6: c1_234 * (y2 + y3)
  mk2 2 4 6,                         -- 7: y4
  mk2 2 0 1,                         -- 8: y1 + y2
  mkc (cqrToOxQR p.st126.c0),        -- 9: c0_126
  mkc (cqrToOxQR p.st126.c1),        -- 10: c1_126
  mk2 4 10 8,                        -- 11: c1_126 * (y1 + y2)
  mk2 2 9 11,                        -- 12: y6
  mk2 2 0 2,                         -- 13: y1 + y3
  mkc (cqrToOxQR p.st135.c0),        -- 14: c0_135
  mkc (cqrToOxQR p.st135.c1),        -- 15: c1_135
  mk2 4 15 13,                       -- 16: c1_135 * (y1 + y3)
  mk2 2 14 16,                       -- 17: y5
  mk2 4 0 0,                         -- 18: x1
  mk2 4 1 1,                         -- 19: x2
  mk2 4 2 2,                         -- 20: x3
  mk2 4 7 7,                         -- 21: x4
  mk2 4 17 17,                       -- 22: x5
  mk2 4 12 12                        -- 23: x6
]

/-- Fixed 44-node DAG for `-eulerAX_t11(x1..x6)` at the affine-flattened point. -/
def mkEulerDagFlat6 (p : StripParams) : List (NNode 6) :=
  mkPrefixDagFlat6 p ++ [
    mkc ⟨1, 1⟩,   -- 24: 1/2
    mk2 4 0 1,    -- 25: y1*y2
    mk2 4 25 2,   -- 26: y1*y2*y3
    mk2 2 19 20,  -- 27: x2+x3
    mk2 3 27 21,  -- 28: x2+x3-x4
    mk2 4 0 28,   -- 29: y1*(x2+x3-x4)
    mk2 4 24 29,  -- 30: t1
    mk2 2 18 20,  -- 31: x1+x3
    mk2 3 31 22,  -- 32: x1+x3-x5
    mk2 4 1 32,   -- 33: y2*(x1+x3-x5)
    mk2 4 24 33,  -- 34: t2
    mk2 2 18 19,  -- 35: x1+x2
    mk2 3 35 23,  -- 36: x1+x2-x6
    mk2 4 2 36,   -- 37: y3*(x1+x2-x6)
    mk2 4 24 37,  -- 38: t3
    mk2 2 26 30,  -- 39: t0+t1
    mk2 2 34 38,  -- 40: t2+t3
    mk2 2 39 40,  -- 41: ea
    mkc dZero,    -- 42: 0
    mk2 3 42 41   -- 43: -ea
  ]

/-- 35-node chunk `[24..58]` computing `D = deltaX(x1,x2,x3,x4,x5,x6)`. -/
def mkDeltaDagFlat6 : List (NNode 6) := [
  mk2 2 18 19, -- 24
  mk2 2 24 20, -- 25: s123
  mk2 2 21 22, -- 26
  mk2 2 26 23, -- 27: s456
  mk2 2 25 27, -- 28: sall
  mkc dTwo,    -- 29: 2
  mk2 4 18 21, -- 30: x1*x4
  mk2 2 18 21, -- 31: x1+x4
  mk2 4 29 31, -- 32: 2*(x1+x4)
  mk2 3 28 32, -- 33
  mk2 4 30 33, -- 34: t1
  mk2 4 19 22, -- 35: x2*x5
  mk2 2 19 22, -- 36: x2+x5
  mk2 4 29 36, -- 37
  mk2 3 28 37, -- 38
  mk2 4 35 38, -- 39: t2
  mk2 4 20 23, -- 40: x3*x6
  mk2 2 20 23, -- 41: x3+x6
  mk2 4 29 41, -- 42
  mk2 3 28 42, -- 43
  mk2 4 40 43, -- 44: t3
  mk2 4 19 20, -- 45: x2*x3
  mk2 4 45 21, -- 46: m1
  mk2 4 18 20, -- 47: x1*x3
  mk2 4 47 22, -- 48: m2
  mk2 4 18 19, -- 49: x1*x2
  mk2 4 49 23, -- 50: m3
  mk2 4 21 22, -- 51: x4*x5
  mk2 4 51 23, -- 52: m4
  mk2 2 34 39, -- 53
  mk2 2 53 44, -- 54: t1+t2+t3
  mk2 2 46 48, -- 55: m1+m2
  mk2 2 50 52, -- 56: m3+m4
  mk2 2 55 56, -- 57: m1+m2+m3+m4
  mk2 3 54 57  -- 58: D = deltaX
]

/-- 15-node chunk `[60..74]` computing `d4 = deltaX4(x1,x2,x3,x4,x5,x6)`. -/
def mkD4DagFlat6 : List (NNode 6) := [
  mk2 2 19 20, -- 60
  mk2 2 60 22, -- 61
  mk2 2 61 23, -- 62
  mk2 4 29 21, -- 63
  mk2 2 18 63, -- 64
  mk2 3 62 64, -- 65
  mk2 4 18 65, -- 66
  mk2 4 19 22, -- 67
  mk2 2 66 67, -- 68
  mk2 4 20 23, -- 69
  mk2 2 68 69, -- 70
  mk2 4 19 20, -- 71
  mk2 4 22 23, -- 72
  mk2 2 71 72, -- 73
  mk2 3 70 73  -- 74: d4
]

/-- 15-node chunk `[75..89]` computing `d5 = deltaX4(x2,x3,x1,x5,x6,x4)`. -/
def mkD5DagFlat6 : List (NNode 6) := [
  mk2 2 20 18, -- 75
  mk2 2 75 23, -- 76
  mk2 2 76 21, -- 77
  mk2 4 29 22, -- 78
  mk2 2 19 78, -- 79
  mk2 3 77 79, -- 80
  mk2 4 19 80, -- 81
  mk2 4 20 23, -- 82
  mk2 2 81 82, -- 83
  mk2 4 18 21, -- 84
  mk2 2 83 84, -- 85
  mk2 4 20 18, -- 86
  mk2 4 23 21, -- 87
  mk2 2 86 87, -- 88
  mk2 3 85 88  -- 89: d5
]

/-- 15-node chunk `[90..104]` computing `d6 = deltaX4(x3,x1,x2,x6,x4,x5)`. -/
def mkD6DagFlat6 : List (NNode 6) := [
  mk2 2 18 19, -- 90
  mk2 2 90 21, -- 91
  mk2 2 91 22, -- 92
  mk2 4 29 23, -- 93
  mk2 2 20 93, -- 94
  mk2 3 92 94, -- 95
  mk2 4 20 95, -- 96
  mk2 4 18 21, -- 97
  mk2 2 96 97, -- 98
  mk2 4 19 22, -- 99
  mk2 2 98 99, -- 100
  mk2 4 18 19, -- 101
  mk2 4 21 22, -- 102
  mk2 2 101 102, -- 103
  mk2 3 100 103  -- 104: d6
]

/-- 43-node chunk `[105..147]` computing `dih1, dih2, dih3`, `sol0` (144), and `taum` (147)
using `lpLit7Flat56` constants (`0=pi/2`, `2=pi`, `3=sol0`, `5=const1*(25/13)`). -/
def mkTaumDagFlat6 : List (NNode 6) := [
  mkc dZero,     -- 105: 0
  mk7 0,         -- 106: pi/2
  mk2 4 29 0,    -- 107: 2*y1
  mk2 4 107 59,  -- 108: q1
  mk2 3 105 74,  -- 109: -d4
  mk2 5 108 0,   -- 110: q1⁻¹
  mk2 4 109 110, -- 111
  mk2 11 111 0,  -- 112: atan
  mk2 2 106 112, -- 113: dih1
  mk2 4 29 1,    -- 114: 2*y2
  mk2 4 114 59,  -- 115: q2
  mk2 3 105 89,  -- 116: -d5
  mk2 5 115 0,   -- 117: q2⁻¹
  mk2 4 116 117, -- 118
  mk2 11 118 0,  -- 119: atan
  mk2 2 106 119, -- 120: dih2
  mk2 4 29 2,    -- 121: 2*y3
  mk2 4 121 59,  -- 122: q3
  mk2 3 105 104, -- 123: -d6
  mk2 5 122 0,   -- 124: q3⁻¹
  mk2 4 123 124, -- 125
  mk2 11 125 0,  -- 126: atan
  mk2 2 106 126, -- 127: dih3
  mkc dOne,      -- 128: 1
  mk7 5,         -- 129: (25/13)*const1
  mk2 3 0 29,    -- 130: y1-2
  mk2 4 129 130, -- 131
  mk2 2 128 131, -- 132: r1
  mk2 3 1 29,    -- 133: y2-2
  mk2 4 129 133, -- 134
  mk2 2 128 134, -- 135: r2
  mk2 3 2 29,    -- 136: y3-2
  mk2 4 129 136, -- 137
  mk2 2 128 137, -- 138: r3
  mk2 4 132 113, -- 139: r1*dih1
  mk2 4 135 120, -- 140: r2*dih2
  mk2 2 139 140, -- 141
  mk2 4 138 127, -- 142: r3*dih3
  mk2 2 141 142, -- 143
  mk7 3,         -- 144: sol0
  mk7 2,         -- 145: pi
  mk2 2 145 144, -- 146: pi + sol0 = (1+const1)*pi
  mk2 3 143 146  -- 147: taum
]

/-- 37-node chunk `[148..184]` computing `D_234, D_126, D_135` and `tot - thresh`. -/
def mkSlotsRootDagFlat6 (p : StripParams) : List (NNode 6) := [
  mkc ⟨247, 2499⟩,                   -- 148: 0.0988 = 247/2500
  mkc ⟨1, 99⟩,                       -- 149: 0.01 = 1/100
  -- st234 (sum = 3, sol0 = 144) [150..159]
  mkc (cqrToOxQR p.st234.dSol),      -- 150
  mk2 4 150 144,                     -- 151
  mk2 4 149 3,                       -- 152
  mk2 3 148 152,                     -- 153: mu234
  mkc (cqrToOxQR p.st234.s0),        -- 154
  mkc (cqrToOxQR p.st234.s1),        -- 155
  mk2 4 155 3,                       -- 156
  mk2 2 154 156,                     -- 157
  mk2 4 153 157,                     -- 158
  mk2 2 151 158,                     -- 159: D_234
  -- st126 (sum = 8, sol0 = 144) [160..169]
  mkc (cqrToOxQR p.st126.dSol),      -- 160
  mk2 4 160 144,                     -- 161
  mk2 4 149 8,                       -- 162
  mk2 3 148 162,                     -- 163: mu126
  mkc (cqrToOxQR p.st126.s0),        -- 164
  mkc (cqrToOxQR p.st126.s1),        -- 165
  mk2 4 165 8,                       -- 166
  mk2 2 164 166,                     -- 167
  mk2 4 163 167,                     -- 168
  mk2 2 161 168,                     -- 169: D_126
  -- st135 (sum = 13, sol0 = 144) [170..179]
  mkc (cqrToOxQR p.st135.dSol),      -- 170
  mk2 4 170 144,                     -- 171
  mk2 4 149 13,                      -- 172
  mk2 3 148 172,                     -- 173: mu135
  mkc (cqrToOxQR p.st135.s0),        -- 174
  mkc (cqrToOxQR p.st135.s1),        -- 175
  mk2 4 175 13,                      -- 176
  mk2 2 174 176,                     -- 177
  mk2 4 173 177,                     -- 178
  mk2 2 171 178,                     -- 179: D_135
  -- Total - thresh [180..184]
  mk2 2 147 159,                     -- 180
  mk2 2 169 179,                     -- 181
  mk2 2 180 181,                     -- 182
  mkc (cqrToOxQR p.thresh),          -- 183
  mk2 3 182 183                      -- 184: root
]

/-- Fixed 185-node 3D-active DAG for `taum + D_234 + D_126 + D_135 - thresh` (1 sqrt, 3 plain atan). -/
def mkMainDagFlat6 (p : StripParams) (sq0 sq1 sq2 sq3 : CQR) : List (NNode 6) :=
  mkPrefixDagFlat6 p ++ mkDeltaDagFlat6 ++
    [mks 58 (cqrToOxQR sq0) (cqrToOxQR sq1) (cqrToOxQR sq2) (cqrToOxQR sq3)] ++
    mkD4DagFlat6 ++ mkD5DagFlat6 ++ mkD6DagFlat6 ++ mkTaumDagFlat6 ++ mkSlotsRootDagFlat6 p

/-! ## 3. Guillotine cover tree & batched `Flat56` `checkStripTree` -/

structure CBox3 where
  lo0 : CQR
  lo1 : CQR
  lo2 : CQR
  hi0 : CQR
  hi1 : CQR
  hi2 : CQR
  deriving DecidableEq, Repr

def CBox3.loFn (b : CBox3) : Fin 3 → CQR
  | ⟨0, _⟩ => b.lo0
  | ⟨1, _⟩ => b.lo1
  | ⟨2, _⟩ => b.lo2

def CBox3.hiFn (b : CBox3) : Fin 3 → CQR
  | ⟨0, _⟩ => b.hi0
  | ⟨1, _⟩ => b.hi1
  | ⟨2, _⟩ => b.hi2

/-- Embed 3D box into 6D `CBox6` with coords `3, 4, 5` pinned to `0` (`a3=a4=a5=false` in `FlatBox56`). -/
def cBox3To6 (b : CBox3) : CBox6 :=
  ⟨vec6 (cqrToOxQR b.lo0) (cqrToOxQR b.lo1) (cqrToOxQR b.lo2) dZero dZero dZero,
   vec6 (cqrToOxQR b.hi0) (cqrToOxQR b.hi1) (cqrToOxQR b.hi2) dZero dZero dZero⟩

def rootBox3C : CBox3 :=
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨63, 24⟩, ⟨63, 24⟩, ⟨63, 24⟩⟩

def mkVec3 (a b c : CQR) : Fin 3 → CQR
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

def splitOK3C (b bl br : CBox3) (d : Fin 3) (c : CQR) : Bool :=
  ((List.finRange 3).all fun i =>
      decide (i ≠ d → bl.loFn i = b.loFn i ∧ bl.hiFn i = b.hiFn i ∧
                        br.loFn i = b.loFn i ∧ br.hiFn i = b.hiFn i)) &&
    decide (bl.loFn d = b.loFn d ∧ bl.hiFn d = c ∧ br.loFn d = c ∧ br.hiFn d = b.hiFn d)

/-- Linear symmetry guard pruning a box outside the canonical wedge. -/
inductive SymGuard where
  | y2_lt_y1   -- hi1 < lo0 (contradicts y1 ≤ y2)
  | y3_lt_y2   -- hi2 < lo1 (contradicts y2 ≤ y3)
  | y3_lt_y1   -- hi2 < lo0 (contradicts y1 ≤ y3)
  deriving DecidableEq, Repr

/-- Symmetry mode permitted for a strip cover tree. -/
inductive SymMode where
  | none
  | ord123   -- y1 ≤ y2 ∧ y2 ≤ y3 (allows y2_lt_y1, y3_lt_y2)
  | ord13    -- y1 ≤ y3 (allows y3_lt_y1)
  | ord23    -- y2 ≤ y3 (allows y3_lt_y2)
  | ord12    -- y1 ≤ y2 (allows y2_lt_y1)
  deriving DecidableEq, Repr

def symGuardAllowed (sm : SymMode) (g : SymGuard) : Bool :=
  match sm, g with
  | .ord123, .y2_lt_y1 => true
  | .ord123, .y3_lt_y2 => true
  | .ord13,  .y3_lt_y1 => true
  | .ord23,  .y3_lt_y2 => true
  | .ord12,  .y2_lt_y1 => true
  | _, _ => false

def symGuardBoxOK (b : CBox3) (g : SymGuard) : Bool :=
  match g with
  | .y2_lt_y1 => b.hi1.lt b.lo0
  | .y3_lt_y2 => b.hi2.lt b.lo1
  | .y3_lt_y1 => b.hi2.lt b.lo0

/-- Leaf certificate payload inside `CoverTree3D`. -/
inductive LeafCert3D where
  | main (cq0 cq1 cq2 wq0 wq1 wq2 sq0 sq1 sq2 sq3 : CQR)
  | euler (cq0 cq1 cq2 wq0 wq1 wq2 : CQR)
  | sym (g : SymGuard)
  | mainChol (sq0 sq1 sq2 sq3 : CQR) (lam0 lam1 lam2 : Nat)
  deriving DecidableEq, Repr

/-- Guillotine 3D cover tree for one flattened strip. -/
inductive CoverTree3D where
  | leaf (b : CBox3) (cert : LeafCert3D)
  | node (b : CBox3) (axis : Fin 3) (cut : CQR) (l r : CoverTree3D)
  deriving DecidableEq, Repr

def CoverTree3D.box : CoverTree3D → CBox3
  | .leaf b _ => b
  | .node b _ _ _ _ => b

/-- Pure-kernel 3D-active `Flat56` leaf checker (`sSlackOk56 || sCheckQuadCert56`, plus `sCheckDualChol56`). -/
def checkLeaf3D (p : StripParams) (sm : SymMode) (b : CBox3) (cert : LeafCert3D) : Bool :=
  match cert with
  | .sym g => symGuardAllowed sm g && symGuardBoxOK b g
  | .euler _ _ _ _ _ _ =>
      let b6 := cBox3To6 b
      Bool.casesOn (boxValidB b6.lo b6.hi) false
        (let sb := mkSBox56 b6
         match sEvalRoot56 false lpLit7S56 sb (mkEulerDagFlat6 p) with
         | some root => Bool.casesOn (sSlackOk56 sb root) (sCheckQuadCert56 sb root) true
         | none => false)
  | .main _ _ _ _ _ _ sq0 sq1 sq2 sq3 =>
      let b6 := cBox3To6 b
      Bool.casesOn (boxValidB b6.lo b6.hi) false
        (let sb := mkSBox56 b6
         match sEvalRoot56 false lpLit7S56 sb (mkMainDagFlat6 p sq0 sq1 sq2 sq3) with
         | some root => Bool.casesOn (sSlackOk56 sb root) (sCheckQuadCert56 sb root) true
         | none => false)
  | .mainChol sq0 sq1 sq2 sq3 l0 l1 l2 =>
      let b6 := cBox3To6 b
      Bool.casesOn (boxValidB b6.lo b6.hi) false
        (let sb := mkSBox56 b6
         match sEvalRoot56 false lpLit7S56 sb (mkMainDagFlat6 p sq0 sq1 sq2 sq3) with
         | some root => sCheckDualChol56 sb root (vec6Nat l0 l1 l2 0 0 0)
         | none => false)

/-- Batched recursive checker verifying exact guillotine cover + all leaves. -/
def checkTreeRec (p : StripParams) (sm : SymMode) : CoverTree3D → Bool
  | .leaf b cert => checkLeaf3D p sm b cert
  | .node b d c l r =>
      splitOK3C b l.box r.box d c && checkTreeRec p sm l && checkTreeRec p sm r

/-- Top-level batched strip certificate verifier (root box = `[2, 2.52]^3`). -/
def checkStripTree (p : StripParams) (sm : SymMode) (t : CoverTree3D) : Bool :=
  decide (t.box = rootBox3C) && checkTreeRec p sm t

end Kepler.Nli.Has140.Core
