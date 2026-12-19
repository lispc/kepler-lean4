/-
  Kepler.Text.Local.PentHexDirect.CertCore56

  Zero-Mathlib FlatCore (`Flat56`) DAG Builders & Concrete Adapters for ALL FOUR
  5-gon & 6-gon `JEJTVGB` Contracts (`std5`, `pent_diag`, `pent_pro`, `std6`)!

  Imports ONLY `Kepler.Nli.Engines.LpCompact.FlatCore` (ZERO Mathlib, ZERO `LocalAuto*`).
  Zero `sorry`, zero `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCore
public import Kepler.Nli.Engines.LpCompact.AnalyticTetra56

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 mk2 mkc mks mk7 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false

/-- Exact rational constructor `n / d` (`d ≥ 1`, `QR` stores denominator minus 1). -/
def mkQ (n : Int) (d : Nat) : QR := ⟨n, d - 1⟩

/-! ## 1. Tag Guards -/

/-- Ear / 1B-quad dihedral tag guard: `t0 ∈ {0, 2}`, `t1 ∈ {0, 1}`, `t2 ∈ {0, 1}`. -/
def tagsOkEar56 (sig : Nat) : Bool :=
  (sig % 4 == 0 || sig % 4 == 2) && ((sig / 4) % 4 ≤ 1) && ((sig / 16) % 4 ≤ 1)

/-- 5-gon mid dihedral tag guard: `t0 ∈ {0, 1}`, `t1 = 0`, `t2 = 0`. -/
def tagsOkMid5 (sig : Nat) : Bool := sig ≤ 1

/-- Plain `arctan` tag guard (`t0 = t1 = t2 = 0`): ZERO shift-range preconditions! -/
def tagsOkZero (sig : Nat) : Bool := sig == 0

/-! ## 2. Generic Zero-Mathlib DAG Builders -/

/-- Zero-`atan`, zero-`sqrt` DAG for
`num1(0.5*rho(y0)+cDih, 0.5*rho(y1)-cDih, 0.5*rho(y2)-cDih, u, v, w)`. -/
def mkLagrangeNum1Nodes (cDih : QR) : List (NNode 6) :=
  let p0 := lpPreludeNodes                     -- 0..23
  let bu := xrrBlock 1 2 3 24                  -- 24..30, u = 30
  let bv := xrrBlock 0 2 4 31                  -- 31..37, v = 37
  let bw := xrrBlock 0 1 5 38                  -- 38..44, w = 44
  let br1 := rhoBlock 0 45                     -- 45..47, r1 = 47
  let br2 := rhoBlock 1 48                     -- 48..50, r2 = 50
  let br3 := rhoBlock 2 51                     -- 51..53, r3 = 53
  let be : List (NNode 6) := [
    mkc (mkQ 1 2),                             -- 54: 1/2
    mkc cDih,                                  -- 55: cDih
    mk2 4 47 54,                               -- 56: 0.5*rho1
    mk2 2 56 55,                               -- 57: e1 = 0.5*rho1 + cDih
    mk2 4 50 54,                               -- 58: 0.5*rho2
    mk2 3 58 55,                               -- 59: e2 = 0.5*rho2 - cDih
    mk2 4 53 54,                               -- 60: 0.5*rho3
    mk2 3 60 55                                -- 61: e3 = 0.5*rho3 - cDih
  ]
  let body : List (NNode 6) := [
    mkc (mkQ 8 1),                             -- 62: 8
    mkc (mkQ 16 1),                            -- 63: 16
    mk2 3 63 30,                               -- 64: 16 - u
    mk2 3 62 37,                               -- 65: 8 - v
    mk2 3 62 44,                               -- 66: 8 - w
    mk2 4 64 57,                               -- 67: (16 - u)*e1
    mk2 4 65 59,                               -- 68: (8 - v)*e2
    mk2 4 66 61,                               -- 69: (8 - w)*e3
    mk2 3 67 68,                               -- 70
    mk2 3 70 69,                               -- 71
    mk2 4 30 71,                               -- 72: u * (...)
    mk2 3 37 44,                               -- 73: v - w
    mk2 3 59 61,                               -- 74: e2 - e3
    mk2 4 73 74,                               -- 75: (v - w)*(e2 - e3)
    mk2 4 75 62,                               -- 76: 8*(v - w)*(e2 - e3)
    mk2 3 72 76,                               -- 77: inner
    mk2 4 77 16                                -- 78: num1
  ]
  p0 ++ bu ++ bv ++ bw ++ br1 ++ br2 ++ br3 ++ be ++ body

/-- Euler-factored DAG for `0.5*taum + cDih*(dih1 - dih2 - dih3) + r1*(2*y0 - y1 - y2) + c0`. -/
def mkLagrangeTaumNodes (cDih r1 c0 : QR) (sig : Nat) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let t0 := sig % 4
  let t1 := (sig / 4) % 4
  let t2 := (sig / 16) % 4
  let p0 := lpPreludeNodes                     -- 0..23
  let bd := lpDeltaBlock s0 s1 s2 s3 24        -- 24..50
  let bSol : List (NNode 6) := [
    mk2 4 1 2,                                 -- 51: y1*y2
    mk2 4 0 51,                                -- 52: y0*y1*y2
    mk2 4 52 14,                               -- 53: 2*y0*y1*y2
    mk2 4 0 25,                                -- 54: y0*a1
    mk2 4 1 29,                                -- 55: y1*a2
    mk2 2 54 55,                               -- 56: y0*a1 + y1*a2
    mk2 4 2 33,                                -- 57: y2*a3
    mk2 2 56 57,                               -- 58: y0*a1 + y1*a2 + y2*a3
    mk2 2 53 58,                               -- 59: 2*eulerA
    mk2 5 59 0,                                -- 60: inv(2*eulerA)
    mk2 4 45 60,                               -- 61: sqrtD * inv(2*eulerA)
    mk2 11 61 0,                               -- 62: atan(...)
    mk2 4 62 14                                -- 63: sol = 2*atan(...)
  ]
  let b0 := 64
  let d0 := lpDihBlock 0 t0 b0; let idx0 := b0 + d0.length - 1
  let b1 := b0 + d0.length
  let d1 := lpDihBlock 1 t1 b1; let idx1 := b1 + d1.length - 1
  let b2 := b1 + d1.length
  let d2 := lpDihBlock 2 t2 b2; let idx2 := b2 + d2.length - 1
  let b := b2 + d2.length
  let bTail : List (NNode 6) := [
    mkc (mkQ 1 2),                             -- b+0: 1/2
    mkc cDih,                                  -- b+1: cDih
    mk2 3 b (b+1),                             -- b+2: 1/2 - cDih
    mk2 4 (b+1) 14,                            -- b+3: 2*cDih
    mk2 3 0 14,                                -- b+4: y0 - 2
    mk2 4 (b+4) 22,                            -- b+5: (y0 - 2)*rhoSlope
    mk2 4 (b+5) b,                             -- b+6: 0.5*(y0 - 2)*rhoSlope
    mk2 2 (b+6) (b+3),                         -- b+7: 0.5*w0 + 2*cDih
    mk2 3 1 14,                                -- b+8: y1 - 2
    mk2 4 (b+8) 22,                            -- b+9: w1
    mk2 4 (b+9) b,                             -- b+10: 0.5*w1
    mk2 3 2 14,                                -- b+11: y2 - 2
    mk2 4 (b+11) 22,                           -- b+12: w2
    mk2 4 (b+12) b,                            -- b+13: 0.5*w2
    mk2 4 63 (b+2),                            -- b+14: sol * (0.5 - cDih)
    mk2 4 idx0 (b+7),                          -- b+15: dih0 * (0.5*w0 + 2*cDih)
    mk2 4 idx1 (b+10),                         -- b+16: dih1 * 0.5*w1
    mk2 4 idx2 (b+13),                         -- b+17: dih2 * 0.5*w2
    mk2 2 (b+15) (b+16),                       -- b+18
    mk2 2 (b+18) (b+17),                       -- b+19
    mk2 2 (b+14) (b+19),                       -- b+20: main
    mk2 4 20 b,                                -- b+21: sol0 * 0.5
    mk2 4 19 (b+1),                            -- b+22: pi * cDih
    mk2 3 (b+20) (b+21),                       -- b+23
    mk2 3 (b+23) (b+22),                       -- b+24
    mkc c0,                                    -- b+25: c0
    mk2 2 (b+24) (b+25),                       -- b+26
    mk2 4 0 14,                                -- b+27: y0 * 2
    mk2 2 1 2,                                 -- b+28: y1 + y2
    mk2 3 (b+27) (b+28),                       -- b+29: 2*y0 - (y1 + y2)
    mkc r1,                                    -- b+30: r1
    mk2 4 (b+29) (b+30),                       -- b+31: r1*(2*y0 - y1 - y2)
    mk2 2 (b+26) (b+31)                        -- b+32: final result
  ]
  p0 ++ bd ++ bSol ++ d0 ++ d1 ++ d2 ++ bTail

/-- Pure linear DAG (25 fixed nodes, zero `sqrt`, zero `atan`):
`c0 + cy0*y0 + cy1*y1 + cy2*y2 + cy3*y3 + cy4*y4 + cy5*y5`. -/
def mkLinearNodes56 (c0 c1 c2 c3 c4 c5 c6 : QR) : List (NNode 6) := [
  mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0, -- 0..5: y0..y5
  mkc c0,                                                           -- 6: c0
  mkc c1, mk2 4 7 0, mk2 2 6 8,                                     -- 7..9: + c1*y0
  mkc c2, mk2 4 10 1, mk2 2 9 11,                                   -- 10..12: + c2*y1
  mkc c3, mk2 4 13 2, mk2 2 12 14,                                  -- 13..15: + c3*y2
  mkc c4, mk2 4 16 3, mk2 2 15 17,                                  -- 16..18: + c4*y3
  mkc c5, mk2 4 19 4, mk2 2 18 20,                                  -- 19..21: + c5*y4
  mkc c6, mk2 4 22 5, mk2 2 21 23                                   -- 22..24: + c6*y5
]

/-- Pure-polynomial dihedral-ratio DAG (zero `sqrt`, zero `atan`):
`deltaX4(x0..x5)^2 - 4 * rSq * x0 * deltaX(x0..x5)`. -/
def mkDihRatioPolyNodes (rSq : QR) : List (NNode 6) :=
  let p0 := lpPreludeNodes                     -- 0..23: 6..11 = x0..x5
  let body : List (NNode 6) := [
    mk2 2 7 8, mk2 3 24 6, mk2 3 25 9, mk2 2 10 11, mk2 2 26 27,     -- 24..28: s1 = -x0+x1+x2-x3+x4+x5
    mk2 3 6 7, mk2 2 29 8, mk2 2 30 9, mk2 3 31 10, mk2 2 32 11,     -- 29..33: s2 = x0-x1+x2+x3-x4+x5
    mk2 2 6 7, mk2 3 34 8, mk2 2 35 9, mk2 2 36 10, mk2 3 37 11,     -- 34..38: s3 = x0+x1-x2+x3+x4-x5
    mk2 4 6 9, mk2 4 39 28,                                          -- 39..40: x0*x3*s1
    mk2 4 7 10, mk2 4 41 33,                                         -- 41..42: x1*x4*s2
    mk2 4 8 11, mk2 4 43 38,                                         -- 43..44: x2*x5*s3
    mk2 2 40 42, mk2 2 45 44,                                        -- 45..46: pos
    mk2 4 7 8, mk2 4 47 9,                                           -- 47..48: x1*x2*x3
    mk2 4 6 8, mk2 4 49 10,                                          -- 49..50: x0*x2*x4
    mk2 4 6 7, mk2 4 51 11,                                          -- 51..52: x0*x1*x5
    mk2 4 10 11, mk2 4 9 53,                                         -- 53..54: x3*x4*x5
    mk2 2 48 50, mk2 2 52 54, mk2 2 55 56,                           -- 55..57: neg
    mk2 3 46 57,                                                     -- 58: deltaX
    mk2 4 6 28, mk2 3 59 39, mk2 3 60 47, mk2 2 61 41, mk2 2 62 43, mk2 3 63 53, -- 59..64: deltaX4
    mk2 4 64 64,                                                     -- 65: deltaX4^2
    mkc rSq, mk2 4 66 16, mk2 4 67 6, mk2 4 68 58,                   -- 66..69: 4*rSq*x0*deltaX
    mk2 3 65 69                                                      -- 70: deltaX4^2 - 4*rSq*x0*deltaX
  ]
  p0 ++ body

/-- Shared 3D linear-curve `deltaX` prefix (nodes `0..65`):
- `d3 = d3_0 + s3_0*y0 + s3_1*(y1+y2)`, `X3 = d3^2` (nodes 31, 32)
- `d4 = d4_0 + s4*(y0+y2)`,             `X4 = d4^2` (nodes 37, 38)
- `d5 = d5_0 + s5*(y0+y1)`,             `X5 = d5^2` (nodes 43, 44)
- Euler-Gram `deltaX(x0, x1, x2, X3, X4, X5)` at node `65`. -/
def lin3DDeltaPrefix (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : QR) : List (NNode 6) :=
  let p0 := lpPreludeNodes                     -- 0..23
  let bSides : List (NNode 6) := [
    mkc d3_0, mkc s3_0, mk2 4 25 0, mk2 2 24 26,                     -- 24..27: d3_0 + s3_0*y0
    mkc s3_1, mk2 2 1 2, mk2 4 28 29, mk2 2 27 30, mk2 4 31 31,      -- 28..32: d3 = 31, X3 = 32
    mkc d4_0, mkc s4, mk2 2 0 2, mk2 4 34 35, mk2 2 33 36, mk2 4 37 37, -- 33..38: d4 = 37, X4 = 38
    mkc d5_0, mkc s5, mk2 2 0 1, mk2 4 40 41, mk2 2 39 42, mk2 4 43 43  -- 39..44: d5 = 43, X5 = 44
  ]
  let bDelta : List (NNode 6) := [
    mk2 2 7 8, mk2 3 45 32, mk2 4 46 46, mk2 4 6 47,                 -- 45..48: a1=46, x0*a1^2=48
    mk2 2 6 8, mk2 3 49 38, mk2 4 50 50, mk2 4 7 51,                 -- 49..52: a2=50, x1*a2^2=52
    mk2 2 6 7, mk2 3 53 44, mk2 4 54 54, mk2 4 8 55,                 -- 53..56: a3=54, x2*a3^2=56
    mk2 4 6 16, mk2 4 7 8, mk2 4 57 58,                              -- 57..59: 4*x0*x1*x2
    mk2 4 46 50, mk2 4 60 54, mk2 2 59 61,                           -- 60..62: 4*x0*x1*x2 + a1*a2*a3
    mk2 2 48 52, mk2 2 63 56,                                        -- 63..64: sum x_i*a_i^2
    mk2 3 62 64                                                      -- 65: deltaX
  ]
  p0 ++ bSides ++ bDelta

/-- Pure-polynomial 3D linear-curve `deltaY` DAG (68 fixed nodes, zero `sqrt`, zero `atan`):
if `neg = false` computes `deltaY(...) - cThr`, else `cThr - deltaY(...)`. -/
def mkLin3DDeltaNodes (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : QR) (neg : Bool) : List (NNode 6) :=
  lin3DDeltaPrefix d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 ++ [
    mkc cThr,                                                        -- 66: cThr
    if neg then mk2 3 66 65 else mk2 3 65 66                         -- 67: ±(deltaX - cThr)
  ]

/-- Dihedral block for `mkLin3DDirectTaumNodes`:
uses `x` indices `(6, 7, 8, 32, 38, 44)`, `S = 70`, `2*sqrtD = 71`. -/
def lin3DDihBlock (k : Nat) (tag : Nat) (base : Nat) : List (NNode 6) :=
  let (yIdx, x1, x2, x3, x4, x5, x6) :=
    match k with
    | 0 => (0, 6, 7, 8, 32, 38, 44)
    | 1 => (1, 7, 8, 6, 38, 44, 32)
    | _ => (2, 8, 6, 7, 44, 32, 38)
  let core : List (NNode 6) := [
    mk2 3 x5 x3,                       -- base+0: x5 - x3
    mk2 3 x2 x6,                       -- base+1: x2 - x6
    mk2 4 base (base+1),               -- base+2: (x5 - x3)*(x2 - x6)
    mk2 4 x1 14,                       -- base+3: 2*x1
    mk2 3 70 (base+3),                 -- base+4: S - 2*x1
    mk2 4 x4 15,                       -- base+5: 3*x4
    mk2 3 (base+4) (base+5),           -- base+6: S - 2*x1 - 3*x4
    mk2 4 x1 (base+6),                 -- base+7: x1*(S - 2*x1 - 3*x4)
    mk2 2 (base+2) (base+7),           -- base+8: deltaX4_k
    mk2 3 12 (base+8),                 -- base+9: -deltaX4_k
    mk2 4 yIdx 71,                     -- base+10: y_k * (2*sqrtD)
    mk2 5 (base+10) 0,                 -- base+11: inv(2*y_k*sqrtD)
    mk2 4 (base+9) (base+11)           -- base+12: t = -deltaX4_k / (2*y_k*sqrtD)
  ]
  let tail : List (NNode 6) :=
    if tag == 0 then [
      mk2 11 (base+12) 0,              -- base+13: atan(t)
      mk2 2 17 (base+13)               -- base+14: pi/2 + atan(t)
    ] else if tag == 1 then [
      mk2 2 (base+12) 13,              -- base+13: t + 1
      mk2 3 13 (base+12),              -- base+14: 1 - t
      mk2 5 (base+14) 0,               -- base+15: inv(1 - t)
      mk2 4 (base+13) (base+15),       -- base+16: (t + 1)/(1 - t)
      mk2 11 (base+16) 0,              -- base+17: atan(...)
      mk2 2 18 (base+17)               -- base+18: pi/4 + atan(...)
    ] else [
      mk2 3 (base+12) 13,              -- base+13: t - 1
      mk2 2 (base+12) 13,              -- base+14: t + 1
      mk2 5 (base+14) 0,               -- base+15: inv(t + 1)
      mk2 4 (base+13) (base+15),       -- base+16: (t - 1)/(t + 1)
      mk2 11 (base+16) 0,              -- base+17: atan(...)
      mk2 4 15 18,                     -- base+18: 3*(pi/4)
      mk2 2 (base+18) (base+17)        -- base+19: 3*pi/4 + atan(...)
    ]
  core ++ tail

/-- Unified pole-free 3D direct-`taum` DAG (covers ALL `5T1_Ear1`, `5T1_Ear2`, `6T1_Ear`, `6T1_Mid`):
`taum(y0, y1, y2, d3, d4, d5) + c0 + cy0*y0 + cy1*y1 + cy2*y2 + c3*d3`. -/
def mkLin3DDirectTaumNodes
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 : QR)
    (sig : Nat) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let t0 := sig % 4
  let t1 := (sig / 4) % 4
  let t2 := (sig / 16) % 4
  let pre := lin3DDeltaPrefix d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5  -- 0..65 (d3=31, X3=32, X4=38, X5=44, deltaX=65)
  let bS : List (NNode 6) := [
    mks 65 s0 s1 s2 s3,                -- 66: sqrtD
    mk2 2 45 6,                        -- 67: x0 + x1 + x2
    mk2 2 32 38,                       -- 68: X3 + X4
    mk2 2 68 44,                       -- 69: X3 + X4 + X5
    mk2 2 67 69,                       -- 70: S
    mk2 4 66 14                        -- 71: 2*sqrtD
  ]
  let b0 := 72
  let d0 := lin3DDihBlock 0 t0 b0; let idx0 := b0 + d0.length - 1
  let b1 := b0 + d0.length
  let d1 := lin3DDihBlock 1 t1 b1; let idx1 := b1 + d1.length - 1
  let b2 := b1 + d1.length
  let d2 := lin3DDihBlock 2 t2 b2; let idx2 := b2 + d2.length - 1
  let br := b2 + d2.length
  let r0 := rhoBlock 0 br;      let ir0 := br + 2
  let r1 := rhoBlock 1 (br+3);  let ir1 := br + 5
  let r2 := rhoBlock 2 (br+6);  let ir2 := br + 8
  let bt := br + 9
  let bTail : List (NNode 6) := [
    mk2 4 ir0 idx0,                    -- bt+0: rho0 * dih0
    mk2 4 ir1 idx1,                    -- bt+1: rho1 * dih1
    mk2 4 ir2 idx2,                    -- bt+2: rho2 * dih2
    mk2 2 bt (bt+1),                   -- bt+3
    mk2 2 (bt+3) (bt+2),               -- bt+4: sum rho*dih
    mk2 2 19 20,                       -- bt+5: pi + sol0
    mk2 3 (bt+4) (bt+5),               -- bt+6: taum
    mkc c0,                            -- bt+7: c0
    mk2 2 (bt+6) (bt+7),               -- bt+8: taum + c0
    mkc cy0, mk2 4 (bt+9) 0, mk2 2 (bt+8) (bt+10),   -- bt+9..11: + cy0*y0
    mkc cy1, mk2 4 (bt+12) 1, mk2 2 (bt+11) (bt+13), -- bt+12..14: + cy1*y1
    mkc cy2, mk2 4 (bt+15) 2, mk2 2 (bt+14) (bt+16), -- bt+15..17: + cy2*y2
    mkc c3, mk2 4 (bt+18) 31, mk2 2 (bt+17) (bt+19)  -- bt+18..20: + c3*d3
  ]
  pre ++ bS ++ d0 ++ d1 ++ d2 ++ r0 ++ r1 ++ r2 ++ bTail

/-! ## 3. Concrete Adapters for All 4 Contracts (`std5`, `pent_diag`, `pent_pro`, `std6`) -/

-- Shared derivatives & polynomial certs
def mkPhDy5 (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkCleanDerivNodes 1 false (mkQ 0 1)

def mkPhDy4 (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkCleanDerivNodes 0 false (mkQ 0 1)

def mkPhLagNum1 (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkLagrangeNum1Nodes (mkQ 11 80)

def mkPh5T1AzRatio (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkDihRatioPolyNodes (mkQ 1369 40000)

def mkPh5T1MidDihRatio (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkDihRatioPolyNodes (mkQ 62001 250000)

/-- Generic linear-guard adapter. -/
def mkPhLinear (c0 c1 c2 c3 c4 c5 c6 : QR) (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkLinearNodes56 c0 c1 c2 c3 c4 c5 c6

/-- Generic `mkLin3DDeltaNodes` adapter. -/
def mkPhLin3DDelta (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : QR) (neg : Bool)
    (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkLin3DDeltaNodes d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr neg

/-- Generic `mkLin3DDirectTaumNodes` adapter with `tagsOkEar56`. -/
def mkPhEarLin3Taum (d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 : QR)
    (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkEar56 tags then
    match sqrts with
    | [s0, s1, s2, s3] =>
        mkLin3DDirectTaumNodes d3_0 s3_0 s3_1 (mkQ 2 1) (mkQ 0 1) (mkQ 2 1) (mkQ 0 1)
          c0 cy0 cy1 cy2 c3 tags s0 s1 s2 s3
    | _ => []
  else []

-- 1A adapters
def mkPhEulerEar (c0 : QR) (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkEar56 tags then
    match sqrts with
    | [s0, s1, s2, s3] =>
        mkEulerTaumNodes (mkQ 0 1) c0
          (vec6 (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)) tags s0 s1 s2 s3
    | _ => []
  else []

def mkPhEulerMid5 (c0 : QR) (cy : Fin 6 → QR) (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkMid5 tags then
    match sqrts with
    | [s0, s1, s2, s3] => mkEulerTaumNodes (mkQ 0 1) c0 cy tags s0 s1 s2 s3
    | _ => []
  else []

def mkPh1AEar     := mkPhEulerEar (mkQ (-103) 1000)
def mkPh1AEarDiag := mkPhEulerEar (mkQ (-1135) 10000)
def mkPh1AMid     := mkPhEulerMid5 (mkQ (-2759) 10000) (vec6 (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1))
def mkPh1AMidDiag := mkPhEulerMid5 (mkQ (-43) 100)     (vec6 (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1))
def mkPh1AMidPro  := mkPhEulerMid5 (mkQ (-44) 100)     (vec6 (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1))

-- 1B Lagrange adapters (`cDih = 11/80, r1 = -2/25`)
def mkPhLag (c0 : QR) (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkEar56 tags then
    match sqrts with
    | [s0, s1, s2, s3] => mkLagrangeTaumNodes (mkQ 11 80) (mkQ (-2) 25) c0 tags s0 s1 s2 s3
    | _ => []
  else []

def mkPh1BQStd     := mkPhLag (mkQ (-105) 1000)
def mkPh1BQCut     := mkPhLag (mkQ (-1285) 10000)
def mkPh1BQCutDiag := mkPhLag (mkQ (-1465) 10000)
def mkPh1BQProCut  := mkPhLag (mkQ (-152) 1000)

-- 6T1_Mid 5-bucket specification: `(ear_lb, d0 - 4*sl, sl)` for buckets 0..4
def bk6Spec (b : Nat) : QR × QR × QR :=
  match b with
  | 0 => (mkQ 40 1000,   mkQ 301 100, mkQ 0 1)    -- 3.01
  | 1 => (mkQ (-175) 1000, mkQ 142 100, mkQ 42 100) -- 3.10 + 0.42*(s) = 1.42 + 0.42*(a+b)
  | 2 => (mkQ (-345) 1000, mkQ 154 100, mkQ 42 100) -- 3.22 + 0.42*(s) = 1.54 + 0.42*(a+b)
  | 3 => (mkQ (-472) 1000, mkQ 165 100, mkQ 42 100) -- 3.33 + 0.42*(s) = 1.65 + 0.42*(a+b)
  | _ => (mkQ (-552) 1000, mkQ 173 100, mkQ 42 100) -- 3.41 + 0.42*(s) = 1.73 + 0.42*(a+b)

/-- Unified 6T1_Mid adapter for bucket triple `(b0, b1, b2)` with `tagsOkZero` (`tags = 0`). -/
def mkPh6T1Mid (b0 b1 b2 : Nat) (cGoal : QR) (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkZero tags then
    match sqrts with
    | [s0, s1, s2, s3] =>
        let (_, d3_0, s3_1) := bk6Spec b0
        let (_, d4_0, s4)   := bk6Spec b1
        let (_, d5_0, s5)   := bk6Spec b2
        mkLin3DDirectTaumNodes d3_0 (mkQ 0 1) s3_1 d4_0 s4 d5_0 s5
          cGoal (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) 0 s0 s1 s2 s3
    | _ => []
  else []

/-! ## 4. Direct `SJet56` Evaluators & Multi-Evaluator Tree Checker (Zero `NNode`/`Tree4`) -/

/-- Exact `2^56`-scaled `SI` integer constants (`2, 3, 4`). -/
def phSiTwo : SI := .pos 144115188075855872 144115188075855872
def phSiThree : SI := .pos 216172782113783808 216172782113783808
def phSiFour : SI := .pos 288230376151711744 288230376151711744

/-- Pre-packed `2^56`-scaled `SI` transcendental constants matching `lpLit7S56`. -/
def phSiPi2 : SI := .pos 113187804032455044 113187804032455045
def phSiPi4 : SI := .pos 56593902016227522 56593902016227523
noncomputable def phSiThreePi4 : SI := siMul56 phSiThree phSiPi4
def phSiPi : SI := .pos 226375608064910088 226375608064910089
def phSiSol0 : SI := .pos 39724313675525148 39724313963755525
def phSiRhoSlope : SI := .pos 24316618734433944 24316619011578537
def phSiHalfRhoSlope : SI := .pos 12158309367216972 12158309505789269
noncomputable def phSiPiPlusSol0 : SI := siAdd phSiPi phSiSol0

/-- Fast multiplication of 1-variable affine jet `av + s * (y_0 - c_0)` by `B : SJet56`. -/
noncomputable def phMulAff0 (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflate av (natCeilShift56 (wAbs box.w.w0 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56 av bv) ⟨siMul56 s bv, .zero, .zero, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg0 := siMul56 s bg.p0
      .full (siMul56 av bv)
        ⟨siAdd (siMul56 bg.p0 av) (siMul56 s bv), siMul56 bg.p1 av, siMul56 bg.p2 av,
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨siAdd sg0 sg0, siMul56 s bg.p1, .zero, siMul56 s bg.p2, .zero, .zero⟩,
         if box.a.a3 then some ⟨siMul56 s bg.p3, .zero, .zero, .zero⟩ else none,
         if box.a.a4 then some ⟨siMul56 s bg.p4, .zero, .zero, .zero, .zero⟩ else none,
         if box.a.a5 then some ⟨siMul56 s bg.p5, .zero, .zero, .zero, .zero, .zero⟩ else none⟩
  | .full bv bg be =>
      let PB := sPB56 box B; let b0 := be.r012; let sp0 := siMul56 s PB.p0
      .full (siMul56 av bv)
        ⟨siAdd (siMul56 bg.p0 av) (siMul56 s bv), siMul56 bg.p1 av, siMul56 bg.p2 av,
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨siAdd (siAdd (siMul56 b0.e00 VA) sp0) sp0,
          siAdd (siMul56 b0.e10 VA) (siMul56 s PB.p1), siMul56 b0.e11 VA,
          siAdd (siMul56 b0.e20 VA) (siMul56 s PB.p2), siMul56 b0.e21 VA, siMul56 b0.e22 VA⟩,
         if box.a.a3 then
           let rb := be.r3.getD sRow3Zero
           some ⟨siAdd (siMul56 rb.e30 VA) (siMul56 s PB.p3), siMul56 rb.e31 VA, siMul56 rb.e32 VA, siMul56 rb.e33 VA⟩
         else none,
         if box.a.a4 then
           let rb := be.r4.getD sRow4Zero
           some ⟨siAdd (siMul56 rb.e40 VA) (siMul56 s PB.p4), siMul56 rb.e41 VA, siMul56 rb.e42 VA, siMul56 rb.e43 VA, siMul56 rb.e44 VA⟩
         else none,
         if box.a.a5 then
           let rb := be.r5.getD sRow5Zero
           some ⟨siAdd (siMul56 rb.e50 VA) (siMul56 s PB.p5), siMul56 rb.e51 VA, siMul56 rb.e52 VA, siMul56 rb.e53 VA, siMul56 rb.e54 VA, siMul56 rb.e55 VA⟩
         else none⟩

/-- Fast multiplication of 1-variable affine jet `av + s * (y_1 - c_1)` by `B : SJet56`. -/
noncomputable def phMulAff1 (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflate av (natCeilShift56 (wAbs box.w.w1 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56 av bv) ⟨.zero, siMul56 s bv, .zero, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg1 := siMul56 s bg.p1
      .full (siMul56 av bv)
        ⟨siMul56 bg.p0 av, siAdd (siMul56 bg.p1 av) (siMul56 s bv), siMul56 bg.p2 av,
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨.zero, siMul56 s bg.p0, siAdd sg1 sg1, .zero, siMul56 s bg.p2, .zero⟩,
         if box.a.a3 then some ⟨.zero, siMul56 s bg.p3, .zero, .zero⟩ else none,
         if box.a.a4 then some ⟨.zero, siMul56 s bg.p4, .zero, .zero, .zero⟩ else none,
         if box.a.a5 then some ⟨.zero, siMul56 s bg.p5, .zero, .zero, .zero, .zero⟩ else none⟩
  | .full bv bg be =>
      let PB := sPB56 box B; let b0 := be.r012; let sp1 := siMul56 s PB.p1
      .full (siMul56 av bv)
        ⟨siMul56 bg.p0 av, siAdd (siMul56 bg.p1 av) (siMul56 s bv), siMul56 bg.p2 av,
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨siMul56 b0.e00 VA,
          siAdd (siMul56 b0.e10 VA) (siMul56 s PB.p0),
          siAdd (siAdd (siMul56 b0.e11 VA) sp1) sp1,
          siMul56 b0.e20 VA,
          siAdd (siMul56 b0.e21 VA) (siMul56 s PB.p2),
          siMul56 b0.e22 VA⟩,
         if box.a.a3 then
           let rb := be.r3.getD sRow3Zero
           some ⟨siMul56 rb.e30 VA, siAdd (siMul56 rb.e31 VA) (siMul56 s PB.p3), siMul56 rb.e32 VA, siMul56 rb.e33 VA⟩
         else none,
         if box.a.a4 then
           let rb := be.r4.getD sRow4Zero
           some ⟨siMul56 rb.e40 VA, siAdd (siMul56 rb.e41 VA) (siMul56 s PB.p4), siMul56 rb.e42 VA, siMul56 rb.e43 VA, siMul56 rb.e44 VA⟩
         else none,
         if box.a.a5 then
           let rb := be.r5.getD sRow5Zero
           some ⟨siMul56 rb.e50 VA, siAdd (siMul56 rb.e51 VA) (siMul56 s PB.p5), siMul56 rb.e52 VA, siMul56 rb.e53 VA, siMul56 rb.e54 VA, siMul56 rb.e55 VA⟩
         else none⟩

/-- Fast multiplication of 1-variable affine jet `av + s * (y_2 - c_2)` by `B : SJet56`. -/
noncomputable def phMulAff2 (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflate av (natCeilShift56 (wAbs box.w.w2 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56 av bv) ⟨.zero, .zero, siMul56 s bv, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg2 := siMul56 s bg.p2
      .full (siMul56 av bv)
        ⟨siMul56 bg.p0 av, siMul56 bg.p1 av, siAdd (siMul56 bg.p2 av) (siMul56 s bv),
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨.zero, .zero, .zero, siMul56 s bg.p0, siMul56 s bg.p1, siAdd sg2 sg2⟩,
         if box.a.a3 then some ⟨.zero, .zero, siMul56 s bg.p3, .zero⟩ else none,
         if box.a.a4 then some ⟨.zero, .zero, siMul56 s bg.p4, .zero, .zero⟩ else none,
         if box.a.a5 then some ⟨.zero, .zero, siMul56 s bg.p5, .zero, .zero, .zero⟩ else none⟩
  | .full bv bg be =>
      let PB := sPB56 box B; let b0 := be.r012; let sp2 := siMul56 s PB.p2
      .full (siMul56 av bv)
        ⟨siMul56 bg.p0 av, siMul56 bg.p1 av, siAdd (siMul56 bg.p2 av) (siMul56 s bv),
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨siMul56 b0.e00 VA, siMul56 b0.e10 VA, siMul56 b0.e11 VA,
          siAdd (siMul56 b0.e20 VA) (siMul56 s PB.p0),
          siAdd (siMul56 b0.e21 VA) (siMul56 s PB.p1),
          siAdd (siAdd (siMul56 b0.e22 VA) sp2) sp2⟩,
         if box.a.a3 then
           let rb := be.r3.getD sRow3Zero
           some ⟨siMul56 rb.e30 VA, siMul56 rb.e31 VA, siAdd (siMul56 rb.e32 VA) (siMul56 s PB.p3), siMul56 rb.e33 VA⟩
         else none,
         if box.a.a4 then
           let rb := be.r4.getD sRow4Zero
           some ⟨siMul56 rb.e40 VA, siMul56 rb.e41 VA, siAdd (siMul56 rb.e42 VA) (siMul56 s PB.p4), siMul56 rb.e43 VA, siMul56 rb.e44 VA⟩
         else none,
         if box.a.a5 then
           let rb := be.r5.getD sRow5Zero
           some ⟨siMul56 rb.e50 VA, siMul56 rb.e51 VA, siAdd (siMul56 rb.e52 VA) (siMul56 s PB.p5), siMul56 rb.e53 VA, siMul56 rb.e54 VA, siMul56 rb.e55 VA⟩
         else none⟩

/-- Direct `SJet56` Euler-Gram `deltaX` returning `(delta, a1, a2, a3)`. -/
noncomputable def evalPhDeltaDirect56 (box : SBox56) (x0 x1 x2 x3 x4 x5 : SJet56) :
    SJet56 × SJet56 × SJet56 × SJet56 :=
  let a1 := sSubJet56 (sAddJet56 x1 x2) x3
  let a2 := sSubJet56 (sAddJet56 x0 x2) x4
  let a3 := sSubJet56 (sAddJet56 x0 x1) x5
  let xa1 := sMulJetS56 box x0 (sSqrJet56 box a1)
  let xa2 := sMulJetS56 box x1 (sSqrJet56 box a2)
  let xa3 := sMulJetS56 box x2 (sSqrJet56 box a3)
  let t4x := sMulJetS56 box (sMulJetK56 x0 phSiFour) (sMulJetS56 box x1 x2)
  let ta123 := sMulJetS56 box (sMulJetS56 box a1 a2) a3
  let delta := sSubJet56 (sAddJet56 t4x ta123) (sAddJet56 (sAddJet56 xa1 xa2) xa3)
  (delta, a1, a2, a3)

/-- Direct `SJet56` solid angle `2 * atan(sqrtD / twoEulerAY)`. -/
noncomputable def evalPhSolDirect56 (box : SBox56) (y2 a1 a2 a3 sqrtD : SJet56) :
    Option SJet56 :=
  let o0 := if box.a.a0 then siOne56 else .zero
  let o1 := if box.a.a1 then siOne56 else .zero
  let o2 := if box.a.a2 then siOne56 else .zero
  let y012 := phMulAff0 box box.c.c0 o0 (phMulAff1 box box.c.c1 o1 y2)
  let eA2 := sAddJet56 (sMulJetK56 y012 phSiTwo)
               (sAddJet56 (sAddJet56 (phMulAff0 box box.c.c0 o0 a1)
                                     (phMulAff1 box box.c.c1 o1 a2))
                          (phMulAff2 box box.c.c2 o2 a3))
  match sInvJet56 true box eA2 with
  | none => none
  | some invEA2 =>
    match sAtanJet56 box (sMulJetS56 box sqrtD invEA2) with
    | none => none
    | some atSol => some (sMulJetK56 atSol phSiTwo)

/-- Direct `SJet56` dihedral angle (`tag = 0`: pole-free `pi/2 + atan(t)`,
`tag = 1`: `pi/4 + atan((t+1)/(1-t))`, `tag = 2`: `3*pi/4 + atan((t-1)/(t+1))`). -/
noncomputable def evalPhDihDirect56 (box : SBox56) (tag : Nat) (S yTwoSqrtD xk xb xc xd xe xf : SJet56) :
    Option SJet56 :=
  let d4 := sAddJet56 (sMulJetS56 box (sSubJet56 xe xc) (sSubJet56 xb xf))
              (sMulJetS56 box xk (sSubJet56 (sSubJet56 S (sMulJetK56 xk phSiTwo)) (sMulJetK56 xd phSiThree)))
  match sInvJet56 true box yTwoSqrtD with
  | none => none
  | some invDen =>
    let t := sMulJetS56 box (sSubJet56 (.const .zero) d4) invDen
    if tag == 0 then
      match sAtanJet56 box t with
      | none => none
      | some atT => some (sAddJet56 (.const phSiPi2) atT)
    else if tag == 1 then
      match sInvJet56 true box (sSubJet56 (.const siOne56) t) with
      | none => none
      | some inv1mt =>
        match sAtanJet56 box (sMulJetS56 box (sAddJet56 t (.const siOne56)) inv1mt) with
        | none => none
        | some atT => some (sAddJet56 (.const phSiPi4) atT)
    else
      match sInvJet56 true box (sAddJet56 t (.const siOne56)) with
      | none => none
      | some invtp1 =>
        match sAtanJet56 box (sMulJetS56 box (sSubJet56 t (.const siOne56)) invtp1) with
        | none => none
        | some atT => some (sAddJet56 (.const phSiThreePi4) atT)

/-- Direct `SJet56` tetrahedron geometry `(sol, dih0, dih1, dih2)`. -/
noncomputable def evalPhTetraGeom56 (box : SBox56) (tags : Nat) (s0 s1 s2 s3 : QR) :
    Option (SJet56 × SJet56 × SJet56 × SJet56) :=
  let t0 := tags % 4
  let t1 := (tags / 4) % 4
  let t2 := (tags / 16) % 4
  let y0 : SJet56 := if box.a.a0 then .lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const box.c.c0
  let y1 : SJet56 := if box.a.a1 then .lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const box.c.c1
  let y2 : SJet56 := if box.a.a2 then .lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const box.c.c2
  let y3 : SJet56 := if box.a.a3 then .lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩ else .const box.c.c3
  let y4 : SJet56 := if box.a.a4 then .lin box.c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩ else .const box.c.c4
  let y5 : SJet56 := if box.a.a5 then .lin box.c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩ else .const box.c.c5
  let x0 := sSqrJet56 box y0; let x1 := sSqrJet56 box y1; let x2 := sSqrJet56 box y2
  let x3 := sSqrJet56 box y3; let x4 := sSqrJet56 box y4; let x5 := sSqrJet56 box y5
  let (delta, a1, a2, a3) := evalPhDeltaDirect56 box x0 x1 x2 x3 x4 x5
  match sSqrtJet56 box s0 s1 s2 s3 delta with
  | none => none
  | some sqrtD =>
    let S := sAddJet56 (sAddJet56 (sAddJet56 x0 x1) x2) (sAddJet56 (sAddJet56 x3 x4) x5)
    let twoSqrtD := sMulJetK56 sqrtD phSiTwo
    match evalPhSolDirect56 box y2 a1 a2 a3 sqrtD with
    | none => none
    | some sol =>
      match evalPhDihDirect56 box t0 S (phMulAff0 box box.c.c0 (if box.a.a0 then siOne56 else .zero) twoSqrtD) x0 x1 x2 x3 x4 x5 with
      | none => none
      | some dih0 =>
        match evalPhDihDirect56 box t1 S (phMulAff1 box box.c.c1 (if box.a.a1 then siOne56 else .zero) twoSqrtD) x1 x2 x0 x4 x5 x3 with
        | none => none
        | some dih1 =>
          match evalPhDihDirect56 box t2 S (phMulAff2 box box.c.c2 (if box.a.a2 then siOne56 else .zero) twoSqrtD) x2 x0 x1 x5 x3 x4 with
          | none => none
          | some dih2 => some (sol, dih0, dih1, dih2)

/-- Kernel-twin `SJet56` Euler-Gram `deltaX` returning `(delta, a1, a2, a3)`. -/
noncomputable def phMulAff0K (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflateK av (natCeilShift56K (wAbsK box.w.w0 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56K av bv) ⟨siMul56K s bv, .zero, .zero, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg0 := siMul56K s bg.p0
      .full (siMul56K av bv)
        ⟨siAddK (siMul56K bg.p0 av) (siMul56K s bv), siMul56K bg.p1 av, siMul56K bg.p2 av,
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨siAddK sg0 sg0, siMul56K s bg.p1, .zero, siMul56K s bg.p2, .zero, .zero⟩,
         Bool.casesOn box.a.a3 none (some ⟨siMul56K s bg.p3, .zero, .zero, .zero⟩),
         Bool.casesOn box.a.a4 none (some ⟨siMul56K s bg.p4, .zero, .zero, .zero, .zero⟩),
         Bool.casesOn box.a.a5 none (some ⟨siMul56K s bg.p5, .zero, .zero, .zero, .zero, .zero⟩)⟩
  | .full bv bg be =>
      let PB := sPB56K box B; let b0 := be.r012; let sp0 := siMul56K s PB.p0
      .full (siMul56K av bv)
        ⟨siAddK (siMul56K bg.p0 av) (siMul56K s bv), siMul56K bg.p1 av, siMul56K bg.p2 av,
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨siAddK (siAddK (siMul56K b0.e00 VA) sp0) sp0,
          siAddK (siMul56K b0.e10 VA) (siMul56K s PB.p1), siMul56K b0.e11 VA,
          siAddK (siMul56K b0.e20 VA) (siMul56K s PB.p2), siMul56K b0.e21 VA, siMul56K b0.e22 VA⟩,
         Bool.casesOn box.a.a3 none
           (let rb : SRow3 := Option.casesOn be.r3 sRow3Zero (fun r => r)
            some ⟨siAddK (siMul56K rb.e30 VA) (siMul56K s PB.p3), siMul56K rb.e31 VA, siMul56K rb.e32 VA, siMul56K rb.e33 VA⟩),
         Bool.casesOn box.a.a4 none
           (let rb : SRow4 := Option.casesOn be.r4 sRow4Zero (fun r => r)
            some ⟨siAddK (siMul56K rb.e40 VA) (siMul56K s PB.p4), siMul56K rb.e41 VA, siMul56K rb.e42 VA, siMul56K rb.e43 VA, siMul56K rb.e44 VA⟩),
         Bool.casesOn box.a.a5 none
           (let rb : SRow5 := Option.casesOn be.r5 sRow5Zero (fun r => r)
            some ⟨siAddK (siMul56K rb.e50 VA) (siMul56K s PB.p5), siMul56K rb.e51 VA, siMul56K rb.e52 VA, siMul56K rb.e53 VA, siMul56K rb.e54 VA, siMul56K rb.e55 VA⟩)⟩

noncomputable def phMulAff1K (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflateK av (natCeilShift56K (wAbsK box.w.w1 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56K av bv) ⟨.zero, siMul56K s bv, .zero, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg1 := siMul56K s bg.p1
      .full (siMul56K av bv)
        ⟨siMul56K bg.p0 av, siAddK (siMul56K bg.p1 av) (siMul56K s bv), siMul56K bg.p2 av,
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨.zero, siMul56K s bg.p0, siAddK sg1 sg1, .zero, siMul56K s bg.p2, .zero⟩,
         Bool.casesOn box.a.a3 none (some ⟨.zero, siMul56K s bg.p3, .zero, .zero⟩),
         Bool.casesOn box.a.a4 none (some ⟨.zero, siMul56K s bg.p4, .zero, .zero, .zero⟩),
         Bool.casesOn box.a.a5 none (some ⟨.zero, siMul56K s bg.p5, .zero, .zero, .zero, .zero⟩)⟩
  | .full bv bg be =>
      let PB := sPB56K box B; let b0 := be.r012; let sp1 := siMul56K s PB.p1
      .full (siMul56K av bv)
        ⟨siMul56K bg.p0 av, siAddK (siMul56K bg.p1 av) (siMul56K s bv), siMul56K bg.p2 av,
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨siMul56K b0.e00 VA,
          siAddK (siMul56K b0.e10 VA) (siMul56K s PB.p0),
          siAddK (siAddK (siMul56K b0.e11 VA) sp1) sp1,
          siMul56K b0.e20 VA,
          siAddK (siMul56K b0.e21 VA) (siMul56K s PB.p2),
          siMul56K b0.e22 VA⟩,
         Bool.casesOn box.a.a3 none
           (let rb : SRow3 := Option.casesOn be.r3 sRow3Zero (fun r => r)
            some ⟨siMul56K rb.e30 VA, siAddK (siMul56K rb.e31 VA) (siMul56K s PB.p3), siMul56K rb.e32 VA, siMul56K rb.e33 VA⟩),
         Bool.casesOn box.a.a4 none
           (let rb : SRow4 := Option.casesOn be.r4 sRow4Zero (fun r => r)
            some ⟨siMul56K rb.e40 VA, siAddK (siMul56K rb.e41 VA) (siMul56K s PB.p4), siMul56K rb.e42 VA, siMul56K rb.e43 VA, siMul56K rb.e44 VA⟩),
         Bool.casesOn box.a.a5 none
           (let rb : SRow5 := Option.casesOn be.r5 sRow5Zero (fun r => r)
            some ⟨siMul56K rb.e50 VA, siAddK (siMul56K rb.e51 VA) (siMul56K s PB.p5), siMul56K rb.e52 VA, siMul56K rb.e53 VA, siMul56K rb.e54 VA, siMul56K rb.e55 VA⟩)⟩

noncomputable def phMulAff2K (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflateK av (natCeilShift56K (wAbsK box.w.w2 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56K av bv) ⟨.zero, .zero, siMul56K s bv, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg2 := siMul56K s bg.p2
      .full (siMul56K av bv)
        ⟨siMul56K bg.p0 av, siMul56K bg.p1 av, siAddK (siMul56K bg.p2 av) (siMul56K s bv),
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨.zero, .zero, .zero, siMul56K s bg.p0, siMul56K s bg.p1, siAddK sg2 sg2⟩,
         Bool.casesOn box.a.a3 none (some ⟨.zero, .zero, siMul56K s bg.p3, .zero⟩),
         Bool.casesOn box.a.a4 none (some ⟨.zero, .zero, siMul56K s bg.p4, .zero, .zero⟩),
         Bool.casesOn box.a.a5 none (some ⟨.zero, .zero, siMul56K s bg.p5, .zero, .zero, .zero⟩)⟩
  | .full bv bg be =>
      let PB := sPB56K box B; let b0 := be.r012; let sp2 := siMul56K s PB.p2
      .full (siMul56K av bv)
        ⟨siMul56K bg.p0 av, siMul56K bg.p1 av, siAddK (siMul56K bg.p2 av) (siMul56K s bv),
         siMul56K bg.p3 av, siMul56K bg.p4 av, siMul56K bg.p5 av⟩
        ⟨⟨siMul56K b0.e00 VA, siMul56K b0.e10 VA, siMul56K b0.e11 VA,
          siAddK (siMul56K b0.e20 VA) (siMul56K s PB.p0),
          siAddK (siMul56K b0.e21 VA) (siMul56K s PB.p1),
          siAddK (siAddK (siMul56K b0.e22 VA) sp2) sp2⟩,
         Bool.casesOn box.a.a3 none
           (let rb : SRow3 := Option.casesOn be.r3 sRow3Zero (fun r => r)
            some ⟨siMul56K rb.e30 VA, siMul56K rb.e31 VA, siAddK (siMul56K rb.e32 VA) (siMul56K s PB.p3), siMul56K rb.e33 VA⟩),
         Bool.casesOn box.a.a4 none
           (let rb : SRow4 := Option.casesOn be.r4 sRow4Zero (fun r => r)
            some ⟨siMul56K rb.e40 VA, siMul56K rb.e41 VA, siAddK (siMul56K rb.e42 VA) (siMul56K s PB.p4), siMul56K rb.e43 VA, siMul56K rb.e44 VA⟩),
         Bool.casesOn box.a.a5 none
           (let rb : SRow5 := Option.casesOn be.r5 sRow5Zero (fun r => r)
            some ⟨siMul56K rb.e50 VA, siMul56K rb.e51 VA, siAddK (siMul56K rb.e52 VA) (siMul56K s PB.p5), siMul56K rb.e53 VA, siMul56K rb.e54 VA, siMul56K rb.e55 VA⟩)⟩

noncomputable def evalPhDeltaDirect56K (box : SBox56) (x0 x1 x2 x3 x4 x5 : SJet56) :
    SJet56 × SJet56 × SJet56 × SJet56 :=
  let a1 := sSubJet56K (sAddJet56K x1 x2) x3
  let a2 := sSubJet56K (sAddJet56K x0 x2) x4
  let a3 := sSubJet56K (sAddJet56K x0 x1) x5
  let xa1 := sMulJetS56K box x0 (sSqrJet56K box a1)
  let xa2 := sMulJetS56K box x1 (sSqrJet56K box a2)
  let xa3 := sMulJetS56K box x2 (sSqrJet56K box a3)
  let t4x := sMulJetS56K box (sMulJetK56K x0 phSiFour) (sMulJetS56K box x1 x2)
  let ta123 := sMulJetS56K box (sMulJetS56K box a1 a2) a3
  let delta := sSubJet56K (sAddJet56K t4x ta123) (sAddJet56K (sAddJet56K xa1 xa2) xa3)
  (delta, a1, a2, a3)

noncomputable def evalPhSolDirect56K (box : SBox56) (y2 a1 a2 a3 sqrtD : SJet56) :
    Option SJet56 :=
  let o0 := Bool.casesOn box.a.a0 .zero siOne56
  let o1 := Bool.casesOn box.a.a1 .zero siOne56
  let o2 := Bool.casesOn box.a.a2 .zero siOne56
  let y012 := phMulAff0K box box.c.c0 o0 (phMulAff1K box box.c.c1 o1 y2)
  let eA2 := sAddJet56K (sMulJetK56K y012 phSiTwo)
               (sAddJet56K (sAddJet56K (phMulAff0K box box.c.c0 o0 a1)
                                       (phMulAff1K box box.c.c1 o1 a2))
                           (phMulAff2K box box.c.c2 o2 a3))
  match sInvJet56K true box eA2 with
  | none => none
  | some invEA2 =>
    match sAtanJet56K box (sMulJetS56K box sqrtD invEA2) with
    | none => none
    | some atSol => some (sMulJetK56K atSol phSiTwo)

noncomputable def evalPhDihDirect56K (box : SBox56) (tag : Nat) (S yTwoSqrtD xk xb xc xd xe xf : SJet56) :
    Option SJet56 :=
  let d4 := sAddJet56K (sMulJetS56K box (sSubJet56K xe xc) (sSubJet56K xb xf))
              (sMulJetS56K box xk (sSubJet56K (sSubJet56K S (sMulJetK56K xk phSiTwo)) (sMulJetK56K xd phSiThree)))
  match sInvJet56K true box yTwoSqrtD with
  | none => none
  | some invDen =>
    let t := sMulJetS56K box (sSubJet56K (.const .zero) d4) invDen
    Bool.casesOn (Nat.beq tag 0)
      (Bool.casesOn (Nat.beq tag 1)
        (match sInvJet56K true box (sAddJet56K t (.const siOne56)) with
         | none => none
         | some invtp1 =>
           match sAtanJet56K box (sMulJetS56K box (sSubJet56K t (.const siOne56)) invtp1) with
           | none => none
           | some atT => some (sAddJet56K (.const phSiThreePi4) atT))
        (match sInvJet56K true box (sSubJet56K (.const siOne56) t) with
         | none => none
         | some inv1mt =>
           match sAtanJet56K box (sMulJetS56K box (sAddJet56K t (.const siOne56)) inv1mt) with
           | none => none
           | some atT => some (sAddJet56K (.const phSiPi4) atT)))
      (match sAtanJet56K box t with
       | none => none
       | some atT => some (sAddJet56K (.const phSiPi2) atT))

noncomputable def evalPhTetraGeom56K (box : SBox56) (tags : Nat) (s0 s1 s2 s3 : QR) :
    Option (SJet56 × SJet56 × SJet56 × SJet56) :=
  evalTetraGeomAnalytic56K box phSiPi2 phSiPi4 phSiThreePi4 tags s0 s1 s2 s3

/-- Optional linear term accumulation helper (kernel twin). -/
noncomputable def phOptAddLinK (acc yJ : SJet56) (cS : SI) : SJet56 :=
  match cS with
  | .zero => acc
  | _ => sAddJet56K acc (sMulJetK56K yJ cS)

/-- Optional linear term accumulation helper (zero-cost when `cS = .zero`). -/
noncomputable def phOptAddLin (acc yJ : SJet56) (cS : SI) : SJet56 :=
  match cS with
  | .zero => acc
  | _ => sAddJet56 acc (sMulJetK56 yJ cS)

/-- Spec `SJet56` Euler-factored `taum + c0 + sum_i cy_i * y_i`. -/
noncomputable def evalPhEulerDirect56Spec (c0Eff cy0 cy1 cy2 cy3 cy4 cy5 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    match evalPhTetraGeom56 box tags s0 s1 s2 s3 with
    | none => none
    | some (sol, dih0, dih1, dih2) =>
      let s0' := if box.a.a0 then phSiRhoSlope else .zero
      let s1' := if box.a.a1 then phSiRhoSlope else .zero
      let s2' := if box.a.a2 then phSiRhoSlope else .zero
      let v0 := siMul56 (siSub box.c.c0 phSiTwo) phSiRhoSlope
      let v1 := siMul56 (siSub box.c.c1 phSiTwo) phSiRhoSlope
      let v2 := siMul56 (siSub box.c.c2 phSiTwo) phSiRhoSlope
      let main := sAddJet56 sol
                    (sAddJet56 (sAddJet56 (phMulAff0 box v0 s0' dih0) (phMulAff1 box v1 s1' dih1))
                               (phMulAff2 box v2 s2' dih2))
      let acc := sAddJet56 main (.const c0Eff)
      let y0 : SJet56 := if box.a.a0 then .lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const box.c.c0
      let y1 : SJet56 := if box.a.a1 then .lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const box.c.c1
      let y2 : SJet56 := if box.a.a2 then .lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const box.c.c2
      let y3 : SJet56 := if box.a.a3 then .lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩ else .const box.c.c3
      let y4 : SJet56 := if box.a.a4 then .lin box.c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩ else .const box.c.c4
      let y5 : SJet56 := if box.a.a5 then .lin box.c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩ else .const box.c.c5
      let acc := phOptAddLin acc y0 cy0
      let acc := phOptAddLin acc y1 cy1
      let acc := phOptAddLin acc y2 cy2
      let acc := phOptAddLin acc y3 cy3
      let acc := phOptAddLin acc y4 cy4
      let acc := phOptAddLin acc y5 cy5
      some acc
  | _ => none

/-- Spec `SJet56` Lagrange-factored `0.5*taum + cDih*(dih1 - dih2 - dih3) + r1*(2*y0 - y1 - y2) + c0`. -/
noncomputable def evalPhLagrangeDirect56Spec (cHalfSub cTwoDih cR1 c0Eff : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    match evalPhTetraGeom56 box tags s0 s1 s2 s3 with
    | none => none
    | some (sol, dih0, dih1, dih2) =>
      let s0' := if box.a.a0 then phSiHalfRhoSlope else .zero
      let s1' := if box.a.a1 then phSiHalfRhoSlope else .zero
      let s2' := if box.a.a2 then phSiHalfRhoSlope else .zero
      let v0 := siAdd (siMul56 (siSub box.c.c0 phSiTwo) phSiHalfRhoSlope) cTwoDih
      let v1 := siMul56 (siSub box.c.c1 phSiTwo) phSiHalfRhoSlope
      let v2 := siMul56 (siSub box.c.c2 phSiTwo) phSiHalfRhoSlope
      let main := sAddJet56 (sMulJetK56 sol cHalfSub)
                    (sAddJet56 (sAddJet56 (phMulAff0 box v0 s0' dih0) (phMulAff1 box v1 s1' dih1))
                               (phMulAff2 box v2 s2' dih2))
      let y0 : SJet56 := if box.a.a0 then .lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const box.c.c0
      let y1 : SJet56 := if box.a.a1 then .lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const box.c.c1
      let y2 : SJet56 := if box.a.a2 then .lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const box.c.c2
      let lin := sMulJetK56 (sSubJet56 (sMulJetK56 y0 phSiTwo) (sAddJet56 y1 y2)) cR1
      some (sAddJet56 (sAddJet56 main (.const c0Eff)) lin)
  | _ => none

@[inline] noncomputable def phLin3DJet3 (box : SBox56) (d3_0 s3_0 s3_1 : SI) : SJet56 :=
  match s3_0, s3_1 with
  | .zero, .zero => .const d3_0
  | _, _ =>
    let v3 := siAdd (siAdd d3_0 (siMul56 s3_0 box.c.c0)) (siMul56 s3_1 (siAdd box.c.c1 box.c.c2))
    .lin v3 ⟨if box.a.a0 then s3_0 else .zero, if box.a.a1 then s3_1 else .zero,
             if box.a.a2 then s3_1 else .zero, .zero, .zero, .zero⟩

@[inline] noncomputable def phLin3DJet4 (box : SBox56) (d4_0 s4 : SI) : SJet56 :=
  match s4 with
  | .zero => .const d4_0
  | _ =>
    let v4 := siAdd d4_0 (siMul56 s4 (siAdd box.c.c0 box.c.c2))
    .lin v4 ⟨if box.a.a0 then s4 else .zero, .zero, if box.a.a2 then s4 else .zero, .zero, .zero, .zero⟩

@[inline] noncomputable def phLin3DJet5 (box : SBox56) (d5_0 s5 : SI) : SJet56 :=
  match s5 with
  | .zero => .const d5_0
  | _ =>
    let v5 := siAdd d5_0 (siMul56 s5 (siAdd box.c.c0 box.c.c1))
    .lin v5 ⟨if box.a.a0 then s5 else .zero, if box.a.a1 then s5 else .zero, .zero, .zero, .zero, .zero⟩

/-- Spec 3D `SJet56` `taum(y0, y1, y2, d3, d4, d5) + c0 + cy0*y0 + cy1*y1 + cy2*y2 + c3*d3`. -/
noncomputable def evalPhLin3DDirect56Spec
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0Eff cy0 cy1 cy2 c3 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    let t0 := tags % 4
    let t1 := (tags / 4) % 4
    let t2 := (tags / 16) % 4
    let y0 : SJet56 := if box.a.a0 then .lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const box.c.c0
    let y1 : SJet56 := if box.a.a1 then .lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const box.c.c1
    let y2 : SJet56 := if box.a.a2 then .lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const box.c.c2
    let d3 : SJet56 := phLin3DJet3 box d3_0 s3_0 s3_1
    let d4 : SJet56 := phLin3DJet4 box d4_0 s4
    let d5 : SJet56 := phLin3DJet5 box d5_0 s5
    let x0 := sSqrJet56 box y0; let x1 := sSqrJet56 box y1; let x2 := sSqrJet56 box y2
    let x3 := sSqrJet56 box d3; let x4 := sSqrJet56 box d4; let x5 := sSqrJet56 box d5
    let delta := (evalPhDeltaDirect56 box x0 x1 x2 x3 x4 x5).1
    match sSqrtJet56 box s0 s1 s2 s3 delta with
    | none => none
    | some sqrtD =>
      let S := sAddJet56 (sAddJet56 (sAddJet56 x0 x1) x2) (sAddJet56 (sAddJet56 x3 x4) x5)
      let twoSqrtD := sMulJetK56 sqrtD phSiTwo
      match evalPhDihDirect56 box t0 S (phMulAff0 box box.c.c0 (if box.a.a0 then siOne56 else .zero) twoSqrtD) x0 x1 x2 x3 x4 x5 with
      | none => none
      | some dih0 =>
        match evalPhDihDirect56 box t1 S (phMulAff1 box box.c.c1 (if box.a.a1 then siOne56 else .zero) twoSqrtD) x1 x2 x0 x4 x5 x3 with
        | none => none
        | some dih1 =>
          match evalPhDihDirect56 box t2 S (phMulAff2 box box.c.c2 (if box.a.a2 then siOne56 else .zero) twoSqrtD) x2 x0 x1 x5 x3 x4 with
          | none => none
          | some dih2 =>
            let r0 := siAdd siOne56 (siMul56 (siSub box.c.c0 phSiTwo) phSiRhoSlope)
            let r1 := siAdd siOne56 (siMul56 (siSub box.c.c1 phSiTwo) phSiRhoSlope)
            let r2 := siAdd siOne56 (siMul56 (siSub box.c.c2 phSiTwo) phSiRhoSlope)
            let sr0 := if box.a.a0 then phSiRhoSlope else .zero
            let sr1 := if box.a.a1 then phSiRhoSlope else .zero
            let sr2 := if box.a.a2 then phSiRhoSlope else .zero
            let sumRD := sAddJet56 (sAddJet56 (phMulAff0 box r0 sr0 dih0) (phMulAff1 box r1 sr1 dih1))
                                   (phMulAff2 box r2 sr2 dih2)
            let acc := sAddJet56 sumRD (.const c0Eff)
            let acc := phOptAddLin acc y0 cy0
            let acc := phOptAddLin acc y1 cy1
            let acc := phOptAddLin acc y2 cy2
            let acc := phOptAddLin acc d3 c3
            some acc
  | _ => none

/-- Spec O(1) `SJet56` linear guard `c0 + c1*y0 + ... + c6*y5`. -/
noncomputable def evalPhLinearDirect56Spec (c0 c1 c2 c3 c4 c5 c6 : SI)
    (box : SBox56) (_tags : Nat) (_sqrts : List QR) : Option SJet56 :=
  let v := siAdd
    (siAdd (siAdd c0 (siMul56 c1 box.c.c0))
           (siAdd (siMul56 c2 box.c.c1) (siMul56 c3 box.c.c2)))
    (siAdd (siAdd (siMul56 c4 box.c.c3) (siMul56 c5 box.c.c4))
           (siMul56 c6 box.c.c5))
  let g : SVec6 :=
    ⟨if box.a.a0 then c1 else .zero,
     if box.a.a1 then c2 else .zero,
     if box.a.a2 then c3 else .zero,
     if box.a.a3 then c4 else .zero,
     if box.a.a4 then c5 else .zero,
     if box.a.a5 then c6 else .zero⟩
  some (.lin v g)

/-- Direct `SJet56` Euler-factored `taum + c0 + sum_i cy_i * y_i` (kernel twin). -/
noncomputable def evalPhEulerDirect56 (c0Eff cy0 cy1 cy2 cy3 cy4 cy5 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    match evalPhTetraGeom56K box tags s0 s1 s2 s3 with
    | none => none
    | some (sol, dih0, dih1, dih2) =>
      let s0' := Bool.casesOn box.a.a0 .zero phSiRhoSlope
      let s1' := Bool.casesOn box.a.a1 .zero phSiRhoSlope
      let s2' := Bool.casesOn box.a.a2 .zero phSiRhoSlope
      let v0 := siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope
      let v1 := siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope
      let v2 := siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope
      let main := sAddJet56K sol
                    (sAddJet56K (sAddJet56K (phMulAff0K box v0 s0' dih0) (phMulAff1K box v1 s1' dih1))
                                (phMulAff2K box v2 s2' dih2))
      let acc := sAddJet56K main (.const c0Eff)
      let y0 : SJet56 := Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩)
      let y1 : SJet56 := Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩)
      let y2 : SJet56 := Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)
      let y3 : SJet56 := Bool.casesOn box.a.a3 (.const box.c.c3) (.lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩)
      let y4 : SJet56 := Bool.casesOn box.a.a4 (.const box.c.c4) (.lin box.c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩)
      let y5 : SJet56 := Bool.casesOn box.a.a5 (.const box.c.c5) (.lin box.c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩)
      let acc := phOptAddLinK acc y0 cy0
      let acc := phOptAddLinK acc y1 cy1
      let acc := phOptAddLinK acc y2 cy2
      let acc := phOptAddLinK acc y3 cy3
      let acc := phOptAddLinK acc y4 cy4
      let acc := phOptAddLinK acc y5 cy5
      some acc
  | _ => none

/-- Direct `SJet56` Lagrange-factored evaluator (kernel twin). -/
noncomputable def evalPhLagrangeDirect56 (cHalfSub cTwoDih cR1 c0Eff : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    match evalPhTetraGeom56K box tags s0 s1 s2 s3 with
    | none => none
    | some (sol, dih0, dih1, dih2) =>
      let s0' := Bool.casesOn box.a.a0 .zero phSiHalfRhoSlope
      let s1' := Bool.casesOn box.a.a1 .zero phSiHalfRhoSlope
      let s2' := Bool.casesOn box.a.a2 .zero phSiHalfRhoSlope
      let v0 := siAddK (siMul56K (siSubK box.c.c0 phSiTwo) phSiHalfRhoSlope) cTwoDih
      let v1 := siMul56K (siSubK box.c.c1 phSiTwo) phSiHalfRhoSlope
      let v2 := siMul56K (siSubK box.c.c2 phSiTwo) phSiHalfRhoSlope
      let main := sAddJet56K (sMulJetK56K sol cHalfSub)
                    (sAddJet56K (sAddJet56K (phMulAff0K box v0 s0' dih0) (phMulAff1K box v1 s1' dih1))
                                (phMulAff2K box v2 s2' dih2))
      let y0 : SJet56 := Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩)
      let y1 : SJet56 := Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩)
      let y2 : SJet56 := Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)
      let lin := sMulJetK56K (sSubJet56K (sMulJetK56K y0 phSiTwo) (sAddJet56K y1 y2)) cR1
      some (sAddJet56K (sAddJet56K main (.const c0Eff)) lin)
  | _ => none

@[inline] noncomputable def phLin3DJet3K (box : SBox56) (d3_0 s3_0 s3_1 : SI) : SJet56 :=
  match s3_0, s3_1 with
  | .zero, .zero => .const d3_0
  | _, _ =>
    let v3 := siAddK (siAddK d3_0 (siMul56K s3_0 box.c.c0)) (siMul56K s3_1 (siAddK box.c.c1 box.c.c2))
    .lin v3 ⟨Bool.casesOn box.a.a0 .zero s3_0, Bool.casesOn box.a.a1 .zero s3_1,
             Bool.casesOn box.a.a2 .zero s3_1, .zero, .zero, .zero⟩

@[inline] noncomputable def phLin3DJet4K (box : SBox56) (d4_0 s4 : SI) : SJet56 :=
  match s4 with
  | .zero => .const d4_0
  | _ =>
    let v4 := siAddK d4_0 (siMul56K s4 (siAddK box.c.c0 box.c.c2))
    .lin v4 ⟨Bool.casesOn box.a.a0 .zero s4, .zero, Bool.casesOn box.a.a2 .zero s4, .zero, .zero, .zero⟩

@[inline] noncomputable def phLin3DJet5K (box : SBox56) (d5_0 s5 : SI) : SJet56 :=
  match s5 with
  | .zero => .const d5_0
  | _ =>
    let v5 := siAddK d5_0 (siMul56K s5 (siAddK box.c.c0 box.c.c1))
    .lin v5 ⟨Bool.casesOn box.a.a0 .zero s5, Bool.casesOn box.a.a1 .zero s5, .zero, .zero, .zero, .zero⟩

@[inline] noncomputable def phIsZeroK (I : SI) : Bool :=
  SI.casesOn I true (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)

@[inline] noncomputable def phMAK (acc s x : SI) : SI :=
  SI.casesOn s acc
    (fun a b => siAddK acc (siMul56K (.pos a b) x))
    (fun a b => siAddK acc (siMul56K (.neg a b) x))
    (fun a b => siAddK acc (siMul56K (.mix a b) x))

/-- Lift a 3D affine-diagonal box `(y0, y1, y2)` into an enclosing 6D `SBox56`
for `(y0, y1, y2, d3(y), d4(y), d5(y))`. -/
@[inline] noncomputable def phLin3DBox6K (box : SBox56)
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : SI) : SBox56 :=
  let c3 := siAddK (siAddK d3_0 (siMul56K s3_0 box.c.c0)) (siMul56K s3_1 (siAddK box.c.c1 box.c.c2))
  let c4 := siAddK d4_0 (siMul56K s4 (siAddK box.c.c0 box.c.c2))
  let c5 := siAddK d5_0 (siMul56K s5 (siAddK box.c.c0 box.c.c1))
  let w3 := natCeilShift56K (Nat.add (wAbsK box.w.w0 s3_0) (Nat.add (wAbsK box.w.w1 s3_1) (wAbsK box.w.w2 s3_1)))
  let w4 := natCeilShift56K (Nat.add (wAbsK box.w.w0 s4) (wAbsK box.w.w2 s4))
  let w5 := natCeilShift56K (Nat.add (wAbsK box.w.w0 s5) (wAbsK box.w.w1 s5))
  let a3 := Bool.casesOn (Nat.beq w3 Nat.zero) true false
  let a4 := Bool.casesOn (Nat.beq w4 Nat.zero) true false
  let a5 := Bool.casesOn (Nat.beq w5 Nat.zero) true false
  ⟨⟨box.c.c0, box.c.c1, box.c.c2, c3, c4, c5⟩,
   ⟨box.w.w0, box.w.w1, box.w.w2, w3, w4, w5⟩,
   ⟨box.a.a0, box.a.a1, box.a.a2, a3, a4, a5⟩⟩

/-- Pull back a 6D analytic `SJet56` along the constant-Jacobian affine map
`F(y0, y1, y2) = (y0, y1, y2, d3_0 + s3_0*y0 + s3_1*(y1+y2), d4_0 + s4*(y0+y2), d5_0 + s5*(y0+y1))`.
Emits a purely 3D jet (`r3..r5` empty when `a3..a5 = false`). -/
noncomputable def phLin3DPullbackK (a3d : SBoxA) (s3_0 s3_1 s4 s5 : SI) (J : SJet56) : SJet56 :=
  let r3Out : Option SRow3 := Bool.casesOn a3d.a3 none (some sRow3Zero)
  let r4Out : Option SRow4 := Bool.casesOn a3d.a4 none (some sRow4Zero)
  let r5Out : Option SRow5 := Bool.casesOn a3d.a5 none (some sRow5Zero)
  SJet56.casesOn J
    (fun v => .const v)
    (fun v g =>
      Bool.casesOn (phIsZeroK s3_0 && phIsZeroK s3_1 && phIsZeroK s4 && phIsZeroK s5)
        (.lin v ⟨Bool.casesOn a3d.a0 .zero (phMAK (phMAK (phMAK g.p0 s3_0 g.p3) s4 g.p4) s5 g.p5),
                 Bool.casesOn a3d.a1 .zero (phMAK (phMAK g.p1 s3_1 g.p3) s5 g.p5),
                 Bool.casesOn a3d.a2 .zero (phMAK (phMAK g.p2 s3_1 g.p3) s4 g.p4),
                 .zero, .zero, .zero⟩)
        (.lin v ⟨Bool.casesOn a3d.a0 .zero g.p0, Bool.casesOn a3d.a1 .zero g.p1,
                 Bool.casesOn a3d.a2 .zero g.p2, .zero, .zero, .zero⟩))
    (fun v g e =>
      Bool.casesOn (phIsZeroK s3_0 && phIsZeroK s3_1 && phIsZeroK s4 && phIsZeroK s5)
        (let r0 := e.r012
         let r3 : SRow3 := Option.casesOn e.r3 sRow3Zero id
         let r4 : SRow4 := Option.casesOn e.r4 sRow4Zero id
         let r5 : SRow5 := Option.casesOn e.r5 sRow5Zero id
         let gp0 := Bool.casesOn a3d.a0 .zero (phMAK (phMAK (phMAK g.p0 s3_0 g.p3) s4 g.p4) s5 g.p5)
         let gp1 := Bool.casesOn a3d.a1 .zero (phMAK (phMAK g.p1 s3_1 g.p3) s5 g.p5)
         let gp2 := Bool.casesOn a3d.a2 .zero (phMAK (phMAK g.p2 s3_1 g.p3) s4 g.p4)
         let c0 : SI × SI × SI := Bool.casesOn a3d.a0 (.zero, .zero, .zero)
           (let m00 := phMAK (phMAK (phMAK r0.e00 s3_0 r3.e30) s4 r4.e40) s5 r5.e50
            let m30 := phMAK (phMAK (phMAK r3.e30 s3_0 r3.e33) s4 r4.e43) s5 r5.e53
            let m40 := phMAK (phMAK (phMAK r4.e40 s3_0 r4.e43) s4 r4.e44) s5 r5.e54
            let m50 := phMAK (phMAK (phMAK r5.e50 s3_0 r5.e53) s4 r5.e54) s5 r5.e55
            (phMAK (phMAK (phMAK m00 s3_0 m30) s4 m40) s5 m50,
             Bool.casesOn a3d.a1 .zero
               (let m10 := phMAK (phMAK (phMAK r0.e10 s3_0 r3.e31) s4 r4.e41) s5 r5.e51
                phMAK (phMAK m10 s3_1 m30) s5 m50),
             Bool.casesOn a3d.a2 .zero
               (let m20 := phMAK (phMAK (phMAK r0.e20 s3_0 r3.e32) s4 r4.e42) s5 r5.e52
                phMAK (phMAK m20 s3_1 m30) s4 m40)))
         let c1 : SI × SI := Bool.casesOn a3d.a1 (.zero, .zero)
           (let m11 := phMAK (phMAK r0.e11 s3_1 r3.e31) s5 r5.e51
            let m31 := phMAK (phMAK r3.e31 s3_1 r3.e33) s5 r5.e53
            let m51 := phMAK (phMAK r5.e51 s3_1 r5.e53) s5 r5.e55
            (phMAK (phMAK m11 s3_1 m31) s5 m51,
             Bool.casesOn a3d.a2 .zero
               (let m21 := phMAK (phMAK r0.e21 s3_1 r3.e32) s5 r5.e52
                let m41 := phMAK (phMAK r4.e41 s3_1 r4.e43) s5 r5.e54
                phMAK (phMAK m21 s3_1 m31) s4 m41)))
         let e22 := Bool.casesOn a3d.a2 .zero
           (let m22 := phMAK (phMAK r0.e22 s3_1 r3.e32) s4 r4.e42
            let m32 := phMAK (phMAK r3.e32 s3_1 r3.e33) s4 r4.e43
            let m42 := phMAK (phMAK r4.e42 s3_1 r4.e43) s4 r4.e44
            phMAK (phMAK m22 s3_1 m32) s4 m42)
         .full v ⟨gp0, gp1, gp2, .zero, .zero, .zero⟩
           ⟨⟨c0.1, c0.2.1, c1.1, c0.2.2, c1.2, e22⟩, r3Out, r4Out, r5Out⟩)
        (.full v ⟨Bool.casesOn a3d.a0 .zero g.p0, Bool.casesOn a3d.a1 .zero g.p1,
                  Bool.casesOn a3d.a2 .zero g.p2, .zero, .zero, .zero⟩
          ⟨e.r012, r3Out, r4Out, r5Out⟩))

/-- Exact 3D `SJet56` `taum` evaluator (preserves cross-slope cancellations for `≥ 2` slopes). -/
noncomputable def evalPhLin3DExact56
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0Eff cy0 cy1 cy2 c3 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    let t0 := tags % 4
    let t1 := (tags / 4) % 4
    let t2 := (tags / 16) % 4
    let y0 : SJet56 := Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩)
    let y1 : SJet56 := Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩)
    let y2 : SJet56 := Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)
    let d3 : SJet56 := phLin3DJet3K box d3_0 s3_0 s3_1
    let d4 : SJet56 := phLin3DJet4K box d4_0 s4
    let d5 : SJet56 := phLin3DJet5K box d5_0 s5
    let x0 := sSqrJet56K box y0; let x1 := sSqrJet56K box y1; let x2 := sSqrJet56K box y2
    let x3 := sSqrJet56K box d3; let x4 := sSqrJet56K box d4; let x5 := sSqrJet56K box d5
    let delta := (evalPhDeltaDirect56K box x0 x1 x2 x3 x4 x5).1
    match sSqrtJet56K box s0 s1 s2 s3 delta with
    | none => none
    | some sqrtD =>
      let S := sAddJet56K (sAddJet56K (sAddJet56K x0 x1) x2) (sAddJet56K (sAddJet56K x3 x4) x5)
      let twoSqrtD := sMulJetK56K sqrtD phSiTwo
      match evalPhDihDirect56K box t0 S (phMulAff0K box box.c.c0 (Bool.casesOn box.a.a0 .zero siOne56) twoSqrtD) x0 x1 x2 x3 x4 x5 with
      | none => none
      | some dih0 =>
        match evalPhDihDirect56K box t1 S (phMulAff1K box box.c.c1 (Bool.casesOn box.a.a1 .zero siOne56) twoSqrtD) x1 x2 x0 x4 x5 x3 with
        | none => none
        | some dih1 =>
          match evalPhDihDirect56K box t2 S (phMulAff2K box box.c.c2 (Bool.casesOn box.a.a2 .zero siOne56) twoSqrtD) x2 x0 x1 x5 x3 x4 with
          | none => none
          | some dih2 =>
            let r0 := siAddK siOne56 (siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope)
            let r1 := siAddK siOne56 (siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope)
            let r2 := siAddK siOne56 (siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope)
            let sr0 := Bool.casesOn box.a.a0 .zero phSiRhoSlope
            let sr1 := Bool.casesOn box.a.a1 .zero phSiRhoSlope
            let sr2 := Bool.casesOn box.a.a2 .zero phSiRhoSlope
            let sumRD := sAddJet56K (sAddJet56K (phMulAff0K box r0 sr0 dih0) (phMulAff1K box r1 sr1 dih1))
                                    (phMulAff2K box r2 sr2 dih2)
            let acc := sAddJet56K sumRD (.const c0Eff)
            let acc := phOptAddLinK acc y0 cy0
            let acc := phOptAddLinK acc y1 cy1
            let acc := phOptAddLinK acc y2 cy2
            let acc := phOptAddLinK acc d3 c3
            some acc
  | _ => none

/-- Direct 3D `SJet56` `taum` evaluator: uses closed-form `AnalyticTetra56` + `J^T H6 J` pullback
when `s3_0 = s4 = s5 = 0` (exact correlation), and falls back to `evalPhLin3DExact56` otherwise. -/
noncomputable def evalPhLin3DDirect56
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0Eff cy0 cy1 cy2 c3 : SI)
    (box : SBox56) (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  Bool.casesOn (phIsZeroK s3_0 && phIsZeroK s4 && phIsZeroK s5)
    (evalPhLin3DExact56 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0Eff cy0 cy1 cy2 c3 box tags sqrts)
    (match sqrts with
     | [s0, s1, s2, s3] =>
       let t0 := tags % 4
       let t1 := (tags / 4) % 4
       let t2 := (tags / 16) % 4
       let box6 := phLin3DBox6K box d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
       let pre := mkTetraPre56 box6
       let delta := phLin3DPullbackK box.a s3_0 s3_1 s4 s5 pre.delta
       Option.casesOn (sSqrtJet56K box s0 s1 s2 s3 delta) none (fun sqrtD =>
         let twoSqrtD := sMulJetK56K sqrtD phSiTwo
         let d4_0 := phLin3DPullbackK box.a s3_0 s3_1 s4 s5 (mkD4Jet0 box6.a pre)
         Option.casesOn (evalDihAnalytic56 box phSiPi2 phSiPi4 phSiThreePi4 t0 d4_0
             (tetraMulAff0K box box.c.c0 (Bool.casesOn box.a.a0 .zero siOne56) twoSqrtD)) none (fun dih0 =>
           let d4_1 := phLin3DPullbackK box.a s3_0 s3_1 s4 s5 (mkD4Jet1 box6.a pre)
           Option.casesOn (evalDihAnalytic56 box phSiPi2 phSiPi4 phSiThreePi4 t1 d4_1
               (tetraMulAff1K box box.c.c1 (Bool.casesOn box.a.a1 .zero siOne56) twoSqrtD)) none (fun dih1 =>
             let d4_2 := phLin3DPullbackK box.a s3_0 s3_1 s4 s5 (mkD4Jet2 box6.a pre)
             Option.casesOn (evalDihAnalytic56 box phSiPi2 phSiPi4 phSiThreePi4 t2 d4_2
                 (tetraMulAff2K box box.c.c2 (Bool.casesOn box.a.a2 .zero siOne56) twoSqrtD)) none (fun dih2 =>
               let r0 := siAddK siOne56 (siMul56K (siSubK box.c.c0 phSiTwo) phSiRhoSlope)
               let r1 := siAddK siOne56 (siMul56K (siSubK box.c.c1 phSiTwo) phSiRhoSlope)
               let r2 := siAddK siOne56 (siMul56K (siSubK box.c.c2 phSiTwo) phSiRhoSlope)
               let sr0 := Bool.casesOn box.a.a0 .zero phSiRhoSlope
               let sr1 := Bool.casesOn box.a.a1 .zero phSiRhoSlope
               let sr2 := Bool.casesOn box.a.a2 .zero phSiRhoSlope
               let sumRD := sAddJet56K (sAddJet56K (tetraMulAff0K box r0 sr0 dih0) (tetraMulAff1K box r1 sr1 dih1))
                                       (tetraMulAff2K box r2 sr2 dih2)
               let y0 : SJet56 := Bool.casesOn box.a.a0 (.const box.c.c0) (.lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩)
               let y1 : SJet56 := Bool.casesOn box.a.a1 (.const box.c.c1) (.lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩)
               let y2 : SJet56 := Bool.casesOn box.a.a2 (.const box.c.c2) (.lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩)
               let acc := sAddJet56K sumRD (.const c0Eff)
               let acc := phOptAddLinK acc y0 cy0
               let acc := phOptAddLinK acc y1 cy1
               let acc := phOptAddLinK acc y2 cy2
               let acc := phOptAddLinK acc (phLin3DJet3K box d3_0 s3_0 s3_1) c3
               some acc))))
     | _ => none)

/-- Direct O(1) `SJet56` linear guard (kernel twin). -/
noncomputable def evalPhLinearDirect56 (c0 c1 c2 c3 c4 c5 c6 : SI)
    (box : SBox56) (_tags : Nat) (_sqrts : List QR) : Option SJet56 :=
  let v := siAddK
    (siAddK (siAddK c0 (siMul56K c1 box.c.c0))
            (siAddK (siMul56K c2 box.c.c1) (siMul56K c3 box.c.c2)))
    (siAddK (siAddK (siMul56K c4 box.c.c3) (siMul56K c5 box.c.c4))
            (siMul56K c6 box.c.c5))
  let g : SVec6 :=
    ⟨Bool.casesOn box.a.a0 .zero c1,
     Bool.casesOn box.a.a1 .zero c2,
     Bool.casesOn box.a.a2 .zero c3,
     Bool.casesOn box.a.a3 .zero c4,
     Bool.casesOn box.a.a4 .zero c5,
     Bool.casesOn box.a.a5 .zero c6⟩
  some (.lin v g)

/-! ### Concrete Pre-Packed Direct Adapters for All `PentHexDirect` Transcendental Families -/

-- 1A pre-packed `c0Eff` constants
noncomputable def c0EffPh1AEar     : SI := siSub (siPackQR56 (mkQ (-103) 1000))  phSiSol0
noncomputable def c0EffPh1AEarDiag : SI := siSub (siPackQR56 (mkQ (-1135) 10000)) phSiSol0
noncomputable def c0EffPh1AMid     : SI := siSub (siPackQR56 (mkQ (-2759) 10000)) phSiSol0
noncomputable def c0EffPh1AMidDiag : SI := siSub (siPackQR56 (mkQ (-43) 100))   phSiSol0
noncomputable def c0EffPh1AMidPro  : SI := siSub (siPackQR56 (mkQ (-44) 100))   phSiSol0

noncomputable def evPh1AEar     : SBox56 → Nat → List QR → Option SJet56 := evalPhEulerDirect56 c0EffPh1AEar     .zero .zero .zero .zero .zero .zero
noncomputable def evPh1AEarDiag : SBox56 → Nat → List QR → Option SJet56 := evalPhEulerDirect56 c0EffPh1AEarDiag .zero .zero .zero .zero .zero .zero
noncomputable def evPh1AMid     : SBox56 → Nat → List QR → Option SJet56 := evalPhEulerDirect56 c0EffPh1AMid     .zero .zero .zero .zero .zero .zero
noncomputable def evPh1AMidDiag : SBox56 → Nat → List QR → Option SJet56 := evalPhEulerDirect56 c0EffPh1AMidDiag .zero .zero .zero .zero .zero .zero
noncomputable def evPh1AMidPro  : SBox56 → Nat → List QR → Option SJet56 := evalPhEulerDirect56 c0EffPh1AMidPro  .zero .zero .zero .zero .zero .zero

-- 1B Lagrange pre-packed constants (`cDih = 11/80, r1 = -2/25`)
noncomputable def cHalfSubPhLag : SI := siPackQR56 (mkQ 29 80)
noncomputable def cTwoDihPhLag  : SI := siPackQR56 (mkQ 11 40)
noncomputable def cR1PhLag      : SI := siPackQR56 (mkQ (-2) 25)
noncomputable def cLagBasePh    : SI :=
  siSub (siSub .zero (siMul56 phSiSol0 (siPackQR56 (mkQ 1 2))))
        (siMul56 phSiPi (siPackQR56 (mkQ 11 80)))
noncomputable def c0EffPh1BQStd     : SI := siAdd cLagBasePh (siPackQR56 (mkQ (-105) 1000))
noncomputable def c0EffPh1BQCut     : SI := siAdd cLagBasePh (siPackQR56 (mkQ (-1285) 10000))
noncomputable def c0EffPh1BQCutDiag : SI := siAdd cLagBasePh (siPackQR56 (mkQ (-1465) 10000))
noncomputable def c0EffPh1BQProCut  : SI := siAdd cLagBasePh (siPackQR56 (mkQ (-152) 1000))

noncomputable def evPh1BQStd     : SBox56 → Nat → List QR → Option SJet56 := evalPhLagrangeDirect56 cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQStd
noncomputable def evPh1BQCut     : SBox56 → Nat → List QR → Option SJet56 := evalPhLagrangeDirect56 cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut
noncomputable def evPh1BQCutDiag : SBox56 → Nat → List QR → Option SJet56 := evalPhLagrangeDirect56 cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCutDiag
noncomputable def evPh1BQProCut  : SBox56 → Nat → List QR → Option SJet56 := evalPhLagrangeDirect56 cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQProCut

-- Generic QR-parameterized direct adapters (`5T1_Mid`, `5T1_Ear`, `6T1_Ear`, `6T1_Mid`, linear guards)
noncomputable def evPhEulerMid5 (c0 : QR) (cy : Fin 6 → QR) : SBox56 → Nat → List QR → Option SJet56 :=
  evalPhEulerDirect56 (siSubK (siPackQR56K c0) phSiSol0)
    (siPackQR56K (cy 0)) (siPackQR56K (cy 1)) (siPackQR56K (cy 2))
    (siPackQR56K (cy 3)) (siPackQR56K (cy 4)) (siPackQR56K (cy 5))

noncomputable def evPhEarLin3 (d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 : QR) :
    SBox56 → Nat → List QR → Option SJet56 :=
  evalPhLin3DDirect56
    (siPackQR56K d3_0) (siPackQR56K s3_0) (siPackQR56K s3_1)
    phSiTwo .zero phSiTwo .zero
    (siSubK (siPackQR56K c0) phSiPiPlusSol0)
    (siPackQR56K cy0) (siPackQR56K cy1) (siPackQR56K cy2) (siPackQR56K c3)

noncomputable def evPhLinear (c0 c1 c2 c3 c4 c5 c6 : QR) :
    SBox56 → Nat → List QR → Option SJet56 :=
  evalPhLinearDirect56
    (siPackQR56K c0) (siPackQR56K c1) (siPackQR56K c2) (siPackQR56K c3)
    (siPackQR56K c4) (siPackQR56K c5) (siPackQR56K c6)

noncomputable def bk6SpecSI (b : Nat) : SI × SI :=
  let (_, d0, sl) := bk6Spec b
  (siPackQR56K d0, siPackQR56K sl)

noncomputable def evPh6T1Mid (b0 b1 b2 : Nat) (cGoal : QR) :
    SBox56 → Nat → List QR → Option SJet56 :=
  let (d3_0, s3_1) := bk6SpecSI b0
  let (d4_0, s4)   := bk6SpecSI b1
  let (d5_0, s5)   := bk6SpecSI b2
  evalPhLin3DDirect56 d3_0 .zero s3_1 d4_0 s4 d5_0 s5
    (siSubK (siPackQR56K cGoal) phSiPiPlusSol0) .zero .zero .zero .zero

/-! ### Direct Multi-Evaluator Tree Checker (`checkPhTreeDirect`) -/

noncomputable def checkPhLeafDirect (evs : List (SBox56 → Nat → List QR → Option SJet56))
    (cur : CBox6) (idx : Nat) : LpTreeL2Plus → Bool
  | .k2t tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev =>
             let box := mkSBox56 cur
             match ev box tags sqrts with
             | some root => sSlackOk56 box root
             | none => false
         | none => false)
  | .quad tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev =>
             let box := mkSBox56 cur
             match ev box tags sqrts with
             | some root => sCheckQuadCert56 box root
             | none => false
         | none => false)
  | .dualChol tags sqrts lam =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (match evs[idx]? with
         | some ev =>
             let box := mkSBox56 cur
             match ev box tags sqrts with
             | some root => sCheckDualChol56 box root lam
             | none => false
         | none => false)
  | _ => false

noncomputable def checkPhMonoStepDirect (ev : SBox56 → Nat → List QR → Option SJet56)
    (cur : CBox6) (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur
     match ev box tags sqrts with
     | some root => sCheckMonoDir56 box root dim toHi
     | none => false)

noncomputable def checkPhConcaveStepDirect (ev : SBox56 → Nat → List QR → Option SJet56)
    (cur : CBox6) (dim : Fin 6) (tags : Nat) (sqrts : List QR) : Bool :=
  Bool.casesOn (boxValidB cur.lo cur.hi) false
    (let box := mkSBox56 cur
     match ev box tags sqrts with
     | some root => sCheckConcave56K box root dim
     | none => false)

noncomputable def checkPhTreeDirect (evs : List (SBox56 → Nat → List QR → Option SJet56))
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → LpTreeL2Plus → Bool
  | cur, .k2t t s => checkPhLeafDirect evs cur 0 (.k2t t s)
  | cur, .quad t s => checkPhLeafDirect evs cur 0 (.quad t s)
  | cur, .dualChol t s l => checkPhLeafDirect evs cur 0 (.dualChol t s l)
  | cur, .disj idx leaf => checkPhLeafDirect evs cur idx leaf
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkPhTreeDirect evs symPairs (boxSplitLeft cur dim cut) l &&
      checkPhTreeDirect evs symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      match evs with
      | [ev] =>
          if checkPhMonoStepDirect ev cur dim toHi tags sqrts then
            let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
            checkPhTreeDirect [ev] nsp (boxPinFace cur dim toHi) child
          else false
      | _ => false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match evs with
      | [ev] =>
          if checkPhConcaveStepDirect ev cur dim tags sqrts then
            let nspLo := symPairs.filter (fun p => p.2 != dim)
            let nspHi := symPairs.filter (fun p => p.1 != dim)
            checkPhTreeDirect [ev] nspLo (boxPinFace cur dim false) loChild &&
            checkPhTreeDirect [ev] nspHi (boxPinFace cur dim true) hiChild
          else false
      | _ => false
  | cur, .symPrune a b => memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | _, _ => false

theorem checkPhTreeDirect_bisect_eq
    {evs : List (SBox56 → Nat → List QR → Option SJet56)}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkPhTreeDirect evs symPairs bL l = true)
    (hr : checkPhTreeDirect evs symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTreeDirect evs symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkPhTreeDirect, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkPhTreeDirect_monoPin_eq
    {ev : SBox56 → Nat → List QR → Option SJet56}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool}
    {tags : Nat} {sqrts : List QR} {child : LpTreeL2Plus}
    (bC : CBox6)
    (hstep : checkPhMonoStepDirect ev cur dim toHi tags sqrts = true)
    (hch : checkPhTreeDirect [ev]
      (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTreeDirect [ev] symPairs cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC
  unfold checkPhTreeDirect; dsimp only
  simp only [hstep, ↓reduceIte]
  exact hch

theorem checkPhTreeDirect_concaveSplit_eq
    {ev : SBox56 → Nat → List QR → Option SJet56}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6}
    {tags : Nat} {sqrts : List QR} {loChild hiChild : LpTreeL2Plus}
    (bLo bHi : CBox6)
    (hstep : checkPhConcaveStepDirect ev cur dim tags sqrts = true)
    (hlo : checkPhTreeDirect [ev] (symPairs.filter (fun p => p.2 != dim)) bLo loChild = true)
    (hhi : checkPhTreeDirect [ev] (symPairs.filter (fun p => p.1 != dim)) bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkPhTreeDirect [ev] symPairs cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi
  unfold checkPhTreeDirect; dsimp only
  simp only [hstep, ↓reduceIte, Bool.and_eq_true]
  exact ⟨hlo, hhi⟩

end Kepler.Text.Local.PentHexDirect
