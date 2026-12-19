#!/usr/bin/env python3
"""Generate lean/Kepler/Nli/Certs/LpCompact/Fermat5DCore.lean (zero Mathlib)."""
import re
from pathlib import Path

W = Path(__file__).resolve().parent.parent.parent
core = (W / "lean/Kepler/Nli/Engines/FermatPoly/Core.lean").read_text(encoding="utf-8")

def parse_z6(nm):
    s = re.search(rf"noncomputable def {nm} : ZP6 := (.+)$", core, re.M).group(1)
    return eval(s.replace("(", "").replace(")", ""))

zC1, zC2, zC3, zQ0, zQ1 = [parse_z6(nm) for nm in ("zC1", "zC2", "zC3", "zQ0", "zQ1")]

def eval_axis5_scaled(p, num, den, max_d, lvl=0):
    if lvl == 5:
        acc = 0
        for k, v in enumerate(p):
            acc += v * (num ** k) * (1 if den == 1 else den ** (max_d - k))
        return acc
    return [eval_axis5_scaled(sub, num, den, max_d, lvl + 1) for sub in p]

def lean_z5(p):
    if isinstance(p, int):
        return f"({p} : Int)" if p < 0 else str(p)
    return "[" + ", ".join(lean_z5(x) for x in p) + "]"

def mvt_int(p, X=7, x5hi=9):
    def rec(node, lvl, acc):
        if lvl == 5:
            return acc * sum(abs(node[k]) * k * (x5hi ** (k - 1)) for k in range(1, len(node)))
        return sum(rec(sub, lvl + 1, acc * (X ** j)) for j, sub in enumerate(node))
    return rec(p, 0, 1)

def defs_block(suffix, num, den, degs):
    lines = []
    for nm, p, d in zip(("C1", "C2", "C3", "Q0", "Q1"), (zC1, zC2, zC3, zQ0, zQ1), degs):
        q = eval_axis5_scaled(p, num, den, d)
        lines.append(f"noncomputable def z{nm}_{suffix} : ZP5 := {lean_z5(q)}")
    for nm, d in zip(("C1", "C2", "C3", "Q0", "Q1"), degs):
        lines.append(f"theorem z{nm}_{suffix}_eq : evalAxis5Z {num} {den} {d} z{nm} = z{nm}_{suffix} := by decide +kernel")
    return "\n".join(lines)

mvt_consts = {nm: mvt_int(p, 7, 9) for nm, p in zip(("C1", "C2", "C3", "Q0", "Q1"), (zC1, zC2, zC3, zQ0, zQ1))}

out = f"""/-
Kepler.Nli.LpCompact.Fermat5DCore — Zero-Mathlib 5D Specialized `uy2` Engine (`ZP5`/`S5`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.FermatPoly.Core`.
Specializes `zC1..zQ1` at `x_5 = 8` (mode 0, `y4 ≈ √8` with exact MVT bound),
`x_5 = 9` (mode 1, `y4 = 3` exact), and `x_5 = 3969/625` (mode 2, `y4 = 2.52` exact scaled by `625^4`).
100% `List.rec`, `Bool.casesOn`, `SN.casesOn`, `Nat.shiftRight` (no compiled `match` in hot paths).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.FermatPoly.Core

@[expose] public section

namespace Kepler.Nli.LpCompact.Fermat5D

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.FermatPoly

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. Exact `ZP5` Slices at `x_5 = 8`, `x_5 = 9`, `x_5 = 3969/625` -/

noncomputable def evalAxis5Z1 (num den : Int) (maxD : Nat) (p : ZP1) : Int :=
  (p.foldl (fun (acc : Int × Nat) k =>
    (acc.1 + k * (num ^ acc.2) * (if den == 1 then 1 else den ^ (maxD - acc.2)), acc.2 + 1)) (0, 0)).1

noncomputable def evalAxis5Z2 (num den : Int) (maxD : Nat) : ZP2 → ZP1 := List.map (evalAxis5Z1 num den maxD)
noncomputable def evalAxis5Z3 (num den : Int) (maxD : Nat) : ZP3 → ZP2 := List.map (evalAxis5Z2 num den maxD)
noncomputable def evalAxis5Z4 (num den : Int) (maxD : Nat) : ZP4 → ZP3 := List.map (evalAxis5Z3 num den maxD)
noncomputable def evalAxis5Z5 (num den : Int) (maxD : Nat) : ZP5 → ZP4 := List.map (evalAxis5Z4 num den maxD)
noncomputable def evalAxis5Z (num den : Int) (maxD : Nat) : ZP6 → ZP5 := List.map (evalAxis5Z5 num den maxD)

{defs_block("8", 8, 1, (0, 0, 0, 0, 0))}

{defs_block("9", 9, 1, (0, 0, 0, 0, 0))}

{defs_block("252", 3969, 625, (2, 3, 3, 2, 4))}

/-! ### Exact MVT Derivative Bounds for `x_0..x_4 ≤ 7, x_5 ≤ 9` (`mode = 0`, `y4 ≈ √8`) -/

noncomputable def mvtZ1 (x5hi : Nat) (p : ZP1) : Nat :=
  (p.foldl (fun (acc : Nat × Nat) k =>
    (acc.1 + (if acc.2 == 0 then 0 else k.natAbs * acc.2 * (x5hi ^ (acc.2 - 1))), acc.2 + 1)) (0, 0)).1

noncomputable def mvtZPow {{α}} (f : α → Nat) (X : Nat) : List α → Nat
  | [] => 0
  | a :: xs => f a + X * mvtZPow f X xs

noncomputable def mvtZ6 (X x5hi : Nat) : ZP6 → Nat :=
  mvtZPow (mvtZPow (mvtZPow (mvtZPow (mvtZPow (mvtZ1 x5hi) X) X) X) X) X

noncomputable def mvtC1_79 : Nat := {mvt_consts["C1"]}
noncomputable def mvtC2_79 : Nat := {mvt_consts["C2"]}
noncomputable def mvtC3_79 : Nat := {mvt_consts["C3"]}
noncomputable def mvtQ0_79 : Nat := {mvt_consts["Q0"]}
noncomputable def mvtQ1_79 : Nat := {mvt_consts["Q1"]}

theorem mvtC1_79_eq : mvtZ6 7 9 zC1 = mvtC1_79 := by decide +kernel
theorem mvtC2_79_eq : mvtZ6 7 9 zC2 = mvtC2_79 := by decide +kernel
theorem mvtC3_79_eq : mvtZ6 7 9 zC3 = mvtC3_79 := by decide +kernel
theorem mvtQ0_79_eq : mvtZ6 7 9 zQ0 = mvtQ0_79 := by decide +kernel
theorem mvtQ1_79_eq : mvtZ6 7 9 zQ1 = mvtQ1_79 := by decide +kernel

/-! ## 2. Pure-Kernel `S5` Operators (`List.rec`, zero compiled `match`) -/

noncomputable def addSh2_5AuxK (xs ys : S4) : S4 :=
  List.rec (List.rec [] (fun p3 _ ih => ([] :: p3) :: ih))
    (fun x xs ih ys => List.rec (x :: xs) (fun y ys _ => addS3K x ([] :: y) :: ih ys) ys) xs ys

noncomputable def addSh2_5K (xs ys : S5) : S5 :=
  List.rec (List.rec [] (fun p4 _ ih => (List.rec [] (fun p3 _ ih3 => ([] :: p3) :: ih3) p4) :: ih))
    (fun x xs ih ys => List.rec (x :: xs) (fun y ys _ => addSh2_5AuxK x y :: ih ys) ys) xs ys

@[inline] noncomputable def mulLinZS0_5K (a b : SN) (p : ZP5) : S5 := addS5K (scZS5K a p) ([] :: scZS5K b p)
@[inline] noncomputable def mulLinZS1_5K (a b : SN) (p : ZP5) : S5 := addSh2AuxK (scZS5K a p) (scZS5K b p)
@[inline] noncomputable def mulLinZS2_5K (a b : SN) (p : ZP5) : S5 := addSh2_5K (scZS5K a p) (scZS5K b p)

/-- Fused multiply of `S5` by `(a + b * x_3) / 2^48` (`x_3` is level 2 = `S2`). -/
noncomputable def mulLinS2StepK (a b : Nat) (prev : S1) (xs : S2) : S2 :=
  List.rec (fun p => [mapSc1K b p]) (fun r _ ih p => addSc1K b (mapSc1K a r) p :: ih r) xs prev

noncomputable def mulLinS2AuxK (a b : Nat) (xs : S2) : S2 :=
  List.casesOn xs [] (fun r rs => mapSc1K a r :: mulLinS2StepK a b r rs)

noncomputable def mulLinS2_3K (a b : Nat) : S3 → S3 := List.rec [] (fun p _ ih => mulLinS2AuxK a b p :: ih)
noncomputable def mulLinS2_4K (a b : Nat) : S4 → S4 := List.rec [] (fun p _ ih => mulLinS2_3K a b p :: ih)
noncomputable def mulLinS2_5K (a b : Nat) : S5 → S5 := List.rec [] (fun p _ ih => mulLinS2_4K a b p :: ih)

/-- Shift `x4, x3, x2, x1, x0` in `S5` inner-to-outer with exact `w4 == 0` collapse. -/
@[inline] noncomputable def shift5DK (c0 c1 c2 c3 c4 w4 : Nat) (p : S5) : S5 :=
  let p1 := Bool.casesOn (Nat.beq w4 0) (mapSh1Only_5K c4 p) (mapEval1_5K c4 p)
  sh5TK c0 (mapSh2Only_5K c1 c2 c3 p1)

/-! ## 3. On-the-Fly `w`-Scaled Order-0 & Gershgorin `QuadCert` on `S5` -/

@[inline] noncomputable def getCoefS5K (p : S5) (i0 i1 i2 i3 i4 : Nat) : SN :=
  getSLK sn0 i4 (getSLK [] i3 (getSLK [] i2 (getSLK [] i1 (getSLK [] i0 p))))

noncomputable def checkBound0S5K (epsErr w0 w1 w2 w3 w4 : Nat) (p : S5) : Bool :=
  SN.casesOn (getCoefS5K p 0 0 0 0 0)
    (fun a0 => Nat.blt (Nat.add (sumW5K 1 w0 w1 w2 w3 w4 p 0 true true pS48N 0) epsErr) a0)
    (fun _ => false)

noncomputable def getW5 (w0 w1 w2 w3 w4 : Nat) (i : Fin 5) : Nat :=
  match i.val with | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | _ => w4

noncomputable def getGS5K (p : S5) (i : Fin 5) : SN :=
  match i.val with
  | 0 => getCoefS5K p 1 0 0 0 0
  | 1 => getCoefS5K p 0 1 0 0 0
  | 2 => getCoefS5K p 0 0 1 0 0
  | 3 => getCoefS5K p 0 0 0 1 0
  | _ => getCoefS5K p 0 0 0 0 1

noncomputable def getQDiagS5K (p : S5) (i : Fin 5) : SN :=
  match i.val with
  | 0 => getCoefS5K p 2 0 0 0 0
  | 1 => getCoefS5K p 0 2 0 0 0
  | 2 => getCoefS5K p 0 0 2 0 0
  | 3 => getCoefS5K p 0 0 0 2 0
  | _ => getCoefS5K p 0 0 0 0 2

noncomputable def getHOffS5K (p : S5) (i j : Fin 5) : SN :=
  let e (k : Nat) : Nat := (if i.val == k then 1 else 0) + (if j.val == k then 1 else 0)
  getCoefS5K p (e 0) (e 1) (e 2) (e 3) (e 4)

noncomputable def quadCostCoordS5K (w0 w1 w2 w3 w4 : Nat) (p : S5) (i : Fin 5) : Int :=
  let wi := getW5 w0 w1 w2 w3 w4 i
  let gi : Int := (mulCeil48K (snAbsK (getGS5K p i)) wi : Int)
  let off : Nat := (List.finRange 5).foldl (fun acc j =>
    Bool.casesOn (j == i)
      (let wj := getW5 w0 w1 w2 w3 w4 j
       Nat.add acc (mulCeil48K (snAbsK (getHOffS5K p i j)) (mulCeil48K wi wj)))
      acc) 0
  let qlo : Int :=
    SN.casesOn (getQDiagS5K p i)
      (fun m => (mulFl48K m (mulFl48K wi wi) : Int))
      (fun m => -(mulCeil48K m (mulCeil48K wi wi) : Int))
  let di : Int := 2 * qlo - (off : Int)
  Bool.casesOn (decide (0 < di && gi ≤ di)) (gi - iFlDiv di 2) (iClDiv (gi * gi) (2 * di))

noncomputable def checkQuadS5K (epsErr w0 w1 w2 w3 w4 : Nat) (p : S5) : Bool :=
  SN.casesOn (getCoefS5K p 0 0 0 0 0)
    (fun a0 =>
      let rem3 : Int := (sumW5K 3 w0 w1 w2 w3 w4 p 0 true true pS48N 0 : Int)
      let qcost : Int :=
        quadCostCoordS5K w0 w1 w2 w3 w4 p 0 +
        quadCostCoordS5K w0 w1 w2 w3 w4 p 1 +
        quadCostCoordS5K w0 w1 w2 w3 w4 p 2 +
        quadCostCoordS5K w0 w1 w2 w3 w4 p 3 +
        quadCostCoordS5K w0 w1 w2 w3 w4 p 4
      decide (rem3 + qcost + (epsErr : Int) < (a0 : Int)))
    (fun _ => false)

/-! ## 4. Specialized 5D `uy2` Leaf & Tree Verifiers (`mode = 0: √8, 1: 3, 2: 2.52`) -/

noncomputable def qrS8Lo5 : QR := ⟨1414213562373, 499999999999⟩
noncomputable def qrS8Hi5 : QR := ⟨2828427124747, 999999999999⟩
noncomputable def s625_1 : Int := 625
noncomputable def s625_2 : Int := 390625
noncomputable def s625_4N : Nat := 152587890625
noncomputable def dx5MaxNum : Int := 5
noncomputable def dx5MaxDen : Int := 1000000000000

/-- Check the `a6, b6` coordinate matches the selected 5D mode. -/
noncomputable def modeOkB (mode : Nat) (a6 b6 : QR) : Bool :=
  match mode with
  | 0 => qrS8Lo5.le a6 && b6.le qrS8Hi5
  | 1 => decide (a6.n == 3 * qrDen a6) && decide (b6.n == 3 * qrDen b6)
  | 2 => decide (25 * a6.n == 63 * qrDen a6) && decide (25 * b6.n == 63 * qrDen b6)
  | _ => false

/-- Core 5D evaluator with ZERO `S1` wrapper and ZERO `splitHT6K` double-pass. -/
noncomputable def checkUy2Core5DK (mode : Nat) (cLin s0 : QR) (useQuad : Bool)
    (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : QR) : Bool :=
  let z0 : QR := ⟨0, 0⟩
  let (ey1A, ey1B) := boxEYAdd z0 a1 b1
  let (ey2A, ey2B) := boxEYAdd z0 a2 b2
  let (ey3A, ey3B) := boxEYAdd z0 a3 b3
  let m1A := snOfInt (iqMid ey1A * pSh16I); let r1A := iqRad ey1A
  let m1B := snOfInt (iqMid ey1B * pSh16I); let r1B := iqRad ey1B
  let m2A := snOfInt (iqMid ey2A * pSh16I); let r2A := iqRad ey2A
  let m2B := snOfInt (iqMid ey2B * pSh16I); let r2B := iqRad ey2B
  let m3A := snOfInt (iqMid ey3A * pSh16I); let r3A := iqRad ey3A
  let m3B := snOfInt (iqMid ey3B * pSh16I); let r3B := iqRad ey3B
  let (l4A, l4B) := boxL4_48 a4 b4
  Bool.casesOn (Bool.casesOn (Nat.blt 0 l4A) (Nat.blt 0 l4B) true) false (
    let isZeroC := cLin.n == 0
    let (c1, w1) := boxCW48 a1 b1
    let (c2, w2) := boxCW48 a2 b2
    let (c3, w3) := boxCW48 a3 b3
    let (c4, w4) := boxCW48 a4 b4
    let (c5, w5) := boxCW48 a5 b5
    let X := natMaxK 1 (natMaxK (xBound48K c1 w1) (natMaxK (xBound48K c2 w2) (natMaxK (xBound48K c3 w3)
               (natMaxK (xBound48K c4 w4) (xBound48K c5 w5)))))
    let x1 := boxXIQ a1 b1; let x2 := boxXIQ a2 b2; let x3 := boxXIQ a3 b3
    let x4 := boxXIQ a4 b4; let x5 := boxXIQ a5 b5; let x6 := boxXIQ a6 b6
    let (ac1, ac2, ac3) := coarseAbsC123 x1 x2 x3 x4 x5 x6
    let d1 := r1A + pCl32 (r1B * x1.hi)
    let d2 := r2A + pCl32 (r2B * x2.hi)
    let d3 := r3A + pCl32 (r3B * x3.hi)
    let l4Hi := (iqQR b4).hi
    let eps32 := pCl32 (l4Hi * (pCl32 (d1 * ac1) + pCl32 (d2 * ac2) + pCl32 (d3 * ac3)))
    let maxDeg := Bool.casesOn isZeroC 8 7
    let tot :=
      match mode with
      | 0 =>
        let pin := addS5K (addS5K (mulLinZS0_5K m1A m1B zC1_8) (mulLinZS1_5K m2A m2B zC2_8)) (mulLinZS2_5K m3A m3B zC3_8)
        let p := mulLinS2_5K l4A l4B pin
        Bool.casesOn isZeroC
          (let dc := qrDen cLin; let ds := qrDen s0
           let q0s := snOfInt (iFlDiv (cLin.n * s0.n * pS48I) (2 * dc * ds))
           let q1s := snOfInt (iFlDiv (cLin.n * ds * pS48I) (2 * dc * s0.n))
           addS5K p (addS5K (scZS5K q0s zQ0_8) (scZS5K q1s zQ1_8))) p
      | 1 =>
        let pin := addS5K (addS5K (mulLinZS0_5K m1A m1B zC1_9) (mulLinZS1_5K m2A m2B zC2_9)) (mulLinZS2_5K m3A m3B zC3_9)
        let p := mulLinS2_5K l4A l4B pin
        Bool.casesOn isZeroC
          (let dc := qrDen cLin; let ds := qrDen s0
           let q0s := snOfInt (iFlDiv (cLin.n * s0.n * pS48I) (2 * dc * ds))
           let q1s := snOfInt (iFlDiv (cLin.n * ds * pS48I) (2 * dc * s0.n))
           addS5K p (addS5K (scZS5K q0s zQ0_9) (scZS5K q1s zQ1_9))) p
      | _ =>
        let pin := addS5K
          (addS5K (mulLinZS0_5K (snMulIntK s625_2 m1A) (snMulIntK s625_2 m1B) zC1_252)
                  (mulLinZS1_5K (snMulIntK s625_1 m2A) (snMulIntK s625_1 m2B) zC2_252))
          (mulLinZS2_5K (snMulIntK s625_1 m3A) (snMulIntK s625_1 m3B) zC3_252)
        let p := mulLinS2_5K l4A l4B pin
        Bool.casesOn isZeroC
          (let dc := qrDen cLin; let ds := qrDen s0
           let q0s := snOfInt (iFlDiv (cLin.n * s0.n * pS48I) (2 * dc * ds))
           let q1s := snOfInt (iFlDiv (cLin.n * ds * pS48I) (2 * dc * s0.n))
           addS5K p (addS5K (scZS5K (snMulIntK s625_2 q0s) zQ0_252) (scZS5K q1s zQ1_252))) p
    let extraErr : Nat :=
      match mode with
      | 0 =>
        if Nat.ble X 7 then
          let ey1Hi := iqAbs ey1A + pCl32 (iqAbs ey1B * x1.hi)
          let ey2Hi := iqAbs ey2A + pCl32 (iqAbs ey2B * x2.hi)
          let ey3Hi := iqAbs ey3A + pCl32 (iqAbs ey3B * x3.hi)
          let mvtP32 := pCl32 (l4Hi * (ey1Hi * mvtC1_79 + ey2Hi * mvtC2_79 + ey3Hi * mvtC3_79))
          let q0Abs : Int := if isZeroC then 0 else
            (snAbsK (snOfInt (iFlDiv (cLin.n * s0.n * pS48I) (2 * qrDen cLin * qrDen s0))) : Int)
          let q1Abs : Int := if isZeroC then 0 else
            (snAbsK (snOfInt (iFlDiv (cLin.n * qrDen s0 * pS48I) (2 * qrDen cLin * s0.n))) : Int)
          let mvtQ48 := q0Abs * mvtQ0_79 + q1Abs * mvtQ1_79
          let mvtTot48 := mvtP32 * pSh16I + mvtQ48
          (iClDiv (dx5MaxNum * mvtTot48) dx5MaxDen).toNat
        else 0
      | _ => 0
    if Nat.beq mode 0 && !Nat.ble X 7 then false
    else
      let epsScaled : Nat :=
        if Nat.beq mode 2 then Nat.mul s625_4N (Nat.mul eps32.toNat pSh16N)
        else Nat.mul eps32.toNat pSh16N
      let baseErr : Nat := Nat.add (Nat.add epsScaled extraErr) (totalRoundErr X maxDeg)
      let sh := shift5DK c1 c2 c3 c4 c5 w5 tot
      Bool.casesOn useQuad
        (checkBound0S5K baseErr w1 w2 w3 w4 w5 sh)
        (checkQuadS5K baseErr w1 w2 w3 w4 w5 sh))

noncomputable def checkUy2Leaf5D (mode : Nat) (slot : Fin 3) (cLin s0 : QR) (useQuad : Bool) (b : CBox6) : Bool :=
  if !(decide (cLin.n ≤ 0) && decide (0 < s0.n) && decide (mode ≤ 2)) then false
  else
    let (i1, i2, i3, i4, i5, i6) := fCycPerm slot
    let a1 := b.lo i1; let b1 := b.hi i1
    let a2 := b.lo i2; let b2 := b.hi i2
    let a3 := b.lo i3; let b3 := b.hi i3
    let a4 := b.lo i4; let b4 := b.hi i4
    let a5 := b.lo i5; let b5 := b.hi i5
    let a6 := b.lo i6; let b6 := b.hi i6
    if !(qrPosIccB a1 b1 && qrPosIccB a2 b2 && qrPosIccB a3 b3 &&
         qrPosIccB a4 b4 && qrPosIccB a5 b5 && qrPosIccB a6 b6 &&
         modeOkB mode a6 b6 &&
         diffSqNonnegB a2 b2 a3 b3 a4) then false
    else
      checkUy2Core5DK mode cLin s0 useQuad a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6

noncomputable def checkFermat5DTree (mode : Nat) (slot : Fin 3) (cLin : QR) (symPairs : List (Fin 6 × Fin 6)) :
    CBox6 → FermatTree → Bool
  | cur, .leaf s0 useQuad => checkUy2Leaf5D mode slot cLin s0 useQuad cur
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkFermat5DTree mode slot cLin symPairs (boxSplitLeft cur dim cut) l &&
      checkFermat5DTree mode slot cLin symPairs (boxSplitRight cur dim cut) r
  | cur, .symPrune a b =>
      memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)

theorem checkFermat5DTree_bisect_eq
    {{mode : Nat}} {{slot : Fin 3}} {{cLin : QR}} {{symPairs : List (Fin 6 × Fin 6)}}
    {{cur : CBox6}} {{dim : Fin 6}} {{cut : QR}} {{l r : FermatTree}}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkFermat5DTree mode slot cLin symPairs bL l = true)
    (hr : checkFermat5DTree mode slot cLin symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact Kepler.Nli.Engines.FermatPoly.fbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact Kepler.Nli.Engines.FermatPoly.fbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkFermat5DTree mode slot cLin symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkFermat5DTree, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

end Kepler.Nli.LpCompact.Fermat5D
"""

dst = W / "lean/Kepler/Nli/Certs/LpCompact/Fermat5DCore.lean"
dst.write_text(out, encoding="utf-8")
print(f"Wrote {dst} ({len(out.splitlines())} lines)")
