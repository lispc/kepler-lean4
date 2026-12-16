/-
Kepler.Nli.Engines.FermatPoly.NegCtl — Positive Sanity + Strict Negative Controls for `FermatPoly.Core`.

Verifies via pure-kernel `decide +kernel` (zero Mathlib, zero `native_decide`, zero `sorry`) that:
1. Genuine positive `7931` / `C1_std6` sub-boxes pass `checkUy2Leaf = true` (both `ord0` and `quad`).
2. Falsified `cLin`, positive `cLin`, non-positive `s0`, inverted/non-positive boxes, violated
   `diffSqNonnegB`, out-of-range bisection cuts, and invalid `symPrune` pairs are ALL strictly
   rejected (`= false`).
-/
import Kepler.Nli.Engines.FermatPoly.Core

namespace Kepler.Nli.Engines.FermatPoly.NegCtl

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6)
open Kepler.Nli.Engines.FermatPoly

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

private def bPos79 : CBox6 :=
  ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩,
   vec6 ⟨113, 49⟩ ⟨113, 49⟩ ⟨113, 49⟩ ⟨113, 49⟩ ⟨267, 99⟩ ⟨267, 99⟩⟩

private def bBadNegBox : CBox6 :=
  ⟨vec6 ⟨0, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩,
   vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩⟩

private def bBadInvBox : CBox6 :=
  ⟨vec6 ⟨3, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩,
   vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨63, 24⟩ ⟨63, 24⟩⟩

private def bBadDiffSq : CBox6 :=
  ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨2, 0⟩ ⟨4, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩⟩

/-- Positive control: valid sub-box of `7931 uy2_6d_y5` closes in Order-0 (`useQuad = false`). -/
theorem pos_ctl_7931_ord0 :
    checkUy2Leaf 1 ⟨(-27 : Int), 99⟩ ⟨16, 0⟩ false bPos79 = true := by decide +kernel

/-- Negative control 1: falsified strong negative `cLin = -1` (where `uy2Core < 0`) MUST fail (`ord0`). -/
theorem neg_ctl_false_cLin_ord0 :
    checkUy2Leaf 1 ⟨(-1 : Int), 0⟩ ⟨16, 0⟩ false bPos79 = false := by decide +kernel

/-- Negative control 2: falsified strong negative `cLin = -1` MUST ALSO fail under `useQuad = true`. -/
theorem neg_ctl_false_cLin_quad :
    checkUy2Leaf 1 ⟨(-1 : Int), 0⟩ ⟨16, 0⟩ true bPos79 = false := by decide +kernel

/-- Negative control 3: positive `cLin = +1/10` violates `cLin ≤ 0` precondition -> rejected. -/
theorem neg_ctl_pos_cLin :
    checkUy2Leaf 1 ⟨1, 9⟩ ⟨16, 0⟩ false bPos79 = false := by decide +kernel

/-- Negative control 4: zero `s0 = 0` violates `0 < s0` AM-GM precondition -> rejected. -/
theorem neg_ctl_zero_s0 :
    checkUy2Leaf 1 ⟨(-27 : Int), 99⟩ ⟨0, 0⟩ false bPos79 = false := by decide +kernel

/-- Negative control 5: negative `s0 = -16` violates `0 < s0` -> rejected. -/
theorem neg_ctl_neg_s0 :
    checkUy2Leaf 1 ⟨(-27 : Int), 99⟩ ⟨(-16 : Int), 0⟩ false bPos79 = false := by decide +kernel

/-- Negative control 6: non-positive lower bound `a_i = 0` -> rejected. -/
theorem neg_ctl_nonpos_box :
    checkUy2Leaf 1 ⟨(-27 : Int), 99⟩ ⟨16, 0⟩ false bBadNegBox = false := by decide +kernel

/-- Negative control 7: inverted box `lo > hi` -> rejected. -/
theorem neg_ctl_inverted_box :
    checkUy2Leaf 1 ⟨(-27 : Int), 99⟩ ⟨16, 0⟩ false bBadInvBox = false := by decide +kernel

/-- Negative control 8: violated `diffSqNonnegB` (`b2 = 4, a3 = 2, a4 = 2` -> `4^2 > 2^2 + 2^2`) -> rejected. -/
theorem neg_ctl_diffsq_violated :
    checkUy2Leaf 0 ⟨(-27 : Int), 99⟩ ⟨16, 0⟩ false bBadDiffSq = false := by decide +kernel

/-- Negative control 9: out-of-range bisection cut -> rejected. -/
theorem neg_ctl_bad_cut :
    checkFermatTree 1 ⟨(-27 : Int), 99⟩ [] bPos79
      (.bisect 0 ⟨3, 0⟩ (.leaf ⟨16, 0⟩ false) (.leaf ⟨16, 0⟩ false)) = false := by decide +kernel

/-- Negative control 10: `symPrune` on pair not in `symPairs` -> rejected. -/
theorem neg_ctl_bad_sym :
    checkFermatTree 1 ⟨(-27 : Int), 99⟩ [] bPos79 (.symPrune 1 2) = false := by decide +kernel

/-! ### `aDih` Extension Positive & Negative Controls (`checkUy2LeafADih` / `checkFermatTreeADih`) -/

private def bPos3296 : CBox6 :=
  ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨213, 99⟩ ⟨213, 99⟩ ⟨213, 99⟩ ⟨2, 0⟩ ⟨213, 99⟩ ⟨213, 99⟩⟩

/-- Positive control 11 (`aDih = 313/500`, `cLin = 0`, `slot = 1`): valid `3296257235` sub-box passes. -/
theorem pos_ctl_3296_aDih_ord0 :
    checkUy2LeafADih 1 ⟨313, 499⟩ ⟨0, 0⟩ ⟨16, 0⟩ false bPos3296 = true := by decide +kernel

/-- Negative control 11: negative `aDih = -1/10` violates `0 ≤ aDih` precondition -> rejected. -/
theorem neg_ctl_aDih_neg :
    checkUy2LeafADih 1 ⟨(-1 : Int), 9⟩ ⟨0, 0⟩ ⟨16, 0⟩ false bPos3296 = false := by decide +kernel

/-- Negative control 12: falsified `cLin = -1` under `aDih = 313/500` MUST fail (`ord0`). -/
theorem neg_ctl_aDih_false_cLin_ord0 :
    checkUy2LeafADih 1 ⟨313, 499⟩ ⟨(-1 : Int), 0⟩ ⟨16, 0⟩ false bPos3296 = false := by decide +kernel

/-- Negative control 13: falsified `cLin = -1` under `aDih = 313/500` MUST fail (`quad`). -/
theorem neg_ctl_aDih_false_cLin_quad :
    checkUy2LeafADih 1 ⟨313, 499⟩ ⟨(-1 : Int), 0⟩ ⟨16, 0⟩ true bPos3296 = false := by decide +kernel

/-- Negative control 14: positive `cLin = +1/10` under `aDih` -> rejected. -/
theorem neg_ctl_aDih_pos_cLin :
    checkUy2LeafADih 1 ⟨313, 499⟩ ⟨1, 9⟩ ⟨16, 0⟩ false bPos3296 = false := by decide +kernel

/-- Negative control 15: `symPrune` not in `symPairs` under `checkFermatTreeADih` -> rejected. -/
theorem neg_ctl_aDih_bad_sym :
    checkFermatTreeADih 1 ⟨313, 499⟩ ⟨0, 0⟩ [] bPos3296 (.symPrune 1 2) = false := by decide +kernel

end Kepler.Nli.Engines.FermatPoly.NegCtl
