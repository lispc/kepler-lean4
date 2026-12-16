/-
Kepler.Nli.Engines.FlatJet56.NegControls — Pure-Kernel Negative Controls for `FlatJet56.Core`.

Verifies via `by decide +kernel` (zero Mathlib, zero `native_decide`) that all 4 unified `FlatJet56`
checkers (`checkD2WingLeafFlat56`, `checkDerivLeafFlat56`, `checkLpTreeFlat56`, `checkSimTreeFlat56`)
strictly reject invalid boxes, out-of-root leaves, negative constants, and failed monotonicity pins.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
import Kepler.Nli.Engines.FlatJet56.Core

namespace Kepler.Nli.Engines.FlatJet56.NegControls

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 mkc OxDebtCfg)
open Kepler.Nli.Engines.LpCompact (checkLpTreeFlat56)
open Kepler.Nli.Engines.FlatJet56

set_option autoImplicit false
set_option maxRecDepth 200000

private def unitBox : CBox6 :=
  ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩⟩

private def invalidBox : CBox6 :=
  ⟨vec6 ⟨3, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩⟩

private def negConstDag : Nat → List QR → List (NNode 6) :=
  fun _ _ => [mkc ⟨-1, 0⟩]

private def posConstDag : Nat → List QR → List (NNode 6) :=
  fun _ _ => [mkc ⟨1, 0⟩]

private def sampleOxCfg : OxDebtCfg :=
  ⟨false, false, vec6 true true true true true true, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- `checkLpTreeFlat56` rejects negative constant DAG. -/
theorem neg_lpTree_negConst :
    checkLpTreeFlat56 [negConstDag] none [] unitBox (.k2t 0 []) = false := by
  decide +kernel

/-- `checkLpTreeFlat56` rejects invalid box even on positive constant DAG. -/
theorem neg_lpTree_invalidBox :
    checkLpTreeFlat56 [posConstDag] none [] invalidBox (.k2t 0 []) = false := by
  decide +kernel

/-- `checkSimTreeFlat56` rejects negative constant DAG. -/
theorem neg_simTree_negConst :
    checkSimTreeFlat56 [negConstDag] none [] unitBox (.k2t 0 []) = false := by
  decide +kernel

/-- `checkSimTreeFlat56` rejects `simMonoPin` with mismatched tag-list arity. -/
theorem neg_simTree_badSimMono :
    checkSimTreeFlat56 [posConstDag] none [] unitBox (.simMonoPin 0 false [] [] (.k2t 0 [])) = false := by
  decide +kernel

/-- `checkD2WingLeafFlat56` rejects an invalid leaf (`lo > hi`). -/
theorem neg_d2Wing_invalidLeaf :
    checkD2WingLeafFlat56 sampleOxCfg unitBox ⟨invalidBox.lo, invalidBox.hi⟩ = false := by
  decide +kernel

/-- `checkDerivLeafFlat56` rejects an out-of-root leaf. -/
theorem neg_deriv_outOfRoot :
    checkDerivLeafFlat56 .d4Alg sampleOxCfg unitBox
      ⟨vec6 ⟨3, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
       vec6 ⟨3, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
       0, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩ = false := by
  decide +kernel

end Kepler.Nli.Engines.FlatJet56.NegControls
