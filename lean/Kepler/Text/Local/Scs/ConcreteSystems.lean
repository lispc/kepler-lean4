module

public import Kepler.Text.Local.Scs.Defs
public import Kepler.Geom.Aff
public import Kepler.Geom.Coplanar
public import Kepler.Geom.LuneVolume
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.LeafCell.WedgeSplit
public import Kepler.Text.Trig.SphereKit
public import Kepler.Statement
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# SCS Conclusions — Retained `derivedForm` Definition

Retains `derivedForm` consumed by `Kepler.Text.Local.PentHexDirect.TrigHelpers`.
-/

namespace Kepler.Text

/-- HOL `derived_form t f f' x s` (Calc_derivative kit): the side-condition
`t` carried as antecedent; `f'` is the slope value at `x` (DRNDRDV passes a
number; cf. `derivedFormP22`, PackingAuto22:137, for the function-valued
rendering). -/
def derivedForm (T : Prop) (f : ℝ → ℝ) (f' x : ℝ) (s : Set ℝ) : Prop :=
  T → HasDerivWithinAt f f' s x

end Kepler.Text
