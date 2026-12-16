/-
Kepler.Nli.Masters.TM4_4010_7881 — Master TM4 (Pure L0 Dominance `4010906068 ⇒ 7881254908`).

Derives verbatim `mainEstimate_7881254908` in 0 leaves from the already-landed
`Kepler.Nli.T11Direct.CloseAll.mainEstimate_4010906068_proved`, eliminating the
`T11Pilot` / `L2T11_7881` proof obligation for `7881254908`.

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Certs.T11Direct.CloseAll

@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.Masters.TM4_4010_7881

open Kepler.Text

/-- Pure L0 box-containment dominance: `mainEstimate_4010906068 ⇒ mainEstimate_7881254908`.
Note `2.52 ≤ √8` (`2.52² = 6.3504 ≤ 8`) and `0.696 - 2 * 0.11 = 0.476` exactly. -/
theorem mainEstimate_7881254908_of_4010906068
    (h4010 : mainEstimate_4010906068) : mainEstimate_7881254908 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hsq8 : (2.52 : ℝ) ≤ Real.sqrt 8 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h := h4010 y1 y2 y3 y4 y5 y6
    h1l h1h (by norm_num at h2l; exact h2l) h2h h3l h3h
    h4l (by linarith) (le_trans hsq8 h5l) h5h (le_trans hsq8 h6l) h6h
  have hrhs : (0.696 : ℝ) - (2 : ℝ) * (0.11 : ℝ) = (0.476 : ℝ) := by norm_num
  linarith

/-- Verbatim `Nli.lean` theorem `nliT11_7881254908 : mainEstimate_7881254908` (0 leaves). -/
theorem mainEstimate_7881254908_proved : mainEstimate_7881254908 :=
  mainEstimate_7881254908_of_4010906068
    Kepler.Nli.T11Direct.CloseAll.mainEstimate_4010906068_proved

end Kepler.Nli.Masters.TM4_4010_7881
