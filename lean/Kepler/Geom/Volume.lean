/-
Kepler.Geom.Volume — 体积层基础设施（HOL Light Flyspeck `vol1.hl` / `flyspeck.ml` 的 Lean 移植）

本文件落地 `radial_norm`（vol1.hl:18）与 `sol`（vol1.hl:651，经
`new_specification` 由 `pre_def_4_3b_alt` 引入）两个定义，并证明 `sol` 的规格
`sol_spec`（vol1.hl:651）与径向体积标度引理 `lemma_r_r'`（vol1.hl:458）。

`sol x C` 是体积密度：对任意满足可测与径向条件（`radial_norm r x (C ∩ ball x r)`）
的半径 `r`，`sol x C = 3 * vol (C ∩ ball x r) / r³`。此处用 `Classical.choose`
选择见证半径（HOL 的 `@`/`new_specification` 对应），规格的良定义性由
`lemma_r_r'` 的标度不变性保证。

来源副本：`reference/flyspeck/text_formalization/volume/vol1.hl`。
-/

module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Kepler.Geom.Aff
public import Kepler.Geom.Azim
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory
open scoped Topology Pointwise

namespace Kepler.Geom

/-- HOL `radial_norm r x C`（vol1.hl:18）：`C` 含于以 `x` 为心、`r` 为半径的球，
且沿从 `x` 出发的射线在球内径向封闭。 -/
def radialNorm (r : ℝ) (x : V3) (C : Set V3) : Prop :=
  C ⊆ Metric.ball x r ∧
    ∀ u : V3, x + u ∈ C → ∀ t : ℝ, 0 < t → t * ‖u‖ < r → x + t • u ∈ C

/-- HOL `eventually_radial x C`（sphere.hl:452）：存在半径使 `C` 在该半径内径向。 -/
def EventuallyRadial (x : V3) (C : Set V3) : Prop :=
  ∃ r : ℝ, 0 < r ∧ radialNorm r x (C ∩ Metric.ball x r)

/-- HOL `sol x C`（vol1.hl:651）：体积密度，规格见 `sol_spec`。 -/
noncomputable def sol (x : V3) (C : Set V3) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, 0 < r ∧ MeasurableSet (C ∩ Metric.ball x r) ∧
      radialNorm r x (C ∩ Metric.ball x r)
    then 3 * volume.real (C ∩ Metric.ball x (Classical.choose h)) /
      (Classical.choose h) ^ 3
    else 0

/-! ## Real-Valued Measure Under Translation and Scaling -/

theorem volume_real_add_left (x : V3) (S : Set V3) :
    volume.real ((fun y : V3 => x + y) '' S) = volume.real S := by
  have h : (fun y : V3 => x + y) '' S = (fun z : V3 => -x + z) ⁻¹' S := by
    ext z
    exact ⟨fun ⟨y, hy, hxy⟩ => by simpa [← hxy] using hy, fun hz => ⟨-x + z, hz, by simp⟩⟩
  rw [h, Measure.real_def, Measure.real_def, measure_preimage_add]

theorem volume_real_add_right (x : V3) (S : Set V3) :
    volume.real ((fun y : V3 => y + x) '' S) = volume.real S := by
  have h : (fun y : V3 => y + x) '' S = (fun z : V3 => z + -x) ⁻¹' S := by
    ext z
    exact ⟨fun ⟨y, hy, hxy⟩ => by simpa [← hxy] using hy, fun hz => ⟨z + -x, hz, by simp⟩⟩
  rw [h, Measure.real_def, Measure.real_def, measure_preimage_add_right]

theorem volume_real_smul (c : ℝ) (S : Set V3) :
    volume.real (c • S) = |c| ^ 3 * volume.real S := by
  rw [Measure.real_def, Measure.real_def, Measure.addHaar_smul volume c S,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    show Module.finrank ℝ V3 = 3 by simp [V3, finrank_euclideanSpace], abs_pow]

/-! ## Radial Volume Scaling (`vol1.hl:458`, `lemma_r_r'`) -/

theorem radialNorm.volume_scaling {x : V3} {C : Set V3} {r s : ℝ}
    (hC : radialNorm r x C) (hs : 0 < s) (hsr : s < r) :
    volume.real (C ∩ Metric.ball x s) = volume.real C * (s / r) ^ 3 := by
  have hr : 0 < r := lt_trans hs hsr
  have hsrpos : 0 < s / r := div_pos hs hr
  have htr : 0 < r / s := div_pos hr hs
  have hCball : C ∩ Metric.ball x r = C := Set.inter_eq_left.mpr hC.1
  have hstep : ∀ {a b : ℝ} {y : V3}, 0 < a → a * b = r → ‖y - x‖ < b →
      a * ‖y - x‖ < r ∧ ‖x + a • (y - x) - x‖ < r := by
    intro a b y ha hab hy
    have h1 : a * ‖y - x‖ < r := by
      calc a * ‖y - x‖ < a * b := mul_lt_mul_of_pos_left hy ha
        _ = r := hab
    refine ⟨h1, ?_⟩
    simpa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha] using h1
  have himg : (fun y : V3 => x + (s / r) • (y - x)) '' (C ∩ Metric.ball x r) =
      C ∩ Metric.ball x s := by
    ext z
    constructor
    · rintro ⟨y, ⟨hyC, hyball⟩, rfl⟩
      have hy_norm : ‖y - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyball
      have hs_lt : (s / r) * ‖y - x‖ < s := by
        calc (s / r) * ‖y - x‖ < (s / r) * r := mul_lt_mul_of_pos_left hy_norm hsrpos
          _ = s := by field_simp
      refine ⟨hC.2 (y - x) (by simpa using hyC) (s / r) hsrpos (by linarith), ?_⟩
      simpa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs, abs_of_pos hr] using hs_lt
    · rintro ⟨hzC, hzball⟩
      have hz_norm : ‖z - x‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hzball
      have ⟨ht_norm, hy_norm⟩ := hstep htr (by field_simp) hz_norm
      refine ⟨x + (r / s) • (z - x),
        ⟨hC.2 (z - x) (by simpa using hzC) (r / s) htr ht_norm,
          by simpa [Metric.mem_ball, dist_eq_norm] using hy_norm⟩, ?_⟩
      simp [add_sub_cancel_left, smul_smul, show (s / r) * (r / s) = 1 by field_simp]
  rw [← himg]
  have hcomp : (fun y : V3 => x + (s / r) • (y - x)) =
      (fun z : V3 => x + z) ∘ (fun w : V3 => (s / r) • w) ∘ (fun y : V3 => y + -x) := by
    funext y; simp [sub_eq_add_neg]
  rw [hcomp, Set.image_comp, Set.image_comp, Set.image_smul,
    volume_real_add_left, volume_real_smul, volume_real_add_right, hCball, abs_of_pos hsrpos]
  ring

/-! ## Specification of `sol` (`vol1.hl:651`) -/

/-- 任意两个满足可测/径向条件的半径给出相同的体积密度。 -/
theorem sol_radius_independent {x : V3} {C : Set V3} {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₁r : radialNorm r₁ x (C ∩ Metric.ball x r₁))
    (h₂ : 0 < r₂) (h₂r : radialNorm r₂ x (C ∩ Metric.ball x r₂)) :
    3 * volume.real (C ∩ Metric.ball x r₁) / r₁ ^ 3 =
      3 * volume.real (C ∩ Metric.ball x r₂) / r₂ ^ 3 := by
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂ with H
  · exact (H h₂ h₂r h₁ h₁r (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  have hscale := radialNorm.volume_scaling h₂r h₁ hlt
  have hinter : C ∩ Metric.ball x r₁ = (C ∩ Metric.ball x r₂) ∩ Metric.ball x r₁ := by
    rw [Set.inter_assoc, Set.inter_eq_right.mpr (Metric.ball_subset_ball hle)]
  rw [hinter, hscale]
  have hr₂ : r₂ ≠ 0 := h₂.ne'
  field_simp

/-- HOL `sol_spec`（vol1.hl:651）：`sol` 的体积密度规格。 -/
theorem sol_spec {x : V3} {C : Set V3} {r : ℝ}
    (hr : 0 < r) (hm : MeasurableSet (C ∩ Metric.ball x r))
    (hrad : radialNorm r x (C ∩ Metric.ball x r)) :
    sol x C = 3 * volume.real (C ∩ Metric.ball x r) / r ^ 3 := by
  have hex : ∃ r' : ℝ, 0 < r' ∧ MeasurableSet (C ∩ Metric.ball x r') ∧
      radialNorm r' x (C ∩ Metric.ball x r') := ⟨r, hr, hm, hrad⟩
  rw [sol]
  split_ifs
  exact sol_radius_independent (Classical.choose_spec hex).1 (Classical.choose_spec hex).2.2
    hr hrad

end Kepler.Geom
