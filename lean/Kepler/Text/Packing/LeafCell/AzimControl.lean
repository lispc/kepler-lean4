module

public import Kepler.Text.Packing.MarchalCells.EventuallyRadial
public import Kepler.Text.Packing.MarchalCells.NullBoundary
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Packing.MarchalCells.AnnulusBoundary
public import Kepler.Text.Packing.MarchalCells.SmallestAngle
public import Kepler.Text.Packing.MarchalCells.CellRigidity
public import Kepler.Text.Packing.MarchalCells.ConicCapPositivity
public import Kepler.Text.Packing.MarchalCells.DihedralSymmetry
public import Kepler.Text.Packing.MarchalCells.GammaXBounds
public import Kepler.Text.Packing.MarchalCells.BetaBump
public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.TopologyFan
public import Kepler.Text.Fan.PolytopeEdges
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Iterate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Function.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Kepler.Text.Packing.LeafCell.Defs
public import Kepler.Text.Packing.LeafCell.ArclengthMono
public import Kepler.Text.Packing.LeafCell.ChiMsbCell
public import Kepler.Text.Packing.LeafCell.CellConvexity
public import Kepler.Text.Packing.LeafCell.Compatibility
public import Kepler.Text.Packing.LeafCell.WedgeSplit

@[expose] public section

/-!
# Leaf Cells: Local Azimuth Control (`BDXKHTW`) and Wedge Complement (`EWYBJUA`)

Flyspeck source: `packing/leaf_cell.hl` (lines 3951–4500).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

/-! ### Micro kit: collinearity, affine span, null sets, and azimuth helpers -/

private theorem pa18_vectorSpan_pair_le (p q : V3) :
    vectorSpan ℝ ({p, q} : Set V3) ≤ Submodule.span ℝ ({q - p} : Set V3) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : p ∈ ({p, q} : Set V3)), Submodule.span_le]
  rintro z ⟨u, rfl | rfl, rfl⟩
  · simp
  · exact Submodule.subset_span (Set.mem_singleton _)

/-- HOL `Collect_geom.NOT_COLLINEAR_IMP_2_UNEQUAL`. -/
theorem pa18_notCollinear3_ne {a b c : V3} (h : ¬Collinear3 a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨ne₁₂_of_not_collinear h, ne₁₃_of_not_collinear h, ne₂₃_of_not_collinear h⟩

/-- HOL `Fan.th3a`: non-collinearity separates the stem pair from the tip. -/
theorem pa18_ncol3_disjoint {u0 u1 v : V3} (h : ¬Collinear3 u0 u1 v) :
    Disjoint ({u0, u1} : Set V3) ({v} : Set V3) := by
  rw [Set.disjoint_singleton_right]
  obtain ⟨_, h02, h12⟩ := pa18_notCollinear3_ne h
  rintro (rfl | rfl)
  · exact h02 rfl
  · exact h12 rfl

/-- A point of the two-point affine span is collinear with the pair. -/
theorem pa18_affSpan2_collinear {u0 u1 x : V3}
    (hx : x ∈ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3)) : Collinear3 u0 u1 x := by
  by_cases h01 : u0 = u1
  · subst h01
    show Collinear ℝ ({u0, u0, x} : Set V3)
    rw [show ({u0, u0, x} : Set V3) = {u0, x} by ext w; simp]
    exact collinear_pair ℝ u0 x
  · have hvs : x -ᵥ u0 ∈ vectorSpan ℝ ({u0, u1} : Set V3) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hx (mem_affineSpan ℝ (by simp))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((pa18_vectorSpan_pair_le u0 u1) hvs)
    exact (collinear3_iff_smul (Ne.symm h01)).2 ⟨c, hc.symm⟩

/-- HOL `COLLINEAR_3_IN_AFFINE_HULL` (stem-pair form). -/
theorem pa18_collinear3_affSpan2 {u0 u1 x : V3} (h01 : u0 ≠ u1)
    (hcol : Collinear3 u0 u1 x) : x ∈ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) := by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (Ne.symm h01)).1 hcol
  refine (mem_affineSpan_pair_iff_exists_lineMap_eq (p := x) (p₁ := u0) (p₂ := u1)).2 ⟨c, ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, ← hc, vadd_eq_add, sub_add_cancel]

private theorem pa18_affsign_mem_affSpan {s t : Set V3} {sgn : ℝ → Prop} {v : V3}
    (hv : Affsign sgn s t v) : v ∈ (affineSpan ℝ (s ∪ t) : Set V3) := by
  obtain ⟨f, hfin, hvec, -, hone⟩ := hv
  by_cases hF : hfin.toFinset = ∅
  · rw [hF, Finset.sum_empty] at hone; norm_num at hone
  · obtain ⟨w₀, hw₀F⟩ := Finset.ne_empty_iff_nonempty.mp hF
    have hw₀S : w₀ ∈ (s ∪ t : Set V3) := (Set.Finite.mem_toFinset hfin).1 hw₀F
    have key : v - w₀ = ∑ w ∈ hfin.toFinset, f w • (w - w₀) := by
      rw [Finset.sum_congr rfl fun w _ => smul_sub (f w) w w₀,
        Finset.sum_sub_distrib, ← Finset.sum_smul, hvec, hone, one_smul]
    have hd : (v - w₀ : V3) ∈ vectorSpan ℝ (s ∪ t : Set V3) := by
      rw [vectorSpan_def, key]
      exact Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_vsub.2 ⟨w, (Set.Finite.mem_toFinset hfin).1 hw, w₀, hw₀S, rfl⟩))
    rw [SetLike.mem_coe, show v = (v -ᵥ w₀) +ᵥ w₀ from (vsub_vadd v w₀).symm,
      AffineSubspace.vadd_mem_iff_mem_direction _ (subset_affineSpan ℝ _ hw₀S),
      direction_affineSpan]
    exact hd

/-- HOL `AFF_GT_SUBSET_AFFINE_HULL` (Collect_geom). -/
theorem AFF_GT_SUBSET_AFFINE_HULL (s t : Set V3) :
    affGt s t ⊆ (affineSpan ℝ (s ∪ t) : Set V3) := fun _ hv =>
  pa18_affsign_mem_affSpan hv

/-- HOL `AFFINE_HULL_SUBSET_AFF_GE` (stem-pair form). -/
theorem pa18_affSpan2_subset_affGe {u0 u1 v : V3} (h01 : u0 ≠ u1)
    (hv : v ∉ ({u0, u1} : Set V3)) :
    (affineSpan ℝ ({u0, u1} : Set V3) : Set V3)
      ⊆ affGe ({u0, u1} : Set V3) ({v} : Set V3) := by
  have h0v : u0 ≠ v := fun h => hv (by simp [h])
  have h1v : u1 ≠ v := fun h => hv (by simp [h])
  intro p hp
  obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq (p := p) (p₁ := u0)
    (p₂ := u1)).1 hp
  have hfin : ({u0, u1} ∪ {v} : Set V3).Finite :=
    ((Set.finite_singleton u1).insert u0).union (Set.finite_singleton v)
  have hF := pa18_toFinset3 h01 h0v h1v hfin
  have hmem0 : u0 ∉ ({u1, v} : Finset V3) := by simp [h01, h0v]
  have hmem1 : u1 ∉ ({v} : Finset V3) := by simp [h1v]
  refine ⟨fun z => if z = u0 then 1 - r else if z = u1 then r else 0, hfin, ?_, ?_, ?_⟩
  · rw [hF, Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_singleton,
      ← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    simp only [h01.symm, h0v.symm, h1v.symm, ↓reduceIte, zero_smul, add_zero, sub_smul,
      one_smul, smul_sub]
    abel
  · rintro z rfl
    simp [h0v.symm, h1v.symm]
  · rw [hF, Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_singleton]
    simp [h01.symm, h0v.symm, h1v.symm]

/-- HOL `Conforming.NEGLIGIBLE_AFF_GE_2_1` (local form). -/
theorem pa18_nullSet_affGe2 (u0 u1 v : V3) :
    nullSet (affGe ({u0, u1} : Set V3) ({v} : Set V3)) :=
  pa18_coplanar_measure_null ⟨u0, u1, v, fun _ hx => by
    rw [show ({u0, u1, v} : Set V3) = {u0, u1} ∪ {v} by ext w; simp; tauto]
    exact pa18_affsign_mem_affSpan hx⟩ subset_rfl

/-- HOL `NULLSET_RULES` (union half). -/
theorem pa18_nullSet_union {s t : Set V3} (hs : nullSet s) (ht : nullSet t) :
    nullSet (s ∪ t) :=
  le_antisymm ((MeasureTheory.measure_union_le s t).trans (by rw [hs, ht, zero_add])) zero_le

/-- HOL `NEGLIGIBLE_SUBSET`. -/
theorem pa18_nullSet_subset {s t : Set V3} (hsub : t ⊆ s) (hs : nullSet s) :
    nullSet t :=
  MeasureTheory.measure_mono_null hsub hs

/-- HOL `Local_lemmas.AZIM_DEGENERATE` contrapositive. -/
theorem pa18_azim_ne0_ncol {u0 u1 v1 v2 : V3} (h : azim u0 u1 v1 v2 ≠ 0) :
    ¬Collinear3 u0 u1 v1 ∧ ¬Collinear3 u0 u1 v2 := by
  by_cases hc : Collinear3 u0 u1 v1 ∨ Collinear3 u0 u1 v2
  · simp only [azim, hc, ↓reduceIte] at h; exact absurd rfl h
  · exact ⟨fun h1 => hc (Or.inl h1), fun h2 => hc (Or.inr h2)⟩

/-- HOL `Local_lemmas.AZIM_EQ_0_SYM2`. -/
theorem pa18_azim_sym2_ne {u0 u1 v1 v2 : V3} (h : azim u0 u1 v1 v2 ≠ 0) :
    azim u0 u1 v2 v1 ≠ 0 := by
  obtain ⟨hnc1, hnc2⟩ := pa18_azim_ne0_ncol h
  intro h0
  have hsum := azim_compl hnc2 hnc1
  simp only [h0, ↓reduceIte] at hsum
  exact h hsum

/-- HOL `Local_lemmas.AZIM_RANGE`. -/
theorem pa18_azim_range (u0 u1 v1 v2 : V3) :
    0 ≤ azim u0 u1 v1 v2 ∧ azim u0 u1 v1 v2 < 2 * Real.pi :=
  ⟨azim_nonneg u0 u1 v1 v2, azim_lt_two_pi u0 u1 v1 v2⟩

/-! ### Local azimuth control kernel and `BDXKHTW` (leaf_cell.hl:3984-4166) -/

private theorem pa18w4_zOf_re (f1 f2 w u0 : V3) :
    (zOf f1 f2 (w - u0)).re = (w - u0) ⬝ᵥ f1 := by
  simp [zOf]

private theorem pa18w4_zOf_im (f1 f2 w u0 : V3) :
    (zOf f1 f2 (w - u0)).im = (w - u0) ⬝ᵥ f2 := by
  simp [zOf]

/-- Local uniform control of `azim` off the axis. -/
private theorem pa18w4_azim_loc (u0 u1 v z : V3) (h1 : ¬Collinear3 u0 u1 v)
    (hz : ¬Collinear3 u0 u1 z) (hθ0 : 0 < azim u0 u1 v z)
    (hθ1 : azim u0 u1 v z < 2 * Real.pi) (A B : ℝ)
    (hA : A < azim u0 u1 v z) (hB : azim u0 u1 v z < B) :
    ∃ ε > 0, ∀ w, dist w z < ε → ¬Collinear3 u0 u1 w ∧
      A < azim u0 u1 v w ∧ azim u0 u1 v w < B := by
  set θ₀ := azim u0 u1 v z
  have hwv : u1 ≠ u0 := fun he => h1 (collinear3_of_eq he)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (u1 - u0) (sub_ne_zero.mpr hwv)
  have hax : (u1 - u0 : V3) = dist u1 u0 • f3 := dist_eq_norm u1 u0 ▸ halign
  obtain ⟨_, _, _, _, hon13, hon23, -⟩ := id hon
  obtain ⟨ψ, ρ₁, ρz, hρ₁, hρz, hspec, hzz⟩ := azim_frame_spec h1 hz hon hax hwv
  have key : ∀ w : V3, ¬Collinear3 u0 u1 w →
      zOf f1 f2 (w - u0) = (‖zOf f1 f2 (w - u0)‖ : ℝ) *
        Complex.exp (((ψ + azim u0 u1 v w : ℝ) : ℂ) * Complex.I) := fun w hnc => by
    obtain ⟨ψ', t₁, tw, ht₁, htw, hw1, hww⟩ := azim_frame_spec h1 hnc hon hax hwv
    have hphase := exp_pos_mul_eq ht₁ hρ₁ (hw1.symm.trans hspec)
    have htwn : ‖zOf f1 f2 (w - u0)‖ = tw := by
      rw [hww, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htw,
        exp_unit_norm, mul_one]
    rw [htwn, hww, exp_add_I, hphase, ← exp_add_I]
  set e₀ : ℂ := Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I)
  set cR : ℝ := e₀.re
  set cI : ℝ := e₀.im
  have hcunit : cR * cR + cI * cI = 1 := by
    have h2 : Complex.normSq e₀ = ‖e₀‖ ^ 2 := by
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
    rw [← Complex.normSq_apply, h2, exp_unit_norm, one_pow]
  set P : V3 → ℝ := fun w => (w - u0) ⬝ᵥ f1 * cR + (w - u0) ⬝ᵥ f2 * cI
  set Q : V3 → ℝ := fun w => (w - u0) ⬝ᵥ f2 * cR - (w - u0) ⬝ᵥ f1 * cI
  have hrot : ∀ w : V3, (P w : ℂ) + (Q w : ℂ) * Complex.I = zOf f1 f2 (w - u0) * conj e₀ := by
    intro w
    refine Complex.ext ?_ ?_
    · simp [P, cR, cI, zOf]
    · simp [Q, cR, cI, zOf]; ring
  have hdotCont : ∀ f : V3, Continuous fun w : V3 => (w - u0) ⬝ᵥ f := fun f => by
    have h : Continuous fun w : V3 => inner ℝ (w - u0) f :=
      (continuous_id.sub continuous_const).inner continuous_const
    simpa only [inner_eq_dot] using h
  have hPcont : Continuous P := ((hdotCont f1).mul continuous_const).add
    ((hdotCont f2).mul continuous_const)
  have hQcont : Continuous Q := ((hdotCont f2).mul continuous_const).sub
    ((hdotCont f1).mul continuous_const)
  have hzzre : (zOf f1 f2 (z - u0)).re = ρz * cR ∧ (zOf f1 f2 (z - u0)).im = ρz * cI := by
    rw [hzz, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by ring, by ring⟩
  have hPz : P z = ρz := by
    dsimp only [P]
    rw [← pa18w4_zOf_re, ← pa18w4_zOf_im, hzzre.1, hzzre.2]
    linear_combination ρz * hcunit
  have hQz : Q z = 0 := by
    dsimp only [Q]
    rw [← pa18w4_zOf_re f1 f2 z u0, ← pa18w4_zOf_im f1 f2 z u0, hzzre.1, hzzre.2]; ring
  set m := min (θ₀ - A) (min (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1)))
  set μ : ℝ := m / 2
  have hm_le : m ≤ θ₀ - A ∧ m ≤ B - θ₀ ∧ m ≤ θ₀ ∧ m ≤ 2 * Real.pi - θ₀ ∧ m ≤ 1 := by
    refine ⟨min_le_left _ _, ?_, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
  have hμpos : 0 < μ :=
    div_pos (lt_min (by linarith) (lt_min (by linarith) (lt_min hθ0
      (lt_min (by linarith) one_pos)))) zero_lt_two
  have hμhalf : μ < Real.pi / 2 := by dsimp only [μ]; linarith [hm_le.2.2.2.2, Real.pi_gt_three]
  have htanpos : 0 < Real.tan μ := Real.tan_pos_of_pos_of_lt_pi_div_two hμpos hμhalf
  have hrt : 0 < (ρz / 2) * Real.tan μ := by positivity
  have hmemN : P ⁻¹' Set.Ioi (ρz / 2) ∩ (Q ⁻¹' Set.Iio ((ρz / 2) * Real.tan μ) ∩
      Q ⁻¹' Set.Ioi (-((ρz / 2) * Real.tan μ))) ∈ nhds z :=
    Filter.inter_mem
      (hPcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by rw [Set.mem_Ioi, hPz]; linarith)))
      (Filter.inter_mem
        (hQcont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (by rw [Set.mem_Iio, hQz]; exact hrt)))
        (hQcont.continuousAt.preimage_mem_nhds
          (isOpen_Ioi.mem_nhds (by rw [Set.mem_Ioi, hQz]; linarith))))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hmemN
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨hPw, hQw1, hQw2⟩ := hball w (Metric.mem_ball.mpr hw)
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio] at hPw hQw1 hQw2
  have hncw : ¬Collinear3 u0 u1 w := fun hcol => by
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hwv).1 hcol
    have hdot : ∀ f : V3, f ⬝ᵥ f3 = 0 → (w - u0) ⬝ᵥ f = 0 := fun f hf => by
      rw [hc, hax, ← inner_eq_dot, real_inner_smul_left, real_inner_smul_left, inner_eq_dot,
        dotProduct_comm, hf, mul_zero, mul_zero]
    have hP0 : P w = 0 := by dsimp only [P]; rw [hdot f1 hon13, hdot f2 hon23]; ring
    linarith
  have hPne : 0 < P w := by linarith
  set Θ := Real.arctan (Q w / P w)
  have hΘbound : |Θ| < μ := by
    have hquot : |Q w / P w| < Real.tan μ := by
      rw [abs_div, abs_of_pos hPne]
      calc |Q w| / P w < (ρz / 2) * Real.tan μ / P w :=
            div_lt_div_of_pos_right (abs_lt.mpr ⟨hQw2, hQw1⟩) hPne
        _ ≤ Real.tan μ := by
            rw [div_le_iff₀ hPne, mul_comm]; exact mul_le_mul_of_nonneg_left hPw.le htanpos.le
    have hmI : μ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hμhalf⟩
    rw [abs_lt] at hquot ⊢
    exact ⟨by rw [← Real.arctan_tan hmI.1 hmI.2, ← Real.arctan_neg]; exact Real.arctan_lt_arctan_iff.2 hquot.1,
      by rw [← Real.arctan_tan hmI.1 hmI.2]; exact Real.arctan_lt_arctan_iff.2 hquot.2⟩
  have hΘlo : A < θ₀ + Θ ∧ 0 < θ₀ + Θ := by
    rw [abs_lt] at hΘbound; dsimp only [μ] at hΘbound
    exact ⟨by linarith [hm_le.1], by linarith [hm_le.2.2.1]⟩
  have hΘhi : θ₀ + Θ < B ∧ θ₀ + Θ < 2 * Real.pi := by
    rw [abs_lt] at hΘbound; dsimp only [μ] at hΘbound
    exact ⟨by linarith [hm_le.2.1], by linarith [hm_le.2.2.2.1]⟩
  set N := Real.sqrt (P w ^ 2 + Q w ^ 2)
  have hNpos : 0 < N := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hPne) (sq_nonneg _))
  have hroot : P w * Real.sqrt (1 + (Q w / P w) ^ 2) = N := by
    calc P w * Real.sqrt (1 + (Q w / P w) ^ 2)
        = Real.sqrt (P w ^ 2) * Real.sqrt (1 + (Q w / P w) ^ 2) := by rw [Real.sqrt_sq hPne.le]
      _ = Real.sqrt (P w ^ 2 * (1 + (Q w / P w) ^ 2)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = N := by congr 1; field_simp
  have hΘexp : (N : ℂ) * Complex.exp ((Θ : ℝ) * Complex.I) = (P w : ℂ) + (Q w : ℂ) * Complex.I := by
    have hcos : N * Real.cos Θ = P w := by
      dsimp only [Θ]
      rw [Real.cos_arctan, mul_one_div, div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne',
        ← hroot, mul_comm]
    have hsin : N * Real.sin Θ = Q w := by
      dsimp only [Θ]
      rw [Real.sin_arctan, ← hroot]; field_simp
    rw [Complex.exp_mul_I, mul_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_mul, hcos, ← mul_assoc, ← Complex.ofReal_mul, hsin]
  have hNzOf : N = ‖zOf f1 f2 (w - u0)‖ := by
    have hid : P w ^ 2 + Q w ^ 2 = ((w - u0) ⬝ᵥ f1) ^ 2 + ((w - u0) ⬝ᵥ f2) ^ 2 := by
      simp only [P, Q]
      linear_combination (((w - u0) ⬝ᵥ f1) ^ 2 + ((w - u0) ⬝ᵥ f2) ^ 2) * hcunit
    rw [show N = Real.sqrt (P w ^ 2 + Q w ^ 2) from rfl, hid, Complex.norm_def,
      Complex.normSq_apply, pa18w4_zOf_re, pa18w4_zOf_im]
    congr 1; ring
  have hNcn : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  have hcomb : Complex.exp (((ψ + azim u0 u1 v w : ℝ) : ℂ) * Complex.I) * conj e₀ =
      Complex.exp ((Θ : ℝ) * Complex.I) := by
    refine mul_left_cancel₀ hNcn ?_
    rw [hΘexp, hrot w, key w hncw, ← hNzOf, mul_assoc]
  have hcore : Complex.exp (((azim u0 u1 v w : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((θ₀ + Θ : ℝ) : ℂ) * Complex.I) := by
    have hconj : conj e₀ = Complex.exp ((-((ψ + θ₀ : ℝ)) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]; congr 1
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, Complex.conj_I]; ring
    have h1 := congrArg (· * Complex.exp (((θ₀ : ℝ) : ℂ) * Complex.I)) hcomb
    simp only [hconj, ← Complex.exp_add] at h1
    convert h1 using 2 <;> (push_cast; ring)
  have heq := angle_eq_of_exp_eq (azim_nonneg u0 u1 v w) (azim_lt_two_pi u0 u1 v w)
    hΘlo.2.le hΘhi.2 hcore
  exact ⟨hncw, heq ▸ hΘlo.1, heq ▸ hΘhi.1⟩

private theorem pa18w4_isOpen_wedge (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1) :
    IsOpen (wedge u0 u1 v1 v2) :=
  Metric.isOpen_iff.2 fun w hw => by
    obtain ⟨ε, hε, hball⟩ := pa18w4_azim_loc u0 u1 v1 w h1 hw.1 hw.2.1
      (azim_lt_two_pi u0 u1 v1 w) 0 (azim u0 u1 v1 v2) hw.2.1 hw.2.2
    exact ⟨ε, hε, fun m hm => hball m (Metric.mem_ball.mp hm)⟩

private theorem pa18w4_isOpen_compl_wedgeGe (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1) :
    IsOpen ((Set.univ : Set V3) \ wedgeGe u0 u1 v1 v2) :=
  Metric.isOpen_iff.2 fun w hw => by
    have hw' : ¬(0 ≤ azim u0 u1 v1 w ∧ azim u0 u1 v1 w ≤ azim u0 u1 v1 v2) := hw.2
    have hgt : azim u0 u1 v1 v2 < azim u0 u1 v1 w :=
      not_le.mp fun hle => hw' ⟨azim_nonneg u0 u1 v1 w, hle⟩
    have hnc : ¬Collinear3 u0 u1 w := fun hcol => by
      have hz0 : azim u0 u1 v1 w = 0 := by
        simp only [azim, Or.inr hcol, ↓reduceIte]
      linarith [azim_nonneg u0 u1 v1 v2]
    obtain ⟨ε, hε, hball⟩ := pa18w4_azim_loc u0 u1 v1 w h1 hnc
      (lt_of_le_of_lt (azim_nonneg u0 u1 v1 v2) hgt) (azim_lt_two_pi u0 u1 v1 w)
      (azim u0 u1 v1 v2) (2 * Real.pi) hgt (azim_lt_two_pi u0 u1 v1 w)
    exact ⟨ε, hε, fun m hm => ⟨Set.mem_univ m, fun hcon =>
      (hball m (Metric.mem_ball.mp hm)).2.1.not_ge hcon.2⟩⟩

private theorem pa18w4_affGe_affGt {u0 u1 v x : V3} (hv : ¬Collinear3 u0 u1 v)
    (hx : x ∈ affGe ({u0, u1} : Set V3) ({v} : Set V3))
    (hline : x ∉ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3)) :
    x ∈ affGt ({u0, u1} : Set V3) ({v} : Set V3) := by
  obtain ⟨f, hfin, hvec, hsgn, hone⟩ := hx
  obtain ⟨h01, h0v, h1v⟩ := pa18_notCollinear3_ne hv
  by_cases hfv : f v = 0
  · exfalso; apply hline
    have hF := pa18_toFinset3 h01 h0v h1v hfin
    rw [hF, Finset.sum_insert (by simp [h01, h0v]), Finset.sum_insert (by simp [h1v]),
      Finset.sum_singleton] at hone hvec
    rw [hfv, zero_smul, add_zero] at hvec
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨f u1, ?_⟩
    rw [AffineMap.lineMap_apply_module, hvec, show f u0 = 1 - f u1 by linarith]
  · refine ⟨f, hfin, hvec, fun z hz => ?_, hone⟩
    rw [Set.mem_singleton_iff.1 hz]
    exact lt_of_le_of_ne (hsgn v (Set.mem_singleton v)) (Ne.symm hfv)

private theorem pa18w4_swap_via_CFFONNL {V : Set V3} {X : Set V3} {u0 u1 v : V3}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V [u0, u1, v])
    (hX : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (x : V3) (hxX : x ∈ X) (hxaffGt : x ∈ affGt ({u0, u1} : Set V3) ({v} : Set V3))
    (hne : X ≠ ccCell V [u0, u1, v]) :
    X = ccCell V [u1, u0, v] := by
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, v]) hp hs hl'
  have hA : X ∩ ccA0 [u0, u1, v] ≠ ∅ :=
    Set.ne_empty_iff_nonempty.mpr ⟨x, hxX, by simpa [ccA0] using hxaffGt⟩
  have hE : {(ccUh V [u0, u1, v]).getD 0 0, (ccUh V [u0, u1, v]).getD 1 0} ∈ edgeX V X := by
    rwa [e0, e1, pa18_getD3_0, pa18_getD3_1]
  have hcc := CFFONNL (V := V) (ul := [u0, u1, v]) hp hs hl' hX hE hA hne
  rwa [e1, e0, e2, pa18_getD3_1, pa18_getD3_0, pa18_getD3_2] at hcc

/-- HOL `BDXKHTW` (leaf_cell.hl:3984-4166). -/
theorem BDXKHTW {V : Set V3} {X : Set V3} {u0 u1 v1 v2 : V3}
    (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V [u0, u1, v1]) (hl2 : leaf V [u0, u1, v2])
    (hX : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (haz : azim u0 u1 v1 v2 ≠ 0)
    (hy : ∃ y, y ∈ X ∩ wedge u0 u1 v1 v2) :
    X ⊆ wedgeGe u0 u1 v1 v2 := by
  intro x₀ hx₀
  by_contra hx₀out
  obtain ⟨hconv, _, hn1, hn2, p, q, hpw, hqX, hcopq, hpC, hqC⟩ :=
    BDXKHTW_PREP_LEMMA hs hp hl1 hl2 hX he haz hy ⟨x₀, hx₀, hx₀out⟩
  have hdisj : wedge u0 u1 v1 v2 ∩ ((Set.univ : Set V3) \ wedgeGe u0 u1 v1 v2) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t ⟨ht1, _, ht2⟩ =>
      ht2 (WEDGE_SUBSET_WEDGE_GE u0 u1 v1 v2 ht1)
  obtain ⟨x, hxseg, hxW, hxO⟩ := CONNECTED_SEGMENT_NOT_COVERED
    (pa18w4_isOpen_wedge u0 u1 v1 v2 hn1) (pa18w4_isOpen_compl_wedgeGe u0 u1 v1 v2 hn1)
    hpw.2 ⟨Set.mem_univ q, hqX.2⟩ hdisj
  have hxWG : x ∈ wedgeGe u0 u1 v1 v2 := by_contra fun h => hxO ⟨Set.mem_univ x, h⟩
  obtain ⟨v, hncv, hleafv, hxC, hpC', hqC'⟩ :
      ∃ v : V3, ¬Collinear3 u0 u1 v ∧ leaf V [u0, u1, v] ∧
        x ∈ affGe ({u0, u1} : Set V3) ({v} : Set V3) ∧
        p ∉ affGe ({u0, u1} : Set V3) ({v} : Set V3) ∧
        q ∉ affGe ({u0, u1} : Set V3) ({v} : Set V3) := by
    rcases WEDGE_WEDGE_GE u0 u1 v1 v2 hn1 hn2 hxWG with (h | h) | h
    · exact absurd h hxW
    · exact ⟨v1, hn1, hl1, h, fun hp => hpC (Or.inl hp), fun hq => hqC (Or.inl hq)⟩
    · exact ⟨v2, hn2, hl2, h, fun hp => hpC (Or.inr hp), fun hq => hqC (Or.inr hq)⟩
  have hxX : x ∈ X := hconv.segment_subset hpw.1 hqX.1 hxseg
  have hxp : x ≠ p := fun h => hpC' (h ▸ hxC)
  have hxq : x ≠ q := fun h => hqC' (h ▸ hxC)
  obtain ⟨c, d, hc0, hd0, hcd, hxdef⟩ := hxseg
  have hcpos : 0 < c := lt_of_le_of_ne hc0 fun h0 => by
    rw [← h0, zero_smul, zero_add, show d = 1 by linarith, one_smul] at hxdef
    exact hxq hxdef.symm
  have hdpos : 0 < d := lt_of_le_of_ne hd0 fun h0 => by
    rw [← h0, zero_smul, add_zero, show c = 1 by linarith, one_smul] at hxdef
    exact hxp hxdef.symm
  have hxspanpq : x ∈ (affineSpan ℝ ({p, q} : Set V3) : Set V3) :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨d, by
      rw [AffineMap.lineMap_apply_module, show (1 - d : ℝ) = c by linarith, hxdef]⟩
  have hxnotline : x ∉ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) := fun hcon =>
    hcopq (AFF_INTER_IMP_COPLANAR p q u0 u1
      (Set.ne_empty_iff_nonempty.mpr ⟨x, hxspanpq, hcon⟩))
  have hxaffGt : x ∈ affGt ({u0, u1} : Set V3) ({v} : Set V3) :=
    pa18w4_affGe_affGt hncv hxC hxnotline
  have hcontra : ∀ a b : V3, ({a, b} : Set V3) = {u0, u1} →
      leaf V [a, b, v] → X = ccCell V [a, b, v] → False := fun a b hab hlab hXeq => by
    have hset : ({a, b, v} : Set V3) = {u0, u1, v} := by
      ext t; have ht := Set.ext_iff.mp hab t
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto
    have hncab : ¬Collinear3 a b v := fun hcol => hncv (by show Collinear ℝ _; rwa [← hset])
    have hχp : 0 ≤ chiMsb [a, b, v] p := CELL_NN hp hs hlab (hXeq ▸ hpw.1)
    have hχq : 0 ≤ chiMsb [a, b, v] q := CELL_NN hp hs hlab (hXeq ▸ hqX.1)
    have hχx : chiMsb [a, b, v] (c • p + d • q) = 0 := by
      refine AFFINE_IMP_CHI_MSB_0 [a, b, v] _ (by simp) ?_
      rw [pa18_set3, hxdef, hset, show ({u0, u1, v} : Set V3) = {u0, u1} ∪ {v} by
        ext t; simp; tauto]
      exact AFF_GT_SUBSET_AFFINE_HULL _ _ hxaffGt
    rw [CHI_MSB_ADDITIVE [a, b, v] p q c d hcd] at hχx
    obtain ⟨hχp0, hχq0⟩ := ADD_NN_ZERO c d _ _ hcpos hdpos hχp hχq hχx
    have hdim := NOT_COLLINEAR_AFF_DIM2 a b v hncab
    have hmem : ∀ w : V3, chiMsb [a, b, v] w = 0 →
        w ∈ (affineSpan ℝ ({a, b, v} : Set V3) : Set V3) := fun w hw => by
      refine COPLANAR_INSERT w hdim ?_
      convert (CHI_MSB_COPLANAR a b v w).2 hw using 1
      ext t; simp; tauto
    refine hcopq ⟨a, b, v, ?_⟩
    rintro t (ht | ht | ht | ht) <;> rw [ht]
    · exact hmem p hχp0
    · exact hmem q hχq0
    · exact mem_affineSpan ℝ (by rw [hset]; simp)
    · exact mem_affineSpan ℝ (by rw [hset]; simp)
  by_cases hXYc : X = ccCell V [u0, u1, v]
  · exact hcontra u0 u1 rfl hleafv hXYc
  · exact hcontra u1 u0 (by ext t; simp; tauto) (ZASUVOR hp hs hleafv).1
      (pa18w4_swap_via_CFFONNL hp hs hleafv hX he x hxX hxaffGt hXYc)

/-! ### Wedge complements and `EWYBJUA` (leaf_cell.hl:4167-4306) -/

/-- HOL `AZIM_POS_IMP_SUM_2PI_ALT`. -/
theorem AZIM_POS_IMP_SUM_2PI_ALT (a b c d : V3) (h : 0 < azim a b c d) :
    azim a b c d + azim a b d c = 2 * Real.pi := by
  obtain ⟨hnc1, hnc2⟩ := pa18_azim_ne0_ncol h.ne'
  rw [azim_compl hnc1 hnc2]
  simp only [h.ne', ↓reduceIte]; ring

/-- HOL `WEDGE_GE_COMPLEMENT` (leaf_cell.hl:4167-4201). -/
theorem WEDGE_GE_COMPLEMENT (u0 u1 v1 v2 : V3) (h : azim u0 u1 v1 v2 ≠ 0) :
    (Set.univ : Set V3) \ wedgeGe u0 u1 v1 v2 = wedge u0 u1 v2 v1 := by
  obtain ⟨hnc1, hnc2⟩ := pa18_azim_ne0_ncol h
  have hu01 : u1 ≠ u0 := (ne₁₂_of_not_collinear hnc1).symm
  have hsum := AZIM_POS_IMP_SUM_2PI_ALT u0 u1 v1 v2 (lt_of_le_of_ne (azim_nonneg _ _ _ _) h.symm)
  ext x
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, wedgeGe, wedge, Set.mem_ofPred_eq]
  by_cases hcolx : Collinear3 u0 u1 x
  · have hx0 : azim u0 u1 v1 x = 0 := by simp only [azim, Or.inr hcolx, ↓reduceIte]
    exact ⟨fun hc => absurd ⟨by rw [hx0], by rw [hx0]; exact azim_nonneg _ _ _ _⟩ hc,
      fun hc _ => absurd hcolx hc.1⟩
  · constructor
    · intro hcon
      have hgt : azim u0 u1 v1 v2 < azim u0 u1 v1 x :=
        not_le.mp fun hb => hcon ⟨azim_nonneg _ _ _ _, hb⟩
      have hlt := azim_lt_two_pi u0 u1 v1 x
      have hsplit := sum4_azim_fan hu01 hnc1 hnc2 hcolx hgt.le
      exact ⟨hcolx, by linarith, by linarith⟩
    · rintro ⟨-, h3, h4⟩ hmemb
      have hsum2 := AZIM_POS_IMP_SUM_2PI_ALT u0 u1 v2 v1 (by linarith)
      have hsplit := sum4_azim_fan hu01 hnc2 hcolx hnc1 h4.le
      have hsum3 := AZIM_POS_IMP_SUM_2PI_ALT u0 u1 x v1 (by linarith)
      linarith [hmemb.2]

/-- HOL `WEDGE_COMPLEMENT` (leaf_cell.hl:4202-4215). -/
theorem WEDGE_COMPLEMENT (u0 u1 v1 v2 : V3) (h : azim u0 u1 v1 v2 ≠ 0) :
    (Set.univ : Set V3) \ wedge u0 u1 v1 v2 = wedgeGe u0 u1 v2 v1 := by
  have hWGC := WEDGE_GE_COMPLEMENT u0 u1 v2 v1 (pa18_azim_sym2_ne h)
  ext x
  have hiff : x ∈ wedge u0 u1 v1 v2 ↔ x ∉ wedgeGe u0 u1 v2 v1 := by
    rw [← hWGC]; simp
  simp [hiff]

/-- HOL `EWYBJUA` (leaf_cell.hl:4216-4306). -/
theorem EWYBJUA {V : Set V3} {X : Set V3} {u0 u1 v1 v2 : V3}
    (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V [u0, u1, v1]) (hl2 : leaf V [u0, u1, v2])
    (hX : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (haz : azim u0 u1 v1 v2 ≠ 0) :
    X ⊆ wedgeGe u0 u1 v1 v2 ∨ X ⊆ wedgeGe u0 u1 v2 v1 := by
  by_cases hsub : X ⊆ wedgeGe u0 u1 v2 v1
  · exact Or.inr hsub
  · obtain ⟨z, hzX, hz⟩ := Set.not_subset.mp hsub
    have hzw : z ∈ wedge u0 u1 v1 v2 :=
      WEDGE_GE_COMPLEMENT u0 u1 v2 v1 (pa18_azim_sym2_ne haz) ▸ ⟨Set.mem_univ z, hz⟩
    exact Or.inl (BDXKHTW hs hp hl1 hl2 hX he haz ⟨z, hzX, hzw⟩)

end

end Kepler.Text
