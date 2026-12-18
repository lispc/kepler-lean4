module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.Symmetry
public import Kepler.Text.Packing.MarchalCells.Measurability
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Packing.MarchalCells.EventuallyRadial
public import Kepler.Text.Packing.MarchalCells.NullBoundary
public import Kepler.Text.Packing.MarchalCells.QzksykgCover
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Fan.Polytope
public import Kepler.Geom.LuneVolume
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Iterate
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Function.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.List.GetD
public import Kepler.Text.Packing.MarchalCells.AnnulusBoundary

@[expose] public section

/-!
# Marchal Cells: Conic-Cap Positivity and Measurability

Flyspeck source: `packing/marchal3.hl` (lines 2623–3671).
Proves positivity of conic caps intersected with wedges, half-open affine hulls,
and 4-point convex hulls (`CONIC_CAP_WEDGE_EQ_0`, `CONIC_CAP_AFF_GT_EQ_0`,
`CONIC_CAP_INTER_CONVEX_HULL_4_GT_0`), `MEASURABLE_BALL_AFF_GE`, and finite
pair lemmas (`FINITE_LIST_KY_LEMMA_2`, `FINITE_SET_PRODUCT_KY_LEMMA`).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Collinearity, coplanarity, and linear independence -/

private theorem p15_span_triple {x p q y : V3} {c h : ℝ}
    (hy : y = x + c • (q - x) + h • (p - x)) :
    y ∈ (affineSpan ℝ ({x, p, q} : Set V3) : Set V3) := by
  have hxS : x ∈ affineSpan ℝ ({x, p, q} : Set V3) := mem_affineSpan ℝ (by simp)
  have hd3 := Submodule.smul_mem _ c (AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (by simp : q ∈ _)) hxS)
  have hd4 := Submodule.smul_mem _ h (AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (by simp : p ∈ _)) hxS)
  rw [show y = h • (p - x) +ᵥ (c • (q - x) +ᵥ x) by rw [hy, vadd_eq_add, vadd_eq_add]; abel]
  exact AffineSubspace.vadd_mem_of_mem_direction hd4 (AffineSubspace.vadd_mem_of_mem_direction hd3 hxS)

private theorem p15_copl_of_coll {u0 u1 a b : V3} (hc : Collinear3 u0 u1 a) :
    Coplanar ({u0, u1, a, b} : Set V3) := by
  by_cases h01 : u0 = u1
  · subst h01
    have hset : ({u0, u0, a, b} : Set V3) = {u0, a, b} := by ext p; simp
    rw [hset]; exact Kepler.Geom.coplanar_triple u0 a b
  · refine ⟨u0, u1, b, fun p hp => ?_⟩
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · obtain ⟨c, hc'⟩ := (collinear3_iff_smul (w := u1) (v := u0) (Ne.symm h01)).mp hc
      exact p15_span_triple (x := u0) (p := u1) (q := b) (c := 0) (h := c) (by rw [zero_smul, add_zero, ← hc']; abel)
    · exact mem_affineSpan ℝ (by simp)

private theorem p15_coplML {s : Set V3} (h : Coplanar s) : Coplanar ℝ s := by
  obtain ⟨u, v, w, hsub⟩ := h
  have hdir : vectorSpan ℝ s ≤ Submodule.span ℝ ({u - v, w - v} : Set V3) := by
    have hstep : ∀ z ∈ s, z - v ∈ Submodule.span ℝ ({u - v, w - v} : Set V3) := fun z hz => by
      refine affineSpan_induction (h := hsub hz) ?_ ?_
      · rintro p (rfl | rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · simp
        · exact Submodule.subset_span (by simp)
      · intro c u' v' w' hu' hv' hw'
        rw [show (c • (u' -ᵥ v') +ᵥ w') - v = c • ((u' - v) - (v' - v)) + (w' - v) by
          rw [vadd_eq_add, vsub_eq_sub]; module]
        exact add_mem (Submodule.smul_mem _ c (sub_mem hu' hv')) hw'
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rw [show (x -ᵥ y : V3) = (x - v) - (y - v) by rw [vsub_eq_sub]; abel]
    exact sub_mem (hstep x hx) (hstep y hy)
  rw [coplanar_iff_finrank_le_two]
  have h2 := finrank_span_finset_le_card (R := ℝ) ({u - v, w - v} : Finset V3)
  have hc : ({u - v, w - v} : Finset V3).card ≤ 2 := Finset.card_le_two
  have hco : (({u - v, w - v} : Finset V3) : Set V3) = {u - v, w - v} := by simp
  rw [Set.finrank, hco] at h2
  exact (Submodule.finrank_mono hdir).trans (h2.trans hc)

private theorem p15_li_of_ncopl {u0 u1 w1 w2 : V3}
    (hcop : ¬ Coplanar ({u0, u1, w1, w2} : Set V3)) :
    LinearIndependent ℝ ![u1 - u0, w1 - u0, w2 - u0] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : g 0 • (u1 - u0) + g 1 • (w1 - u0) + g 2 • (w2 - u0) = 0 := by
    simpa [Fin.sum_univ_three] using hg
  by_cases h0 : g 0 = 0
  · by_cases h1 : g 1 = 0
    · by_cases h2 : g 2 = 0
      · intro i; fin_cases i <;> assumption
      · rw [h0, h1, zero_smul, zero_smul, zero_add, zero_add] at hsum
        have hw2 : w2 = u0 := sub_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_left h2)
        have hset : ({u0, u1, w1, w2} : Set V3) = {u0, u1, w1} := by ext p; simp [hw2]; tauto
        exact absurd (hset ▸ coplanar_triple u0 u1 w1) hcop
    · rw [h0, zero_smul, zero_add] at hsum
      have hrel : w1 - u0 = (-g 2 / g 1) • (w2 - u0) := by
        have := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsum)
        simpa [inv_smul_smul₀ h1, smul_neg, smul_smul, div_eq_inv_mul] using this
      refine absurd ⟨u0, u1, w2, fun p hp => ?_⟩ hcop
      rcases hp with rfl | rfl | rfl | rfl
      · exact mem_affineSpan ℝ (by simp)
      · exact mem_affineSpan ℝ (by simp)
      · exact p15_span_triple (x := u0) (p := u1) (q := w2) (c := -g 2 / g 1) (h := 0)
          (by rw [zero_smul, add_zero, ← hrel]; abel)
      · exact mem_affineSpan ℝ (by simp)
  · have hrel : u1 - u0 = (-g 1 / g 0) • (w1 - u0) + (-g 2 / g 0) • (w2 - u0) := by
      have hmove : g 0 • (u1 - u0) = -(g 1 • (w1 - u0) + g 2 • (w2 - u0)) :=
        eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hsum)
      have := congrArg ((g 0)⁻¹ • ·) hmove
      simp only [inv_smul_smul₀ h0, smul_neg, smul_add, smul_smul, neg_add] at this
      simpa [div_eq_inv_mul, add_comm] using this
    refine absurd ⟨u0, w1, w2, fun p hp => ?_⟩ hcop
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact p15_span_triple (x := u0) (p := w1) (q := w2) (c := -g 2 / g 0) (h := -g 1 / g 0)
        (by rw [add_assoc, add_comm ((-g 2 / g 0) • _), ← hrel]; abel)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)

/-! ## Bisector point and linear independence in a wedge -/

private theorem p15_coll3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases h : a = x
  · subst h; simp only [sub_self]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
  · rw [collinear3_iff_smul h, collinear3_iff_smul (sub_ne_zero.mpr h)]; simp

private theorem p15_azim_sub_self (x a b c : V3) :
    azim x a b c = azim 0 (a - x) (b - x) (c - x) := by
  unfold azim
  rw [p15_coll3_zero_sub (x := x) (a := a) (b := b), p15_coll3_zero_sub (x := x) (a := a) (b := c)]
  have hpred : AzimSpec x a b c = AzimSpec 0 (a - x) (b - x) (c - x) := funext fun _ => propext (by
    unfold AzimSpec; simp only [sub_zero, sub_ne_zero, dist_eq_norm])
  rw [hpred]

private theorem p15_bisector_exists {v0 v1 w1 w2 : V3}
    (h1 : ¬ Collinear3 v0 v1 w1) (h2 : ¬ Collinear3 v0 v1 w2)
    (h0 : 0 < azim v0 v1 w1 w2) :
    ∃ b : V3, azim v0 v1 w1 b = azim v0 v1 w1 w2 / 2 ∧
      ¬ Collinear3 v0 v1 b ∧ LinearIndependent ℝ ![v1 - v0, w1 - v0, b - v0] := by
  have hv0v1 : v0 ≠ v1 := fun he => h1 (collinear3_of_eq he.symm)
  have hdne : v1 - v0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hv0v1)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v1 - v0) hdne
  have hax : v1 - v0 = dist v1 v0 • f3 := by rw [dist_eq_norm]; exact halign
  have hax0 : v1 - v0 = dist (v1 - v0) 0 • f3 := by rw [dist_eq_norm, sub_zero]; exact halign
  obtain ⟨ψ, r1, -, hr1, -, hz1, -⟩ := azim_frame_spec h1 h2 hon hax (Ne.symm hv0v1)
  set θ := azim v0 v1 w1 w2
  set b : V3 := v0 + Real.cos (ψ + θ / 2) • f1 + Real.sin (ψ + θ / 2) • f2 with hbdef
  have hbv : b - v0 = Real.cos (ψ + θ / 2) • f1 + Real.sin (ψ + θ / 2) • f2 := by rw [hbdef]; abel
  have hdot1 : (b - v0) ⬝ᵥ f1 = Real.cos (ψ + θ / 2) := by
    rw [hbv, ← inner_eq_dot, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_eq_dot, inner_eq_dot, hon.1, ← inner_eq_dot, real_inner_comm, inner_eq_dot, hon.2.2.2.1]; ring
  have hdot2 : (b - v0) ⬝ᵥ f2 = Real.sin (ψ + θ / 2) := by
    rw [hbv, ← inner_eq_dot, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_eq_dot, inner_eq_dot, hon.2.1, hon.2.2.2.1]; ring
  have hzb : zOf f1 f2 (b - v0) = Complex.exp ((ψ + θ / 2 : ℝ) * Complex.I) := by
    show _ + _ * Complex.I = _; rw [hdot1, hdot2, Complex.exp_mul_I]; push_cast; ring
  have hbnc : ¬ Collinear3 0 (v1 - v0) (b - v0) := by
    rw [← zOf_ne_zero_iff (e1 := f1) (e2 := f2) (e3 := f3) hon (by rwa [sub_zero]) hdne,
      sub_zero, hzb]
    exact Complex.exp_ne_zero _
  have haz : azim v0 v1 w1 b = θ / 2 := by
    rw [p15_azim_sub_self v0 v1 w1 b,
      azim_eq_ang_of_frame f1 f2 f3 hon hax0 hdne (fun hc => h1 (p15_coll3_zero_sub.mpr hc)) hbnc, hzb]
    have hdiv : (zOf f1 f2 (w1 - v0))⁻¹ * Complex.exp ((ψ + θ / 2 : ℝ) * Complex.I)
        = ((r1 : ℝ)⁻¹ : ℂ) * Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
      rw [hz1, exp_add_I]
      have hr1c : (r1 : ℂ) ≠ 0 := by exact_mod_cast hr1.ne'
      have hE : Complex.exp ((ψ : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      field_simp
    rw [hdiv, ← Complex.ofReal_inv, ang_ofReal_mul_of_pos (by positivity),
      ang_exp_mul_I (by linarith [azim_nonneg v0 v1 w1 w2]) (by linarith [azim_lt_two_pi v0 v1 w1 w2])]
  refine ⟨b, haz, fun hc => hbnc (p15_coll3_zero_sub.mp hc), ?_⟩
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum : g 0 • (v1 - v0) + g 1 • (w1 - v0) + g 2 • (b - v0) = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have hzax : zOf f1 f2 (v1 - v0) = 0 := by
    show (v1 - v0) ⬝ᵥ f1 + (v1 - v0) ⬝ᵥ f2 * Complex.I = 0
    rw [(axis_perp hax hon).1, (axis_perp hax hon).2]; simp
  have hz : (g 1 : ℂ) * (r1 : ℂ) + (g 2 : ℂ) * Complex.exp ((θ / 2 : ℝ) * Complex.I) = 0 := by
    have h0' := congrArg (fun x => Complex.exp (-(ψ : ℂ) * Complex.I) * zOf f1 f2 x) hsum
    rw [zOf_add, zOf_add, zOf_smul, zOf_smul, zOf_smul, hzax, hzb, show zOf f1 f2 0 = 0 by simp [zOf],
      mul_zero, zero_add, mul_zero, hz1] at h0'
    have hE1 : Complex.exp (-(ψ : ℂ) * Complex.I) * Complex.exp ((ψ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hE2 : Complex.exp (-(ψ : ℂ) * Complex.I) * Complex.exp ((ψ + θ / 2 : ℝ) * Complex.I) =
        Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [mul_add, mul_left_comm, mul_left_comm (Complex.exp _) (r1 : ℂ), hE1, mul_one,
      mul_left_comm, hE2] at h0'
    exact h0'
  have him : g 2 * Real.sin (θ / 2) = 0 := by
    have h4 := congrArg Complex.im hz
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h4
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, Complex.zero_im, zero_mul, zero_add, mul_zero, add_zero, mul_one] at h4
    exact h4
  have hg2 : g 2 = 0 := (mul_eq_zero.mp him).resolve_right
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [azim_lt_two_pi v0 v1 w1 w2])).ne'
  have hg1 : g 1 = 0 := (mul_eq_zero.mp (by
    have hre := congrArg Complex.re hz; rw [hg2] at hre; simpa using hre)).resolve_right hr1.ne'
  rw [hg1, hg2, zero_smul, zero_smul, add_zero, add_zero] at hsum
  have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hdne
  intro i; fin_cases i <;> assumption

/-! ## Affine-box volume positivity -/

private def p15_bvec (u0 u1 w1 w2 : V3) : Fin 3 → V3 := ![u1 - u0, w1 - u0, w2 - u0]

private def p15_comboMap (u0 u1 w1 w2 : V3) : V3 →ₗ[ℝ] V3 where
  toFun v := ∑ i : Fin 3, (WithLp.ofLp v) i • p15_bvec u0 u1 w1 w2 i
  map_add' x y := by simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [WithLp.ofLp_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, Pi.smul_apply, smul_eq_mul]

private theorem p15_comboMap_det {u0 u1 w1 w2 : V3}
    (hli : LinearIndependent ℝ (p15_bvec u0 u1 w1 w2)) :
    LinearMap.det (p15_comboMap u0 u1 w1 w2) ≠ 0 := by
  have hinj : Function.Injective (p15_comboMap u0 u1 w1 w2) := LinearMap.ker_eq_bot.mp <|
    LinearMap.ker_eq_bot'.mpr fun x hx => by
      have hg := (Fintype.linearIndependent_iff.mp hli) (fun i => (WithLp.ofLp x) i) hx
      ext i; exact hg i
  exact (LinearEquiv.isUnit_det'
    (LinearEquiv.ofBijective _ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)).ne_zero

private theorem p15_ne_of_li {u0 u1 w1 w2 : V3}
    (hli : LinearIndependent ℝ (p15_bvec u0 u1 w1 w2)) :
    u0 ≠ u1 ∧ w1 ≠ u0 ∧ w1 ≠ u1 ∧ w2 ≠ u0 ∧ w2 ≠ u1 ∧ w1 ≠ w2 := by
  have hg := Fintype.linearIndependent_iff.mp hli
  have kill : ∀ (v : Fin 3 → ℝ) (i : Fin 3), v i ≠ 0 →
      v 0 • (u1 - u0) + v 1 • (w1 - u0) + v 2 • (w2 - u0) = 0 → False := fun v i hvi h =>
    hvi (hg v (by simpa [Fin.sum_univ_three, p15_bvec] using h) i)
  refine ⟨fun h => kill ![1, 0, 0] 0 (by simp) (by simp [h]),
    fun h => kill ![0, 1, 0] 1 (by simp) (by simp [h]),
    fun h => kill ![1, -1, 0] 0 (by simp) (by simp [h]),
    fun h => kill ![0, 0, 1] 2 (by simp) (by simp [h]),
    fun h => kill ![1, 0, -1] 0 (by simp) (by simp [h]),
    fun h => kill ![0, 1, -1] 1 (by simp) (by simp [h])⟩

private theorem p15_mem_affGt {u0 u1 w1 w2 : V3} {x y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (h1 : u0 ≠ u1) (h2 : w1 ≠ u0) (h3 : w1 ≠ u1) (h4 : w2 ≠ u0) (h5 : w2 ≠ u1) (h6 : w1 ≠ w2) :
    (1 - x - y - z) • u0 + x • u1 + y • w1 + z • w2 ∈
      affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3) := by
  have hfin : (({u0, u1} : Set V3) ∪ {w1, w2}).Finite :=
    ((Set.finite_singleton u1).insert u0).union ((Set.finite_singleton w2).insert w1)
  set f : V3 → ℝ := fun p => if p = u0 then 1 - x - y - z else if p = u1 then x
    else if p = w1 then y else if p = w2 then z else 0
  have hTF : hfin.toFinset = ({u0, u1, w1, w2} : Finset V3) := by
    ext p; simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU0 : u0 ∉ insert u1 (insert w1 ({w2} : Finset V3)) := by simp [h1, h2.symm, h4.symm]
  have hU1 : u1 ∉ insert w1 ({w2} : Finset V3) := by simp [h3.symm, h5.symm]
  have hU2 : w1 ∉ ({w2} : Finset V3) := by simp [h6]
  refine ⟨f, hfin, ?_, ?_, ?_⟩
  · rw [hTF, Finset.sum_insert hU0, Finset.sum_insert hU1, Finset.sum_insert hU2, Finset.sum_singleton]
    simp only [f, h1.symm, h2, h3, h4, h5, h6.symm, ↓reduceIte]; abel
  · rintro w (rfl | rfl) <;> simp [f, h2, h3, h4, h5, h6.symm, hy, hz]
  · rw [hTF, Finset.sum_insert hU0, Finset.sum_insert hU1, Finset.sum_insert hU2, Finset.sum_singleton]
    simp only [f, h1.symm, h2, h3, h4, h5, h6.symm, ↓reduceIte]; ring

private theorem p15_mem_convexHull {u0 u1 w1 w2 : V3} {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hsum : x + y + z < 1) :
    (1 - x - y - z) • u0 + x • u1 + y • w1 + z • w2 ∈
      convexHull ℝ ({u0, u1, w1, w2} : Set V3) := by
  have hσ : 0 < y + z := by linarith
  have hden : 1 - (y + z) ≠ 0 := by linarith
  have hAin : ((1 - x - y - z) / (1 - (y + z))) • u0 + (x / (1 - (y + z))) • u1 ∈
      convexHull ℝ ({u0, u1, w1, w2} : Set V3) :=
    segment_subset_convexHull (by simp) (by simp) ⟨_, _, div_nonneg (by linarith) (by linarith),
      div_nonneg (by linarith) (by linarith), by rw [← add_div, show 1 - x - y - z + x = 1 - (y + z) by ring, div_self hden], rfl⟩
  have hBin : (y / (y + z)) • w1 + (z / (y + z)) • w2 ∈ convexHull ℝ ({u0, u1, w1, w2} : Set V3) :=
    segment_subset_convexHull (by simp) (by simp) ⟨_, _, div_nonneg hy.le hσ.le,
      div_nonneg hz.le hσ.le, by rw [← add_div, div_self hσ.ne'], rfl⟩
  refine (convex_convexHull ℝ _).segment_subset hAin hBin ⟨1 - (y + z), y + z, by linarith, by linarith, by ring, ?_⟩
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hσ.ne', mul_div_cancel₀ _ hσ.ne']; abel

private theorem p15_norm_triple (b1 b2 b3 : V3) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ‖x • b1 + y • b2 + z • b3‖ ≤ x * ‖b1‖ + (y * ‖b2‖ + z * ‖b3‖) := by
  calc ‖x • b1 + y • b2 + z • b3‖
      ≤ ‖x • b1‖ + (‖y • b2‖ + ‖z • b3‖) := by
        rw [add_assoc]; exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ = x * ‖b1‖ + (y * ‖b2‖ + z * ‖b3‖) := by
        simp [norm_smul, abs_of_pos hx, abs_of_pos hy, abs_of_pos hz]

private theorem p15_mem_of_good {u0 u1 w1 w2 v : V3} {r a : ℝ}
    (h1 : u0 ≠ u1) (h2 : w1 ≠ u0) (h3 : w1 ≠ u1) (h4 : w2 ≠ u0) (h5 : w2 ≠ u1) (h6 : w1 ≠ w2)
    (hx0 : 0 < (WithLp.ofLp v) 0) (hy0 : 0 < (WithLp.ofLp v) 1) (hz0 : 0 < (WithLp.ofLp v) 2)
    (hC1 : (WithLp.ofLp v) 0 * dist u0 u1 > (WithLp.ofLp v) 1 * dist u0 w1 + (WithLp.ofLp v) 2 * dist u0 w2)
    (hC2 : (WithLp.ofLp v) 0 * dist u0 u1 * (1 - a) > (1 + a) * ((WithLp.ofLp v) 1 * dist u0 w1 + (WithLp.ofLp v) 2 * dist u0 w2))
    (hball : ‖p15_comboMap u0 u1 w1 w2 v‖ < r) (hsum : (WithLp.ofLp v) 0 + (WithLp.ofLp v) 1 + (WithLp.ofLp v) 2 < 1) :
    u0 + p15_comboMap u0 u1 w1 w2 v ∈ conicCap u0 u1 r a ∩ affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3) ∧
    u0 + p15_comboMap u0 u1 w1 w2 v ∈ conicCap u0 u1 r a ∩ convexHull ℝ ({u0, u1, w1, w2} : Set V3) := by
  set x := (WithLp.ofLp v) 0; set y := (WithLp.ofLp v) 1; set z := (WithLp.ofLp v) 2
  have hD : 0 < dist u0 u1 := dist_pos.mpr h1
  have hδlow : ∀ w : V3, -(dist u0 w * dist u0 u1) ≤ (w - u0) ⬝ᵥ (u1 - u0) := fun w => by
    have hcs : |(w - u0) ⬝ᵥ (u1 - u0)| ≤ dist u0 w * dist u0 u1 := by
      rw [← inner_eq_dot, ← dist_comm w u0, ← dist_comm u1 u0, dist_eq_norm, dist_eq_norm]
      exact abs_real_inner_le_norm _ _
    linarith [neg_abs_le ((w - u0) ⬝ᵥ (u1 - u0))]
  have h11 : (u1 - u0) ⬝ᵥ (u1 - u0) = dist u0 u1 * dist u0 u1 := by
    show (u1 - u0 : V3) ⬝ᵥ (u1 - u0 : V3) = _
    rw [← norm_sq_eq_dot, pow_two, ← dist_eq_norm, dist_comm]
  have hcmb : p15_comboMap u0 u1 w1 w2 v = x • (u1 - u0) + y • (w1 - u0) + z • (w2 - u0) := by
    dsimp only [p15_comboMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [Fin.sum_univ_three]; simp [p15_bvec, x, y, z]
  have hdoteq : (p15_comboMap u0 u1 w1 w2 v) ⬝ᵥ (u1 - u0) =
      x * (dist u0 u1 * dist u0 u1) + y * ((w1 - u0) ⬝ᵥ (u1 - u0)) + z * ((w2 - u0) ⬝ᵥ (u1 - u0)) := by
    rw [hcmb, ← inner_eq_dot, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, inner_eq_dot, inner_eq_dot, inner_eq_dot, h11]
  have hnormUB : ‖p15_comboMap u0 u1 w1 w2 v‖ ≤ x * dist u0 u1 + (y * dist u0 w1 + z * dist u0 w2) := by
    simpa [hcmb, norm_sub_rev, dist_eq_norm] using p15_norm_triple (u1 - u0) (w1 - u0) (w2 - u0) hx0 hy0 hz0
  have hδ1ge : -(y * dist u0 w1 * dist u0 u1) ≤ y * ((w1 - u0) ⬝ᵥ (u1 - u0)) := by nlinarith [hδlow w1]
  have hδ2ge : -(z * dist u0 w2 * dist u0 u1) ≤ z * ((w2 - u0) ⬝ᵥ (u1 - u0)) := by nlinarith [hδlow w2]
  have hconemem : u0 + p15_comboMap u0 u1 w1 w2 v ∈ rconeGt u0 u1 a := by
    show (u0 + p15_comboMap u0 u1 w1 w2 v - u0) ⬝ᵥ (u1 - u0) >
      dist (u0 + p15_comboMap u0 u1 w1 w2 v) u0 * dist u1 u0 * a
    rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left, dist_comm u1 u0]
    by_cases ha0 : 0 ≤ a
    · nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnormUB hD.le) ha0]
    · have hR : ‖p15_comboMap u0 u1 w1 w2 v‖ * dist u0 u1 * a ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) hD.le) (le_of_not_ge ha0)
      nlinarith [mul_pos hD (show 0 < x * dist u0 u1 - y * dist u0 w1 - z * dist u0 w2 by linarith)]
  have hcap : u0 + p15_comboMap u0 u1 w1 w2 v ∈ conicCap u0 u1 r a :=
    ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left]; exact hball.le), hconemem⟩
  have hqform : u0 + p15_comboMap u0 u1 w1 w2 v = (1 - x - y - z) • u0 + x • u1 + y • w1 + z • w2 := by
    rw [hcmb]; module
  exact ⟨⟨hcap, hqform ▸ p15_mem_affGt hy0 hz0 h1 h2 h3 h4 h5 h6⟩,
    ⟨hcap, hqform ▸ p15_mem_convexHull hx0 hy0 hz0 hsum⟩⟩

private theorem p15_box_pos {u0 u1 w1 w2 : V3} {r a : ℝ} (hr : 0 < r) (ha : a < 1)
    (hli : LinearIndependent ℝ (p15_bvec u0 u1 w1 w2)) :
    0 < volume.real (conicCap u0 u1 r a ∩ affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3)) ∧
    0 < volume.real (conicCap u0 u1 r a ∩ convexHull ℝ ({u0, u1, w1, w2} : Set V3)) := by
  obtain ⟨hu0u1, hw1u0, hw1u1, hw2u0, hw2u1, hw1w2⟩ := p15_ne_of_li hli
  have hD : 0 < dist u0 u1 := dist_pos.mpr hu0u1
  have hE : 0 < dist u0 w1 := dist_pos.mpr (Ne.symm hw1u0)
  have hF : 0 < dist u0 w2 := dist_pos.mpr (Ne.symm hw2u0)
  have hκ_ex : ∃ κ : ℝ, 0 < κ ∧ κ * dist u0 u1 > dist u0 w1 + dist u0 w2 ∧
      κ * dist u0 u1 * (1 - a) > (1 + a) * (dist u0 w1 + dist u0 w2) := by
    set D := dist u0 u1; set S := dist u0 w1 + dist u0 w2
    by_cases h1a : 0 < 1 + a
    · refine ⟨(2 * ((1 + a) * S) + (1 - a) * (D + 2 * S)) / ((1 - a) * D),
        div_pos (by nlinarith) (by nlinarith), ?_, ?_⟩
      · have hT : (1 - a) * D ≠ 0 := by nlinarith
        have h1 : S * (1 - a) < (2 * ((1 + a) * S) + (1 - a) * (D + 2 * S)) / ((1 - a) * D) * D * (1 - a) := by
          rw [mul_assoc, mul_comm D (1 - a), div_mul_cancel₀ _ hT]; nlinarith
        exact lt_of_mul_lt_mul_right h1 (by linarith)
      · rw [mul_assoc, mul_comm D (1 - a), div_mul_cancel₀ _ (by nlinarith)]; nlinarith
    · refine ⟨(D + S) / D, div_pos (by linarith) hD, ?_, ?_⟩
      · rw [div_mul_cancel₀ _ hD.ne']; linarith
      · rw [div_mul_cancel₀ _ hD.ne']; nlinarith
  obtain ⟨κ, hκ0, hκ1, hκ2⟩ := hκ_ex
  set P := κ + 2; set Q := κ * dist u0 u1 + dist u0 w1 + dist u0 w2
  have hP : 0 < P := by linarith
  have hQ : 0 < Q := by nlinarith
  set c := min (1 / (2 * P)) (r / (2 * Q))
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hc1 : c * P < 1 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * P)) (r / (2 * Q))) hP.le
    rw [show 1 / (2 * P) * P = 1 / 2 by field_simp] at h1; linarith
  have hc2 : c * Q < r := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * P)) (r / (2 * Q))) hQ.le
    rw [show r / (2 * Q) * Q = r / 2 by field_simp] at h1; linarith
  set vstar : V3 := WithLp.toLp 2 ![c * κ, c, c]
  have hcont : ∀ i : Fin 3, Continuous fun v : V3 => (WithLp.ofLp v) i := fun i =>
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  set G : Set V3 := (fun v : V3 => (WithLp.ofLp v) 0) ⁻¹' Set.Ioi 0 ∩
    (fun v : V3 => (WithLp.ofLp v) 1) ⁻¹' Set.Ioi 0 ∩
    (fun v : V3 => (WithLp.ofLp v) 2) ⁻¹' Set.Ioi 0 ∩
    (fun v : V3 => (WithLp.ofLp v) 0 * dist u0 u1 - ((WithLp.ofLp v) 1 * dist u0 w1 + (WithLp.ofLp v) 2 * dist u0 w2)) ⁻¹' Set.Ioi 0 ∩
    (fun v : V3 => (WithLp.ofLp v) 0 * dist u0 u1 * (1 - a) - (1 + a) * ((WithLp.ofLp v) 1 * dist u0 w1 + (WithLp.ofLp v) 2 * dist u0 w2)) ⁻¹' Set.Ioi 0 ∩
    (fun v : V3 => (WithLp.ofLp v) 0 + (WithLp.ofLp v) 1 + (WithLp.ofLp v) 2) ⁻¹' Set.Ioo 0 1 ∩
    (p15_comboMap u0 u1 w1 w2) ⁻¹' Metric.ball 0 r
  have hGopen : IsOpen G := by
    have hc0c : Continuous fun v : V3 => (WithLp.ofLp v) 0 * dist u0 u1 := (hcont 0).mul continuous_const
    have hc1c : Continuous fun v : V3 => (WithLp.ofLp v) 1 * dist u0 w1 := (hcont 1).mul continuous_const
    have hc2c : Continuous fun v : V3 => (WithLp.ofLp v) 2 * dist u0 w2 := (hcont 2).mul continuous_const
    exact ((((((isOpen_Ioi.preimage (hcont 0)).inter (isOpen_Ioi.preimage (hcont 1))).inter
      (isOpen_Ioi.preimage (hcont 2))).inter (isOpen_Ioi.preimage (hc0c.sub (hc1c.add hc2c)))).inter
      (isOpen_Ioi.preimage ((hc0c.mul continuous_const).sub (continuous_const.mul (hc1c.add hc2c))))).inter
      (isOpen_Ioo.preimage (((hcont 0).add (hcont 1)).add (hcont 2)))).inter
      (Metric.isOpen_ball.preimage (LinearMap.continuous_of_finiteDimensional _))
  have hvG : vstar ∈ G := by
    simp only [G, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo, sub_pos,
      Metric.mem_ball, dist_zero_right, vstar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨⟨⟨⟨⟨⟨mul_pos hc0 hκ0, hc0⟩, hc0⟩, by nlinarith⟩, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩
    have hcmbv : p15_comboMap u0 u1 w1 w2 (WithLp.toLp 2 ![c * κ, c, c]) =
        (c * κ) • (u1 - u0) + c • (w1 - u0) + c • (w2 - u0) := by
      dsimp only [p15_comboMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [Fin.sum_univ_three]; simp [p15_bvec]
    have hnb := p15_norm_triple (u1 - u0) (w1 - u0) (w2 - u0) (mul_pos hc0 hκ0) hc0 hc0
    rw [norm_sub_rev u1 u0, norm_sub_rev w1 u0, norm_sub_rev w2 u0,
      ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at hnb
    rw [hcmbv]; nlinarith
  obtain ⟨ε, hε0, hεsub⟩ := Metric.isOpen_iff.mp hGopen vstar hvG
  have hposB : 0 < volume.real (Metric.ball vstar ε) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (IsOpen.measure_pos volume Metric.isOpen_ball ⟨vstar, Metric.mem_ball_self hε0⟩).ne'
      measure_ball_lt_top.ne
  have hposI : 0 < volume.real ((fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε) := by
    rw [show (fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε =
      (fun p : V3 => u0 + p) '' (p15_comboMap u0 u1 w1 w2 '' Metric.ball vstar ε) by rw [← Set.image_comp]; rfl,
      volume_real_add_left u0, Measure.real_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ← Measure.real_def]
    exact mul_pos (abs_pos.mpr (p15_comboMap_det hli)) hposB
  have hgood : ∀ v ∈ Metric.ball vstar ε,
      u0 + p15_comboMap u0 u1 w1 w2 v ∈ conicCap u0 u1 r a ∩ affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3) ∧
      u0 + p15_comboMap u0 u1 w1 w2 v ∈ conicCap u0 u1 r a ∩ convexHull ℝ ({u0, u1, w1, w2} : Set V3) := fun v hv => by
    have hmem := hεsub hv
    simp only [G, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo, sub_pos,
      Metric.mem_ball, dist_zero_right] at hmem
    obtain ⟨⟨⟨⟨⟨⟨hx0, hy0⟩, hz0⟩, hC1⟩, hC2⟩, ⟨_, hsum⟩⟩, hball⟩ := hmem
    exact p15_mem_of_good hu0u1 hw1u0 hw1u1 hw2u0 hw2u1 hw1w2 hx0 hy0 hz0 hC1 hC2 hball hsum
  have hTfin : ∀ T : Set V3, T ⊆ Metric.closedBall u0 r → volume T ≠ ⊤ := fun T hT =>
    ((measure_mono fun p hp => Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp (hT hp)])).trans_lt
      (measure_ball_lt_top (x := u0) (r := r + 1))).ne
  have hfinI : volume ((fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε) ≠ ⊤ :=
    hTfin _ (by rintro _ ⟨v, hv, rfl⟩; exact (hgood v hv).1.1.1)
  have hmono : ∀ T : Set V3, T ⊆ Metric.closedBall u0 r →
      ((fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε) ⊆ T →
      0 < volume.real T := fun T hT hsub =>
    lt_of_lt_of_le hposI (by rw [Measure.real_def, Measure.real_def]; exact (ENNReal.toReal_le_toReal hfinI (hTfin T hT)).mpr (measure_mono hsub))
  exact ⟨hmono _ (Set.inter_subset_left.trans Set.inter_subset_left) (by rintro _ ⟨v, hv, rfl⟩; exact (hgood v hv).1),
    hmono _ (Set.inter_subset_left.trans Set.inter_subset_left) (by rintro _ ⟨v, hv, rfl⟩; exact (hgood v hv).2)⟩

/-! ## marchal3.hl:2623–3671: conic caps, measurability, pair calculus -/

/-- marchal3.hl:2623 `CONIC_CAP_WEDGE_EQ_0`. -/
theorem CONIC_CAP_WEDGE_EQ_0 (v0 v1 : V3) (a r : ℝ) (w1 w2 : V3) (ha : a < 1) (hr : 0 < r)
    (h : volume.real (conicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) = 0) :
    Coplanar ℝ ({v0, v1, w1, w2} : Set V3) := by
  by_contra hcop
  have hcopG : ¬ Coplanar ({v0, v1, w1, w2} : Set V3) := fun hc => hcop (p15_coplML hc)
  have h1 : ¬ Collinear3 v0 v1 w1 := fun hc => hcopG (p15_copl_of_coll hc)
  have h2 : ¬ Collinear3 v0 v1 w2 := fun hc => hcopG (by
    have hset : ({v0, v1, w1, w2} : Set V3) = {v0, v1, w2, w1} := by ext p; simp; tauto
    exact hset ▸ p15_copl_of_coll hc)
  have haz_ne : azim v0 v1 w1 w2 ≠ 0 := fun h0 => by
    have hmem := (azim_eq_zero_iff_alt h1 h2).mp h0
    have hzw : v0 ≠ v1 := fun he => h1 (collinear3_of_eq he.symm)
    obtain ⟨c, -, h', hpeq⟩ := (affGt_pair_iff hzw (fun he => h1 (collinear3_pair_left he))
      (fun he => h1 (collinear3_pair_right he))).mp hmem
    refine hcopG ⟨v0, v1, w1, fun p hp => ?_⟩
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact p15_span_triple (x := v0) (p := v1) (q := w1) (c := c) (h := h') (by rw [show p = (p - v0) + v0 by abel, hpeq]; abel)
  have hθ0 : 0 < azim v0 v1 w1 w2 := lt_of_le_of_ne (azim_nonneg v0 v1 w1 w2) haz_ne.symm
  obtain ⟨b, hbz, hbnc, hbli⟩ := p15_bisector_exists h1 h2 hθ0
  have hbw : wedge v0 v1 w1 b = affGt ({v0, v1} : Set V3) ({w1, b} : Set V3) :=
    wedge_eq_affGt h1 hbnc (by linarith) (by linarith [azim_lt_two_pi v0 v1 w1 w2])
  have hsub : wedge v0 v1 w1 b ⊆ wedge v0 v1 w1 w2 := fun y ⟨hnc, hpos, hlt⟩ => ⟨hnc, hpos, by linarith⟩
  have hbox := hbw ▸ (p15_box_pos hr ha hbli).1
  have hBne : volume (conicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) ≠ ⊤ :=
    ((measure_mono fun p hp => Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hp.1.1])).trans_lt
      (measure_ball_lt_top (x := v0) (r := r + 1))).ne
  have hB0 : volume (conicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) = 0 :=
    by_contra fun hB0' => absurd h (ENNReal.toReal_pos hB0' hBne).ne'
  have hA0 : volume (conicCap v0 v1 r a ∩ wedge v0 v1 w1 b) = 0 :=
    le_antisymm ((measure_mono (Set.inter_subset_inter_right _ hsub)).trans hB0.le) bot_le
  exact absurd hbox (by rw [Measure.real_def, hA0]; simp)

/-- marchal3.hl:2657 `CONIC_CAP_AFF_GT_EQ_0`. -/
theorem CONIC_CAP_AFF_GT_EQ_0 (v0 v1 : V3) (a r : ℝ) (w1 w2 : V3) (ha : a < 1) (hr : 0 < r)
    (h : volume.real (conicCap v0 v1 r a ∩ affGt {v0, v1} {w1, w2}) = 0) :
    Coplanar ℝ ({v0, v1, w1, w2} : Set V3) := by
  by_contra hcop
  exact absurd (p15_box_pos hr ha (p15_li_of_ncopl fun hc => hcop (p15_coplML hc))).1 (by rw [h]; exact lt_irrefl 0)

/-- marchal3.hl:2708 `CONIC_CAP_INTER_CONVEX_HULL_4_GT_0`. -/
theorem CONIC_CAP_INTER_CONVEX_HULL_4_GT_0 (u0 u1 w1 w2 : V3) (r a : ℝ) (hr : 0 < r)
    (ha : a < 1) (_ha0 : 0 ≤ a) (hcop : ¬Coplanar ℝ ({u0, u1, w1, w2} : Set V3)) :
    0 < volume.real (conicCap u0 u1 r a ∩ convexHull ℝ {u0, u1, w1, w2}) :=
  (p15_box_pos hr ha (p15_li_of_ncopl fun hc => hcop (p15_coplML hc))).2

private theorem p15_convex_affGe (s t : Set V3) : Convex ℝ (affGe s t) := by
  rintro x ⟨f1, hfin, h1sum, h1pos, h1lin⟩ y ⟨f2, _, h2sum, h2pos, h2lin⟩ a b ha hb hab
  refine ⟨fun w => a * f1 w + b * f2 w, hfin, ?_, fun w hw => add_nonneg (mul_nonneg ha (h1pos w hw)) (mul_nonneg hb (h2pos w hw)), ?_⟩
  · simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, h1sum, h2sum]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1lin, h2lin, mul_one, mul_one, hab]

/-- marchal3.hl:3573 `MEASURABLE_BALL_AFF_GE`. -/
theorem MEASURABLE_BALL_AFF_GE (z : V3) (r : ℝ) (s t : Set V3) :
    NullMeasurableSet (Metric.ball z r ∩ affGe s t) volume :=
  Convex.nullMeasurableSet (μ := volume) ((convex_ball z r).inter (p15_convex_affGe s t))

/-- marchal3.hl:3582 `FINITE_LIST_KY_LEMMA_2`. -/
theorem FINITE_LIST_KY_LEMMA_2 {α : Type*} (s : Set α) (hs : s.Finite) :
    {y : List α | ∃ u0 ∈ s, ∃ u1 ∈ s, y = [u0, u1]}.Finite := by
  have heq : {y : List α | ∃ u0 ∈ s, ∃ u1 ∈ s, y = [u0, u1]} = (fun p : α × α => [p.1, p.2]) '' (s ×ˢ s) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    exact ⟨fun ⟨u0, hu0, u1, hu1, h⟩ => ⟨(u0, u1), ⟨hu0, hu1⟩, h.symm⟩,
      fun ⟨p, ⟨hu0, hu1⟩, h⟩ => ⟨p.1, hu0, p.2, hu1, h.symm⟩⟩
  rw [heq]; exact (hs.prod hs).image _

/-- marchal3.hl:3597 `FINITE_SET_PRODUCT_KY_LEMMA`. -/
theorem FINITE_SET_PRODUCT_KY_LEMMA {α : Type*} (s : Set α) (hs : s.Finite) :
    {e : Set α | ∃ u0 ∈ s, ∃ u1 ∈ s, e = {u0, u1}}.Finite := by
  have heq : {e : Set α | ∃ u0 ∈ s, ∃ u1 ∈ s, e = {u0, u1}} = (fun p : α × α => {p.1, p.2}) '' (s ×ˢ s) := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    exact ⟨fun ⟨u0, hu0, u1, hu1, h⟩ => ⟨(u0, u1), ⟨hu0, hu1⟩, h.symm⟩,
      fun ⟨p, ⟨hu0, hu1⟩, h⟩ => ⟨p.1, hu0, p.2, hu1, h.symm⟩⟩
  rw [heq]; exact (hs.prod hs).image _

end Kepler.Text
