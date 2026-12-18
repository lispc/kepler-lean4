/-
Kepler.Geom.SolidAngle — HOL Light `VOLUME_SOLID_TRIANGLE`
（`Multivariate/flyspeck.ml:5883`）。

目标：
`volume (Metric.ball v0 r ∩ affGt {v0} {v1,v2,v3})
   = ofReal ((dihV v0 v1 v2 v3 + dihV v0 v2 v3 v1 + dihV v0 v3 v1 v2 - π) * r^3 / 3)`
在 `0 < r`、`¬ Coplanar {v0,v1,v2,v3}` 下。

路线（与 HOL 略不同但等价，避免完整的 `AFF_GT_SHUFFLE` 六步分解）：
1. `MEASURABLE_BALL_AFF_GT`：凸集可测。
2. 特殊 `AFF_GT_SHUFFLE`（`s = {0}`）：
   `affGt {v,0} {w1,w2} = affGt {0}{v,w1,w2} ∪ affGt {0}{-v,w1,w2} ∪ affGt {0}{w1,w2}`。
3. `MEASURE_LUNE_DECOMPOSITION`：由 (2) + 中间项零测 + `volume_ball_affGt_simple`。
4. `SOLID_TRIANGLE_CONGRUENT_NEG`：整体取负的等距不变性。
5. 四条 lune 分解（三条绕轴 + 一条把第三个方向取负，
   `dihV 0 v1 v2 (-v3) = π - dihV 0 v1 v2 v3`）线性组合即得结论。
-/

module

public import Kepler.Geom.LuneVolume
public import Kepler.Geom.WedgeVolume
public import Kepler.Geom.Aff
public import Kepler.Geom.Azim
public import Kepler.Geom.Coplanar
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Analysis.Convex.Measure

@[expose] public section

open Classical MeasureTheory
open Module
open scoped Topology Pointwise

noncomputable section

namespace Kepler.Geom

/-! ## Convexity and Measurability (HOL `MEASURABLE_BALL_AFF_GT`, `flyspeck.ml:5637`) -/

/-- HOL `CONVEX_AFF_GT`：`affGt s t` 是凸集。 -/
private theorem convex_affGt (s t : Set V3) : Convex ℝ (affGt s t) := by
  rw [convex_iff_forall_pos]
  intro y hy z hz a b ha hb hab
  obtain ⟨f, hfin, hyeq, hfpos, hfsum⟩ := hy
  obtain ⟨g, hfin', hzeq, hgpos, hgsum⟩ := hz
  rw [Subsingleton.elim hfin' hfin] at hzeq hgsum
  refine ⟨fun w => a * f w + b * g w, hfin, ?_, ?_, ?_⟩
  · rw [hyeq, hzeq, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]
  · exact fun w hw => add_pos (mul_pos ha (hfpos w hw)) (mul_pos hb (hgpos w hw))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hfsum, hgsum, mul_one, mul_one, hab]

/-- HOL `MEASURABLE_BALL_AFF_GT`：球与 `affGt` 之交可测（凸集在有限维空间可测）。 -/
private theorem nullMeasurableSet_ball_inter_affGt (z : V3) (r : ℝ) (s t : Set V3) :
    NullMeasurableSet (Metric.ball z r ∩ affGt s t) volume :=
  ((convex_ball z r).inter (convex_affGt s t)).nullMeasurableSet volume

/-! ## Non-Coplanarity Implies Linear Independence (HOL `NOT_COPLANAR_0_4_IMP_INDEPENDENT`) -/

/-- 由 `a • v1 + b • v2 + c • v3 = 0` 且 `a ≠ 0` 得 `v1 ∈ span{v2,v3}`。 -/
private theorem mem_span_pair_of_combo {v1 v2 v3 : V3} {a b c : ℝ}
    (h : a • v1 + b • v2 + c • v3 = 0) (ha : a ≠ 0) :
    v1 ∈ Submodule.span ℝ ({v2, v3} : Set V3) := by
  have h' : v1 = (-a⁻¹ * b) • v2 + (-a⁻¹ * c) • v3 := by
    have h1 : a • v1 = -(b • v2 + c • v3) := by rw [eq_neg_iff_add_eq_zero, ← h]; abel
    have h2 : v1 = a⁻¹ • -(b • v2 + c • v3) := by
      rw [← h1, smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [h2]; module
  rw [h']
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- 不共面四点 `{0,v1,v2,v3}` 蕴含 `{v1,v2,v3}` 线性无关。 -/
private theorem linearIndependent_of_not_coplanar {v1 v2 v3 : V3}
    (hcop : ¬ Coplanar ({0, v1, v2, v3} : Set V3)) :
    LinearIndependent ℝ ![v1, v2, v3] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra h
  simp only [not_forall] at h
  obtain ⟨i, hi⟩ := h
  have hg' : g 0 • v1 + g 1 • v2 + g 2 • v3 = 0 := by simpa [Fin.sum_univ_three] using hg
  have cop_of_mem : ∀ (a b c : V3), ({0, v1, v2, v3} : Set V3) = {0, a, b, c} →
      a ∈ Submodule.span ℝ ({b, c} : Set V3) → Coplanar ({0, v1, v2, v3} : Set V3) := by
    intro a b c hset ha
    have ha' : a ∈ (affineSpan ℝ ({0, b, c} : Set V3) : Set V3) := by
      rw [affineSpan_insert_zero]; exact ha
    refine ⟨0, b, c, fun p hp => ?_⟩
    rw [hset] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact ha'
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
  apply hcop
  fin_cases i
  · exact cop_of_mem v1 v2 v3 rfl (mem_span_pair_of_combo hg' hi)
  · have hrel : g 1 • v2 + g 0 • v1 + g 2 • v3 = 0 := by rw [← hg']; abel
    exact cop_of_mem v2 v1 v3 (by ext p; simp; tauto) (mem_span_pair_of_combo hrel hi)
  · have hrel : g 2 • v3 + g 0 • v1 + g 1 • v2 = 0 := by rw [← hg']; abel
    exact cop_of_mem v3 v1 v2 (by ext p; simp; tauto) (mem_span_pair_of_combo hrel hi)

/-- 线性无关时线性组合的系数唯一。 -/
private theorem coeff_unique {v1 v2 v3 : V3}
    (hlin : LinearIndependent ℝ ![v1, v2, v3]) {p q r p' q' r' : ℝ}
    (h : p • v1 + q • v2 + r • v3 = p' • v1 + q' • v2 + r' • v3) :
    p = p' ∧ q = q' ∧ r = r' := by
  have hzero : (p - p') • v1 + (q - q') • v2 + (r - r') • v3 = 0 := by
    rw [sub_eq_zero.mpr h |>.symm]; module
  rw [Fintype.linearIndependent_iff] at hlin
  have hg := hlin ![p - p', q - q', r - r'] (by simpa [Fin.sum_univ_three] using hzero)
  exact ⟨sub_eq_zero.mp (by simpa using hg 0),
    sub_eq_zero.mp (by simpa using hg 1),
    sub_eq_zero.mp (by simpa using hg 2)⟩

/-! ## Explicit Characterization of `affGt` When the Source Contains `0` -/

private lemma sum4_eq {M : Type*} [AddCommMonoid M] (g : V3 → M) {a b c d : V3}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ z ∈ ({a, b, c, d} : Finset V3), g z = g a + g b + g c + g d := by
  rw [Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]),
    Finset.sum_singleton, add_assoc, add_assoc, ← add_assoc (g a), ← add_assoc]

private lemma sum3_eq {M : Type*} [AddCommMonoid M] (g : V3 → M) {a b c : V3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ z ∈ ({a, b, c} : Finset V3), g z = g a + g b + g c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, ← add_assoc]

private lemma toFinset_zero_union_triple {a b c : V3}
    (h : ({0} ∪ ({a, b, c} : Set V3)).Finite) :
    h.toFinset = ({0, a, b, c} : Finset V3) := by
  ext z; simp; tauto

private lemma toFinset_pair_zero_union_pair {v w1 w2 : V3}
    (h : ({v, 0} ∪ ({w1, w2} : Set V3)).Finite) :
    h.toFinset = ({v, 0, w1, w2} : Finset V3) := by
  ext z; simp; tauto

private lemma toFinset_zero_union_pair {w1 w2 : V3}
    (h : ({0} ∪ ({w1, w2} : Set V3)).Finite) :
    h.toFinset = ({0, w1, w2} : Finset V3) := by
  ext z; simp; tauto

private lemma toFinset_single_union_triple {v0 v1 v2 v3 : V3}
    (h : ({v0} ∪ ({v1, v2, v3} : Set V3)).Finite) :
    h.toFinset = ({v0, v1, v2, v3} : Finset V3) := by
  ext z; simp; tauto

/-- `affGt {0} {a,b,c}` 的刻画（四点互异）：`0` 系数自由，其余严格正。 -/
private theorem mem_affGt_zero_triple {a b c y : V3}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    y ∈ affGt ({0} : Set V3) {a, b, c} ↔
      ∃ p q r : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ y = p • a + q • b + r • c := by
  constructor
  · rintro ⟨f, hfin, hyeq, hfpos, _⟩
    rw [toFinset_zero_union_triple hfin,
      sum4_eq (fun z => f z • z) ha0.symm hb0.symm hc0.symm hab hac hbc] at hyeq
    exact ⟨f a, f b, f c, hfpos a (by simp), hfpos b (by simp), hfpos c (by simp),
      by simpa using hyeq⟩
  · rintro ⟨p, q, r, hp, hq, hr, rfl⟩
    have hfin : ({0} ∪ ({a, b, c} : Set V3)).Finite :=
      (Set.finite_singleton (0 : V3)).union (((Set.finite_singleton c).insert b).insert a)
    let f : V3 → ℝ := fun z => if z = a then p else if z = b then q else if z = c then r
      else 1 - p - q - r
    refine ⟨f, hfin, ?_, ?_, ?_⟩
    · rw [toFinset_zero_union_triple hfin,
        sum4_eq (fun z => f z • z) ha0.symm hb0.symm hc0.symm hab hac hbc]
      simp [f, ha0.symm, hb0.symm, hc0.symm, hab.symm, hac.symm, hbc.symm]
    · rintro z (rfl | rfl | rfl)
      · simpa [f] using hp
      · simpa [f, hab.symm] using hq
      · simpa [f, hac.symm, hbc.symm] using hr
    · rw [toFinset_zero_union_triple hfin, sum4_eq f ha0.symm hb0.symm hc0.symm hab hac hbc]
      simp [f, ha0.symm, hb0.symm, hc0.symm, hab.symm, hac.symm, hbc.symm]
      ring

/-- `affGt {v,0} {w1,w2}` 的刻画（四点互异）：`v` 系数自由，`w1,w2` 严格正。 -/
private theorem mem_affGt_pair_zero_pair {v w1 w2 y : V3}
    (hv0 : v ≠ 0) (hw10 : w1 ≠ 0) (hw20 : w2 ≠ 0)
    (hvw1 : v ≠ w1) (hvw2 : v ≠ w2) (hw12 : w1 ≠ w2) :
    y ∈ affGt ({v, 0} : Set V3) {w1, w2} ↔
      ∃ p q r : ℝ, 0 < q ∧ 0 < r ∧ y = p • v + q • w1 + r • w2 := by
  constructor
  · rintro ⟨f, hfin, hyeq, hfpos, _⟩
    rw [toFinset_pair_zero_union_pair hfin,
      sum4_eq (fun z => f z • z) hv0 hvw1 hvw2 hw10.symm hw20.symm hw12] at hyeq
    exact ⟨f v, f w1, f w2, hfpos w1 (by simp), hfpos w2 (by simp), by simpa using hyeq⟩
  · rintro ⟨p, q, r, hq, hr, rfl⟩
    have hfin : ({v, 0} ∪ ({w1, w2} : Set V3)).Finite :=
      ((Set.finite_singleton (0 : V3)).insert v).union ((Set.finite_singleton w2).insert w1)
    let f : V3 → ℝ := fun z => if z = v then p else if z = w1 then q else if z = w2 then r
      else 1 - p - q - r
    refine ⟨f, hfin, ?_, ?_, ?_⟩
    · rw [toFinset_pair_zero_union_pair hfin,
        sum4_eq (fun z => f z • z) hv0 hvw1 hvw2 hw10.symm hw20.symm hw12]
      simp [f, hvw1.symm, hvw2.symm, hw10.symm, hw20.symm, hw12.symm]
    · rintro z (rfl | rfl)
      · simpa [f, hvw1.symm] using hq
      · simpa [f, hvw2.symm, hw12.symm] using hr
    · rw [toFinset_pair_zero_union_pair hfin,
        sum4_eq f hv0 hvw1 hvw2 hw10.symm hw20.symm hw12]
      simp [f, hv0.symm, hvw1.symm, hvw2.symm, hw10.symm, hw20.symm, hw12.symm]
      ring

/-- `affGt {0} {w1,w2}` 的刻画（三点互异）：`0` 系数自由，`w1,w2` 严格正。 -/
private theorem mem_affGt_zero_pair {w1 w2 y : V3}
    (hw10 : w1 ≠ 0) (hw20 : w2 ≠ 0) (hw12 : w1 ≠ w2) :
    y ∈ affGt ({0} : Set V3) {w1, w2} ↔
      ∃ q r : ℝ, 0 < q ∧ 0 < r ∧ y = q • w1 + r • w2 := by
  constructor
  · rintro ⟨f, hfin, hyeq, hfpos, _⟩
    rw [toFinset_zero_union_pair hfin,
      sum3_eq (fun z => f z • z) hw10.symm hw20.symm hw12] at hyeq
    exact ⟨f w1, f w2, hfpos w1 (by simp), hfpos w2 (by simp), by simpa using hyeq⟩
  · rintro ⟨q, r, hq, hr, rfl⟩
    have hfin : ({0} ∪ ({w1, w2} : Set V3)).Finite :=
      (Set.finite_singleton (0 : V3)).union ((Set.finite_singleton w2).insert w1)
    let f : V3 → ℝ := fun z => if z = w1 then q else if z = w2 then r else 1 - q - r
    refine ⟨f, hfin, ?_, ?_, ?_⟩
    · rw [toFinset_zero_union_pair hfin,
        sum3_eq (fun z => f z • z) hw10.symm hw20.symm hw12]
      simp [f, hw12.symm, hw10.symm, hw20.symm]
    · rintro z (rfl | rfl)
      · simpa [f] using hq
      · simpa [f, hw12.symm] using hr
    · rw [toFinset_zero_union_pair hfin, sum3_eq f hw10.symm hw20.symm hw12]
      simp [f, hw12.symm, hw10.symm, hw20.symm]
      ring

/-! ## Special `AFF_GT_SHUFFLE` (`s = {0}`) -/

/-- `AFF_GT_SHUFFLE` 在 `s = {0}` 时的特例：
`affGt {v,0} {w1,w2} = affGt {0}{v,w1,w2} ∪ affGt {0}{-v,w1,w2} ∪ affGt {0}{w1,w2}`。 -/
private theorem affGt_insert_zero_shuffle {v w1 w2 : V3}
    (hv0 : v ≠ 0) (hw10 : w1 ≠ 0) (hw20 : w2 ≠ 0)
    (hvw1 : v ≠ w1) (hvw2 : v ≠ w2) (hw12 : w1 ≠ w2)
    (hnvw1 : -v ≠ w1) (hnvw2 : -v ≠ w2) :
    affGt ({v, 0} : Set V3) {w1, w2} =
      affGt ({0} : Set V3) {v, w1, w2} ∪
      affGt ({0} : Set V3) {-v, w1, w2} ∪
      affGt ({0} : Set V3) {w1, w2} := by
  have hnv0 : -v ≠ 0 := neg_ne_zero.mpr hv0
  ext y
  rw [Set.mem_union, Set.mem_union, or_assoc,
    mem_affGt_pair_zero_pair hv0 hw10 hw20 hvw1 hvw2 hw12,
    mem_affGt_zero_triple hv0 hw10 hw20 hvw1 hvw2 hw12,
    mem_affGt_zero_triple hnv0 hw10 hw20 hnvw1 hnvw2 hw12,
    mem_affGt_zero_pair hw10 hw20 hw12]
  constructor
  · rintro ⟨p, q, r, hq, hr, rfl⟩
    rcases lt_trichotomy p 0 with hp | rfl | hp
    · exact Or.inr (Or.inl ⟨-p, q, r, by linarith, hq, hr, by module⟩)
    · exact Or.inr (Or.inr ⟨q, r, hq, hr, by simp⟩)
    · exact Or.inl ⟨p, q, r, hp, hq, hr, rfl⟩
  · rintro (⟨p, q, r, _, hq, hr, rfl⟩ | ⟨p, q, r, _, hq, hr, h⟩ | ⟨q, r, hq, hr, rfl⟩)
    · exact ⟨p, q, r, hq, hr, rfl⟩
    · exact ⟨-p, q, r, hq, hr, by rw [h]; module⟩
    · exact ⟨0, q, r, hq, hr, by simp⟩

/-! ## Null Measure of the Middle Term (2D Cone) -/

private theorem finrank_span_pair_le_two (a b : V3) :
    finrank ℝ (Submodule.span ℝ ({a, b} : Set V3)) ≤ 2 := by
  have h1 := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset V3)
  have hset : (({a, b} : Finset V3) : Set V3) = {a, b} := by simp
  have h2 : ({a, b} : Finset V3).card ≤ 2 := (Finset.card_insert_le a {b}).trans (by simp)
  rw [Set.finrank, hset] at h1
  exact h1.trans h2

private theorem span_pair_ne_top (a b : V3) :
    Submodule.span ℝ ({a, b} : Set V3) ≠ ⊤ := by
  intro h
  have hle := finrank_span_pair_le_two a b
  rw [h, finrank_top, show finrank ℝ V3 = 3 from finrank_euclideanSpace_fin] at hle
  omega

/-- `affGt {0} {w1,w2}` 含于二维子空间 `span{w1,w2}`。 -/
private theorem affGt_zero_pair_subset_span (w1 w2 : V3) :
    affGt ({0} : Set V3) {w1, w2} ⊆
      (Submodule.span ℝ ({w1, w2} : Set V3) : Set V3) := by
  rintro y ⟨f, _, rfl, _, _⟩
  refine Submodule.sum_mem _ fun w hw => ?_
  have hw' : w ∈ ({0} ∪ ({w1, w2} : Set V3) : Set V3) := by simpa using hw
  rcases hw' with rfl | rfl | rfl
  · rw [smul_zero]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- `affGt {0} {w1,w2}` 零测（含于一个真子空间）。 -/
private theorem volume_affGt_zero_pair (w1 w2 : V3) :
    volume (affGt ({0} : Set V3) {w1, w2}) = 0 :=
  measure_mono_null (affGt_zero_pair_subset_span w1 w2)
    (MeasureTheory.Measure.addHaar_submodule volume _ (span_pair_ne_top w1 w2))

/-! ## Distinctness of Four Non-Coplanar Points -/

private theorem not_coplanar_distinct {v1 v2 v3 : V3}
    (hcop : ¬ Coplanar ({0, v1, v2, v3} : Set V3)) :
    v1 ≠ 0 ∧ v2 ≠ 0 ∧ v3 ≠ 0 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 := by
  have cop_of_sub : ∀ {x y z : V3},
      (∀ p ∈ ({0, v1, v2, v3} : Set V3), p ∈ ({x, y, z} : Set V3)) → False :=
    fun h => hcop ((coplanar_triple _ _ _).subset h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => cop_of_sub (x := 0) (y := v2) (z := v3) (by rintro p (rfl | rfl | rfl | rfl) <;> simp [h])
  · exact fun h => cop_of_sub (x := 0) (y := v1) (z := v3) (by rintro p (rfl | rfl | rfl | rfl) <;> simp [h])
  · exact fun h => cop_of_sub (x := 0) (y := v1) (z := v2) (by rintro p (rfl | rfl | rfl | rfl) <;> simp [h])
  · exact fun h => cop_of_sub (x := 0) (y := v1) (z := v3) (by rintro p (rfl | rfl | rfl | rfl) <;> simp [h])
  · exact fun h => cop_of_sub (x := 0) (y := v1) (z := v2) (by rintro p (rfl | rfl | rfl | rfl) <;> simp [h])
  · exact fun h => cop_of_sub (x := 0) (y := v1) (z := v2) (by rintro p (rfl | rfl | rfl | rfl) <;> simp [h])

/-- `¬ Coplanar {0,v1,v2,v3}` 蕴含 `-v1 ∉ {0,v2,v3}`。 -/
private theorem neg_not_mem_of_not_coplanar {v1 v2 v3 : V3}
    (hcop : ¬ Coplanar ({0, v1, v2, v3} : Set V3)) :
    -v1 ≠ 0 ∧ -v1 ≠ v2 ∧ -v1 ≠ v3 := by
  obtain ⟨hv10, _, _, _, _, _⟩ := not_coplanar_distinct hcop
  have hlin := linearIndependent_of_not_coplanar hcop
  rw [Fintype.linearIndependent_iff] at hlin
  refine ⟨neg_ne_zero.mpr hv10, ?_, ?_⟩
  · intro h
    have hrel : (1 : ℝ) • v1 + (1 : ℝ) • v2 + (0 : ℝ) • v3 = 0 := by
      simpa using neg_eq_iff_add_eq_zero.mp h
    have h0 := hlin ![1, 1, 0] (by simpa [Fin.sum_univ_three] using hrel) 0
    norm_num at h0
  · intro h
    have hrel : (1 : ℝ) • v1 + (0 : ℝ) • v2 + (1 : ℝ) • v3 = 0 := by
      simpa using neg_eq_iff_add_eq_zero.mp h
    have h0 := hlin ![1, 0, 1] (by simpa [Fin.sum_univ_three] using hrel) 0
    norm_num at h0

/-! ## Pairwise Disjointness of the Three Octants -/

private theorem disjoint_octants_aux {v1 v2 v3 : V3}
    (hlin : LinearIndependent ℝ ![v1, v2, v3])
    (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) (h3 : v3 ≠ 0)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hn1 : -v1 ≠ 0) (hn12 : -v1 ≠ v2) (hn13 : -v1 ≠ v3) :
    Disjoint (affGt ({0} : Set V3) {v1, v2, v3})
      (affGt ({0} : Set V3) {-v1, v2, v3}) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [mem_affGt_zero_triple h1 h2 h3 h12 h13 h23] at hy1
  rw [mem_affGt_zero_triple hn1 h2 h3 hn12 hn13 h23] at hy2
  obtain ⟨p, q, r, hp, _, _, rfl⟩ := hy1
  obtain ⟨p', q', r', hp', _, _, hy2⟩ := hy2
  obtain ⟨hpp, -, -⟩ := coeff_unique hlin (by rw [hy2]; module :
    p • v1 + q • v2 + r • v3 = (-p') • v1 + q' • v2 + r' • v3)
  linarith

private theorem disjoint_octant_zero {v1 v2 v3 : V3}
    (hlin : LinearIndependent ℝ ![v1, v2, v3])
    (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) (h3 : v3 ≠ 0)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    Disjoint (affGt ({0} : Set V3) {v1, v2, v3})
      (affGt ({0} : Set V3) {v2, v3}) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [mem_affGt_zero_triple h1 h2 h3 h12 h13 h23] at hy1
  rw [mem_affGt_zero_pair h2 h3 h23] at hy2
  obtain ⟨p, q, r, hp, _, _, rfl⟩ := hy1
  obtain ⟨q', r', _, _, hy2⟩ := hy2
  obtain ⟨hpp, -, -⟩ := coeff_unique hlin (by rw [hy2]; simp :
    p • v1 + q • v2 + r • v3 = (0 : ℝ) • v1 + q' • v2 + r' • v3)
  linarith

private theorem disjoint_octant_zero_neg {v1 v2 v3 : V3}
    (hlin : LinearIndependent ℝ ![v1, v2, v3])
    (h2 : v2 ≠ 0) (h3 : v3 ≠ 0) (h23 : v2 ≠ v3)
    (hn1 : -v1 ≠ 0) (hn12 : -v1 ≠ v2) (hn13 : -v1 ≠ v3) :
    Disjoint (affGt ({0} : Set V3) {-v1, v2, v3})
      (affGt ({0} : Set V3) {v2, v3}) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [mem_affGt_zero_triple hn1 h2 h3 hn12 hn13 h23] at hy1
  rw [mem_affGt_zero_pair h2 h3 h23] at hy2
  obtain ⟨p, q, r, hp, _, _, rfl⟩ := hy1
  obtain ⟨q', r', _, _, hy2⟩ := hy2
  have h' : p • (-v1) + q • v2 + r • v3 = (0 : ℝ) • v1 + q' • v2 + r' • v3 := by
    rw [hy2]; simp
  obtain ⟨hpp, -, -⟩ := coeff_unique hlin (by rw [← h']; module :
    (-p) • v1 + q • v2 + r • v3 = (0 : ℝ) • v1 + q' • v2 + r' • v3)
  linarith

/-! ## `MEASURE_LUNE_DECOMPOSITION`（flyspeck.ml:5833） -/

private theorem measure_lune_decomposition {v1 v2 v3 : V3} {r : ℝ}
    (hr : 0 ≤ r) (hcop : ¬ Coplanar ({0, v1, v2, v3} : Set V3)) :
    volume (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v1, v2, v3}) +
      volume (Metric.ball 0 r ∩ affGt ({0} : Set V3) {-v1, v2, v3}) =
      ENNReal.ofReal (dihV 0 v1 v2 v3 * 2 * r ^ 3 / 3) := by
  obtain ⟨h1, h2, h3, h12, h13, h23⟩ := not_coplanar_distinct hcop
  obtain ⟨hn1, hn12, hn13⟩ := neg_not_mem_of_not_coplanar hcop
  have hlin := linearIndependent_of_not_coplanar hcop
  have hshuffle : affGt ({v1, 0} : Set V3) {v2, v3} =
      affGt ({0} : Set V3) {v1, v2, v3} ∪
      affGt ({0} : Set V3) {-v1, v2, v3} ∪
      affGt ({0} : Set V3) {v2, v3} :=
    affGt_insert_zero_shuffle h1 h2 h3 h12 h13 h23 hn12 hn13
  have hwedge : volume (Metric.ball 0 r ∩ affGt ({v1, 0} : Set V3) {v2, v3}) =
      ENNReal.ofReal (dihV 0 v1 v2 v3 * 2 * r ^ 3 / 3) := by
    have h := volume_ball_affGt_simple (z := 0) (w := v1) (w1 := v2) (w2 := v3) hr hcop
    rwa [Set.pair_comm 0 v1] at h
  have hdis12 := disjoint_octants_aux hlin h1 h2 h3 h12 h13 h23 hn1 hn12 hn13
  have hdis1N := disjoint_octant_zero hlin h1 h2 h3 h12 h13 h23
  have hdis2N := disjoint_octant_zero_neg hlin h2 h3 h23 hn1 hn12 hn13
  have hNnull : volume (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v2, v3}) = 0 :=
    measure_mono_null Set.inter_subset_right (volume_affGt_zero_pair v2 v3)
  have hmeas2 : NullMeasurableSet (Metric.ball 0 r ∩ affGt ({0} : Set V3) {-v1, v2, v3}) volume :=
    nullMeasurableSet_ball_inter_affGt 0 r _ _
  have hmeasN : NullMeasurableSet (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v2, v3}) volume :=
    nullMeasurableSet_ball_inter_affGt 0 r _ _
  have haedis12 : AEDisjoint volume
      (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v1, v2, v3})
      (Metric.ball 0 r ∩ affGt ({0} : Set V3) {-v1, v2, v3}) :=
    (hdis12.mono Set.inter_subset_right Set.inter_subset_right).aedisjoint
  have haedis1N : AEDisjoint volume
      (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v1, v2, v3})
      (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v2, v3}) :=
    (hdis1N.mono Set.inter_subset_right Set.inter_subset_right).aedisjoint
  have haedis2N : AEDisjoint volume
      (Metric.ball 0 r ∩ affGt ({0} : Set V3) {-v1, v2, v3})
      (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v2, v3}) :=
    (hdis2N.mono Set.inter_subset_right Set.inter_subset_right).aedisjoint
  have hset : Metric.ball 0 r ∩ affGt ({v1, 0} : Set V3) {v2, v3} =
      (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v1, v2, v3}) ∪
      (Metric.ball 0 r ∩ affGt ({0} : Set V3) {-v1, v2, v3}) ∪
      (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v2, v3}) := by
    rw [hshuffle]; ext y; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
  rw [← hwedge, hset, measure_union₀ hmeasN (AEDisjoint.union_left haedis1N haedis2N),
    hNnull, add_zero, measure_union₀ hmeas2 haedis12]

/-! ## Negation Isometry (HOL `SOLID_TRIANGLE_CONGRUENT_NEG`, `flyspeck.ml:5855`) -/

private theorem volume_image_neg (S : Set V3) :
    volume ((fun x : V3 => -x) '' S) = volume S := by
  have h : (fun x : V3 => -x) '' S = (-1 : ℝ) • S := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, by simp [← hxy]⟩,
      fun ⟨x, hx, hxy⟩ => ⟨x, hx, by simp [← hxy]⟩⟩
  rw [h]
  simp

/-- `volume (ball 0 r ∩ affGt {0}{-a,-b,-c}) = volume (ball 0 r ∩ affGt {0}{a,b,c})`。 -/
private theorem volume_ball_affGt_neg {a b c : V3} {r : ℝ}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    volume (Metric.ball 0 r ∩ affGt ({0} : Set V3) {-a, -b, -c}) =
      volume (Metric.ball 0 r ∩ affGt ({0} : Set V3) {a, b, c}) := by
  have hna0 : -a ≠ 0 := neg_ne_zero.mpr ha0
  have hnb0 : -b ≠ 0 := neg_ne_zero.mpr hb0
  have hnc0 : -c ≠ 0 := neg_ne_zero.mpr hc0
  have hnab : -a ≠ -b := fun h => hab (neg_inj.mp h)
  have hnac : -a ≠ -c := fun h => hac (neg_inj.mp h)
  have hnbc : -b ≠ -c := fun h => hbc (neg_inj.mp h)
  have hset : Metric.ball 0 r ∩ affGt ({0} : Set V3) {-a, -b, -c} =
      (fun x : V3 => -x) '' (Metric.ball 0 r ∩ affGt ({0} : Set V3) {a, b, c}) := by
    ext y
    constructor
    · rintro ⟨hyball, hyO⟩
      rw [mem_affGt_zero_triple hna0 hnb0 hnc0 hnab hnac hnbc] at hyO
      obtain ⟨p, q, s, hp, hq, hs, hyO⟩ := hyO
      refine ⟨-y, ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hyball, ?_⟩, by simp⟩
      rw [mem_affGt_zero_triple ha0 hb0 hc0 hab hac hbc]
      exact ⟨p, q, s, hp, hq, hs, by rw [hyO]; module⟩
    · rintro ⟨x, ⟨hxball, hxO⟩, rfl⟩
      rw [mem_affGt_zero_triple ha0 hb0 hc0 hab hac hbc] at hxO
      obtain ⟨p, q, s, hp, hq, hs, hxO⟩ := hxO
      refine ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hxball, ?_⟩
      rw [mem_affGt_zero_triple hna0 hnb0 hnc0 hnab hnac hnbc]
      exact ⟨p, q, s, hp, hq, hs, by rw [hxO]; module⟩
  rw [hset, volume_image_neg]

/-! ## `dihV 0 v1 v2 (-v3) = π - dihV 0 v1 v2 v3` -/

private theorem arcV_zero_neg (u w : V3) :
    arcV 0 u (-w) = Real.pi - arcV 0 u w := by
  have h1 : arcV 0 u w = Real.arccos (u ⬝ᵥ w / (‖u‖ * ‖w‖)) := by
    simp [arcV, dist_zero_right]
  have h2 : arcV 0 u (-w) = Real.arccos (-(u ⬝ᵥ w / (‖u‖ * ‖w‖))) := by
    simp [arcV, dist_zero_right, norm_neg, WithLp.ofLp_neg, dotProduct_neg, neg_div]
  rw [h1, h2, Real.arccos_neg]

private theorem dihV_zero_neg_right (v1 v2 v3 : V3) :
    dihV 0 v1 v2 (-v3) = Real.pi - dihV 0 v1 v2 v3 := by
  have hb : ((v1 ⬝ᵥ v1) • (-v3) - ((-v3) ⬝ᵥ v1) • v1)
      = -((v1 ⬝ᵥ v1) • v3 - (v3 ⬝ᵥ v1) • v1) := by
    rw [WithLp.ofLp_neg, neg_dotProduct]; module
  simp only [dihV, sub_zero]
  rw [hb]
  exact arcV_zero_neg _ _

/-! ## Negation Preserves Coplanarity -/

private theorem not_coplanar_neg_right {v1 v2 v3 : V3}
    (hcop : ¬ Coplanar ({0, v1, v2, v3} : Set V3)) :
    ¬ Coplanar ({0, v1, v2, -v3} : Set V3) := by
  intro ⟨u, w, x, hsub⟩
  apply hcop
  have h0 : (0 : V3) ∈ (affineSpan ℝ ({u, w, x} : Set V3) : Set V3) := hsub (by simp)
  have hneg3 : -v3 ∈ (affineSpan ℝ ({u, w, x} : Set V3) : Set V3) := hsub (by simp)
  refine ⟨u, w, x, fun p hp => ?_⟩
  rcases hp with rfl | rfl | rfl | h4
  · exact h0
  · exact hsub (by simp)
  · exact hsub (by simp)
  · rw [h4]
    have hdir : v3 -ᵥ (0 : V3) ∈ (affineSpan ℝ ({u, w, x} : Set V3)).direction := by
      simpa using Submodule.neg_mem _ (AffineSubspace.vsub_mem_direction hneg3 h0)
    simpa using AffineSubspace.vadd_mem_of_mem_direction hdir h0

/-! ## Nonnegativity of `dihV` -/

private theorem dihV_nonneg (a b c d : V3) : 0 ≤ dihV a b c d :=
  Real.arccos_nonneg _

/-! ## Translation Reduction for a General Vertex `v0` -/

/-- `affGt {v0} {v1,v2,v3}` 的显式刻画（以 `v0` 为基点，四点互异）。 -/
private theorem mem_affGt_base_triple {v0 v1 v2 v3 y : V3}
    (h10 : v1 ≠ v0) (h20 : v2 ≠ v0) (h30 : v3 ≠ v0)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    y ∈ affGt ({v0} : Set V3) {v1, v2, v3} ↔
      ∃ p q r : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧
        y - v0 = p • (v1 - v0) + q • (v2 - v0) + r • (v3 - v0) := by
  constructor
  · rintro ⟨f, hfin, hyeq, hfpos, hone⟩
    rw [toFinset_single_union_triple hfin,
      sum4_eq (fun z => f z • z) h10.symm h20.symm h30.symm h12 h13 h23] at hyeq
    rw [toFinset_single_union_triple hfin,
      sum4_eq f h10.symm h20.symm h30.symm h12 h13 h23] at hone
    refine ⟨f v1, f v2, f v3, hfpos v1 (by simp), hfpos v2 (by simp), hfpos v3 (by simp), ?_⟩
    have hf0 : f v0 = 1 - f v1 - f v2 - f v3 := by linarith
    rw [hyeq, hf0]
    module
  · rintro ⟨p, q, r, hp, hq, hr, hy⟩
    have hfin : ({v0} ∪ ({v1, v2, v3} : Set V3)).Finite :=
      (Set.finite_singleton v0).union (((Set.finite_singleton v3).insert v2).insert v1)
    let f : V3 → ℝ := fun z => if z = v0 then 1 - p - q - r else if z = v1 then p
      else if z = v2 then q else r
    refine ⟨f, hfin, ?_, ?_, ?_⟩
    · rw [toFinset_single_union_triple hfin,
        sum4_eq (fun z => f z • z) h10.symm h20.symm h30.symm h12 h13 h23]
      simp [f, h10, h20, h30, h12.symm, h13.symm, h23.symm,
        show y = v0 + (p • (v1 - v0) + q • (v2 - v0) + r • (v3 - v0)) by rw [← hy]; abel]
      module
    · rintro z (rfl | rfl | rfl)
      · simpa [f, h10] using hp
      · simpa [f, h20, h12.symm] using hq
      · simpa [f, h30, h13.symm, h23.symm] using hr
    · rw [toFinset_single_union_triple hfin,
        sum4_eq f h10.symm h20.symm h30.symm h12 h13 h23]
      simp [f, h10, h20, h30, h12.symm, h13.symm, h23.symm]
      ring

/-- 平移 `v0` 把 `affGt {v0}{v1,v2,v3}` 化为原点处的 `affGt`。 -/
private theorem affGt_translate {v0 v1 v2 v3 : V3}
    (h10 : v1 ≠ v0) (h20 : v2 ≠ v0) (h30 : v3 ≠ v0)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    affGt ({v0} : Set V3) {v1, v2, v3} =
      (fun y : V3 => v0 + y) '' affGt ({0} : Set V3) {v1 - v0, v2 - v0, v3 - v0} := by
  have h10' : v1 - v0 ≠ 0 := sub_ne_zero.mpr h10
  have h20' : v2 - v0 ≠ 0 := sub_ne_zero.mpr h20
  have h30' : v3 - v0 ≠ 0 := sub_ne_zero.mpr h30
  have h12' : v1 - v0 ≠ v2 - v0 := fun h => h12 (sub_left_inj.mp h)
  have h13' : v1 - v0 ≠ v3 - v0 := fun h => h13 (sub_left_inj.mp h)
  have h23' : v2 - v0 ≠ v3 - v0 := fun h => h23 (sub_left_inj.mp h)
  ext y
  constructor
  · intro hy
    rw [mem_affGt_base_triple h10 h20 h30 h12 h13 h23] at hy
    obtain ⟨p, q, r, hp, hq, hr, hy⟩ := hy
    refine ⟨y - v0, ?_, by abel⟩
    rw [mem_affGt_zero_triple h10' h20' h30' h12' h13' h23']
    exact ⟨p, q, r, hp, hq, hr, hy⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_affGt_zero_triple h10' h20' h30' h12' h13' h23'] at hz
    obtain ⟨p, q, r, hp, hq, hr, hz⟩ := hz
    rw [mem_affGt_base_triple h10 h20 h30 h12 h13 h23]
    exact ⟨p, q, r, hp, hq, hr, by rw [hz]; module⟩

/-- `dihV` 平移不变。 -/
private theorem dihV_sub_self (v0 v1 v2 v3 : V3) :
    dihV v0 v1 v2 v3 = dihV 0 (v1 - v0) (v2 - v0) (v3 - v0) := by
  simp [dihV]

/-- 平移保持共面性。 -/
private theorem coplanar_translate (v0 : V3) {s : Set V3} (h : Coplanar s) :
    Coplanar ((fun y : V3 => v0 + y) '' s) := by
  obtain ⟨u, w, x, hsub⟩ := h
  refine ⟨v0 + u, v0 + w, v0 + x, ?_⟩
  rintro p ⟨q, hq, rfl⟩
  have hspan := AffineSubspace.map_span
    (f := (AffineEquiv.constVAdd ℝ V3 v0).toAffineMap) ({u, w, x} : Set V3)
  have himg : ((AffineEquiv.constVAdd ℝ V3 v0).toAffineMap : V3 → V3) '' ({u, w, x} : Set V3) =
      ({v0 + u, v0 + w, v0 + x} : Set V3) := by
    ext z; simp [AffineEquiv.constVAdd_apply, vadd_eq_add]
  rw [himg] at hspan
  rw [← hspan]
  exact ⟨q, hsub hq, by simp [AffineEquiv.constVAdd_apply, vadd_eq_add]⟩

/-! ## `v0 = 0` Version of `VOLUME_SOLID_TRIANGLE` -/

private theorem volume_solid_triangle_zero {v1 v2 v3 : V3} {r : ℝ}
    (hr : 0 < r) (hcop : ¬ Coplanar ({0, v1, v2, v3} : Set V3)) :
    volume (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v1, v2, v3}) =
      ENNReal.ofReal ((dihV 0 v1 v2 v3 + dihV 0 v2 v3 v1 + dihV 0 v3 v1 v2 - Real.pi)
        * r ^ 3 / 3) := by
  have hrle : 0 ≤ r := le_of_lt hr
  have hcop231 : ¬ Coplanar ({0, v2, v3, v1} : Set V3) := by
    rwa [show ({0, v2, v3, v1} : Set V3) = {0, v1, v2, v3} by ext p; simp; tauto]
  have hcop312 : ¬ Coplanar ({0, v3, v1, v2} : Set V3) := by
    rwa [show ({0, v3, v1, v2} : Set V3) = {0, v1, v2, v3} by ext p; simp; tauto]
  have hcop12n3 : ¬ Coplanar ({0, v1, v2, -v3} : Set V3) := not_coplanar_neg_right hcop
  obtain ⟨hv10, hv20, hv30, _, hv13, _⟩ := not_coplanar_distinct hcop
  obtain ⟨_, hn12, _⟩ := neg_not_mem_of_not_coplanar hcop
  obtain ⟨_, hn2_3, _⟩ := neg_not_mem_of_not_coplanar hcop231
  have hl2 := measure_lune_decomposition (v1 := v2) (v2 := v3) (v3 := v1) hrle hcop231
  have hl3 := measure_lune_decomposition (v1 := v3) (v2 := v1) (v3 := v2) hrle hcop312
  have hl4 := measure_lune_decomposition (v1 := v1) (v2 := v2) (v3 := -v3) hrle hcop12n3
  rw [show ({v2, v3, v1} : Set V3) = {v1, v2, v3} by ext p; simp; tauto,
      show ({-v2, v3, v1} : Set V3) = {v1, -v2, v3} by ext p; simp; tauto] at hl2
  rw [show ({v3, v1, v2} : Set V3) = {v1, v2, v3} by ext p; simp; tauto,
      show ({-v3, v1, v2} : Set V3) = {v1, v2, -v3} by ext p; simp; tauto] at hl3
  have hneg : volume (Metric.ball 0 r ∩ affGt ({0} : Set V3) {-v1, -(-v2), -v3}) =
      volume (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v1, -v2, v3}) :=
    volume_ball_affGt_neg (a := v1) (b := -v2) (c := v3) (r := r) hv10
      (neg_ne_zero.mpr hv20) hv30 (fun hh => hn12 (by rw [hh]; simp)) hv13 hn2_3
  simp only [neg_neg] at hneg
  have hball_ne : volume (Metric.ball (0 : V3) r) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three (0 : V3) r]; finiteness
  have hfin : ∀ S : Set V3, volume (Metric.ball 0 r ∩ S) ≠ ⊤ :=
    fun S => ne_top_of_le_ne_top hball_ne (measure_mono (μ := volume) Set.inter_subset_left)
  set A1 := (volume (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v1, v2, v3})).toReal with hA1
  set A3 := (volume (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v1, -v2, v3})).toReal
  set A4 := (volume (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v1, v2, -v3})).toReal
  set A5 := (volume (Metric.ball 0 r ∩ affGt ({0} : Set V3) {-v1, v2, -v3})).toReal
  have hr2 : A1 + A3 = dihV 0 v2 v3 v1 * 2 * r ^ 3 / 3 := by
    have h := congrArg ENNReal.toReal hl2
    rw [ENNReal.toReal_add (hfin _) (hfin _),
      ENNReal.toReal_ofReal (by have := dihV_nonneg 0 v2 v3 v1; positivity)] at h
    exact h
  have hr3 : A1 + A4 = dihV 0 v3 v1 v2 * 2 * r ^ 3 / 3 := by
    have h := congrArg ENNReal.toReal hl3
    rw [ENNReal.toReal_add (hfin _) (hfin _),
      ENNReal.toReal_ofReal (by have := dihV_nonneg 0 v3 v1 v2; positivity)] at h
    exact h
  have h5 : A5 = A3 := by simp [A5, A3, hneg]
  have h4 : A4 + A5 = (Real.pi - dihV 0 v1 v2 v3) * 2 * r ^ 3 / 3 := by
    have h := congrArg ENNReal.toReal hl4
    rw [ENNReal.toReal_add (hfin _) (hfin _),
      ENNReal.toReal_ofReal (by have := dihV_nonneg 0 v1 v2 (-v3); positivity),
      dihV_zero_neg_right] at h
    exact h
  have hx : A1 = (dihV 0 v1 v2 v3 + dihV 0 v2 v3 v1 + dihV 0 v3 v1 v2 - Real.pi)
      * r ^ 3 / 3 := by
    nlinarith [hr2, hr3, h4, h5]
  rw [← ENNReal.ofReal_toReal (hfin _)]
  exact congrArg ENNReal.ofReal (hA1.symm.trans hx)

/-! ## Final Theorem `VOLUME_SOLID_TRIANGLE` (`flyspeck.ml:5883`) -/

theorem volume_solid_triangle {v0 v1 v2 v3 : V3} {r : ℝ}
    (hr : 0 < r) (hcop : ¬ Coplanar ({v0, v1, v2, v3} : Set V3)) :
    volume (Metric.ball v0 r ∩ affGt ({v0} : Set V3) {v1, v2, v3})
      = ENNReal.ofReal
          ((dihV v0 v1 v2 v3 + dihV v0 v2 v3 v1 + dihV v0 v3 v1 v2 - Real.pi)
            * r ^ 3 / 3) := by
  have himg : (fun y : V3 => v0 + y) '' ({0, v1 - v0, v2 - v0, v3 - v0} : Set V3) =
      ({v0, v1, v2, v3} : Set V3) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with h0 | h1 | h2 | h3
      · rw [h0]; simp
      · rw [h1]; simp
      · rw [h2]; simp
      · rw [h3]; simp
    · intro hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with h0 | h1 | h2 | h3
      · exact ⟨0, by simp, by rw [h0]; simp⟩
      · exact ⟨v1 - v0, by simp, by rw [h1]; abel⟩
      · exact ⟨v2 - v0, by simp, by rw [h2]; abel⟩
      · exact ⟨v3 - v0, by simp, by rw [h3]; abel⟩
  have hcop0 : ¬ Coplanar ({0, v1 - v0, v2 - v0, v3 - v0} : Set V3) := fun h =>
    hcop (by rw [← himg]; exact coplanar_translate v0 h)
  obtain ⟨hd10, hd20, hd30, hd12, hd13, hd23⟩ := not_coplanar_distinct hcop0
  have h10 : v1 ≠ v0 := sub_ne_zero.mp hd10
  have h20 : v2 ≠ v0 := sub_ne_zero.mp hd20
  have h30 : v3 ≠ v0 := sub_ne_zero.mp hd30
  have h12 : v1 ≠ v2 := fun h => hd12 (by rw [h])
  have h13 : v1 ≠ v3 := fun h => hd13 (by rw [h])
  have h23 : v2 ≠ v3 := fun h => hd23 (by rw [h])
  have hset : affGt ({v0} : Set V3) {v1, v2, v3} =
      (fun y : V3 => v0 + y) '' affGt ({0} : Set V3) {v1 - v0, v2 - v0, v3 - v0} :=
    affGt_translate h10 h20 h30 h12 h13 h23
  have hball : Metric.ball v0 r = (fun y : V3 => v0 + y) '' Metric.ball 0 r := by
    ext z
    exact ⟨fun hz => ⟨z - v0, by simpa [Metric.mem_ball, dist_eq_norm] using hz, by abel⟩,
      fun ⟨y, hy, hyz⟩ => by simpa [← hyz, Metric.mem_ball, dist_eq_norm] using hy⟩
  have hvol : volume (Metric.ball v0 r ∩ affGt ({v0} : Set V3) {v1, v2, v3}) =
      volume (Metric.ball 0 r ∩ affGt ({0} : Set V3) {v1 - v0, v2 - v0, v3 - v0}) := by
    rw [hball, hset,
      ← Set.image_inter (f := fun y : V3 => v0 + y) (fun _ _ h => add_left_cancel h),
      volume_image_add_left]
  rw [hvol, volume_solid_triangle_zero hr hcop0,
    ← dihV_sub_self v0 v1 v2 v3, ← dihV_sub_self v0 v2 v3 v1, ← dihV_sub_self v0 v3 v1 v2]

end Kepler.Geom
