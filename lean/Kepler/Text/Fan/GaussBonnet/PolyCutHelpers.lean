/-
Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
Standalone elementary 3D affine-cone (`affGt`/`affGe`/`affLt`), coplanarity,
cross-product (`JBDNJJB`), and angle helpers.
-/
module

public import Kepler.Text.Fan.GaussBonnet.VectorBridge
public import Kepler.Geom.Coplanar

@[expose] public section

set_option autoImplicit false

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Kepler.Text.Fan.GaussBonnet Classical
open scoped Topology BigOperators

/-! ## 1. Elementary set, topology, and angle helpers -/

/-- Angle between two vectors in `V3` (`π/2` if either is zero). -/
noncomputable def vectorAngle (x y : V3) : ℝ :=
  if x = 0 ∨ y = 0 then Real.pi / 2
  else Real.arccos ((x ⬝ᵥ y) / (‖x‖ * ‖y‖))

/-- Distinct pair has cardinality 2. -/
theorem CARD_2_FAN {v w : V3} (h : v ≠ w) : ({v, w} : Set V3).ncard = 2 :=
  Set.ncard_pair h

/-- Every connected component of `yfan` is a subset of `yfan`. -/
theorem topological_component_subset_yfan {x : V3} {V : Set V3} {E : Set (Set V3)}
    {U : Set V3} (hU : U ∈ topologicalComponentYfan x V E) :
    U ⊆ yfan x V E := by
  obtain ⟨y, _, rfl⟩ := hU
  exact connectedComponentIn_subset (yfan x V E) y

/-- Each edge blade `affGe {x} {u, w}` is contained in `xfan x V E`. -/
theorem AFF_GE_SUBSET_XFAN (x : V3) (V : Set V3) (E : Set (Set V3)) (u w : V3)
    (huw : {u, w} ∈ E) :
    affGe ({x} : Set V3) ({u, w} : Set V3) ⊆ xfan x V E :=
  fun _ hy => ⟨{u, w}, huw, hy⟩

private theorem collinear3_zero_sub' {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases ha : a = x
  · subst ha; rw [sub_self]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
  · rw [collinear3_iff_smul ha, collinear3_iff_smul (sub_ne_zero.mpr ha)]; simp only [sub_zero]

private theorem azimSpec_sub' {x a b c : V3} {θ : ℝ} :
    AzimSpec x a b c θ ↔ AzimSpec 0 (a - x) (b - x) (c - x) θ := by
  unfold AzimSpec; simp only [sub_zero, dist_eq_norm, sub_ne_zero]

/-- Translation invariance of `azim`. -/
theorem azim_sub_self (x a b c : V3) :
    azim x a b c = azim 0 (a - x) (b - x) (c - x) := by
  unfold azim
  rw [collinear3_zero_sub' (x := x) (a := a) (b := b),
    collinear3_zero_sub' (x := x) (a := a) (b := c),
    show AzimSpec x a b c = AzimSpec 0 (a - x) (b - x) (c - x) from funext fun _ => propext azimSpec_sub']

/-! ## 2. Generic `Affsign` finite-tuple characterizations -/

private theorem affsign_mk3 {sgn : ℝ → Prop} {S T : Set V3} {a b c : V3} {t1 t2 t3 : ℝ}
    (hU : S ∪ T = {a, b, c}) (hone : t1 + t2 + t3 = 1)
    (hsgn : ∀ z ∈ T, sgn ((if z = a then t1 else 0) + (if z = b then t2 else 0) +
      (if z = c then t3 else 0))) :
    Affsign sgn S T (t1 • a + t2 • b + t3 • c) := by
  have hfin : (S ∪ T).Finite := by rw [hU]; simp
  let f : V3 → ℝ := fun z => (if z = a then t1 else 0) + (if z = b then t2 else 0) + (if z = c then t3 else 0)
  have hmem : ∀ z, z ∈ hfin.toFinset ↔ z = a ∨ z = b ∨ z = c := fun z => by simp [hU]
  refine ⟨f, hfin, ?_, hsgn, ?_⟩
  · simp only [f, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      hmem, true_or, or_true, ↓reduceIte]
  · simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', hmem, true_or, or_true, ↓reduceIte, hone]

private theorem affsign_mk4 {sgn : ℝ → Prop} {S T : Set V3} {a b c d : V3} {t1 t2 t3 t4 : ℝ}
    (hU : S ∪ T = {a, b, c, d}) (hone : t1 + t2 + t3 + t4 = 1)
    (hsgn : ∀ z ∈ T, sgn ((if z = a then t1 else 0) + (if z = b then t2 else 0) +
      (if z = c then t3 else 0) + (if z = d then t4 else 0))) :
    Affsign sgn S T (t1 • a + t2 • b + t3 • c + t4 • d) := by
  have hfin : (S ∪ T).Finite := by rw [hU]; simp
  let f : V3 → ℝ := fun z => (if z = a then t1 else 0) + (if z = b then t2 else 0) +
    (if z = c then t3 else 0) + (if z = d then t4 else 0)
  have hmem : ∀ z, z ∈ hfin.toFinset ↔ z = a ∨ z = b ∨ z = c ∨ z = d := fun z => by simp [hU]
  refine ⟨f, hfin, ?_, hsgn, ?_⟩
  · simp only [f, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      hmem, true_or, or_true, ↓reduceIte]
  · simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', hmem, true_or, or_true, ↓reduceIte, hone]

private theorem finset_pair_decomp {sgn : ℝ → Prop}
    (hsplit : ∀ c, sgn c → ∃ a b, sgn a ∧ sgn b ∧ a + b = c)
    (f : V3 → ℝ) (v w : V3) (hv : sgn (f v)) (hw : sgn (f w)) :
    ∃ t1 t2 : ℝ, sgn t1 ∧ sgn t2 ∧
      (∑ z ∈ ({v, w} : Finset V3), f z) = t1 + t2 ∧
      (∑ z ∈ ({v, w} : Finset V3), f z • z) = t1 • v + t2 • w := by
  by_cases hvw : v = w
  · subst hvw
    obtain ⟨t1, t2, h1, h2, h12⟩ := hsplit (f v) hv
    exact ⟨t1, t2, h1, h2, by simp [h12], by simp [← add_smul, h12]⟩
  · exact ⟨f v, f w, hv, hw, Finset.sum_pair hvw, Finset.sum_pair hvw⟩

private theorem finset_triple_decomp_free (f : V3 → ℝ) (a b c : V3) :
    ∃ t1 t2 t3 : ℝ,
      (∑ z ∈ ({a, b, c} : Finset V3), f z) = t1 + t2 + t3 ∧
      (∑ z ∈ ({a, b, c} : Finset V3), f z • z) = t1 • a + t2 • b + t3 • c := by
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac; exact ⟨f a, 0, 0, by simp, by simp⟩
    · have hS : ({a, a, c} : Finset V3) = {a, c} := by ext; simp
      rw [hS, Finset.sum_pair hac, Finset.sum_pair hac]
      exact ⟨f a, 0, f c, by ring, by module⟩
  · by_cases hac : a = c
    · subst hac
      have hS : ({a, b, a} : Finset V3) = {a, b} := by ext; simp [or_comm]
      rw [hS, Finset.sum_pair hab, Finset.sum_pair hab]
      exact ⟨f a, f b, 0, by ring, by module⟩
    · by_cases hbc : b = c
      · subst hbc
        have hS : ({a, b, b} : Finset V3) = {a, b} := by ext; simp
        rw [hS, Finset.sum_pair hab, Finset.sum_pair hab]
        exact ⟨f a, f b, 0, by ring, by module⟩
      · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
          Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
        exact ⟨f a, f b, f c, by ring, by abel⟩

private theorem finset_triple_decomp_pos (f : V3 → ℝ) (a b c : V3)
    (ha : 0 < f a) (hb : 0 < f b) (hc : 0 < f c) :
    ∃ t1 t2 t3 : ℝ, 0 < t1 ∧ 0 < t2 ∧ 0 < t3 ∧
      (∑ z ∈ ({a, b, c} : Finset V3), f z) = t1 + t2 + t3 ∧
      (∑ z ∈ ({a, b, c} : Finset V3), f z • z) = t1 • a + t2 • b + t3 • c := by
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      have hS : ({a, a, a} : Finset V3) = {a} := by ext; simp
      rw [hS, Finset.sum_singleton, Finset.sum_singleton]
      exact ⟨f a / 3, f a / 3, f a / 3, by linarith, by linarith, by linarith, by ring, by module⟩
    · have hS : ({a, a, c} : Finset V3) = {a, c} := by ext; simp
      rw [hS, Finset.sum_pair hac, Finset.sum_pair hac]
      exact ⟨f a / 2, f a / 2, f c, by linarith, by linarith, hc, by ring, by module⟩
  · by_cases hac : a = c
    · subst hac
      have hS : ({a, b, a} : Finset V3) = {a, b} := by ext; simp [or_comm]
      rw [hS, Finset.sum_pair hab, Finset.sum_pair hab]
      exact ⟨f a / 2, f b, f a / 2, by linarith, hb, by linarith, by ring, by module⟩
    · by_cases hbc : b = c
      · subst hbc
        have hS : ({a, b, b} : Finset V3) = {a, b} := by ext; simp
        rw [hS, Finset.sum_pair hab, Finset.sum_pair hab]
        exact ⟨f a, f b / 2, f b / 2, ha, by linarith, by linarith, by ring, by module⟩
      · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
          Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
        exact ⟨f a, f b, f c, ha, hb, hc, by ring, by abel⟩

private theorem affsign_1_2 {sgn : ℝ → Prop}
    (hadd : ∀ a b, sgn a → sgn b → sgn (a + b))
    (hsplit : ∀ c, sgn c → ∃ a b, sgn a ∧ sgn b ∧ a + b = c)
    {x v w : V3} (hdis : Disjoint ({x} : Set V3) {v, w}) :
    {y | Affsign sgn {x} {v, w} y} =
      {y | ∃ t1 t2 t3 : ℝ, sgn t2 ∧ sgn t3 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • w} := by
  have hxv : x ≠ v := fun h => Set.disjoint_left.mp hdis rfl (by simp [h])
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis rfl (by simp [h])
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hx : x ∈ hfin.toFinset := by simp
    have her : hfin.toFinset.erase x = ({v, w} : Finset V3) := by
      ext z; simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_insert_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1, fun h => ⟨by rintro rfl; rcases h with rfl | rfl <;> contradiction, Or.inr h⟩⟩
    rw [← Finset.add_sum_erase _ _ hx, her] at hsum hone
    obtain ⟨t2, t3, ht2, ht3, hs, hv⟩ := finset_pair_decomp hsplit f v w (hsgn v (by simp)) (hsgn w (by simp))
    exact ⟨f x, t2, t3, ht2, ht3, by linarith, by rw [hsum, hv]; abel⟩
  · rintro ⟨t1, t2, t3, ht2, ht3, hone, rfl⟩
    refine affsign_mk3 (by ext; simp; tauto) hone fun z hz => ?_
    have hzx : z ≠ x := fun h => Set.disjoint_left.mp hdis (Set.mem_singleton_iff.mpr h) hz
    simp only [hzx, ↓reduceIte, zero_add]
    rcases hz with hzv | hzw
    · subst hzv; by_cases h : z = w <;> simp [h, ht2, hadd t2 t3 ht2 ht3]
    · subst hzw; by_cases h : z = v <;> simp [h, ht3, hadd t2 t3 ht2 ht3]

private theorem affsign_2_1 {sgn : ℝ → Prop}
    {x v w : V3} (hdis : Disjoint ({x, v} : Set V3) {w}) :
    {y | Affsign sgn {x, v} {w} y} =
      {y | ∃ t1 t2 t3 : ℝ, sgn t3 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • w} := by
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert x {v}) (by simp [h])
  have hvw : v ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert_of_mem x rfl) (by simp [h])
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hw : w ∈ hfin.toFinset := by simp
    have her : hfin.toFinset.erase w = ({x, v} : Finset V3) := by
      ext z; simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_insert_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨by rintro rfl; rcases h with rfl | rfl <;> contradiction, Or.inl h⟩⟩
    rw [← Finset.add_sum_erase _ _ hw, her] at hsum hone
    obtain ⟨t1, t2, -, -, hs, hv⟩ := finset_pair_decomp (sgn := fun _ => True)
      (fun c _ => ⟨c, 0, trivial, trivial, by ring⟩) f x v trivial trivial
    exact ⟨t1, t2, f w, hsgn w rfl, by linarith, by rw [hsum, hv]; abel⟩
  · rintro ⟨t1, t2, t3, ht3, hone, rfl⟩
    refine affsign_mk3 (by ext; simp; tauto) hone fun z hz => ?_
    rw [Set.mem_singleton_iff] at hz; subst hz
    simpa [hxw.symm, hvw.symm] using ht3

/-- Explicit 1+2 strict affine cone characterization. -/
theorem aff_gt_1_2 {x v w : V3} (hdis : Disjoint ({x} : Set V3) {v, w}) :
    affGt {x} {v, w} =
      {y | ∃ t1 t2 t3 : ℝ, 0 < t2 ∧ 0 < t3 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • w} :=
  affsign_1_2 (fun _ _ => add_pos) (fun c hc => ⟨c / 2, c / 2, by linarith, by linarith, by ring⟩) hdis

/-- Explicit 1+2 non-strict affine cone characterization. -/
theorem aff_ge_1_2 {x v u : V3} (hdis : Disjoint ({x} : Set V3) {v, u}) :
    affGe {x} {v, u} =
      {y | ∃ t1 t2 t3 : ℝ, 0 ≤ t2 ∧ 0 ≤ t3 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • u} :=
  affsign_1_2 (fun _ _ => add_nonneg) (fun c hc => ⟨c, 0, hc, le_rfl, by ring⟩) hdis

/-- Explicit 2+1 negative open half-space characterization. -/
theorem AFF_LT_2_1 {x v w : V3} (hdis : Disjoint ({x, v} : Set V3) {w}) :
    affLt {x, v} {w} =
      {y | ∃ t1 t2 t3 : ℝ, t3 < 0 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • w} :=
  affsign_2_1 hdis

/-- Explicit 1+3 open solid-cone characterization. -/
theorem AFF_GT_1_3 (x v u w : V3) (hdis : Disjoint ({x} : Set V3) {v, u, w}) :
    affGt ({x} : Set V3) {v, u, w} =
      {y | ∃ t1 t2 t3 t4 : ℝ, 0 < t2 ∧ 0 < t3 ∧ 0 < t4 ∧
        t1 + t2 + t3 + t4 = 1 ∧ y = t1 • x + t2 • v + t3 • u + t4 • w} := by
  have hxv : x ≠ v := fun h => Set.disjoint_left.mp hdis rfl (by simp [h])
  have hxu : x ≠ u := fun h => Set.disjoint_left.mp hdis rfl (by simp [h])
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis rfl (by simp [h])
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hx : x ∈ hfin.toFinset := by simp
    have her : hfin.toFinset.erase x = ({v, u, w} : Finset V3) := by
      ext z; simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_insert_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1, fun h => ⟨by rintro rfl; rcases h with rfl | rfl | rfl <;> contradiction, Or.inr h⟩⟩
    rw [← Finset.add_sum_erase _ _ hx, her] at hsum hone
    obtain ⟨t2, t3, t4, ht2, ht3, ht4, hs, hv⟩ := finset_triple_decomp_pos f v u w
      (hsgn v (by simp)) (hsgn u (by simp)) (hsgn w (by simp))
    exact ⟨f x, t2, t3, t4, ht2, ht3, ht4, by linarith, by rw [hsum, hv]; abel⟩
  · rintro ⟨t1, t2, t3, t4, ht2, ht3, ht4, hone, rfl⟩
    refine affsign_mk4 (by ext; simp; tauto) hone fun z hz => ?_
    have hzx : z ≠ x := fun h => Set.disjoint_left.mp hdis (Set.mem_singleton_iff.mpr h) hz
    have h2 : 0 ≤ (if z = v then t2 else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if z = u then t3 else 0) := by split_ifs <;> linarith
    have h4 : 0 ≤ (if z = w then t4 else 0) := by split_ifs <;> linarith
    simp only [hzx, ↓reduceIte, zero_add]
    rcases hz with rfl | rfl | rfl <;> simp only [↓reduceIte] <;> linarith

/-- Explicit 2+2 open affine wedge characterization. -/
theorem affGt2_2 {x v u w : V3} (hdis : Disjoint ({x, u} : Set V3) {v, w}) :
    affGt {x, u} {v, w} =
      {y | ∃ t1 t2 t3 t4 : ℝ, 0 < t3 ∧ 0 < t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
        y = t1 • x + t2 • u + t3 • v + t4 • w} := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hdisS : Disjoint ({x, u} : Finset V3) ({v, w} : Finset V3) :=
      Finset.disjoint_left.mpr fun z h1 h2 => Set.disjoint_left.mp hdis (by simpa using h1) (by simpa using h2)
    have hfin' : hfin.toFinset = ({x, u} : Finset V3) ∪ {v, w} := by ext; simp; tauto
    rw [hfin', Finset.sum_union hdisS] at hsum hone
    obtain ⟨t1, t2, -, -, hAs, hAv⟩ := finset_pair_decomp (sgn := fun _ => True)
      (fun c _ => ⟨c, 0, trivial, trivial, by ring⟩) f x u trivial trivial
    obtain ⟨t3, t4, ht3, ht4, hBs, hBv⟩ := finset_pair_decomp
      (fun c hc => ⟨c / 2, c / 2, by linarith, by linarith, by ring⟩) f v w (hsgn v (by simp)) (hsgn w (by simp))
    exact ⟨t1, t2, t3, t4, ht3, ht4, by linarith, by rw [hsum, hAv, hBv]; abel⟩
  · rintro ⟨t1, t2, t3, t4, ht3, ht4, hone, rfl⟩
    refine affsign_mk4 (by ext; simp; tauto) hone fun z hz => ?_
    have hzx : z ≠ x := fun h => Set.disjoint_left.mp hdis (by simp [h]) hz
    have hzu : z ≠ u := fun h => Set.disjoint_left.mp hdis (by simp [h]) hz
    have h3 : 0 ≤ (if z = v then t3 else 0) := by split_ifs <;> linarith
    have h4 : 0 ≤ (if z = w then t4 else 0) := by split_ifs <;> linarith
    simp only [hzx, hzu, ↓reduceIte, zero_add]
    rcases hz with rfl | rfl <;> simp only [↓reduceIte] <;> linarith

/-- Explicit 3+1 open half-space characterization. -/
theorem AFF_GT_3_1 (x v u w : V3) (hdis : Disjoint ({x, v, u} : Set V3) {w}) :
    affGt ({x, v, u} : Set V3) {w} =
      {y | ∃ t1 t2 t3 t4 : ℝ, 0 < t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
        y = t1 • x + t2 • v + t3 • u + t4 • w} := by
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert x {v, u}) (by simp [h])
  have hvw : v ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert_of_mem x (Set.mem_insert v {u})) (by simp [h])
  have huw : u ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert_of_mem x (Set.mem_insert_of_mem v rfl)) (by simp [h])
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hw : w ∈ hfin.toFinset := by simp
    have her : hfin.toFinset.erase w = ({x, v, u} : Finset V3) := by
      ext z; simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_insert_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨by rintro rfl; rcases h with rfl | rfl | rfl <;> contradiction, Or.inl h⟩⟩
    rw [← Finset.add_sum_erase _ _ hw, her] at hsum hone
    obtain ⟨t1, t2, t3, hs, hv⟩ := finset_triple_decomp_free f x v u
    exact ⟨t1, t2, t3, f w, hsgn w rfl, by linarith, by rw [hsum, hv]; abel⟩
  · rintro ⟨t1, t2, t3, t4, ht4, hone, rfl⟩
    refine affsign_mk4 (by ext; simp; tauto) hone fun z hz => ?_
    rw [Set.mem_singleton_iff] at hz; subst hz
    simpa [hxw.symm, hvw.symm, huw.symm] using ht4

/-- `affGt {x} {v, u} ⊆ affGe {x} {v, u}`. -/
theorem aff_gt_subset_aff_ge {x v u : V3} (hdis : Disjoint ({x} : Set V3) {v, u}) :
    affGt {x} {v, u} ⊆ affGe {x} {v, u} := by
  rw [aff_gt_1_2 hdis, aff_ge_1_2 hdis]
  rintro _ ⟨t1, t2, t3, ht2, ht3, hone, rfl⟩
  exact ⟨t1, t2, t3, ht2.le, ht3.le, hone, rfl⟩

private theorem disjoint_of_not_collinear3' {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    Disjoint ({x} : Set V3) {v, w} :=
  Set.disjoint_singleton_left.mpr <| by
    rintro (rfl | rfl)
    · exact hnc (collinear3_of_eq rfl)
    · exact hnc (collinear3_pair_left rfl)

private theorem affGe_singleton_eq {x v : V3} (hxv : x ≠ v) :
    affGe ({x} : Set V3) {v} = {y | ∃ t1 t2 : ℝ, 0 ≤ t2 ∧ t1 + t2 = 1 ∧ y = t1 • x + t2 • v} := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hfin' : hfin.toFinset = ({x, v} : Finset V3) := by ext; simp; tauto
    rw [hfin', Finset.sum_pair hxv] at hsum hone
    exact ⟨f x, f v, hsgn v rfl, hone, hsum⟩
  · rintro ⟨t1, t2, ht2, hone, rfl⟩
    have hfin : ({x} ∪ ({v} : Set V3)).Finite := by simp
    have hfin' : hfin.toFinset = ({x, v} : Finset V3) := by ext; simp; tauto
    refine ⟨fun z => if z = x then t1 else t2, hfin, ?_, ?_, ?_⟩
    · rw [hfin', Finset.sum_pair hxv]; simp [hxv.symm]
    · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; simp [hxv.symm, ht2]
    · rw [hfin', Finset.sum_pair hxv]; simp [hxv.symm, hone]

private theorem collinear3_of_smul_eq {x a b : V3} {c d : ℝ} (hxa : a ≠ x) (hc : c ≠ 0)
    (heq : c • (b - x) = d • (a - x)) : Collinear3 x a b :=
  (collinear3_iff_smul hxa).mpr ⟨c⁻¹ * d, by
    calc b - x = (c⁻¹ * c) • (b - x) := by rw [inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • (c • (b - x)) := (smul_smul _ _ _).symm
      _ = (c⁻¹ * d) • (a - x) := by rw [heq, smul_smul]⟩

/-- Non-collinear decomposition `affGe {x} {v, w} = affGt {x} {v, w} ∪ affGe {x} {v} ∪ affGe {x} {w}`. -/
theorem aff_ge_eq_aff_gt_union_aff_ge {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    affGe {x} {v, w} = affGt {x} {v, w} ∪ affGe {x} {v} ∪ affGe {x} {w} := by
  have hdis := disjoint_of_not_collinear3' hnc
  have hxv : x ≠ v := fun h => hnc (by rw [h]; exact collinear3_of_eq rfl)
  have hxw : x ≠ w := fun h => hnc (by rw [h]; exact collinear3_pair_left rfl)
  ext y
  rw [aff_ge_1_2 hdis, Set.mem_union, Set.mem_union, aff_gt_1_2 hdis,
    affGe_singleton_eq hxv, affGe_singleton_eq hxw]
  refine ⟨?_, ?_⟩
  · rintro ⟨t1, t2, t3, ht2, ht3, hone, rfl⟩
    rcases lt_or_eq_of_le ht2 with h2 | rfl
    · rcases lt_or_eq_of_le ht3 with h3 | rfl
      · exact Or.inl (Or.inl ⟨t1, t2, t3, h2, h3, hone, rfl⟩)
      · exact Or.inl (Or.inr ⟨t1, t2, ht2, by linarith, by simp⟩)
    · exact Or.inr ⟨t1, t3, ht3, by linarith, by simp⟩
  · rintro ((⟨t1, t2, t3, h2, h3, hone, rfl⟩ | ⟨t1, t2, ht2, hone, rfl⟩) | ⟨t1, t3, ht3, hone, rfl⟩)
    · exact ⟨t1, t2, t3, h2.le, h3.le, hone, rfl⟩
    · exact ⟨t1, t2, 0, ht2, le_rfl, by linarith, by simp⟩
    · exact ⟨t1, 0, t3, le_rfl, ht3, by linarith, by simp⟩

/-- `affGt {x} {v, w} = affGt {x, v} {w} ∩ affGt {x, w} {v}` when `¬ Collinear3 x v w`. -/
theorem aff_gt_inter_aff_gt {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    affGt {x} {v, w} = affGt {x, v} {w} ∩ affGt {x, w} {v} := by
  have hxv : x ≠ v := fun h => hnc (by rw [h]; exact collinear3_of_eq rfl)
  have hxw : x ≠ w := fun h => hnc (by rw [h]; exact collinear3_pair_left rfl)
  have hvw : v ≠ w := fun h => hnc (by rw [h]; exact collinear3_pair_right rfl)
  ext y
  rw [aff_gt_1_2 (disjoint_of_not_collinear3' hnc), Set.mem_inter_iff,
    affGt_pair_iff hxv hxw.symm hvw.symm, affGt_pair_iff hxw hxv.symm hvw]
  refine ⟨?_, ?_⟩
  · rintro ⟨t1, t2, t3, ht2, ht3, hone, rfl⟩
    have hy : t1 • x + t2 • v + t3 • w - x = t2 • (v - x) + t3 • (w - x) := by
      rw [show t1 = 1 - t2 - t3 by linarith]; module
    exact ⟨⟨t3, ht3, t2, by rw [hy]; abel⟩, ⟨t2, ht2, t3, hy⟩⟩
  · rintro ⟨⟨c1, hc1, k1, h1⟩, ⟨c2, hc2, k2, h2⟩⟩
    have hlin : (k1 - c2) • (v - x) = (k2 - c1) • (w - x) := by
      have heq : c1 • (w - x) + k1 • (v - x) = c2 • (v - x) + k2 • (w - x) := by rw [← h1, h2]
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add]; linear_combination (norm := module) heq
    have hk1 : k1 = c2 := by_contra fun hne => hnc <| by
      have hcol := collinear3_of_smul_eq hxw.symm (sub_ne_zero.mpr hne) hlin
      show Collinear ℝ ({x, v, w} : Set V3)
      rw [show ({x, v, w} : Set V3) = {x, w, v} by ext; simp; tauto]; exact hcol
    subst hk1
    exact ⟨1 - k1 - c1, k1, c1, hc2, hc1, by ring, by rw [show y = x + (y - x) by abel, h1]; module⟩

/-- `x ∉ affGt {x} {v, u}` when `u ∉ affineSpan ℝ {x, v}`. -/
theorem origin_is_not_aff_gt_fan {x v u : V3}
    (hu : u ∉ (affineSpan ℝ ({x, v} : Set V3) : Set V3))
    (hdis : Disjoint ({x} : Set V3) {v, u}) : x ∉ affGt {x} {v, u} := by
  rw [aff_gt_1_2 hdis]
  rintro ⟨t1, t2, t3, _, ht3, hone, hx⟩
  have hrel : t3 • (u - x) = (-t2) • (v - x) := by
    have h0 : (1 - t2 - t3) • x + t2 • v + t3 • u - x = 0 := by
      rw [← show t1 = 1 - t2 - t3 by linarith, ← hx, sub_self]
    rw [← sub_eq_zero]; linear_combination (norm := module) h0
  have hux : u - x = (-(t3⁻¹ * t2)) • (v - x) := by
    calc u - x = (t3⁻¹ * t3) • (u - x) := by rw [inv_mul_cancel₀ ht3.ne', one_smul]
      _ = t3⁻¹ • ((-t2) • (v - x)) := by rw [← smul_smul, hrel]
      _ = (-(t3⁻¹ * t2)) • (v - x) := by rw [smul_smul]; ring_nf
  have hline := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({x, v} : Set V3)) (-(t3⁻¹ * t2))
    (subset_affineSpan ℝ _ (by simp : v ∈ ({x, v} : Set V3)))
    (subset_affineSpan ℝ _ (by simp : x ∈ ({x, v} : Set V3)))
    (subset_affineSpan ℝ _ (by simp : x ∈ ({x, v} : Set V3)))
  exact hu <| by rwa [show (-(t3⁻¹ * t2)) • (v -ᵥ x) +ᵥ x = u by
    simp only [vsub_eq_sub, vadd_eq_add]; rw [← hux]; abel] at hline

/-- `affGt {x} {v, u}` is nonempty when `Disjoint {x} {v, u}`. -/
theorem exists_in_aff_gt_disjoint (x v u : V3) (hdis : Disjoint ({x} : Set V3) {v, u}) :
    ∃ y : V3, y ∈ affGt {x} {v, u} :=
  ⟨(1 / 2 : ℝ) • v + (1 / 2 : ℝ) • u, (aff_gt_1_2 hdis).symm ▸
    ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩⟩

/-- `affGt {x} {v, u}` is nonempty when `¬ Collinear3 x v u`. -/
theorem exists_in_aff_gt {x v u : V3} (hnc : ¬ Collinear3 x v u) :
    ∃ y : V3, y ∈ affGt {x} {v, u} :=
  exists_in_aff_gt_disjoint x v u (disjoint_of_not_collinear3' hnc)

/-- `v ∈ closure (affGt {x} {v, u})` for pairwise distinct `x, v, u`. -/
theorem POINT_IN_CLOSURE_AFF_GT_1_2 (x v u : V3)
    (hxv : x ≠ v) (hxu : x ≠ u) (hvu : v ≠ u) :
    v ∈ closure (affGt ({x} : Set V3) ({v, u} : Set V3)) := by
  have hdis : Disjoint ({x} : Set V3) {v, u} :=
    Set.disjoint_singleton_left.mpr (by rintro (rfl | rfl) <;> contradiction)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvu.symm)
  set t3 : ℝ := min (ε / (2 * ‖u - v‖)) (1 / 2)
  have ht3pos : 0 < t3 := lt_min (div_pos hε (by linarith)) (by norm_num)
  have ht3le : t3 ≤ ε / (2 * ‖u - v‖) := min_le_left _ _
  have ht3half : t3 ≤ 1 / 2 := min_le_right _ _
  refine ⟨(1 - t3) • v + t3 • u, (aff_gt_1_2 hdis).symm ▸
    ⟨0, 1 - t3, t3, by linarith, ht3pos, by ring, by simp⟩, ?_⟩
  rw [dist_eq_norm, show v - ((1 - t3) • v + t3 • u) = t3 • (v - u) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht3pos, norm_sub_rev]
  have hle : t3 * ‖u - v‖ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right ht3le (norm_nonneg _)).trans_eq (by field_simp [huv_pos.ne'])
  linarith

/-! ## 3. Non-coplanarity, cross-product, `OPEN_AFF_GT_1_3`, and `JBDNJJB` -/

/-- Non-coplanar 4 points are pairwise distinct. -/
theorem notcoplanar_disjoint (x v u w : V3) (hcop : ¬ Coplanar ({x, v, u, w} : Set V3)) :
    x ≠ v ∧ x ≠ u ∧ x ≠ w ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w := by
  have aux : ∀ {a b c d : V3}, ({a, b, c, d} : Set V3) = {x, v, u, w} → a ≠ b :=
    fun {a b c d} heq hab => by
      subst hab; apply hcop; rw [← heq]
      exact ⟨a, c, d, fun _ hz => by
        rcases hz with rfl | rfl | rfl | rfl <;> exact subset_affineSpan ℝ _ (by simp)⟩
  exact ⟨aux (c := u) (d := w) rfl, aux (c := v) (d := w) (by ext; simp; tauto),
    aux (c := v) (d := u) (by ext; simp; tauto), aux (c := x) (d := w) (by ext; simp; tauto),
    aux (c := x) (d := u) (by ext; simp; tauto), aux (c := x) (d := v) (by ext; simp; tauto)⟩

/-- Non-coplanar 4 points have no collinear triple through `x`. -/
theorem notcoplanar_imp_notcollinear_fan {x v u w : V3}
    (hcop : ¬ Coplanar ({x, v, u, w} : Set V3)) :
    ¬ Collinear3 x u w ∧ ¬ Collinear3 x v u ∧ ¬ Collinear3 x v w := by
  have aux : ∀ {a b c : V3}, ({x, a, b, c} : Set V3) = {x, v, u, w} → ¬ Collinear3 x a b := by
    intro a b c heq hcol
    apply hcop; rw [← heq]
    by_cases hxa : x = a
    · subst hxa
      exact ⟨x, b, c, fun _ hz => by
        rcases hz with rfl | rfl | rfl | rfl <;> exact subset_affineSpan ℝ _ (by simp)⟩
    · obtain ⟨t, ht⟩ := (collinear3_iff_smul (Ne.symm hxa)).mp hcol
      refine ⟨x, a, c, fun z hz => ?_⟩
      rcases hz with rfl | rfl | rfl | rfl
      · exact subset_affineSpan ℝ _ (by simp)
      · exact subset_affineSpan ℝ _ (by simp)
      · have hmem := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({x, a, c} : Set V3)) t
          (subset_affineSpan ℝ _ (by simp : a ∈ ({x, a, c} : Set V3)))
          (subset_affineSpan ℝ _ (by simp : x ∈ ({x, a, c} : Set V3)))
          (subset_affineSpan ℝ _ (by simp : x ∈ ({x, a, c} : Set V3)))
        rwa [show t • (a -ᵥ x) +ᵥ x = z by simp only [vsub_eq_sub, vadd_eq_add]; rw [← ht]; abel] at hmem
      · exact subset_affineSpan ℝ _ (by simp)
  exact ⟨aux (c := v) (by ext; simp; tauto), aux (c := w) rfl, aux (c := u) (by ext; simp; tauto)⟩

/-- Non-coplanar 4 points have nonzero triple product. -/
theorem coplanar_cross_dot (x v u v1 : V3) (hcop : ¬ Coplanar ({x, v, u, v1} : Set V3)) :
    crossProduct ((v - x : V3) : Fin 3 → ℝ) ((u - x : V3) : Fin 3 → ℝ) ⬝ᵥ
        ((v1 - x : V3) : Fin 3 → ℝ) ≠ 0 := by
  intro hzero
  have hnc0 : ¬ Collinear3 0 (v - x) (u - x) :=
    fun h => (notcoplanar_imp_notcollinear_fan hcop).2.1 (collinear3_zero_sub'.mpr h)
  have hdot : dotV (crossV (v - x) (u - x)) (v1 - x) = 0 := by
    rw [← dotV_eq_dotProduct, crossV_eq_crossProduct]; exact hzero
  have hcomb := expand_in_plane (crossV_ne_zero_iff_not_collinear3.mpr hnc0) hdot
  apply hcop; refine ⟨x, v, u, fun z hz => ?_⟩
  rcases hz with rfl | rfl | rfl | rfl
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)
  · set c1 := dotV (crossV (z - x) (u - x)) (crossV (v - x) (u - x)) /
        dotV (crossV (v - x) (u - x)) (crossV (v - x) (u - x))
    set c2 := dotV (crossV (v - x) (z - x)) (crossV (v - x) (u - x)) /
        dotV (crossV (v - x) (u - x)) (crossV (v - x) (u - x))
    have hx_m : x ∈ affineSpan ℝ ({x, v, u} : Set V3) := subset_affineSpan ℝ _ (by simp)
    have hm1 := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({x, v, u} : Set V3)) c1
      (subset_affineSpan ℝ _ (by simp : v ∈ ({x, v, u} : Set V3))) hx_m hx_m
    have hm2 := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({x, v, u} : Set V3)) c2
      (subset_affineSpan ℝ _ (by simp : u ∈ ({x, v, u} : Set V3))) hx_m hm1
    rwa [show c2 • (u -ᵥ x) +ᵥ (c1 • (v -ᵥ x) +ᵥ x) = z by
      simp only [vsub_eq_sub, vadd_eq_add]; rw [show z = x + (z - x) by abel, hcomb]; abel] at hm2

/-- `affGt {x} {v, u, w}` is open whenever `{x, v, u, w}` is not coplanar. -/
theorem OPEN_AFF_GT_1_3 (x v u w : V3) (hcop : ¬ Coplanar ({x, v, u, w} : Set V3)) :
    IsOpen (affGt ({x} : Set V3) ({v, u, w} : Set V3)) := by
  have hd := notcoplanar_disjoint x v u w hcop
  have hdis : Disjoint ({x} : Set V3) {v, u, w} := Set.disjoint_singleton_left.mpr <| by
    rintro (rfl | rfl | rfl); exact hd.1 rfl; exact hd.2.1 rfl; exact hd.2.2.1 rfl
  set a := v - x; set b := u - x; set c := w - x
  have hdet_ne : dotV (crossV a b) c ≠ 0 := by
    rw [← dotV_eq_dotProduct, crossV_eq_crossProduct]; exact coplanar_cross_dot x v u w hcop
  have heq : affGt ({x} : Set V3) ({v, u, w} : Set V3) =
      {y | 0 < dotV (crossV b c) (y - x) / dotV (crossV a b) c} ∩
      {y | 0 < dotV (crossV c a) (y - x) / dotV (crossV a b) c} ∩
      {y | 0 < dotV (crossV a b) (y - x) / dotV (crossV a b) c} := by
    rw [AFF_GT_1_3 x v u w hdis]; ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨t1, t2, t3, t4, ht2, ht3, ht4, hone, rfl⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [show t1 • x + t2 • v + t3 • u + t4 • w - x = t2 • a + t3 • b + t4 • c by
        rw [show t1 = 1 - t2 - t3 - t4 by linarith]; simp only [a, b, c]; module]
      have h1 : dotV (crossV b c) (t2 • a + t3 • b + t4 • c) = t2 * dotV (crossV a b) c := by
        simp only [dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right,
          mul_zero, add_zero]; rw [crossV_dot_cycle a b c]
      have h2 : dotV (crossV c a) (t2 • a + t3 • b + t4 • c) = t3 * dotV (crossV a b) c := by
        simp only [dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right,
          mul_zero, add_zero, zero_add]; rw [crossV_dot_cycle c a b]
      have h3 : dotV (crossV a b) (t2 • a + t3 • b + t4 • c) = t4 * dotV (crossV a b) c := by
        simp only [dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right,
          mul_zero, zero_add]
      rw [h1, h2, h3, mul_div_cancel_right₀ _ hdet_ne, mul_div_cancel_right₀ _ hdet_ne,
        mul_div_cancel_right₀ _ hdet_ne]
      exact ⟨⟨ht2, ht3⟩, ht4⟩
    · rintro ⟨⟨ht2, ht3⟩, ht4⟩
      set t2 := dotV (crossV b c) (y - x) / dotV (crossV a b) c
      set t3 := dotV (crossV c a) (y - x) / dotV (crossV a b) c
      set t4 := dotV (crossV a b) (y - x) / dotV (crossV a b) c
      refine ⟨1 - t2 - t3 - t4, t2, t3, t4, ht2, ht3, ht4, by ring, ?_⟩
      have hsc := congrArg ((dotV (crossV a b) c)⁻¹ • ·) (cramer_3d a b c (y - x))
      rw [smul_smul, inv_mul_cancel₀ hdet_ne, one_smul, smul_add, smul_add,
        smul_smul, smul_smul, smul_smul] at hsc
      have hy : y - x = t2 • (v - x) + t3 • (u - x) + t4 • (w - x) := by
        simpa only [t2, t3, t4, div_eq_inv_mul] using hsc
      rw [show y = x + (y - x) by abel, hy]; module
  rw [heq]
  have hcont : ∀ n : V3, Continuous (fun y : V3 => dotV n (y - x) / dotV (crossV a b) c) :=
    fun n => ((dotV_continuous_right n).comp (continuous_id.sub continuous_const)).div_const _
  exact ((isOpen_lt continuous_const (hcont (crossV b c))).inter
    (isOpen_lt continuous_const (hcont (crossV c a)))).inter
    (isOpen_lt continuous_const (hcont (crossV a b)))

/-- HOL `JBDNJJB`: `sin (azim 0 u v w) = t * ((u × v) · w)` for some `t > 0`. -/
theorem JBDNJJB {u v w : V3} (h1 : ¬ Collinear3 0 u v) (h2 : ¬ Collinear3 0 u w) :
    ∃ t : ℝ, 0 < t ∧ Real.sin (azim 0 u v w) =
      t * (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ) := by
  obtain ⟨c, hc, hformula⟩ := crossV_dot_eq_mul_sin_azim h1 h2
  exact ⟨c⁻¹, inv_pos.mpr hc, by
    rw [← crossV_eq_crossProduct, dotV_eq_dotProduct, hformula,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]⟩

/-- `azim ∈ (0, π)` implies strict positivity of the triple product. -/
theorem cross_dot_fully_surrounded_fan {x v1 v u1 : V3}
    (h1 : ¬ Collinear3 x v1 u1) (h2 : ¬ Collinear3 x v1 v)
    (h0 : 0 < azim x v1 v u1) (hpi : azim x v1 v u1 < Real.pi) :
    0 < (crossProduct ((v1 - x : V3) : Fin 3 → ℝ) ((v - x : V3) : Fin 3 → ℝ)) ⬝ᵥ
      ((u1 - x : V3) : Fin 3 → ℝ) := by
  rw [azim_sub_self] at h0 hpi
  obtain ⟨t, ht, hsin⟩ := JBDNJJB (fun h => h2 (collinear3_zero_sub'.mpr h))
    (fun h => h1 (collinear3_zero_sub'.mpr h))
  exact (mul_pos_iff_of_pos_left ht).mp (hsin ▸ Real.sin_pos_of_pos_of_lt_pi h0 hpi)

/-- `azim ∈ [0, π]` implies nonnegativity of the triple product. -/
theorem cross_dot_fully_surrounded_ge_fan {x v1 v u1 : V3}
    (h1 : ¬ Collinear3 x v1 u1) (h2 : ¬ Collinear3 x v1 v)
    (h0 : 0 ≤ azim x v1 v u1) (hpi : azim x v1 v u1 ≤ Real.pi) :
    0 ≤ (crossProduct ((v1 - x : V3) : Fin 3 → ℝ) ((v - x : V3) : Fin 3 → ℝ)) ⬝ᵥ
      ((u1 - x : V3) : Fin 3 → ℝ) := by
  rw [azim_sub_self] at h0 hpi
  obtain ⟨t, ht, hsin⟩ := JBDNJJB (fun h => h2 (collinear3_zero_sub'.mpr h))
    (fun h => h1 (collinear3_zero_sub'.mpr h))
  exact nonneg_of_mul_nonneg_right (hsin ▸ Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi) ht

/-- Double cross product lands in `affGt {x} {v, u}` under opposite-sign dot products. -/
theorem condition_cross_dot_4point (x y z v u : V3) :
    let a1 : V3 := y - x
    let a2 : V3 := z - x
    let a3 : V3 := v - x
    let a4 : V3 := u - x
    let va : Fin 3 → ℝ := crossProduct ((a1 : V3) : Fin 3 → ℝ) ((a2 : V3) : Fin 3 → ℝ)
    let vb : Fin 3 → ℝ := crossProduct ((a3 : V3) : Fin 3 → ℝ) ((a4 : V3) : Fin 3 → ℝ)
    let v3 : V3 := WithLp.toLp 2 (crossProduct va vb) + x
    ¬ Collinear3 x v u →
    (0 < va ⬝ᵥ ((a4 : V3) : Fin 3 → ℝ)) →
    (0 < -(va ⬝ᵥ ((a3 : V3) : Fin 3 → ℝ))) →
    v3 ∈ affGt ({x} : Set V3) ({v, u} : Set V3) := by
  dsimp only; intro hnc hpos4 hpos3
  refine Affsign.of_triple (sgn := (0 < ·)) _ _ hpos4 hpos3 ?_
    (fun he => hnc (collinear3_of_eq he.symm))
    (fun he => hnc (collinear3_pair_left he.symm))
    (fun he => hnc (collinear3_pair_right he.symm))
  have h1 : crossV (crossV (y - x) (z - x)) (crossV (v - x) (u - x)) =
      dotV (crossV (y - x) (z - x)) (u - x) • (v - x) -
      dotV (crossV (y - x) (z - x)) (v - x) • (u - x) := by
    rw [crossV_anticomm, crossV_crossV_left, dotV_comm (v - x), dotV_comm (u - x)]; abel
  have hlhs : crossV (crossV (y - x) (z - x)) (crossV (v - x) (u - x)) =
      WithLp.toLp 2 (crossProduct (crossProduct ((y - x : V3) : Fin 3 → ℝ) ((z - x : V3) : Fin 3 → ℝ))
        (crossProduct ((v - x : V3) : Fin 3 → ℝ) ((u - x : V3) : Fin 3 → ℝ))) := by
    ext i
    have hcr := congrFun (crossV_eq_crossProduct (crossV (y - x) (z - x)) (crossV (v - x) (u - x))) i
    rwa [crossV_eq_crossProduct, crossV_eq_crossProduct] at hcr
  rw [← hlhs, h1, ← dotV_eq_dotProduct, ← dotV_eq_dotProduct, crossV_eq_crossProduct]
  module

/-- Membership in `affGt {x, v} {u}` preserves non-collinearity with `{x, v}`. -/
theorem aff_gt_imp_not_collinear {x v u w : V3}
    (hnc : ¬ Collinear3 x v u) (hw : w ∈ affGt {x, v} {u}) :
    ¬ Collinear3 x v w := by
  have hxv : x ≠ v := fun he => hnc (collinear3_of_eq he.symm)
  obtain ⟨c, hc0, k, hw_eq⟩ := (affGt_pair_iff hxv (fun he => hnc (collinear3_pair_left he))
    (fun he => hnc (collinear3_pair_right he))).mp hw
  intro hcol
  obtain ⟨c', hw_eq2⟩ := (collinear3_iff_smul hxv.symm).mp hcol
  exact hnc (collinear3_of_smul_eq hxv.symm hc0.ne'
    (by rw [sub_smul, eq_sub_iff_add_eq, ← hw_eq, hw_eq2]))

/-- A point strictly inside the open sector `affGt {x} {v, u}` is non-collinear with `x, v`. -/
theorem properties_of_collinear4_points_fan {x v u : V3} {v1 : V3}
    (hnc : ¬ Collinear3 x v u) (hv1 : v1 ∈ affGt {x} {v, u}) :
    ¬ Collinear3 x v1 v := by
  rw [aff_gt_1_2 (disjoint_of_not_collinear3' hnc)] at hv1
  obtain ⟨t1, t2, t3, _, ht3, hone, rfl⟩ := hv1
  intro hcol
  have hv1x : t1 • x + t2 • v + t3 • u - x = t2 • (v - x) + t3 • (u - x) := by
    rw [show t1 = 1 - t2 - t3 by linarith]; module
  have hxv : x ≠ v := fun he => hnc (collinear3_of_eq he.symm)
  have hcol' : Collinear3 x v (t1 • x + t2 • v + t3 • u) := by
    show Collinear ℝ ({x, v, t1 • x + t2 • v + t3 • u} : Set V3)
    rw [show ({x, v, t1 • x + t2 • v + t3 • u} : Set V3) = {x, t1 • x + t2 • v + t3 • u, v} by
      ext; simp; tauto]; exact hcol
  obtain ⟨c, hc⟩ := (collinear3_iff_smul hxv.symm).mp hcol'
  exact hnc (collinear3_of_smul_eq hxv.symm ht3.ne' (by
    rw [sub_smul, eq_sub_iff_add_eq, add_comm]; exact hv1x.symm.trans hc))

/-- A point strictly inside `affGt {x} {v, u}` sees `v` and `u` at azimuth `π`. -/
theorem aff_gt2_subset_aff_ge {x v u : V3} {v1 : V3}
    (hdis : Disjoint ({x} : Set V3) {v, u})
    (hncu : ¬ Collinear3 x v1 u) (hncv : ¬ Collinear3 x v1 v)
    (hv1 : v1 ∈ affGt {x} {v, u}) :
    azim x v1 v u = Real.pi := by
  rw [aff_gt_1_2 hdis] at hv1
  obtain ⟨t1, t2, t3, ht2, ht3, hone, hv1_eq⟩ := hv1
  have hv1x : v1 - x = t2 • (v - x) + t3 • (u - x) := by
    rw [hv1_eq, show t1 = 1 - t2 - t3 by linarith]; module
  rw [azim_sub_self]
  have hncv0 : ¬ Collinear3 0 (v1 - x) (v - x) := fun h => hncv (collinear3_zero_sub'.mpr h)
  have hncu0 : ¬ Collinear3 0 (v1 - x) (u - x) := fun h => hncu (collinear3_zero_sub'.mpr h)
  have hsin0 : Real.sin (azim 0 (v1 - x) (v - x) (u - x)) = 0 := by
    obtain ⟨c, hc, hform⟩ := crossV_dot_eq_mul_sin_azim hncv0 hncu0
    have hdot0 : dotV (crossV (v1 - x) (v - x)) (u - x) = 0 := by
      rw [hv1x, crossV_add_left, crossV_smul_left, crossV_smul_left, crossV_self, smul_zero,
        zero_add, dotV_smul_left, crossV_dot_self_left, mul_zero]
    exact (mul_eq_zero.mp (hdot0 ▸ hform.symm)).resolve_left hc.ne'
  have hne0 : azim 0 (v1 - x) (v - x) (u - x) ≠ 0 := fun haz0 => by
    obtain ⟨c, hc, k, hck⟩ := (affGt_pair_iff (fun h => hncv0 (collinear3_of_eq h.symm))
      (fun h => hncu0 (collinear3_pair_left h)) (fun h => hncu0 (collinear3_pair_right h))).mp
      ((azim_eq_zero_iff hncv0 hncu0).mp haz0)
    simp only [sub_zero] at hck
    have hrel : (c + k * t3) • (u - x) = (1 - k * t2) • (v - x) := by
      rw [hv1x] at hck
      have h0 : v - x - (c • (u - x) + k • (t2 • (v - x) + t3 • (u - x))) = 0 := sub_eq_zero.mpr hck
      exact (sub_eq_zero.mp (by linear_combination (norm := module) h0)).symm
    have hzero_c : c + k * t3 = 0 := by_contra fun hne => hncv0 <| by
      have hu_v : u - x = ((c + k * t3)⁻¹ * (1 - k * t2)) • (v - x) := by
        calc u - x = ((c + k * t3)⁻¹ * (c + k * t3)) • (u - x) := by rw [inv_mul_cancel₀ hne, one_smul]
          _ = ((c + k * t3)⁻¹ * (1 - k * t2)) • (v - x) := by rw [← smul_smul, hrel, smul_smul]
      have hcol : Collinear3 0 (v - x) (v1 - x) :=
        (collinear3_iff_smul (fun h => hncv0 (collinear3_pair_left h))).mpr
          ⟨t2 + t3 * ((c + k * t3)⁻¹ * (1 - k * t2)), by simp only [sub_zero]; rw [hv1x, hu_v]; module⟩
      show Collinear ℝ ({(0 : V3), v1 - x, v - x} : Set V3)
      rw [show ({(0 : V3), v1 - x, v - x} : Set V3) = {0, v - x, v1 - x} by ext; simp; tauto]; exact hcol
    have hzero_v : 1 - k * t2 = 0 := by_contra fun hne => by
      rw [hzero_c, zero_smul] at hrel
      exact hncv0 (collinear3_pair_left ((smul_eq_zero.mp hrel.symm).resolve_left hne))
    nlinarith
  have h0le := azim_nonneg 0 (v1 - x) (v - x) (u - x)
  have hlt2pi := azim_lt_two_pi 0 (v1 - x) (v - x) (u - x)
  by_cases hle : azim 0 (v1 - x) (v - x) (u - x) ≤ Real.pi
  · rcases eq_or_lt_of_le hle with hp | hp
    · exact hp
    · exact absurd hsin0 (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h0le hne0.symm) hp).ne'
  · push Not at hle
    have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hle) (by linarith)
    rw [Real.sin_sub_pi] at hpos; linarith

end Kepler.Text
