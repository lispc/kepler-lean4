-- Consolidated from: WedgeAzimOrder, InteriorAngle
module

public import Kepler.Text.Local.LocalFan.OrbitKit

@[expose] public section

/-! ### Section: `WedgeAzimOrder` -/
section
/-!
# Local Fan Wedge Geometry and Azimuth Ordering (`local_lemmas.hl` Part 2, `KOMWBWC`)

Port of the affine-wedge and cyclic azimuth ordering theorems from Flyspeck
`local/local_lemmas.hl`.
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

theorem COLLINEAR_ONCE_VEC_0 {x : V3} (hx : x ≠ 0) (y : V3) :
    Collinear ℝ ({0, x, y} : Set V3) ↔ ∃ t : ℝ, y = t • x := by
  rw [collinear_triple_iff]
  constructor
  · intro h
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h.resolve_right hx.symm)
    exact ⟨r, by simpa [AffineMap.lineMap_apply] using hr.symm⟩
  · rintro ⟨t, rfl⟩
    exact Or.inl (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, by simp [AffineMap.lineMap_apply]⟩)

theorem AFF_GE11 (x v : V3) (hxv : x ≠ v) :
    affGe ({x} : Set V3) ({v} : Set V3) =
      {y : V3 | ∃ t1 t2 : ℝ, 0 ≤ t2 ∧ t1 + t2 = 1 ∧ y = t1 • x + t2 • v} := by
  have hfin : (({x} ∪ {v} : Set V3) : Set V3).Finite := by simp
  have hEq : hfin.toFinset = ({x, v} : Finset V3) := by ext w; simp [or_comm]
  ext y; constructor
  · rintro ⟨f, hf, hy2, hsgn, hsum⟩
    have hE : hf.toFinset = ({x, v} : Finset V3) := by ext w; simp [or_comm]
    rw [hE, Finset.sum_pair hxv] at hy2 hsum
    exact ⟨f x, f v, hsgn v rfl, hsum, hy2⟩
  · rintro ⟨t1, t2, ht2, hsum, hy2⟩
    refine ⟨fun w => if w = v then t2 else t1, hfin, ?_, ?_, ?_⟩
    · rw [hEq, Finset.sum_pair hxv]; simp [hxv, hy2]
    · rintro w rfl; simpa using ht2
    · rw [hEq, Finset.sum_pair hxv]; simp [hxv, hsum]

theorem X_IN_AFF_GE11 (x c : V3) (hcx : c ≠ x) : x ∈ affGe ({c} : Set V3) ({x} : Set V3) := by
  rw [AFF_GE11 c x hcx]; exact ⟨0, 1, zero_le_one, zero_add 1, by simp⟩

theorem FAN_IN_AFF_GE_IMP_EQ {x a b v : V3} (hfan : FAN x V E) (hv : v ∈ V)
    (he : ({a, b} : Set V3) ∈ E) (hmem : v ∈ affGe ({x} : Set V3) ({a, b} : Set V3)) :
    v = a ∨ v = b := by
  by_contra hcase
  have hvx : v ≠ x := FAN_IMP_V_DIFF hfan v hv
  have h7 := hfan.2.2.2.2.2 {a, b} (Set.mem_union_left _ he) {v} (Set.mem_union_right _ ⟨v, hv, rfl⟩)
  have habv : (({a, b} : Set V3) ∩ {v}) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨h1, h2⟩ => by
      have hzv : z = v := h2; subst hzv; exact hcase h1
  have hint : v ∈ affGe {x} (∅ : Set V3) := habv ▸ h7 ▸ ⟨hmem, X_IN_AFF_GE11 v x hvx.symm⟩
  obtain ⟨f, hfin, hval, -, hsum⟩ := hint
  have hTs : hfin.toFinset = {x} := by ext; simp
  rw [hTs, Finset.sum_singleton] at hval hsum
  exact hvx (by simpa [hsum] using hval)

theorem AFF_GE22 (a b x y : V3) (hdis : Disjoint ({a, b} : Set V3) ({x, y} : Set V3)) :
    affGe ({a, b} : Set V3) ({x, y} : Set V3) =
      {z : V3 | ∃ aa bb xx yy : ℝ, 0 ≤ xx ∧ 0 ≤ yy ∧
        aa + bb + xx + yy = 1 ∧ z = aa • a + bb • b + xx • x + yy • y} := by
  have hd' := Set.disjoint_left.mp hdis
  have hdisF : Disjoint ({a, b} : Finset V3) ({x, y} : Finset V3) :=
    Finset.disjoint_left.mpr fun w hw1 hw2 => hd' (by simpa using hw1) (by simpa using hw2)
  have sum_pair_V3 : ∀ (u v : V3) (g : V3 → V3),
      ∑ w ∈ ({u, v} : Finset V3), g w = g u + (if u = v then 0 else g v) := fun u v g => by
    by_cases huv : u = v <;> simp [huv]
  have sum_pair_R : ∀ (u v : V3) (g : V3 → ℝ),
      ∑ w ∈ ({u, v} : Finset V3), g w = g u + (if u = v then 0 else g v) := fun u v g => by
    by_cases huv : u = v <;> simp [huv]
  ext z; constructor
  · rintro ⟨f, hfin, hval, hpos, hsum⟩
    have hT : hfin.toFinset = ({a, b} : Finset V3) ∪ {x, y} := by ext w; simp; tauto
    rw [hT, Finset.sum_union hdisF, sum_pair_V3, sum_pair_V3] at hval
    rw [hT, Finset.sum_union hdisF, sum_pair_R, sum_pair_R] at hsum
    refine ⟨f a, if a = b then 0 else f b, f x, if x = y then 0 else f y,
      hpos x (by simp), by split_ifs; exacts [le_rfl, hpos y (by simp)], by linarith, ?_⟩
    rw [hval]; split_ifs <;> module
  · rintro ⟨aa, bb, xx, yy, hxx, hyy, hone, hzy⟩
    have hfin : (({a, b} : Set V3) ∪ {x, y}).Finite := by simp
    let f : V3 → ℝ := fun w =>
      (if w = a then aa else 0) + (if w = b then bb else 0) +
      (if w = x then xx else 0) + (if w = y then yy else 0)
    have hmem : a ∈ hfin.toFinset ∧ b ∈ hfin.toFinset ∧ x ∈ hfin.toFinset ∧ y ∈ hfin.toFinset := by
      simp
    refine ⟨f, hfin, ?_, ?_, ?_⟩
    · simp only [f, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq', hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, ↓reduceIte, hzy]
    · intro w hw
      have hwa : w ≠ a := fun h => hd' (by simp [h]) hw
      have hwb : w ≠ b := fun h => hd' (by simp [h]) hw
      simp only [f, hwa, hwb, ↓reduceIte, zero_add]
      split_ifs <;> linarith
    · simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', hmem.1, hmem.2.1,
        hmem.2.2.1, hmem.2.2.2, ↓reduceIte, hone]

theorem AZIM_EQ_0_GE_ALT2 (v0 v1 w x : V3) (hw : ¬ Collinear ℝ ({v0, v1, w} : Set V3)) :
    azim v0 v1 w x = 0 ↔ x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3) := by
  have hv0v1 : v0 ≠ v1 := fun he => hw (collinear3_of_eq he.symm)
  have hw0 : w ≠ v0 := fun he => hw (collinear3_pair_left he)
  have hw1' : w ≠ v1 := fun he => hw (collinear3_pair_right he)
  have hdisj : Disjoint ({v0, v1} : Set V3) {w} :=
    Set.disjoint_singleton_right.mpr (by simp [hw0, hw1'])
  by_cases hxc : Collinear ℝ ({v0, v1, x} : Set V3)
  · have hax0 : azim v0 v1 w x = 0 := by unfold azim; simp [Collinear3, hxc]
    refine ⟨fun _ => ?_, fun _ => hax0⟩
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      ((collinear_triple_iff.mp hxc).resolve_right hv0v1)
    rw [mem_affGe_pair hdisj hv0v1]
    exact ⟨1 - t, t, 0, le_rfl, by ring, by
      rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module⟩
  · rw [azim_eq_zero_iff_alt hw hxc]
    constructor
    · rintro ⟨f, hfin, hval, hpos, hsum⟩
      exact ⟨f, hfin, hval, fun u hu => (hpos u hu).le, hsum⟩
    · rintro ⟨f, hfin, hval, hpos, hsum⟩
      have hT : hfin.toFinset = ({v0, v1, w} : Finset V3) := by ext z; simp; tauto
      have hval' := hval; have hsum' := hsum
      rw [hT, Finset.sum_insert (by simp [hv0v1, hw0.symm]),
        Finset.sum_insert (by simp [hw1'.symm]), Finset.sum_singleton] at hval' hsum'
      have hfw : f w ≠ 0 := fun h0 => by
        rw [h0, zero_smul, add_zero] at hval'
        rw [h0, add_zero] at hsum'
        exact hxc (collinear_triple_iff.mpr (Or.inl (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
          ⟨f v1, by
            rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hval',
              show f v0 = 1 - f v1 by linarith]
            module⟩)))
      exact ⟨f, hfin, hval, fun u hu => hu ▸ lt_of_le_of_ne (hpos w rfl) hfw.symm, hsum⟩

theorem WEDGE_GE_EQ_AFF_GE {v0 v1 w1 w2 : V3} (hlt : azim v0 v1 w1 w2 < Real.pi)
    (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3))
    (hw2 : ¬ Collinear ℝ ({v0, v1, w2} : Set V3)) :
    wedgeGe_p2 v0 v1 w1 w2 = affGe ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
  have hv0v1 : v0 ≠ v1 := fun he => hw1 (collinear3_of_eq he.symm)
  have hw1v0 : w1 ≠ v0 := fun he => hw1 (collinear3_pair_left he)
  have hw1v1 : w1 ≠ v1 := fun he => hw1 (collinear3_pair_right he)
  have hw2v0 : w2 ≠ v0 := fun he => hw2 (collinear3_pair_left he)
  have hw2v1 : w2 ≠ v1 := fun he => hw2 (collinear3_pair_right he)
  have hdisj1 : Disjoint ({v0, v1} : Set V3) {w1} :=
    Set.disjoint_singleton_right.mpr (by simp [hw1v0, hw1v1])
  have hdisj2 : Disjoint ({v0, v1} : Set V3) {w2} :=
    Set.disjoint_singleton_right.mpr (by simp [hw2v0, hw2v1])
  have hdisj12 : Disjoint ({v0, v1} : Set V3) {w1, w2} :=
    Set.disjoint_left.mpr fun u hu1 hu2 => by
      rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;> simp_all
  have hMono1 : ∀ z, z ∈ affGe {v0, v1} {w1} → z ∈ affGe {v0, v1} {w1, w2} := fun z hz => by
    obtain ⟨t1, t2, t3, ht3, hsumt, hzq⟩ := (mem_affGe_pair hdisj1 hv0v1).mp hz
    exact (AFF_GE22 v0 v1 w1 w2 hdisj12).symm ▸
      ⟨t1, t2, t3, 0, ht3, le_rfl, by linarith, by simp [hzq]⟩
  have hMono4 : ∀ z, z ∈ affGt {v0, v1} {w2} → z ∈ affGe {v0, v1} {w1, w2} := fun z hz => by
    obtain ⟨c, hc, h, hzq⟩ := (affGt_pair_iff hv0v1 hw2v0 hw2v1).mp hz
    exact (AFF_GE22 v0 v1 w1 w2 hdisj12).symm ▸
      ⟨1 - c - h, h, 0, c, le_rfl, hc.le, by ring, by
        have : z = v0 + (c • (w2 - v0) + h • (v1 - v0)) := by rw [← hzq]; module
        rw [this]; module⟩
  by_cases hw20 : azim v0 v1 w1 w2 = 0
  · ext z; constructor
    · rintro ⟨hle1, hle2⟩
      exact hMono1 z ((AZIM_EQ_0_GE_ALT2 v0 v1 w1 z hw1).mp (le_antisymm (hw20 ▸ hle2) hle1))
    · intro hz
      obtain ⟨aa, bb, xx, yy, hxx, hyy, hone, hzy⟩ := (AFF_GE22 v0 v1 w1 w2 hdisj12 ▸ hz)
      obtain ⟨t1, t2, t3, ht3, hsumt, hw2q⟩ :=
        (mem_affGe_pair hdisj1 hv0v1).mp ((AZIM_EQ_0_GE_ALT2 v0 v1 w1 w2 hw1).mp hw20)
      have hz0 : azim v0 v1 w1 z = 0 := (AZIM_EQ_0_GE_ALT2 v0 v1 w1 z hw1).mpr <|
        (mem_affGe_pair hdisj1 hv0v1).mpr ⟨aa + yy * t1, bb + yy * t2, xx + yy * t3,
          add_nonneg hxx (mul_nonneg hyy ht3), by linear_combination hone + yy * hsumt,
          by rw [hzy, hw2q]; module⟩
      exact ⟨azim_nonneg _ _ _ _, by rw [hw20, hz0]⟩
  · have h0w2 : 0 < azim v0 v1 w1 w2 := lt_of_le_of_ne (azim_nonneg _ _ _ _) (Ne.symm hw20)
    ext z; constructor
    · rintro ⟨hle1, hle2⟩
      by_cases hz0 : azim v0 v1 w1 z = 0
      · exact hMono1 z ((AZIM_EQ_0_GE_ALT2 v0 v1 w1 z hw1).mp hz0)
      · have hncz : ¬ Collinear ℝ ({v0, v1, z} : Set V3) := fun hc =>
          hz0 (by unfold azim; simp [Collinear3, hc])
        by_cases heq : azim v0 v1 w1 z = azim v0 v1 w1 w2
        · exact hMono4 z ((azim_eq_azim_iff_alt hw1 hncz hw2).mp heq)
        · have hzW : z ∈ affGt {v0, v1} {w1, w2} :=
            wedge_eq_affGt hw1 hw2 h0w2 hlt ▸
              ⟨hncz, lt_of_le_of_ne hle1 (Ne.symm hz0), lt_of_le_of_ne hle2 heq⟩
          obtain ⟨t1, t2, t3, t4, ht3, ht4, hsumt, hzq⟩ := affGt2_2 hdisj12 ▸ hzW
          exact (AFF_GE22 v0 v1 w1 w2 hdisj12).symm ▸ ⟨t1, t2, t3, t4, ht3.le, ht4.le, hsumt, hzq⟩
    · intro hz
      obtain ⟨aa, bb, xx, yy, hxx, hyy, hone, hzy⟩ := (AFF_GE22 v0 v1 w1 w2 hdisj12 ▸ hz)
      by_cases hyy0 : yy = 0
      · have haz0 : azim v0 v1 w1 z = 0 := (AZIM_EQ_0_GE_ALT2 v0 v1 w1 z hw1).mpr <|
          (mem_affGe_pair hdisj1 hv0v1).mpr ⟨aa, bb, xx, hxx, by linarith, by simp [hzy, hyy0]⟩
        exact ⟨azim_nonneg _ _ _ _, haz0.symm ▸ azim_nonneg _ _ _ _⟩
      · have hyypos : 0 < yy := lt_of_le_of_ne hyy (Ne.symm hyy0)
        by_cases hxx0 : xx = 0
        · have hzGt : z ∈ affGt {v0, v1} {w2} := (affGt_pair_iff hv0v1 hw2v0 hw2v1).mpr
            ⟨yy, hyypos, bb, by
              rw [hzy, hxx0, zero_smul, add_zero, show aa = 1 - bb - yy by linarith]; module⟩
          have hncz : ¬ Collinear ℝ ({v0, v1, z} : Set V3) := fun hcol => by
            obtain ⟨c, hc, h, hzq⟩ := (affGt_pair_iff hv0v1 hw2v0 hw2v1).mp hzGt
            obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
              ((collinear_triple_iff.mp hcol).resolve_right hv0v1)
            have ht2 : z - v0 = t • (v1 - v0) := by
              rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
            have h6 : w2 - v0 = ((t - h) / c) • (v1 - v0) :=
              smul_right_injective _ hc.ne' <| by
                dsimp only; rw [smul_smul, mul_div_cancel₀ _ hc.ne', sub_smul, ← ht2, hzq]; abel
            exact hw2 (collinear_triple_iff.mpr (Or.inl (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
              ⟨(t - h) / c, by
                rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← h6]; module⟩)))
          exact ⟨azim_nonneg _ _ _ _, ((azim_eq_azim_iff_alt hw1 hncz hw2).mpr hzGt).le⟩
        · have hzGt : z ∈ Kepler.Geom.wedge v0 v1 w1 w2 :=
            (wedge_eq_affGt hw1 hw2 h0w2 hlt).symm ▸ (affGt2_2 hdisj12).symm ▸
              ⟨aa, bb, xx, yy, lt_of_le_of_ne hxx (Ne.symm hxx0), hyypos, hone, hzy⟩
          exact ⟨hzGt.2.1.le, hzGt.2.2.le⟩

theorem la5_dot_cross_cyclic (a b c : Fin 3 → ℝ) :
    (crossProduct a b) ⬝ᵥ c = a ⬝ᵥ (crossProduct b c) := by
  rw [dotProduct_comm, triple_product_permutation c a b]

theorem la5_collinear3_rotate {a b c : V3} :
    Collinear ℝ ({a, b, c} : Set V3) ↔ Collinear ℝ ({b, c, a} : Set V3) :=
  ⟨Collinear.subset (by intro z hz; simp at hz ⊢; tauto),
   Collinear.subset (by intro z hz; simp at hz ⊢; tauto)⟩

theorem la5_collinear3_swap23 {a b c : V3} :
    Collinear ℝ ({a, b, c} : Set V3) ↔ Collinear ℝ ({a, c, b} : Set V3) :=
  ⟨Collinear.subset (by intro z hz; simp at hz ⊢; tauto),
   Collinear.subset (by intro z hz; simp at hz ⊢; tauto)⟩

theorem la5_noncol_triple_of_dot_cross_pos {a b c : V3}
    (hpos : 0 < (crossProduct ((a : V3) : Fin 3 → ℝ) ((b : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((c : V3) : Fin 3 → ℝ)) :
    ¬ Collinear ℝ ({(0:V3), a, b} : Set V3) ∧
      ¬ Collinear ℝ ({(0:V3), a, c} : Set V3) ∧
      ¬ Collinear ℝ ({(0:V3), b, c} : Set V3) ∧
      0 < azim 0 c a b ∧ azim 0 c a b < Real.pi := by
  have hnc_of_nz : ∀ {p q : V3}, crossProduct (p : Fin 3 → ℝ) (q : Fin 3 → ℝ) ≠ 0 →
      ¬ Collinear ℝ ({(0:V3), p, q} : Set V3) := fun hne hc =>
    hne (la5_toLp_eq_zero.mp (by simpa [sub_zero] using COLLINEAR_CROSS_0.mp hc))
  have hncAB := hnc_of_nz (p := a) (q := b) fun hz => by simp [hz] at hpos
  have hncAC := hnc_of_nz (p := a) (q := c) fun hz => by
    have h1 : (crossProduct (a : Fin 3 → ℝ) (c : Fin 3 → ℝ)) ⬝ᵥ (b : Fin 3 → ℝ) = 0 := by
      simp [hz]
    rw [la5_dot_cross_cyclic, ← cross_anticomm b c, dotProduct_neg, ← la5_dot_cross_cyclic] at h1
    linarith
  have hncBC := hnc_of_nz (p := b) (q := c) fun hz => by
    have h1 : (crossProduct (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)) ⬝ᵥ (a : Fin 3 → ℝ) = 0 := by
      simp [hz]
    rw [la5_dot_cross_cyclic, triple_product_permutation b c a, dotProduct_comm] at h1
    linarith
  have h4 : 0 < (crossProduct (c : Fin 3 → ℝ) (a : Fin 3 → ℝ)) ⬝ᵥ (b : Fin 3 → ℝ) := by
    rwa [la5_dot_cross_cyclic, dotProduct_comm]
  exact ⟨hncAB, hncAC, hncBC, MIXED_PROD_POS_IMP_RANGE_AZIM
    (mt la5_collinear3_swap23.mp hncAC) (mt la5_collinear3_swap23.mp hncBC) h4⟩

theorem la5_affSpan_origin_mem_span {v w z : V3}
    (hmem : z ∈ affineSpan ℝ (insert (0:V3) ({v, w} : Set V3))) :
    z ∈ Submodule.span ℝ ({v, w} : Set V3) :=
  (affineSpan_le.mpr (by
    rintro x (rfl | rfl | rfl)
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)) :
    affineSpan ℝ (insert (0:V3) ({v, w} : Set V3)) ≤
      (Submodule.span ℝ ({v, w} : Set V3)).toAffineSubspace) hmem

theorem RHO_NODE_IS_SUCCESEOR_AZIM (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ x : V3, ∀ n : ℕ, x = (rhoNode1_p2 FF)^[n] v → n < l →
      ∀ y : V3, y ∈ U → y ≠ x → y ≠ rhoNode1_p2 FF x →
        azim 0 e x (rhoNode1_p2 FF x) < azim 0 e x y := by
  have hfan := la5_FAN_of_localFan h
  have hmemV := LOCAL_FAN_ITER_RHO_NODE_IN_V h hv
  have hVne0 := FAN_IMP_V_DIFF hfan
  intro x n hxn hnl y hyU hyx hyrho
  have hpos := RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT h hv hU hP h0 hsub he n hnl
  subst hxn
  set x : V3 := (rhoNode1_p2 FF)^[n] v
  set sx : V3 := (rhoNode1_p2 FF)^[n + 1] v
  have hsx : sx = rhoNode1_p2 FF x := Function.iterate_succ_apply' _ n v
  have hposF : 0 < (crossProduct (x : Fin 3 → ℝ) (sx : Fin 3 → ℝ)) ⬝ᵥ (e : Fin 3 → ℝ) := hpos
  obtain ⟨hncXS, hncXE, hncSE, -, hazimπ⟩ := la5_noncol_triple_of_dot_cross_pos hposF
  have hx0 : (0:V3) ≠ x := (hVne0 x (hmemV n)).symm
  have hsx0 : (0:V3) ≠ sx := (hVne0 sx (hmemV (n + 1))).symm
  have hxsx : x ≠ sx := fun hc => hncXS (by rw [hc]; simpa using collinear_pair ℝ (0:V3) sx)
  by_cases hyCone : y ∈ affGe {(0:V3)} {x, sx}
  · exfalso
    obtain ⟨k, -, rfl⟩ := hU.symm ▸ hyU
    have hE : ({x, sx} : Set V3) ∈ E := LOCAL_FAN_IN_FF_IN_ORD_PAIRS h
      (hsx ▸ (LOCAL_FAN_RHO_NODE_PROS h).1 x (hmemV n))
    rcases FAN_IN_AFF_GE_IMP_EQ hfan (hmemV k) hE hyCone with h1 | h1
    · exact hyx h1
    · exact hyrho (h1.trans hsx)
  · have hPdet : affineSpan ℝ ({(0:V3), x, sx} : Set V3) = P :=
      THREE_NOT_COLL_DETER_PLANE hP (fun z hz => by
        rcases hz with rfl | rfl | rfl
        · exact h0
        · exact hsub (hU ▸ ⟨n, by omega, rfl⟩)
        · exact hsub (hU ▸ ⟨n + 1, by omega, rfl⟩)) hncXS
    obtain ⟨a, b, hyab⟩ := Submodule.mem_span_pair.mp
      (la5_affSpan_origin_mem_span (hPdet ▸ hsub hyU))
    have hdis : Disjoint ({(0:V3), e} : Set V3) {x, sx} :=
      Set.disjoint_left.mpr fun z hz1 hz2 => by
        rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
        · exact hx0 (h1.symm.trans h2)
        · exact hsx0 (h1.symm.trans h2)
        · have heq : e = x := h1.symm.trans h2
          exact hncXE (by rw [heq]; simpa using collinear_pair ℝ (0:V3) x)
        · have heq : e = sx := h1.symm.trans h2
          exact hncSE (by rw [heq]; simpa using collinear_pair ℝ (0:V3) sx)
    have hnotGt : y ∉ affGe {(0:V3), e} {x, sx} := fun hmemGt => by
      obtain ⟨t1, t2, t3, t4, ht3, ht4, -, hyeq⟩ := (AFF_GE22 0 e x sx hdis ▸ hmemGt)
      have hd : (x : Fin 3 → ℝ) ⬝ᵥ crossProduct (x : Fin 3 → ℝ) (sx : Fin 3 → ℝ) = 0 :=
        dot_self_cross _ _
      have hsd : (sx : Fin 3 → ℝ) ⬝ᵥ crossProduct (x : Fin 3 → ℝ) (sx : Fin 3 → ℝ) = 0 :=
        dot_cross_self _ _
      have h1 : (y : Fin 3 → ℝ) ⬝ᵥ crossProduct (x : Fin 3 → ℝ) (sx : Fin 3 → ℝ) = 0 := by
        rw [← hyab]; change (a • (x : Fin 3 → ℝ) + b • (sx : Fin 3 → ℝ)) ⬝ᵥ _ = 0
        simp [add_dotProduct, smul_dotProduct, hd, hsd]
      have h2 : (y : Fin 3 → ℝ) ⬝ᵥ crossProduct (x : Fin 3 → ℝ) (sx : Fin 3 → ℝ) =
          t2 * ((crossProduct (x : Fin 3 → ℝ) (sx : Fin 3 → ℝ)) ⬝ᵥ (e : Fin 3 → ℝ)) := by
        rw [hyeq, smul_zero, zero_add]
        change (t2 • (e : Fin 3 → ℝ) + t3 • (x : Fin 3 → ℝ) + t4 • (sx : Fin 3 → ℝ)) ⬝ᵥ _ = _
        simp [add_dotProduct, smul_dotProduct, dotProduct_comm, hd, hsd]
      have ht2z : t2 = 0 := (mul_eq_zero.mp (h2.symm.trans h1)).resolve_right hposF.ne'
      exact hyCone (Affsign.of_triple t3 t4 ht3 ht4 (by simpa [ht2z] using hyeq) hx0 hsx0 hxsx)
    have hnotWedge : y ∉ wedgeGe_p2 0 e x sx :=
      (WEDGE_GE_EQ_AFF_GE hazimπ (mt la5_collinear3_swap23.mp hncXE)
        (mt la5_collinear3_swap23.mp hncSE)).symm ▸ hnotGt
    rw [← hsx]
    exact lt_of_not_ge ((not_and_or.mp hnotWedge).resolve_left (not_not.mpr (azim_nonneg _ _ _ _)))

theorem FIRST_AZIM_CYCLE_EQ_RHO_NODE (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ x : V3, ∀ n : ℕ, x = (rhoNode1_p2 FF)^[n] v → n < l →
      azimCycle_p2 U 0 e x = rhoNode1_p2 FF x := by
  intro x n hxn hnl
  obtain ⟨hne0c, hfinU, hlineU, hinterU⟩ := LOCAL_FAN_IMP_CYCLIC_SET h hv hU hP h0 hsub he
  have hpos := RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT h hv hU hP h0 hsub he n hnl
  subst hxn
  set x : V3 := (rhoNode1_p2 FF)^[n] v
  obtain ⟨-, hncXE, -, -, -⟩ := la5_noncol_triple_of_dot_cross_pos hpos
  have hne : rhoNode1_p2 FF x ≠ x :=
    (LOCAL_FAN_CHARACTER_OF_RHO_NODE h (LOCAL_FAN_ITER_RHO_NODE_IN_V h hv n)).1
  have hrhoU : rhoNode1_p2 FF x ∈ U :=
    hU ▸ ⟨n + 1, by omega, Function.iterate_succ_apply' _ n v⟩
  refine IDENTIFY_AZIM_CYCLE_p2 hne0c hfinU hlineU hinterU
    (fun hc => hne (hc hrhoU))
    (fun hc => hncXE (la5_collinear3_swap23.mp (la5_collinear3_rotate.mp hc)))
    hne hrhoU fun q hq hqx => ?_
  by_cases hrq : q = rhoNode1_p2 FF x
  · subst hrq; exact Or.inr ⟨rfl, le_rfl⟩
  · exact Or.inl (RHO_NODE_IS_SUCCESEOR_AZIM h hv hU hP h0 hsub he x n rfl hnl q hq hqx hrq)

theorem SEQUENCE_OF_RHO_NODE_IS_SUC (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ x : V3, ∀ n : ℕ, x = (rhoNode1_p2 FF)^[n] v → n < l →
      ∀ y : V3, y ∈ U → y ≠ x → y ≠ rhoNode1_p2 FF x →
        azim 0 e y x < azim 0 e y (rhoNode1_p2 FF x) := by
  intro x n hxn hnl y hyU hyx hyrho
  have hcyc := LOCAL_FAN_IMP_CYCLIC_SET h hv hU hP h0 hsub he
  have hne0 : e ≠ 0 := hcyc.1.symm
  have hnc : ∀ z ∈ U, ¬ Collinear3 0 e z := fun z hz hc =>
    CYCLIC_SET_IMP_NOT_COLLINEAR hcyc z hz (la5_collinear3_rotate.mpr hc)
  have hncx := hnc x (by rw [← hU]; exact ⟨n, by omega, hxn.symm⟩)
  have hncsx := hnc (rhoNode1_p2 FF x) (by
    rw [← hU]; exact ⟨n + 1, by omega, hxn ▸ Function.iterate_succ_apply' _ n v⟩)
  have hncy := hnc y hyU
  have hsuc := RHO_NODE_IS_SUCCESEOR_AZIM h hv hU hP h0 hsub he x n hxn hnl y hyU hyx hyrho
  have hsum := sum4_azim_fan hne0 hncx hncsx hncy hsuc.le
  have hposx : 0 < azim 0 e x (rhoNode1_p2 FF x) := by
    have hpos := RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT h hv hU hP h0 hsub he n hnl
    rw [Function.iterate_succ_apply', ← hxn] at hpos
    exact (la5_noncol_triple_of_dot_cross_pos hpos).2.2.2.1
  have hmid : azim 0 e (rhoNode1_p2 FF x) y ≠ 0 := fun h0 => by linarith
  have hxy0 : azim 0 e x y ≠ 0 := fun h0 => by linarith [azim_nonneg 0 e x (rhoNode1_p2 FF x)]
  simp only [azim_compl hncx hncy, azim_compl hncsx hncy, hxy0, hmid, ↓reduceIte]; linarith

theorem V_AZIM_SMALLEST_ELMS (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) {ls : V3}
    (hls : (rhoNode1_p2 FF)^[l] v = ls)
    (hlsne : ∀ i : ℕ, i < l → ls ≠ (rhoNode1_p2 FF)^[i] v) :
    ∀ y : V3, y ∈ U → y ≠ v → y ≠ ls → azim 0 e ls v < azim 0 e ls y := by
  intro y hyU hyv hyls
  have hlsU : ls ∈ U := hU ▸ ⟨l, le_rfl, hls⟩
  have hchain : ∀ i : ℕ, 0 < i → i < l →
      azim 0 e ls v < azim 0 e ls ((rhoNode1_p2 FF)^[i] v) := by
    intro i; induction i with
    | zero => omega
    | succ i ih =>
      intro _ hill
      have hstep := SEQUENCE_OF_RHO_NODE_IS_SUC h hv hU hP h0 hsub he
        ((rhoNode1_p2 FF)^[i] v) i rfl (by omega) ls hlsU (hlsne i (by omega))
        (fun hc => hlsne (i + 1) hill (Function.iterate_succ_apply' _ i v ▸ hc))
      rw [Function.iterate_succ_apply']
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact hstep
      · exact (ih hi (by omega)).trans hstep
  obtain ⟨k, hkle, rfl⟩ := hU.symm ▸ hyU
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (hyv rfl).elim
  · exact hchain k hk (lt_of_le_of_ne hkle fun hkl => hyls (hkl ▸ hls))

theorem AZIM_LAST_POINT_IN_RHO_SET (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) {ls : V3}
    (hls : (rhoNode1_p2 FF)^[l] v = ls)
    (hlsne : ∀ i : ℕ, i < l → ls ≠ (rhoNode1_p2 FF)^[i] v) :
    azimCycle_p2 U 0 e ls = v := by
  by_cases hl0 : l = 0
  · subst hl0
    have hvls : ls = v := hls.symm
    have hsub2 : U ⊆ {v} := by rintro z hz; obtain ⟨m, hm, rfl⟩ := hU.symm ▸ hz; simp [Nat.le_zero.mp hm]
    simp [hvls, azimCycle_p2, hsub2]
  · have hcyc := LOCAL_FAN_IMP_CYCLIC_SET h hv hU hP h0 hsub he
    have hlsU : ls ∈ U := hU ▸ ⟨l, le_rfl, hls⟩
    have hvU : v ∈ U := hU ▸ ⟨0, Nat.zero_le l, rfl⟩
    have hvls : v ≠ ls := (hlsne 0 (Nat.pos_of_ne_zero hl0)).symm
    refine IDENTIFY_AZIM_CYCLE_p2 hcyc.1 hcyc.2.1 hcyc.2.2.1 hcyc.2.2.2
      (fun hc => hvls (hc hvU)) (CYCLIC_SET_IMP_NOT_COLLINEAR hcyc ls hlsU) hvls hvU fun q hq hqls => ?_
    by_cases hvq : q = v
    · subst hvq; exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl (V_AZIM_SMALLEST_ELMS h hv hU hP h0 hsub he hls hlsne q hq hvq hqls)

private theorem la5_period_mul {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (k : ℕ) : f^[k * q] x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hqx, ih]

theorem la5_period_mod {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (n : ℕ) : f^[n] x = f^[n % q] x := by
  have hqx' : f^[q] (f^[n % q] x) = f^[n % q] x := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hqx]
  nth_rw 1 [← Nat.div_add_mod' n q]
  rw [Function.iterate_add_apply, la5_period_mul f hqx']

private theorem la5_orbit_key {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ x ∈ V, orbitF_p2 f x = V) {x : α} (hx : x ∈ V) {i j : ℕ}
    (hij2 : i ≤ j) (hij : f^[i] x = f^[j] x) : f^[j - i] x = x := by
  have hy : f^[j - i] (f^[i] x) = f^[i] x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij2, hij]
  obtain ⟨t, hxt⟩ : x ∈ orbitF_p2 f (f^[i] x) :=
    horb (f^[i] x) (horb x hx ▸ ⟨i, rfl⟩) ▸ hx
  rw [← hxt, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hy]

theorem la5_orbit_cycle {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ x ∈ V, orbitF_p2 f x = V) {x : α} (hx : x ∈ V) :
    ∃ p : ℕ, 0 < p ∧ f^[p] x = x ∧
      (∀ i j : ℕ, i < j → j < p → f^[i] x ≠ f^[j] x) ∧
      ({f^[n] x | n < p} : Set α) = V ∧ V.ncard = p := by
  have hex : ∃ n, 0 < n ∧ f^[n] x = x := by
    obtain ⟨n, hn⟩ : x ∈ orbitF_p2 f (f x) := horb (f x) (horb x hx ▸ ⟨1, rfl⟩) ▸ hx
    exact ⟨n + 1, Nat.succ_pos n, Function.iterate_succ_apply f n x ▸ hn⟩
  set p := Nat.find hex
  obtain ⟨hp0, hpx⟩ := Nat.find_spec hex
  have hdis : ∀ i j : ℕ, i < j → j < p → f^[i] x ≠ f^[j] x := fun i j hij hjp hc =>
    Nat.find_min hex (by omega : j - i < p) ⟨by omega, la5_orbit_key horb hx hij.le hc⟩
  have hset : ({f^[n] x | n < p} : Set α) = V := by
    ext y; constructor
    · rintro ⟨n, -, rfl⟩; exact horb x hx ▸ ⟨n, rfl⟩
    · intro hy
      obtain ⟨m, hm⟩ : y ∈ orbitF_p2 f x := horb x hx ▸ hy
      exact ⟨m % p, Nat.mod_lt _ hp0, (la5_period_mod f hpx m).symm.trans hm⟩
  have hInj : Set.InjOn (fun n : ℕ => f^[n] x) (Set.Iio p) := fun i hi j hj hc => by
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (hdis i j h hj hc).elim
    · exact h
    · exact (hdis j i h hi hc.symm).elim
  exact ⟨p, hp0, hpx, hdis, hset, by rw [← hset]; exact (Set.InjOn.ncard_image hInj).trans (Set.ncard_Iio_nat _)⟩

theorem la5_seg_member {p v w : V3} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (a + b) • p = a • v + b • w) : p ∈ conv0_p2 ({v, w} : Set V3) := by
  have hab : a + b ≠ 0 := by linarith
  by_cases hvw : v = w
  · subst hvw
    have hpa : p = v := smul_right_injective V3 hab (by rwa [← add_smul] at h)
    have hfin₀ : (((∅ : Set V3) ∪ {v, v})).Finite := by simp
    refine ⟨fun _ => 1, hfin₀, ?_, fun _ _ => zero_lt_one, ?_⟩ <;> simp [hpa]
  · have hp' : p = (a / (a + b)) • v + (b / (a + b)) • w := by
      have := congrArg ((a + b)⁻¹ • ·) h
      rw [inv_smul_smul₀ hab, smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div] at this
      exact this
    have hfin₀ : (((∅ : Set V3) ∪ {v, w})).Finite := by simp
    have hEq : hfin₀.toFinset = {v, w} := by ext z; simp
    refine ⟨fun z => if z = v then a / (a + b) else b / (a + b), hfin₀, ?_, ?_, ?_⟩
    · rw [hEq, Finset.sum_pair hvw]; simp [Ne.symm hvw, hp']
    · rintro z (rfl | rfl)
      · simp [div_pos ha (by linarith : 0 < a + b)]
      · simp [Ne.symm hvw, div_pos hb (by linarith : 0 < a + b)]
    · rw [hEq, Finset.sum_pair hvw]; simp [Ne.symm hvw]; field_simp

theorem la5_lineMap_seg_eq {x u v w : V3} {b' b c : ℝ}
    (hcore : b' • (u - x) = b • (v - x) + c • (w - x)) (hbc : 0 < b + c) :
    (b + c) • (AffineMap.lineMap x u (b' / (b + c))) = b • v + c • w := by
  rw [AffineMap.lineMap_apply_module', smul_add, smul_smul, mul_div_cancel₀ _ hbc.ne', hcore]; module

theorem la5_lineMap_mem_span {S : Set V3} {p q : V3} (s : ℝ)
    (hp : p ∈ (affineSpan ℝ S : Set V3)) (hq : q ∈ (affineSpan ℝ S : Set V3)) :
    AffineMap.lineMap p q s ∈ (affineSpan ℝ S : Set V3) := by
  have h2 : AffineMap.lineMap p q s -ᵥ p ∈ (affineSpan ℝ S).direction := by
    rw [AffineMap.lineMap_vsub_left]
    exact (affineSpan ℝ S).direction.smul_mem s (AffineSubspace.vsub_mem_direction hq hp)
  simpa using AffineSubspace.vadd_mem_of_mem_direction h2 hp

theorem la5_affGt_extract {x v w t : V3}
    (ht : t ∈ affGt ({x} : Set V3) ({v, w} : Set V3)) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ t - x = b • (v - x) + c • (w - x) := by
  obtain ⟨f, hfin, hvec, hpos, hsum⟩ := ht
  have hsub : t - x = ∑ z ∈ hfin.toFinset, f z • (z - x) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul, hvec]
  by_cases hvw : v = w
  · subst hvw
    by_cases hxv : x = v
    · subst hxv
      have hEq : hfin.toFinset = {x} := by ext; simp
      rw [hEq, Finset.sum_singleton, sub_self, smul_zero] at hsub
      exact ⟨1, 1, zero_lt_one, zero_lt_one, by simp [hsub]⟩
    · have hEq : hfin.toFinset = {x, v} := by ext; simp [or_comm]
      rw [hEq, Finset.sum_pair hxv, sub_self, smul_zero, zero_add] at hsub
      have hfv := hpos v (by simp)
      exact ⟨f v / 2, f v / 2, half_pos hfv, half_pos hfv, by rw [hsub]; module⟩
  · by_cases hxv : x = v
    · subst hxv
      have hEq : hfin.toFinset = {x, w} := by ext; simp
      rw [hEq, Finset.sum_pair hvw, sub_self, smul_zero, zero_add] at hsub
      exact ⟨1, f w, zero_lt_one, hpos w (by simp), by simp [hsub]⟩
    · by_cases hxw : x = w
      · subst hxw
        have hEq : hfin.toFinset = {x, v} := by ext; simp [or_comm]
        rw [hEq, Finset.sum_pair hxv, sub_self, smul_zero, zero_add] at hsub
        exact ⟨f v, 1, hpos v (by simp), zero_lt_one, by simp [hsub]⟩
      · have hEq : hfin.toFinset = {x, v, w} := by ext; simp; tauto
        rw [hEq, Finset.sum_insert (by simp [hxv, hxw]), Finset.sum_pair hvw,
          sub_self, smul_zero, zero_add] at hsub
        exact ⟨f v, f w, hpos v (by simp), hpos w (by simp), hsub⟩

theorem la5_affLt_extract {x u t : V3}
    (ht : t ∈ affLt ({x} : Set V3) ({u} : Set V3)) :
    ∃ b : ℝ, b < 0 ∧ t - x = b • (u - x) := by
  obtain ⟨f, hfin, hvec, hneg, hsum⟩ := ht
  by_cases hxu : x = u
  · subst hxu
    have hEq : hfin.toFinset = {x} := by ext; simp
    rw [hEq, Finset.sum_singleton] at hsum
    linarith [hneg x rfl]
  · have hEq : hfin.toFinset = {x, u} := by ext; simp [or_comm]
    rw [hEq, Finset.sum_pair hxu] at hvec hsum
    refine ⟨f u, hneg u rfl, ?_⟩
    have hx1 : x = (f x + f u) • x := by rw [hsum, one_smul]
    rw [hvec]; nth_rw 3 [hx1]; module

theorem la5_lineMap_reparam {a b x y : V3} {r s : ℝ} (hrs : s ≠ r)
    (hx : x = (1 - r) • a + r • b) (hy : y = (1 - s) • a + s • b) (c t : ℝ)
    (hct : r + c * (s - r) = t) :
    AffineMap.lineMap x y c = AffineMap.lineMap a b t := by
  have _ := hrs
  rw [AffineMap.lineMap_apply_module, hx, hy, AffineMap.lineMap_apply_module, ← hct]; module

theorem LOOP_MAP_IMP_DIFF_FIRST_ELMS {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ v ∈ V, orbitF_p2 f v = V) {v : α} (hv : v ∈ V) {k l : ℕ}
    (hk : k < V.ncard) (hl : l < k) : f^[k] v ≠ f^[l] v := by
  obtain ⟨p, -, -, hdis, -, hcard⟩ := la5_orbit_cycle horb hv
  intro hcon
  exact hdis 0 (k - l) (by omega) (by omega) (la5_orbit_key horb hv hl.le hcon.symm).symm

set_option linter.unusedVariables false in
theorem CARD_IMAGE_INJ2 {α β : Type*} {f : α → β} {A : Set α} {B : Set β}
    (h : Set.InjOn f A) (hfin : A.Finite) : (Set.image f A).ncard = A.ncard :=
  Set.InjOn.ncard_image h

theorem BIJ_IMP_CARD_EQ {α β : Type*} {f : α → β} {A : Set α} {B : Set β}
    (h : Set.BijOn f A B) (hfin : A.Finite) : A.ncard = B.ncard := by
  have _ := hfin; rw [← h.image_eq, Set.InjOn.ncard_image h.injOn]

theorem LOFA_IMP_DIS_ELMS (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} (hl : l < FF.ncard) :
    ∀ i : ℕ, i < l → (rhoNode1_p2 FF)^[l] v ≠ (rhoNode1_p2 FF)^[i] v := by
  obtain ⟨p, -, -, hdis, -, hcard⟩ := la5_orbit_cycle (fun x hx => LOCAL_FAN_ORBIT_MAP_V h hx) hv
  have hfinFF : FF.Finite := by
    obtain ⟨HS, -, -, -, -, -, ⟨x, hx, hFx⟩, -⟩ := h
    exact HS.darts.finite_toSet.subset (hFx ▸ HS.face_subset_darts hx)
  have hlp : l < p := by rwa [BIJ_IMP_CARD_EQ (WRGCVDR_BIJ h) hfinFF, hcard] at hl
  exact fun i hi => (hdis i l hi hlp).symm

theorem AZIM_LAST_POINT_IN_RHO_SET2 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) {ls : V3}
    (hls : (rhoNode1_p2 FF)^[l] v = ls) (hcard : l < FF.ncard) :
    azimCycle_p2 U 0 e ls = v :=
  AZIM_LAST_POINT_IN_RHO_SET h hv hU hP h0 hsub he hls
    (fun i hi => hls ▸ LOFA_IMP_DIS_ELMS h hv hcard i hi)

theorem KOMWBWC {E_ : Set (Set V3)} {V_ P U : Set V3} {l : ℕ} {FF_ : Set (V3 × V3)}
    {e ls v : V3}
    (h : localFan_p2 V_ E_ FF_) (hv : v ∈ V_)
    (hU : {(rhoNode1_p2 FF_)^[n] v | n ≤ l} = U)
    (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P)
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF_ v : V3) : Fin 3 → ℝ)) : V3) = e) :
    cyclicSet_p3 U 0 e ∧
      (∀ i : ℕ, i < l →
        0 < ((WithLp.toLp 2 (crossProduct
            (((rhoNode1_p2 FF_)^[i] v : V3) : Fin 3 → ℝ)
            (((rhoNode1_p2 FF_)^[i + 1] v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (e : V3))) ∧
      (∀ x : V3, ∀ n : ℕ, x = (rhoNode1_p2 FF_)^[n] v → n < l →
        azimCycle_p2 U 0 e x = rhoNode1_p2 FF_ x) ∧
      ((rhoNode1_p2 FF_)^[l] v = ls → l < FF_.ncard → azimCycle_p2 U 0 e ls = v) :=
  ⟨LOCAL_FAN_IMP_CYCLIC_SET h hv hU hP h0 hsub he,
    RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT h hv hU hP h0 hsub he,
    FIRST_AZIM_CYCLE_EQ_RHO_NODE h hv hU hP h0 hsub he,
    fun hls hcard => AZIM_LAST_POINT_IN_RHO_SET2 h hv hU hP h0 hsub he hls hcard⟩

end Kepler.Text
end

/-! ### Section: `InteriorAngle` -/
section
/-!
# Local Fan Dart Bijections and Interior Angles (`local_lemmas.hl` Part 3, `OZQVSFF`)

Port of the dart-set decomposition, vertex-orbit bijection, and half-plane
interior-angle theorems from Flyspeck `local/local_lemmas.hl`:
* `WEDGE_GE_AZIM_LE`, `LOFA_DARTS_FF_UNION_SWITCH_FF`, `SELF_CYCLIC_IMP_BIJ`.
* `LOFA_IMP_EE_TWO_ELMS`, `LOFA_IMP_BIJ_VV`, `MOST_EXPAND_IN_WEDGE_GE`.
* `OZQVSFF` and `IN_CONV0`.
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-- HOL `WEDGE_GE_AZIM_LE` (local_lemmas.hl:1741). -/
theorem WEDGE_GE_AZIM_LE (x v0 v1 w1 w2 : V3) :
    x ∈ wedgeGe_p2 v0 v1 w1 w2 ↔ azim v0 v1 w1 x ≤ azim v0 v1 w1 w2 :=
  ⟨fun h => h.2, fun h => ⟨azim_nonneg v0 v1 w1 x, h⟩⟩

/-- HOL `IN_WEDGE_IMP_AZIM_LE` (local_lemmas.hl:1747). -/
theorem IN_WEDGE_IMP_AZIM_LE {v0 v1 w1 w2 x y : V3} (hy : y ∈ wedgeGe_p2 v0 v1 w1 w2)
    (hxy : azim v0 v1 w1 x ≤ azim v0 v1 w1 y)
    (hx : ¬ Collinear ℝ ({v0, v1, x} : Set V3))
    (hy2 : ¬ Collinear ℝ ({v0, v1, y} : Set V3))
    (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3)) :
    azim v0 v1 x y ≤ azim v0 v1 w1 w2 := by
  have e1 := sum4_azim_fan (fun h => hw1 (collinear3_of_eq h)) hw1 hx hy2 hxy
  linarith [azim_nonneg v0 v1 w1 x, hy.2]

/-- HOL `LOFA_IN_V_SO_DO_RHO_NODE_V` (local_lemmas.hl:1776). -/
theorem LOFA_IN_V_SO_DO_RHO_NODE_V (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    rhoNode1_p2 FF v ∈ V := by
  have h1 : rhoNode1_p2 FF v ∈ orbitF_p2 (rhoNode1_p2 FF) v := ⟨1, rfl⟩
  rwa [LOCAL_FAN_ORBIT_MAP_V h hv] at h1

/-- HOL `EXISTS_INVERSE_OF_V` (local_lemmas.hl:1769). -/
theorem EXISTS_INVERSE_OF_V (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ∃ vv : V3, vv ∈ V ∧ rhoNode1_p2 FF vv = v := by
  obtain ⟨p, hp0, hpx, -⟩ := la5_orbit_cycle (fun _u hu => LOCAL_FAN_ORBIT_MAP_V h hu) hv
  refine ⟨(rhoNode1_p2 FF)^[p - 1] v, LOCAL_FAN_ITER_RHO_NODE_IN_V h hv (p - 1), ?_⟩
  rw [← Function.iterate_succ_apply' (rhoNode1_p2 FF), show (p - 1).succ = p by omega, hpx]

/-- HOL `LOFA_IMAGE_RHO_NODE_IDE` (local_lemmas.hl:1762). -/
theorem LOFA_IMAGE_RHO_NODE_IDE (h : localFan_p2 V E FF) :
    Set.image (rhoNode1_p2 FF) V = V := by
  ext x
  exact ⟨fun ⟨_, hy, hx⟩ => hx ▸ LOFA_IN_V_SO_DO_RHO_NODE_V h hy, EXISTS_INVERSE_OF_V h⟩

/-- HOL `HYP_MAPS_INVERSABLE` (local_lemmas.hl:1784). -/
theorem HYP_MAPS_INVERABLE {α : Type*} [DecidableEq α] (H : Hypermap α) :
    H.faceMap.symm.trans H.faceMap = Equiv.refl α ∧
      H.nodeMap.symm.trans H.nodeMap = Equiv.refl α ∧
      H.edgeMap.symm.trans H.edgeMap = Equiv.refl α ∧
      H.faceMap.trans H.faceMap.symm = Equiv.refl α ∧
      H.nodeMap.trans H.nodeMap.symm = Equiv.refl α ∧
      H.edgeMap.trans H.edgeMap.symm = Equiv.refl α :=
  ⟨Equiv.symm_trans_self _, Equiv.symm_trans_self _, Equiv.symm_trans_self _,
   Equiv.self_trans_symm _, Equiv.self_trans_symm _, Equiv.self_trans_symm _⟩

/-- HOL `LOFA_DARTS_FF_UNION_SWITCH_FF` (local_lemmas.hl:1795). -/
theorem LOFA_DARTS_FF_UNION_SWITCH_FF (h : localFan_p2 V E FF) :
    dartsOfHyp_p2 E V = FF ∪ {p : V3 × V3 | (p.2, p.1) ∈ FF} := by
  have hkeep := h
  obtain ⟨HS, hd, hE, -, -, -, ⟨x, hx, hFx⟩, -, hunion, -⟩ := h
  have hswap : ∀ d ∈ (↑HS.darts : Set (V3 × V3)),
      (HS.edgeMap : V3 × V3 → V3 × V3) d = (d.2, d.1) := fun d hdD => by
    rw [hE]; simp [eeOfHyp_p2, hd ▸ hdD]
  have hswapSymm : ∀ d ∈ (↑HS.darts : Set (V3 × V3)),
      (HS.edgeMap.symm : V3 × V3 → V3 × V3) d = (d.2, d.1) := fun d hdD => by
    have h1 := hswap _ (Finset.mem_coe.mpr (HS.edgeMap_symm_apply_mem (Finset.mem_coe.mp hdD)))
    rw [Equiv.apply_symm_apply] at h1
    exact Prod.ext (congrArg Prod.snd h1).symm (congrArg Prod.fst h1).symm
  have hnode : ∀ u ∈ FF, (HS.nodeMap : V3 × V3 → V3 × V3) u =
      (((HS.faceMap.symm : V3 × V3 → V3 × V3) u).2,
       ((HS.faceMap.symm : V3 × V3 → V3 × V3) u).1) := fun u huF => by
    have hsymmF : (HS.faceMap.symm : V3 × V3 → V3 × V3) u ∈ FF :=
      hFx ▸ HS.face_symm_mem (hFx ▸ huF)
    have hNF : (HS.nodeMap : V3 × V3 → V3 × V3) u =
        (HS.edgeMap.symm : V3 × V3 → V3 × V3) ((HS.faceMap.symm : V3 × V3 → V3 × V3) u) := by
      have h0 := congrArg (fun p : Equiv.Perm (V3 × V3) => p (HS.faceMap.symm u))
        HS.nodeMap_mul_faceMap
      simpa [Equiv.Perm.mul_apply] using h0
    rw [hNF, hswapSymm _ (hd ▸ la5_FF_subset_darts hkeep hsymmF)]
  ext d
  constructor
  · intro dmem
    rw [← hd, hunion x hx, ← hFx] at dmem
    rcases dmem with h1 | ⟨u, huF, rfl⟩
    · exact Or.inl h1
    · right
      show ((HS.nodeMap u).2, (HS.nodeMap u).1) ∈ FF
      rw [hnode u huF]
      exact hFx ▸ HS.face_symm_mem (hFx ▸ huF)
  · rintro (h1 | h2)
    · exact la5_FF_subset_darts hkeep h1
    · have hsd : (d.2, d.1) ∈ (↑HS.darts : Set (V3 × V3)) := hd ▸ la5_FF_subset_darts hkeep h2
      have hed : (HS.edgeMap : V3 × V3 → V3 × V3) (d.2, d.1) = d := hswap (d.2, d.1) hsd
      rw [← hd, ← hed]
      exact Finset.mem_coe.mpr (HS.edgeMap_apply_mem (Finset.mem_coe.mp hsd))

private theorem la5_orbit_period {α : Type*} (f : α → α) {S : Set α}
    (h : ∀ x ∈ S, S = orbitF_p2 f x) {x : α} (hx : x ∈ S) :
    ∃ p : ℕ, 0 < p ∧ f^[p] x = x := by
  have hfx : f x ∈ S := (h x hx).symm ▸ ⟨1, rfl⟩
  obtain ⟨n, hn⟩ : x ∈ orbitF_p2 f (f x) := (h (f x) hfx) ▸ hx
  exact ⟨n + 1, Nat.succ_pos n, by rwa [Function.iterate_succ_apply]⟩

private theorem la5_iterate_mod {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (n : ℕ) : f^[n] x = f^[n % q] x := by
  have hmul : ∀ k, f^[k * q] x = x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hqx, ih]
  calc f^[n] x = f^[n % q + n / q * q] x := by rw [Nat.add_comm, Nat.div_add_mod']
    _ = f^[n % q] (f^[n / q * q] x) := Function.iterate_add_apply _ _ _ _
    _ = f^[n % q] x := by rw [hmul]

/-- HOL `SELF_CYCLIC_IMP_FINITE` (local_lemmas.hl:1843). -/
theorem SELF_CYCLIC_IMP_FINITE {α : Type*} (f : α → α) (V : Set α)
    (h : ∀ x ∈ V, V = orbitF_p2 f x) : V.Finite := by
  by_cases hV : V = ∅
  · simp [hV]
  · obtain ⟨x₀, hx₀⟩ := Set.ne_empty_iff_nonempty.mp hV
    obtain ⟨p, hp0, hper⟩ := la5_orbit_period f h hx₀
    refine (FINTE_OF_N_FIRST_ELMS2 f x₀ p).subset fun y hy => ?_
    obtain ⟨m, rfl⟩ : y ∈ orbitF_p2 f x₀ := (h x₀ hx₀) ▸ hy
    exact ⟨m % p, Nat.mod_lt _ hp0, (la5_iterate_mod f hper m).symm⟩

/-- HOL `SELF_CYCLIC_IMP_BIJ` (local_lemmas.hl:1879). -/
theorem SELF_CYCLIC_IMP_BIJ {α : Type*} (f : α → α) (S : Set α)
    (h : ∀ x ∈ S, S = orbitF_p2 f x) : Set.BijOn f S S := by
  refine ⟨fun y hy => (h y hy).symm ▸ ⟨1, rfl⟩, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨q, hq0, hqb⟩ := la5_orbit_period f h hb
    obtain ⟨m, rfl⟩ : a ∈ orbitF_p2 f b := (h b hb) ▸ ha
    have hc : f^[m] (f b) = f b := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hab]
    have hbq : b = f^[q - 1] (f b) := by
      rw [← Function.iterate_succ_apply, show (q - 1).succ = q by omega, hqb]
    calc f^[m] b = f^[m] (f^[q - 1] (f b)) := by rw [← hbq]
      _ = f^[q - 1] (f^[m] (f b)) := by
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      _ = b := by rw [hc, ← hbq]
  · intro z hz
    obtain ⟨q, hq0, hqz⟩ := la5_orbit_period f h hz
    refine ⟨f^[q - 1] z, (h z hz).symm ▸ ⟨q - 1, rfl⟩, ?_⟩
    rw [← Function.iterate_succ_apply' f, show (q - 1).succ = q by omega, hqz]

/-- HOL `LOFA_IN_E_IMP_IN_FF` (local_lemmas.hl:1887). -/
theorem LOFA_IN_E_IMP_IN_FF (h : localFan_p2 V E FF) {a b : V3}
    (he : ({a, b} : Set V3) ∈ E) : (a, b) ∈ FF ∨ (b, a) ∈ FF := by
  have h1 : (a, b) ∈ dartsOfHyp_p2 E V := Or.inl he
  rwa [LOFA_DARTS_FF_UNION_SWITCH_FF h] at h1

/-- HOL `LOFA_IMP_EE_TWO_ELMS` (local_lemmas.hl:1899). -/
theorem LOFA_IMP_EE_TWO_ELMS (h : localFan_p2 V E FF) {vv v : V3} (hvv : vv ∈ V)
    (hr : rhoNode1_p2 FF vv = v) : EE_p2 v E = {rhoNode1_p2 FF v, vv} := by
  have hvV : v ∈ V := hr ▸ LOFA_IN_V_SO_DO_RHO_NODE_V h hvv
  have hpro := LOCAL_FAN_RHO_NODE_PROS h
  have hinj : Set.InjOn (rhoNode1_p2 FF) V :=
    (SELF_CYCLIC_IMP_BIJ (rhoNode1_p2 FF) V fun x hx => (LOCAL_FAN_ORBIT_MAP_V h hx).symm).2.1
  ext w
  simp only [EE_p2, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hw
    rcases LOFA_IN_E_IMP_IN_FF h hw with hF | hF
    · exact Or.inl (congrArg Prod.snd (hpro.2 (v, w) hF))
    · have hwV := (LOCAL_FAN_IMP_IN_V h hF hF).1
      exact Or.inr (hinj hwV hvv ((congrArg Prod.snd (hpro.2 (w, v) hF)).symm.trans hr.symm))
  · rintro (hc | hc)
    · rw [hc]; exact LOCAL_FAN_IN_FF_IN_ORD_PAIRS h (hpro.1 v hvV)
    · rw [hc]
      have h2 : ({vv, rhoNode1_p2 FF vv} : Set V3) ∈ E :=
        LOCAL_FAN_IN_FF_IN_ORD_PAIRS h (hpro.1 vv hvv)
      rwa [hr, Set.pair_comm] at h2

/-- HOL `LOFA_CARD_EE_V_2` (local_lemmas.hl:1959). -/
theorem LOFA_CARD_EE_V_2 (h : localFan_p2 V E FF) {vv v : V3} (hvv : vv ∈ V)
    (hr : rhoNode1_p2 FF vv = v) : (EE_p2 v E).ncard = 2 := by
  have hne : rhoNode1_p2 FF v ≠ vv := hr ▸ LOCAL_FAN_IMP_NOT_SEMI_IDE h hvv
  rw [LOFA_IMP_EE_TWO_ELMS h hvv hr, Set.ncard_pair hne]

/-- HOL `LOFA_CARD_EE_V_1` (local_lemmas.hl:1967). -/
theorem LOFA_CARD_EE_V_1 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    (EE_p2 v E).ncard = 2 := by
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V h hv
  exact LOFA_CARD_EE_V_2 h hvv hrv

/-- HOL `RHO_NODE_INVERSE_POINT` (local_lemmas.hl:1976). -/
theorem RHO_NODE_INVERSE_POINT {w v : V3} (hw : (w, v) ∈ FF)
    (hun : ∀ ww : V3, (ww, v) ∈ FF → ww = w) : ivsRhoNode1_p2 FF v = w :=
  epsilonFixed hw hun

/-- HOL `AZIM_CYCLE_TWO_POINT_SET` (local_lemmas.hl:1982). -/
theorem AZIM_CYCLE_TWO_POINT_SET (a b v w : V3) :
    azimCycle_p2 ({a, b} : Set V3) v w a = b := by
  by_cases hab : a = b
  · subst hab; simp [azimCycle_p2]
  · have hcond : ¬(({a, b} : Set V3) ⊆ {a}) := fun hs => hab (hs (by simp)).symm
    simp only [azimCycle_p2, hcond, ↓reduceIte]
    refine epsilonFixed ⟨Ne.symm hab, by simp, fun q hq hqa => ?_⟩ fun u hu => ?_
    · rcases hq with rfl | rfl
      · exact absurd rfl hqa
      · exact Or.inr ⟨rfl, le_rfl⟩
    · rcases hu.2.1 with rfl | rfl
      · exact absurd rfl hu.1
      · rfl

/-- HOL `LOFA_IMP_BIJ_VV` (local_lemmas.hl:2016). -/
theorem LOFA_IMP_BIJ_VV (h : localFan_p2 V E FF) :
    Set.BijOn (rhoNode1_p2 FF) V V :=
  SELF_CYCLIC_IMP_BIJ (rhoNode1_p2 FF) V fun _ hx => (LOCAL_FAN_ORBIT_MAP_V h hx).symm

/-- HOL `MOST_EXPAND_IN_WEDGE_GE` (local_lemmas.hl:2027). -/
theorem MOST_EXPAND_IN_WEDGE_GE {v0 v1 w1 w2 x y : V3}
    (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3))
    (hw2 : ¬ Collinear ℝ ({v0, v1, w2} : Set V3))
    (hx : ¬ Collinear ℝ ({v0, v1, x} : Set V3))
    (hy : ¬ Collinear ℝ ({v0, v1, y} : Set V3))
    (hyw : y ∈ wedgeGe_p2 v0 v1 w1 w2)
    (hxy : azim v0 v1 w1 x ≤ azim v0 v1 w1 y)
    (heq : azim v0 v1 x y = azim v0 v1 w1 w2) :
    azim v0 v1 w1 x = 0 ∧ azim v0 v1 y w2 = 0 := by
  have hv10 : v1 ≠ v0 := fun h => hw1 (collinear3_of_eq h)
  have e1 := sum4_azim_fan hv10 hw1 hx hy hxy
  have e2 := sum4_azim_fan hv10 hw1 hy hw2 hyw.2
  exact ⟨by linarith [azim_nonneg v0 v1 w1 x, azim_nonneg v0 v1 y w2],
         by linarith [azim_nonneg v0 v1 w1 x, azim_nonneg v0 v1 y w2]⟩

private theorem ozq_conv02_extract {a b x : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ x = α • a + β • b := by
  obtain ⟨f, hfin, hvec, hpos, hsum⟩ := hx
  by_cases hab : a = b
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    subst hab
    have hEq : hfin.toFinset = {a} := by ext w; simp
    rw [hEq, Finset.sum_singleton] at hvec hsum
    rw [hvec, hsum]; module
  · have hEq : hfin.toFinset = {a, b} := by ext w; simp
    rw [hEq, Finset.sum_pair hab] at hvec hsum
    exact ⟨f a, f b, hpos a (by simp), hpos b (by simp), hsum, hvec⟩

private theorem ozq_azim_pi_of_pos_combo {v w u : V3}
    (hw : ¬ Collinear ℝ ({0, v, w} : Set V3)) (hu : ¬ Collinear ℝ ({0, v, u} : Set V3))
    {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcombo : α • w + β • u = t • v) :
    azim 0 v w u = Real.pi := by
  have hv0 : v ≠ 0 := fun h => hw ((collinear_triple_iff (x := 0) (v := v) (u := w)).mpr (Or.inr h.symm))
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (v - 0) (by simpa using hv0)
  have hax : v - 0 = dist v 0 • e3 := by rw [dist_eq_norm]; exact halign
  have hvaxis : v = dist v 0 • e3 := by simpa using hax
  obtain ⟨hd11, hd22, -, hd12, hd13, hd23, -⟩ := id hon
  have hvz1 : v ⬝ᵥ e1 = 0 := by
    rw [hvaxis, WithLp.ofLp_smul 2, smul_dotProduct, dotProduct_comm, hd13]; simp
  have hvz2 : v ⬝ᵥ e2 = 0 := by
    rw [hvaxis, WithLp.ofLp_smul 2, smul_dotProduct, dotProduct_comm, hd23]; simp
  obtain ⟨-, -, h1f, h2f, hframes⟩ := azim_master 0 v w u
  obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframes e1 e2 e3 hon hax (by simpa using hv0)
  have hr1' : 0 < r1 := hr1 hw
  have hr2' : 0 < r2 := hr2 hu
  simp only [sub_zero] at hrep1 hrep2
  set θ := azim 0 v w u
  have he21 : e2 ⬝ᵥ e1 = 0 := dotProduct_comm e2 e1 ▸ hd12
  have dot1 : ∀ (a b c : ℝ), (a • e1 + b • e2 + c • v) ⬝ᵥ e1 = a := fun a b c => by
    simp [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, hd11, he21, hvz1]
  have dot2 : ∀ (a b c : ℝ), (a • e1 + b • e2 + c • v) ⬝ᵥ e2 = b := fun a b c => by
    simp [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, hd12, hd22, hvz2]
  have d1 : α * (r1 * Real.cos ψ) + β * (r2 * Real.cos (ψ + θ)) = 0 := by
    have h := congrArg (fun p : V3 => p ⬝ᵥ e1) hcombo
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
      hvz1, mul_zero] at h
    rwa [hrep1, dot1, hrep2, dot1] at h
  have d2 : α * (r1 * Real.sin ψ) + β * (r2 * Real.sin (ψ + θ)) = 0 := by
    have h := congrArg (fun p : V3 => p ⬝ᵥ e2) hcombo
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul,
      hvz2, mul_zero] at h
    rwa [hrep1, dot2, hrep2, dot2] at h
  have hβr2eq : β * r2 = α * r1 := by
    have h1 : β * r2 * Real.cos (ψ + θ) = -(α * r1 * Real.cos ψ) := by linarith
    have h2 : β * r2 * Real.sin (ψ + θ) = -(α * r1 * Real.sin ψ) := by linarith
    have hsq : (β * r2) ^ 2 = (α * r1) ^ 2 := by
      have hc1 := Real.cos_sq_add_sin_sq ψ
      have hc2 := Real.cos_sq_add_sin_sq (ψ + θ)
      calc (β * r2) ^ 2 = (β * r2) ^ 2 * (Real.cos (ψ + θ) ^ 2 + Real.sin (ψ + θ) ^ 2) := by
            rw [hc2, mul_one]
        _ = (β * r2 * Real.cos (ψ + θ)) ^ 2 + (β * r2 * Real.sin (ψ + θ)) ^ 2 := by ring
        _ = (-(α * r1 * Real.cos ψ)) ^ 2 + (-(α * r1 * Real.sin ψ)) ^ 2 := by rw [h1, h2]
        _ = (α * r1) ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
        _ = (α * r1) ^ 2 := by rw [hc1, mul_one]
    nlinarith [mul_pos hβ hr2', mul_pos hα hr1']
  have hαr1ne : α * r1 ≠ 0 := ne_of_gt (mul_pos hα hr1')
  have hcos : Real.cos ψ + Real.cos (ψ + θ) = 0 :=
    (mul_eq_zero.mp (by rw [← mul_assoc, ← mul_assoc, hβr2eq] at d1; linarith)).resolve_left hαr1ne
  have hsin : Real.sin ψ + Real.sin (ψ + θ) = 0 :=
    (mul_eq_zero.mp (by rw [← mul_assoc, ← mul_assoc, hβr2eq] at d2; linarith)).resolve_left hαr1ne
  rw [Real.cos_add] at hcos
  rw [Real.sin_add] at hsin
  have hcosm1 : Real.cos θ = -1 := by
    linear_combination Real.cos ψ * hcos + Real.sin ψ * hsin -
      (Real.cos θ + 1) * Real.cos_sq_add_sin_sq ψ
  have hsin0 : Real.sin θ = 0 := by nlinarith [Real.cos_sq_add_sin_sq θ]
  rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
  have hr0 : 0 ≤ (k : ℝ) * Real.pi := hk ▸ azim_nonneg 0 v w u
  have hr2 : (k : ℝ) * Real.pi < 2 * Real.pi := hk ▸ azim_lt_two_pi 0 v w u
  have hk1 : k = 1 := by
    have h0 : 0 ≤ (k : ℝ) := by nlinarith [Real.pi_pos]
    have h2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
    have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast h0
    have hklt : k < 2 := by exact_mod_cast h2
    have hne0 : k ≠ 0 := by
      rintro rfl
      have hθ0 : θ = 0 := by simpa using hk.symm
      rw [hθ0, Real.cos_zero] at hcosm1; linarith
    omega
  subst hk1; simpa using hk.symm

private theorem ozq_affCombo_of_azim_0_or_pi {v a b : V3}
    (ha : ¬ Collinear ℝ ({0, v, a} : Set V3)) (_hb : ¬ Collinear ℝ ({0, v, b} : Set V3))
    (hz : azim 0 v a b = 0 ∨ azim 0 v a b = Real.pi) :
    ∃ c d : ℝ, b = c • a + d • v := by
  have hv0 : v ≠ 0 := fun h => ha ((collinear_triple_iff (x := 0) (v := v) (u := a)).mpr (Or.inr h.symm))
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (v - 0) (by simpa using hv0)
  have hax : v - 0 = dist v 0 • e3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨-, -, h1f, h2f, hframes⟩ := azim_master 0 v a b
  obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, -⟩ := hframes e1 e2 e3 hon hax (by simpa using hv0)
  have hr1ne : r1 ≠ 0 := ne_of_gt (hr1 ha)
  simp only [sub_zero] at hrep1 hrep2
  rcases hz with hz | hz
  · refine ⟨r2 / r1, h2f - r2 / r1 * h1f, (smul_right_injective (M := V3) hr1ne ?_).symm⟩
    dsimp only; rw [hz, add_zero] at hrep2
    rw [hrep1, hrep2, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hr1ne,
      mul_sub, ← mul_assoc, mul_div_cancel₀ _ hr1ne]
    module
  · refine ⟨-(r2 / r1), h2f + r2 / r1 * h1f, (smul_right_injective (M := V3) hr1ne ?_).symm⟩
    dsimp only; rw [hz, Real.cos_add_pi, Real.sin_add_pi] at hrep2
    rw [hrep1, hrep2, smul_add, smul_smul, smul_smul, mul_neg, mul_div_cancel₀ _ hr1ne,
      mul_add, ← mul_assoc, mul_div_cancel₀ _ hr1ne]
    module

/-- HOL `OZQVSFF`: a plane passing through `0, u, v, w` separating `u, w` across line `0v` forces `interiorAngle1_p2 0 FF v = π`. -/
theorem OZQVSFF (h : convexLocalFan_p2 V E FF) {u v w : V3} {P : Set V3}
    (hsub : ({u, v, w} : Set V3) ⊆ V) (hP : plane_p2 P)
    (hsub2 : ({0, u, v, w} : Set V3) ⊆ P)
    (hdis : ({u, w} : Set V3) ∩ affineSpan ℝ ({0, v} : Set V3) = ∅)
    (hne : ¬ (((affineSpan ℝ ({v, 0} : Set V3) : Set V3) ∩
      conv0_p2 ({w, u} : Set V3)) = ∅)) :
    interiorAngle1_p2 0 FF v = Real.pi ∧
      rhoNode1_p2 FF v ∈ P ∧ ivsRhoNode1_p2 FF v ∈ P := by
  obtain ⟨hlo, hcvx⟩ := h
  have hlo' := hlo
  obtain ⟨-, -, -, -, -, hfan, -⟩ := hlo'
  have hvV : v ∈ V := hsub (by simp)
  have huV : u ∈ V := hsub (by simp)
  have hwV : w ∈ V := hsub (by simp)
  have hv0 : v ≠ 0 := fun hcon => hfan.2.2.2.1 (hcon ▸ hvV)
  have hpro := LOCAL_FAN_RHO_NODE_PROS hlo
  set ρ : V3 := rhoNode1_p2 FF v
  have hd0 : (v, ρ) ∈ FF := hpro.1 v hvV
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V hlo hvV
  have hEE : EE_p2 v E = {ρ, vv} := LOFA_IMP_EE_TWO_ELMS hlo hvv hrv
  have hcard : (EE_p2 v E).ncard = 2 := LOFA_CARD_EE_V_2 hlo hvv hrv
  have hdstar : azimCycle_p2 (EE_p2 v E) 0 v ρ = vv := by
    rw [hEE]; exact AZIM_CYCLE_TWO_POINT_SET ρ vv 0 v
  have hvivs : ivsRhoNode1_p2 FF v = vv := by
    refine RHO_NODE_INVERSE_POINT (hrv ▸ hpro.1 vv hvv) fun ww hww => ?_
    have hwwV := (LOCAL_FAN_IMP_IN_V hlo hww hww).1
    have hEq := congrArg Prod.snd (hpro.2 (ww, v) hww)
    exact (LOFA_IMP_BIJ_VV hlo).2.1 hwwV hvv (hEq.symm.trans hrv.symm)
  obtain ⟨hinfan, hwedge⟩ := hcvx (v, ρ) hd0
  simp only [azimInFan_p2, wedgeInFanGe_p2, hcard, Nat.one_lt_ofNat, ↓reduceIte, hdstar]
    at hinfan hwedge
  have hcolρ : ¬ Collinear ℝ ({0, v, ρ} : Set V3) :=
    hfan.2.2.2.2.1 {v, ρ} (LOCAL_FAN_IN_FF_IN_ORD_PAIRS hlo hd0)
  have hcolOf : ∀ q ∈ ({u, w} : Set V3), ¬ Collinear ℝ ({0, v, q} : Set V3) := fun q hq hcol => by
    rcases (collinear_triple_iff (x := 0) (v := v) (u := q)).mp hcol with hmem | hzero
    · exact absurd (Set.mem_inter hq hmem) (by rw [hdis]; simp)
    · exact hv0 hzero.symm
  have hcolU := hcolOf u (by simp)
  have hcolW := hcolOf w (by simp)
  obtain ⟨x, hxline, hxconv⟩ := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨α, β, hα, hβ, -, hxcombo⟩ := ozq_conv02_extract hxconv
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (Ne.symm hv0)).mp
    ((collinear_triple_iff (x := v) (v := 0) (u := x)).mpr (Or.inl hxline))
  have hapi : azim 0 v w u = Real.pi :=
    ozq_azim_pi_of_pos_combo hcolW hcolU hα hβ (t := 1 - c)
      (by rw [← hxcombo, sub_eq_iff_eq_add.mp hc]; module)
  have hθu : azim 0 v ρ u ≤ azim 0 v ρ vv := (hwedge huV).2
  have hθw : azim 0 v ρ w ≤ azim 0 v ρ vv := (hwedge hwV).2
  obtain ⟨hθdπ, hsector⟩ : azim 0 v ρ vv = Real.pi ∧
      (azim 0 v ρ u = Real.pi ∨ azim 0 v ρ u = 0) := by
    rcases le_total (azim 0 v ρ w) (azim 0 v ρ u) with hcase | hcase
    · have hsum := sum4_azim_fan hv0 hcolρ hcolW hcolU hcase
      have h0 := azim_nonneg 0 v ρ w
      exact ⟨by linarith, Or.inl (by linarith)⟩
    · have hcompl : azim 0 v u w = Real.pi := by
        have h2 := azim_compl hcolW hcolU
        simp only [hapi, Real.pi_ne_zero, ↓reduceIte] at h2; linarith
      have hsum := sum4_azim_fan hv0 hcolρ hcolU hcolW hcase
      have h0 := azim_nonneg 0 v ρ u
      exact ⟨by linarith, Or.inr (by linarith)⟩
  obtain ⟨p1, p2, p3, -, hPeq⟩ := hP
  have memSpan : ∀ {q a : V3}, a ∈ P → ¬ Collinear ℝ ({0, v, a} : Set V3) →
      ¬ Collinear ℝ ({0, v, q} : Set V3) → (azim 0 v a q = 0 ∨ azim 0 v a q = Real.pi) →
      q ∈ P := by
    intro q a haP hca hcq haz
    obtain ⟨c1, d1, hq⟩ := ozq_affCombo_of_azim_0_or_pi hca hcq haz
    rw [hPeq] at haP ⊢
    have h0Q : (0 : V3) ∈ (affineSpan ℝ ({p1, p2, p3} : Set V3) : Set V3) := hPeq ▸ hsub2 (by simp)
    have hvQ : v ∈ (affineSpan ℝ ({p1, p2, p3} : Set V3) : Set V3) := hPeq ▸ hsub2 (by simp)
    have hmem := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({p1, p2, p3} : Set V3))
      d1 hvQ h0Q (AffineSubspace.smul_vsub_vadd_mem _ c1 haP h0Q h0Q)
    convert SetLike.mem_coe.mpr hmem using 1
    rw [hq]; simp only [vadd_eq_add, vsub_eq_sub, sub_zero]; module
  have huρ : azim 0 v u ρ = 0 ∨ azim 0 v u ρ = Real.pi := by
    have h2 := azim_compl hcolρ hcolU
    rcases hsector with h1 | h1
    · simp only [h1, Real.pi_ne_zero, ↓reduceIte] at h2; exact Or.inr (by linarith)
    · simp only [h1, ↓reduceIte] at h2; exact Or.inl h2
  have hρP : ρ ∈ P := memSpan (hsub2 (by simp)) hcolU hcolρ huρ
  have hcolV : ¬ Collinear ℝ ({0, v, vv} : Set V3) := fun hcol => by
    have hz : azim 0 v ρ vv = 0 := by
      simp only [azim, show Collinear3 0 v vv from hcol, or_true, ↓reduceIte]
    linarith [Real.pi_pos]
  refine ⟨?_, hρP, hvivs ▸ memSpan hρP hcolρ hcolV (Or.inr hθdπ)⟩
  show azim 0 v ρ (ivsRhoNode1_p2 FF v) = Real.pi
  rwa [hvivs]

/-- HOL `REAL_LT_DIV_NEG` (local_lemmas.hl:2230). -/
theorem REAL_LT_DIV_NEG {a b : ℝ} (ha : a < 0) (hb : b < 0) : 0 < a / b :=
  div_pos_of_neg_of_neg ha hb

/-- HOL `IN_CONV0` (local_lemmas.hl:2235). -/
theorem IN_CONV0 {x y : V3} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((1 / (a + b)) • (a • x + b • y) : V3) ∈ conv0_p2 ({x, y} : Set V3) := by
  have habs : 0 < a + b := by linarith
  have hfin : ((∅ ∪ ({x, y} : Set V3) : Set V3)).Finite := by simp
  by_cases hxy : x = y
  · subst hxy
    have hEq : hfin.toFinset = {x} := by ext w; simp
    refine ⟨fun w => if w = x then 1 else 0, hfin, ?_, by simp, by simp⟩
    rw [hEq, Finset.sum_singleton]
    simp only [↓reduceIte, one_smul, ← add_smul, smul_smul]
    rw [one_div_mul_cancel habs.ne', one_smul]
  · have hEq : hfin.toFinset = {x, y} := by ext w; simp
    refine ⟨fun w => if w = x then a / (a + b) else if w = y then b / (a + b) else 0, hfin,
      ?_, ?_, ?_⟩
    · rw [hEq, Finset.sum_pair hxy]
      simp only [↓reduceIte, Ne.symm hxy, smul_add, smul_smul, div_eq_inv_mul, mul_one]
    · rintro w (rfl | rfl)
      · simpa using div_pos ha habs
      · simpa [Ne.symm hxy] using div_pos hb habs
    · rw [hEq, Finset.sum_pair hxy]
      simp only [↓reduceIte, Ne.symm hxy]; field_simp

end Kepler.Text
end
