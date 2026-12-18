module

public import Kepler.Text.Local.LocalFan.InteriorAngle

@[expose] public section

/-!
# Affine Cone Intersections for Local Fans (`local_lemmas.hl` Part 4)

Port of the affine-hull, open-segment, and cone-intersection lemmas from
Flyspeck `local/local_lemmas.hl`.
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-! ## Barycentric & Line-Segment Helpers -/

theorem la5_span3_extract {x v w z : V3} (hz : z ∈ affineSpan ℝ ({x, v, w} : Set V3)) :
    ∃ β γ : ℝ, z - x = β • (v - x) + γ • (w - x) := by
  have hdir : z - x ∈ vectorSpan ℝ ({x, v, w} : Set V3) :=
    direction_affineSpan ℝ ({x, v, w} : Set V3) ▸
      AffineSubspace.vsub_mem_direction hz (mem_affineSpan ℝ (by simp))
  rw [vectorSpan_eq_span_vsub_set_left ℝ (show x ∈ ({x, v, w} : Set V3) by simp)] at hdir
  have hle : Submodule.span ℝ ((fun y : V3 => x -ᵥ y) '' ({x, v, w} : Set V3)) ≤
      Submodule.span ℝ ({v - x, w - x} : Set V3) := Submodule.span_le.mpr <| by
    rintro _ ⟨y, rfl | rfl | rfl, rfl⟩
    · simp
    · dsimp only; rw [vsub_eq_sub, ← neg_sub y x]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
    · dsimp only; rw [vsub_eq_sub, ← neg_sub y x]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
  obtain ⟨β, γ, h⟩ := Submodule.mem_span_pair.mp (hle hdir)
  exact ⟨β, γ, h.symm⟩

private theorem la5_line_intro {x z p : V3} {r : ℝ} (hp : p - x = r • (z - x)) :
    p ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3) :=
  mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨r, by
    rw [AffineMap.lineMap_apply_module, sub_eq_iff_eq_add.mp hp]; module⟩

private theorem la5_line_extract {x z p : V3} (hp : p ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3)) :
    ∃ r : ℝ, p - x = r • (z - x) := by
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply_module]; module⟩

private theorem la5_pos_combo_hit {x z p q : V3} {a b k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : a • (p - x) + b • (q - x) = k • (z - x)) :
    ∃ t : V3, t ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3) ∩ conv0_p2 ({p, q} : Set V3) := by
  have hab : a + b ≠ 0 := by linarith
  refine ⟨(a / (a + b)) • p + (b / (a + b)) • q, ?_, ?_⟩
  · refine la5_line_intro (r := k / (a + b)) (smul_right_injective V3 hab ?_)
    dsimp only
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ _ hab, mul_div_cancel₀ _ hab, mul_div_cancel₀ _ hab, ← heq]
    module
  · exact la5_seg_member (a := a / (a + b)) (b := b / (a + b))
      (div_pos ha (by linarith)) (div_pos hb (by linarith))
      (by rw [← add_div, div_self hab, one_smul])

private theorem la5_int_core {x z u v w : V3} (hxz : z ≠ x)
    (hdis : Disjoint ({x} : Set V3) ({v, w} : Set V3)) (hxu : x ≠ u)
    (hne : ¬ (affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3) = ∅))
    (hz : z ∈ affineSpan ℝ ({x, v, w} : Set V3)) :
    ∃ a b t : V3, ({a, b} : Set V3) ⊆ ({u, v, w} : Set V3) ∧
      t ∈ ((affineSpan ℝ ({x, z} : Set V3) : Set V3) ∩ conv0_p2 ({a, b} : Set V3)) ∧
      (¬ Collinear ℝ ({x, v, w} : Set V3) → ¬(a ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3))) := by
  have _ := hxu
  obtain ⟨tt, htt⟩ := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨d1, d2, hd1, hd2, hray⟩ := la5_affGt_extract htt.1
  obtain ⟨s, hs, hsu⟩ := la5_affLt_extract htt.2
  have hkey : s • (u - x) = d1 • (v - x) + d2 • (w - x) := hsu.symm.trans hray
  obtain ⟨β, γ, hzdec⟩ := la5_span3_extract hz
  have hxv : x ≠ v := fun hc => Set.disjoint_left.mp hdis rfl (by simp [hc])
  have hxw : x ≠ w := fun hc => Set.disjoint_left.mp hdis rfl (by simp [hc])
  have hdep_kill : ¬ Collinear ℝ ({x, v, w} : Set V3) → ∀ p q : ℝ,
      p • (v - x) + q • (w - x) = 0 → p = 0 ∧ q = 0 := fun hcol p q hpq => by
    by_contra hnz
    have h1 : ∀ {a b : V3} {c : ℝ}, x ≠ a → (a - x = c • (b - x)) →
        Collinear ℝ ({x, a, b} : Set V3) := fun _ hc =>
      la5_collinear3_swap23.mpr (collinear_triple_iff.mpr (Or.inl (la5_line_intro hc)))
    by_cases hp : p = 0
    · have hq : q ≠ 0 := fun h => hnz ⟨hp, h⟩
      rw [hp, zero_smul, zero_add] at hpq
      exact hxw (sub_eq_zero.mp ((smul_eq_zero.mp hpq).resolve_left hq)).symm
    · have hvx : v - x = (-q / p) • (w - x) := smul_right_injective V3 hp <| by
        dsimp only; rw [smul_smul, mul_div_cancel₀ _ hp]
        linear_combination (norm := module) hpq
      exact hcol (h1 hxv hvx)
  have hnot_u : ¬ Collinear ℝ ({x, v, w} : Set V3) → d1 * γ ≠ d2 * β →
      u ∉ (affineSpan ℝ ({x, z} : Set V3) : Set V3) := fun hcol hne_det huin => by
    obtain ⟨r, hr⟩ := la5_line_extract huin
    have h0 : (d1 - s * r * β) • (v - x) + (d2 - s * r * γ) • (w - x) = 0 := by
      have : s • (u - x) = (s * r * β) • (v - x) + (s * r * γ) • (w - x) := by
        rw [hr, hzdec, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      rw [hkey] at this; linear_combination (norm := module) this
    obtain ⟨h1, h2⟩ := hdep_kill hcol _ _ h0
    exact hne_det (by linear_combination γ * h1 - β * h2)
  have hnot_v : β ≠ 0 → γ ≠ 0 → ¬ Collinear ℝ ({x, v, w} : Set V3) →
      v ∉ (affineSpan ℝ ({x, z} : Set V3) : Set V3) := fun hβ0 hγ0 hcol hvin => by
    obtain ⟨r, hr⟩ := la5_line_extract hvin
    have h0 : (1 - r * β) • (v - x) + (-r * γ) • (w - x) = 0 := by
      rw [hzdec, smul_add, smul_smul, smul_smul] at hr; linear_combination (norm := module) hr
    obtain ⟨h1, h2⟩ := hdep_kill hcol _ _ h0
    have hr0 : r = 0 := (mul_eq_zero.mp (by linarith : r * γ = 0)).resolve_right hγ0
    rw [hr0, zero_mul] at h1; norm_num at h1
  rcases eq_or_ne β 0 with rfl | hβne
  · rcases eq_or_ne γ 0 with rfl | hγne
    · exact absurd (sub_eq_zero.mp (by simpa using hzdec)) hxz
    · obtain ⟨t, ht⟩ := la5_pos_combo_hit (x := x) (z := z) (p := u) (q := v)
        (a := -s) (b := d1) (k := -d2 / γ) (neg_pos.mpr hs) hd1 (by
          rw [hzdec, zero_smul, zero_add, smul_smul, div_mul_cancel₀ _ hγne]
          linear_combination (norm := module) -hkey)
      exact ⟨u, v, t, by intro q hq; simp at hq ⊢; tauto, ht,
        fun hcol => hnot_u hcol (by simp [hd1.ne', hγne])⟩
  · rcases eq_or_ne γ 0 with rfl | hγne
    · obtain ⟨t, ht⟩ := la5_pos_combo_hit (x := x) (z := z) (p := u) (q := w)
        (a := -s) (b := d2) (k := -d1 / β) (neg_pos.mpr hs) hd2 (by
          rw [hzdec, zero_smul, add_zero, smul_smul, div_mul_cancel₀ _ hβne]
          linear_combination (norm := module) -hkey)
      exact ⟨u, w, t, by intro q hq; simp at hq ⊢; tauto, ht,
        fun hcol => hnot_u hcol (by simp [hd2.ne', hβne])⟩
    · rcases lt_or_gt_of_ne hβne with hβn | hβp <;> rcases lt_or_gt_of_ne hγne with hγn | hγp
      · obtain ⟨t, ht⟩ := la5_pos_combo_hit (x := x) (z := z) (p := v) (q := w)
          (a := -β) (b := -γ) (k := -1) (neg_pos.mpr hβn) (neg_pos.mpr hγn)
          (by rw [hzdec]; module)
        exact ⟨v, w, t, by intro q hq; simp at hq ⊢; tauto, ht, hnot_v hβne hγne⟩
      · obtain ⟨t, ht⟩ := la5_pos_combo_hit (x := x) (z := z) (p := u) (q := w)
          (a := β * s) (b := d1 * γ - β * d2) (k := d1)
          (mul_pos_of_neg_of_neg hβn hs) (by nlinarith)
          (by rw [hzdec, mul_smul, hkey]; module)
        exact ⟨u, w, t, by intro q hq; simp at hq ⊢; tauto, ht, fun hcol => hnot_u hcol (by nlinarith)⟩
      · obtain ⟨t, ht⟩ := la5_pos_combo_hit (x := x) (z := z) (p := u) (q := v)
          (a := γ * s) (b := d2 * β - γ * d1) (k := d2)
          (mul_pos_of_neg_of_neg hγn hs) (by nlinarith)
          (by rw [hzdec, mul_smul, hkey]; module)
        exact ⟨u, v, t, by intro q hq; simp at hq ⊢; tauto, ht, fun hcol => hnot_u hcol (by nlinarith)⟩
      · obtain ⟨t, ht⟩ := la5_pos_combo_hit (x := x) (z := z) (p := v) (q := w)
          (a := β) (b := γ) (k := 1) hβp hγp (by rw [hzdec, one_smul])
        exact ⟨v, w, t, by intro q hq; simp at hq ⊢; tauto, ht, hnot_v hβne hγne⟩

theorem INTERSECTION_LEMMA {x z u v w : V3} (hxz : z ≠ x)
    (hdis : Disjoint ({x} : Set V3) ({v, w} : Set V3)) (hxu : x ≠ u)
    (hne : ¬ (affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3) = ∅))
    (hz : z ∈ affineSpan ℝ ({x, v, w} : Set V3)) :
    ∃ a b t : V3, ({a, b} : Set V3) ⊆ ({u, v, w} : Set V3) ∧
      t ∈ ((affineSpan ℝ ({x, z} : Set V3) : Set V3) ∩ conv0_p2 ({a, b} : Set V3)) := by
  obtain ⟨a, b, t, hsub, hmem, -⟩ := la5_int_core hxz hdis hxu hne hz
  exact ⟨a, b, t, hsub, hmem⟩

theorem CVX_LO_IMP_LO (h : convexLocalFan_p2 V E FF) : localFan_p2 V E FF := h.1

theorem S_SUBSET_IMP_AFF_S_TOO {S SS : Set V3} (h : S ⊆ (affineSpan ℝ SS : Set V3)) :
    (affineSpan ℝ S : Set V3) ⊆ (affineSpan ℝ SS : Set V3) :=
  affineSpan_le.mpr h

theorem AFF2_DET_BY_TWO_POINTS {a b x y : V3}
    (hsub : ({x, y} : Set V3) ⊆ ((affineSpan ℝ ({a, b} : Set V3) : Set V3))) (hxy : x ≠ y) :
    (affineSpan ℝ ({a, b} : Set V3) : Set V3) = (affineSpan ℝ ({x, y} : Set V3) : Set V3) := by
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hsub (Set.mem_insert x _))
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hsub (Set.mem_insert_of_mem x rfl))
  have hrs : s ≠ r := fun hc => hxy (hr.symm.trans (hc ▸ hs))
  have hxn : x = (1 - r) • a + r • b := by rw [← hr, AffineMap.lineMap_apply_module]
  have hyn : y = (1 - s) • a + s • b := by rw [← hs, AffineMap.lineMap_apply_module]
  refine Set.eq_of_subset_of_subset (affineSpan_le.mpr ?_) (affineSpan_le.mpr hsub)
  rintro z (rfl | rfl)
  · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-r / (s - r), ?_⟩
    rw [la5_lineMap_reparam hrs hxn hyn _ 0 (by field_simp [sub_ne_zero.mpr hrs]; ring),
      AffineMap.lineMap_apply_module]; simp
  · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(1 - r) / (s - r), ?_⟩
    rw [la5_lineMap_reparam hrs hxn hyn _ 1 (by field_simp [sub_ne_zero.mpr hrs]; ring),
      AffineMap.lineMap_apply_module]; simp

theorem la5_conv02_extract {a b x : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ x = α • a + β • b := by
  obtain ⟨f, hfin, hvec, hpos, hsum⟩ := hx
  by_cases hab : a = b
  · subst hab
    have hEq : hfin.toFinset = {a} := by ext; simp
    rw [hEq, Finset.sum_singleton] at hvec hsum
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hvec, hsum]; module⟩
  · have hEq : hfin.toFinset = {a, b} := by ext; simp
    rw [hEq, Finset.sum_pair hab] at hvec hsum
    exact ⟨f a, f b, hpos a (by simp), hpos b (by simp), hsum, hvec⟩

theorem la5_affComb_mem_affSpan {a b x : V3} {α β : ℝ} (hsum : α + β = 1)
    (hx : x = α • a + β • b) : x ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3) :=
  mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    ⟨β, by rw [AffineMap.lineMap_apply_module, hx, show 1 - β = α by linarith]⟩

theorem la5_conv02_partner {x y t : V3} {α β : ℝ} (hsum : α + β = 1)
    (hβ : β ≠ 0) (htxy : t = α • x + β • y) :
    y = AffineMap.lineMap x t (1 / β) := by
  rw [AffineMap.lineMap_apply_module, htxy, smul_add, smul_smul, smul_smul,
    one_div_mul_cancel hβ, one_smul, ← add_assoc, ← add_smul,
    show 1 - 1 / β + 1 / β * α = 0 by field_simp; linarith, zero_smul, zero_add]

theorem IN_CONV0_EQ_EQ {a b x : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)) : x = a ↔ a = b := by
  obtain ⟨α, β, -, hβ, hsum, hxa⟩ := la5_conv02_extract hx
  constructor
  · intro h
    have h5 : β • (a - b) = 0 := by
      rw [h] at hxa; nth_rw 1 [show a = (α + β) • a by rw [hsum, one_smul]] at hxa
      linear_combination (norm := module) hxa
    exact sub_eq_zero.mp ((smul_eq_zero.mp h5).resolve_left hβ.ne')
  · rintro rfl; rw [hxa, ← add_smul, hsum, one_smul]

theorem IN_CONV0_IMP_AFF_EQ {x y a : V3} (ha : a ∈ conv0_p2 ({x, y} : Set V3)) :
    (affineSpan ℝ ({x, y} : Set V3) : Set V3) = (affineSpan ℝ ({x, a} : Set V3) : Set V3) := by
  obtain ⟨α, β, -, hβ, hsum, hab⟩ := la5_conv02_extract ha
  refine le_antisymm (S_SUBSET_IMP_AFF_S_TOO ?_) (S_SUBSET_IMP_AFF_S_TOO ?_)
  · rintro z (rfl | rfl)
    · exact left_mem_affineSpan_pair _ _ _
    · exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨1 / β, (la5_conv02_partner hsum hβ.ne' hab).symm⟩
  · rintro z (rfl | rfl)
    · exact left_mem_affineSpan_pair _ _ _
    · exact la5_affComb_mem_affSpan hsum hab

theorem IN_CONV0_AFF_SUBSET {a b x y t : V3}
    (ht : t ∈ ((affineSpan ℝ ({a, b} : Set V3) : Set V3) ∩ conv0_p2 ({x, y} : Set V3)))
    (hx : x ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3)) :
    (affineSpan ℝ ({x, y} : Set V3) : Set V3) ⊆ (affineSpan ℝ ({a, b} : Set V3) : Set V3) := by
  obtain ⟨α, β, -, hβ, hsum, htxy⟩ := la5_conv02_extract ht.2
  refine S_SUBSET_IMP_AFF_S_TOO fun z hz => ?_
  rcases hz with rfl | rfl
  · exact hx
  · rw [SetLike.mem_coe, la5_conv02_partner hsum hβ.ne' htxy]
    exact AffineMap.lineMap_mem (1 / β) hx ht.1

theorem CONDS_FOR_INTER_AFF_CONV0 {x v w u t : V3} {t1 t2 t3 t1' t2' ss : ℝ}
    (ht2 : 0 < t2) (ht3 : 0 < t3) (h1 : t1 + t2 + t3 = ss)
    (h2 : t = t1 • x + t2 • v + t3 • w) (h3 : t1' + t2' = ss) (h4 : t = t1' • x + t2' • u) :
    ∃ tt : V3, tt ∈ (affineSpan ℝ ({x, u} : Set V3) : Set V3) ∩ conv0_p2 ({v, w} : Set V3) := by
  have hcore : t2' • (u - x) = t2 • (v - x) + t3 • (w - x) := by
    have : t2' • (u - x) = t - ss • x := by rw [smul_sub, h4, ← h3]; module
    rw [this, h2, ← h1]; module
  exact ⟨AffineMap.lineMap x u (t2' / (t2 + t3)),
    mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨_, rfl⟩,
    la5_seg_member ht2 ht3 (la5_lineMap_seg_eq hcore (by linarith))⟩

theorem INTER_AFF_GT_LT_IMP_INTER_AFF_CONV0 {x v w u t : V3}
    (hdis : Disjoint ({x} : Set V3) ({v, w} : Set V3)) (hxu : u ≠ x)
    (ht : t ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3)) :
    ∃ tt : V3, tt ∈ (affineSpan ℝ ({x, u} : Set V3) : Set V3) ∩ conv0_p2 ({v, w} : Set V3) := by
  have _ := hdis; have _ := hxu
  obtain ⟨b, c, hb, hc, hgt⟩ := la5_affGt_extract ht.1
  obtain ⟨b', -, hlt⟩ := la5_affLt_extract ht.2
  exact ⟨AffineMap.lineMap x u (b' / (b + c)),
    mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨_, rfl⟩,
    la5_seg_member hb hc (la5_lineMap_seg_eq (hlt.symm.trans hgt) (by linarith))⟩

theorem SUBSET_AFF2_IMP_COLL {S : Set V3} {a b : V3}
    (h : S ⊆ (affineSpan ℝ ({a, b} : Set V3) : Set V3)) : Collinear ℝ S := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun z hz => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h hz)
  exact ⟨t, by simpa [AffineMap.lineMap_apply] using ht.symm⟩

theorem CONDS_IN_HAFL_LINE {x a b : V3} {t : ℝ} (ht : 0 ≤ t)
    (heq : a - x = t • (b - x)) : a ∈ affGe ({x} : Set V3) ({b} : Set V3) := by
  by_cases hxb : x = b
  · subst hxb
    have hfin : ({x} ∪ {x} : Set V3).Finite := by simp
    refine ⟨fun _ => 1, hfin, ?_, fun _ _ => zero_le_one, ?_⟩ <;>
      simp [show a = x from sub_eq_zero.mp (by simpa using heq)]
  · rw [AFF_GE11 x b hxb]
    exact ⟨1 - t, t, ht, by ring, by rw [sub_eq_iff_eq_add.mp heq]; module⟩

private theorem la5_affGe2_extract {x v y : V3} (hy : y ∈ affGe ({x} : Set V3) ({v} : Set V3)) :
    ∃ t : ℝ, 0 ≤ t ∧ y - x = t • (v - x) := by
  by_cases hxv : x = v
  · subst hxv
    obtain ⟨f, hfin, hvec, -, hsum⟩ := hy
    have hEq : hfin.toFinset = {x} := by ext; simp
    rw [hEq, Finset.sum_singleton] at hvec hsum
    exact ⟨0, le_rfl, by simp [hvec, hsum]⟩
  · rw [AFF_GE11 x v hxv] at hy
    obtain ⟨t1, t2, ht2, hsum, hyeq⟩ := hy
    exact ⟨t2, ht2, by rw [hyeq, show t1 = 1 - t2 by linarith]; module⟩

theorem PRESERABLE_AFF_GE_SUBSET {x a b : V3} (ha : a ∈ affGe ({x} : Set V3) ({b} : Set V3)) :
    affGe ({x} : Set V3) ({a} : Set V3) ⊆ affGe ({x} : Set V3) ({b} : Set V3) := by
  obtain ⟨t, ht0, hta⟩ := la5_affGe2_extract ha
  intro z hz
  obtain ⟨s, hs0, hsz⟩ := la5_affGe2_extract hz
  exact CONDS_IN_HAFL_LINE (mul_nonneg hs0 ht0) (by rw [hsz, hta, smul_smul])

theorem AFF_GE_EQ {x a b : V3} {t : ℝ} (ht : 0 < t) (heq : a - x = t • (b - x)) :
    affGe ({x} : Set V3) ({a} : Set V3) = affGe ({x} : Set V3) ({b} : Set V3) :=
  Set.Subset.antisymm (PRESERABLE_AFF_GE_SUBSET (CONDS_IN_HAFL_LINE ht.le heq))
    (PRESERABLE_AFF_GE_SUBSET (CONDS_IN_HAFL_LINE (inv_nonneg.2 ht.le)
      (by rw [heq, smul_smul, inv_mul_cancel₀ ht.ne', one_smul])))

theorem AFF2_ITR_CONV0_IMP_SAME_ENDS {x y a b t : V3}
    (ht : t ∈ ((affineSpan ℝ ({x, y} : Set V3) : Set V3) ∩ conv0_p2 ({a, b} : Set V3))) :
    (a ∈ affineSpan ℝ ({x, y} : Set V3) ↔ b ∈ affineSpan ℝ ({x, y} : Set V3)) := by
  have key : ∀ u v : V3, t ∈ conv0_p2 ({u, v} : Set V3) →
      v ∈ (affineSpan ℝ ({x, y} : Set V3) : Set V3) →
      u ∈ (affineSpan ℝ ({x, y} : Set V3) : Set V3) := fun u v hc hv => by
    obtain ⟨α, β, hα, -, hsum, htuv⟩ := la5_conv02_extract hc
    rw [SetLike.mem_coe, la5_conv02_partner (by linarith) hα.ne' (htuv.trans (add_comm _ _))]
    exact AffineMap.lineMap_mem (1 / α) hv ht.1
  exact ⟨key b a (Set.pair_comm b a ▸ ht.2), key a b ht.2⟩

theorem AFF_XX_CASES (x : V3) :
    affLt ({x} : Set V3) ({x} : Set V3) = (∅ : Set V3) ∧
      affLe ({x} : Set V3) ({x} : Set V3) = ∅ ∧
      affGt ({x} : Set V3) ({x} : Set V3) = ({x} : Set V3) := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun _ h => by
      obtain ⟨f, hf, -, hsgn, hsum⟩ := h
      have hEq : hf.toFinset = {x} := by ext; simp
      rw [hEq, Finset.sum_singleton] at hsum; linarith [hsgn x rfl],
    Set.eq_empty_iff_forall_notMem.mpr fun _ h => by
      obtain ⟨f, hf, -, hsgn, hsum⟩ := h
      have hEq : hf.toFinset = {x} := by ext; simp
      rw [hEq, Finset.sum_singleton] at hsum; linarith [hsgn x rfl], ?_⟩
  · ext v; constructor
    · rintro ⟨f, hf, hv2, -, hsum⟩
      have hEq : hf.toFinset = {x} := by ext; simp
      rw [hEq, Finset.sum_singleton] at hv2 hsum; simp [hv2, hsum]
    · rintro rfl
      have hfin : ({v} ∪ {v} : Set V3).Finite := by simp
      refine ⟨fun _ => 1, hfin, ?_, fun _ _ => zero_lt_one, ?_⟩ <;> simp

theorem NOT_X_IN_AFF_X_A (x a : V3) : x ∉ affLt ({x} : Set V3) ({a} : Set V3) := fun hx => by
  obtain ⟨b, hb, h⟩ := la5_affLt_extract hx
  rw [sub_self] at h
  have hxa : a = x := sub_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_left hb.ne)
  rw [hxa, (AFF_XX_CASES x).1] at hx; exact hx

theorem INTER_EQ_EM_EXPAND {α : Type*} (A B : Set α) : A ∩ B = ∅ ↔ ¬ ∃ x, x ∈ A ∧ x ∈ B := by
  rw [Set.eq_empty_iff_forall_notMem]; simp

theorem IN_AFF_HULL_3 {x u v w x' : V3}
    (hx' : x' ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3)) :
    u ∈ affineSpan ℝ ({x, v, w} : Set V3) := by
  obtain ⟨b, c, -, -, hvw⟩ := la5_affGt_extract hx'.1
  obtain ⟨t, ht, hux⟩ := la5_affLt_extract hx'.2
  have huEq : u - x = (b / t) • (v - x) + (c / t) • (w - x) := smul_right_injective V3 ht.ne <| by
    dsimp only; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht.ne,
      mul_div_cancel₀ _ ht.ne, ← hvw, ← hux]
  have hmem : u -ᵥ x ∈ (affineSpan ℝ ({x, v, w} : Set V3)).direction := by
    rw [vsub_eq_sub, huEq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
        (mem_affineSpan ℝ (by simp)) (mem_affineSpan ℝ (by simp))))
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
        (mem_affineSpan ℝ (by simp)) (mem_affineSpan ℝ (by simp))))
  simpa using AffineSubspace.vadd_mem_of_mem_direction hmem
    (mem_affineSpan ℝ (Set.mem_insert x {v, w}))

theorem NOT_INTER_EQ_EM_IMP_AFF_SUBSET {x u v w x' : V3}
    (hx' : x' ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3)) :
    (affineSpan ℝ ({x, u} : Set V3) : Set V3) ⊆ affineSpan ℝ ({x, v, w} : Set V3) :=
  S_SUBSET_IMP_AFF_S_TOO fun z hz => by
    rcases hz with rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact IN_AFF_HULL_3 hx'

theorem LOCAL_FAN_ORBIT_MAP_VITER (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) (n : ℕ) :
    (rhoNode1_p2 FF)^[n] v ∈ V :=
  LOCAL_FAN_ITER_RHO_NODE_IN_V h hv n

private theorem la5_affGt_intro12 {x v w y : V3} {b c : ℝ} (hxv : x ≠ v) (hxw : x ≠ w)
    (hb : 0 < b) (hc : 0 < c) (hy : y - x = b • (v - x) + c • (w - x)) :
    y ∈ affGt ({x} : Set V3) ({v, w} : Set V3) := by
  have hfin : ({x} ∪ {v, w} : Set V3).Finite := by simp
  let f : V3 → ℝ := fun z =>
    (if z = x then 1 - b - c else 0) + (if z = v then b else 0) + (if z = w then c else 0)
  have hmem : x ∈ hfin.toFinset ∧ v ∈ hfin.toFinset ∧ w ∈ hfin.toFinset := by simp
  refine ⟨f, hfin, ?_, ?_, ?_⟩
  · simp only [f, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq', hmem.1, hmem.2.1, hmem.2.2, ↓reduceIte]
    rw [sub_eq_iff_eq_add.mp hy]; module
  · rintro z (rfl | rfl)
    · simp only [f, hxv.symm, ↓reduceIte, zero_add]; split_ifs <;> linarith
    · simp only [f, hxw.symm, ↓reduceIte, zero_add]; split_ifs <;> linarith
  · simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', hmem.1, hmem.2.1, hmem.2.2,
      ↓reduceIte]; ring

private theorem la5_affLt_intro11 {x u y : V3} {b : ℝ} (hxu : x ≠ u) (hb : b < 0)
    (hy : y - x = b • (u - x)) : y ∈ affLt ({x} : Set V3) ({u} : Set V3) := by
  have hfin : ({x} ∪ {u} : Set V3).Finite := by simp
  have hEq : hfin.toFinset = {x, u} := by ext; simp [or_comm]
  refine ⟨fun z => if z = u then b else 1 - b, hfin, ?_, ?_, ?_⟩
  · rw [hEq, Finset.sum_pair hxu]; simp only [hxu, ↓reduceIte]
    rw [sub_eq_iff_eq_add.mp hy]; module
  · rintro z rfl; simpa using hb
  · rw [hEq, Finset.sum_pair hxu]; simp [hxu]

theorem AFF_GT_AFF_LT_INTERPRET {x u v w : V3} (hdis1 : Disjoint ({x} : Set V3) ({v, w} : Set V3))
    (hdis2 : Disjoint ({x} : Set V3) ({u} : Set V3)) :
    (∃ aa bb c : ℝ, aa < 0 ∧ 0 < bb ∧ 0 < c ∧ aa • (u - x) = bb • (v - x) + c • (w - x)) ↔
      ∃ tt : V3, tt ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3) := by
  have hxv : x ≠ v := fun h => Set.disjoint_left.mp hdis1 rfl (by simp [h])
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis1 rfl (by simp [h])
  have hxu : x ≠ u := fun h => Set.disjoint_left.mp hdis2 rfl (by simp [h])
  constructor
  · rintro ⟨aa, bb, c, haa, hbb, hc, heq⟩
    exact ⟨x + aa • (u - x),
      la5_affGt_intro12 hxv hxw hbb hc (by rw [add_sub_cancel_left, heq]),
      la5_affLt_intro11 hxu haa (add_sub_cancel_left _ _)⟩
  · rintro ⟨_, hgt, hlt⟩
    obtain ⟨b, c, hb, hc, hvw⟩ := la5_affGt_extract hgt
    obtain ⟨t, ht, hux⟩ := la5_affLt_extract hlt
    exact ⟨t, b, c, ht, hb, hc, hux.symm.trans hvw⟩

theorem AFF_GT_AFF_LT_INTERPRET2 {x u v w : V3}
    (hdis : Disjoint ({x} : Set V3) ({u, v, w} : Set V3)) :
    (∃ aa bb c : ℝ, aa < 0 ∧ 0 < bb ∧ 0 < c ∧ aa • (u - x) = bb • (v - x) + c • (w - x)) ↔
      ∃ tt : V3, tt ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3) :=
  AFF_GT_AFF_LT_INTERPRET
    (hdis.mono_right (Set.subset_insert _ _))
    (hdis.mono_right (Set.singleton_subset_iff.mpr (by simp)))

theorem EXISTS_IN {α : Type*} (a : Set α) : a ≠ ∅ ↔ ∃ x, x ∈ a :=
  Set.ne_empty_iff_nonempty

theorem AFF_GT_LT_INTER_SYM {x u v w : V3}
    (hdis : Disjoint ({x} : Set V3) ({u, v, w} : Set V3))
    (hne : ¬ (affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3) = ∅)) :
    ¬ (affGt ({x} : Set V3) ({u, v} : Set V3) ∩ affLt ({x} : Set V3) ({w} : Set V3) = ∅) := by
  have hxu : x ≠ u := fun h => Set.disjoint_left.mp hdis rfl (by simp [h])
  have hxv : x ≠ v := fun h => Set.disjoint_left.mp hdis rfl (by simp [h])
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis rfl (by simp [h])
  obtain ⟨_, hgt, hlt⟩ := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨b, c, hb, hc, hvw⟩ := la5_affGt_extract hgt
  obtain ⟨t, ht, hux⟩ := la5_affLt_extract hlt
  have hwx : -(w - x) = ((-t) / c) • (u - x) + (b / c) • (v - x) :=
    smul_right_injective V3 hc.ne' <| by
      dsimp only
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne',
        smul_neg]
      linear_combination (norm := module) hux.symm.trans hvw
  exact Set.ne_empty_iff_nonempty.mpr ⟨x - (w - x),
    la5_affGt_intro12 hxu hxv (div_pos (neg_pos.mpr ht) hc) (div_pos hb hc) (by rw [← hwx]; abel),
    la5_affLt_intro11 hxw (neg_lt_zero.mpr zero_lt_one) (by simp)⟩

theorem EXISTS_INTERSECTION_PROPERPLY {x z u v w : V3} (hxz : z ≠ x)
    (hdis : Disjoint ({x} : Set V3) ({v, w} : Set V3)) (hxu : x ≠ u)
    (hne : ¬ (affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3) = ∅))
    (hz : z ∈ affineSpan ℝ ({x, v, w} : Set V3)) (hcol : ¬ Collinear ℝ ({x, v, w} : Set V3)) :
    ∃ a b t : V3, ({a, b} : Set V3) ⊆ ({u, v, w} : Set V3) ∧
      t ∈ ((affineSpan ℝ ({x, z} : Set V3) : Set V3) ∩ conv0_p2 ({a, b} : Set V3)) ∧
      ¬(a ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3)) := by
  obtain ⟨a, b, t, hsub, hmem, hoff⟩ := la5_int_core hxz hdis hxu hne hz
  exact ⟨a, b, t, hsub, hmem, hoff hcol⟩

theorem LOFA_V_SUBSET_AFF_HULL {v w u : V3} (hFF : (v, w) ∈ FF)
    (h : convexLocalFan_p2 V E FF) (hu : u ∈ V)
    (hne : ¬ (affGt ({0} : Set V3) ({v, w} : Set V3) ∩ affLt ({0} : Set V3) ({u} : Set V3) = ∅)) :
    V ⊆ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) ∧ ¬ Collinear ℝ ({0, v, w} : Set V3) := by
  have hlo := h.1
  have hnc := LOCAL_FAN_IN_FF_NOT_COLLINEAR hlo hFF
  refine ⟨?_, hnc⟩
  have hv : v ∈ V := (WRGCVDR_BIJ hlo).1 hFF
  have hrw : rhoNode1_p2 FF v = w := epsilonFixed hFF fun y hy =>
    (congrArg Prod.snd ((WRGCVDR_BIJ hlo).2.1 hFF hy rfl)).symm
  have hw : w ∈ V := hrw ▸ LOCAL_FAN_ORBIT_MAP_VITER hlo hv 1
  have h0V : (0:V3) ∉ V := (la5_FAN_of_localFan hlo).2.2.2.1
  have hset3 : ({0, v, w} : Set V3) = {v, w, 0} := by ext; simp; tauto
  have hP : plane_p2 (affineSpan ℝ ({v, w, 0} : Set V3)) := ⟨0, v, w, hnc, hset3 ▸ rfl⟩
  have huP : u ∈ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) := by
    obtain ⟨x', hx'⟩ := Set.ne_empty_iff_nonempty.mp hne
    exact hset3 ▸ IN_AFF_HULL_3 (x := (0:V3)) hx'
  have hsub3 : ({u, v, w} : Set V3) ⊆ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) := fun z hz => by
    rcases hz with rfl | rfl | rfl
    · exact huP
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
  have hsubV : ({u, v, w} : Set V3) ⊆ V := fun z hz => by
    rcases hz with rfl | rfl | rfl <;> assumption
  have hdis0 : Disjoint ({(0:V3)} : Set V3) {v, w} :=
    Set.disjoint_singleton_left.mpr (by rintro (h0 | h0); exacts [h0V (h0 ▸ hv), h0V (h0 ▸ hw)])
  intro y hy
  obtain ⟨n, rfl⟩ : y ∈ orbitF_p2 (rhoNode1_p2 FF) v := LOCAL_FAN_ORBIT_MAP_V hlo hv ▸ hy
  clear hy
  induction n with
  | zero => exact subset_affineSpan ℝ _ (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hxV := LOCAL_FAN_ORBIT_MAP_VITER hlo hv n
    obtain ⟨a, b, t, hsubab, htmem, haint⟩ := EXISTS_INTERSECTION_PROPERPLY (x := (0:V3))
      (fun h0 => h0V (h0 ▸ hxV)) hdis0 (fun h0 => h0V (h0 ▸ hu)) hne (hset3 ▸ ih) hnc
    have hnotline : b ∉ (affineSpan ℝ ({0, (rhoNode1_p2 FF)^[n] v} : Set V3) : Set V3) :=
      fun hbm => haint ((AFF2_ITR_CONV0_IMP_SAME_ENDS htmem).2 hbm)
    have hdisOZ : ({a, b} : Set V3) ∩ (affineSpan ℝ ({0, (rhoNode1_p2 FF)^[n] v} : Set V3) : Set V3) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz1, hz2⟩ => by
        rcases hz1 with rfl | rfl; exacts [haint hz2, hnotline hz2]
    have hneOZ : ((affineSpan ℝ ({(rhoNode1_p2 FF)^[n] v, 0} : Set V3) : Set V3) ∩
        conv0_p2 ({b, a} : Set V3)) ≠ ∅ :=
      Set.ne_empty_iff_nonempty.mpr ⟨t, Set.pair_comm (0:V3) _ ▸ htmem.1,
        Set.pair_comm b a ▸ htmem.2⟩
    have hsubax : ({a, (rhoNode1_p2 FF)^[n] v, b} : Set V3) ⊆ V := fun z hz => by
      rcases hz with rfl | rfl | rfl
      · exact hsubV (hsubab (by simp))
      · exact hxV
      · exact hsubV (hsubab (by simp))
    have hsub2 : ({0, a, (rhoNode1_p2 FF)^[n] v, b} : Set V3) ⊆
        (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) := fun z hz => by
      rcases hz with rfl | rfl | rfl | rfl
      · exact subset_affineSpan ℝ _ (by simp)
      · exact hsub3 (hsubab (by simp))
      · exact ih
      · exact hsub3 (hsubab (by simp))
    exact (OZQVSFF h hsubax hP hsub2 hdisOZ hneOZ).2.1

end Kepler.Text
