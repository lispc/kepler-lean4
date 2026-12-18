module

public import Kepler.Text.Fan.ContraFan.Separation

/-!
# Kepler.Text.Fan.ContraFan.ContinuousCross

Continuous crossing invariants for `LEMMA_4_POINTS_FINAL`: segment–cone
intersection transfer (`cf4_aff_ge_inter_segments`), affine-span and IVT
hitting lemmas, and `cf4_continuous_lemma_aff_ge`.
-/

@[expose] public section

open Kepler.Geom Kepler.Text Kepler.Text.ContraFan Set Metric Classical

namespace Kepler.Text.ContraFanDeep

private theorem cf4_affSpan3_char (v1 v2 z : V3) :
    z ∈ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)) ↔
      ∃ a b : ℝ, z = a • v1 + b • v2 := by
  have hvs : vectorSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)) = Submodule.span ℝ ({v1, v2} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right (k := ℝ) (Set.mem_insert (0 : V3) _)]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨w, rfl | rfl | rfl, rfl⟩
      · simp
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    · rintro w (rfl | rfl)
      · exact ⟨w, Or.inr (Or.inl rfl), by simp⟩
      · exact ⟨w, Or.inr (Or.inr rfl), by simp⟩
  constructor
  · intro hz
    have hdir : z -ᵥ (0 : V3) ∈ (affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3))).direction :=
      AffineSubspace.vsub_mem_direction hz (mem_affineSpan ℝ (Set.mem_insert _ _))
    rw [direction_affineSpan, hvs, Submodule.mem_span_pair] at hdir
    obtain ⟨a, b, hab⟩ := hdir
    exact ⟨a, b, by simpa using hab.symm⟩
  · rintro ⟨a, b, rfl⟩
    have hmem : a • v1 + b • v2 ∈ (affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3))).direction := by
      rw [direction_affineSpan, hvs]; exact Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
    simpa using AffineSubspace.vadd_mem_of_mem_direction hmem (mem_affineSpan ℝ (Set.mem_insert (0 : V3) _))

theorem cf4_aff_ge_inter_segments {v w u p : V3}
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v, u} : Set V3)))
    (hp : p ∈ affGe {0} ({v, u} : Set V3))
    (hcross : (segment ℝ v w ∩ affGe {0} ({u} : Set V3)).Nonempty) :
    (segment ℝ p w ∩ affGe {0} ({u} : Set V3)).Nonempty := by
  obtain ⟨hv0, hu0, hnc⟩ := cf4_not_collinear_smul hcol
  have hvu : v ≠ u := fun he => hnc 1 (by rw [he, one_smul])
  obtain ⟨x, ⟨c1, c2, hc1, hc2, hc12, hx⟩, hxu⟩ := hcross
  obtain ⟨t, ht, hxt⟩ := (affGe_0_1_char u x).1 hxu
  obtain ⟨a, b, ha, hb, hpab⟩ := (affGe_0_2_char hv0 hu0 hvu p).1 hp
  rcases lt_or_eq_of_le (by linarith : c2 ≤ 1) with hc21 | rfl
  · have hd0 : 0 < (1 - c2) + a * c2 := by nlinarith
    have hkey : (1 - c2) • p + (a * c2) • w = (a * t + b * (1 - c2)) • u := by
      have hva : ((1 - c2) * a) • v + (a * c2) • w = (a * t) • u := by
        rw [show ((1 - c2) * a) • v + (a * c2) • w = a • (c1 • v + c2 • w) by
          rw [show c1 = 1 - c2 by linarith]; module, hx, hxt, smul_smul]
      rw [hpab, smul_add, smul_smul, smul_smul, add_right_comm, hva]; module
    refine ⟨(1 - c2 + a * c2)⁻¹ • ((1 - c2) • p + (a * c2) • w),
      ⟨(1 - c2) * (1 - c2 + a * c2)⁻¹, (a * c2) * (1 - c2 + a * c2)⁻¹,
        by positivity, by positivity, by rw [← add_mul, mul_inv_cancel₀ hd0.ne'], by module⟩,
      (affGe_0_1_char u _).2 ⟨(1 - c2 + a * c2)⁻¹ * (a * t + b * (1 - c2)),
        by positivity, by rw [hkey, smul_smul]⟩⟩
  · have hxw : w = x := by rw [← hx, show c1 = 0 by linarith, zero_smul, one_smul, zero_add]
    exact ⟨w, ⟨0, 1, by norm_num, by norm_num, by norm_num, by simp⟩,
      (affGe_0_1_char u w).2 ⟨t, ht, hxw.trans hxt⟩⟩

theorem cf4_continuous_intersection_point {v1 v2 w n : V3} (f : ℝ → V3) (t1 : ℝ)
    (_ht1 : 0 ≤ t1)
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v1, v2} : Set V3)))
    (hf : ContinuousOn f (Set.Icc 0 t1))
    (h1n : inner ℝ v1 n = 0) (h2n : inner ℝ v2 n = 0) (hwn : 0 < inner ℝ w n)
    (hfn : ∀ t ∈ Set.Icc 0 t1, inner ℝ (f t) n ≤ 0) :
    ∃ α β : ℝ → ℝ, (ContinuousOn α (Set.Icc 0 t1) ∧ ContinuousOn β (Set.Icc 0 t1)) ∧
      ∀ t ∈ Set.Icc 0 t1,
        segment ℝ (f t) w ∩ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3))
          = {α t • v1 + β t • v2} := by
  obtain ⟨hv10, -, hnc⟩ := cf4_not_collinear_smul hcol
  have hindep : LinearIndependent ℝ ![v1, v2] := cf4_linearIndependent_pair hcol
  have hn0 : n ≠ 0 := fun h => by rw [h, inner_zero_right] at hwn; norm_num at hwn
  have habs : |inner ℝ v1 v2| < ‖v1‖ * ‖v2‖ := by
    refine lt_of_le_of_ne (abs_real_inner_le_norm v1 v2) fun heq => ?_
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ ‖v1‖ * ‖v2‖)).1 heq with hsgn | hsgn
    · have h2 := congrArg (‖v1‖⁻¹ • ·) ((inner_eq_norm_mul_iff_real (x := v1) (y := v2)).1 hsgn)
      rw [inv_smul_smul₀ (norm_pos_iff.2 hv10).ne', smul_smul] at h2
      exact hnc (‖v1‖⁻¹ * ‖v2‖) h2.symm
    · have h2 := congrArg (‖v1‖⁻¹ • ·) ((inner_eq_norm_mul_iff_real (x := v1) (y := -v2)).1
        (by rw [inner_neg_right, norm_neg, hsgn]; ring))
      rw [norm_neg, inv_smul_smul₀ (norm_pos_iff.2 hv10).ne', smul_smul] at h2
      exact hnc (-(‖v1‖⁻¹ * ‖v2‖)) (by rw [neg_smul, h2, neg_neg])
  set hG : ℝ := inner ℝ v1 v1 * inner ℝ v2 v2 - inner ℝ v1 v2 * inner ℝ v1 v2
  have hGpos : 0 < hG := by
    have hsq : inner ℝ v1 v2 ^ 2 < (‖v1‖ * ‖v2‖) ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq₀ (abs_nonneg _) (by positivity) |>.mpr habs
    rw [show hG = ‖v1‖ ^ 2 * ‖v2‖ ^ 2 - inner ℝ v1 v2 ^ 2 by
      simp only [hG, real_inner_self_eq_norm_sq]; ring]
    nlinarith
  let s : ℝ → ℝ := fun t => -inner ℝ (f t) n / (inner ℝ w n - inner ℝ (f t) n)
  let x : ℝ → V3 := fun t => (1 - s t) • f t + s t • w
  let α : ℝ → ℝ := fun t => (inner ℝ (x t) v1 * inner ℝ v2 v2 - inner ℝ (x t) v2 * inner ℝ v1 v2) / hG
  let β : ℝ → ℝ := fun t => (inner ℝ v1 v1 * inner ℝ (x t) v2 - inner ℝ v1 v2 * inner ℝ (x t) v1) / hG
  have hsc : ContinuousOn s (Set.Icc 0 t1) :=
    (hf.inner continuous_const.continuousOn).neg.div
      (continuous_const.continuousOn.sub (hf.inner continuous_const.continuousOn))
      fun t ht => by linarith [hfn t ht]
  have hxc : ContinuousOn x (Set.Icc 0 t1) :=
    ((continuous_const.continuousOn.sub hsc).smul hf).add (hsc.smul continuous_const.continuousOn)
  refine ⟨α, β, ⟨((hxc.inner continuous_const.continuousOn |>.mul continuous_const.continuousOn).sub
      (hxc.inner continuous_const.continuousOn |>.mul continuous_const.continuousOn)).div_const hG,
    ((continuous_const.continuousOn.mul (hxc.inner continuous_const.continuousOn)).sub
      (continuous_const.continuousOn.mul (hxc.inner continuous_const.continuousOn))).div_const hG⟩,
    fun t ht => ?_⟩
  have hD : 0 < inner ℝ w n - inner ℝ (f t) n := by linarith [hfn t ht]
  have hs0 : 0 ≤ s t := div_nonneg (by linarith [hfn t ht]) hD.le
  have hs1 : s t ≤ 1 := (div_le_iff₀ hD).mpr (by linarith)
  have hxn : inner ℝ (x t) n = 0 := by
    simp only [x, s, inner_add_left, real_inner_smul_left]; field_simp [hD.ne']; ring
  obtain ⟨a0, b0, hxpt⟩ := cf4_plane_repr (v2 := v1) (v4 := v2) hindep hn0 h1n h2n hxn
  have hαeq : α t = a0 := by
    simp only [α, hxpt, inner_add_left, real_inner_smul_left]
    rw [real_inner_comm v1 v2, div_eq_iff hGpos.ne']; simp only [hG]; ring
  have hβeq : β t = b0 := by
    simp only [β, hxpt, inner_add_left, real_inner_smul_left]
    rw [real_inner_comm v1 v2, div_eq_iff hGpos.ne']; simp only [hG]; ring
  have hxat : x t = α t • v1 + β t • v2 := by rw [hαeq, hβeq, hxpt]
  ext z; constructor
  · rintro ⟨⟨σ, τ, -, -, hστ, hz⟩, haff⟩
    obtain ⟨a, b, rfl⟩ := (cf4_affSpan3_char v1 v2 z).1 haff
    have hzn : inner ℝ (a • v1 + b • v2) n = 0 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1n, h2n]; ring
    have hτs : τ = s t := by
      rw [← hz, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        show σ = 1 - τ by linarith] at hzn
      simp only [s]; rw [eq_div_iff hD.ne']; linarith
    have hσs : σ = 1 - s t := by linarith
    rw [Set.mem_singleton_iff, ← hxat, ← hz, hτs, hσs]
  · rintro rfl
    exact ⟨⟨1 - s t, s t, by linarith, hs0, by ring, hxat⟩,
      (cf4_affSpan3_char v1 v2 _).2 ⟨α t, β t, rfl⟩⟩

theorem cf4_mem_affSpan3_of_inner_eq {v1 v2 n x : V3}
    (hindep : LinearIndependent ℝ ![v1, v2]) (hn : n ≠ 0)
    (h1n : inner ℝ v1 n = 0) (h2n : inner ℝ v2 n = 0)
    (hxn : inner ℝ x n = 0) :
    x ∈ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)) :=
  (cf4_affSpan3_char v1 v2 x).2 (cf4_plane_repr (v2 := v1) (v4 := v2) hindep hn h1n h2n hxn)

private theorem cf4_ivt_first_hit (g : ℝ → ℝ) (c t1 : ℝ) (ht1 : 0 ≤ t1)
    (hgc : ContinuousOn g (Set.Icc 0 t1)) (h0 : g 0 ≤ c) (h1 : c ≤ g t1) :
    ∃ x, 0 ≤ x ∧ x ≤ t1 ∧ g x = c ∧ ∀ t ∈ Set.Ico 0 x, g t < c := by
  set S : Set ℝ := Set.Icc 0 t1 ∩ g ⁻¹' Set.Ici c
  have hScc : IsClosed S := hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨t1, ⟨ht1, le_rfl⟩, h1⟩
  have hbd : BddBelow S := ⟨0, fun _ hy => hy.1.1⟩
  obtain ⟨⟨⟨hx0, hxt⟩, hxc⟩, xlb⟩ := hScc.isLeast_csInf hne hbd
  refine ⟨sInf S, hx0, hxt, le_antisymm ?_ hxc, fun t ht => ?_⟩
  · by_contra hgt; push Not at hgt
    obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc hx0
      (hgc.mono (Set.Icc_subset_Icc_right hxt)) ⟨h0, hgt.le⟩
    have hyle : sInf S ≤ y := xlb ⟨⟨hy.1, hy.2.trans hxt⟩, hgy.ge⟩
    have hyeq : y = sInf S := le_antisymm hy.2 hyle
    linarith [hyeq ▸ hgy]
  · by_contra hcon; push Not at hcon
    exact not_lt.2 (xlb ⟨⟨ht.1, ht.2.le.trans hxt⟩, hcon⟩) ht.2

theorem cf4_ivt_first_dec (g : ℝ → ℝ) (c t1 : ℝ) (ht1 : 0 ≤ t1)
    (hgc : ContinuousOn g (Set.Icc 0 t1)) (h0 : c ≤ g 0) (h1 : g t1 ≤ c) :
    ∃ x, 0 ≤ x ∧ x ≤ t1 ∧ g x = c ∧ ∀ t ∈ Set.Ico 0 x, c < g t := by
  obtain ⟨x, hx0, hxt, hxc, hlt⟩ :=
    cf4_ivt_first_hit (fun t => -g t) (-c) t1 ht1 hgc.neg (neg_le_neg h0) (neg_le_neg h1)
  exact ⟨x, hx0, hxt, by linarith, fun t ht => by linarith [hlt t ht]⟩

private theorem cf4_in_aff_ge_cases {v1 v2 v w : V3}
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v1, v2} : Set V3)))
    (hnb : (0:V3) ∉ segment ℝ v w)
    (hv : v ∈ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)))
    (hw : w ∈ affGe {0} ({v1, v2} : Set V3)) :
    v ∈ affGe {0} ({v1, v2} : Set V3) ∨
      v1 ∈ affGe {0} ({v, w} : Set V3) ∨
      v2 ∈ affGe {0} ({v, w} : Set V3) := by
  obtain ⟨hv10, hv20, hnc⟩ := cf4_not_collinear_smul hcol
  have hv12 : v1 ≠ v2 := fun he => hnc 1 (by rw [he, one_smul])
  obtain ⟨hv0, hw0, hznb⟩ := cf4_zero_not_between hnb
  by_cases hvcone : v ∈ affGe {0} ({v1, v2} : Set V3)
  · exact Or.inl hvcone
  obtain ⟨t1, t2, hveq⟩ := (cf4_affSpan3_char v1 v2 v).1 hv
  have hneg : t1 < 0 ∨ t2 < 0 := by
    by_contra hcon; push Not at hcon
    exact hvcone ((affGe_0_2_char hv10 hv20 hv12 _).2 ⟨t1, t2, hcon.1, hcon.2, hveq⟩)
  obtain ⟨t3, t4, ht3, ht4, hw'⟩ := (affGe_0_2_char hv10 hv20 hv12 w).1 hw
  have hvw : v ≠ w := fun he => hvcone (he ▸ hw)
  rcases eq_or_lt_of_le ht3 with rfl | ht3p
  · have ht4p : 0 < t4 := lt_of_le_of_ne ht4 fun h => hw0 (by simp [hw', ← h])
    exact Or.inr (Or.inr ((affGe_0_2_char hv0 hw0 hvw v2).2
      ⟨0, t4⁻¹, le_rfl, by positivity, by rw [zero_smul, zero_add, hw', zero_smul, zero_add,
        inv_smul_smul₀ ht4p.ne']⟩))
  rcases eq_or_lt_of_le ht4 with rfl | ht4p
  · exact Or.inr (Or.inl ((affGe_0_2_char hv0 hw0 hvw v1).2
      ⟨0, t3⁻¹, le_rfl, by positivity, by rw [zero_smul, zero_add, hw', zero_smul, add_zero,
        inv_smul_smul₀ ht3p.ne']⟩))
  have key1 : t3 • v - t1 • w = (t2 * t3 - t1 * t4) • v2 := by rw [hveq, hw']; module
  have key2 : t2 • w - t4 • v = (t2 * t3 - t1 * t4) • v1 := by rw [hveq, hw']; module
  have hdne : t2 * t3 - t1 * t4 ≠ 0 := fun hh0 => by
    rcases hneg with h1n | h2n
    · exact hznb t1 t3 h1n ht3p (sub_eq_zero.mp (by rw [key1, hh0, zero_smul])).symm
    · exact hznb t2 t4 h2n ht4p (sub_eq_zero.mp (by rw [key2, hh0, zero_smul]))
  rcases lt_or_gt_of_ne hdne with hdpn | hdp
  · have h2n0 : t2 ≤ 0 := by rcases hneg with h1n | h2n <;> nlinarith
    have hd2p : 0 < t1 * t4 - t2 * t3 := by linarith
    refine Or.inr (Or.inl ((affGe_0_2_char hv0 hw0 hvw v1).2
      ⟨(t1 * t4 - t2 * t3)⁻¹ * t4, (t1 * t4 - t2 * t3)⁻¹ * -t2,
        by positivity, mul_nonneg (inv_nonneg.2 hd2p.le) (neg_nonneg.2 h2n0), ?_⟩))
    have hinv : (t1 * t4 - t2 * t3)⁻¹ • (t4 • v - t2 • w) = v1 := by
      rw [show t4 • v - t2 • w = (t1 * t4 - t2 * t3) • v1 by rw [hveq, hw']; module,
        inv_smul_smul₀ hd2p.ne']
    rw [← hinv]; module
  · have h1n0 : t1 ≤ 0 := by rcases hneg with h1n | h2n <;> nlinarith
    refine Or.inr (Or.inr ((affGe_0_2_char hv0 hw0 hvw v2).2
      ⟨(t2 * t3 - t1 * t4)⁻¹ * t3, (t2 * t3 - t1 * t4)⁻¹ * -t1,
        by positivity, mul_nonneg (inv_nonneg.2 hdp.le) (neg_nonneg.2 h1n0), ?_⟩))
    have hinv : (t2 * t3 - t1 * t4)⁻¹ • (t3 • v - t1 • w) = v2 := by
      rw [key1, inv_smul_smul₀ hdp.ne']
    rw [← hinv]; module

theorem cf4_segment_intersects_aff_ge {v1 v2 v w : V3}
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v1, v2} : Set V3)))
    (hnb : (0:V3) ∉ segment ℝ v w)
    (hv : v ∈ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)))
    (_hw : w ∈ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)))
    (hcross : (segment ℝ v w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty) :
    v ∈ affGe {0} ({v1, v2} : Set V3) ∨
      v1 ∈ affGe {0} ({v, w} : Set V3) ∨
      v2 ∈ affGe {0} ({v, w} : Set V3) := by
  obtain ⟨hv0, hw0, -⟩ := cf4_zero_not_between hnb
  obtain ⟨p, ⟨u, u', hu, hu', huu, hpeq⟩, hpcone⟩ := hcross
  rcases eq_or_ne v w with rfl | hvw
  · exact Or.inl (by rwa [show v = p by rw [← hpeq, ← add_smul, huu, one_smul]])
  rcases eq_or_lt_of_le hu' with rfl | hu'p
  · exact Or.inl (by rwa [show v = p by rw [← hpeq, show u = 1 by linarith, one_smul, zero_smul, add_zero]])
  have hsub : segment ℝ v p ⊆ segment ℝ v w := fun q ⟨s, s', hs, hs', hss, hqeq⟩ =>
    ⟨s + s' * u, s' * u', by positivity, by positivity, by linear_combination hss + s' * huu,
      by rw [← hqeq, ← hpeq]; module⟩
  have hpne : p ≠ 0 := fun he => hnb (he ▸ ⟨u, u', hu, hu', huu, hpeq⟩)
  have hvvp : v ≠ p := fun he => hvw <| by
    have h1 : u' • (w - v) = 0 := by
      rw [smul_sub, show u' • w = p - u • v from eq_sub_of_add_eq' hpeq, ← he,
        show u' = 1 - u by linarith]; module
    exact (sub_eq_zero.mp ((smul_eq_zero.1 h1).resolve_left hu'p.ne')).symm
  have hmono : affGe {0} ({v, p} : Set V3) ⊆ affGe {0} ({v, w} : Set V3) :=
    cf4_cone_mono hv0 hw0 hvw hv0 hpne hvvp
      ((affGe_0_2_char hv0 hw0 hvw v).2 ⟨1, 0, zero_le_one, le_rfl, by simp⟩)
      (cf4_segment_mem_cone hv0 hw0 hvw ⟨u, u', hu, hu', huu, hpeq⟩)
  rcases cf4_in_aff_ge_cases hcol (fun h0 => hnb (hsub h0)) hv hpcone with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (hmono h))
  · exact Or.inr (Or.inr (hmono h))

theorem cf4_continuous_lemma_aff_ge {v1 v2 w : V3} (f : ℝ → V3) (h : ℝ) (hh : 0 ≤ h)
    (hf : ContinuousOn f (Set.Icc 0 h))
    (hstart : (segment ℝ (f 0) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty)
    (hnb : ∀ t ∈ Set.Icc 0 h, (0:V3) ∉ segment ℝ (f t) w)
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v1, v2} : Set V3))) :
    (∀ t ∈ Set.Icc 0 h, (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty) ∨
      (∃ x, 0 ≤ x ∧ x ≤ h ∧
        (∀ t ∈ Set.Icc 0 x, (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty) ∧
        (f x ∈ affGe {0} ({v1, v2} : Set V3) ∨
          v1 ∈ affGe {0} ({f x, w} : Set V3) ∨
          v2 ∈ affGe {0} ({f x, w} : Set V3))) := by
  obtain ⟨hv10, hv20, hnc⟩ := cf4_not_collinear_smul hcol
  have hv12 : v1 ≠ v2 := fun he => hnc 1 (by rw [he, one_smul])
  have hindep : LinearIndependent ℝ ![v1, v2] := cf4_linearIndependent_pair hcol
  obtain ⟨-, hw0, -⟩ := cf4_zero_not_between (hnb 0 ⟨le_rfl, hh⟩)
  by_cases hall : ∀ t ∈ Set.Icc 0 h, (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty
  · exact Or.inl hall
  push Not at hall
  obtain ⟨t1, ht1I, ht1ne⟩ := hall
  have hcne : cf4Cross v1 v2 ≠ 0 := cf4Cross_ne_zero hcol
  obtain ⟨n, hn0, hv1n, hv2n, hf0n⟩ :
      ∃ n : V3, n ≠ 0 ∧ inner ℝ v1 n = 0 ∧ inner ℝ v2 n = 0 ∧ inner ℝ (f 0) n ≤ 0 := by
    rcases le_or_gt (inner ℝ (f 0) (cf4Cross v1 v2)) 0 with hs | hs
    · exact ⟨cf4Cross v1 v2, hcne, cf4Cross_dot_left v1 v2, cf4Cross_dot_right v1 v2, hs⟩
    · exact ⟨-cf4Cross v1 v2, neg_ne_zero.mpr hcne, by simp [cf4Cross_dot_left],
        by simp [cf4Cross_dot_right], by rw [inner_neg_right]; linarith⟩
  have hcone_n : ∀ p ∈ affGe {0} ({v1, v2} : Set V3), inner ℝ p n = 0 := fun p hp => by
    obtain ⟨a, b, -, -, rfl⟩ := (affGe_0_2_char hv10 hv20 hv12 p).1 hp
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hv1n, hv2n]; ring
  obtain ⟨p0, ⟨u0, u0', hu00, hu00', hu001, hp0eq⟩, hp0cone⟩ := hstart
  have hDu0 : u0 * inner ℝ (f 0) n + u0' * inner ℝ w n = 0 := by
    have h1 := hcone_n p0 hp0cone
    rwa [← hp0eq, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
  have hstart0 : ∀ t ∈ Set.Icc (0 : ℝ) 0,
      (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty := fun t ht => by
    rw [le_antisymm ht.2 ht.1]; exact ⟨p0, ⟨u0, u0', hu00, hu00', hu001, hp0eq⟩, hp0cone⟩
  rcases lt_trichotomy (inner ℝ w n) 0 with hwn | hwn | hwn
  · have hu0z : u0' = 0 := le_antisymm (by nlinarith) hu00'
    have hp0f0 : p0 = f 0 := by
      rw [← hp0eq, hu0z, show u0 = 1 by linarith, zero_smul, one_smul, add_zero]
    exact Or.inr ⟨0, le_rfl, hh, hstart0, Or.inl (hp0f0 ▸ hp0cone)⟩
  · have hwcone : w ∉ affGe {0} ({v1, v2} : Set V3) := fun hwc => by
      have : w ∈ segment ℝ (f t1) w ∩ affGe {0} ({v1, v2} : Set V3) :=
        ⟨⟨0, 1, by norm_num, by norm_num, by norm_num, by simp⟩, hwc⟩
      rw [ht1ne] at this; exact this
    have hu0ne : u0 ≠ 0 := fun hz => hwcone <| by
      rwa [show w = p0 by rw [← hp0eq, hz, show u0' = 1 by linarith, zero_smul, one_smul, zero_add]]
    have hf0n0 : inner ℝ (f 0) n = 0 := by
      rw [hwn, mul_zero, add_zero] at hDu0; exact (mul_eq_zero.1 hDu0).resolve_left hu0ne
    exact Or.inr ⟨0, le_rfl, hh, hstart0, cf4_segment_intersects_aff_ge hcol (hnb 0 ⟨le_rfl, hh⟩)
      (cf4_mem_affSpan3_of_inner_eq hindep hn0 hv1n hv2n hf0n0)
      (cf4_mem_affSpan3_of_inner_eq hindep hn0 hv1n hv2n hwn)
      ⟨p0, ⟨u0, u0', hu00, hu00', hu001, hp0eq⟩, hp0cone⟩⟩
  · obtain ⟨r, hr0, hrh, hrle, hrdisj⟩ :
        ∃ r, 0 ≤ r ∧ r ≤ h ∧ (∀ t ∈ Set.Icc 0 r, inner ℝ (f t) n ≤ 0) ∧
          (((∀ t ∈ Set.Icc 0 r, (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty) ∧
              f r ∈ affGe {0} ({v1, v2} : Set V3)) ∨
            (∃ t1' ∈ Set.Icc 0 r, segment ℝ (f t1') w ∩ affGe {0} ({v1, v2} : Set V3) = ∅)) := by
      by_cases hle : ∀ t ∈ Set.Icc 0 h, inner ℝ (f t) n ≤ 0
      · exact ⟨h, hh, le_rfl, hle, Or.inr ⟨t1, ht1I, ht1ne⟩⟩
      push Not at hle; obtain ⟨tt, httI, htt⟩ := hle
      obtain ⟨x, hx0, hxt, hxc, hlt⟩ := cf4_ivt_first_hit (fun t => inner ℝ (f t) n) 0 tt httI.1
        ((hf.inner continuous_const.continuousOn).mono (Set.Icc_subset_Icc_right httI.2)) hf0n htt.le
      refine ⟨x, hx0, hxt.trans httI.2, fun t ht => by
        rcases eq_or_lt_of_le ht.2 with rfl | htx
        · exact hxc.le
        · exact (hlt t ⟨ht.1, htx⟩).le, ?_⟩
      by_cases hx1 : ∀ t ∈ Set.Icc 0 x, (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty
      · refine Or.inl ⟨hx1, ?_⟩
        exact cf4_segment_inter_aff_ge_ends hv10 hv20 hv12 hv1n hv2n hxc hwn.ne' (hx1 x ⟨hx0, le_rfl⟩)
      · push Not at hx1; exact Or.inr hx1
    rcases hrdisj with ⟨hrempty, hrcone⟩ | ⟨t1', ht1'I, ht1ne'⟩
    · exact Or.inr ⟨r, hr0, hrh, hrempty, Or.inl hrcone⟩
    obtain ⟨α, β, ⟨hαc, hβc⟩, habpoint⟩ := cf4_continuous_intersection_point f r hr0 hcol
      (hf.mono (Set.Icc_subset_Icc_right hrh)) hv1n hv2n hwn hrle
    have ha1 : ∀ t ∈ Set.Icc 0 r, α t • v1 + β t • v2 ∈ segment ℝ (f t) w := fun t ht => by
      have hmem : α t • v1 + β t • v2 ∈ segment ℝ (f t) w ∩
          affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)) := by
        rw [habpoint t ht]; exact Set.mem_singleton _
      exact hmem.1
    have ha3 : ∀ t ∈ Set.Icc 0 r, 0 ≤ α t → 0 ≤ β t →
        (segment ℝ (f t) w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty := fun t ht ha hb =>
      ⟨α t • v1 + β t • v2, ha1 t ht, (affGe_0_2_char hv10 hv20 hv12 _).2 ⟨α t, β t, ha, hb, rfl⟩⟩
    have ha5 : 0 ≤ min (α 0) (β 0) := by
      have hp0aff : p0 ∈ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)) := by
        obtain ⟨s, u, -, -, h⟩ := (affGe_0_2_char hv10 hv20 hv12 p0).1 hp0cone
        exact (cf4_affSpan3_char v1 v2 p0).2 ⟨s, u, h⟩
      have h0 : p0 = α 0 • v1 + β 0 • v2 := by
        have hm : p0 ∈ segment ℝ (f 0) w ∩ affineSpan ℝ (insert (0:V3) ({v1, v2} : Set V3)) :=
          ⟨⟨u0, u0', hu00, hu00', hu001, hp0eq⟩, hp0aff⟩
        rwa [habpoint 0 ⟨le_rfl, hr0⟩, Set.mem_singleton_iff] at hm
      obtain ⟨s, u, hs, hu, hrepr⟩ := (affGe_0_2_char hv10 hv20 hv12 p0).1 hp0cone
      obtain ⟨e1, e2⟩ := cf4_repr_unique hindep h0.symm hrepr.symm
      exact le_min (e1 ▸ hs) (e2 ▸ hu)
    have hm1 : min (α t1') (β t1') ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨z, hz⟩ := ha3 t1' ht1'I (lt_min_iff.mp hpos).1.le (lt_min_iff.mp hpos).2.le
      rw [ht1ne'] at hz; exact hz
    obtain ⟨x, hx0, hxt1', hmin0, hminpos⟩ := cf4_ivt_first_dec (fun t => min (α t) (β t)) 0 t1'
      ht1'I.1 ((hαc.inf hβc).mono (Set.Icc_subset_Icc_right ht1'I.2)) ha5 hm1
    have hxr : x ≤ r := hxt1'.trans ht1'I.2
    have hxnn : ∀ t ∈ Set.Icc 0 x, 0 ≤ α t ∧ 0 ≤ β t := fun t ht => by
      have hm : 0 ≤ min (α t) (β t) := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hmin0.ge
        · exact (hminpos t ⟨ht.1, hlt⟩).le
      exact ⟨le_trans hm (min_le_left _ _), le_trans hm (min_le_right _ _)⟩
    have hvfxw : f x ≠ w := fun he => by
      have := hrle x ⟨hx0, hxr⟩; rw [he] at this; linarith
    have hfx0 : f x ≠ 0 := (cf4_zero_not_between (hnb x ⟨hx0, hxr.trans hrh⟩)).1
    have mk_cone : ∀ {v' : V3} {c : ℝ}, 0 ≤ c → c • v' ∈ segment ℝ (f x) w →
        v' ∈ affGe {0} ({f x, w} : Set V3) := fun {v' c} hc hseg => by
      have hcne : c ≠ 0 := fun hz =>
        hnb x ⟨hx0, hxr.trans hrh⟩ (by rw [← zero_smul ℝ v', ← hz]; exact hseg)
      obtain ⟨a, b, ha, hb, -, heq⟩ := hseg
      exact (affGe_0_2_char hfx0 hw0 hvfxw v').2 ⟨c⁻¹ * a, c⁻¹ * b,
        mul_nonneg (inv_nonneg.2 hc) ha, mul_nonneg (inv_nonneg.2 hc) hb, by
          have h2 := congrArg (c⁻¹ • ·) heq
          rw [inv_smul_smul₀ hcne, smul_add, smul_smul, smul_smul] at h2; exact h2.symm⟩
    refine Or.inr ⟨x, hx0, hxr.trans hrh,
      fun t ht => ha3 t ⟨ht.1, ht.2.trans hxr⟩ (hxnn t ht).1 (hxnn t ht).2, ?_⟩
    rcases min_choice (α x) (β x) with hαm | hβm
    · have hα0 : α x = 0 := hαm.symm.trans hmin0
      exact Or.inr (Or.inr (mk_cone (hxnn x ⟨hx0, le_rfl⟩).2
        (by simpa [hα0] using ha1 x ⟨hx0, hxr⟩)))
    · have hβ0 : β x = 0 := hβm.symm.trans hmin0
      exact Or.inr (Or.inl (mk_cone (hxnn x ⟨hx0, le_rfl⟩).1
        (by simpa [hβ0] using ha1 x ⟨hx0, hxr⟩)))

end Kepler.Text.ContraFanDeep
