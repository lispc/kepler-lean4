module

public import Kepler.Text.Fan.ContraFan.Basic

/-!
# Kepler.Text.Fan.ContraFan.Separation

Four-point cone-intersection reduction, separation-plane geometry, and axial
rotation lemmas for `LEMMA_4_POINTS_FINAL`.
-/

@[expose] public section

open Kepler.Geom Kepler.Text Kepler.Text.ContraFan Set Metric Classical

namespace Kepler.Text.ContraFanDeep

/-! ## Cone Intersection Implies Segment–Convex-Hull Intersection -/

theorem cf4_smul_mem_convexHull3 {v2 v4 z : V3} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : a + b ≤ 1) (hz : a • v2 + b • v4 = z) :
    z ∈ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3)) := by
  have h0 : (0 : V3) ∈ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
    subset_convexHull _ _ (Set.mem_insert _ _)
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | habp
  · have ⟨ha0, hb0⟩ := (add_eq_zero_iff_of_nonneg ha hb).mp hab0.symm
    simpa [ha0, hb0, ← hz] using h0
  · set s := a + b
    have hy : (s⁻¹ * a) • v2 + (s⁻¹ * b) • v4 ∈ segment ℝ v2 v4 :=
      ⟨s⁻¹ * a, s⁻¹ * b, mul_nonneg (inv_nonneg.2 habp.le) ha,
        mul_nonneg (inv_nonneg.2 habp.le) hb, by rw [← mul_add, inv_mul_cancel₀ habp.ne'], rfl⟩
    have hyH : (s⁻¹ * a) • v2 + (s⁻¹ * b) • v4 ∈ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
      segment_subset_convexHull (by simp) (by simp) hy
    have hzseg : z ∈ segment ℝ (0 : V3) ((s⁻¹ * a) • v2 + (s⁻¹ * b) • v4) :=
      ⟨1 - s, s, by linarith, habp.le, by ring, by
        simp only [smul_zero, zero_add, smul_add, smul_smul, mul_inv_cancel_left₀ habp.ne', hz]⟩
    exact (convex_convexHull ℝ _).segment_subset h0 hyH hzseg

private theorem cf4_segment_conv_aux {v1 v2 v3 v4 p : V3} (hp : p ≠ 0)
    {t1 t2 t1' t2' : ℝ} (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h1' : 0 ≤ t1') (h2' : 0 ≤ t2')
    (he1 : t1 • v1 + t2 • v3 = p) (he2 : t1' • v2 + t2' • v4 = p)
    (hle : t1' + t2' ≤ t1 + t2) :
    (segment ℝ v1 v3 ∩ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3))).Nonempty := by
  have hs : 0 < t1 + t2 := lt_of_le_of_ne (add_nonneg h1 h2) fun h => by
    have ⟨h10, h20⟩ := (add_eq_zero_iff_of_nonneg h1 h2).mp h.symm
    exact hp (by simpa [h10, h20] using he1.symm)
  have hsn : (0 : ℝ) ≤ (t1 + t2)⁻¹ := inv_nonneg.2 hs.le
  refine ⟨(t1 + t2)⁻¹ • p,
    ⟨(t1 + t2)⁻¹ * t1, (t1 + t2)⁻¹ * t2, mul_nonneg hsn h1, mul_nonneg hsn h2,
      by rw [← mul_add, inv_mul_cancel₀ hs.ne'], by rw [← smul_smul, ← smul_smul, ← smul_add, he1]⟩,
    cf4_smul_mem_convexHull3 (mul_nonneg hsn h1') (mul_nonneg hsn h2')
      (by rw [← mul_add]; exact (mul_le_mul_of_nonneg_left hle hsn).trans (inv_mul_cancel₀ hs.ne').le)
      (by rw [← smul_smul, ← smul_smul, ← smul_add, he2])⟩

theorem cf4_cone_inter_imp_segment_conv {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus)
    (hb3 : v3 ∈ ballAnnulus) (hb4 : v4 ∈ ballAnnulus)
    (h13 : v1 ≠ v3) (h24 : v2 ≠ v4)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hd13 : 2 ≤ dist v1 v3) (hd24 : 2 ≤ dist v2 v4)
    (hp : ∃ p, p ≠ 0 ∧ p ∈ affGe {0} ({v1, v3} : Set V3) ∩ affGe {0} ({v2, v4} : Set V3)) :
    ∃ w1 w2 w3 w4 : V3,
      w1 ∈ ballAnnulus ∧ w2 ∈ ballAnnulus ∧ w3 ∈ ballAnnulus ∧ w4 ∈ ballAnnulus ∧
      dist w1 w3 ≤ 2 * h0 ∧ dist w2 w4 ≤ 2 * h0 ∧
      2 ≤ dist w1 w2 ∧ 2 ≤ dist w1 w4 ∧ 2 ≤ dist w2 w3 ∧ 2 ≤ dist w3 w4 ∧ 2 ≤ dist w2 w4 ∧
      (segment ℝ w1 w3 ∩ convexHull ℝ (insert (0:V3) ({w2, w4} : Set V3))).Nonempty := by
  have ne0 : ∀ {v : V3}, v ∈ ballAnnulus → v ≠ 0 := fun hv h => by
    have := (inBallAnnulus hv).1; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨p, hpn, hp1, hp2⟩ := hp
  obtain ⟨t1, t2, ht1, ht2, he1⟩ := (affGe_0_2_char (ne0 hb1) (ne0 hb3) h13 p).1 hp1
  obtain ⟨t1', t2', ht1', ht2', he2⟩ := (affGe_0_2_char (ne0 hb2) (ne0 hb4) h24 p).1 hp2
  rcases le_or_gt (t1' + t2') (t1 + t2) with hle | hlt
  · exact ⟨v1, v2, v3, v4, hb1, hb2, hb3, hb4, hd13l, hd24l, hd12, hd14, hd23, hd34, hd24,
      cf4_segment_conv_aux hpn ht1 ht2 ht1' ht2' he1.symm he2.symm hle⟩
  · exact ⟨v2, v1, v4, v3, hb2, hb1, hb4, hb3, hd24l, hd13l,
      dist_comm v2 v1 ▸ hd12, hd23, hd14, dist_comm v4 v3 ▸ hd34, hd13,
      cf4_segment_conv_aux hpn ht1' ht2' ht1 ht2 he2.symm he1.symm hlt.le⟩

/-! ## Separation Plane and Axial Rotation Lemmas -/

theorem cf4_not_between_estd {v w : V3} (hv : v ∈ ballAnnulus)
    (hw : w ∈ ballAnnulus) (hd : dist v w ≤ 2 * h0) : (0:V3) ∉ segment ℝ v w := by
  obtain ⟨hv2, -⟩ := inBallAnnulus hv
  obtain ⟨hw2, -⟩ := inBallAnnulus hw
  rintro ⟨a, b, ha, hb, hab, hvw⟩
  have ha0 : 0 < a := lt_of_le_of_ne ha fun h => by
    have hb1 : b = 1 := by linarith
    rw [← h, hb1, zero_smul, one_smul, zero_add] at hvw
    rw [hvw, norm_zero] at hw2; norm_num at hw2
  have hb0 : 0 < b := lt_of_le_of_ne hb fun h => by
    have ha1 : a = 1 := by linarith
    rw [← h, ha1, zero_smul, one_smul, add_zero] at hvw
    rw [hvw, norm_zero] at hv2; norm_num at hv2
  have hvw' : v = (-(b / a)) • w := by
    have h1 := congrArg (a⁻¹ • ·) (eq_neg_iff_add_eq_zero.mpr hvw)
    rw [inv_smul_smul₀ ha0.ne', smul_neg, smul_smul, ← div_eq_inv_mul, ← neg_smul] at h1
    exact h1
  have hba : 0 < b / a := div_pos hb0 ha0
  have hnv : ‖v‖ = (b / a) * ‖w‖ := by
    rw [hvw', norm_smul, Real.norm_eq_abs, abs_of_neg (neg_neg_of_pos hba), neg_neg]
  have hd1 : dist v w = ‖v‖ + ‖w‖ := by
    rw [dist_eq_norm, hnv, hvw', show (-(b / a)) • w - w = (-(b / a + 1)) • w by module,
      norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith), neg_neg, add_mul, one_mul]
  linarith [two_h0]

theorem cf4_zero_not_between {v w : V3} (h0 : (0:V3) ∉ segment ℝ v w) :
    v ≠ 0 ∧ w ≠ 0 ∧ ∀ a b : ℝ, a < 0 → 0 < b → a • w ≠ b • v := by
  refine ⟨fun he => h0 ⟨1, 0, by norm_num, by norm_num, by norm_num, by simp [he]⟩,
    fun he => h0 ⟨0, 1, by norm_num, by norm_num, by norm_num, by simp [he]⟩,
    fun a b ha hb hab => h0 ?_⟩
  have hc : v = (a / b) • w := by
    have h1 := congrArg (b⁻¹ • ·) hab
    rw [inv_smul_smul₀ hb.ne', smul_smul, ← div_eq_inv_mul] at h1
    exact h1.symm
  have hnab : a / b < 0 := div_neg_of_neg_of_pos ha hb
  have hd : 0 < 1 - a / b := by linarith
  refine ⟨1 / (1 - a / b), -(a / b) / (1 - a / b), div_nonneg zero_le_one hd.le,
    div_nonneg (by linarith) hd.le, by rw [← add_div, ← sub_eq_add_neg, div_self hd.ne'], ?_⟩
  rw [hc, smul_smul, ← add_smul, show 1 / (1 - a / b) * (a / b) + -(a / b) / (1 - a / b) = 0 by
    field_simp [hd.ne']; ring, zero_smul]

theorem cf4_segment_inter_aff_ge_ends {v1 v2 v w n : V3}
    (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) (h12 : v1 ≠ v2)
    (h1n : inner ℝ v1 n = 0) (h2n : inner ℝ v2 n = 0)
    (hvn : inner ℝ v n = 0) (hwn : inner ℝ w n ≠ 0)
    (hcross : (segment ℝ v w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty) :
    v ∈ affGe {0} ({v1, v2} : Set V3) := by
  obtain ⟨x, ⟨a, b, -, -, hab, hx⟩, hxcone⟩ := hcross
  obtain ⟨t1, t2, -, -, hxc⟩ := (affGe_0_2_char h1 h2 h12 x).1 hxcone
  have hxin : inner ℝ x n = 0 := by
    rw [hxc, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1n, h2n]; ring
  have hbin : b * inner ℝ w n = 0 := by
    rw [← hxin, ← hx, inner_add_left, real_inner_smul_left, real_inner_smul_left, hvn, mul_zero, zero_add]
  have hb0 : b = 0 := (mul_eq_zero.1 hbin).resolve_right hwn
  have hxv : x = v := by rw [← hx, hb0, show a = 1 by linarith, zero_smul, one_smul, add_zero]
  exact hxv ▸ hxcone

theorem cf4_not_collinear_smul {v w : V3}
    (h : ¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3))) :
    v ≠ 0 ∧ w ≠ 0 ∧ ∀ c : ℝ, w ≠ c • v := by
  refine ⟨fun he => h (by
      rw [show insert (0 : V3) ({v, w} : Set V3) = {0, w} by rw [he]; ext; simp]
      exact collinear_pair ℝ 0 w),
    fun he => h (by
      rw [show insert (0 : V3) ({v, w} : Set V3) = {0, v} by rw [he]; ext; simp; tauto]
      exact collinear_pair ℝ 0 v),
    fun c hc => h (by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      exact ⟨0, v, fun x hx => by
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨c, by simp [hc]⟩⟩)⟩

theorem cf4_linearIndependent_pair {v w : V3}
    (h : ¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3))) : LinearIndependent ℝ ![v, w] := by
  obtain ⟨hv0, -, hc⟩ := cf4_not_collinear_smul h
  exact (LinearIndependent.pair_iff' hv0).2 fun a ha => hc a ha.symm

theorem cf4_repr_unique {v w x : V3} (hindep : LinearIndependent ℝ ![v, w])
    {a b a' b' : ℝ} (h1 : a • v + b • w = x) (h2 : a' • v + b' • w = x) :
    a = a' ∧ b = b' := by
  have h3 : (a - a') • v + (b - b') • w = 0 := by
    rw [show (a - a') • v + (b - b') • w = (a • v + b • w) - (a' • v + b' • w) by module,
      h1, h2, sub_self]
  have h4 := LinearIndependent.pair_iff.1 hindep (a - a') (b - b') h3
  exact ⟨sub_eq_zero.mp h4.1, sub_eq_zero.mp h4.2⟩

theorem cf4_cone_mono {a b v w : V3} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : v ≠ w)
    (hv : v ∈ affGe {0} ({a, b} : Set V3)) (hw : w ∈ affGe {0} ({a, b} : Set V3)) :
    affGe {0} ({v, w} : Set V3) ⊆ affGe {0} ({a, b} : Set V3) := by
  obtain ⟨t1, t2, ht1, ht2, hv'⟩ := (affGe_0_2_char ha hb hab v).1 hv
  obtain ⟨t3, t4, ht3, ht4, hw'⟩ := (affGe_0_2_char ha hb hab w).1 hw
  intro y hy
  obtain ⟨s1, s2, hs1, hs2, hy'⟩ := (affGe_0_2_char hv0 hw0 hvw y).1 hy
  exact (affGe_0_2_char ha hb hab y).2
    ⟨s1 * t1 + s2 * t3, s1 * t2 + s2 * t4, by positivity, by positivity, by rw [hy', hv', hw']; module⟩

theorem cf4_segment_mem_cone {v w x : V3} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    (hx : x ∈ segment ℝ v w) : x ∈ affGe {0} ({v, w} : Set V3) := by
  obtain ⟨a, b, ha, hb, -, hx'⟩ := hx
  exact (affGe_0_2_char hv hw hvw x).2 ⟨a, b, ha, hb, hx'.symm⟩

def cf4Cross (v w : V3) : V3 :=
  (WithLp.toLp 2 (crossProduct (v : Fin 3 → ℝ) (w : Fin 3 → ℝ)) : V3)

theorem cf4Cross_dot_left (v w : V3) : inner ℝ v (cf4Cross v w) = 0 := by
  rw [cf4Cross, inner_eq_dot, dot_toLp]; exact dot_self_cross _ _

theorem cf4Cross_dot_right (v w : V3) : inner ℝ w (cf4Cross v w) = 0 := by
  rw [cf4Cross, inner_eq_dot, dot_toLp]; exact dot_cross_self _ _

theorem cf4Cross_ne_zero {v w : V3}
    (h : ¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3))) : cf4Cross v w ≠ 0 := by
  have hindep : LinearIndependent ℝ ![(v : Fin 3 → ℝ), (w : Fin 3 → ℝ)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    exact LinearIndependent.pair_iff.1 (cf4_linearIndependent_pair h) s t
      (WithLp.ofLp_injective 2 (by simpa using hst))
  intro hzero
  have hcne := (crossProduct_ne_zero_iff_linearIndependent (v := (v : Fin 3 → ℝ))
    (w := (w : Fin 3 → ℝ))).mpr hindep
  exact hcne (by simpa [cf4Cross] using congrArg WithLp.ofLp hzero)

theorem cf4_plane_repr {v2 v4 n x : V3}
    (hindep : LinearIndependent ℝ ![v2, v4]) (hn : n ≠ 0)
    (h2n : inner ℝ v2 n = 0) (h4n : inner ℝ v4 n = 0)
    (hxn : inner ℝ x n = 0) : ∃ a b : ℝ, x = a • v2 + b • v4 := by
  set K := Submodule.span ℝ ({v2, v4} : Set V3)
  have hKrank : Module.finrank ℝ K = 2 := by
    have hKeq : Submodule.span ℝ (Set.range ![v2, v4]) = K := by
      congr 1; simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
    rw [← hKeq, finrank_span_eq_card hindep]
    norm_num
  have hnK : n ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h2n, h4n]; ring
  have hOrank : Module.finrank ℝ Kᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℝ) (E := V3) K
    rw [hKrank, finrank_euclideanSpace_fin] at this; omega
  have hKsp : Submodule.span ℝ {n} = Kᗮ :=
    Submodule.eq_of_le_of_finrank_le (by rw [Submodule.span_singleton_le_iff_mem]; exact hnK)
      (by rw [hOrank, finrank_span_singleton hn])
  have hxJ : x ∈ Kᗮᗮ := by
    rw [← hKsp, Submodule.mem_orthogonal]
    intro y hy; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [real_inner_smul_left, real_inner_comm x n, hxn, mul_zero]
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_pair] at hxJ
  obtain ⟨a, b, hab⟩ := hxJ
  exact ⟨a, b, hab.symm⟩

theorem cf4_norm_sq_sub (x y : V3) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y

private theorem cf4_orth_pair_norm_sq {a b : V3} (hab : inner ℝ a b = 0) (c s : ℝ) :
    ‖c • a + s • b‖ ^ 2 = c ^ 2 * ‖a‖ ^ 2 + s ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hab, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

private theorem cf4_orth_pair_norm {a b : V3} (hab : inner ℝ a b = 0) (hn : ‖b‖ = ‖a‖)
    (c s : ℝ) (hpy : s ^ 2 + c ^ 2 = 1) : ‖c • a + s • b‖ = ‖a‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
    rw [cf4_orth_pair_norm_sq hab, hn]; linear_combination ‖a‖ ^ 2 * hpy)

theorem cf4_rotation_dist_decrease {v w u : V3} (hv : v ≠ 0) (hw : w ≠ 0)
    (hcone : u ∈ affGe {0} ({v, w} : Set V3)) (hnorm : ‖u‖ = ‖v‖) :
    dist u w ≤ dist v w := by
  rcases eq_or_ne v w with rfl | hwv
  · rw [Set.pair_eq_singleton] at hcone
    obtain ⟨t, ht0, hu'⟩ := (affGe_0_1_char v u).1 hcone
    rw [hu', norm_smul, Real.norm_of_nonneg ht0] at hnorm
    have ht1 : t = 1 := mul_right_cancel₀ (norm_pos_iff.2 hv).ne' (by linarith)
    rw [hu', ht1, one_smul]
  · obtain ⟨t1, t2, ht1, ht2, hu⟩ := (affGe_0_2_char hv hw hwv u).1 hcone
    set c := inner ℝ v w
    set d := ‖w‖ ^ 2
    set e := ‖v‖ ^ 2
    have hg : inner ℝ u w = t1 * c + t2 * d := by
      rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hA : t2 ^ 2 * d + 2 * t1 * t2 * c + t1 ^ 2 * e = e := by
      have h4 : ‖u‖ ^ 2 = t1 ^ 2 * e + 2 * t1 * t2 * c + t2 ^ 2 * d := by
        rw [hu, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ht1,
          Real.norm_of_nonneg ht2, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hnorm] at h4; linarith
    have hid : inner ℝ u w ^ 2 - c ^ 2 = (1 - t1 ^ 2) * (e * d - c ^ 2) := by
      rw [hg]; linear_combination d * hA
    have hcs : 0 ≤ e * d - c ^ 2 := by
      have habs := abs_real_inner_le_norm v w
      have hsq := pow_le_pow_left₀ (abs_nonneg c) habs 2
      rw [sq_abs, mul_pow] at hsq; linarith
    have hge : c ≤ inner ℝ u w := by
      rcases le_or_gt t1 1 with hle1 | hgt1
      · have hgd : 0 ≤ inner ℝ u w ^ 2 - c ^ 2 := by
          rw [hid]; exact mul_nonneg (by nlinarith) hcs
        rcases le_or_gt c 0 with hc0 | hc0
        · nlinarith [hg, sq_nonneg ‖w‖]
        · exact (sq_le_sq₀ hc0.le (by nlinarith [hg, sq_nonneg ‖w‖])).mp (by linarith)
      · have hgd2 : inner ℝ u w ^ 2 - c ^ 2 ≤ 0 := by
          rw [hid]; exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hcs
        rcases le_or_gt c 0 with hc0 | hc0
        · by_contra hcon; nlinarith
        · nlinarith [hg, sq_nonneg ‖w‖]
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, hnorm]
    linarith

private theorem cf4_aff_ge_eq_smul {v w : V3} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    {c : ℝ} (hvcw : v ≠ c • w) (hc : 0 < c) :
    affGe {0} ({v, c • w} : Set V3) = affGe {0} ({v, w} : Set V3) := by
  ext y
  rw [affGe_0_2_char hv hw hvw y, affGe_0_2_char hv (smul_ne_zero hc.ne' hw) hvcw y]
  exact ⟨fun ⟨t1, t2, ht1, ht2, h⟩ => ⟨t1, t2 * c, ht1, mul_nonneg ht2 hc.le, by rw [h, smul_smul]⟩,
    fun ⟨t1, t2, ht1, ht2, h⟩ => ⟨t1, t2 / c, ht1, div_nonneg ht2 hc.le, by rw [h, smul_smul]; field_simp⟩⟩

theorem cf4_rotation_lemma {v u : V3}
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v, u} : Set V3))) (hnorm : ‖v‖ = ‖u‖) :
    ∃ f : ℝ → V3, f 0 = v ∧ f 1 = u ∧ (∀ t, ‖f t‖ = ‖v‖) ∧
      (∀ t ∈ Set.Icc 0 1, f t ∈ affGe {0} ({v, u} : Set V3)) ∧ Continuous f := by
  obtain ⟨hv0, hu0, hnc⟩ := cf4_not_collinear_smul hcol
  have hvu : v ≠ u := fun he => hnc 1 (by rw [he, one_smul])
  set φ : ℝ := InnerProductGeometry.angle v u
  have hφ0 : 0 ≤ φ := InnerProductGeometry.angle_nonneg v u
  have hφpi : φ ≤ Real.pi := InnerProductGeometry.angle_le_pi v u
  have hφpos : 0 < φ := lt_of_le_of_ne hφ0 fun h =>
    hnc _ ((InnerProductGeometry.angle_eq_zero_iff.mp h.symm).2.choose_spec.2)
  have hφlt : φ < Real.pi := lt_of_le_of_ne hφpi fun h =>
    hnc _ ((InnerProductGeometry.angle_eq_pi_iff.mp h).2.choose_spec.2)
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφpos hφlt
  have hinn : inner ℝ v u = Real.cos φ * ‖v‖ ^ 2 := by
    have hcos : Real.cos φ = inner ℝ v u / (‖v‖ * ‖u‖) := InnerProductGeometry.cos_angle v u
    rw [hcos, ← hnorm]; field_simp [norm_ne_zero_iff.mpr hv0]
  set e : V3 := (Real.sin φ)⁻¹ • (u - Real.cos φ • v)
  have hev : inner ℝ v e = 0 := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hinn,
      real_inner_self_eq_norm_sq]; ring
  have hen : ‖e‖ = ‖v‖ := by
    have h2 : ‖u - Real.cos φ • v‖ ^ 2 = (Real.sin φ * ‖v‖) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm v u, hinn, ← hnorm]
      linear_combination -‖v‖ ^ 2 * Real.sin_sq φ
    have h3 : ‖u - Real.cos φ • v‖ = Real.sin φ * ‖v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hsin.le (norm_nonneg _))).1 h2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsin.le), h3, inv_mul_cancel_left₀ hsin.ne']
  have hsfe : Real.sin φ • e = u - Real.cos φ • v := smul_inv_smul₀ hsin.ne' _
  refine ⟨fun t => Real.cos (φ * t) • v + Real.sin (φ * t) • e, by simp,
    by simp [hsfe], fun t => cf4_orth_pair_norm hev hen _ _ (Real.sin_sq_add_cos_sq _),
    fun t ht => ?_, by fun_prop⟩
  have hsinφt : 0 ≤ Real.sin (φ * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hφ0 ht.1) (by nlinarith [ht.2])
  have hsin2 : 0 ≤ Real.sin (φ - φ * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.2]) (by nlinarith [ht.1])
  refine (affGe_0_2_char hv0 hu0 hvu _).2
    ⟨(Real.sin φ)⁻¹ * Real.sin (φ - φ * t), (Real.sin φ)⁻¹ * Real.sin (φ * t),
      mul_nonneg (inv_nonneg.2 hsin.le) hsin2, mul_nonneg (inv_nonneg.2 hsin.le) hsinφt, ?_⟩
  dsimp only
  have hsplit : Real.sin (φ * t) • e = ((Real.sin φ)⁻¹ * Real.sin (φ * t)) • (u - Real.cos φ • v) := by
    simp only [e, smul_smul, mul_comm]
  rw [hsplit, smul_sub, smul_smul, Real.sin_sub, mul_sub, inv_mul_cancel_left₀ hsin.ne']
  module

theorem cf4_collinear_smul {a b : V3} (ha : a ≠ 0)
    (h : Collinear ℝ (insert (0:V3) ({a, b} : Set V3))) : ∃ c : ℝ, b = c • a := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, z, hall⟩ := h
  obtain ⟨r₀, hr₀⟩ := hall 0 (by simp)
  obtain ⟨r₁, hr₁⟩ := hall a (by simp)
  obtain ⟨r₂, hr₂⟩ := hall b (by simp)
  simp only [vadd_eq_add] at hr₀ hr₁ hr₂
  have h4 : p₀ = -(r₀ • z) := eq_neg_of_add_eq_zero_right hr₀.symm
  have hna : a = (r₁ - r₀) • z := by rw [hr₁, h4]; module
  have hz0 : r₁ - r₀ ≠ 0 := fun he => ha (by rw [hna, he, zero_smul])
  refine ⟨(r₂ - r₀) / (r₁ - r₀), ?_⟩
  rw [hr₂, h4, hna, smul_smul, div_mul_cancel₀ _ hz0]; module

private theorem cf4_not_collinear_mk {a b : V3} (ha : a ≠ 0)
    (hc : ∀ c : ℝ, b ≠ c • a) : ¬ Collinear ℝ (insert (0:V3) ({a, b} : Set V3)) :=
  fun h => let ⟨c, hbc⟩ := cf4_collinear_smul ha h; hc c hbc

theorem cf4_rotation_family_special {v w n : V3} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvn : inner ℝ v n = 0) (hwn : inner ℝ w n = 0) :
    ∃ f : ℝ → V3, Continuous f ∧ f 0 = v ∧ f 1 = (‖v‖ / ‖w‖) • w ∧
      (∀ t, ‖f t‖ = ‖v‖ ∧ inner ℝ (f t) n = 0) ∧
      (∀ t ∈ Set.Icc 0 1, dist (f t) w ≤ dist v w) ∧
      (¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3)) →
        ∀ t ∈ Set.Icc 0 1, f t ∈ affGe {0} ({v, w} : Set V3)) := by
  by_cases hcol : Collinear ℝ (insert (0:V3) ({v, w} : Set V3))
  · obtain ⟨c, hwc⟩ := cf4_collinear_smul hv hcol
    have hc0 : c ≠ 0 := fun h => hw (by simp [hwc, h])
    rcases lt_or_gt_of_ne hc0 with hc | hc
    · obtain ⟨p, hpcol, hpinn⟩ : ∃ p : V3,
          ¬ Collinear ℝ (insert (0:V3) ({v, p} : Set V3)) ∧ inner ℝ n (cf4Cross v p) = 0 := by
        by_cases hn0 : n = 0
        · have hsp : Submodule.span ℝ ({v} : Set V3) ≠ ⊤ := fun htop => by
            have := finrank_span_singleton (K := ℝ) hv
            rw [htop, finrank_top, finrank_euclideanSpace_fin] at this; norm_num at this
          obtain ⟨x, hx⟩ := SetLike.exists_notMem_of_ne_top _ hsp
          exact ⟨x, cf4_not_collinear_mk hv fun k hk => hx (Submodule.mem_span_singleton.2 ⟨k, hk.symm⟩),
            by simp [hn0]⟩
        · refine ⟨n, cf4_not_collinear_mk hv fun k hk => ?_, cf4Cross_dot_right v n⟩
          rw [hk, real_inner_smul_right, real_inner_self_eq_norm_sq] at hvn
          have hk0 : k = 0 := (mul_eq_zero.1 hvn).resolve_right (pow_pos (norm_pos_iff.2 hv) 2).ne'
          exact hn0 (by simp [hk, hk0])
      have hcz : cf4Cross v p ≠ 0 := cf4Cross_ne_zero hpcol
      set e : V3 := (‖v‖ / ‖cf4Cross v p‖) • cf4Cross v p
      have hev : inner ℝ v e = 0 := by rw [real_inner_smul_right, cf4Cross_dot_left, mul_zero]
      have hen : ‖e‖ = ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hcz)]
      have heinn : inner ℝ e n = 0 := by
        rw [real_inner_smul_left, real_inner_comm n (cf4Cross v p), hpinn, mul_zero]
      refine ⟨fun t => Real.cos (Real.pi * t) • v + Real.sin (Real.pi * t) • e,
        by fun_prop, by simp, ?_, ?_, ?_, fun hfalse => (hfalse hcol).elim⟩
      · dsimp only
        have hwn2 : ‖w‖ = -c * ‖v‖ := by rw [hwc, norm_smul, Real.norm_eq_abs, abs_of_neg hc]
        rw [mul_one, Real.cos_pi, Real.sin_pi, zero_smul, add_zero, hwn2, hwc, smul_smul]
        congr 1; field_simp [norm_ne_zero_iff.2 hv, hc.ne]
      · intro t
        refine ⟨cf4_orth_pair_norm hev hen _ _ (Real.sin_sq_add_cos_sq _), ?_⟩
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hvn, heinn]; ring
      · intro t _
        refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
        have hfw : Real.cos (Real.pi * t) • v + Real.sin (Real.pi * t) • e - w =
            (Real.cos (Real.pi * t) - c) • v + Real.sin (Real.pi * t) • e := by rw [hwc]; module
        rw [dist_eq_norm, dist_eq_norm, hfw, cf4_orth_pair_norm_sq hev, hen,
          hwc, show v - c • v = (1 - c) • v by module, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
        have hineq : (Real.cos (Real.pi * t) - c) ^ 2 + Real.sin (Real.pi * t) ^ 2 ≤ (1 - c) ^ 2 := by
          nlinarith [Real.cos_le_one (Real.pi * t), Real.sin_sq_add_cos_sq (Real.pi * t)]
        nlinarith [sq_nonneg ‖v‖]
    · have hwn2 : ‖w‖ = c * ‖v‖ := by rw [hwc, norm_smul, Real.norm_of_nonneg hc.le]
      refine ⟨fun _ => v, continuous_const, rfl, ?_, fun _ => ⟨rfl, hvn⟩, fun _ _ => le_rfl,
        fun hfalse => (hfalse hcol).elim⟩
      rw [hwn2, hwc, smul_smul, show ‖v‖ / (c * ‖v‖) * c = 1 by field_simp [norm_ne_zero_iff.2 hv, hc.ne], one_smul]
  · obtain ⟨-, -, hnc⟩ := cf4_not_collinear_smul hcol
    have hcpos : 0 < ‖v‖ / ‖w‖ := div_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hw)
    have hvw : v ≠ w := fun he => hnc 1 (by rw [he, one_smul])
    have hncu : ¬ Collinear ℝ (insert (0:V3) ({v, (‖v‖ / ‖w‖) • w} : Set V3)) :=
      cf4_not_collinear_mk hv fun k hk => hnc (k / (‖v‖ / ‖w‖)) <| by
        have h2 := congrArg ((‖v‖ / ‖w‖)⁻¹ • ·) hk
        rw [inv_smul_smul₀ hcpos.ne', smul_smul, ← div_eq_inv_mul] at h2; exact h2
    have hnormu : ‖v‖ = ‖(‖v‖ / ‖w‖) • w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hcpos.le, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]
    obtain ⟨f, hf0, hf1, hfnorm, hfcone, hfcont⟩ := cf4_rotation_lemma hncu hnormu
    have hconeeq : affGe {0} ({v, (‖v‖ / ‖w‖) • w} : Set V3) = affGe {0} ({v, w} : Set V3) :=
      cf4_aff_ge_eq_smul hv hw hvw (fun he => hnc (‖v‖ / ‖w‖)⁻¹ (by
        have h2 := congrArg ((‖v‖ / ‖w‖)⁻¹ • ·) he; rw [inv_smul_smul₀ hcpos.ne'] at h2; exact h2.symm)) hcpos
    refine ⟨fun t => f (min (max t 0) 1), hfcont.comp (by fun_prop), by simpa using hf0,
      by simpa using hf1, ?_, ?_, ?_⟩
    · intro t
      dsimp only
      have hcl01 : min (max t 0) (1 : ℝ) ∈ Set.Icc 0 1 := ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
      obtain ⟨a, b, -, -, hfab⟩ := (affGe_0_2_char hv hw hvw _).1 (hconeeq ▸ hfcone _ hcl01)
      exact ⟨hfnorm _, by rw [hfab, inner_add_left, real_inner_smul_left, real_inner_smul_left, hvn, hwn]; ring⟩
    · intro t ht
      dsimp only
      rw [max_eq_left ht.1, min_eq_left ht.2]
      exact cf4_rotation_dist_decrease hv hw (hconeeq ▸ hfcone t ht) (hfnorm t)
    · intro _ t ht
      dsimp only
      rw [max_eq_left ht.1, min_eq_left ht.2]
      exact hconeeq ▸ hfcone t ht

theorem cf4_rotation_about_axis {d v w : V3} (hd : d ≠ 0)
    (hvw : v - (inner ℝ v d / ‖d‖ ^ 2) • d ≠ 0)
    (hww : w - (inner ℝ w d / ‖d‖ ^ 2) • d ≠ 0) :
    ∃ f : ℝ → V3, ∃ a b : ℝ, 0 < a ∧ Continuous f ∧ f 0 = v ∧
      f 1 = a • w + b • d ∧
      (∀ t c : ℝ, dist (f t) (c • d) = dist v (c • d)) ∧
      (∀ t ∈ Set.Icc 0 1, dist (f t) w ≤ dist v w) := by
  have hd2 : ‖d‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.2 hd) 2).ne'
  set lam := inner ℝ v d / ‖d‖ ^ 2
  set mu := inner ℝ w d / ‖d‖ ^ 2
  set pv : V3 := v - lam • d
  set pw : V3 := w - mu • d
  have hpvadd : pv + lam • d = v := sub_add_cancel v _
  have hpwadd : pw + mu • d = w := sub_add_cancel w _
  have hpvd : inner ℝ pv d = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hd2, sub_self]
  have hpwd : inner ℝ pw d = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hd2, sub_self]
  obtain ⟨g, hgcont, hg0, hg1, hgprop, hgdist, -⟩ :=
    cf4_rotation_family_special hvw hww hpvd hpwd
  have hpyth : ∀ {u : V3} (k : ℝ), inner ℝ u d = 0 → ‖u + k • d‖ ^ 2 = ‖u‖ ^ 2 + k ^ 2 * ‖d‖ ^ 2 :=
    fun k hu => by simpa using cf4_orth_pair_norm_sq hu 1 k
  refine ⟨fun t => g t + lam • d, ‖pv‖ / ‖pw‖, lam - (‖pv‖ / ‖pw‖) * mu,
    div_pos (norm_pos_iff.2 hvw) (norm_pos_iff.2 hww), by fun_prop,
    by dsimp only; rw [hg0, hpvadd], ?_, ?_, ?_⟩
  · dsimp only; rw [hg1, ← hpwadd]; module
  · intro t c
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [dist_eq_norm, dist_eq_norm, show g t + lam • d - c • d = g t + (lam - c) • d by module,
      show v - c • d = pv + (lam - c) • d by rw [← hpvadd]; module,
      hpyth _ (hgprop t).2, hpyth _ hpvd, (hgprop t).1]
  · intro t ht
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_eq_norm, dist_eq_norm,
      show g t + lam • d - w = (g t - pw) + (lam - mu) • d by rw [← hpwadd]; module,
      show v - w = (pv - pw) + (lam - mu) • d by rw [← hpvadd, ← hpwadd]; module,
      hpyth _ (by rw [inner_sub_left, (hgprop t).2, hpwd, sub_self]),
      hpyth _ (by rw [inner_sub_left, hpvd, hpwd, sub_self])]
    have hle : ‖g t - pw‖ ^ 2 ≤ ‖pv - pw‖ ^ 2 := by
      have := hgdist t ht; rw [dist_eq_norm, dist_eq_norm] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    linarith

end Kepler.Text.ContraFanDeep
