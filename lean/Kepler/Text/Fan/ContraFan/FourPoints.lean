module

public import Kepler.Text.Fan.ContraFan.ContinuousCross
public import Kepler.Nli.Kernels.TextBridges.IneqClosureDefs

/-!
# Kepler.Text.Fan.ContraFan.FourPoints

Four-point rotation chains, `etaY` box bound, circumcenter identity, and the
terminal contradiction proving `cf4_LEMMA_4_POINTS_FINAL`.

HOL provenance: `tame/CKQOWSA_4.hl:2870-4096`, `tame/Inequalities.hl:356-372`.
-/

@[expose] public section

open Kepler.Geom Kepler.Text Kepler.Text.ContraFan Set Metric Classical

namespace Kepler.Text.ContraFanDeep

/-! ## Helpers & Rotation Chain I -/

private theorem cf4_ballAnnulus_mk {z : V3} (h1 : ‖z‖ ≤ 2 * h0) (h2 : 2 ≤ ‖z‖) :
    z ∈ ballAnnulus := by
  simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right]
  exact ⟨h1, not_lt.2 h2⟩

private theorem cf4_dot_of_dist2 {v w : V3} (hv : ‖v‖ = 2) (hd : dist v w = 2) :
    inner ℝ v w = ‖w‖ ^ 2 / 2 := by
  have h2 : dist v w ^ 2 = ‖v - w‖ ^ 2 := by rw [dist_eq_norm]
  rw [hd, norm_sub_sq_real, hv] at h2; linarith

private theorem cf4_same_sign_no_cross {a b v2 v4 n : V3}
    (hv20 : v2 ≠ 0) (hv40 : v4 ≠ 0) (hv24 : v2 ≠ v4)
    (h2n : inner ℝ v2 n = 0) (h4n : inner ℝ v4 n = 0)
    (hcross : (segment ℝ a b ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty)
    (hsame : (inner ℝ a n < 0 ∧ inner ℝ b n < 0) ∨ (0 < inner ℝ a n ∧ 0 < inner ℝ b n)) :
    False := by
  obtain ⟨x, ⟨u, u', hu, hu', huu, hxueq⟩, hxcone⟩ := hcross
  obtain ⟨t1, t2, -, -, hxceq⟩ := (affGe_0_2_char hv20 hv40 hv24 x).1 hxcone
  have kcone : inner ℝ x n = 0 := by
    rw [hxceq, inner_add_left, real_inner_smul_left, real_inner_smul_left, h2n, h4n]; ring
  have kseg : inner ℝ x n = u * inner ℝ a n + u' * inner ℝ b n := by
    rw [← hxueq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rcases hu.eq_or_lt with rfl | hup <;> nlinarith)

private theorem cf4_l3pf_elim {p v2 v3 v4 : V3}
    (hbp : p ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus) (hd24l : dist v2 v4 ≤ 2 * h0) (hdp3 : dist p v3 ≤ 2 * h0)
    (hdp2 : 2 ≤ dist p v2) (hdp4 : 2 ≤ dist p v4) (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hdisj : p ∈ affGe {0} ({v2, v4} : Set V3) ∨ v2 ∈ affGe {0} ({p, v3} : Set V3) ∨
      v4 ∈ affGe {0} ({p, v3} : Set V3)) : False := by
  rcases hdisj with hd1 | hd2 | hd3
  · exact LEMMA_3_POINTS_FINAL hd1 hb2 hb4 hbp hd24l (by rwa [dist_comm]) (by rwa [dist_comm])
  · exact LEMMA_3_POINTS_FINAL hd2 hbp hb3 hb2 hdp3 hdp2 (by rwa [dist_comm])
  · exact LEMMA_3_POINTS_FINAL hd3 hbp hb3 hb4 hdp3 hdp4 hd34

private theorem cf4_separation_plane_4_points {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd24 : 2 ≤ dist v2 v4) (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hcross : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty) :
    ∃ n : V3, n ≠ 0 ∧ inner ℝ v2 n = 0 ∧ inner ℝ v4 n = 0 ∧
      inner ℝ v1 n < 0 ∧ 0 < inner ℝ v3 n := by
  have hcol : ¬ Collinear ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
    estd_non_collinear_lemma hb2 hb4 hd24 hd24l
  obtain ⟨hv20, hv40, hv24ne⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hv24ne 1 (by rw [he, one_smul])
  have hnb : (0:V3) ∉ segment ℝ v1 v3 := cf4_not_between_estd hb1 hb3 hd13l
  obtain ⟨n, hn0, h2n, h4n, h1n0⟩ :
      ∃ n : V3, n ≠ 0 ∧ inner ℝ v2 n = 0 ∧ inner ℝ v4 n = 0 ∧ inner ℝ v1 n ≤ 0 := by
    rcases le_or_gt (inner ℝ v1 (cf4Cross v2 v4)) 0 with hle | hgt
    · exact ⟨cf4Cross v2 v4, cf4Cross_ne_zero hcol, cf4Cross_dot_left v2 v4,
        cf4Cross_dot_right v2 v4, hle⟩
    · exact ⟨-cf4Cross v2 v4, neg_ne_zero.2 (cf4Cross_ne_zero hcol),
        by simp [cf4Cross_dot_left], by simp [cf4Cross_dot_right],
        by rw [inner_neg_right]; linarith⟩
  have hv1nc : v1 ∉ affGe {0} ({v2, v4} : Set V3) := fun hm =>
    LEMMA_3_POINTS_FINAL hm hb2 hb4 hb1 hd24l (by rwa [dist_comm]) (by rwa [dist_comm])
  have hv3nc : v3 ∉ affGe {0} ({v2, v4} : Set V3) := fun hm =>
    LEMMA_3_POINTS_FINAL hm hb2 hb4 hb3 hd24l hd23 (by rwa [dist_comm])
  rcases eq_or_ne (inner ℝ v1 n) 0 with hz | hv1nne
  · exfalso
    have hindep := cf4_linearIndependent_pair hcol
    have hv1s := cf4_mem_affSpan3_of_inner_eq hindep hn0 h2n h4n hz
    rcases eq_or_ne (inner ℝ v3 n) 0 with hz3 | hne3
    · exact cf4_l3pf_elim hb1 hb2 hb3 hb4 hd24l hd13l hd12 hd14 hd23 hd34
        (cf4_segment_intersects_aff_ge hcol hnb hv1s
          (cf4_mem_affSpan3_of_inner_eq hindep hn0 h2n h4n hz3) hcross)
    · exact hv1nc (cf4_segment_inter_aff_ge_ends hv20 hv40 hv24 h2n h4n hz hne3 hcross)
  have hv1nlt : inner ℝ v1 n < 0 := lt_of_le_of_ne h1n0 hv1nne
  refine ⟨n, hn0, h2n, h4n, hv1nlt, ?_⟩
  rcases lt_trichotomy (inner ℝ v3 n) 0 with h3l | h3e | h3g
  · exact (cf4_same_sign_no_cross hv20 hv40 hv24 h2n h4n hcross (Or.inl ⟨hv1nlt, h3l⟩)).elim
  · exact (hv3nc (cf4_segment_inter_aff_ge_ends hv20 hv40 hv24 h2n h4n h3e hv1nne
      (by rwa [segment_symm]))).elim
  · exact h3g

private theorem cf4_rotation_1 {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4) (hd24 : 2 ≤ dist v2 v4)
    (hcross : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty) :
    ∃ v1' : V3, v1' ∈ ballAnnulus ∧ ‖v1'‖ = ‖v1‖ ∧ dist v1' v3 ≤ 2 * h0 ∧
      dist v1' v2 = dist v1 v2 ∧ dist v1' v4 = 2 ∧
      (segment ℝ v1' v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty := by
  have hcol := estd_non_collinear_lemma hb2 hb4 hd24 hd24l
  obtain ⟨hv20, hv40, hv24ne⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hv24ne 1 (by rw [he, one_smul])
  obtain ⟨n, -, h2n, h4n, h1n, h3n⟩ :=
    cf4_separation_plane_4_points hb1 hb2 hb3 hb4 hd13l hd24l hd24 hd12 hd14 hd23 hd34 hcross
  have hne_proj : ∀ {y : V3}, inner ℝ y n ≠ 0 → y - (inner ℝ y v2 / ‖v2‖ ^ 2) • v2 ≠ 0 := by
    intro y hyn hz
    have h0 : inner ℝ (y - (inner ℝ y v2 / ‖v2‖ ^ 2) • v2) n = 0 := by rw [hz, inner_zero_left]
    rw [inner_sub_left, real_inner_smul_left, h2n, mul_zero, sub_zero] at h0; exact hyn h0
  obtain ⟨f, a, b, hap, hfcont, hf0, hf1, hfdist, hfdec⟩ :=
    cf4_rotation_about_axis hv20 (hne_proj h1n.ne) (hne_proj h3n.ne')
  have hnormft : ∀ t, ‖f t‖ = ‖v1‖ := fun t => by
    simpa [dist_zero_right] using hfdist t 0
  have hdist2 : ∀ t, dist (f t) v2 = dist v1 v2 := fun t => by
    simpa [one_smul] using hfdist t 1
  have hba : ∀ t, f t ∈ ballAnnulus := fun t =>
    cf4_ballAnnulus_mk (by rw [hnormft]; exact (inBallAnnulus hb1).2)
      (by rw [hnormft]; exact (inBallAnnulus hb1).1)
  have hfub : ∀ t ∈ Icc 0 1, dist (f t) v3 ≤ 2 * h0 := fun t ht => (hfdec t ht).trans hd13l
  rcases cf4_continuous_lemma_aff_ge f 1 zero_le_one hfcont.continuousOn (by rwa [hf0])
      (fun t ht => cf4_not_between_estd (hba t) hb3 (hfub t ht)) hcol with
    hall | ⟨x, hx0, hx1, hallx, hdisj⟩
  · have kf1 : 0 < inner ℝ (f 1) n := by
      rw [hf1, inner_add_left, real_inner_smul_left, real_inner_smul_left, h2n, mul_zero, add_zero]
      exact mul_pos hap h3n
    exact (cf4_same_sign_no_cross hv20 hv40 hv24 h2n h4n (hall 1 ⟨zero_le_one, le_rfl⟩)
      (Or.inr ⟨kf1, h3n⟩)).elim
  · have hfx2 : dist (f x) v4 < 2 := by
      by_contra hge
      exact cf4_l3pf_elim (hba x) hb2 hb3 hb4 hd24l (hfub x ⟨hx0, hx1⟩)
        (by rw [hdist2]; exact hd12) (not_lt.1 hge) hd23 hd34 hdisj
    obtain ⟨s, hs0, hsx, hsd, -⟩ :=
      cf4_ivt_first_dec (fun t => dist (f t) v4) 2 x hx0 (hfcont.dist continuous_const).continuousOn
        (show 2 ≤ dist (f 0) v4 by rwa [hf0]) hfx2.le
    exact ⟨f s, hba s, hnormft s, hfub s ⟨hs0, hsx.trans hx1⟩, hdist2 s, hsd, hallx s ⟨hs0, hsx⟩⟩

private theorem cf4_rotation_1_full {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4) (hd24 : 2 ≤ dist v2 v4)
    (hcross : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty) :
    ∃ v1' v3' : V3, v1' ∈ ballAnnulus ∧ v3' ∈ ballAnnulus ∧
      ‖v1'‖ = ‖v1‖ ∧ ‖v3'‖ = ‖v3‖ ∧ dist v1' v3' ≤ 2 * h0 ∧
      dist v1' v2 = 2 ∧ dist v1' v4 = 2 ∧ dist v2 v3' = 2 ∧ dist v3' v4 = 2 ∧
      (segment ℝ v1' v3' ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty := by
  obtain ⟨w1, hw1b, hw1n, hw1d13, hw1d2, hw1d4, hw1cr⟩ :=
    cf4_rotation_1 hb1 hb2 hb3 hb4 hd13l hd24l hd12 hd14 hd23 hd34 hd24 hcross
  obtain ⟨w2, hw2b, hw2n, hw2d13, hw2d4, hw2d2, hw2cr⟩ :=
    cf4_rotation_1 hw1b hb4 hb3 hb2 hw1d13 (by rwa [dist_comm]) (by linarith) (by linarith)
      (by rwa [dist_comm]) (by rwa [dist_comm]) (by rwa [dist_comm]) (by rwa [Set.pair_comm])
  obtain ⟨w3, hw3b, hw3n, hw3d13, hw3d2, hw3d4, hw3cr⟩ :=
    cf4_rotation_1 hb3 hb2 hw2b hb4 (by rwa [dist_comm]) hd24l (by rwa [dist_comm]) hd34
      (by rw [dist_comm]; linarith) (by linarith) hd24 (by rwa [segment_symm, Set.pair_comm])
  obtain ⟨w4, hw4b, hw4n, hw4d13, hw4d4, hw4d2, hw4cr⟩ :=
    cf4_rotation_1 hw3b hb4 hw2b hb2 hw3d13 (by rwa [dist_comm]) (by linarith)
      (by rw [hw3d2, dist_comm]; exact hd23) (by rw [dist_comm]; linarith) (by linarith)
      (by rwa [dist_comm]) (by rwa [Set.pair_comm])
  exact ⟨w2, w4, hw2b, hw4b, hw2n.trans hw1n, hw4n.trans hw3n, by rwa [dist_comm],
    hw2d2, by linarith, by rw [dist_comm]; exact hw4d2, by linarith,
    by rwa [segment_symm, Set.pair_comm]⟩

/-! ## Projection, `segment_inter_conv`, and Rotation Chain II -/

private noncomputable def cf4Proj (d y : V3) : V3 := y - (inner ℝ y d / ‖d‖ ^ 2) • d

private theorem cf4Proj_orth {d y : V3} : inner ℝ (cf4Proj d y) d = 0 := by
  rcases eq_or_ne d 0 with rfl | hne
  · simp [cf4Proj]
  · have : (0:ℝ) < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.2 hne) 2
    rw [cf4Proj, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp; ring

private theorem cf4Proj_self {d : V3} (hd : d ≠ 0) : cf4Proj d d = 0 := by
  have : (0:ℝ) < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.2 hd) 2
  rw [cf4Proj, real_inner_self_eq_norm_sq, div_self this.ne', one_smul, sub_self]

private theorem cf4Proj_add {d y z : V3} : cf4Proj d (y + z) = cf4Proj d y + cf4Proj d z := by
  rw [cf4Proj, cf4Proj, cf4Proj, inner_add_left]; module

private theorem cf4Proj_smul {d y : V3} (c : ℝ) : cf4Proj d (c • y) = c • cf4Proj d y := by
  rw [cf4Proj, cf4Proj, real_inner_smul_left]; module

private theorem cf4Proj_dot_n {d n y : V3} (h : inner ℝ d n = 0) :
    inner ℝ (cf4Proj d y) n = inner ℝ y n := by
  rw [cf4Proj, inner_sub_left, real_inner_smul_left, h, mul_zero, sub_zero]

private theorem cf4_pyth_axis {d y : V3} (a : ℝ) (hyd : inner ℝ y d = 0) :
    ‖y + a • d‖ ^ 2 = ‖y‖ ^ 2 + a ^ 2 * ‖d‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, hyd, mul_zero, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]; ring

private theorem cf4_projection_dist_le {d x v w : V3} (hxd : inner ℝ x d = 0)
    (hle : dist x (cf4Proj d w) ≤ dist (cf4Proj d v) (cf4Proj d w)) :
    dist (x + (inner ℝ v d / ‖d‖ ^ 2) • d) w ≤ dist v w := by
  set lam := inner ℝ v d / ‖d‖ ^ 2
  set mu := inner ℝ w d / ‖d‖ ^ 2
  have hqv : cf4Proj d v + lam • d = v := by simp only [cf4Proj, lam]; module
  have hqw : cf4Proj d w + mu • d = w := by simp only [cf4Proj, mu]; module
  have h1 : x + lam • d - w = (x - cf4Proj d w) + (lam - mu) • d := by
    nth_rw 1 [← hqw]; module
  have h2 : v - w = (cf4Proj d v - cf4Proj d w) + (lam - mu) • d := by
    nth_rw 1 [← hqv, ← hqw]; module
  have ho1 : inner ℝ (x - cf4Proj d w) d = 0 := by rw [inner_sub_left, hxd, cf4Proj_orth, sub_self]
  have ho2 : inner ℝ (cf4Proj d v - cf4Proj d w) d = 0 := by
    rw [inner_sub_left, cf4Proj_orth, cf4Proj_orth, sub_self]
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_eq_norm, dist_eq_norm, h1, h2, cf4_pyth_axis _ ho1, cf4_pyth_axis _ ho2]
  have hsq : ‖x - cf4Proj d w‖ ^ 2 ≤ ‖cf4Proj d v - cf4Proj d w‖ ^ 2 := by
    simpa [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg hle 2
  linarith

private theorem cf4_mem_convexHull3 {v2 v4 z : V3} (hv2 : v2 ≠ 0) (hv4 : v4 ≠ 0) (h24 : v2 ≠ v4)
    (hz : z ∈ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3))) :
    ∃ t2 t4 : ℝ, 0 ≤ t2 ∧ 0 ≤ t4 ∧ t2 + t4 ≤ 1 ∧ z = t2 • v2 + t4 • v4 := by
  rw [show (insert (0:V3) ({v2, v4} : Set V3)) = (({0, v2, v4} : Finset V3) : Set V3) by
    ext; simp, Finset.mem_convexHull'] at hz
  obtain ⟨w, hw0, hw1, hwx⟩ := hz
  rw [fin_sum_three (g := w) hv2.symm hv4.symm h24] at hw1
  rw [fin_sum_three (g := fun y => w y • y) hv2.symm hv4.symm h24, smul_zero, zero_add] at hwx
  exact ⟨w v2, w v4, hw0 v2 (by simp), hw0 v4 (by simp),
    by linarith [hw0 0 (by simp)], hwx.symm⟩

private theorem cf4_collinear_mk_smul {a b : V3} (c : ℝ) (h : b = c • a) :
    Collinear ℝ (insert (0:V3) ({a, b} : Set V3)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, a, fun z hz => ?_⟩
  rcases hz with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨c, by simp [h]⟩

private theorem cf4_proj_decomp {v1 v2 v3 v4 x : V3} {u u' t2 t4 : ℝ}
    (hd : v4 - v2 ≠ 0) (huu : u + u' = 1) (hxueq : u • v1 + u' • v3 = x)
    (hxeq : x = t2 • v2 + t4 • v4) :
    u • cf4Proj (v4 - v2) (v1 - v2) + u' • cf4Proj (v4 - v2) (v3 - v2) =
      (1 - t2 - t4) • cf4Proj (v4 - v2) (-v2) := by
  have iA : u • (v1 - v2) + u' • (v3 - v2) = t4 • (v4 - v2) + (1 - t2 - t4) • (-v2) := by
    have : u • (v1 - v2) + u' • (v3 - v2) = (u • v1 + u' • v3) - (u + u') • v2 := by module
    rw [this, huu, hxueq, hxeq]; module
  have h := congrArg (cf4Proj (v4 - v2)) iA
  simpa only [cf4Proj_add, cf4Proj_smul, cf4Proj_self hd, smul_zero, zero_add] using h

private theorem cf4_rotation_2_family {d qv qw pu : V3}
    (hqv : qv ≠ 0) (hqw : qw ≠ 0) (hpu : pu ≠ 0)
    (hqvd : inner ℝ qv d = 0) (hpud : inner ℝ pu d = 0)
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({qv, pu} : Set V3)))
    (hcr : ∃ σ τ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ τ ∧ (1 - σ) • qv + σ • qw = τ • pu) :
    ∃ g : ℝ → V3, Continuous g ∧ g 0 = qv ∧ g 1 = (‖qv‖ / ‖pu‖) • pu ∧
      (∀ t, ‖g t‖ = ‖qv‖ ∧ inner ℝ (g t) d = 0) ∧
      (∀ t ∈ Icc 0 1, dist (g t) pu ≤ dist qv pu) ∧
      (∀ t ∈ Icc 0 1, dist (g t) qw ≤ dist qv qw) ∧
      (∀ t ∈ Icc 0 1, (segment ℝ (g t) qw ∩ affGe {0} ({pu} : Set V3)).Nonempty) := by
  obtain ⟨g, hgcont, hg0, hg1, hgprop, hgdist, hgcone⟩ :=
    cf4_rotation_family_special hqv hpu hqvd hpud
  obtain ⟨σ, τ, hσ0, hσ1, hτ0, hcr⟩ := hcr
  have hqvp : qv ≠ pu := fun he => hcol (he ▸ cf4_collinear_mk_smul 1 (one_smul ℝ _).symm)
  have hcrossray : (segment ℝ qv qw ∩ affGe {0} ({pu} : Set V3)).Nonempty :=
    ⟨(1 - σ) • qv + σ • qw, ⟨1 - σ, σ, by linarith, hσ0, by ring, rfl⟩,
      (affGe_0_1_char pu _).2 ⟨τ, hτ0, hcr⟩⟩
  refine ⟨g, hgcont, hg0, hg1, hgprop, hgdist, fun t ht => ?_,
    fun t ht => cf4_aff_ge_inter_segments hcol (hgcone hcol t ht) hcrossray⟩
  rcases eq_or_lt_of_le hτ0 with rfl | hτp
  · rw [zero_smul] at hcr
    have hσpos : 0 < σ := lt_of_le_of_ne hσ0 fun h => hqv (by simpa [← h] using hcr)
    have hσlt : σ < 1 := lt_of_le_of_ne hσ1 fun h => hqw (by simpa [h] using hcr)
    set κ := (σ - 1) / σ
    have hκ : qw = κ • qv := by
      have h2 : σ • qw = (σ - 1) • qv := by linear_combination (norm := module) hcr
      have h3 := congrArg (σ⁻¹ • ·) h2
      rw [inv_smul_smul₀ hσpos.ne', smul_smul, inv_mul_eq_div] at h3; exact h3
    have hκle : κ ≤ 0 := (div_le_iff₀ hσpos).2 (by linarith)
    have hcs : inner ℝ (g t) qv ≤ ‖qv‖ ^ 2 := by
      have := abs_real_inner_le_norm (g t) qv
      rw [(hgprop t).1, ← pow_two] at this; exact (le_abs_self _).trans this
    refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
    rw [hκ, dist_eq_norm, dist_eq_norm, show qv - κ • qv = (1 - κ) • qv by module,
      cf4_norm_sq_sub, real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, (hgprop t).1]
    nlinarith
  · have hqvw : qv ≠ qw := fun he => by
      have h2 : qv = τ • pu := by simpa [he, ← add_smul] using hcr
      exact hcol (cf4_collinear_mk_smul τ⁻¹ (by
        have h3 := congrArg (τ⁻¹ • ·) h2; rw [inv_smul_smul₀ hτp.ne'] at h3; exact h3.symm))
    have hpuexp : pu = ((1 - σ) / τ) • qv + (σ / τ) • qw := by
      have h2 := congrArg (τ⁻¹ • ·) hcr
      rw [inv_smul_smul₀ hτp.ne', smul_add, smul_smul, smul_smul, inv_mul_eq_div,
        inv_mul_eq_div] at h2
      exact h2.symm
    obtain ⟨a, b, ha, hb2, hgp⟩ := (affGe_0_2_char hqv hpu hqvp (g t)).1 (hgcone hcol t ht)
    exact cf4_rotation_dist_decrease hqv hqw ((affGe_0_2_char hqv hqw hqvw (g t)).2
      ⟨a + b * ((1 - σ) / τ), b * (σ / τ),
        add_nonneg ha (mul_nonneg hb2 (div_nonneg (by linarith) hτp.le)),
        mul_nonneg hb2 (div_nonneg hσ0 hτp.le), by rw [hgp, hpuexp]; module⟩) (hgprop t).1

private theorem cf4_segment_inter_conv {v1 v2 v3 v4 n : V3}
    (hv2 : v2 ≠ 0) (hv4 : v4 ≠ 0) (h24 : v2 ≠ v4)
    (hpu : cf4Proj (v4 - v2) (-v2) ≠ 0)
    (hcross : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty)
    (h1n : inner ℝ v1 n < 0) (h3n : 0 < inner ℝ v3 n)
    (h2n : inner ℝ v2 n = 0) (h4n : inner ℝ v4 n = 0)
    (hproj : (segment ℝ (cf4Proj (v4 - v2) (v1 - v2)) (cf4Proj (v4 - v2) (v3 - v2)) ∩
        affGe {0} ({cf4Proj (v4 - v2) (-v2)} : Set V3)).Nonempty) :
    (segment ℝ v1 v3 ∩ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3))).Nonempty := by
  have hd : v4 - v2 ≠ 0 := sub_ne_zero.2 h24.symm
  have hdnn : inner ℝ (v4 - v2) n = 0 := by rw [inner_sub_left, h4n, h2n, sub_zero]
  have e1n : inner ℝ (v1 - v2) n = inner ℝ v1 n := by rw [inner_sub_left, h2n, sub_zero]
  have e3n : inner ℝ (v3 - v2) n = inner ℝ v3 n := by rw [inner_sub_left, h2n, sub_zero]
  have eun : inner ℝ (-v2) n = 0 := by rw [inner_neg_left, h2n, neg_zero]
  obtain ⟨x, ⟨u, u', hu, hu', huu, hxueq⟩, hxcone⟩ := hcross
  obtain ⟨t2, t4, ht2, ht4, hxeq⟩ := (affGe_0_2_char hv2 hv4 h24 x).1 hxcone
  have iProj := cf4_proj_decomp hd huu hxueq hxeq
  have keyA : u * inner ℝ v1 n + u' * inner ℝ v3 n = 0 := by
    have h := congrArg (inner ℝ · n) iProj
    simp only [inner_add_left, real_inner_smul_left, cf4Proj_dot_n hdnn, e1n, e3n, eun,
      mul_zero] at h
    exact h
  obtain ⟨px, ⟨up, up', -, -, hupu, hpxueq⟩, hpxray⟩ := hproj
  obtain ⟨tp, htp, hpxeq⟩ := (affGe_0_1_char _ _).1 hpxray
  have keyB : up * inner ℝ v1 n + up' * inner ℝ v3 n = 0 := by
    have h := congrArg (inner ℝ · n) hpxueq
    simp only [inner_add_left, real_inner_smul_left, cf4Proj_dot_n hdnn, e1n, e3n, hpxeq,
      eun, mul_zero] at h
    exact h
  have hu_eq : u = up := by
    have h3 : (u - up) * (inner ℝ v1 n - inner ℝ v3 n) = 0 := by
      linear_combination keyA - keyB + inner ℝ v3 n * (hupu - huu)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (by linarith))
  have htp_eq : tp = 1 - t2 - t4 := by
    have h6 : (1 - t2 - t4) • cf4Proj (v4 - v2) (-v2) = tp • cf4Proj (v4 - v2) (-v2) := by
      rw [← hpxeq, ← hpxueq, show up' = u' by linarith, ← hu_eq, iProj]
    have h7 : (1 - t2 - t4 - tp) • cf4Proj (v4 - v2) (-v2) = 0 := by
      rw [sub_smul, h6, sub_self]
    linarith [(smul_eq_zero.1 h7).resolve_right hpu]
  exact ⟨x, ⟨u, u', hu, hu', huu, hxueq⟩,
    cf4_smul_mem_convexHull3 ht2 ht4 (by linarith) hxeq.symm⟩

private theorem cf4_rotation_2 {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4) (hd24 : 2 ≤ dist v2 v4)
    (hcross : (segment ℝ v1 v3 ∩ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3))).Nonempty) :
    ∃ v1' : V3, v1' ∈ ballAnnulus ∧ ‖v1'‖ = 2 ∧ dist v1' v3 ≤ 2 * h0 ∧
      dist v1' v2 = dist v1 v2 ∧ dist v1' v4 = dist v1 v4 ∧
      (segment ℝ v1' v3 ∩ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3))).Nonempty := by
  have hcol := estd_non_collinear_lemma hb2 hb4 hd24 hd24l
  obtain ⟨hv20, hv40, hv24ne⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hv24ne 1 (by rw [he, one_smul])
  have hd : v4 - v2 ≠ 0 := sub_ne_zero.2 hv24.symm
  obtain ⟨x, hxseg, hxhull⟩ := hcross
  obtain ⟨u, u', hu, hu', huu, hxueq⟩ := id hxseg
  obtain ⟨t2, t4, ht2, ht4, hsum, hxeq⟩ := cf4_mem_convexHull3 hv20 hv40 hv24 hxhull
  have hxcone : x ∈ affGe {0} ({v2, v4} : Set V3) :=
    (affGe_0_2_char hv20 hv40 hv24 x).2 ⟨t2, t4, ht2, ht4, hxeq⟩
  obtain ⟨n, -, h2n, h4n, h1n, h3n⟩ :=
    cf4_separation_plane_4_points hb1 hb2 hb3 hb4 hd13l hd24l hd24 hd12 hd14 hd23 hd34
      ⟨x, hxseg, hxcone⟩
  have hdnn : inner ℝ (v4 - v2) n = 0 := by rw [inner_sub_left, h4n, h2n, sub_zero]
  have e1n : inner ℝ (v1 - v2) n = inner ℝ v1 n := by rw [inner_sub_left, h2n, sub_zero]
  have e3n : inner ℝ (v3 - v2) n = inner ℝ v3 n := by rw [inner_sub_left, h2n, sub_zero]
  have eun : inner ℝ (-v2) n = 0 := by rw [inner_neg_left, h2n, neg_zero]
  have hqv0 : cf4Proj (v4 - v2) (v1 - v2) ≠ 0 := fun h0 => by
    have := congrArg (inner ℝ · n) h0; rw [cf4Proj_dot_n hdnn, e1n, inner_zero_left] at this
    linarith
  have hqw0 : cf4Proj (v4 - v2) (v3 - v2) ≠ 0 := fun h0 => by
    have := congrArg (inner ℝ · n) h0; rw [cf4Proj_dot_n hdnn, e3n, inner_zero_left] at this
    linarith
  have hpu0 : cf4Proj (v4 - v2) (-v2) ≠ 0 := fun h0 => by
    have hk : v2 = (-(inner ℝ (-v2) (v4 - v2) / ‖v4 - v2‖ ^ 2)) • (v4 - v2) := by
      have := eq_of_sub_eq_zero h0; rw [neg_smul, ← this, neg_neg]
    set k := -(inner ℝ (-v2) (v4 - v2) / ‖v4 - v2‖ ^ 2)
    rcases eq_or_ne k 0 with hk0 | hk0
    · exact hv20 (by simpa [hk0] using hk)
    · refine hv24ne (k⁻¹ + 1) ?_
      have h6 : k⁻¹ • v2 = v4 - v2 := by
        have := congrArg (k⁻¹ • ·) hk; rwa [inv_smul_smul₀ hk0] at this
      rw [add_smul, one_smul, h6]; module
  have hcolqp : ¬ Collinear ℝ (insert (0:V3)
      ({cf4Proj (v4 - v2) (v1 - v2), cf4Proj (v4 - v2) (-v2)} : Set V3)) := fun hcoll => by
    obtain ⟨c, hc⟩ := cf4_collinear_smul hqv0 hcoll
    have h1 := congrArg (inner ℝ · n) hc
    rw [real_inner_smul_left, cf4Proj_dot_n hdnn, cf4Proj_dot_n hdnn, eun, e1n] at h1
    rcases mul_eq_zero.1 h1.symm with rfl | h3
    · exact hpu0 (by simpa using hc)
    · linarith
  have iProj := cf4_proj_decomp hd huu hxueq hxeq
  obtain ⟨g, hgcont, hg0, hg1, hgprop, hgdistp, hgdistq, hgcross⟩ :=
    cf4_rotation_2_family hqv0 hqw0 hpu0 cf4Proj_orth cf4Proj_orth hcolqp
      ⟨u', 1 - t2 - t4, hu', by linarith, by linarith,
        by rwa [show (1:ℝ) - u' = u by linarith]⟩
  set lam := inner ℝ (v1 - v2) (v4 - v2) / ‖v4 - v2‖ ^ 2
  set F : ℝ → V3 := fun t => g t + lam • (v4 - v2) + v2
  have hlamv : lam • (v4 - v2) + cf4Proj (v4 - v2) (v1 - v2) = v1 - v2 := by
    simp only [cf4Proj, lam]; module
  have hfcont : Continuous F := by fun_prop
  have hf0 : F 0 = v1 := by simp only [F, hg0]; rw [add_comm _ (lam • _), hlamv]; module
  have hf1n : inner ℝ (F 1) n = 0 := by
    simp only [F, hg1, inner_add_left, real_inner_smul_left, cf4Proj_dot_n hdnn, eun, hdnn, h2n]
    ring
  have hdist2 : ∀ t, dist (F t) v2 = dist v1 v2 := fun t => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    have e1 : F t - v2 = g t + lam • (v4 - v2) := by simp only [F]; module
    have e2 : v1 - v2 = cf4Proj (v4 - v2) (v1 - v2) + lam • (v4 - v2) := by
      nth_rw 1 [← hlamv]; module
    rw [dist_eq_norm, dist_eq_norm, e1, e2, cf4_pyth_axis lam (hgprop t).2,
      cf4_pyth_axis lam cf4Proj_orth, (hgprop t).1]
  have hdist4 : ∀ t, dist (F t) v4 = dist v1 v4 := fun t => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    have e1 : F t - v4 = g t + (lam - 1) • (v4 - v2) := by simp only [F]; module
    have e2 : v1 - v4 = cf4Proj (v4 - v2) (v1 - v2) + (lam - 1) • (v4 - v2) := by
      have hsub : v1 - v4 = (v1 - v2) - (v4 - v2) := by module
      rw [hsub]; nth_rw 1 [← hlamv]; module
    rw [dist_eq_norm, dist_eq_norm, e1, e2, cf4_pyth_axis _ (hgprop t).2,
      cf4_pyth_axis _ cf4Proj_orth, (hgprop t).1]
  have hnormub : ∀ t ∈ Icc 0 1, ‖F t‖ ≤ ‖v1‖ := fun t ht => by
    have h3 := cf4_projection_dist_le (hgprop t).2 (hgdistp t ht)
    have h4 : ‖F t‖ = dist (g t + lam • (v4 - v2)) (-v2) := by
      rw [dist_eq_norm]; congr 1; simp only [F]; module
    have h5 : dist (v1 - v2) (-v2) = ‖v1‖ := by rw [dist_eq_norm]; congr 1; module
    exact h4 ▸ h5 ▸ h3
  have hdist3 : ∀ t ∈ Icc 0 1, dist (F t) v3 ≤ 2 * h0 := fun t ht => by
    have h3 := cf4_projection_dist_le (hgprop t).2 (hgdistq t ht)
    have h4 : dist (F t) v3 = dist (g t + lam • (v4 - v2)) (v3 - v2) := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; simp only [F]; module
    have h5 : dist (v1 - v2) (v3 - v2) = dist v1 v3 := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; module
    exact (h4 ▸ h3).trans (h5 ▸ hd13l)
  have hba : ∀ t ∈ Icc 0 1, 2 ≤ ‖F t‖ → F t ∈ ballAnnulus := fun t ht h2 =>
    cf4_ballAnnulus_mk ((hnormub t ht).trans (inBallAnnulus hb1).2) h2
  have hnb : ∀ t ∈ Icc 0 1, 2 ≤ ‖F t‖ → (0:V3) ∉ segment ℝ (F t) v3 := fun t ht h2 =>
    cf4_not_between_estd (hba t ht h2) hb3 (hdist3 t ht)
  have hstart : (segment ℝ (F 0) v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty :=
    hf0 ▸ ⟨x, hxseg, hxcone⟩
  have h_no_all2 : ¬ ∀ t ∈ Icc 0 1, 2 ≤ ‖F t‖ := fun hall2 => by
    rcases cf4_continuous_lemma_aff_ge F 1 zero_le_one hfcont.continuousOn hstart
        (fun t ht => hnb t ht (hall2 t ht)) hcol with
      hall | ⟨x0, hx00, hx01, -, hdisj⟩
    · exact LEMMA_3_POINTS_FINAL
        (cf4_segment_inter_aff_ge_ends hv20 hv40 hv24 h2n h4n hf1n h3n.ne'
          (hall 1 ⟨zero_le_one, le_rfl⟩))
        hb2 hb4 (hba 1 ⟨zero_le_one, le_rfl⟩ (hall2 1 ⟨zero_le_one, le_rfl⟩)) hd24l
        (by rw [dist_comm, hdist2]; exact hd12) (by rw [dist_comm, hdist4]; exact hd14)
    · exact cf4_l3pf_elim (hba x0 ⟨hx00, hx01⟩ (hall2 x0 ⟨hx00, hx01⟩)) hb2 hb3 hb4 hd24l
        (hdist3 x0 ⟨hx00, hx01⟩) (by rw [hdist2]; exact hd12) (by rw [hdist4]; exact hd14)
        hd23 hd34 hdisj
  push Not at h_no_all2
  obtain ⟨h, hhI, hhl⟩ := h_no_all2
  obtain ⟨s, hs0, hsh, hsn, hsl⟩ :=
    cf4_ivt_first_dec (fun t => ‖F t‖) 2 h hhI.1 hfcont.norm.continuousOn
      (show 2 ≤ ‖F 0‖ by rw [hf0]; exact (inBallAnnulus hb1).1) hhl.le
  have hs1 : s ≤ 1 := hsh.trans hhI.2
  have hge2 : ∀ t ∈ Icc 0 s, 2 ≤ ‖F t‖ := fun t ht =>
    (eq_or_lt_of_le ht.2).elim (fun he => he ▸ hsn.symm.le) (fun hlt => (hsl t ⟨ht.1, hlt⟩).le)
  have hbas : ∀ t ∈ Icc 0 s, F t ∈ ballAnnulus := fun t ht =>
    hba t ⟨ht.1, ht.2.trans hs1⟩ (hge2 t ht)
  rcases cf4_continuous_lemma_aff_ge F s hs0
      (hfcont.continuousOn.mono fun z hz => Set.mem_Icc.2 ⟨hz.1, hz.2.trans hs1⟩) hstart
      (fun t ht => hnb t ⟨ht.1, ht.2.trans hs1⟩ (hge2 t ht)) hcol with
    hall | ⟨x0, hx00, hx01, -, hdisj⟩
  · have hcr_s := hall s ⟨hs0, le_rfl⟩
    obtain ⟨n', -, h2n', h4n', hfsn, h3n'⟩ :=
      cf4_separation_plane_4_points (hbas s ⟨hs0, le_rfl⟩) hb2 hb3 hb4 (hdist3 s ⟨hs0, hs1⟩)
        hd24l hd24 (by rw [hdist2]; exact hd12) (by rw [hdist4]; exact hd14) hd23 hd34 hcr_s
    have hproj_Fs : cf4Proj (v4 - v2) (F s - v2) = g s := by
      have : F s - v2 = g s + lam • (v4 - v2) := by simp only [F]; module
      rw [this, cf4Proj_add, cf4Proj_smul, cf4Proj_self hd, smul_zero, add_zero, cf4Proj,
        (hgprop s).2, zero_div, zero_smul, sub_zero]
    exact ⟨F s, hbas s ⟨hs0, le_rfl⟩, hsn, hdist3 s ⟨hs0, hs1⟩, hdist2 s, hdist4 s,
      cf4_segment_inter_conv hv20 hv40 hv24 hpu0 hcr_s hfsn h3n' h2n' h4n'
        (hproj_Fs ▸ hgcross s ⟨hs0, hs1⟩)⟩
  · exact (cf4_l3pf_elim (hbas x0 ⟨hx00, hx01⟩) hb2 hb3 hb4 hd24l
      (hdist3 x0 ⟨hx00, hx01.trans hs1⟩) (by rw [hdist2]; exact hd12) (by rw [hdist4]; exact hd14)
      hd23 hd34 hdisj).elim

private theorem cf4_rotation_2_full {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4) (hd24 : 2 ≤ dist v2 v4)
    (hcross : (segment ℝ v1 v3 ∩ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3))).Nonempty) :
    ∃ v1' v3' : V3, v1' ∈ ballAnnulus ∧ v3' ∈ ballAnnulus ∧ ‖v1'‖ = 2 ∧ ‖v3'‖ = 2 ∧
      dist v1' v3' ≤ 2 * h0 ∧
      dist v1' v2 = dist v1 v2 ∧ dist v1' v4 = dist v1 v4 ∧
      dist v2 v3' = dist v2 v3 ∧ dist v3' v4 = dist v3 v4 ∧
      (segment ℝ v1' v3' ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty := by
  have hcol := estd_non_collinear_lemma hb2 hb4 hd24 hd24l
  obtain ⟨hv20, hv40, hv24ne⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hv24ne 1 (by rw [he, one_smul])
  obtain ⟨w1, hw1b, hw1n2, hw1d13, hw1d2, hw1d4, hw1cr⟩ :=
    cf4_rotation_2 hb1 hb2 hb3 hb4 hd13l hd24l hd12 hd14 hd23 hd34 hd24 hcross
  obtain ⟨w3, hw3b, hw3n2, hw3d13, hw3d2, hw3d4, ⟨y, hyseg, hyhull⟩⟩ :=
    cf4_rotation_2 hb3 hb2 hw1b hb4 (by rwa [dist_comm]) hd24l (by rwa [dist_comm]) hd34
      (by rw [dist_comm, hw1d2]; exact hd12) (hw1d4 ▸ hd14) hd24 (by rwa [segment_symm])
  obtain ⟨s2, s4, hs2, hs4, -, hyeq⟩ := cf4_mem_convexHull3 hv20 hv40 hv24 hyhull
  exact ⟨w1, w3, hw1b, hw3b, hw1n2, hw3n2, by rwa [dist_comm], hw1d2, hw1d4,
    by rw [dist_comm, hw3d2, dist_comm], hw3d4,
    ⟨y, by rwa [segment_symm], (affGe_0_2_char hv20 hv40 hv24 y).2 ⟨s2, s4, hs2, hs4, hyeq⟩⟩⟩

/-! ## `etaY` Box Bound, Circumcenter Identity, and Contradiction -/

private theorem cf4_etaP_1d {b c x : ℝ} (hx : x ∈ Icc (4:ℝ) 6.3504)
    (h4 : 0 ≤ (11 / 5) * upsX 4 b c - 4 * b * c)
    (h6 : 0 ≤ (11 / 5) * upsX 6.3504 b c - 6.3504 * b * c) :
    0 ≤ (11 / 5) * upsX x b c - x * b * c := by
  have key : (6.3504 - 4) * ((11 / 5) * upsX x b c - x * b * c) =
      (6.3504 - x) * ((11 / 5) * upsX 4 b c - 4 * b * c) +
      (x - 4) * ((11 / 5) * upsX 6.3504 b c - 6.3504 * b * c) +
      (11 / 5) * (6.3504 - 4) * (x - 4) * (6.3504 - x) := by simp only [upsX]; ring
  nlinarith [hx.1, hx.2]

private theorem cf4_etaP_rot {a b c : ℝ} :
    (11 / 5) * upsX a b c - a * b * c = (11 / 5) * upsX b c a - b * c * a := by
  simp only [upsX]; ring

private theorem cf4_etaP_box (a b c : ℝ) (ha : a ∈ Icc (4:ℝ) 6.3504)
    (hb : b ∈ Icc (4:ℝ) 6.3504) (hc : c ∈ Icc (4:ℝ) 6.3504) :
    0 ≤ (11 / 5) * upsX a b c - a * b * c := by
  have h_corners : ∀ {x y z : ℝ}, (x = 4 ∨ x = 6.3504) → (y = 4 ∨ y = 6.3504) →
      (z = 4 ∨ z = 6.3504) → 0 ≤ (11 / 5) * upsX x y z - x * y * z := by
    rintro x y z (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> norm_num [upsX]
  have h2 : ∀ {x y : ℝ}, (x = 4 ∨ x = 6.3504) → (y = 4 ∨ y = 6.3504) →
      0 ≤ (11 / 5) * upsX x y c - x * y * c := fun hx hy => by
    rw [cf4_etaP_rot, cf4_etaP_rot]
    exact cf4_etaP_1d hc (by rw [← cf4_etaP_rot, ← cf4_etaP_rot]; exact h_corners hx hy (Or.inl rfl))
      (by rw [← cf4_etaP_rot, ← cf4_etaP_rot]; exact h_corners hx hy (Or.inr rfl))
  have h1 : ∀ {x : ℝ}, (x = 4 ∨ x = 6.3504) → 0 ≤ (11 / 5) * upsX x b c - x * b * c := fun hx => by
    rw [cf4_etaP_rot]
    exact cf4_etaP_1d hb (by rw [← cf4_etaP_rot]; exact h2 hx (Or.inl rfl))
      (by rw [← cf4_etaP_rot]; exact h2 hx (Or.inr rfl))
  exact cf4_etaP_1d ha (h1 (Or.inl rfl)) (h1 (Or.inr rfl))

private theorem cf4_etaY_box (y1 y2 y3 : ℝ) (hy1 : y1 ∈ Icc (2:ℝ) (2 * h0))
    (hy2 : y2 ∈ Icc (2:ℝ) (2 * h0)) (hy3 : y3 ∈ Icc (2:ℝ) (2 * h0)) :
    etaY y1 y2 y3 ^ 2 ≤ 11 / 5 := by
  have sq_mem : ∀ {y : ℝ}, y ∈ Icc (2:ℝ) (2 * h0) → y * y ∈ Icc (4:ℝ) 6.3504 := fun hy => by
    rw [two_h0] at hy; exact ⟨by nlinarith [hy.1], by nlinarith [hy.1, hy.2]⟩
  have h1 : 0 < y1 := by linarith [hy1.1]
  have h2 : 0 < y2 := by linarith [hy2.1]
  have h3 : 0 < y3 := by linarith [hy3.1]
  have hPpos : 0 < y1 * y1 * (y2 * y2) * (y3 * y3) := by positivity
  have hbox := cf4_etaP_box _ _ _ (sq_mem hy1) (sq_mem hy2) (sq_mem hy3)
  have hQpos : 0 < upsX (y1 * y1) (y2 * y2) (y3 * y3) := by linarith
  simp only [etaY, etaX]
  rw [Real.sq_sqrt (div_nonneg hPpos.le hQpos.le), div_le_iff₀ hQpos]; linarith

private theorem cf4_4pts_circumcenter {v1 v2 v3 v4 : V3}
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v2, v4} : Set V3)))
    (hseg : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty)
    (hn1 : ‖v1‖ = 2) (hn3 : ‖v3‖ = 2)
    (hd12 : dist v1 v2 = 2) (hd14 : dist v1 v4 = 2)
    (hd32 : dist v3 v2 = 2) (hd34 : dist v3 v4 = 2) :
    ‖v1 + v3‖ = 2 * etaY ‖v2‖ ‖v4‖ (dist v2 v4) := by
  obtain ⟨hv20, hv40, hpar⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hpar 1 (by rw [he, one_smul])
  have d12 := cf4_dot_of_dist2 hn1 hd12
  have d14 := cf4_dot_of_dist2 hn1 hd14
  have d32 := cf4_dot_of_dist2 hn3 hd32
  have d34 := cf4_dot_of_dist2 hn3 hd34
  set m : V3 := ((1:ℝ) / 2) • (v1 + v3)
  have hA2 : inner ℝ m v2 = ‖v2‖ ^ 2 / 2 := by
    simp only [m, real_inner_smul_left, inner_add_left, d12, d32]; ring
  have hA4 : inner ℝ m v4 = ‖v4‖ ^ 2 / 2 := by
    simp only [m, real_inner_smul_left, inner_add_left, d14, d34]; ring
  obtain ⟨x, ⟨u, u', -, -, huu, hxeq⟩, hxcone⟩ := hseg
  obtain ⟨t2, t4, ht2, ht4, hxc⟩ := (affGe_0_2_char hv20 hv40 hv24 x).1 hxcone
  have hXX : inner ℝ x v1 = inner ℝ x v3 := by
    simp only [hxc, inner_add_left, real_inner_smul_left, real_inner_comm v1 v2, d12,
      real_inner_comm v1 v4, d14, real_inner_comm v3 v2, d32, real_inner_comm v3 v4, d34]
  have hkey : (4 - inner ℝ v1 v3) * (u - u') = 0 := by
    have e1 : inner ℝ x v1 = u * 4 + u' * inner ℝ v1 v3 := by
      rw [← hxeq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn1, real_inner_comm v3 v1]; ring
    have e3 : inner ℝ x v3 = u * inner ℝ v1 v3 + u' * 4 := by
      rw [← hxeq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn3]; ring
    linear_combination -(e1 - e3) + hXX
  have hmx : m = x := by
    rcases mul_eq_zero.1 hkey with hca | hcb
    · have hv13 : v1 = v3 := by
        have h0 : ‖v1 - v3‖ ^ 2 = 0 := by rw [cf4_norm_sq_sub, hn1, hn3]; linarith
        exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h0))
      rw [← hxeq, hv13, ← add_smul, huu, one_smul]
      simp only [m, hv13]; module
    · have : u = 1 / 2 := by linarith
      have : u' = 1 / 2 := by linarith
      rw [← hxeq]; simp only [m, *]; module
  obtain ⟨s2, s4, -, -, hme⟩ := (affGe_0_2_char hv20 hv40 hv24 m).1 (hmx ▸ hxcone)
  set a := ‖v2‖ ^ 2
  set b := ‖v4‖ ^ 2
  set cv := inner ℝ v2 v4
  set x3 := dist v2 v4 ^ 2
  have hap : 0 < a := sq_pos_of_pos (norm_pos_iff.2 hv20)
  have hx3 : x3 = a + b - 2 * cv := by
    simp only [x3, a, b, cv, dist_eq_norm, cf4_norm_sq_sub]; ring
  have hcomp3 : ‖a • v4 - cv • v2‖ ^ 2 = a * (a * b - cv * cv) := by
    rw [cf4_norm_sq_sub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm v2 v4]
    simp only [a, b, cv]; ring
  have hgg : 0 < a * b - cv * cv := by
    have hge : 0 ≤ a * b - cv * cv := by nlinarith [sq_nonneg ‖a • v4 - cv • v2‖]
    refine lt_of_le_of_ne hge fun h0 => hap.ne' ?_
    have h6 : a • v4 = cv • v2 := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by
      rw [hcomp3, ← h0, mul_zero])))
    exact (cf4_repr_unique (cf4_linearIndependent_pair hcol)
      (show (0:ℝ) • v2 + a • v4 = cv • v2 by simp [h6])
      (show cv • v2 + (0:ℝ) • v4 = cv • v2 by simp)).2
  have eq2 : s2 * a + s4 * cv = a / 2 := by
    have h1 := congrArg (inner ℝ · v2) hme
    rw [hA2, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm v2 v4] at h1
    linarith
  have eq4 : s2 * cv + s4 * b = b / 2 := by
    have h1 := congrArg (inner ℝ · v4) hme
    rw [hA4, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h1
    linarith
  have eqm : ‖m‖ ^ 2 = s2 * (a / 2) + s4 * (b / 2) := by
    rw [← real_inner_self_eq_norm_sq]; nth_rw 2 [hme]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hA2, hA4]
  have key1 : s2 * (2 * (a * b - cv * cv)) = b * (a - cv) := by
    linear_combination (2 * b) * eq2 - (2 * cv) * eq4
  have key2 : s4 * (2 * (a * b - cv * cv)) = a * (b - cv) := by
    linear_combination (2 * a) * eq4 - (2 * cv) * eq2
  have key3 : ‖m‖ ^ 2 * (4 * (a * b - cv * cv)) = a * b * x3 := by
    rw [eqm, hx3]; linear_combination a * key1 + b * key2
  have hups : upsX a b x3 = 4 * (a * b - cv * cv) := by rw [hx3]; simp only [upsX]; ring
  have hetasq : etaY ‖v2‖ ‖v4‖ (dist v2 v4) = ‖m‖ := by
    simp only [etaY, etaX, ← pow_two]
    change √(a * b * x3 / upsX a b x3) = ‖m‖
    have hdiv : a * b * x3 / upsX a b x3 = ‖m‖ ^ 2 :=
      (div_eq_iff (hups ▸ mul_pos (by norm_num) hgg |>.ne')).2 (by rw [hups, key3])
    rw [hdiv, Real.sqrt_sq (norm_nonneg m)]
  rw [show v1 + v3 = (2:ℝ) • m by simp only [m]; module, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2), hetasq]

/-- HOL `lemma_4_points_contradiction` (CKQOWSA_4.hl:4035-4092). -/
theorem cf4_4_points_contradiction {v1 v2 v3 v4 : V3}
    (hb2 : v2 ∈ ballAnnulus) (hb4 : v4 ∈ ballAnnulus)
    (hd24l : dist v2 v4 ≤ 2 * h0) (hd24 : 2 ≤ dist v2 v4)
    (hseg : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty)
    (hn1 : ‖v1‖ = 2) (hn3 : ‖v3‖ = 2)
    (hd12 : dist v1 v2 = 2) (hd14 : dist v1 v4 = 2)
    (hd32 : dist v3 v2 = 2) (hd34 : dist v3 v4 = 2)
    (hd13l : dist v1 v3 ≤ 2 * h0) : False := by
  have hcc := cf4_4pts_circumcenter (estd_non_collinear_lemma hb2 hb4 hd24 hd24l)
    hseg hn1 hn3 hd12 hd14 hd32 hd34
  have hbox := cf4_etaY_box ‖v2‖ ‖v4‖ (dist v2 v4) (inBallAnnulus hb2) (inBallAnnulus hb4)
    ⟨hd24, hd24l⟩
  have h1 : ‖v1 + v3‖ ^ 2 ≤ 4 * (11 / 5) := by rw [hcc, mul_pow]; linarith
  have h2 : ‖v1 - v3‖ ^ 2 ≤ 6.3504 := by
    rw [dist_eq_norm, two_h0] at hd13l; nlinarith [norm_nonneg (v1 - v3)]
  have hpara : ‖v1 + v3‖ ^ 2 + ‖v1 - v3‖ ^ 2 = 16 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hn1, hn3]; ring
  linarith

/-- HOL `LEMMA_4_POINTS_FINAL` (CKQOWSA_4.hl:4093-4096). -/
theorem cf4_LEMMA_4_POINTS_FINAL {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus)
    (hb3 : v3 ∈ ballAnnulus) (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hd13 : 2 ≤ dist v1 v3) (hd24 : 2 ≤ dist v2 v4) :
    affGe {0} ({v1, v3} : Set V3) ∩ affGe {0} ({v2, v4} : Set V3) = {(0:V3)} := by
  have hne0 : ∀ {z : V3}, z ∈ ballAnnulus → z ≠ 0 := fun hb h => by
    have := (inBallAnnulus hb).1; rw [h, norm_zero] at this; linarith
  have h13 : v1 ≠ v3 := fun h => by rw [h, dist_self] at hd13; linarith
  have h24 : v2 ≠ v4 := fun h => by rw [h, dist_self] at hd24; linarith
  ext p; constructor
  · rintro ⟨hp1, hp2⟩
    by_contra hpn
    obtain ⟨w1, w2, w3, w4, hw1b, hw2b, hw3b, hw4b, hw13l, hw24l, hw12, hw14, hw23,
      hw34, hw24, hcross⟩ :=
      cf4_cone_inter_imp_segment_conv hb1 hb2 hb3 hb4 h13 h24 hd13l hd24l hd12 hd14
        hd23 hd34 hd13 hd24 ⟨p, hpn, hp1, hp2⟩
    obtain ⟨a1, a3, ha1b, ha3b, ha1n2, ha3n2, ha13l, ha12, ha14, ha23, ha34, hacross⟩ :=
      cf4_rotation_2_full hw1b hw2b hw3b hw4b hw13l hw24l hw12 hw14 hw23 hw34 hw24 hcross
    obtain ⟨b1, b3, -, -, hb1n, hb3n, hb13l2, hb12, hb14, hb23, hb34, hbcross⟩ :=
      cf4_rotation_1_full ha1b hw2b ha3b hw4b ha13l hw24l
        (ha12 ▸ hw12) (ha14 ▸ hw14) (ha23 ▸ hw23) (ha34 ▸ hw34) hw24 hacross
    exact cf4_4_points_contradiction hw2b hw4b hw24l hw24 hbcross
      (hb1n.trans ha1n2) (hb3n.trans ha3n2) hb12 hb14 (by rwa [dist_comm]) hb34 hb13l2
  · rintro rfl
    exact ⟨(affGe_0_2_char (hne0 hb1) (hne0 hb3) h13 0).2 ⟨0, 0, le_rfl, le_rfl, by simp⟩,
      (affGe_0_2_char (hne0 hb2) (hne0 hb4) h24 0).2 ⟨0, 0, le_rfl, le_rfl, by simp⟩⟩

end Kepler.Text.ContraFanDeep
