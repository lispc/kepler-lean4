/-
Kepler.Text.Packing.Grutoti.CapWedgeVol — Conic-cap / wedge / affine-hull volume
identities for `GRUTOTI`.
-/

module

public import Kepler.Text.Packing.Grutoti.RegionCover

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Conic-Cap Wedge Arm Kit (HOL `GRUTOTI` Volume Positivity) -/

/-- `truncateSimplex 1` of a list beginning with `[u0, u1]` is `[u0, u1]`. -/
theorem p23_trunc1_of_init {u0 u1 : V3} {zl : List V3}
    (h : initialSublist [u0, u1] zl) : truncateSimplex 1 zl = [u0, u1] := by
  obtain ⟨yl, hy⟩ := h
  have htr := p23_trunc_init_len 1 zl (by rw [hy]; simp)
  obtain ⟨y1, hy1⟩ := htr.1
  have h1 : zl.take 2 = truncateSimplex 1 zl := by
    conv_lhs => rw [hy1]
    rw [List.take_append_of_le_length (by omega), show (2 : ℕ) = (truncateSimplex 1 zl).length by omega,
      List.take_length]
  have h2 : zl.take 2 = [u0, u1] := by
    conv_lhs => rw [hy]
    rw [List.take_append_of_le_length (by norm_num), show (2 : ℕ) = [u0, u1].length from rfl,
      List.take_length]
  exact h1.symm.trans h2

private theorem p23_affGe_sub_affineSpan {s t S : Set V3} {u0 v : V3}
    (hu0 : u0 ∈ S) (hsub : s ∪ t ⊆ S) (hv : v ∈ affGe s t) :
    v ∈ (affineSpan ℝ S : Set V3) := by
  obtain ⟨f, hfin, hsum, -, hone⟩ := hv
  have h0 : u0 ∈ affineSpan ℝ S := mem_affineSpan (k := ℝ) hu0
  have hd : ∀ z ∈ S, (z - u0 : V3) ∈ (affineSpan ℝ S).direction :=
    fun z hz => AffineSubspace.vsub_mem_direction (mem_affineSpan (k := ℝ) hz) h0
  have key : v - u0 = ∑ z ∈ hfin.toFinset, f z • (z - u0) := by
    calc v - u0 = (∑ z ∈ hfin.toFinset, f z • z) - (∑ z ∈ hfin.toFinset, f z) • u0 := by
          rw [← hsum, hone, one_smul]
      _ = ∑ z ∈ hfin.toFinset, (f z • z - f z • u0) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      _ = ∑ z ∈ hfin.toFinset, f z • (z - u0) :=
          Finset.sum_congr rfl fun z _ => (smul_sub (f z) z u0).symm
  have hv2 : ((∑ z ∈ hfin.toFinset, f z • (z - u0)) +ᵥ u0) ∈ (affineSpan ℝ S : Set V3) :=
    AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (hd z (hsub (hfin.mem_toFinset.mp hz)))) h0
  rwa [show ((∑ z ∈ hfin.toFinset, f z • (z - u0)) +ᵥ u0) = v by
    rw [vadd_eq_add, add_comm, ← key]; simp] at hv2

theorem p23_mem_affineSpan_of_affGe {u0 u1 w v : V3}
    (hv : v ∈ affGe {u0, u1} {w}) : v ∈ (affineSpan ℝ ({u0, u1, w} : Set V3)) :=
  p23_affGe_sub_affineSpan (u0 := u0) (by simp) (fun _ h => by simp at h ⊢; tauto) hv

theorem p23_mem_plane_of_azim_eq {u0 u1 w1 w2 : V3} (hne : u0 ≠ u1)
    (hc1 : ¬ Collinear3 u0 u1 w1) (_hc2 : ¬ Collinear3 u0 u1 w2)
    (hz : azim u0 u1 w1 w2 = 0 ∨ azim u0 u1 w1 w2 = Real.pi) :
    w2 ∈ (affineSpan ℝ ({u0, u1, w1} : Set V3)) := by
  obtain ⟨f1, f2, f3, hf, halign⟩ := exists_on3_eq_smul (u1 - u0) (sub_ne_zero.mpr hne.symm)
  obtain ⟨h1c, h2c, hframe⟩ := (azim_master u0 u1 w1 w2).2.2
  obtain ⟨psi, r1, r2, h1v, h2v, hr1p, -⟩ :=
    hframe f1 f2 f3 hf (by rw [dist_eq_norm]; exact halign) hne.symm
  have hr1ne : r1 ≠ 0 := (hr1p hc1).ne'
  rcases hz with hz | hz
  · rw [hz, add_zero] at h2v
    refine p23_mem_affineSpan_triple u0 u1 w1 w2 (h2c - (r2 / r1) * h1c) (r2 / r1) ?_
    have h3 : w2 - u0 = (h2c - (r2 / r1) * h1c) • (u1 - u0) + (r2 / r1) • (w1 - u0) := by
      rw [h2v, h1v, smul_add, smul_add, smul_smul, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc,
        div_mul_cancel₀ _ hr1ne]; module
    rw [show w2 = w2 - u0 + u0 from (sub_add_cancel w2 u0).symm, h3]; abel
  · rw [hz, Real.cos_add_pi, Real.sin_add_pi] at h2v
    refine p23_mem_affineSpan_triple u0 u1 w1 w2 (h2c + (r2 / r1) * h1c) (-(r2 / r1)) ?_
    have h3 : w2 - u0 = (h2c + (r2 / r1) * h1c) • (u1 - u0) + (-(r2 / r1)) • (w1 - u0) := by
      rw [h2v, h1v, smul_add, smul_add, smul_smul, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc,
        show (-(r2 / r1)) * r1 = -r2 by field_simp [hr1ne]]; module
    rw [show w2 = w2 - u0 + u0 from (sub_add_cancel w2 u0).symm, h3]; abel

private theorem p23_affGt_pair_symm {u0 u1 w1 w2 v : V3}
    (hv : v ∈ affGt {u0, u1} {w1, w2}) : v ∈ affGt {u0, u1} {w2, w1} := by
  simpa only [Set.pair_comm w1 w2] using hv

theorem p23_affGt_sub_affGe (s t : Set V3) : affGt s t ⊆ affGe s t :=
  fun _ ⟨f, hfin, hsum, hpos, hone⟩ => ⟨f, hfin, hsum, fun w hw => (hpos w hw).le, hone⟩

private theorem p23_affGe_drop_zero {u0 u1 w1 w2 v : V3} {f : V3 → ℝ}
    {hfin : (({u0, u1} : Set V3) ∪ {w1, w2}).Finite}
    (hsum : v = ∑ z ∈ hfin.toFinset, f z • z) (hone : ∑ z ∈ hfin.toFinset, f z = 1)
    (hw1 : 0 ≤ f w1) (hw2z : f w2 = 0) : v ∈ affGe {u0, u1} {w1} := by
  have hfin1 : (({u0, u1} : Set V3) ∪ {w1}).Finite := Set.toFinite _
  have hsubF : hfin1.toFinset ⊆ hfin.toFinset := fun z hz =>
    hfin.mem_toFinset.mpr (by have := hfin1.mem_toFinset.mp hz; simp at this ⊢; tauto)
  have hzero : ∀ z ∈ hfin.toFinset, z ∉ hfin1.toFinset → f z = 0 := fun z hz1 hz2 => by
    have h1 := hfin.mem_toFinset.mp hz1
    have h2 : z ∉ ({u0, u1} : Set V3) ∪ {w1} := fun h => hz2 (hfin1.mem_toFinset.mpr h)
    have : z = w2 := by simp at h1 h2; tauto
    exact this ▸ hw2z
  refine ⟨f, hfin1,
    hsum.trans (Finset.sum_subset hsubF fun z h1 h2 => by simp [hzero z h1 h2]).symm,
    fun w hw => (Set.mem_singleton_iff.mp hw) ▸ hw1,
    (Finset.sum_subset hsubF fun z h1 h2 => hzero z h1 h2).trans hone⟩

private theorem p23_affGe_split {u0 u1 w1 w2 v : V3}
    (hv : v ∈ affGe {u0, u1} {w1, w2}) (h0 : ¬ (v ∈ affGt {u0, u1} {w1, w2})) :
    v ∈ affGe {u0, u1} {w1} ∨ v ∈ affGe {u0, u1} {w2} := by
  obtain ⟨f, hfin, hsum, hpos, hone⟩ := hv
  by_cases hp1 : 0 < f w1
  · by_cases hp2 : 0 < f w2
    · exact absurd ⟨f, hfin, hsum, fun w hw => by
        rcases (Set.mem_insert_iff).mp hw with rfl | h
        · exact hp1
        · exact (Set.mem_singleton_iff.mp h) ▸ hp2, hone⟩ h0
    · exact Or.inl (p23_affGe_drop_zero hsum hone hp1.le
        (le_antisymm (not_lt.mp hp2) (hpos w2 (by simp))))
  · have hfin' : (({u0, u1} : Set V3) ∪ {w2, w1}).Finite := Set.pair_comm w1 w2 ▸ hfin
    have hEq : hfin'.toFinset = hfin.toFinset := Finset.coe_injective
      (by simp [Set.pair_comm w1 w2])
    exact Or.inr (p23_affGe_drop_zero (hfin := hfin') (hEq ▸ hsum) (hEq ▸ hone)
      (hpos w2 (by simp)) (le_antisymm (not_lt.mp hp1) (hpos w1 (by simp))))

theorem p23_cap_sub_rconeGe2 {u0 u1 : V3} {r d a : ℝ}
    (h2 : 2 ≤ dist u0 u1) (hr1 : r ≤ 1) (hd : 0 < d) (hda : a ≤ d)
    (ha0 : 0 ≤ a) (_ha1 : a < 1) :
    grutotiConicCap u0 u1 r d ⊆ rconeGe u0 u1 a ∩ rconeGe u1 u0 a := by
  rintro x ⟨hxb, hxc⟩
  have hxb' : dist x u0 ≤ r := hxb
  have hxc' : (x - u0) ⬝ᵥ (u1 - u0) > dist x u0 * dist u1 u0 * d := hxc
  have hwn : ‖u1 - u0‖ = dist u0 u1 := (norm_sub_rev u1 u0).trans (dist_eq_norm u0 u1).symm
  have hwn' : ‖u1 - u0‖ = dist u1 u0 := hwn.trans (dist_comm u0 u1)
  have hpos : 0 < ‖u1 - u0‖ := by linarith
  have hX : ‖x - u0‖ ≤ 1 := (dist_eq_norm x u0).symm.trans_le (hxb'.trans hr1)
  refine ⟨(mul_le_mul_of_nonneg_left hda (mul_nonneg dist_nonneg dist_nonneg)).trans hxc'.le, ?_⟩
  show dist x u1 * dist u0 u1 * a ≤ (x - u1) ⬝ᵥ (u0 - u1)
  rw [← inner_eq_dot]
  have hxcw : 0 < inner ℝ (x - u0) (u1 - u0) :=
    (mul_nonneg (mul_nonneg dist_nonneg dist_nonneg) hd.le).trans_lt (inner_eq_dot _ _ ▸ hxc')
  have hwW : inner ℝ (u1 - u0) (u1 - u0) = ‖u1 - u0‖ * ‖u1 - u0‖ := real_inner_self_eq_norm_mul_norm _
  have hwWpos : 0 < inner ℝ (u1 - u0) (u1 - u0) := by rw [hwW]; positivity
  set t := inner ℝ (x - u0) (u1 - u0) / inner ℝ (u1 - u0) (u1 - u0)
  set y := u0 + t • (u1 - u0)
  have hAeq : inner ℝ (x - u0) (u1 - u0) = t * inner ℝ (u1 - u0) (u1 - u0) :=
    (div_mul_cancel₀ _ hwWpos.ne').symm
  have htpos : 0 < t := div_pos hxcw hwWpos
  have hdot : inner ℝ (x - y) (u1 - u0) = 0 := by
    rw [show x - y = (x - u0) - t • (u1 - u0) by simp only [y]; abel,
      inner_sub_left, real_inner_smul_left, ← hAeq, sub_self]
  have hny0 : ‖y - u0‖ = t * ‖u1 - u0‖ := by
    rw [show y - u0 = t • (u1 - u0) by simp only [y]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
  have py1 : ‖x - u0‖ ^ 2 = ‖y - u0‖ ^ 2 + ‖x - y‖ ^ 2 := by
    have hC : inner ℝ (y - u0) (x - y) = 0 := by
      rw [show y - u0 = t • (u1 - u0) by simp only [y]; abel, real_inner_smul_left, real_inner_comm, hdot, mul_zero]
    rw [show x - u0 = (y - u0) + (x - y) by abel, norm_add_pow_two_real, hC]; ring
  have py2 : ‖x - u1‖ ^ 2 = ‖y - u1‖ ^ 2 + ‖x - y‖ ^ 2 := by
    have hC2 : inner ℝ (y - u1) (x - y) = 0 := by
      rw [show y - u1 = (t - 1) • (u1 - u0) by simp only [y]; module,
        real_inner_smul_left, real_inner_comm, hdot, mul_zero]
    rw [show x - u1 = (y - u1) + (x - y) by abel, norm_add_pow_two_real, hC2]; ring
  have htu1 : t ≤ 1 := by
    have hcs := real_inner_le_norm (x - u0) (u1 - u0)
    rw [hAeq, hwW] at hcs; nlinarith
  have hYge : ‖x - u0‖ ≤ ‖x - u1‖ := by
    have htri := dist_triangle u0 x u1
    rw [dist_comm u0 x] at htri; rw [← dist_eq_norm, ← dist_eq_norm]; linarith [hxb'.trans hr1]
  have hYge2 : ‖y - u0‖ ^ 2 ≤ ‖y - u1‖ ^ 2 := by
    have hX2 : ‖x - u0‖ ^ 2 ≤ ‖x - u1‖ ^ 2 := by nlinarith [norm_nonneg (x - u0), norm_nonneg (x - u1)]
    linarith [py1, py2]
  have hsharp : a * ‖x - u0‖ < ‖y - u0‖ := by
    have h1 : ‖x - u0‖ * ‖u1 - u0‖ * a < t * (‖u1 - u0‖ * ‖u1 - u0‖) := by
      rw [← hwW, ← hAeq, inner_eq_dot, ← dist_eq_norm, hwn']
      exact (mul_le_mul_of_nonneg_left hda (mul_nonneg dist_nonneg dist_nonneg)).trans_lt hxc'
    rw [hny0]; nlinarith
  have hchain : a * ‖x - u1‖ ≤ ‖y - u1‖ := by
    have hsq1 : (a * ‖x - u0‖) ^ 2 < ‖y - u0‖ ^ 2 := by
      nlinarith [mul_nonneg ha0 (norm_nonneg (x - u0)), norm_nonneg (y - u0)]
    have hfin : (a * ‖x - u1‖) ^ 2 < ‖y - u1‖ ^ 2 := by
      have ha21 : 0 < 1 - a ^ 2 := by nlinarith
      nlinarith [py1, py2, hYge2]
    nlinarith [norm_nonneg (y - u1), mul_nonneg ha0 (norm_nonneg (x - u1))]
  have hdott : inner ℝ (x - u1) (u0 - u1) = ‖y - u1‖ * ‖u1 - u0‖ := by
    have hC3 : inner ℝ (x - y) (u0 - u1) = 0 := by
      rw [show u0 - u1 = -(u1 - u0) by abel, inner_neg_right, hdot, neg_zero]
    rw [show x - u1 = (y - u1) + (x - y) by abel, inner_add_left, hC3, add_zero,
      show y - u1 = (t - 1) • (u1 - u0) by simp only [y]; module,
      real_inner_smul_left, show u0 - u1 = -(u1 - u0) by abel, inner_neg_right, hwW,
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith : t - 1 ≤ 0)]
    ring
  change dist x u1 * dist u0 u1 * a ≤ inner ℝ (x - u1) (u0 - u1)
  rw [← hwn, hdott, dist_eq_norm]
  nlinarith [norm_nonneg (u1 - u0)]

theorem p23_vol_D_inter_affGe (u0 u1 w1 w2 : V3) (r d : ℝ)
    (_hr : 0 < r) (hd : 0 < d) (_hd1 : d < 1)
    (hc1 : ¬ Collinear3 u0 u1 w1) (hc2 : ¬ Collinear3 u0 u1 w2)
    (hpl : w2 ∉ (affineSpan ℝ ({u0, u1, w1} : Set V3))) :
    volume.real ((affGe {u0, u1} {w1, w2} : Set V3) ∩ grutotiConicCap u0 u1 r d)
      = volume.real (grutotiConicCap u0 u1 r d) * dihV u0 u1 w1 w2 / (2 * Real.pi) := by
  have hne : u0 ≠ u1 := fun h => hc1 (h ▸ collinear3_of_eq rfl)
  have hθ0 : azim u0 u1 w1 w2 ≠ 0 := fun h => hpl (p23_mem_plane_of_azim_eq hne hc1 hc2 (Or.inl h))
  have hθπ : azim u0 u1 w1 w2 ≠ Real.pi := fun h => hpl (p23_mem_plane_of_azim_eq hne hc1 hc2 (Or.inr h))
  set D := grutotiConicCap u0 u1 r d
  have hP1 : volume (D ∩ (affineSpan ℝ ({u0, u1, w1} : Set V3) : Set V3)) = 0 :=
    p23_coplanar_affineSpan_null (p23_coplanar_triple u0 u1 w1) Set.inter_subset_right
  have hP2 : volume (D ∩ (affineSpan ℝ ({u0, u1, w2} : Set V3) : Set V3)) = 0 :=
    p23_coplanar_affineSpan_null (p23_coplanar_triple u0 u1 w2) Set.inter_subset_right
  have hvol_eq : ∀ W : Set V3, (∀ z, z ∈ affGt {u0, u1} {w1, w2} ↔ z ∈ W) →
      volume.real ((affGe {u0, u1} {w1, w2} : Set V3) ∩ D) = volume.real (D ∩ W) := fun W hiff => by
    have hsub : D ∩ (affGe {u0, u1} {w1, w2} : Set V3) ⊆ (D ∩ W) ∪
        ((D ∩ (affineSpan ℝ ({u0, u1, w1} : Set V3))) ∪ (D ∩ (affineSpan ℝ ({u0, u1, w2} : Set V3)))) := by
      rintro z ⟨hzD, hzL⟩
      by_cases hzgt : z ∈ affGt {u0, u1} {w1, w2}
      · exact Or.inl ⟨hzD, (hiff z).mp hzgt⟩
      · rcases p23_affGe_split hzL hzgt with h | h
        · exact Or.inr (Or.inl ⟨hzD, p23_mem_affineSpan_of_affGe h⟩)
        · exact Or.inr (Or.inr ⟨hzD, p23_mem_affineSpan_of_affGe h⟩)
    have hAB : volume (D ∩ (affGe {u0, u1} {w1, w2} : Set V3)) ≤ volume (D ∩ W) := by
      have hBC0 : volume ((D ∩ (affineSpan ℝ ({u0, u1, w1} : Set V3))) ∪
          (D ∩ (affineSpan ℝ ({u0, u1, w2} : Set V3)))) = 0 :=
        le_antisymm ((measure_union_le _ _).trans (by rw [hP1, hP2, add_zero])) (by simp)
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hBC0, add_zero]))
    have hBA : volume (D ∩ W) ≤ volume (D ∩ (affGe {u0, u1} {w1, w2} : Set V3)) :=
      measure_mono fun z ⟨hzD, hzW⟩ => ⟨hzD, p23_affGt_sub_affGe _ _ ((hiff z).mpr hzW)⟩
    rw [Set.inter_comm, Measure.real_def, Measure.real_def, le_antisymm hAB hBA]
  rcases lt_or_ge (azim u0 u1 w1 w2) Real.pi with hθ | hθ
  · have hθpos : 0 < azim u0 u1 w1 w2 := (azim_nonneg u0 u1 w1 w2).lt_of_ne' hθ0
    have hw : wedge u0 u1 w1 w2 = affGt {u0, u1} {w1, w2} := wedge_eq_affGt hc1 hc2 hθpos hθ
    have hsame : volume.real (D ∩ wedge u0 u1 w1 w2) =
        volume.real D * azim u0 u1 w1 w2 / (2 * Real.pi) :=
      volumeConicCapWedge u0 u1 w1 w2 r d hd hc1 hc2
    rw [hvol_eq (wedge u0 u1 w1 w2) (fun z => by rw [hw]), hsame, azim_dihv_same hc1 hc2 hθ]
  · have hθ' : azim u0 u1 w2 w1 = 2 * Real.pi - azim u0 u1 w1 w2 := by
      simpa [hθ0] using AZIM_COMPL_EXT u0 u1 w1 w2
    have hθ'pos : 0 < azim u0 u1 w2 w1 := by linarith [azim_lt_two_pi u0 u1 w1 w2]
    have hθ'lt : azim u0 u1 w2 w1 < Real.pi := by linarith [hθ.lt_of_ne' hθπ]
    have hw : wedge u0 u1 w2 w1 = affGt {u0, u1} {w2, w1} := wedge_eq_affGt hc2 hc1 hθ'pos hθ'lt
    have hsame : volume.real (D ∩ wedge u0 u1 w2 w1) =
        volume.real D * azim u0 u1 w2 w1 / (2 * Real.pi) :=
      volumeConicCapWedge u0 u1 w2 w1 r d hd hc2 hc1
    rw [hvol_eq (wedge u0 u1 w2 w1) (fun z => by rw [hw]; exact ⟨p23_affGt_pair_symm, p23_affGt_pair_symm⟩),
      hsame, hθ', show 2 * Real.pi - azim u0 u1 w1 w2 = dihV u0 u1 w1 w2 by linarith [azim_dihv_compl hc1 hc2 hθ]]

/-! ## GT-3f lane: the k = 2/3/4 arm-closing kit (2026-10-08) -/

theorem p23_affGe_mem_affineSpan2 {u0 u1 w1 w2 v : V3}
    (hv : v ∈ affGe {u0, u1} {w1, w2}) :
    v ∈ (affineSpan ℝ ({u0, u1, w1, w2} : Set V3)) :=
  p23_affGe_sub_affineSpan (u0 := u0) (by simp) (fun _ h => by simp at h ⊢; tauto) hv

theorem p23_quartet_nondeg {u0 u1 w1 w2 : V3} {T : Set V3} (hu01 : u0 ≠ u1)
    (hT : T ⊆ (affineSpan ℝ ({u0, u1, w1, w2} : Set V3))) (hne : volume T ≠ 0) :
    ¬Collinear3 u0 u1 w1 ∧ ¬Collinear3 u0 u1 w2 ∧ w1 ≠ w2 ∧
      w2 ∉ (affineSpan ℝ ({u0, u1, w1} : Set V3)) := by
  have hcop : ¬ Coplanar ℝ ({u0, u1, w1, w2} : Set V3) := fun hcp =>
    hne (p23_coplanar_affineSpan_null hcp hT)
  have hcol_plane : ∀ {a b : V3}, Collinear3 u0 u1 a →
      a ∈ (affineSpan ℝ ({u0, u1, b} : Set V3) : Set V3) := fun {a b} hcl => by
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hu01.symm).mp hcl
    exact p23_mem_affineSpan_triple u0 u1 b a c 0 (by rw [show a = u0 + (a - u0) by abel, hc]; module)
  have hkill : w2 ∈ (affineSpan ℝ ({u0, u1, w1} : Set V3) : Set V3) → False :=
    fun hmem => hcop (Coplanar.subset (fun z hz => by
      rcases (by simpa using hz : z = u0 ∨ z = u1 ∨ z = w1 ∨ z = w2) with rfl | rfl | rfl | rfl
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact hmem) (p23_coplanar_affineSpan_triple u0 u1 w1))
  refine ⟨fun hcl => hcop (Coplanar.subset (fun z hz => by
      rcases (by simpa using hz : z = u0 ∨ z = u1 ∨ z = w1 ∨ z = w2) with rfl | rfl | rfl | rfl
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact hcol_plane hcl
      · exact mem_affineSpan (k := ℝ) (by simp)) (p23_coplanar_affineSpan_triple u0 u1 w2)),
    fun hcl => hkill (hcol_plane hcl),
    fun hww => hkill (hww ▸ mem_affineSpan (k := ℝ) (by simp)),
    hkill⟩

private theorem p23_angleMono {e v : V3} {t : ℝ} (hve : 0 < inner ℝ v e)
    (hu : t • e + v ≠ 0) (ht : t ≤ 0) :
    inner ℝ (t • e + v) e / ‖t • e + v‖ ≤ inner ℝ v e / ‖v‖ := by
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr fun h => by simp [h] at hve
  have hup : 0 < ‖t • e + v‖ := norm_pos_iff.mpr hu
  have hue : inner ℝ (t • e + v) e = inner ℝ v e + t * inner ℝ e e := by
    rw [inner_add_left, real_inner_smul_left]; ring
  have hDu : inner ℝ (t • e + v) (t • e + v) =
      inner ℝ v v + 2 * t * inner ℝ v e + t * t * inner ℝ e e := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm e v]; ring
  by_cases huepos : 0 < inner ℝ (t • e + v) e
  · have hcs : 0 ≤ inner ℝ e e * (‖v‖ * ‖v‖) - inner ℝ v e * inner ℝ v e := by
      have ⟨h1a, h1b⟩ := abs_le.mp (abs_real_inner_le_norm v e)
      rw [real_inner_self_eq_norm_mul_norm e]; nlinarith [norm_nonneg v, norm_nonneg e]
    have h2p : 0 < 2 * inner ℝ v e + t * inner ℝ e e := by linarith
    have hrhs : 0 ≤ (-t) * (2 * inner ℝ v e + t * inner ℝ e e) *
        (inner ℝ e e * (‖v‖ * ‖v‖) - inner ℝ v e * inner ℝ v e) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr ht) h2p.le) hcs
    have hkey : (inner ℝ v e * inner ℝ v e) * (‖t • e + v‖ * ‖t • e + v‖) -
        (inner ℝ v e + t * inner ℝ e e) * (inner ℝ v e + t * inner ℝ e e) * (‖v‖ * ‖v‖) =
        (-t) * (2 * inner ℝ v e + t * inner ℝ e e) *
          (inner ℝ e e * (‖v‖ * ‖v‖) - inner ℝ v e * inner ℝ v e) := by
      nlinarith [hDu, real_inner_self_eq_norm_mul_norm (t • e + v), real_inner_self_eq_norm_mul_norm v]
    have hfinal : (inner ℝ v e + t * inner ℝ e e) * ‖v‖ ≤ inner ℝ v e * ‖t • e + v‖ := by
      nlinarith [mul_nonneg hve.le (norm_nonneg (t • e + v)), mul_pos (hue ▸ huepos) hvp]
    rw [hue, div_le_iff₀ hup, div_mul_eq_mul_div, le_div_iff₀ hvp]; exact hfinal
  · exact ((div_le_iff₀ hup).mpr (by linarith)).trans (div_pos hve hvp).le

private theorem p23_fan_cap_sub_hull4 {u0 u1 w1 w2 : V3} {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d)
    (hc1 : ¬ Collinear3 u0 u1 w1) (hc2 : ¬ Collinear3 u0 u1 w2) (hw12 : w1 ≠ w2)
    (hface : ∀ z ∈ (affineSpan ℝ ({u1, w1, w2} : Set V3)), r ≤ dist u0 z)
    (hcone : ∀ z ∈ convexHull ℝ ({w1, w2} : Set V3), z ∉ rconeGt u0 u1 d)
    {x : V3} (hxfan : x ∈ affGe {u0, u1} {w1, w2})
    (hxcap : x ∈ grutotiConicCap u0 u1 r d) :
    x ∈ convexHull ℝ ({u0, u1, w1, w2} : Set V3) := by
  have hu01 : u0 ≠ u1 := fun h => hc1 (h ▸ collinear3_of_eq rfl)
  have hplane : u0 ∉ (affineSpan ℝ ({u1, w1, w2} : Set V3)) := fun hm => by
    have := hface u0 hm; rw [dist_self] at this; linarith
  have hu0w1 : u0 ≠ w1 := fun h => hplane (h ▸ mem_affineSpan (k := ℝ) (by simp))
  have hu0w2 : u0 ≠ w2 := fun h => hplane (h ▸ mem_affineSpan (k := ℝ) (by simp))
  have hu1w1 : u1 ≠ w1 := fun h => hc1 (h ▸ collinear3_pair_right rfl)
  have hu1w2 : u1 ≠ w2 := fun h => hc2 (h ▸ collinear3_pair_right rfl)
  obtain ⟨f, hfin, hsum, hfpos, hone⟩ := hxfan
  have hFeq : hfin.toFinset = ({u0, u1, w1, w2} : Finset V3) := Finset.ext fun z => by
    rw [hfin.mem_toFinset]; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hFeq] at hsum hone
  have hxv : x = f u0 • u0 + f u1 • u1 + f w1 • w1 + f w2 • w2 := by
    rw [hsum, show ({u0, u1, w1, w2} : Finset V3) = insert u0 (insert u1 (insert w1 {w2})) from rfl,
      Finset.sum_insert (by simp [hu01, hu0w1, hu0w2]), Finset.sum_insert (by simp [hu1w1, hu1w2]),
      Finset.sum_insert (by simp [hw12]), Finset.sum_singleton]; abel
  have hone4 : f u0 + f u1 + f w1 + f w2 = 1 := by
    rw [← hone, show ({u0, u1, w1, w2} : Finset V3) = insert u0 (insert u1 (insert w1 {w2})) from rfl,
      Finset.sum_insert (by simp [hu01, hu0w1, hu0w2]), Finset.sum_insert (by simp [hu1w1, hu1w2]),
      Finset.sum_insert (by simp [hw12]), Finset.sum_singleton]; ring
  have hs2p : 0 ≤ f w1 := hfpos w1 (by simp)
  have hs3p : 0 ≤ f w2 := hfpos w2 (by simp)
  have hxball : dist x u0 ≤ r := hxcap.1
  by_cases ht0 : 0 ≤ f u0
  · by_cases ht1 : 0 ≤ f u1
    · rw [CONVEX_HULL_4]; exact ⟨f u0, f u1, f w1, f w2, ht0, ht1, hs2p, hs3p, hone4, hxv⟩
    · have hcgt : dist x u0 * dist u1 u0 * d < inner ℝ (x - u0) (u1 - u0) := inner_eq_dot _ _ ▸ hxcap.2
      have hdotpos : 0 < inner ℝ (x - u0) (u1 - u0) :=
        (mul_nonneg (mul_nonneg dist_nonneg dist_nonneg) hd.le).trans_lt hcgt
      have hxu0ne : x - u0 ≠ 0 := fun h0 => by simp [h0] at hdotpos
      have hsub : x - u0 = f u1 • (u1 - u0) + f w1 • (w1 - u0) + f w2 • (w2 - u0) := by
        rw [hxv, show f u0 = 1 - (f u1 + f w1 + f w2) by linarith]; module
      have hB0 : 0 ≤ inner ℝ (u1 - u0) (u1 - u0) := real_inner_self_nonneg
      have haxis_contra : x - u0 = f u1 • (u1 - u0) → False := fun h => by
        rw [h, real_inner_smul_left] at hdotpos; nlinarith [not_le.mp ht1]
      rcases eq_or_lt_of_le (add_nonneg hs2p hs3p) with hl0 | hlampos
      · exact False.elim (haxis_contra (by
          rw [hsub, show f w1 = 0 by linarith, show f w2 = 0 by linarith]; simp))
      · set lam := f w1 + f w2
        set z : V3 := (f w1 / lam) • w1 + (f w2 / lam) • w2
        have hzconv : z ∈ convexHull ℝ ({w1, w2} : Set V3) := by
          rw [convexHull_pair]
          exact ⟨f w1 / lam, f w2 / lam, div_nonneg hs2p hlampos.le, div_nonneg hs3p hlampos.le,
            by rw [← add_div, div_self hlampos.ne'], rfl⟩
        have hsubz : x - u0 = f u1 • (u1 - u0) + lam • (z - u0) := by
          rw [hsub, show lam • (z - u0) = f w1 • (w1 - u0) + f w2 • (w2 - u0) by
            simp only [z, smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hlampos.ne', lam]; module]
          abel
        have hvdot : 0 < inner ℝ (lam • (z - u0)) (u1 - u0) := by
          have h2 : inner ℝ (x - u0) (u1 - u0) =
              f u1 * inner ℝ (u1 - u0) (u1 - u0) + inner ℝ (lam • (z - u0)) (u1 - u0) := by
            rw [hsubz, inner_add_left, real_inner_smul_left]
          nlinarith [not_le.mp ht1]
        have hmono := p23_angleMono (e := u1 - u0) (v := lam • (z - u0)) (t := f u1)
          hvdot (hsubz ▸ hxu0ne) (not_le.mp ht1).le
        have hscale : inner ℝ (lam • (z - u0)) (u1 - u0) / ‖lam • (z - u0)‖ =
            inner ℝ (z - u0) (u1 - u0) / ‖z - u0‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlampos, real_inner_smul_left,
            mul_div_mul_left _ _ hlampos.ne']
        have hcapdiv : dist u1 u0 * d < inner ℝ (x - u0) (u1 - u0) / ‖x - u0‖ := by
          rw [lt_div_iff₀ (norm_pos_iff.mpr hxu0ne), ← dist_eq_norm]; linarith
        by_cases hz0 : z - u0 = 0
        · exact False.elim (haxis_contra (by rw [hsubz, hz0]; simp))
        · have hznd : inner ℝ (z - u0) (u1 - u0) ≤ dist z u0 * dist u1 u0 * d :=
            (inner_eq_dot (z - u0) (u1 - u0)).symm ▸ not_lt.mp (hcone z hzconv)
          have hzdiv : inner ℝ (z - u0) (u1 - u0) / ‖z - u0‖ ≤ dist u1 u0 * d := by
            rw [div_le_iff₀ (norm_pos_iff.mpr hz0), ← dist_eq_norm]; linarith
          rw [← hsubz, hscale] at hmono; linarith
  · set s := 1 - f u0
    have hs1 : 1 < s := by linarith
    have hspos : 0 < s := by linarith
    set y : V3 := (f u1 / s) • u1 + (f w1 / s) • w1 + (f w2 / s) • w2
    have hyspan : y ∈ (affineSpan ℝ ({u1, w1, w2} : Set V3)) :=
      p23_mem_affineSpan_triple u1 w1 w2 y (f w1 / s) (f w2 / s) <| by
        have hc : (1 : ℝ) - f w1 / s - f w2 / s = f u1 / s := by field_simp [hspos.ne']; linarith
        simp only [y]; rw [show u1 + (f w1 / s) • (w1 - u1) + (f w2 / s) • (w2 - u1) =
          (1 - f w1 / s - f w2 / s) • u1 + (f w1 / s) • w1 + (f w2 / s) • w2 by module, hc]
    have hyx : x - u0 = s • (y - u0) := by
      have hfu0 : f u0 = 1 - s := by linarith
      simp only [y, smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hspos.ne', hxv, hfu0]; module
    have hdistxy : dist x u0 = s * dist u0 y := by
      rw [dist_eq_norm, hyx, norm_smul, Real.norm_eq_abs, abs_of_pos hspos, dist_eq_norm, norm_sub_rev]
    nlinarith [hface y hyspan]

theorem p23_hull_arm_eq {u0 u1 w1 w2 : V3} {r d : ℝ} {T : Set V3}
    (hr : 0 < r) (hd : 0 < d) (hd1 : d < 1) (hu01 : u0 ≠ u1)
    (hT : T = convexHull ℝ ({u0, u1, w1, w2} : Set V3))
    (hTnn : ¬ nullSet (T ∩ grutotiConicCap u0 u1 r d))
    (hface : ∀ z ∈ (affineSpan ℝ ({u1, w1, w2} : Set V3)), r ≤ dist u0 z)
    (hcone : ∀ z ∈ convexHull ℝ ({w1, w2} : Set V3), z ∉ rconeGt u0 u1 d) :
    volume.real (T ∩ grutotiConicCap u0 u1 r d)
      = volume.real (grutotiConicCap u0 u1 r d) * dihV u0 u1 w1 w2 / (2 * Real.pi) := by
  have hvolT : volume T ≠ 0 := fun h0 => hTnn (measure_mono_null Set.inter_subset_left h0)
  have hsub : T ⊆ (affineSpan ℝ ({u0, u1, w1, w2} : Set V3)) :=
    hT ▸ convexHull_min (subset_affineSpan ℝ _) (AffineSubspace.convex _)
  obtain ⟨hc1, hc2, hw12, hpl⟩ := p23_quartet_nondeg hu01 hsub hvolT
  have heq : T ∩ grutotiConicCap u0 u1 r d =
      (affGe {u0, u1} {w1, w2} : Set V3) ∩ grutotiConicCap u0 u1 r d :=
    le_antisymm
      (Set.inter_subset_inter (hT ▸ CONVEX_HULL_4_SUBSET_AFF_GE_2_2 u0 u1 w1 w2) subset_rfl)
      (fun _ ⟨hzL, hzD⟩ => ⟨hT ▸ p23_fan_cap_sub_hull4 hr hd hc1 hc2 hw12 hface hcone hzL hzD, hzD⟩)
  rw [heq, p23_vol_D_inter_affGe u0 u1 w1 w2 r d hr hd hd1 hc1 hc2 hpl]

theorem p23_elV0 {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : elV vl 0 = u0 := by
  have h := p23_hdV_eq_u0 hvl; cases vl <;> simpa [hdV, elV, List.headD] using h

theorem p23_elV1 {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : elV vl 1 = u1 := by
  have h := p23_hdTail_eq_u1 hvl
  rcases vl with _ | ⟨a, _ | ⟨b, t'⟩⟩ <;> simpa [hdV, elV, List.tail, List.headD] using h

end Kepler.Text
