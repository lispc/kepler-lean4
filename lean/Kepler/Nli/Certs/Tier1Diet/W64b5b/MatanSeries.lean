/-
Kepler.Nli.Tier1Diet.W64b5b.MatanSeries — Arithmetic, Half-Angle & Power-Series Bounds for `MatanCore`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.W64b5b.MatanCore
public import Kepler.Nli.Engines.LpCompact.CoreSoundL2Plus
public import Kepler.Nli.Core.MatanCalc

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

export Kepler.Nli.Core
  (lkB_hasDerivAt_artanh lkB_matan_neg_eq lkB_matan_zero
   lkB_matanD_monotoneOn lkB_matanDD_antitoneOn lkB_matanDD_continuousAt_zero)

open OxI (pS)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight tBox qrToQ FoldI pqiMem)
open Kepler.Nli.Engines.LpCompact (pFloorDiv pCeilDiv)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 2000000

/-! ## 1. Arithmetic & `pSqrt2` / `pSqrtPInt` Soundness -/

theorem ms_pS_pos_R : (0 : ℝ) < (pS : ℝ) := by norm_num [pS]
theorem ms_pS_pos_I : (0 : Int) < (pS : Int) := by decide
theorem ms_oxI_pS : (OxI.pS : Int) = (pS : Int) := rfl

theorem ms_pFloorDiv_le (a b : Int) (hb : 0 < b) :
    ((pFloorDiv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold pFloorDiv; rw [le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  have hmul : b * a.ediv b ≤ a := by change b * (a / b) ≤ a; linarith [Int.mul_ediv_add_emod a b, Int.emod_nonneg a (ne_of_gt hb)]
  linarith [show (b : ℝ) * (a.ediv b : ℝ) ≤ (a : ℝ) by exact_mod_cast hmul]

theorem ms_div_le_pCeilDiv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((pCeilDiv a b : Int) : ℝ) := by
  unfold pCeilDiv; rw [div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  have hmul : a ≤ b * (a + b - 1).ediv b := by change a ≤ b * ((a + b - 1) / b); linarith [Int.mul_ediv_add_emod (a + b - 1) b, Int.emod_lt_of_pos (a + b - 1) hb]
  linarith [show (a : ℝ) ≤ (b : ℝ) * ((a + b - 1).ediv b : ℝ) by exact_mod_cast hmul]

theorem ms_pFloor_le (a : Int) : ((OxI.pFloor a : Int) : ℝ) ≤ (a : ℝ) / (pS : ℝ) :=
  ms_pFloorDiv_le a (pS : Int) ms_pS_pos_I

theorem ms_div_le_pCeil (a : Int) : (a : ℝ) / (pS : ℝ) ≤ ((OxI.pCeil a : Int) : ℝ) := by
  have h := ms_pFloor_le (-a); simp only [Int.cast_neg, neg_div] at h
  change _ ≤ ((-OxI.pFloor (-a) : Int) : ℝ); rw [Int.cast_neg]; linarith

theorem ms_pqi_mem_iff {lo hi : Int} {v : ℝ} :
    pqiMem ⟨⟨lo⟩, ⟨hi⟩⟩ v ↔ (lo : ℝ) / (pS : ℝ) ≤ v ∧ v ≤ (hi : ℝ) / (pS : ℝ) := Iff.rfl

theorem ms_pqi_bounds {I : OxI.PQI} {v : ℝ} (h : pqiMem I v) :
    (I.lo.n : ℝ) / (pS : ℝ) ≤ v ∧ v ≤ (I.hi.n : ℝ) / (pS : ℝ) := h

theorem pSqrt2_mem : pqiMem pSqrt2 (Real.sqrt 2) := by
  unfold pSqrt2; rw [ms_pqi_mem_iff]; have hpS := ms_pS_pos_R
  constructor
  · rw [div_le_iff₀ hpS, ← Real.sqrt_sq hpS.le, ← Real.sqrt_mul (by norm_num), Real.le_sqrt (by norm_num) (by positivity)]; norm_num [pS]
  · rw [le_div_iff₀ hpS, ← Real.sqrt_sq hpS.le, ← Real.sqrt_mul (by norm_num), Real.sqrt_le_left (by norm_num)]; norm_num [pS]

theorem pSqrtPInt_sound {a slo shi : Int} (h : pSqrtPInt a = some (slo, shi)) :
    0 < a ∧ 0 < slo ∧
      (slo : ℝ) / (pS : ℝ) ≤ Real.sqrt ((a : ℝ) / (pS : ℝ)) ∧
      Real.sqrt ((a : ℝ) / (pS : ℝ)) ≤ (shi : ℝ) / (pS : ℝ) := by
  unfold pSqrtPInt at h
  by_cases ha : a ≤ 0
  · simp [ha] at h
  · push Not at ha
    simp only [decide_eq_false (not_le.mpr ha), Bool.false_eq_true, ↓reduceIte] at h
    set n := a * (OxI.pS : Int); set s0 := heronLoop n 14 (max 1 (a.ediv 2 + mHalf))
    set sl := if decide (s0 * s0 ≤ n) = true then s0 else s0 - 1
    set sh := if (sl * sl == n) = true then sl else sl + 1
    change (if (decide (0 < sl) && decide (sl * sl ≤ n) && decide (n ≤ sh * sh)) = true then some (sl, sh) else none) = some (slo, shi) at h
    split at h
    · rename_i hchk; injection h with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; obtain ⟨⟨hpos, hlo⟩, hhi⟩ := hchk
      have hpS := ms_pS_pos_R; have haR : (0 : ℝ) < a := by exact_mod_cast ha
      have hsloR : (0 : ℝ) < sl := by exact_mod_cast hpos
      have hshiR : (0 : ℝ) ≤ sh := by linarith [show (sl : ℝ) ≤ sh by exact_mod_cast (show sl ≤ sh by dsimp [sh]; split_ifs <;> omega)]
      have hloR : (sl : ℝ) * sl ≤ (a : ℝ) * pS := by simpa [ms_oxI_pS] using (show ((sl * sl : Int) : ℝ) ≤ ((a * (pS : Int) : Int) : ℝ) by exact_mod_cast hlo)
      have hhiR : (a : ℝ) * pS ≤ (sh : ℝ) * sh := by simpa [ms_oxI_pS] using (show ((a * (pS : Int) : Int) : ℝ) ≤ ((sh * sh : Int) : ℝ) by exact_mod_cast hhi)
      refine ⟨ha, hpos, ?_, ?_⟩
      · rw [Real.le_sqrt (div_nonneg hsloR.le hpS.le) (div_nonneg haR.le hpS.le), div_pow, sq, sq, div_le_div_iff₀ (mul_pos hpS hpS) hpS]; nlinarith
      · rw [Real.sqrt_le_left (div_nonneg hshiR hpS.le), div_pow, sq, sq, div_le_div_iff₀ hpS (mul_pos hpS hpS)]; nlinarith
    · cases h

/-! ## 2. Half-Angle Reduction Soundness (`halfAngleStep`, `halfAngle4`) -/

noncomputable def halfAngleG (u : ℝ) : ℝ := u / (1 + Real.sqrt (1 + u ^ 2))

theorem halfAngleG_pos {u : ℝ} (hu : 0 < u) : 0 < halfAngleG u := div_pos hu (by positivity)

theorem halfAngleG_lt_one {u : ℝ} (hu : 0 < u) : halfAngleG u < 1 := by
  unfold halfAngleG; rw [div_lt_one (by positivity)]
  have : u < Real.sqrt (1 + u ^ 2) := by rw [Real.lt_sqrt hu.le]; nlinarith
  linarith

theorem halfAngleG_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : halfAngleG a ≤ halfAngleG b := by
  unfold halfAngleG; have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (a * Real.sqrt (1 + b ^ 2)) ^ 2 ≤ (b * Real.sqrt (1 + a ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; nlinarith
  have hnn1 : 0 ≤ a * Real.sqrt (1 + b ^ 2) := by positivity
  have hnn2 : 0 ≤ b * Real.sqrt (1 + a ^ 2) := by positivity
  nlinarith [sq_nonneg (b * Real.sqrt (1 + a ^ 2) - a * Real.sqrt (1 + b ^ 2))]

theorem arctan_eq_two_mul_halfAngleG {u : ℝ} (hu : 0 < u) :
    Real.arctan u = 2 * Real.arctan (halfAngleG u) := by
  set g := halfAngleG u; set θ := Real.arctan g
  have hθ0 : 0 < θ := Real.arctan_pos.mpr (halfAngleG_pos hu)
  have hθ4 : θ < Real.pi / 4 := by rw [← Real.arctan_one]; exact Real.arctan_strictMono (halfAngleG_lt_one hu)
  have htan : Real.tan (2 * θ) = u := by
    rw [Real.tan_two_mul, Real.tan_arctan]
    have hs : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    have hden1 : 1 + Real.sqrt (1 + u ^ 2) ≠ 0 := by positivity
    have hden2 : 1 - g ^ 2 ≠ 0 := by
      dsimp only [g, halfAngleG]; rw [div_pow, ne_eq, sub_eq_zero]; intro heq
      rw [eq_div_iff (pow_ne_zero 2 hden1)] at heq; nlinarith [hs, Real.sqrt_nonneg (1 + u ^ 2)]
    rw [div_eq_iff hden2]; dsimp only [g, halfAngleG]; field_simp [hden1]; ring_nf; rw [hs]; ring
  rw [← htan, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)]

theorem halfAngleStep_sound {ulo uhi tlo thi : Int} {u : ℝ}
    (hstep : halfAngleStep ulo uhi = some (tlo, thi))
    (hlo : (ulo : ℝ) / (pS : ℝ) ≤ u) (hhi : u ≤ (uhi : ℝ) / (pS : ℝ)) :
    0 < tlo ∧ (tlo : ℝ) / (pS : ℝ) ≤ halfAngleG u ∧ halfAngleG u ≤ (thi : ℝ) / (pS : ℝ) := by
  unfold halfAngleStep at hstep
  by_cases hbad : ulo ≤ 0 ∨ uhi < ulo
  · rcases hbad with h | h <;> simp [h] at hstep
  · push Not at hbad; obtain ⟨hulo_pos, hle_u⟩ := hbad
    simp only [decide_eq_false (not_le.mpr hulo_pos), decide_eq_false (not_lt.mpr hle_u), Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hsq1 : pSqrtPInt ((OxI.pS : Int) + OxI.pCeil (ulo * ulo)) with
    | none => simp [hsq1] at hstep
    | some p1 => cases hsq2 : pSqrtPInt ((OxI.pS : Int) + OxI.pFloor (uhi * uhi)) with
      | none => simp [hsq1, hsq2] at hstep
      | some p2 =>
        rcases p1 with ⟨r1Lo, r1Hi⟩; rcases p2 with ⟨r2Lo, r2Hi⟩; rw [hsq1, hsq2] at hstep; dsimp only at hstep
        split at hstep; swap; cases hstep
        split at hstep; swap; cases hstep
        rename_i hden htchk; injection hstep with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hden htchk
        have hpS := ms_pS_pos_R
        have huloR : (0 : ℝ) < (ulo : ℝ) / pS := div_pos (by exact_mod_cast hulo_pos) hpS
        have huhiR : (0 : ℝ) < (uhi : ℝ) / pS := lt_of_lt_of_le huloR (div_le_div_of_nonneg_right (by exact_mod_cast hle_u) hpS.le)
        obtain ⟨_, _, _, hr1_ub⟩ := pSqrtPInt_sound hsq1; obtain ⟨_, _, hr2_lb, _⟩ := pSqrtPInt_sound hsq2
        have hrad1 : Real.sqrt (1 + ((ulo : ℝ) / pS) ^ 2) ≤ (r1Hi : ℝ) / pS := by
          refine le_trans (Real.sqrt_le_sqrt ?_) hr1_ub
          have hc := (div_le_iff₀ hpS).mp (ms_div_le_pCeil (ulo * ulo)); simp only [Int.cast_mul] at hc
          rw [Int.cast_add, add_div, ms_oxI_pS, Int.cast_natCast, div_self (ne_of_gt hpS), sq, ← mul_div_mul_comm]
          have : (ulo : ℝ) * ulo / (pS * pS) ≤ ((OxI.pCeil (ulo * ulo) : Int) : ℝ) / pS := by rw [div_le_div_iff₀ (mul_pos hpS hpS) hpS]; nlinarith
          linarith
        have hrad2 : (r2Lo : ℝ) / pS ≤ Real.sqrt (1 + ((uhi : ℝ) / pS) ^ 2) := by
          refine le_trans hr2_lb (Real.sqrt_le_sqrt ?_)
          have hf := (le_div_iff₀ hpS).mp (ms_pFloor_le (uhi * uhi)); simp only [Int.cast_mul] at hf
          rw [Int.cast_add, add_div, ms_oxI_pS, Int.cast_natCast, div_self (ne_of_gt hpS), sq, ← mul_div_mul_comm]
          have : ((OxI.pFloor (uhi * uhi) : Int) : ℝ) / pS ≤ (uhi : ℝ) * uhi / (pS * pS) := by rw [div_le_div_iff₀ hpS (mul_pos hpS hpS)]; nlinarith
          linarith
        have hgl : (pFloorDiv (ulo * (pS : Int)) ((pS : Int) + r1Hi) : ℝ) / pS ≤ halfAngleG ((ulo : ℝ) / pS) := by
          have hfl := div_le_div_of_nonneg_right (ms_pFloorDiv_le (ulo * (pS : Int)) ((pS : Int) + r1Hi) hden.2) hpS.le
          have h1 : (pFloorDiv (ulo * (pS : Int)) ((pS : Int) + r1Hi) : ℝ) / pS ≤ ((ulo : ℝ) / pS) / (1 + (r1Hi : ℝ) / pS) :=
            le_trans hfl (le_of_eq (by push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS]))
          exact le_trans h1 (div_le_div_of_nonneg_left huloR.le (by positivity) (by linarith))
        have hgu : halfAngleG ((uhi : ℝ) / pS) ≤ (pCeilDiv (uhi * (pS : Int)) ((pS : Int) + r2Lo) : ℝ) / pS := by
          have hcl := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (uhi * (pS : Int)) ((pS : Int) + r2Lo) hden.1) hpS.le
          have hden2 : (0 : ℝ) < 1 + (r2Lo : ℝ) / pS := by
            have := div_pos (show (0 : ℝ) < ((pS : Int) + r2Lo : Int) by exact_mod_cast hden.1) hpS
            push_cast at this; rwa [add_div, div_self (ne_of_gt hpS)] at this
          have h2 : halfAngleG ((uhi : ℝ) / pS) ≤ ((uhi : ℝ) / pS) / (1 + (r2Lo : ℝ) / pS) :=
            div_le_div_of_nonneg_left huhiR.le hden2 (by linarith)
          exact le_trans h2 (le_trans (le_of_eq (by push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS])) hcl)
        exact ⟨htchk.1, le_trans hgl (halfAngleG_mono huloR hlo), le_trans (halfAngleG_mono (lt_of_lt_of_le huloR hlo) hhi) hgu⟩

theorem halfAngle4_sound {slo shi ulo uhi : Int} {s : ℝ}
    (h4 : halfAngle4 slo shi = some (ulo, uhi))
    (hs_lo : (slo : ℝ) / (pS : ℝ) ≤ s) (hs_hi : s ≤ (shi : ℝ) / (pS : ℝ)) (hs_pos : 0 < s) :
    0 < ulo ∧ (16 : ℝ) * Real.arctan ((ulo : ℝ) / (pS : ℝ)) ≤ Real.arctan s ∧
      Real.arctan s ≤ (16 : ℝ) * Real.arctan ((uhi : ℝ) / (pS : ℝ)) := by
  unfold halfAngle4 at h4
  cases h1 : halfAngleStep slo shi with | none => simp [h1] at h4 | some p1 =>
  rcases p1 with ⟨u1l, u1h⟩; simp only [h1, Bind.bind, Option.bind] at h4
  cases h2 : halfAngleStep u1l u1h with | none => simp [h2] at h4 | some p2 =>
  rcases p2 with ⟨u2l, u2h⟩; simp only [h2] at h4
  cases h3 : halfAngleStep u2l u2h with | none => simp [h3] at h4 | some p3 =>
  rcases p3 with ⟨u3l, u3h⟩; simp only [h3] at h4
  obtain ⟨_, h1l, h1h⟩ := halfAngleStep_sound h1 hs_lo hs_hi
  obtain ⟨_, h2l, h2h⟩ := halfAngleStep_sound h2 h1l h1h
  obtain ⟨_, h3l, h3h⟩ := halfAngleStep_sound h3 h2l h2h
  obtain ⟨h4pos, h4l, h4h⟩ := halfAngleStep_sound h4 h3l h3h
  have hg1 := halfAngleG_pos hs_pos; have hg2 := halfAngleG_pos hg1; have hg3 := halfAngleG_pos hg2
  rw [show Real.arctan s = 16 * Real.arctan (halfAngleG (halfAngleG (halfAngleG (halfAngleG s)))) by
    rw [arctan_eq_two_mul_halfAngleG hs_pos, arctan_eq_two_mul_halfAngleG hg1,
        arctan_eq_two_mul_halfAngleG hg2, arctan_eq_two_mul_halfAngleG hg3]; ring]
  exact ⟨h4pos, mul_le_mul_of_nonneg_left (Real.arctan_mono h4l) (by norm_num),
    mul_le_mul_of_nonneg_left (Real.arctan_mono h4h) (by norm_num)⟩

/-! ## 3. Exact Finite Power-Series Remainder Bounds for `matan`, `matanD`, `matanDD` -/

theorem mvt_bounds_zero {f : ℝ → ℝ} {lo hi u : ℝ} (hu : 0 ≤ u)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (deriv f t) t) (hf0 : f 0 = 0)
    (hderiv_lo : ∀ t ∈ Set.Icc (0 : ℝ) u, lo ≤ deriv f t)
    (hderiv_hi : ∀ t ∈ Set.Icc (0 : ℝ) u, deriv f t ≤ hi) :
    lo * u ≤ f u ∧ f u ≤ hi * u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [hf0]
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hpos
      (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdiff t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    rw [hf0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hpos)] at hslope
    have h1 := hderiv_lo c (Set.Ioo_subset_Icc_self hc); have h2 := hderiv_hi c (Set.Ioo_subset_Icc_self hc)
    constructor <;> nlinarith

theorem mvt_nonneg_of_deriv_nonneg {f : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) u, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) (hf0 : f 0 = 0) :
    0 ≤ f u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · linarith
  · have h1 : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (deriv f t) t := fun t ht => let ⟨_, hd, _⟩ := hdiff t ht; by rwa [hd.deriv]
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hpos
      (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h1 t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    obtain ⟨_, hd, hnn⟩ := hdiff c (Set.Ioo_subset_Icc_self hc)
    rw [hd.deriv, hf0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hpos)] at hslope; nlinarith

theorem sum_geom_pos (N : ℕ) (t : ℝ) (ht : 1 - t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), t ^ k) = (1 - t ^ (N + 1)) / (1 - t) := by
  induction N with
  | zero => simp; field_simp [ht]
  | succ n ih => rw [Finset.sum_range_succ, ih]; field_simp [ht]; ring

theorem sum_geom_alt (N : ℕ) (t : ℝ) (ht : 1 + t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), (-t) ^ k) = (1 - (-t) ^ (N + 1)) / (1 + t) := by
  simpa [sub_neg_eq_add] using sum_geom_pos N (-t) (by simpa [sub_neg_eq_add] using ht)

theorem sum_dgeom_pos (N : ℕ) (t : ℝ) (ht : 1 - t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * t ^ k) =
      (1 - t ^ (N + 1) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t)) / (1 - t) ^ 2 := by
  induction N with
  | zero => simp; field_simp [ht]; ring
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp [ht]; ring

theorem sum_dgeom_alt (N : ℕ) (t : ℝ) (ht : 1 + t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (-t) ^ k) =
      (1 - (-t) ^ (N + 1) * (((N : ℝ) + 2) + ((N : ℝ) + 1) * t)) / (1 + t) ^ 2 := by
  have := sum_dgeom_pos N (-t) (by simpa [sub_neg_eq_add] using ht)
  convert this using 2 <;> ring

theorem sum_ddgeom_pos (N : ℕ) (t : ℝ) (ht : 1 - t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * t ^ k) =
      (2 - t ^ (N + 1) * (((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t +
        ((N : ℝ) + 2) * ((N : ℝ) + 1) * t ^ 2)) / (1 - t) ^ 3 := by
  induction N with
  | zero => simp; field_simp [ht]; ring
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp [ht]; ring

theorem sum_ddgeom_alt (N : ℕ) (t : ℝ) (ht : 1 + t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * (-t) ^ k) =
      (2 - (-t) ^ (N + 1) * (((N : ℝ) + 3) * ((N : ℝ) + 2) + 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t +
        ((N : ℝ) + 2) * ((N : ℝ) + 1) * t ^ 2)) / (1 + t) ^ 3 := by
  have := sum_ddgeom_pos N (-t) (by simpa [sub_neg_eq_add] using ht)
  convert this using 2 <;> ring

private theorem hasDerivAt_pow_term (c d : ℝ) (m : ℕ) (hm : 0 < m) (hd : d ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => c * s ^ m / (d * (m : ℝ))) (c * t ^ (m - 1) / d) t := by
  have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (((hasDerivAt_pow m t).const_mul c).div_const (d * (m : ℝ))).congr_deriv ?_
  field_simp [hd, hne]

private theorem hasDerivAt_pow_term1 (c : ℝ) (m : ℕ) (hm : 0 < m) (t : ℝ) :
    HasDerivAt (fun s : ℝ => c * s ^ m / (m : ℝ)) (c * t ^ (m - 1)) t := by
  simpa using hasDerivAt_pow_term c 1 m hm one_ne_zero t

theorem matan_pos_series_bounds {N : ℕ} (hN : Even N) {x : ℝ} (hx : 0 < x) :
    let S0 := ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * x ^ k / (2 * k + 1 : ℝ)
    let S1 := ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * x ^ k / (2 * k + 3 : ℝ)
    let S2 := ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * x ^ k / (2 * k + 5 : ℝ)
    (S0 - x ^ (N + 1) / (2 * (N + 1 : ℕ) + 1 : ℝ) ≤ matan x ∧ matan x ≤ S0) ∧
    (S1 ≤ matanD x ∧ matanD x ≤ S1 + ((N + 1 : ℕ) + 1 : ℝ) * x ^ (N + 1) / (2 * (N + 1 : ℕ) + 3 : ℝ)) ∧
    (S2 - ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * x ^ (N + 1) / (2 * (N + 1 : ℕ) + 5 : ℝ) ≤ matanDD x ∧ matanDD x ≤ S2) := by
  obtain ⟨m, rfl⟩ := hN; set N := m + m
  have hodd : (-1 : ℝ) ^ (N + 1) = -1 := by rw [show N + 1 = 2 * m + 1 by omega, pow_add, pow_mul]; norm_num
  set u := Real.sqrt x; have hu : 0 < u := Real.sqrt_pos.mpr hx; have hu2 : u ^ 2 = x := Real.sq_sqrt hx.le
  have hmat : matan x = Real.arctan u / u := by unfold matan; simp [ne_of_gt hx, hx, u]
  have hpow_u : ∀ k : ℕ, u ^ (2 * k) = x ^ k := fun k => by rw [pow_mul, hu2]
  have hneg_pow : ∀ (t : ℝ) (k : ℕ), (-(t ^ 2)) ^ k = (-1 : ℝ) ^ k * t ^ (2 * k) := fun t k => by rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  have hneg_N1 : ∀ t : ℝ, (-(t ^ 2)) ^ (N + 1) = -(t ^ 2) ^ (N + 1) := fun t => by rw [neg_eq_neg_one_mul, mul_pow, hodd]; ring
  refine ⟨?_, ?_, ?_⟩
  · let P0 : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1 : ℝ)
    have hP0_d : ∀ t : ℝ, HasDerivAt P0 (∑ k ∈ Finset.range (N + 1), (-(t ^ 2)) ^ k) t := fun t => by
      simpa [P0] using HasDerivAt.fun_sum fun k _ => by
        simpa [Nat.cast_add, Nat.cast_mul, hneg_pow] using hasDerivAt_pow_term1 ((-1 : ℝ) ^ k) (2 * k + 1) (by omega) t
    have hsub_nn : 0 ≤ P0 u - Real.arctan u := mvt_nonneg_of_deriv_nonneg (f := fun t => P0 t - Real.arctan t) hu.le (fun t _ =>
      ⟨_, (hP0_d t).sub (Real.hasDerivAt_arctan t), by
        rw [sum_geom_alt N (t ^ 2) (by positivity), hneg_N1,
            show (1 - -(t ^ 2) ^ (N + 1)) / (1 + t ^ 2) - 1 / (1 + t ^ 2) = (t ^ 2) ^ (N + 1) / (1 + t ^ 2) by field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring]; positivity⟩) (by simp [P0])
    have hlo_nn : 0 ≤ Real.arctan u - P0 u + u ^ (2 * (N + 1) + 1) / (2 * (N + 1 : ℕ) + 1 : ℝ) :=
      mvt_nonneg_of_deriv_nonneg (f := fun t => Real.arctan t - P0 t + t ^ (2 * (N + 1) + 1) / (2 * (N + 1 : ℕ) + 1 : ℝ)) hu.le (fun t _ =>
        ⟨_, ((Real.hasDerivAt_arctan t).sub (hP0_d t)).add (by simpa [Nat.cast_add, Nat.cast_mul] using hasDerivAt_pow_term1 1 (2 * (N + 1) + 1) (by omega) t), by
          rw [sum_geom_alt N (t ^ 2) (by positivity), hneg_N1,
              show 1 / (1 + t ^ 2) - (1 - -(t ^ 2) ^ (N + 1)) / (1 + t ^ 2) + t ^ (2 * (N + 1)) = t ^ 2 * (t ^ 2) ^ (N + 1) / (1 + t ^ 2) by
                rw [pow_mul]; field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring]; positivity⟩) (by simp [P0])
    have hP0_eq : P0 u = u * ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * x ^ k / (2 * k + 1 : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_succ, hpow_u]; ring
    rw [hmat, le_div_iff₀ hu, div_le_iff₀ hu]; rw [hP0_eq] at hsub_nn hlo_nn
    rw [show u ^ (2 * (N + 1) + 1) / (2 * (N + 1 : ℕ) + 1 : ℝ) = u * (x ^ (N + 1) / (2 * (N + 1 : ℕ) + 1 : ℝ)) by rw [pow_succ, hpow_u]; ring] at hlo_nn
    constructor <;> linarith
  · let H1 : ℝ → ℝ := fun t => t / (1 + t ^ 2) - Real.arctan t
    have hH1_d : ∀ t : ℝ, HasDerivAt H1 (-2 * t ^ 2 / (1 + t ^ 2) ^ 2) t := fun t =>
      (((hasDerivAt_id t).div ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)) (ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2))).sub (Real.hasDerivAt_arctan t)).congr_deriv (by
        simp only [Pi.add_apply, id_eq]; field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring)
    let P1 : ℝ → ℝ := fun t => 2 * ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * t ^ (2 * k + 3) / (2 * k + 3 : ℝ)
    have hP1_d : ∀ t : ℝ, HasDerivAt P1 (-2 * t ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (-(t ^ 2)) ^ k) t := fun t => by
      have hterm : ∀ k ∈ Finset.range (N + 1), HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * s ^ (2 * k + 3) / (2 * k + 3 : ℝ))
          (-t ^ 2 * (((k : ℝ) + 1) * (-(t ^ 2)) ^ k)) t := fun k _ => by
        have hd := hasDerivAt_pow_term1 ((-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1)) (2 * k + 3) (by omega) t
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hd
        refine hd.congr_deriv ?_
        rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, pow_add, hneg_pow, pow_succ]; ring
      exact ((HasDerivAt.fun_sum hterm).const_mul 2).congr_deriv (by rw [← Finset.mul_sum]; ring)
    have hge : 0 ≤ H1 u - P1 u := mvt_nonneg_of_deriv_nonneg (f := fun t => H1 t - P1 t) hu.le (fun t _ =>
      ⟨_, (hH1_d t).sub (hP1_d t), by
        rw [sum_dgeom_alt N (t ^ 2) (by positivity), hneg_N1,
            show -2 * t ^ 2 / (1 + t ^ 2) ^ 2 - -2 * t ^ 2 * ((1 - -(t ^ 2) ^ (N + 1) * (((N : ℝ) + 2) + ((N : ℝ) + 1) * t ^ 2)) / (1 + t ^ 2) ^ 2) =
              2 * t ^ 2 * (t ^ 2) ^ (N + 1) * (((N : ℝ) + 2) + ((N : ℝ) + 1) * t ^ 2) / (1 + t ^ 2) ^ 2 by field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring]; positivity⟩) (by simp [H1, P1])
    have hle : 0 ≤ P1 u - H1 u + 2 * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 3) / (2 * (N + 1 : ℕ) + 3 : ℝ) :=
      mvt_nonneg_of_deriv_nonneg (f := fun t => P1 t - H1 t + 2 * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 3) / (2 * (N + 1 : ℕ) + 3 : ℝ)) hu.le (fun t _ =>
        ⟨_, ((hP1_d t).sub (hH1_d t)).add (by
          have hd := hasDerivAt_pow_term1 (2 * ((N + 1 : ℕ) + 1 : ℝ)) (2 * (N + 1) + 3) (by omega) t
          have hsub : 2 * (N + 1) + 3 - 1 = 2 * (N + 1) + 2 := by omega
          rw [hsub] at hd; simpa [Nat.cast_add, Nat.cast_mul] using hd), by
          rw [sum_dgeom_alt N (t ^ 2) (by positivity), hneg_N1]
          rw [show -2 * t ^ 2 * ((1 - -(t ^ 2) ^ (N + 1) * (((N : ℝ) + 2) + ((N : ℝ) + 1) * t ^ 2)) / (1 + t ^ 2) ^ 2) - -2 * t ^ 2 / (1 + t ^ 2) ^ 2 +
                2 * ((N : ℝ) + 1 + 1) * t ^ (2 * (N + 1) + 2) =
                2 * ((t ^ 2) ^ (N + 1) * t ^ 2) * (((N : ℝ) + 3) * t ^ 2 + ((N : ℝ) + 2) * t ^ 4) / (1 + t ^ 2) ^ 2 by
                rw [show t ^ (2 * (N + 1) + 2) = (t ^ 2) ^ (N + 1) * t ^ 2 by rw [pow_add, pow_mul]]; field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring]; positivity⟩) (by simp [H1, P1])
    have hH1_eq : H1 u = 2 * u ^ 3 * matanD x := by rw [matanD_of_ne (ne_of_gt hx), hmat]; dsimp [H1]; rw [← hu2]; field_simp [ne_of_gt hu, show (1 : ℝ) + u ^ 2 ≠ 0 by positivity]
    have hP1_eq : P1 u = 2 * u ^ 3 * ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * x ^ k / (2 * k + 3 : ℝ) := by
      dsimp [P1]; rw [mul_assoc]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_add u (2 * k) 3, hpow_u]; ring
    have h2u3 : 0 < 2 * u ^ 3 := by positivity
    rw [hH1_eq, hP1_eq] at hge hle
    rw [show 2 * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 3) / (2 * (N + 1 : ℕ) + 3 : ℝ) = 2 * u ^ 3 * (((N + 1 : ℕ) + 1 : ℝ) * x ^ (N + 1) / (2 * (N + 1 : ℕ) + 3 : ℝ)) by rw [pow_add, hpow_u]; ring] at hle
    constructor <;> nlinarith
  · let H2 : ℝ → ℝ := fun t => 3 * Real.arctan t - t * (3 + 5 * t ^ 2) / (1 + t ^ 2) ^ 2
    have hH2_d : ∀ t : ℝ, HasDerivAt H2 (8 * t ^ 4 / (1 + t ^ 2) ^ 3) t := fun t => by
      have hnum : HasDerivAt (fun s : ℝ => s * (3 + 5 * s ^ 2)) (3 + 15 * t ^ 2) t :=
        ((hasDerivAt_id t).mul ((hasDerivAt_const t (3 : ℝ)).add ((hasDerivAt_pow 2 t).const_mul 5))).congr_deriv (by simp only [Pi.add_apply, id_eq]; ring)
      have hd2 : HasDerivAt (fun s : ℝ => (1 + s ^ 2) ^ 2) (4 * t * (1 + t ^ 2)) t :=
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)).pow 2).congr_deriv (by simp only [Pi.add_apply]; ring)
      exact (((Real.hasDerivAt_arctan t).const_mul 3).sub (hnum.div hd2 (by positivity))).congr_deriv (by field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring)
    let P2 : ℝ → ℝ := fun t => 4 * ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * t ^ (2 * k + 5) / (2 * k + 5 : ℝ)
    have hP2_d : ∀ t : ℝ, HasDerivAt P2 (4 * t ^ 4 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * (-(t ^ 2)) ^ k) t := fun t => by
      have hterm : ∀ k ∈ Finset.range (N + 1), HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * s ^ (2 * k + 5) / (2 * k + 5 : ℝ))
          (t ^ 4 * (((k : ℝ) + 2) * ((k : ℝ) + 1) * (-(t ^ 2)) ^ k)) t := fun k _ => by
        have hd := hasDerivAt_pow_term1 ((-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1)) (2 * k + 5) (by omega) t
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hd
        refine hd.congr_deriv ?_
        rw [show 2 * k + 5 - 1 = 2 * k + 4 by omega, pow_add, hneg_pow]; ring
      exact ((HasDerivAt.fun_sum hterm).const_mul 4).congr_deriv (by rw [← Finset.mul_sum]; ring)
    have hle : 0 ≤ P2 u - H2 u := mvt_nonneg_of_deriv_nonneg (f := fun t => P2 t - H2 t) hu.le (fun t _ =>
      ⟨_, (hP2_d t).sub (hH2_d t), by
        rw [sum_ddgeom_alt N (t ^ 2) (by positivity), hneg_N1,
            show 4 * t ^ 4 * ((2 - -(t ^ 2) ^ (N + 1) * (((N : ℝ) + 3) * ((N : ℝ) + 2) + 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 + ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2)) / (1 + t ^ 2) ^ 3) - 8 * t ^ 4 / (1 + t ^ 2) ^ 3 =
              4 * t ^ 4 * (t ^ 2) ^ (N + 1) * (((N : ℝ) + 3) * ((N : ℝ) + 2) + 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 + ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2) / (1 + t ^ 2) ^ 3 by
              field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring]; positivity⟩) (by simp [H2, P2])
    have hge : 0 ≤ H2 u - P2 u + 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 5) / (2 * (N + 1 : ℕ) + 5 : ℝ) :=
      mvt_nonneg_of_deriv_nonneg (f := fun t => H2 t - P2 t + 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 5) / (2 * (N + 1 : ℕ) + 5 : ℝ)) hu.le (fun t _ =>
        ⟨_, ((hH2_d t).sub (hP2_d t)).add (by
          have hd := hasDerivAt_pow_term1 (4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ)) (2 * (N + 1) + 5) (by omega) t
          have hsub : 2 * (N + 1) + 5 - 1 = 2 * (N + 1) + 4 := by omega
          rw [hsub] at hd; simpa [Nat.cast_add, Nat.cast_mul] using hd), by
          rw [sum_ddgeom_alt N (t ^ 2) (by positivity), hneg_N1]
          rw [show 8 * t ^ 4 / (1 + t ^ 2) ^ 3 - 4 * t ^ 4 * ((2 - -(t ^ 2) ^ (N + 1) * (((N : ℝ) + 3) * ((N : ℝ) + 2) + 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 + ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2)) / (1 + t ^ 2) ^ 3) +
                4 * ((N : ℝ) + 1 + 2) * ((N : ℝ) + 1 + 1) * t ^ (2 * (N + 1) + 4) =
                4 * ((t ^ 2) ^ (N + 1) * t ^ 4) * (((N : ℝ) + 3) * ((N : ℝ) + 4) * t ^ 2 + ((N : ℝ) + 2) * (2 * (N : ℝ) + 8) * t ^ 4 + ((N : ℝ) + 3) * ((N : ℝ) + 2) * t ^ 6) / (1 + t ^ 2) ^ 3 by
                rw [show t ^ (2 * (N + 1) + 4) = (t ^ 2) ^ (N + 1) * t ^ 4 by rw [pow_add, pow_mul]]; field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring]; positivity⟩) (by simp [H2, P2])
    have hH2_eq : H2 u = 4 * u ^ 5 * matanDD x := by rw [matanDD_of_ne (ne_of_gt hx), hmat]; dsimp [H2]; rw [← hu2]; field_simp [ne_of_gt hu, show (1 : ℝ) + u ^ 2 ≠ 0 by positivity]; ring
    have hP2_eq : P2 u = 4 * u ^ 5 * ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * x ^ k / (2 * k + 5 : ℝ) := by
      dsimp [P2]; rw [mul_assoc]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_add, hpow_u]; ring
    have h4u5 : 0 < 4 * u ^ 5 := by positivity
    rw [hH2_eq, hP2_eq] at hge hle
    rw [show 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 5) / (2 * (N + 1 : ℕ) + 5 : ℝ) =
      4 * u ^ 5 * (((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * x ^ (N + 1) / (2 * (N + 1 : ℕ) + 5 : ℝ)) by rw [pow_add, hpow_u]; ring] at hge
    constructor <;> nlinarith

theorem matan_neg_series_bounds (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let S0 := ∑ k ∈ Finset.range (N + 1), r ^ k / (2 * k + 1 : ℝ)
    let S1 := ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * r ^ k / (2 * k + 3 : ℝ)
    let S2 := ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * r ^ k / (2 * k + 5 : ℝ)
    (S0 ≤ matan (-r) ∧ matan (-r) ≤ S0 + r ^ (N + 1) / ((1 - r) * (2 * (N + 1 : ℕ) + 1 : ℝ))) ∧
    (-S1 - ((N + 1 : ℕ) + 1 : ℝ) * r ^ (N + 1) / ((1 - r) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ)) ≤ matanD (-r) ∧ matanD (-r) ≤ -S1) ∧
    (S2 ≤ matanDD (-r) ∧ matanDD (-r) ≤ S2 + ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * r ^ (N + 1) / ((1 - r) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ))) := by
  set u := Real.sqrt r; have hu0 : 0 < u := Real.sqrt_pos.mpr hr0; have hu2 : u ^ 2 = r := Real.sq_sqrt hr0.le
  have hu1 : u < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h1mr : 0 < 1 - r := by linarith
  have hpow_u : ∀ k : ℕ, u ^ (2 * k) = r ^ k := fun k => by rw [pow_mul, hu2]
  have hmat : matan (-r) = Real.artanh u / u := by have h := lkB_matan_neg_eq hu0 hu1; rwa [hu2] at h
  have ht_lt1 : ∀ t ∈ Set.Icc (0 : ℝ) u, t < 1 := fun _ ht => lt_of_le_of_lt ht.2 hu1
  have ht_gt_m1 : ∀ t ∈ Set.Icc (0 : ℝ) u, -1 < t := fun _ ht => by linarith [ht.1]
  have h1mt2_ge : ∀ t ∈ Set.Icc (0 : ℝ) u, 1 - r ≤ 1 - t ^ 2 := fun _ ht => by nlinarith [ht.1, ht.2, hu2]
  refine ⟨?_, ?_, ?_⟩
  · let P0 : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (N + 1), t ^ (2 * k + 1) / (2 * k + 1 : ℝ)
    have hP0_d : ∀ t : ℝ, HasDerivAt P0 (∑ k ∈ Finset.range (N + 1), (t ^ 2) ^ k) t := fun t => by
      simpa [P0] using HasDerivAt.fun_sum fun k _ => by
        simpa [Nat.cast_add, Nat.cast_mul, pow_mul] using hasDerivAt_pow_term1 1 (2 * k + 1) (by omega) t
    have hge : 0 ≤ Real.artanh u - P0 u := mvt_nonneg_of_deriv_nonneg (f := fun t => Real.artanh t - P0 t) hu0.le (fun t ht => by
      have hden : 0 < 1 - t ^ 2 := lt_of_lt_of_le h1mr (h1mt2_ge t ht)
      exact ⟨_, (lkB_hasDerivAt_artanh (ht_lt1 t ht) (ht_gt_m1 t ht)).sub (hP0_d t), by
        rw [sum_geom_pos N (t ^ 2) (ne_of_gt hden),
            show 1 / (1 - t ^ 2) - (1 - (t ^ 2) ^ (N + 1)) / (1 - t ^ 2) = (t ^ 2) ^ (N + 1) / (1 - t ^ 2) by field_simp [ne_of_gt hden]; ring]; positivity⟩) (by simp [P0])
    have hle : 0 ≤ P0 u - Real.artanh u + u ^ (2 * (N + 1) + 1) / ((1 - r) * (2 * (N + 1 : ℕ) + 1 : ℝ)) :=
      mvt_nonneg_of_deriv_nonneg (f := fun t => P0 t - Real.artanh t + t ^ (2 * (N + 1) + 1) / ((1 - r) * (2 * (N + 1 : ℕ) + 1 : ℝ))) hu0.le (fun t ht => by
        have hden : 0 < 1 - t ^ 2 := lt_of_lt_of_le h1mr (h1mt2_ge t ht)
        refine ⟨_, ((hP0_d t).sub (lkB_hasDerivAt_artanh (ht_lt1 t ht) (ht_gt_m1 t ht))).add (by
          simpa [Nat.cast_add, Nat.cast_mul] using hasDerivAt_pow_term 1 (1 - r) (2 * (N + 1) + 1) (by omega) (ne_of_gt h1mr) t), ?_⟩
        rw [sum_geom_pos N (t ^ 2) (ne_of_gt hden), ← pow_mul]
        have ht_nn : (0 : ℝ) ≤ t ^ (2 * (N + 1)) := by rw [pow_mul]; positivity
        have hdiv := div_le_div_of_nonneg_left ht_nn h1mr (h1mt2_ge t ht)
        rw [show (1 - t ^ (2 * (N + 1))) / (1 - t ^ 2) - 1 / (1 - t ^ 2) = -(t ^ (2 * (N + 1)) / (1 - t ^ 2)) by field_simp [ne_of_gt hden]; ring]; linarith) (by simp [P0])
    have hP0_eq : P0 u = u * ∑ k ∈ Finset.range (N + 1), r ^ k / (2 * k + 1 : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_succ, hpow_u]; ring
    rw [hmat, le_div_iff₀ hu0, div_le_iff₀ hu0]; rw [hP0_eq] at hge hle
    rw [show u ^ (2 * (N + 1) + 1) / ((1 - r) * (2 * (N + 1 : ℕ) + 1 : ℝ)) = u * (r ^ (N + 1) / ((1 - r) * (2 * (N + 1 : ℕ) + 1 : ℝ))) by rw [pow_succ, hpow_u]; ring] at hle
    constructor <;> linarith
  · let H1 : ℝ → ℝ := fun t => Real.artanh t - t / (1 - t ^ 2)
    have hH1_d : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt H1 (-2 * t ^ 2 / (1 - t ^ 2) ^ 2) t := fun t ht => by
      have hden : 1 - t ^ 2 ≠ 0 := ne_of_gt (lt_of_lt_of_le h1mr (h1mt2_ge t ht))
      exact ((lkB_hasDerivAt_artanh (ht_lt1 t ht) (ht_gt_m1 t ht)).sub ((hasDerivAt_id t).div ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)) hden)).congr_deriv (by
        simp only [Pi.sub_apply, id_eq]; field_simp [hden]; ring)
    let P1 : ℝ → ℝ := fun t => -2 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * t ^ (2 * k + 3) / (2 * k + 3 : ℝ)
    have hP1_d : ∀ t : ℝ, HasDerivAt P1 (-2 * t ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (t ^ 2) ^ k) t := fun t => by
      have hterm : ∀ k ∈ Finset.range (N + 1), HasDerivAt (fun s : ℝ => ((k : ℝ) + 1) * s ^ (2 * k + 3) / (2 * k + 3 : ℝ)) (t ^ 2 * (((k : ℝ) + 1) * (t ^ 2) ^ k)) t := fun k _ => by
        have hd := hasDerivAt_pow_term1 ((k : ℝ) + 1) (2 * k + 3) (by omega) t
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hd
        refine hd.congr_deriv ?_
        rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, pow_add, pow_mul]; ring
      exact ((HasDerivAt.fun_sum hterm).const_mul (-2)).congr_deriv (by rw [← Finset.mul_sum]; ring)
    have hle : 0 ≤ P1 u - H1 u := mvt_nonneg_of_deriv_nonneg (f := fun t => P1 t - H1 t) hu0.le (fun t ht => by
      have hden : 0 < 1 - t ^ 2 := lt_of_lt_of_le h1mr (h1mt2_ge t ht)
      exact ⟨_, (hP1_d t).sub (hH1_d t ht), by
        rw [sum_dgeom_pos N (t ^ 2) (ne_of_gt hden),
            show -2 * t ^ 2 * ((1 - (t ^ 2) ^ (N + 1) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2)) / (1 - t ^ 2) ^ 2) - -2 * t ^ 2 / (1 - t ^ 2) ^ 2 =
              2 * t ^ 2 * (t ^ 2) ^ (N + 1) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2) / (1 - t ^ 2) ^ 2 by field_simp [ne_of_gt hden]; ring]
        have : 0 ≤ ((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2 := by nlinarith [ht.1, ht_lt1 t ht]
        positivity⟩) (by simp [H1, P1])
    have hge : 0 ≤ H1 u - P1 u + 2 * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 3) / ((1 - r) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ)) :=
      mvt_nonneg_of_deriv_nonneg (f := fun t => H1 t - P1 t + 2 * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 3) / ((1 - r) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ))) hu0.le (fun t ht => by
        have hden : 0 < 1 - t ^ 2 := lt_of_lt_of_le h1mr (h1mt2_ge t ht)
        refine ⟨_, ((hH1_d t ht).sub (hP1_d t)).add (by
          have hd := hasDerivAt_pow_term (2 * ((N + 1 : ℕ) + 1 : ℝ)) ((1 - r) ^ 2) (2 * (N + 1) + 3) (by omega) (by positivity) t
          have hsub : 2 * (N + 1) + 3 - 1 = 2 * (N + 1) + 2 := by omega
          rw [hsub] at hd; simpa [Nat.cast_add, Nat.cast_mul] using hd), ?_⟩
        rw [sum_dgeom_pos N (t ^ 2) (ne_of_gt hden)]
        have htp : (t ^ 2) ^ (N + 1) * t ^ 2 = t ^ (2 * (N + 1) + 2) := by rw [← pow_mul, ← pow_add]
        have ht_nn : (0 : ℝ) ≤ t ^ (2 * (N + 1) + 2) := by rw [← htp]; positivity
        have hbd1 : 2 * t ^ (2 * (N + 1) + 2) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2) ≤ 2 * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 2) := by
          have : ((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2 ≤ ((N + 1 : ℕ) + 1 : ℝ) := by push_cast; nlinarith [sq_nonneg t]
          nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ht_nn)]
        have hdiv := le_trans (div_le_div_of_nonneg_right hbd1 (by positivity))
          (div_le_div_of_nonneg_left (mul_nonneg (by positivity) ht_nn) (by positivity) (by nlinarith [h1mt2_ge t ht, h1mr] : (1 - r) ^ 2 ≤ (1 - t ^ 2) ^ 2))
        rw [show -2 * t ^ 2 / (1 - t ^ 2) ^ 2 - -2 * t ^ 2 * ((1 - (t ^ 2) ^ (N + 1) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2)) / (1 - t ^ 2) ^ 2) =
          -(2 * t ^ (2 * (N + 1) + 2) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2) / (1 - t ^ 2) ^ 2) by rw [← htp]; field_simp [ne_of_gt hden]; ring]; push_cast at hdiv ⊢; linarith) (by simp [H1, P1])
    have hH1_eq : H1 u = 2 * u ^ 3 * matanD (-r) := by
      rw [matanD_of_ne (by linarith), hmat]; dsimp [H1]; rw [← hu2]
      field_simp [ne_of_gt hu0, show 1 - u ^ 2 ≠ 0 by rw [hu2]; linarith, show 1 + -(u ^ 2) ≠ 0 by rw [hu2]; linarith]; ring
    have hP1_eq : P1 u = 2 * u ^ 3 * (-(∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * r ^ k / (2 * k + 3 : ℝ))) := by
      dsimp [P1]; rw [mul_neg, neg_mul, neg_inj, mul_assoc]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_add u (2 * k) 3, hpow_u]; ring
    have h2u3 : 0 < 2 * u ^ 3 := by positivity
    rw [hH1_eq, hP1_eq] at hge hle
    rw [show 2 * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 3) / ((1 - r) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ)) =
      2 * u ^ 3 * (((N + 1 : ℕ) + 1 : ℝ) * r ^ (N + 1) / ((1 - r) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ))) by rw [pow_add, hpow_u]; ring] at hge
    constructor <;> nlinarith
  · let H2 : ℝ → ℝ := fun t => 3 * Real.artanh t - t * (3 - 5 * t ^ 2) / (1 - t ^ 2) ^ 2
    have hH2_d : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt H2 (8 * t ^ 4 / (1 - t ^ 2) ^ 3) t := fun t ht => by
      have hden : 1 - t ^ 2 ≠ 0 := ne_of_gt (lt_of_lt_of_le h1mr (h1mt2_ge t ht))
      have hnum : HasDerivAt (fun s : ℝ => s * (3 - 5 * s ^ 2)) (3 - 15 * t ^ 2) t :=
        ((hasDerivAt_id t).mul ((hasDerivAt_const t (3 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 5))).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
      have hd2 : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 2) (-4 * t * (1 - t ^ 2)) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).pow 2).congr_deriv (by simp only [Pi.sub_apply]; ring)
      exact (((lkB_hasDerivAt_artanh (ht_lt1 t ht) (ht_gt_m1 t ht)).const_mul 3).sub (hnum.div hd2 (pow_ne_zero 2 hden))).congr_deriv (by field_simp [hden]; ring)
    let P2 : ℝ → ℝ := fun t => 4 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * t ^ (2 * k + 5) / (2 * k + 5 : ℝ)
    have hP2_d : ∀ t : ℝ, HasDerivAt P2 (4 * t ^ 4 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * (t ^ 2) ^ k) t := fun t => by
      have hterm : ∀ k ∈ Finset.range (N + 1), HasDerivAt (fun s : ℝ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * s ^ (2 * k + 5) / (2 * k + 5 : ℝ))
          (t ^ 4 * (((k : ℝ) + 2) * ((k : ℝ) + 1) * (t ^ 2) ^ k)) t := fun k _ => by
        have hd := hasDerivAt_pow_term1 (((k : ℝ) + 2) * ((k : ℝ) + 1)) (2 * k + 5) (by omega) t
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hd
        refine hd.congr_deriv ?_
        rw [show 2 * k + 5 - 1 = 2 * k + 4 by omega, pow_add, pow_mul]; ring
      exact ((HasDerivAt.fun_sum hterm).const_mul 4).congr_deriv (by rw [← Finset.mul_sum]; ring)
    have hge : 0 ≤ H2 u - P2 u := mvt_nonneg_of_deriv_nonneg (f := fun t => H2 t - P2 t) hu0.le (fun t ht => by
      have hden : 0 < 1 - t ^ 2 := lt_of_lt_of_le h1mr (h1mt2_ge t ht)
      exact ⟨_, (hH2_d t ht).sub (hP2_d t), by
        rw [sum_ddgeom_pos N (t ^ 2) (ne_of_gt hden),
            show 8 * t ^ 4 / (1 - t ^ 2) ^ 3 - 4 * t ^ 4 * ((2 - (t ^ 2) ^ (N + 1) * (((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 + ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2)) / (1 - t ^ 2) ^ 3) =
              4 * t ^ 4 * (t ^ 2) ^ (N + 1) * (((N : ℝ) + 2) * ((N : ℝ) + 1) * (1 - t ^ 2) ^ 2 + 2 * ((N : ℝ) + 1) * (1 - t ^ 2) + 2) / (1 - t ^ 2) ^ 3 by
              field_simp [ne_of_gt hden]; ring]; positivity⟩) (by simp [H2, P2])
    have hle : 0 ≤ P2 u - H2 u + 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 5) / ((1 - r) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ)) :=
      mvt_nonneg_of_deriv_nonneg (f := fun t => P2 t - H2 t + 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 5) / ((1 - r) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ))) hu0.le (fun t ht => by
        have hden : 0 < 1 - t ^ 2 := lt_of_lt_of_le h1mr (h1mt2_ge t ht)
        refine ⟨_, ((hP2_d t).sub (hH2_d t ht)).add (by
          have hd := hasDerivAt_pow_term (4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ)) ((1 - r) ^ 3) (2 * (N + 1) + 5) (by omega) (by positivity) t
          have hsub : 2 * (N + 1) + 5 - 1 = 2 * (N + 1) + 4 := by omega
          rw [hsub] at hd; simpa [Nat.cast_add, Nat.cast_mul] using hd), ?_⟩
        rw [sum_ddgeom_pos N (t ^ 2) (ne_of_gt hden)]
        have htp : (t ^ 2) ^ (N + 1) * t ^ 4 = t ^ (2 * (N + 1) + 4) := by rw [← pow_mul, ← pow_add]
        have ht_nn : (0 : ℝ) ≤ t ^ (2 * (N + 1) + 4) := by rw [← htp]; positivity
        have hpl : ((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 + ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2 ≤
            ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) := by
          have ht2 : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_nonneg t, by nlinarith [ht.1, ht_lt1 t ht]⟩; push_cast
          have h1 := mul_le_mul_of_nonneg_left (by nlinarith [ht2.1, ht2.2] : (t ^ 2) ^ 2 ≤ t ^ 2) (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 2) * ((N : ℝ) + 1))
          have h2 := mul_le_mul_of_nonneg_right (by nlinarith : ((N : ℝ) + 2) * ((N : ℝ) + 1) ≤ 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1)) ht2.1
          nlinarith
        have hdiv := le_trans (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) ht_nn] :
            4 * t ^ (2 * (N + 1) + 4) * (((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 + ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2) ≤
            4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 4)) (by positivity))
          (div_le_div_of_nonneg_left (mul_nonneg (by positivity) ht_nn) (by positivity) (pow_le_pow_left₀ h1mr.le (h1mt2_ge t ht) 3))
        rw [show 4 * t ^ 4 * ((2 - (t ^ 2) ^ (N + 1) * (((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 + ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2)) / (1 - t ^ 2) ^ 3) - 8 * t ^ 4 / (1 - t ^ 2) ^ 3 =
          -(4 * t ^ (2 * (N + 1) + 4) * (((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 + ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2) / (1 - t ^ 2) ^ 3) by
          rw [← htp]; field_simp [ne_of_gt hden]; ring]; push_cast at hdiv ⊢; linarith) (by simp [H2, P2])
    have hH2_eq : H2 u = 4 * u ^ 5 * matanDD (-r) := by
      rw [matanDD_of_ne (by linarith), hmat]; dsimp [H2]; rw [← hu2]
      field_simp [ne_of_gt hu0, show 1 - u ^ 2 ≠ 0 by rw [hu2]; linarith, show 1 + -(u ^ 2) ≠ 0 by rw [hu2]; linarith]; ring
    have hP2_eq : P2 u = 4 * u ^ 5 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * r ^ k / (2 * k + 5 : ℝ) := by
      dsimp [P2]; rw [mul_assoc]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_add, hpow_u]; ring
    have h4u5 : 0 < 4 * u ^ 5 := by positivity
    rw [hH2_eq, hP2_eq] at hge hle
    rw [show 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 5) / ((1 - r) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ)) =
      4 * u ^ 5 * (((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * r ^ (N + 1) / ((1 - r) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ))) by rw [pow_add, hpow_u]; ring] at hle
    constructor <;> nlinarith

end Kepler.Nli.Tier1Diet.W64b5b
