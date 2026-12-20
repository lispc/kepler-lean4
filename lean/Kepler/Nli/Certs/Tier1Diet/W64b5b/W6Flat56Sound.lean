/-
Kepler.Nli.Tier1Diet.W64b5b.W6Flat56Sound — Mathlib-side Soundness for `W6Flat56Core`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.W64b5b.W6Flat56Core
public import Kepler.Nli.Core.MatanCalc
public import Kepler.Nli.Engines.LpCompact.FlatCoreSound
public import Kepler.Nli.Engines.RestCompact.Flat56SoundBase
public import Kepler.Nli.Engines.OxCompact.ShapeBank

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI
open Kepler.Text
open Kepler.Nli.Core (lkB_hasDerivAt_artanh lkB_matan_neg_eq lkB_matan_zero
  lkB_matanD_monotoneOn lkB_matanDD_antitoneOn lkB_matanDD_continuousAt_zero)
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 OxDebtCfg OxRootCond CompactLeaf CompactTree
  tBox qrToQ qrToQ_def qrVal qrVal_le qrVal_lt boxValidB boxSubB boxSubB_mem_cbox
  boxSplitLeft boxSplitRight checkOxRootB oxGenFCfg oxRootCond_of_checkOxRootB
  mkOxNodes mkOxNodes_eval checkCompactTree checkCompactTree_sound evalOxFunI evalOxFun6I
  evalOxFunI_eq_evalOxFun6I pi_bounds_real mm1_bounds_real mm2_bounds_real gchi0R gchi1R FoldI)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false

private theorem ms_pFloorDiv_le (a b : Int) (hb : 0 < b) :
    ((pFloorDiv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold pFloorDiv; rw [le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  have hmul : b * a.ediv b ≤ a := by
    change b * (a / b) ≤ a; linarith [Int.mul_ediv_add_emod a b, Int.emod_nonneg a (ne_of_gt hb)]
  linarith [show (b : ℝ) * (a.ediv b : ℝ) ≤ (a : ℝ) by exact_mod_cast hmul]

private theorem ms_div_le_pCeilDiv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((pCeilDiv a b : Int) : ℝ) := by
  unfold pCeilDiv; rw [div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  have hmul : a ≤ b * (a + b - 1).ediv b := by
    change a ≤ b * ((a + b - 1) / b); linarith [Int.mul_ediv_add_emod (a + b - 1) b, Int.emod_lt_of_pos (a + b - 1) hb]
  linarith [show (a : ℝ) ≤ (b : ℝ) * ((a + b - 1).ediv b : ℝ) by exact_mod_cast hmul]

private theorem mvt_nonneg_of_deriv_nonneg {f : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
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

private theorem sum_geom_pos (N : ℕ) (t : ℝ) (ht : 1 - t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), t ^ k) = (1 - t ^ (N + 1)) / (1 - t) := by
  induction N with
  | zero => simp; field_simp [ht]
  | succ n ih => rw [Finset.sum_range_succ, ih]; field_simp [ht]; ring

private theorem sum_geom_alt (N : ℕ) (t : ℝ) (ht : 1 + t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), (-t) ^ k) = (1 - (-t) ^ (N + 1)) / (1 + t) := by
  simpa [sub_neg_eq_add] using sum_geom_pos N (-t) (by simpa [sub_neg_eq_add] using ht)

private theorem sum_dgeom_pos (N : ℕ) (t : ℝ) (ht : 1 - t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * t ^ k) =
      (1 - t ^ (N + 1) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t)) / (1 - t) ^ 2 := by
  induction N with
  | zero => simp; field_simp [ht]; ring
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp [ht]; ring

private theorem sum_dgeom_alt (N : ℕ) (t : ℝ) (ht : 1 + t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (-t) ^ k) =
      (1 - (-t) ^ (N + 1) * (((N : ℝ) + 2) + ((N : ℝ) + 1) * t)) / (1 + t) ^ 2 := by
  have := sum_dgeom_pos N (-t) (by simpa [sub_neg_eq_add] using ht)
  convert this using 2 <;> ring

private theorem sum_ddgeom_pos (N : ℕ) (t : ℝ) (ht : 1 - t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * t ^ k) =
      (2 - t ^ (N + 1) * (((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t +
        ((N : ℝ) + 2) * ((N : ℝ) + 1) * t ^ 2)) / (1 - t) ^ 3 := by
  induction N with
  | zero => simp; field_simp [ht]; ring
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp [ht]; ring

private theorem sum_ddgeom_alt (N : ℕ) (t : ℝ) (ht : 1 + t ≠ 0) :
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

private theorem matan_pos_series_bounds {N : ℕ} (hN : Even N) {x : ℝ} (hx : 0 < x) :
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

private theorem matan_neg_series_bounds (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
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

/-! ## 1. `W6_Qitnpea` `FlatCoreV2` Soundness (`oxDebt_pos_of_qitFlat56`) -/

private noncomputable def w6_oxEvalLit7V2 (nd : OxI.NNode 6) : Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.a with
  | 0 => some (fun _ => Real.pi / 2)
  | 1 => some (fun _ => Real.pi / 4)
  | 2 => some (fun _ => 8 * mm1)
  | 3 => some (fun _ => 4 * mm1 / Real.pi)
  | 4 => some (fun _ => gchi0R)
  | 5 => some (fun _ => gchi1R)
  | _ => none

private theorem w6_foldI_evalOxFunI_eq_foldV2 :
    ∀ (nodes : List (OxI.NNode 6)) (acc : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI nodes acc = V2Sound.foldV2 w6_oxEvalLit7V2 nodes acc
  | [], _ => rfl
  | nd :: rest, acc => by
      have hstep : evalOxFunI acc nd = V2Sound.evalV2Fun w6_oxEvalLit7V2 acc nd := by
        rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
        match op with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 11 | 8 | 9 | 10 | _ + 12 => rfl
      simp only [FoldI, V2Sound.foldV2, hstep]
      cases V2Sound.evalV2Fun w6_oxEvalLit7V2 acc nd with
      | none => rfl
      | some f => exact w6_foldI_evalOxFunI_eq_foldV2 rest (f :: acc)

private theorem w6_siMem_pos_of_fqiMem {lo hi : Nat} {v : ℝ} (h : fqiMem ⟨lo, hi⟩ v) :
    V2Sound.siMem (.pos lo hi) v := by
  have hpS : (pS56 : ℝ) = (pSNat56 : ℝ) := by norm_num [pS56, pSNat56]
  unfold fqiMem at h; rw [hpS] at h; simpa [V2Sound.siMem] using h

private theorem w6_oxLit7S56_sound {box : SBox56} {b : CBox6}
    (nd : OxI.NNode 6) (R : SJet56) (fr : (Fin 6 → ℝ) → ℝ)
    (hR : oxLit7S56 nd = some R) (hF : w6_oxEvalLit7V2 nd = some fr) :
    V2Sound.SActiveEncl box b fr R := by
  rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
  unfold oxLit7S56 at hR; unfold w6_oxEvalLit7V2 at hF; dsimp only at hR hF
  match a with
  | 0 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (w6_siMem_pos_of_fqiMem Kepler.Nli.Engines.RestCompact.Flat56SoundAux.fPi2_mem)
  | 1 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (w6_siMem_pos_of_fqiMem Kepler.Nli.Engines.RestCompact.Flat56SoundAux.fPi4_mem)
  | 2 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (w6_siMem_pos_of_fqiMem Kepler.Nli.Engines.RestCompact.Flat56SoundAux.f8Mm1_mem)
  | 3 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (w6_siMem_pos_of_fqiMem Kepler.Nli.Engines.RestCompact.Flat56SoundAux.f4Mm1Pi_mem)
  | 4 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (w6_siMem_pos_of_fqiMem Kepler.Nli.Engines.RestCompact.Flat56SoundAux.fGchi0_mem)
  | 5 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (w6_siMem_pos_of_fqiMem Kepler.Nli.Engines.RestCompact.Flat56SoundAux.fGchi1_mem)
  | _ + 6 => cases hR

theorem checkQitLeafFlat56_sound {cfg : OxDebtCfg} {root : CBox6}
    (hroot : OxRootCond cfg root)
    {lf : CompactLeaf} (hchk : checkQitLeafFlat56 cfg root lf = true) :
    ∀ x, (CBox6.mk lf.lo lf.hi).mem x → 0 < oxGenFCfg cfg x := by
  unfold checkQitLeafFlat56 at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hsub, hval⟩, hok⟩ := hchk
  cases hr : sEvalRoot56 true oxLit7S56 (mkSBox56 ⟨lf.lo, lf.hi⟩) (mkOxNodes cfg lf.sig lf.s0 lf.s1 lf.s2 lf.s3) with
  | none => simp [hr] at hok
  | some r =>
    simp only [hr] at hok
    obtain ⟨ff, fs, hfoldF, heqF⟩ := mkOxNodes_eval hroot lf.sig lf.s0 lf.s1 lf.s2 lf.s3
    rw [← evalOxFunI_eq_evalOxFun6I, w6_foldI_evalOxFunI_eq_foldV2] at hfoldF
    have hAE := (V2Sound.sEvalRoot56_invPos_sound (V2Sound.mkSBox56_ok hval) w6_oxLit7S56_sound hfoldF hr).1
    intro x hx; rw [← heqF x (boxSubB_mem_cbox hsub hx)]; exact V2Sound.sSlackOk56_pos (V2Sound.mkSBox56_ok hval) hAE hok x hx

theorem oxDebt_pos_of_qitFlat56 (cfg : OxDebtCfg) (root : CBox6)
    (batches : List (List CompactLeaf)) (tree : CompactTree)
    (hrootB : checkOxRootB cfg root = true)
    (hbatches : ∀ b ∈ batches, checkQitBatchFlat56 cfg root b = true)
    (htree : checkCompactTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root tree = true) :
    ∀ x, root.mem x → 0 < oxGenFCfg cfg x := by
  have hroot := oxRootCond_of_checkOxRootB cfg root hrootB
  refine checkCompactTree_sound _ (fun idx hlt x hx => ?_) tree root htree
  have hmem : ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx] ∈
      batches.flatten.map (fun lf => CBox6.mk lf.lo lf.hi) := by simp
  obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
  obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
  rw [← hbox_eq] at hx
  exact checkQitLeafFlat56_sound hroot (List.all_eq_true.mp (hbatches b hb_mem) lf hlf_b) x hx

/-! ## 2. `2^-56` Arithmetic & `SI` Constants Soundness -/

private theorem w6_pSNat_pos_R : (0 : ℝ) < (pSNat56 : ℝ) := by norm_num [pSNat56]
private theorem w6_pS56_eq : (pS56 : ℝ) = (pSNat56 : ℝ) := by norm_num [pS56, pSNat56]

private theorem w6_shiftRight56_le (n : Nat) : ((n >>> 56 : Nat) : ℝ) ≤ (n : ℝ) / (pSNat56 : ℝ) := by
  rw [show n >>> 56 = n / pSNat56 by rw [Nat.shiftRight_eq_div_pow]; rfl, le_div_iff₀ w6_pSNat_pos_R]
  exact_mod_cast Nat.div_mul_le_self n pSNat56

private theorem w6_le_natCeilShift56 (n : Nat) : (n : ℝ) / (pSNat56 : ℝ) ≤ ((natCeilShift56 n : Nat) : ℝ) := by
  rw [div_le_iff₀ w6_pSNat_pos_R]
  cases n with
  | zero => simp [natCeilShift56]
  | succ m =>
    dsimp only [natCeilShift56]; rw [show Nat.shiftRight m 56 = m / pSNat56 by change m >>> 56 = _; rw [Nat.shiftRight_eq_div_pow]; rfl]
    have hlt : m + 1 ≤ (m / pSNat56 + 1) * pSNat56 := by
      have h1 := Nat.div_add_mod m pSNat56; have h2 := Nat.mod_lt m (by decide : 0 < pSNat56); nlinarith only [h1, h2]
    exact_mod_cast hlt

private theorem w6_natDiv_le (a b : Nat) (hb : 0 < b) : ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]; exact_mod_cast Nat.div_mul_le_self a b

private theorem w6_le_natCeilDiv (a b : Nat) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((natCeilDiv a b : Nat) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]; unfold natCeilDiv
  have hle : a ≤ ((a + b - 1) / b) * b := by
    have h1 : ((a + b - 1) / b) * b + (a + b - 1) % b = a + b - 1 := by rw [mul_comm]; exact Nat.div_add_mod _ _
    have h2 := Nat.mod_lt (a + b - 1) hb; omega
  exact_mod_cast hle

private theorem w6_shiftLeft56 (n : Nat) : ((n <<< 56 : Nat) : ℝ) = (n : ℝ) * (pSNat56 : ℝ) := by
  rw [Nat.shiftLeft_eq, show (2 ^ 56 : Nat) = pSNat56 by decide, Nat.cast_mul]

private theorem w6_natDivShift_le (a b : Nat) (hb : 0 < b) :
    (((a <<< 56) / b : Nat) : ℝ) / (pSNat56 : ℝ) ≤ ((a : ℝ) / (pSNat56 : ℝ)) / ((b : ℝ) / (pSNat56 : ℝ)) := by
  have hpS := w6_pSNat_pos_R; have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hfl := div_le_div_of_nonneg_right (w6_natDiv_le (a <<< 56) b hb) hpS.le
  rwa [show ((a <<< 56 : Nat) : ℝ) / (b : ℝ) / (pSNat56 : ℝ) = ((a : ℝ) / (pSNat56 : ℝ)) / ((b : ℝ) / (pSNat56 : ℝ)) by
    rw [w6_shiftLeft56]; field_simp [ne_of_gt hpS, ne_of_gt hbR]] at hfl

private theorem w6_le_natCeilDivShift (a b : Nat) (hb : 0 < b) :
    ((a : ℝ) / (pSNat56 : ℝ)) / ((b : ℝ) / (pSNat56 : ℝ)) ≤ ((natCeilDiv (a <<< 56) b : Nat) : ℝ) / (pSNat56 : ℝ) := by
  have hpS := w6_pSNat_pos_R; have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcl := div_le_div_of_nonneg_right (w6_le_natCeilDiv (a <<< 56) b hb) hpS.le
  rwa [show ((a <<< 56 : Nat) : ℝ) / (b : ℝ) / (pSNat56 : ℝ) = ((a : ℝ) / (pSNat56 : ℝ)) / ((b : ℝ) / (pSNat56 : ℝ)) by
    rw [w6_shiftLeft56]; field_simp [ne_of_gt hpS, ne_of_gt hbR]] at hcl

private theorem w6_pFloorDivScale_le (n d : Int) (hd : (0 : Int) < d) :
    (pFloorDiv (n * (pSNat56 : Int)) d : ℝ) / (pSNat56 : ℝ) ≤ ((n : ℝ) / (pSNat56 : ℝ)) / ((d : ℝ) / (pSNat56 : ℝ)) := by
  have hpS := w6_pSNat_pos_R; have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hfl := div_le_div_of_nonneg_right (ms_pFloorDiv_le (n * (pSNat56 : Int)) d hd) hpS.le
  rwa [show ((n * (pSNat56 : Int) : Int) : ℝ) / (d : ℝ) / (pSNat56 : ℝ) = ((n : ℝ) / (pSNat56 : ℝ)) / ((d : ℝ) / (pSNat56 : ℝ)) by
    push_cast; field_simp [ne_of_gt hpS, ne_of_gt hdR]] at hfl

private theorem w6_le_pCeilDivScale (n d : Int) (hd : (0 : Int) < d) :
    ((n : ℝ) / (pSNat56 : ℝ)) / ((d : ℝ) / (pSNat56 : ℝ)) ≤ (pCeilDiv (n * (pSNat56 : Int)) d : ℝ) / (pSNat56 : ℝ) := by
  have hpS := w6_pSNat_pos_R; have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hcl := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (n * (pSNat56 : Int)) d hd) hpS.le
  rwa [show ((n * (pSNat56 : Int) : Int) : ℝ) / (d : ℝ) / (pSNat56 : ℝ) = ((n : ℝ) / (pSNat56 : ℝ)) / ((d : ℝ) / (pSNat56 : ℝ)) by
    push_cast; field_simp [ne_of_gt hpS, ne_of_gt hdR]] at hcl

private theorem w6_siMem_intBoundsToSI {lo hi : Int} {v : ℝ}
    (hlo : (lo : ℝ) / (pSNat56 : ℝ) ≤ v) (hhi : v ≤ (hi : ℝ) / (pSNat56 : ℝ)) :
    V2Sound.siMem (intBoundsToSI lo hi) v := by
  have hord : lo ≤ hi := by exact_mod_cast (div_le_div_iff_of_pos_right w6_pSNat_pos_R).mp (le_trans hlo hhi)
  cases lo with
  | ofNat a =>
    cases hi with
    | ofNat b =>
      cases a with
      | zero =>
        cases b with
        | zero =>
          rw [show intBoundsToSI (Int.ofNat 0) (Int.ofNat 0) = .zero from rfl]
          change v = 0; simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_div] at hlo hhi; linarith
        | succ b' =>
          rw [show intBoundsToSI (Int.ofNat 0) (Int.ofNat (b' + 1)) = .pos 0 (b' + 1) from rfl]
          dsimp only [V2Sound.siMem]; simpa [Int.ofNat_eq_natCast] using And.intro hlo hhi
      | succ a' =>
        rw [show intBoundsToSI (Int.ofNat (a' + 1)) (Int.ofNat b) = .pos (a' + 1) b from rfl]
        dsimp only [V2Sound.siMem]; simpa [Int.ofNat_eq_natCast] using And.intro hlo hhi
    | negSucc b => simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hord; omega
  | negSucc a =>
    cases hi with
    | ofNat b =>
      dsimp only [intBoundsToSI, V2Sound.siMem]
      simp only [Int.cast_negSucc, Int.ofNat_eq_natCast, neg_div] at hlo hhi ⊢; push_cast at hlo ⊢; exact ⟨by linarith, hhi⟩
    | negSucc b =>
      dsimp only [intBoundsToSI, V2Sound.siMem]
      simp only [Int.cast_negSucc, neg_div] at hlo hhi ⊢; push_cast at hlo hhi ⊢; exact ⟨by linarith, by linarith⟩

private theorem w6_siToFQI_mem {I : SI} {v : ℝ} (h : V2Sound.siMem I v) :
    ((siToFQI I).lo : ℝ) / (pSNat56 : ℝ) ≤ v ∧ v ≤ ((siToFQI I).hi : ℝ) / (pSNat56 : ℝ) := by
  cases I with
  | zero => simp only [siToFQI, fqiZero, V2Sound.siMem, Int.cast_zero, zero_div] at h ⊢; exact ⟨h.ge, h.le⟩
  | pos _ _ => simpa [siToFQI, V2Sound.siMem, Int.ofNat_eq_natCast] using h
  | neg _ _ => dsimp only [siToFQI, V2Sound.siMem] at h ⊢; simpa only [Int.negOfNat_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast, neg_div] using h
  | mix _ _ => dsimp only [siToFQI, V2Sound.siMem] at h ⊢; simpa only [Int.negOfNat_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast, neg_div] using h

private theorem siMem_siTwo56W6 : V2Sound.siMem siTwo56W6 2 := by dsimp [V2Sound.siMem, siTwo56W6, pSNat56]; norm_num
private theorem siMem_siFour56W6 : V2Sound.siMem siFour56W6 4 := by dsimp [V2Sound.siMem, siFour56W6, pSNat56]; norm_num
private theorem siMem_siHalf56W6 : V2Sound.siMem siHalf56W6 (1 / 2) := by dsimp [V2Sound.siMem, siHalf56W6, halfNat56, pSNat56]; norm_num
private theorem siMem_siQtr56W6 : V2Sound.siMem siQtr56W6 (1 / 4) := by dsimp [V2Sound.siMem, siQtr56W6, qtrNat56, pSNat56]; norm_num
private theorem siMem_siOne12_56 : V2Sound.siMem siOne12_56 (1 / 12) := by dsimp [V2Sound.siMem, siOne12_56, pSNat56]; norm_num
private theorem siMem_siOne125_56 : V2Sound.siMem siOne125_56 (1 / 125) := by dsimp [V2Sound.siMem, siOne125_56, pSNat56]; norm_num
private theorem siMem_siTwo125_56 : V2Sound.siMem siTwo125_56 (2 / 125) := by dsimp [V2Sound.siMem, siTwo125_56, pSNat56]; norm_num
private theorem siMem_si252_56 : V2Sound.siMem si252_56 (63 / 25) := by dsimp [V2Sound.siMem, si252_56, pSNat56]; norm_num

private theorem siMem_siSqrt2_56 : V2Sound.siMem siSqrt2_56 (Real.sqrt 2) := by
  dsimp only [V2Sound.siMem, siSqrt2_56]; have hpS := w6_pSNat_pos_R
  exact ⟨by rw [div_le_iff₀ hpS, ← Real.sqrt_sq hpS.le, ← Real.sqrt_mul (by norm_num), Real.le_sqrt (by norm_num) (by positivity)]; norm_num [pSNat56],
         by rw [le_div_iff₀ hpS, ← Real.sqrt_sq hpS.le, ← Real.sqrt_mul (by norm_num), Real.sqrt_le_left (by norm_num)]; norm_num [pSNat56]⟩

private theorem siMem_siSqrt2Half_56 : V2Sound.siMem siSqrt2Half_56 (Real.sqrt 2 * (1 / 2)) := by
  dsimp only [V2Sound.siMem, siSqrt2Half_56]
  have h := siMem_siSqrt2_56; dsimp only [V2Sound.siMem, siSqrt2_56] at h
  norm_num [pSNat56] at h ⊢; exact ⟨by linarith, by linarith⟩

private theorem siMem_siTwoMm1Pi_56 : V2Sound.siMem siTwoMm1Pi_56 ((4 * mm1 / Real.pi) * (1 / 2)) := by
  dsimp only [V2Sound.siMem, siTwoMm1Pi_56]
  obtain ⟨hpl, hph⟩ := pi_bounds_real; obtain ⟨hm1l, hm1h⟩ := mm1_bounds_real
  have hpi : (0 : ℝ) < Real.pi := by linarith
  rw [show (4 * mm1 / Real.pi) * (1 / 2) = 2 * mm1 / Real.pi by ring, le_div_iff₀ hpi, div_le_iff₀ hpi]
  exact ⟨by norm_num [pSNat56]; nlinarith only [hph, hm1l], by norm_num [pSNat56]; nlinarith only [hpl, hm1h]⟩

private theorem siMem_siGchi1_56 : V2Sound.siMem siGchi1_56 gchi1R := by
  dsimp only [V2Sound.siMem, siGchi1_56]
  obtain ⟨hpl, hph⟩ := pi_bounds_real; obtain ⟨hm2l, hm2h⟩ := mm2_bounds_real
  have hpi : (0 : ℝ) < Real.pi := by linarith
  rw [show gchi1R = (200 * mm2 / 13) / Real.pi by unfold gchi1R; ring, le_div_iff₀ hpi, div_le_iff₀ hpi]
  exact ⟨by norm_num [pSNat56]; nlinarith only [hph, hm2l], by norm_num [pSNat56]; nlinarith only [hpl, hm2h]⟩

/-! ## 3. `natSqrt56`, `siMatanPt56`, `siMatanInterval56`, `sMatanJet56` Soundness -/

private theorem natSqrt56Check_sound {v s1 slo shi : Nat} (h : natSqrt56Check v s1 = some (slo, shi)) :
    0 < slo ∧ slo * slo ≤ v ∧ v ≤ shi * shi := by
  have aux : ∀ a b : Nat,
      (if decide (0 < a) && decide (a * a ≤ v) && decide (v ≤ b * b) then some (a, b) else none) = some (slo, shi) →
      0 < slo ∧ slo * slo ≤ v ∧ v ≤ shi * shi := fun a b hab => by
    split at hab
    · rename_i hc; injection hab with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · cases hab
  exact aux _ _ h

private theorem natSqrt56_sound {x slo shi : Nat} (h : natSqrt56 x = some (slo, shi)) :
    0 < x ∧ 0 < slo ∧
      (slo : ℝ) / (pSNat56 : ℝ) ≤ Real.sqrt ((x : ℝ) / (pSNat56 : ℝ)) ∧
      Real.sqrt ((x : ℝ) / (pSNat56 : ℝ)) ≤ (shi : ℝ) / (pSNat56 : ℝ) := by
  unfold natSqrt56 at h
  by_cases hx : x = 0
  · simp [hx] at h
  · have hx_pos : 0 < x := Nat.pos_of_ne_zero hx
    simp only [beq_iff_eq, hx, ↓reduceIte] at h
    obtain ⟨hslo_pos, hlo, hhi⟩ := natSqrt56Check_sound h
    have hpS := w6_pSNat_pos_R
    have hloR : (slo : ℝ) * slo ≤ (x : ℝ) * pSNat56 := by rw [← w6_shiftLeft56 x]; exact_mod_cast hlo
    have hhiR : (x : ℝ) * pSNat56 ≤ (shi : ℝ) * shi := by rw [← w6_shiftLeft56 x]; exact_mod_cast hhi
    refine ⟨hx_pos, hslo_pos, ?_, ?_⟩
    · rw [Real.le_sqrt (by positivity) (by positivity), div_pow, sq, sq, div_le_div_iff₀ (mul_pos hpS hpS) hpS]; nlinarith only [hloR, hpS]
    · rw [Real.sqrt_le_left (by positivity), div_pow, sq, sq, div_le_div_iff₀ hpS (mul_pos hpS hpS)]; nlinarith only [hhiR, hpS]

private theorem natMulShift_le {a b : Nat} {x y : ℝ}
    (hax : (a : ℝ) / (pSNat56 : ℝ) ≤ x) (hby : (b : ℝ) / (pSNat56 : ℝ) ≤ y) :
    (((a * b) >>> 56 : Nat) : ℝ) / (pSNat56 : ℝ) ≤ x * y := by
  have hpS := w6_pSNat_pos_R
  have hf := div_le_div_of_nonneg_right (w6_shiftRight56_le (a * b)) hpS.le
  rw [show (((a * b : Nat) : ℝ) / pSNat56) / pSNat56 = (a / pSNat56) * (b / pSNat56) by push_cast; field_simp [ne_of_gt hpS]] at hf
  exact le_trans hf (mul_le_mul hax hby (by positivity) (le_trans (by positivity) hax))

private theorem le_natMulCeilShift {a b : Nat} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxa : x ≤ (a : ℝ) / (pSNat56 : ℝ)) (hyb : y ≤ (b : ℝ) / (pSNat56 : ℝ)) :
    x * y ≤ ((natCeilShift56 (a * b) : Nat) : ℝ) / (pSNat56 : ℝ) := by
  have hpS := w6_pSNat_pos_R
  have hc := div_le_div_of_nonneg_right (w6_le_natCeilShift56 (a * b)) hpS.le
  rw [show (((a * b : Nat) : ℝ) / pSNat56) / pSNat56 = (a / pSNat56) * (b / pSNat56) by push_cast; field_simp [ne_of_gt hpS]] at hc
  exact le_trans (mul_le_mul hxa hyb hy (le_trans hx hxa)) hc

private theorem natDiv_term_le {p m d : Nat} {val : ℝ} (hd : 0 < d) (hval : (p : ℝ) / (pSNat56 : ℝ) ≤ val) :
    (((p * m) / d : Nat) : ℝ) / (pSNat56 : ℝ) ≤ (m : ℝ) * val / (d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := div_le_div_of_nonneg_right (w6_natDiv_le (p * m) d hd) w6_pSNat_pos_R.le
  rw [show ((p * m : Nat) : ℝ) / d / pSNat56 = (m : ℝ) * ((p : ℝ) / pSNat56) / d by push_cast; ring] at h1
  exact le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hval (Nat.cast_nonneg m)) hdR.le)

private theorem term_le_natCeilDiv {p m d : Nat} {val : ℝ} (hd : 0 < d) (hval : val ≤ (p : ℝ) / (pSNat56 : ℝ)) :
    (m : ℝ) * val / (d : ℝ) ≤ ((natCeilDiv (p * m) d : Nat) : ℝ) / (pSNat56 : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := div_le_div_of_nonneg_right (w6_le_natCeilDiv (p * m) d hd) w6_pSNat_pos_R.le
  rw [show ((p * m : Nat) : ℝ) / d / pSNat56 = (m : ℝ) * ((p : ℝ) / pSNat56) / d by push_cast; ring] at h1
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hval (Nat.cast_nonneg m)) hdR.le) h1

private theorem sum_range_shift (r k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (r + 1), f (k + j) = f k + ∑ j ∈ Finset.range r, f (k + 1 + j) := by
  rw [Finset.sum_range_succ', add_comm]; congr 1
  exact Finset.sum_congr rfl fun x _ => by simp only [add_assoc, add_comm 1 x]

private theorem int_add_div56 (a b : Int) : ((a + b : Int) : ℝ) / (pSNat56 : ℝ) = (a : ℝ) / pSNat56 + (b : ℝ) / pSNat56 := by push_cast; ring
private theorem int_sub_div56 (a b : Int) : ((a - b : Int) : ℝ) / (pSNat56 : ℝ) = (a : ℝ) / pSNat56 - (b : ℝ) / pSNat56 := by push_cast; ring

private theorem matanPosSeries56_inv (x : Nat) :
    ∀ (rem k plo phi : Nat) (flo fhi fplo fphi fpplo fpphi : Int),
      let xr : ℝ := (x : ℝ) / (pSNat56 : ℝ)
      (plo : ℝ) / (pSNat56 : ℝ) ≤ xr ^ k → xr ^ k ≤ (phi : ℝ) / (pSNat56 : ℝ) →
      let res := matanPosSeries56 x rem k plo phi flo fhi fplo fphi fpplo fpphi
      let s0 := ∑ j ∈ Finset.range rem, (-1 : ℝ) ^ (k + j) * xr ^ (k + j) / (2 * (k + j : ℕ) + 1 : ℝ)
      let s1 := ∑ j ∈ Finset.range rem, (-1 : ℝ) ^ (k + j + 1) * ((k + j : ℕ) + 1 : ℝ) * xr ^ (k + j) / (2 * (k + j : ℕ) + 3 : ℝ)
      let s2 := ∑ j ∈ Finset.range rem, (-1 : ℝ) ^ (k + j) * ((k + j : ℕ) + 2 : ℝ) * ((k + j : ℕ) + 1 : ℝ) * xr ^ (k + j) / (2 * (k + j : ℕ) + 5 : ℝ)
      ((res.1.1 : ℝ) / (pSNat56 : ℝ) ≤ (flo : ℝ) / (pSNat56 : ℝ) + s0 ∧ (fhi : ℝ) / (pSNat56 : ℝ) + s0 ≤ (res.1.2 : ℝ) / (pSNat56 : ℝ)) ∧
      ((res.2.1.1 : ℝ) / (pSNat56 : ℝ) ≤ (fplo : ℝ) / (pSNat56 : ℝ) + s1 ∧ (fphi : ℝ) / (pSNat56 : ℝ) + s1 ≤ (res.2.1.2 : ℝ) / (pSNat56 : ℝ)) ∧
      ((res.2.2.1.1 : ℝ) / (pSNat56 : ℝ) ≤ (fpplo : ℝ) / (pSNat56 : ℝ) + s2 ∧ (fpphi : ℝ) / (pSNat56 : ℝ) + s2 ≤ (res.2.2.1.2 : ℝ) / (pSNat56 : ℝ)) ∧
      xr ^ (k + rem) ≤ (res.2.2.2 : ℝ) / (pSNat56 : ℝ) := by
  intro rem; induction rem with
  | zero => intro k plo phi flo fhi fplo fphi fpplo fpphi xr _ hphi; simp [matanPosSeries56, hphi]
  | succ r ih =>
    intro k plo phi flo fhi fplo fphi fpplo fpphi xr hplo hphi
    have hplo' : (((plo * x) >>> 56 : Nat) : ℝ) / pSNat56 ≤ xr ^ (k + 1) := by rw [pow_succ]; exact natMulShift_le hplo le_rfl
    have hphi' : xr ^ (k + 1) ≤ ((natCeilShift56 (phi * x) : Nat) : ℝ) / pSNat56 := by rw [pow_succ]; exact le_natMulCeilShift (by positivity) (by positivity) hphi le_rfl
    have ht0l : ((plo / (2 * k + 1) : Nat) : ℝ) / pSNat56 ≤ xr ^ k / (2 * (k : ℕ) + 1 : ℝ) := by simpa using natDiv_term_le (m := 1) (d := 2 * k + 1) (by omega) hplo
    have ht0h : xr ^ k / (2 * (k : ℕ) + 1 : ℝ) ≤ ((natCeilDiv phi (2 * k + 1) : Nat) : ℝ) / pSNat56 := by simpa using term_le_natCeilDiv (m := 1) (d := 2 * k + 1) (by omega) hphi
    have ht1l : (((plo * (k + 1)) / (2 * k + 3) : Nat) : ℝ) / pSNat56 ≤ ((k : ℕ) + 1 : ℝ) * xr ^ k / (2 * (k : ℕ) + 3 : ℝ) := by simpa using natDiv_term_le (m := k + 1) (d := 2 * k + 3) (by omega) hplo
    have ht1h : ((k : ℕ) + 1 : ℝ) * xr ^ k / (2 * (k : ℕ) + 3 : ℝ) ≤ ((natCeilDiv (phi * (k + 1)) (2 * k + 3) : Nat) : ℝ) / pSNat56 := by simpa using term_le_natCeilDiv (m := k + 1) (d := 2 * k + 3) (by omega) hphi
    have ht2l : (((plo * ((k + 2) * (k + 1))) / (2 * k + 5) : Nat) : ℝ) / pSNat56 ≤ ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * xr ^ k / (2 * (k : ℕ) + 5 : ℝ) := by simpa [mul_assoc] using natDiv_term_le (m := (k + 2) * (k + 1)) (d := 2 * k + 5) (by omega) hplo
    have ht2h : ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * xr ^ k / (2 * (k : ℕ) + 5 : ℝ) ≤ ((natCeilDiv (phi * ((k + 2) * (k + 1))) (2 * k + 5) : Nat) : ℝ) / pSNat56 := by simpa [mul_assoc] using term_le_natCeilDiv (m := (k + 2) * (k + 1)) (d := 2 * k + 5) (by omega) hphi
    have hnat : ∀ n : Nat, ((Int.ofNat n : Int) : ℝ) = (n : ℝ) := fun _ => by simp
    by_cases hev : k % 2 == 0
    · have hm1 : (-1 : ℝ) ^ k = 1 := by obtain ⟨q, hq⟩ : ∃ q, k = 2 * q := ⟨k / 2, by simp at hev; omega⟩; rw [hq, pow_mul]; norm_num
      have hm1s : (-1 : ℝ) ^ (k + 1) = -1 := by rw [pow_succ, hm1]; ring
      have hih := ih (k + 1) ((plo * x) >>> 56) (natCeilShift56 (phi * x))
        (flo + Int.ofNat (plo / (2 * k + 1))) (fhi + Int.ofNat (natCeilDiv phi (2 * k + 1)))
        (fplo - Int.ofNat (natCeilDiv (phi * (k + 1)) (2 * k + 3))) (fphi - Int.ofNat ((plo * (k + 1)) / (2 * k + 3)))
        (fpplo + Int.ofNat ((plo * ((k + 2) * (k + 1))) / (2 * k + 5))) (fpphi + Int.ofNat (natCeilDiv (phi * ((k + 2) * (k + 1))) (2 * k + 5)))
        hplo' hphi'
      dsimp only [matanPosSeries56, xr] at *; simp only [hev, ↓reduceIte]
      have h1_neg : (-1 : ℝ) * ((k : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ k / (2 * k + 3) = -(((k : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ k / (2 * k + 3)) := by ring
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2⟩
      · rw [sum_range_shift r k (fun n => (-1 : ℝ) ^ n * ((x : ℝ) / pSNat56) ^ n / (2 * n + 1)), hm1, one_mul]; have := hih.1.1; rw [int_add_div56, hnat] at this; linarith
      · rw [sum_range_shift r k (fun n => (-1 : ℝ) ^ n * ((x : ℝ) / pSNat56) ^ n / (2 * n + 1)), hm1, one_mul]; have := hih.1.2; rw [int_add_div56, hnat] at this; linarith
      · rw [sum_range_shift r k (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ n / (2 * n + 3)), hm1s, h1_neg]; have := hih.2.1.1; rw [int_sub_div56, hnat] at this; linarith
      · rw [sum_range_shift r k (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ n / (2 * n + 3)), hm1s, h1_neg]; have := hih.2.1.2; rw [int_sub_div56, hnat] at this; linarith
      · rw [sum_range_shift r k (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ n / (2 * n + 5)), hm1, one_mul]; have := hih.2.2.1.1; rw [int_add_div56, hnat] at this; linarith
      · rw [sum_range_shift r k (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ n / (2 * n + 5)), hm1, one_mul]; have := hih.2.2.1.2; rw [int_add_div56, hnat] at this; linarith
    · have hm1 : (-1 : ℝ) ^ k = -1 := by obtain ⟨q, hq⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by simp only [beq_iff_eq] at hev; omega⟩; rw [hq, pow_succ, pow_mul]; norm_num
      have hm1s : (-1 : ℝ) ^ (k + 1) = 1 := by rw [pow_succ, hm1]; ring
      have hih := ih (k + 1) ((plo * x) >>> 56) (natCeilShift56 (phi * x))
        (flo - Int.ofNat (natCeilDiv phi (2 * k + 1))) (fhi - Int.ofNat (plo / (2 * k + 1)))
        (fplo + Int.ofNat ((plo * (k + 1)) / (2 * k + 3))) (fphi + Int.ofNat (natCeilDiv (phi * (k + 1)) (2 * k + 3)))
        (fpplo - Int.ofNat (natCeilDiv (phi * ((k + 2) * (k + 1))) (2 * k + 5))) (fpphi - Int.ofNat ((plo * ((k + 2) * (k + 1))) / (2 * k + 5)))
        hplo' hphi'
      dsimp only [matanPosSeries56, xr] at *; simp only [hev, Bool.false_eq_true, ↓reduceIte]
      have h0_neg : (-1 : ℝ) * ((x : ℝ) / pSNat56) ^ k / (2 * k + 1) = -(((x : ℝ) / pSNat56) ^ k / (2 * k + 1)) := by ring
      have h2_neg : (-1 : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ k / (2 * k + 5) = -(((k : ℝ) + 2) * ((k : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ k / (2 * k + 5)) := by ring
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2⟩
      · rw [sum_range_shift r k (fun n => (-1 : ℝ) ^ n * ((x : ℝ) / pSNat56) ^ n / (2 * n + 1)), hm1, h0_neg]; have := hih.1.1; rw [int_sub_div56, hnat] at this; linarith
      · rw [sum_range_shift r k (fun n => (-1 : ℝ) ^ n * ((x : ℝ) / pSNat56) ^ n / (2 * n + 1)), hm1, h0_neg]; have := hih.1.2; rw [int_sub_div56, hnat] at this; linarith
      · rw [sum_range_shift r k (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ n / (2 * n + 3)), hm1s, one_mul]; have := hih.2.1.1; rw [int_add_div56, hnat] at this; linarith
      · rw [sum_range_shift r k (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ n / (2 * n + 3)), hm1s, one_mul]; have := hih.2.1.2; rw [int_add_div56, hnat] at this; linarith
      · rw [sum_range_shift r k (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ n / (2 * n + 5)), hm1, h2_neg]; have := hih.2.2.1.1; rw [int_sub_div56, hnat] at this; linarith
      · rw [sum_range_shift r k (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ n / (2 * n + 5)), hm1, h2_neg]; have := hih.2.2.1.2; rw [int_sub_div56, hnat] at this; linarith

private theorem matanNegSeries56_inv (rN : Nat) :
    ∀ (rem k plo phi : Nat) (flo fhi fplo fphi fpplo fpphi : Int),
      let rr : ℝ := (rN : ℝ) / (pSNat56 : ℝ)
      (plo : ℝ) / (pSNat56 : ℝ) ≤ rr ^ k → rr ^ k ≤ (phi : ℝ) / (pSNat56 : ℝ) →
      let res := matanNegSeries56 rN rem k plo phi flo fhi fplo fphi fpplo fpphi
      let s0 := ∑ j ∈ Finset.range rem, rr ^ (k + j) / (2 * (k + j : ℕ) + 1 : ℝ)
      let s1 := ∑ j ∈ Finset.range rem, ((k + j : ℕ) + 1 : ℝ) * rr ^ (k + j) / (2 * (k + j : ℕ) + 3 : ℝ)
      let s2 := ∑ j ∈ Finset.range rem, ((k + j : ℕ) + 2 : ℝ) * ((k + j : ℕ) + 1 : ℝ) * rr ^ (k + j) / (2 * (k + j : ℕ) + 5 : ℝ)
      ((res.1.1 : ℝ) / (pSNat56 : ℝ) ≤ (flo : ℝ) / (pSNat56 : ℝ) + s0 ∧ (fhi : ℝ) / (pSNat56 : ℝ) + s0 ≤ (res.1.2 : ℝ) / (pSNat56 : ℝ)) ∧
      ((res.2.1.1 : ℝ) / (pSNat56 : ℝ) ≤ (fplo : ℝ) / (pSNat56 : ℝ) - s1 ∧ (fphi : ℝ) / (pSNat56 : ℝ) - s1 ≤ (res.2.1.2 : ℝ) / (pSNat56 : ℝ)) ∧
      ((res.2.2.1.1 : ℝ) / (pSNat56 : ℝ) ≤ (fpplo : ℝ) / (pSNat56 : ℝ) + s2 ∧ (fpphi : ℝ) / (pSNat56 : ℝ) + s2 ≤ (res.2.2.1.2 : ℝ) / (pSNat56 : ℝ)) ∧
      rr ^ (k + rem) ≤ (res.2.2.2 : ℝ) / (pSNat56 : ℝ) := by
  intro rem; induction rem with
  | zero => intro k plo phi flo fhi fplo fphi fpplo fpphi rr _ hphi; simp [matanNegSeries56, hphi]
  | succ r ih =>
    intro k plo phi flo fhi fplo fphi fpplo fpphi rr hplo hphi
    have hplo' : (((plo * rN) >>> 56 : Nat) : ℝ) / pSNat56 ≤ rr ^ (k + 1) := by rw [pow_succ]; exact natMulShift_le hplo le_rfl
    have hphi' : rr ^ (k + 1) ≤ ((natCeilShift56 (phi * rN) : Nat) : ℝ) / pSNat56 := by rw [pow_succ]; exact le_natMulCeilShift (by positivity) (by positivity) hphi le_rfl
    have ht0l : ((plo / (2 * k + 1) : Nat) : ℝ) / pSNat56 ≤ rr ^ k / (2 * (k : ℕ) + 1 : ℝ) := by simpa using natDiv_term_le (m := 1) (d := 2 * k + 1) (by omega) hplo
    have ht0h : rr ^ k / (2 * (k : ℕ) + 1 : ℝ) ≤ ((natCeilDiv phi (2 * k + 1) : Nat) : ℝ) / pSNat56 := by simpa using term_le_natCeilDiv (m := 1) (d := 2 * k + 1) (by omega) hphi
    have ht1l : (((plo * (k + 1)) / (2 * k + 3) : Nat) : ℝ) / pSNat56 ≤ ((k : ℕ) + 1 : ℝ) * rr ^ k / (2 * (k : ℕ) + 3 : ℝ) := by simpa using natDiv_term_le (m := k + 1) (d := 2 * k + 3) (by omega) hplo
    have ht1h : ((k : ℕ) + 1 : ℝ) * rr ^ k / (2 * (k : ℕ) + 3 : ℝ) ≤ ((natCeilDiv (phi * (k + 1)) (2 * k + 3) : Nat) : ℝ) / pSNat56 := by simpa using term_le_natCeilDiv (m := k + 1) (d := 2 * k + 3) (by omega) hphi
    have ht2l : (((plo * ((k + 2) * (k + 1))) / (2 * k + 5) : Nat) : ℝ) / pSNat56 ≤ ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * rr ^ k / (2 * (k : ℕ) + 5 : ℝ) := by simpa [mul_assoc] using natDiv_term_le (m := (k + 2) * (k + 1)) (d := 2 * k + 5) (by omega) hplo
    have ht2h : ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * rr ^ k / (2 * (k : ℕ) + 5 : ℝ) ≤ ((natCeilDiv (phi * ((k + 2) * (k + 1))) (2 * k + 5) : Nat) : ℝ) / pSNat56 := by simpa [mul_assoc] using term_le_natCeilDiv (m := (k + 2) * (k + 1)) (d := 2 * k + 5) (by omega) hphi
    have hih := ih (k + 1) ((plo * rN) >>> 56) (natCeilShift56 (phi * rN))
      (flo + Int.ofNat (plo / (2 * k + 1))) (fhi + Int.ofNat (natCeilDiv phi (2 * k + 1)))
      (fplo - Int.ofNat (natCeilDiv (phi * (k + 1)) (2 * k + 3))) (fphi - Int.ofNat ((plo * (k + 1)) / (2 * k + 3)))
      (fpplo + Int.ofNat ((plo * ((k + 2) * (k + 1))) / (2 * k + 5))) (fpphi + Int.ofNat (natCeilDiv (phi * ((k + 2) * (k + 1))) (2 * k + 5)))
      hplo' hphi'
    have hnat : ∀ n : Nat, ((Int.ofNat n : Int) : ℝ) = (n : ℝ) := fun _ => by simp
    dsimp only [matanNegSeries56, rr] at *
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2⟩
    · rw [sum_range_shift r k (fun n => ((rN : ℝ) / pSNat56) ^ n / (2 * n + 1))]; have := hih.1.1; rw [int_add_div56, hnat] at this; linarith
    · rw [sum_range_shift r k (fun n => ((rN : ℝ) / pSNat56) ^ n / (2 * n + 1))]; have := hih.1.2; rw [int_add_div56, hnat] at this; linarith
    · rw [sum_range_shift r k (fun n => ((n : ℝ) + 1) * ((rN : ℝ) / pSNat56) ^ n / (2 * n + 3))]; have := hih.2.1.1; rw [int_sub_div56, hnat] at this; linarith
    · rw [sum_range_shift r k (fun n => ((n : ℝ) + 1) * ((rN : ℝ) / pSNat56) ^ n / (2 * n + 3))]; have := hih.2.1.2; rw [int_sub_div56, hnat] at this; linarith
    · rw [sum_range_shift r k (fun n => ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((rN : ℝ) / pSNat56) ^ n / (2 * n + 5))]; have := hih.2.2.1.1; rw [int_add_div56, hnat] at this; linarith
    · rw [sum_range_shift r k (fun n => ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((rN : ℝ) / pSNat56) ^ n / (2 * n + 5))]; have := hih.2.2.1.2; rw [int_add_div56, hnat] at this; linarith

theorem siMatanPt56_sound {x : Int} {fl fh fpl fph fppl fpph : Int}
    (h : siMatanPt56 x = some ((fl, fh), (fpl, fph), (fppl, fpph))) :
    let xr : ℝ := (x : ℝ) / (pSNat56 : ℝ)
    (-3 / 4 : ℝ) < xr ∧
    ((fl : ℝ) / (pSNat56 : ℝ) ≤ matan xr ∧ matan xr ≤ (fh : ℝ) / (pSNat56 : ℝ)) ∧
    ((fpl : ℝ) / (pSNat56 : ℝ) ≤ matanD xr ∧ matanD xr ≤ (fph : ℝ) / (pSNat56 : ℝ)) ∧
    ((fppl : ℝ) / (pSNat56 : ℝ) ≤ matanDD xr ∧ matanDD xr ≤ (fpph : ℝ) / (pSNat56 : ℝ)) := by
  have hpS := w6_pSNat_pos_R
  unfold siMatanPt56 at h
  by_cases hlow : x ≤ -threeQtrInt56
  · simp [hlow] at h
  · push Not at hlow
    have hxr_gt : (-3 / 4 : ℝ) < (x : ℝ) / pSNat56 := by
      have hm34 : (threeQtrInt56 : ℝ) = (3 / 4 : ℝ) * pSNat56 := by norm_num [threeQtrInt56, pSNat56]
      have hxR : -(threeQtrInt56 : ℝ) < x := by exact_mod_cast hlow
      rw [lt_div_iff₀ hpS]; linarith
    simp only [decide_eq_false (not_le.mpr hlow), Bool.false_eq_true, ↓reduceIte] at h
    by_cases hz : x == 0
    · simp only [hz, ↓reduceIte, Option.some.injEq] at h
      rcases Prod.mk.inj h with ⟨h1, h23⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h23 with ⟨h2, h3⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      have hx0 : x = 0 := by simpa using hz
      subst hx0; have hzr : ((0 : Int) : ℝ) / pSNat56 = 0 := by simp
      refine ⟨hxr_gt, by rw [hzr, lkB_matan_zero]; push_cast; rw [div_self (ne_of_gt hpS)]; exact ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
      · rw [hzr, matanD_zero]
        have heq : ((-(pSNat56 : Int) : Int) : ℝ) / (3 : Int) / pSNat56 = -(1 / 3) := by push_cast; field_simp [ne_of_gt hpS]
        exact ⟨by rw [← heq]; exact div_le_div_of_nonneg_right (ms_pFloorDiv_le (-(pSNat56 : Int)) 3 (by decide)) hpS.le,
               by rw [← heq]; exact div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (-(pSNat56 : Int)) 3 (by decide)) hpS.le⟩
      · rw [hzr, matanDD_zero]
        have heq : ((2 * (pSNat56 : Int) : Int) : ℝ) / (5 : Int) / pSNat56 = 2 / 5 := by push_cast; field_simp [ne_of_gt hpS]
        exact ⟨by rw [← heq]; exact div_le_div_of_nonneg_right (ms_pFloorDiv_le (2 * (pSNat56 : Int)) 5 (by decide)) hpS.le,
               by rw [← heq]; exact div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (2 * (pSNat56 : Int)) 5 (by decide)) hpS.le⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hposQ : (0 < x) ∧ (x ≤ qtrInt56)
      · simp only [show (decide (0 < x) && decide (x ≤ qtrInt56)) = true by simp [hposQ.1, hposQ.2], ↓reduceIte, Option.some.injEq] at h
        rcases Prod.mk.inj h with ⟨h1, h23⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h23 with ⟨h2, h3⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        have hxN_eq : ((x.toNat : Nat) : ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg hposQ.1.le
        have hxr_pos : (0 : ℝ) < (x : ℝ) / pSNat56 := div_pos (by exact_mod_cast hposQ.1) hpS
        set N := matanPosN56 x.toNat
        have hNeven : Even N := by dsimp only [N]; unfold matanPosN56; split_ifs <;> decide
        have hinv := matanPosSeries56_inv x.toNat (N + 1) 0 pSNat56 pSNat56 0 0 0 0 0 0 (by simp [div_self (ne_of_gt hpS)]) (by simp [div_self (ne_of_gt hpS)])
        rw [hxN_eq] at hinv
        have hser := matan_pos_series_bounds hNeven hxr_pos
        set res := matanPosSeries56 x.toNat (N + 1) 0 pSNat56 pSNat56 0 0 0 0 0 0
        have hphi : ((x : ℝ) / pSNat56) ^ (N + 1) ≤ (res.2.2.2 : ℝ) / pSNat56 := by simpa [res] using hinv.2.2.2
        have hS0 : (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * ((x : ℝ) / pSNat56) ^ k / (2 * (k : ℝ) + 1)) =
            (∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ (0 + j) * ((x : ℝ) / pSNat56) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 1)) := by simp
        have hS1 : (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ k / (2 * (k : ℝ) + 3)) =
            (∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ (0 + j + 1) * (((0 + j : ℕ) : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 3)) := by simp
        have hS2 : (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ k / (2 * (k : ℝ) + 5)) =
            (∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ (0 + j) * (((0 + j : ℕ) : ℝ) + 2) * (((0 + j : ℕ) : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 5)) := by simp
        simp only [Int.cast_zero, zero_div, zero_add] at hinv
        refine ⟨hxr_gt, ?_, ?_, ?_⟩
        · rw [int_sub_div56]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
          have ht0 : ((x : ℝ) / pSNat56) ^ (N + 1) / (2 * ((N + 1 : ℕ) : ℝ) + 1) ≤ (natCeilDiv res.2.2.2 (2 * (N + 1) + 1) : ℝ) / pSNat56 := by
            have h1 := term_le_natCeilDiv (m := 1) (d := 2 * (N + 1) + 1) (by omega) hphi; push_cast at h1 ⊢; simpa [one_mul] using h1
          have h0 := hser.1; rw [hS0] at h0; simp only [zero_add] at hinv h0
          exact ⟨by linarith only [hinv.1.1, ht0, h0.1], by linarith only [hinv.1.2, h0.2]⟩
        · rw [int_add_div56]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
          have ht1 : (((N + 1 : ℕ) : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ (N + 1) / (2 * ((N + 1 : ℕ) : ℝ) + 3) ≤ (natCeilDiv (res.2.2.2 * (N + 1 + 1)) (2 * (N + 1) + 3) : ℝ) / pSNat56 := by
            have h1 := term_le_natCeilDiv (m := N + 1 + 1) (d := 2 * (N + 1) + 3) (by omega) hphi; push_cast at h1 ⊢; exact h1
          have h1 := hser.2.1; rw [hS1] at h1; simp only [zero_add] at hinv h1
          exact ⟨by linarith only [hinv.2.1.1, h1.1], by linarith only [hinv.2.1.2, ht1, h1.2]⟩
        · rw [int_sub_div56]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
          have ht2 : (((N + 1 : ℕ) : ℝ) + 2) * (((N + 1 : ℕ) : ℝ) + 1) * ((x : ℝ) / pSNat56) ^ (N + 1) / (2 * ((N + 1 : ℕ) : ℝ) + 5) ≤ (natCeilDiv (res.2.2.2 * (N + 1 + 2) * (N + 1 + 1)) (2 * (N + 1) + 5) : ℝ) / pSNat56 := by
            have h1 := term_le_natCeilDiv (m := (N + 1 + 2) * (N + 1 + 1)) (d := 2 * (N + 1) + 5) (by omega) hphi
            rw [← Nat.mul_assoc] at h1; push_cast at h1 ⊢; simpa [mul_assoc] using h1
          have h2 := hser.2.2; rw [hS2] at h2; simp only [zero_add] at hinv h2
          exact ⟨by linarith only [hinv.2.2.1.1, ht2, h2.1], by linarith only [hinv.2.2.1.2, h2.2]⟩
      · have hcond : (decide (0 < x) && decide (x ≤ qtrInt56)) = false := by
          by_cases h1 : 0 < x
          · simp [h1, show ¬ x ≤ qtrInt56 from fun hle => hposQ ⟨h1, hle⟩]
          · simp [h1]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hneg : x < 0
        · simp only [decide_eq_true hneg, ↓reduceIte, Option.some.injEq] at h
          rcases Prod.mk.inj h with ⟨h1, h23⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h23 with ⟨h2, h3⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          set rN := (-x).toNat; set omr := pSNat56 - rN
          set N : Nat := matanNegN56 rN
          have hrN_I : (rN : Int) = -x := Int.toNat_of_nonneg (by omega)
          have hrN_lt : rN < pSNat56 := by unfold threeQtrInt56 pSNat56 at *; omega
          have homr_pos : 0 < omr := by omega
          have hrr_pos : (0 : ℝ) < (rN : ℝ) / pSNat56 := div_pos (by exact_mod_cast (by omega : 0 < rN)) hpS
          have hrr_lt1 : (rN : ℝ) / pSNat56 < 1 := by rw [div_lt_one hpS]; exact_mod_cast hrN_lt
          have hx_eq : (x : ℝ) / pSNat56 = -((rN : ℝ) / pSNat56) := by
            have : ((rN : Int) : ℝ) = ((-x : Int) : ℝ) := congrArg (fun z : Int => (z : ℝ)) hrN_I
            push_cast at this; rw [show (x : ℝ) = -(rN : ℝ) by linarith, neg_div]
          have hinv := matanNegSeries56_inv rN (N + 1) 0 pSNat56 pSNat56 0 0 0 0 0 0 (by simp [div_self (ne_of_gt hpS)]) (by simp [div_self (ne_of_gt hpS)])
          have hser := matan_neg_series_bounds N hrr_pos hrr_lt1
          set res := matanNegSeries56 rN (N + 1) 0 pSNat56 pSNat56 0 0 0 0 0 0
          have hphi : ((rN : ℝ) / pSNat56) ^ (N + 1) ≤ (res.2.2.2 : ℝ) / pSNat56 := by simpa [res] using hinv.2.2.2
          have homr_eq : (omr : ℝ) / pSNat56 = (1 : ℝ) - (rN : ℝ) / pSNat56 := by dsimp only [omr]; rw [Nat.cast_sub hrN_lt.le, sub_div, div_self (ne_of_gt hpS)]
          have hdiv_omr : ∀ (a : Nat) (v : ℝ), v ≤ (a : ℝ) / pSNat56 → v / ((1 : ℝ) - (rN : ℝ) / pSNat56) ≤ (natCeilDiv (a <<< 56) omr : ℝ) / pSNat56 := fun a v hva => by
            have hpos_omr : (0 : ℝ) < (omr : ℝ) / pSNat56 := div_pos (by exact_mod_cast homr_pos) hpS
            rw [← homr_eq]; exact le_trans (div_le_div_of_nonneg_right hva hpos_omr.le) (w6_le_natCeilDivShift a omr homr_pos)
          set tail1 := natCeilDiv (res.2.2.2 <<< 56) omr
          set tail2 := natCeilDiv (tail1 <<< 56) omr
          set tail3 := natCeilDiv (tail2 <<< 56) omr
          have ht1 := hdiv_omr res.2.2.2 _ hphi
          have ht2 : ((rN : ℝ) / pSNat56) ^ (N + 1) / ((1 : ℝ) - (rN : ℝ) / pSNat56) ^ 2 ≤ (tail2 : ℝ) / pSNat56 := by rw [sq, ← div_div]; exact hdiv_omr tail1 _ ht1
          have ht3 : ((rN : ℝ) / pSNat56) ^ (N + 1) / ((1 : ℝ) - (rN : ℝ) / pSNat56) ^ 3 ≤ (tail3 : ℝ) / pSNat56 := by
            rw [show ((1 : ℝ) - (rN : ℝ) / pSNat56) ^ 3 = ((1 : ℝ) - (rN : ℝ) / pSNat56) ^ 2 * ((1 : ℝ) - (rN : ℝ) / pSNat56) by ring, ← div_div]; exact hdiv_omr tail2 _ ht2
          simp only [Int.cast_zero, zero_div, zero_add, zero_sub] at hinv
          refine ⟨hxr_gt, ?_, ?_, ?_⟩
          · rw [hx_eq, int_add_div56]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
            have htb : ((rN : ℝ) / pSNat56) ^ (N + 1) / ((1 - (rN : ℝ) / pSNat56) * (2 * ((N + 1 : ℕ) : ℝ) + 1)) ≤ (natCeilDiv tail1 (2 * (N + 1) + 1) : ℝ) / pSNat56 := by
              rw [← div_div]; have h1 := term_le_natCeilDiv (m := 1) (d := 2 * (N + 1) + 1) (by omega) ht1; push_cast at h1 ⊢; simpa [one_mul] using h1
            exact ⟨by linarith only [hinv.1.1, hser.1.1], by linarith only [hinv.1.2, htb, hser.1.2]⟩
          · rw [hx_eq, int_sub_div56]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
            have htb : (((N + 1 : ℕ) : ℝ) + 1) * ((rN : ℝ) / pSNat56) ^ (N + 1) / ((1 - (rN : ℝ) / pSNat56) ^ 2 * (2 * ((N + 1 : ℕ) : ℝ) + 3)) ≤ (natCeilDiv (tail2 * (N + 1 + 1)) (2 * (N + 1) + 3) : ℝ) / pSNat56 := by
              rw [mul_div_assoc, ← div_div, ← mul_div_assoc]; have h1 := term_le_natCeilDiv (m := N + 1 + 1) (d := 2 * (N + 1) + 3) (by omega) ht2; push_cast at h1 ⊢; exact h1
            exact ⟨by linarith only [hinv.2.1.1, htb, hser.2.1.1], by linarith only [hinv.2.1.2, hser.2.1.2]⟩
          · rw [hx_eq, int_add_div56]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
            have htb : (((N + 1 : ℕ) : ℝ) + 2) * (((N + 1 : ℕ) : ℝ) + 1) * ((rN : ℝ) / pSNat56) ^ (N + 1) / ((1 - (rN : ℝ) / pSNat56) ^ 3 * (2 * ((N + 1 : ℕ) : ℝ) + 5)) ≤ (natCeilDiv (tail3 * (N + 1 + 2) * (N + 1 + 1)) (2 * (N + 1) + 5) : ℝ) / pSNat56 := by
              rw [mul_div_assoc, ← div_div, ← mul_div_assoc]; have h1 := term_le_natCeilDiv (m := (N + 1 + 2) * (N + 1 + 1)) (d := 2 * (N + 1) + 5) (by omega) ht3
              rw [← Nat.mul_assoc] at h1; push_cast at h1 ⊢; simpa [mul_assoc] using h1
            exact ⟨by linarith only [hinv.2.2.1.1, hser.2.2.1], by linarith only [hinv.2.2.1.2, htb, hser.2.2.2]⟩
        · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte] at h
          have hx_pos : 0 < x := by have hne : x ≠ 0 := fun h0 => hz (by simp [h0]); omega
          set xN := x.toNat
          have hxN_eq : ((xN : Nat) : ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg hx_pos.le
          cases hsq : natSqrt56 xN with
          | none => simp [hsq] at h
          | some sp =>
            rcases sp with ⟨slo, shi⟩; simp only [hsq] at h
            generalize hatlo_def : atanLoNonNeg56 slo = atlo at h
            generalize hathi_def : atanHiNonNeg56 shi = athi at h
            split at h
            · rename_i hpos_d
              injection h with hp
              rcases Prod.mk.inj hp with ⟨h1, h23⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
              rcases Prod.mk.inj h23 with ⟨h2, h3⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos_d
              obtain ⟨hfx2Lo_pos, hopx2Lo_pos⟩ := hpos_d
              set xr : ℝ := (x : ℝ) / pSNat56
              have hxr_pos : 0 < xr := div_pos (by exact_mod_cast hx_pos) hpS
              have hxr_eqN : xr = (xN : ℝ) / pSNat56 := by simp [xr, hxN_eq]
              obtain ⟨hxN_pos, hslo_pos, hslo_le, hle_shi⟩ := natSqrt56_sound hsq
              rw [← hxr_eqN] at hslo_le hle_shi
              have hs_pos : 0 < Real.sqrt xr := Real.sqrt_pos.mpr hxr_pos
              have hshi_pos : 0 < shi := by exact_mod_cast (div_pos_iff_of_pos_right hpS).mp (lt_of_lt_of_le hs_pos hle_shi)
              have hatlo_R : (atlo : ℝ) / pSNat56 ≤ Real.arctan (Real.sqrt xr) := hatlo_def ▸ le_trans (V2Sound.atanLoNonNeg56_le slo) (Real.arctan_mono hslo_le)
              have hathi_R : Real.arctan (Real.sqrt xr) ≤ (athi : ℝ) / pSNat56 := hathi_def ▸ le_trans (Real.arctan_mono hle_shi) (V2Sound.atanHiNonNeg56_ge shi)
              have hmat_eq : matan xr = Real.arctan (Real.sqrt xr) / Real.sqrt xr := by
                unfold matan; rw [ite_eq_right_iff.mpr fun h0 => absurd h0 (ne_of_gt hxr_pos), ite_eq_left_iff.mpr fun hle => absurd hxr_pos hle]
              set flo : Int := Int.ofNat ((atlo <<< 56) / shi)
              set fhi : Int := Int.ofNat (natCeilDiv (athi <<< 56) slo)
              have hflo_le : (flo : ℝ) / pSNat56 ≤ matan xr := by
                rw [hmat_eq]; dsimp only [flo]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
                exact le_trans (w6_natDivShift_le atlo shi hshi_pos) (by
                  rw [div_le_div_iff₀ (div_pos (by exact_mod_cast hshi_pos) hpS) hs_pos]
                  exact mul_le_mul hatlo_R hle_shi hs_pos.le (Real.arctan_pos.mpr hs_pos).le)
              have hfhi_ge : matan xr ≤ (fhi : ℝ) / pSNat56 := by
                rw [hmat_eq]; dsimp only [fhi]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
                exact le_trans (by
                  rw [div_le_div_iff₀ hs_pos (div_pos (by exact_mod_cast hslo_pos) hpS)]
                  exact mul_le_mul hathi_R hslo_le (by positivity) (le_trans (Real.arctan_pos.mpr hs_pos).le hathi_R)) (w6_le_natCeilDivShift athi slo hslo_pos)
              set opx := pSNat56 + xN
              have hopx_pos : 0 < opx := by omega
              have hopx_eq : (opx : ℝ) / pSNat56 = 1 + xr := by rw [hxr_eqN]; dsimp only [opx]; push_cast; rw [add_div, div_self (ne_of_gt hpS)]
              set invLo : Int := Int.ofNat ((pSNat56 <<< 56) / opx); set invHi : Int := Int.ofNat (natCeilDiv (pSNat56 <<< 56) opx)
              have hinvLo : (invLo : ℝ) / pSNat56 ≤ 1 / (1 + xr) := by
                dsimp only [invLo]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
                simpa [hopx_eq, div_self (ne_of_gt hpS)] using w6_natDivShift_le pSNat56 opx hopx_pos
              have hinvHi : 1 / (1 + xr) ≤ (invHi : ℝ) / pSNat56 := by
                dsimp only [invHi]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
                simpa [hopx_eq, div_self (ne_of_gt hpS)] using w6_le_natCeilDivShift pSNat56 opx hopx_pos
              set twoXN := 2 * xN; set twoX : Int := Int.ofNat twoXN
              have htwoX_pos : (0 : Int) < twoX := Int.ofNat_lt.mpr (Nat.mul_pos (by decide) hxN_pos)
              have htwoX_eq : (twoX : ℝ) / pSNat56 = 2 * xr := by
                rw [hxr_eqN]; dsimp only [twoX, twoXN]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
              have hfp_lo : (pFloorDiv ((invLo - fhi) * (pSNat56 : Int)) twoX : ℝ) / pSNat56 ≤ matanD xr := by
                rw [matanD_of_ne (ne_of_gt hxr_pos), one_div_mul_eq_div]
                refine le_trans (w6_pFloorDivScale_le (invLo - fhi) twoX htwoX_pos) ?_
                rw [htwoX_eq, int_sub_div56]; exact div_le_div_of_nonneg_right (by linarith only [hinvLo, hfhi_ge]) (by positivity)
              have hfp_hi : matanD xr ≤ (pCeilDiv ((invHi - flo) * (pSNat56 : Int)) twoX : ℝ) / pSNat56 := by
                rw [matanD_of_ne (ne_of_gt hxr_pos), one_div_mul_eq_div]
                refine le_trans ?_ (w6_le_pCeilDivScale (invHi - flo) twoX htwoX_pos)
                rw [htwoX_eq, int_sub_div56]; exact div_le_div_of_nonneg_right (by linarith only [hinvHi, hflo_le]) (by positivity)
              set opx2Lo := (opx * opx) >>> 56; set opx2Hi := natCeilShift56 (opx * opx)
              have hopx2Lo_le : (opx2Lo : ℝ) / pSNat56 ≤ (1 + xr) ^ 2 := by rw [sq, ← hopx_eq]; exact natMulShift_le le_rfl le_rfl
              have hopx2Hi_ge : (1 + xr) ^ 2 ≤ (opx2Hi : ℝ) / pSNat56 := by rw [sq, ← hopx_eq]; exact le_natMulCeilShift (by positivity) (by positivity) le_rfl le_rfl
              have hopx2Hi_pos : 0 < opx2Hi := by exact_mod_cast (div_pos_iff_of_pos_right hpS).mp (lt_of_lt_of_le (by positivity) hopx2Hi_ge)
              set num35 := 3 * pSNat56 + 5 * xN
              have hnum35_eq : (num35 : ℝ) / pSNat56 = 3 + 5 * xr := by rw [hxr_eqN]; dsimp only [num35]; push_cast; field_simp [ne_of_gt hpS]
              set qLo : Int := Int.ofNat ((num35 <<< 56) / opx2Hi); set qHi : Int := Int.ofNat (natCeilDiv (num35 <<< 56) opx2Lo)
              have hqLo : (qLo : ℝ) / pSNat56 ≤ (3 + 5 * xr) / (1 + xr) ^ 2 := by
                dsimp only [qLo]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
                exact le_trans (by simpa [hnum35_eq] using w6_natDivShift_le num35 opx2Hi hopx2Hi_pos) (div_le_div_of_nonneg_left (by positivity) (by positivity) hopx2Hi_ge)
              have hqHi : (3 + 5 * xr) / (1 + xr) ^ 2 ≤ (qHi : ℝ) / pSNat56 := by
                dsimp only [qHi]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
                exact le_trans (div_le_div_of_nonneg_left (by positivity) (div_pos (by exact_mod_cast hopx2Lo_pos) hpS) hopx2Lo_le) (by simpa [hnum35_eq] using w6_le_natCeilDivShift num35 opx2Lo hopx2Lo_pos)
              set nlo := 3 * flo - qHi; set nhi := 3 * fhi - qLo
              have hnlo_le : (nlo : ℝ) / pSNat56 ≤ 3 * matan xr - (3 + 5 * xr) / (1 + xr) ^ 2 := by dsimp only [nlo]; push_cast; rw [sub_div, mul_div_assoc]; linarith only [hflo_le, hqHi]
              have hnhi_ge : 3 * matan xr - (3 + 5 * xr) / (1 + xr) ^ 2 ≤ (nhi : ℝ) / pSNat56 := by dsimp only [nhi]; push_cast; rw [sub_div, mul_div_assoc]; linarith only [hfhi_ge, hqLo]
              set fx2Lo : Int := Int.ofNat ((twoXN * twoXN) >>> 56); set fx2Hi : Int := Int.ofNat (natCeilShift56 (twoXN * twoXN))
              have htwoXN_eq : (twoXN : ℝ) / pSNat56 = 2 * xr := by rw [hxr_eqN]; dsimp only [twoXN]; push_cast; ring
              have hfx2_lo : (fx2Lo : ℝ) / pSNat56 ≤ 4 * xr ^ 2 := by
                dsimp only [fx2Lo]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
                simpa [show 2 * xr * (2 * xr) = 4 * xr ^ 2 by ring] using natMulShift_le (le_of_eq htwoXN_eq) (le_of_eq htwoXN_eq)
              have hfx2_hi : 4 * xr ^ 2 ≤ (fx2Hi : ℝ) / pSNat56 := by
                dsimp only [fx2Hi]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
                simpa [show 2 * xr * (2 * xr) = 4 * xr ^ 2 by ring] using le_natMulCeilShift (by positivity) (by positivity) (le_of_eq htwoXN_eq.symm) (le_of_eq htwoXN_eq.symm)
              have hfx2Hi_pos : (0 : Int) < fx2Hi := by exact_mod_cast (div_pos_iff_of_pos_right hpS).mp (lt_of_lt_of_le (by positivity) hfx2_hi)
              have hmatDD_eq : matanDD xr = (3 * matan xr - (3 + 5 * xr) / (1 + xr) ^ 2) / (4 * xr ^ 2) := by
                rw [matanDD_of_ne (ne_of_gt hxr_pos)]; field_simp [show (1 + xr : ℝ) ≠ 0 by linarith, show (4 * xr ^ 2 : ℝ) ≠ 0 by positivity]; ring
              refine ⟨hxr_gt, ⟨hflo_le, hfhi_ge⟩, ⟨hfp_lo, hfp_hi⟩, ?_⟩
              rw [hmatDD_eq]; constructor
              · by_cases hn : 0 ≤ nlo
                · simp only [decide_eq_true hn, ↓reduceIte]
                  exact le_trans (w6_pFloorDivScale_le nlo fx2Hi hfx2Hi_pos)
                    (le_trans (div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hn) hpS.le) (by positivity) hfx2_hi) (div_le_div_of_nonneg_right hnlo_le (by positivity)))
                · simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]; push Not at hn
                  refine le_trans (w6_pFloorDivScale_le nlo fx2Lo hfx2Lo_pos) (le_trans ?_ (div_le_div_of_nonneg_right hnlo_le (by positivity)))
                  rw [div_le_div_iff₀ (div_pos (by exact_mod_cast hfx2Lo_pos) hpS) (by positivity)]
                  have hnR : (nlo : ℝ) / pSNat56 < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hpS
                  nlinarith only [hfx2_lo, hnR]
              · by_cases hn : 0 ≤ nhi
                · simp only [decide_eq_true hn, ↓reduceIte]
                  exact le_trans (div_le_div_of_nonneg_right hnhi_ge (by positivity))
                    (le_trans (div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hn) hpS.le) (div_pos (by exact_mod_cast hfx2Lo_pos) hpS) hfx2_lo) (w6_le_pCeilDivScale nhi fx2Lo hfx2Lo_pos))
                · simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]; push Not at hn
                  refine le_trans (div_le_div_of_nonneg_right hnhi_ge (by positivity)) (le_trans ?_ (w6_le_pCeilDivScale nhi fx2Hi hfx2Hi_pos))
                  rw [div_le_div_iff₀ (by positivity) (div_pos (by exact_mod_cast hfx2Hi_pos) hpS)]
                  have hnR : (nhi : ℝ) / pSNat56 < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hpS
                  nlinarith only [hfx2_hi, hnR]
            · cases h

theorem siMatanInterval56_sound {V F Fp Fpp : SI}
    (h : siMatanInterval56 V = some (F, Fp, Fpp)) :
    (-3 / 4 : ℝ) < ((siToFQI V).lo : ℝ) / (pSNat56 : ℝ) ∧
    (∀ t : ℝ, V2Sound.siMem V t →
      V2Sound.siMem F (matan t) ∧ V2Sound.siMem Fp (matanD t) ∧ V2Sound.siMem Fpp (matanDD t)) := by
  unfold siMatanInterval56 at h; dsimp only at h
  by_cases hord : (siToFQI V).hi < (siToFQI V).lo
  · simp [hord] at h
  · push Not at hord; simp only [decide_eq_false (not_lt.mpr hord), Bool.false_eq_true, ↓reduceIte] at h
    cases ha : siMatanPt56 (siToFQI V).lo with
    | none => simp [ha] at h
    | some pa =>
      rcases pa with ⟨⟨faLo, faHi⟩, ⟨fpaLo, fpaHi⟩, ⟨fppaLo, fppaHi⟩⟩
      cases hb : siMatanPt56 (siToFQI V).hi with
      | none => simp [ha, hb] at h
      | some pb =>
        rcases pb with ⟨⟨fbLo, fbHi⟩, ⟨fpbLo, fpbHi⟩, ⟨fppbLo, fppbHi⟩⟩
        simp only [ha, hb] at h; split at h
        · injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
          obtain ⟨ha_gt, hfa, hfpa, hfppa⟩ := siMatanPt56_sound ha
          obtain ⟨_, hfb, hfpb, hfppb⟩ := siMatanPt56_sound hb
          refine ⟨ha_gt, fun t ht => ?_⟩
          obtain ⟨hlo_t, ht_hi⟩ := w6_siToFQI_mem ht
          have hm1_a : (-1 : ℝ) < ((siToFQI V).lo : ℝ) / pSNat56 := by linarith
          have hm1_t : (-1 : ℝ) < t := by linarith
          have hm1_b : (-1 : ℝ) < ((siToFQI V).hi : ℝ) / pSNat56 := by linarith
          exact ⟨w6_siMem_intBoundsToSI (le_trans hfb.1 (nb12w_matan_strictAntiOn.antitoneOn (Set.mem_Ioi.mpr hm1_t) (Set.mem_Ioi.mpr hm1_b) ht_hi))
                   (le_trans (nb12w_matan_strictAntiOn.antitoneOn (Set.mem_Ioi.mpr hm1_a) (Set.mem_Ioi.mpr hm1_t) hlo_t) hfa.2),
                 w6_siMem_intBoundsToSI (le_trans hfpa.1 (lkB_matanD_monotoneOn hm1_a hm1_t hlo_t))
                   (le_trans (lkB_matanD_monotoneOn hm1_t hm1_b ht_hi) hfpb.2),
                 w6_siMem_intBoundsToSI (le_trans hfppb.1 (lkB_matanDD_antitoneOn hm1_t hm1_b ht_hi))
                   (le_trans (lkB_matanDD_antitoneOn hm1_a hm1_t hlo_t) hfppa.2)⟩
        · cases h

private theorem contDiffAt_matan_gt_neg1 {t : ℝ} (ht : (-1 : ℝ) < t) : ContDiffAt ℝ 2 matan t := by
  have hcontDD_on : ContinuousOn matanDD (Set.Ioi (-1 : ℝ)) := fun y hy => by
    by_cases hy0 : y = 0
    · subst hy0; exact lkB_matanDD_continuousAt_zero.continuousWithinAt
    · have hgt_z : ∀ z, z ∈ Set.Ioi (-1 : ℝ) → (1 + z : ℝ) ≠ 0 := fun z hz => by linarith [Set.mem_Ioi.mp hz]
      have h4_ne : ∀ z : ℝ, z ≠ 0 → (4 * z ^ 2 : ℝ) ≠ 0 := fun z hz => by positivity
      have heq : matanDD =ᶠ[nhds y] fun z => (3 * matan z - (3 + 5 * z) / (1 + z) ^ 2) / (4 * z ^ 2) :=
        Filter.eventually_of_mem (Filter.inter_mem (isOpen_ne.mem_nhds hy0) (isOpen_Ioi.mem_nhds hy)) fun z ⟨hz0, hzgt⟩ => by
          rw [matanDD_of_ne hz0]; field_simp [h4_ne z hz0, hgt_z z hzgt]; ring
      exact (ContinuousAt.congr
        (((continuousAt_const.mul (matan_hasDerivAt hy).continuousAt).sub
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
            ((continuousAt_const.add continuousAt_id).pow 2) (pow_ne_zero 2 (hgt_z y hy)))).div
          (continuousAt_const.mul (continuousAt_id.pow 2)) (h4_ne y hy0)) heq.symm).continuousWithinAt
  have hCD1 : ContDiffOn ℝ 1 matanD (Set.Ioi (-1 : ℝ)) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun y hy => (matanD_hasDerivAt hy).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_zero.mpr hcontDD_on).congr fun y hy => (matanD_hasDerivAt hy).deriv⟩
  have hCD2 : ContDiffOn ℝ 2 matan (Set.Ioi (-1 : ℝ)) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun y hy => (matan_hasDerivAt hy).differentiableAt.differentiableWithinAt, by simp,
      hCD1.congr fun y hy => (matan_hasDerivAt hy).deriv⟩
  exact hCD2.contDiffAt (isOpen_Ioi.mem_nhds ht)

private theorem sMatanJet56_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fa : (Fin 6 → ℝ) → ℝ} {A R : SJet56}
    (hA : V2Sound.SActiveEncl (mkSBox56 b) b fa A) (hR : sMatanJet56 (mkSBox56 b) A = some R) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => matan (fa x)) R := by
  have mkUnary : ∀ {Fv Fpv Fpb Fppb : SI},
      (∀ x, V2Sound.boxMemV2 b x → (-1 : ℝ) < fa x) →
      V2Sound.siMem Fv (matan (fa (V2Sound.boxMidV2 b))) →
      V2Sound.siMem Fpv (matanD (fa (V2Sound.boxMidV2 b))) →
      (∀ x, V2Sound.boxMemV2 b x → V2Sound.siMem Fpb (matanD (fa x)) ∧ V2Sound.siMem Fppb (matanDD (fa x))) →
      V2Sound.SActiveEncl (mkSBox56 b) b (fun x => matan (fa x)) (sUnaryJet56 (mkSBox56 b) A Fv Fpv Fpb Fppb) :=
    fun hgt h0 h1m hall =>
      V2Sound.sActiveEncl_unary hb matan hA _ _ _ _
        (fun x hx => contDiffAt_matan_gt_neg1 (hgt x hx)) h0
        (by rw [(matan_hasDerivAt (hgt _ (V2Sound.sBoxOk_mid_mem hb))).deriv]; exact h1m)
        (fun x hx => by rw [(matan_hasDerivAt (hgt x hx)).deriv]; exact (hall x hx).1)
        (fun x hx => by
          have hd1 : deriv matan =ᶠ[nhds (fa x)] matanD :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (hgt x hx)) fun y hy => (matan_hasDerivAt hy).deriv
          rw [hd1.deriv_eq, (matanD_hasDerivAt (hgt x hx)).deriv]; exact (hall x hx).2)
  unfold sMatanJet56 at hR
  cases A with
  | const v =>
    dsimp only [SJet56.val] at hR
    cases h1 : siMatanInterval56 v with
    | none => simp [h1] at hR
    | some p =>
      rcases p with ⟨Fv, Fpv, Fppv⟩; simp only [h1, Option.some.injEq] at hR; subst hR
      obtain ⟨hgt, hmem⟩ := siMatanInterval56_sound h1
      have hconst := hA.const_ok v rfl
      have hgt_m : (-1 : ℝ) < fa (V2Sound.boxMidV2 b) := by
        have hvm : ((siToFQI v).lo : ℝ) / pSNat56 ≤ fa (V2Sound.boxMidV2 b) := (w6_siToFQI_mem hA.v_mem).1
        linarith
      exact mkUnary (fun x hx => by rw [hconst x hx]; exact hgt_m) (hmem _ hA.v_mem).1 (hmem _ hA.v_mem).2.1
        (fun x hx => by rw [hconst x hx]; exact (hmem _ hA.v_mem).2)
  | lin v g =>
    dsimp only [SJet56.val] at hR
    cases h1 : siMatanInterval56 v with
    | none => simp [h1] at hR
    | some p1 =>
      rcases p1 with ⟨Fv, Fpv, _⟩
      cases h2 : siMatanInterval56 (sVB56 (mkSBox56 b) (.lin v g)) with
      | none => simp [h1, h2] at hR
      | some p2 =>
        rcases p2 with ⟨_, Fpb, Fppb⟩; simp only [h1, h2, Option.some.injEq] at hR; subst hR
        obtain ⟨_, hmem1⟩ := siMatanInterval56_sound h1; obtain ⟨hgt2, hmem2⟩ := siMatanInterval56_sound h2
        exact mkUnary (fun x hx => by linarith [(w6_siToFQI_mem (V2Sound.sVB56_mem hb hA hx)).1])
          (hmem1 _ hA.v_mem).1 (hmem1 _ hA.v_mem).2.1 (fun x hx => (hmem2 _ (V2Sound.sVB56_mem hb hA hx)).2)
  | full v g e =>
    dsimp only [SJet56.val] at hR
    cases h1 : siMatanInterval56 v with
    | none => simp [h1] at hR
    | some p1 =>
      rcases p1 with ⟨Fv, Fpv, _⟩
      cases h2 : siMatanInterval56 (sVB56 (mkSBox56 b) (.full v g e)) with
      | none => simp [h1, h2] at hR
      | some p2 =>
        rcases p2 with ⟨_, Fpb, Fppb⟩; simp only [h1, h2, Option.some.injEq] at hR; subst hR
        obtain ⟨_, hmem1⟩ := siMatanInterval56_sound h1; obtain ⟨hgt2, hmem2⟩ := siMatanInterval56_sound h2
        exact mkUnary (fun x hx => by linarith [(w6_siToFQI_mem (V2Sound.sVB56_mem hb hA hx)).1])
          (hmem1 _ hA.v_mem).1 (hmem1 _ hA.v_mem).2.1 (fun x hx => (hmem2 _ (V2Sound.sVB56_mem hb hA hx)).2)

/-! ## 4. Direct 3D Evaluator `evalWtFlat56` & `checkWtTreeFlat56` Soundness -/

noncomputable def wtDelta3d (x4 x5 x6 : ℝ) : ℝ :=
  4 * (x4 * x5 + x4 * x6 + x5 * x6) - 2 * (x4 * x4 + x5 * x5 + x6 * x6) - x4 * x5 * x6

noncomputable def wtSolTerm3d (ya yb xa xb xc d : ℝ) : ℝ :=
  let A := ya * yb * (Real.sqrt 2 + (ya + yb) * (1 / 2)) + (xa + xb - xc) * (Real.sqrt 2 * (1 / 2))
  matan (d * ((A⁻¹ * A⁻¹) * (1 / 4))) * A⁻¹

noncomputable def wtDihTerm3d (ya xa xb xc d : ℝ) : ℝ :=
  let f := ya * (xb + xc - xa)
  (f⁻¹ * 2) * matan ((d * 4) * (f⁻¹ * f⁻¹))

noncomputable def wtTargetFun3d (m4 sub008 : Bool) (z : Fin 6 → ℝ) : ℝ :=
  let y4 := z 0; let y5 := z 1; let y6 := z 2
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let d := wtDelta3d x4 x5 x6
  let s1 := wtSolTerm3d y5 y4 x5 x4 x6 d
  let s2 := wtSolTerm3d y6 y5 x6 x5 x4 d
  let s3 := wtSolTerm3d y4 y6 x4 x6 x5 d
  let d4 := wtDihTerm3d y4 x4 x5 x6 d
  let d5 := wtDihTerm3d y5 x5 x6 x4 d
  let d6 := wtDihTerm3d y6 x6 x4 x5 d
  let acc0 := (1 / 12 : ℝ) - (s1 + s2 + s3) * ((4 * mm1 / Real.pi) * (1 / 2))
  let w5 := ((63 / 25 : ℝ) - y5) * d5
  let w6 := ((63 / 25 : ℝ) - y6) * d6
  let wSum := if m4 then (w5 + w6) + ((63 / 25 : ℝ) - y4) * d4 else w5 + w6
  let acc1 := acc0 + wSum * gchi1R
  if sub008 then acc1 - d4 * (1 / 125 : ℝ) else acc1

private theorem evalWtSol56_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fya fyb fxa fxb fxc fd : (Fin 6 → ℝ) → ℝ} {ya yb xa xb xc d R : SJet56}
    (hya : V2Sound.SActiveEncl (mkSBox56 b) b fya ya) (hyb : V2Sound.SActiveEncl (mkSBox56 b) b fyb yb)
    (hxa : V2Sound.SActiveEncl (mkSBox56 b) b fxa xa) (hxb : V2Sound.SActiveEncl (mkSBox56 b) b fxb xb)
    (hxc : V2Sound.SActiveEncl (mkSBox56 b) b fxc xc) (hd : V2Sound.SActiveEncl (mkSBox56 b) b fd d)
    (hR : evalWtSol56 (mkSBox56 b) ya yb xa xb xc d = some R) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun z => wtSolTerm3d (fya z) (fyb z) (fxa z) (fxb z) (fxc z) (fd z)) R := by
  unfold evalWtSol56 at hR; dsimp only at hR
  set A := sAddJet56 (sMulJetS56 (mkSBox56 b) (sMulJetS56 (mkSBox56 b) ya yb)
    (sAddJet56 (.const siSqrt2_56) (sMulJetK56 (sAddJet56 ya yb) siHalf56W6)))
    (sMulJetK56 (sSubJet56 (sAddJet56 xa xb) xc) siSqrt2Half_56)
  have hA := V2Sound.sActiveEncl_add hb
    (V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_mulS hb hya hyb)
      (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_const _ siMem_siSqrt2_56)
        (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb hya hyb) (V2Sound.sActiveEncl_const _ siMem_siHalf56W6))))
    (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hxa hxb) hxc) (V2Sound.sActiveEncl_const _ siMem_siSqrt2Half_56))
  cases hiA : sInvJet56 true (mkSBox56 b) A with
  | none => simp [A, hiA] at hR
  | some invA =>
    simp only [hiA] at hR
    have hinvA := (V2Sound.sActiveEncl_inv hb hA hiA).2
    have ht := V2Sound.sActiveEncl_mulS hb hd (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_sqr hb hinvA) (V2Sound.sActiveEncl_const _ siMem_siQtr56W6))
    cases hmt : sMatanJet56 (mkSBox56 b) (sMulJetS56 (mkSBox56 b) d (sMulJetK56 (sSqrJet56 (mkSBox56 b) invA) siQtr56W6)) with
    | none => simp [hmt] at hR
    | some mt => simp only [hmt, Option.some.injEq] at hR; subst hR; exact V2Sound.sActiveEncl_mulS hb (sMatanJet56_sound hb ht hmt) hinvA

private theorem evalWtDih56_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fya fxa fxb fxc fd : (Fin 6 → ℝ) → ℝ} {ya xa xb xc d d4x R : SJet56}
    (hya : V2Sound.SActiveEncl (mkSBox56 b) b fya ya) (hxa : V2Sound.SActiveEncl (mkSBox56 b) b fxa xa)
    (hxb : V2Sound.SActiveEncl (mkSBox56 b) b fxb xb) (hxc : V2Sound.SActiveEncl (mkSBox56 b) b fxc xc)
    (hd4x : V2Sound.SActiveEncl (mkSBox56 b) b (fun z => fd z * 4) d4x)
    (hR : evalWtDih56 (mkSBox56 b) ya xa xb xc d d4x = some R) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun z => wtDihTerm3d (fya z) (fxa z) (fxb z) (fxc z) (fd z)) R := by
  unfold evalWtDih56 at hR; dsimp only at hR
  set f := sMulJetS56 (mkSBox56 b) ya (sSubJet56 (sAddJet56 xb xc) xa)
  have hf := V2Sound.sActiveEncl_mulS hb hya (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hxb hxc) hxa)
  cases hiF : sInvJet56 true (mkSBox56 b) f with
  | none => simp [f, hiF] at hR
  | some invF =>
    simp only [hiF] at hR
    have hinvF := (V2Sound.sActiveEncl_inv hb hf hiF).2
    have ht := V2Sound.sActiveEncl_mulS hb hd4x (V2Sound.sActiveEncl_sqr hb hinvF)
    cases hmt : sMatanJet56 (mkSBox56 b) (sMulJetS56 (mkSBox56 b) d4x (sSqrJet56 (mkSBox56 b) invF)) with
    | none => simp [hmt] at hR
    | some mt =>
      simp only [hmt, Option.some.injEq] at hR; subst hR
      exact V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_mulK hb hinvF (V2Sound.sActiveEncl_const _ siMem_siTwo56W6)) (sMatanJet56_sound hb ht hmt)

theorem cbox3dOf6_valid {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true) :
    boxValidB (cbox3dOf6 cur).lo (cbox3dOf6 cur).hi = true := by
  unfold boxValidB at hv ⊢; rw [List.all_eq_true] at hv ⊢
  intro i _; fin_cases i
  · exact hv 3 (by simp)
  · exact hv 4 (by simp)
  · exact hv 5 (by simp)
  · dsimp only [cbox3dOf6, vec6]; decide
  · dsimp only [cbox3dOf6, vec6]; decide
  · dsimp only [cbox3dOf6, vec6]; decide

private theorem evalWtFlat56_sound {m4 sub008 : Bool} {cur : CBox6}
    (hv : boxValidB cur.lo cur.hi = true) {r : SJet56}
    (hr : evalWtFlat56 m4 sub008 (mkSBox56 (cbox3dOf6 cur)) = some r) :
    V2Sound.SActiveEncl (mkSBox56 (cbox3dOf6 cur)) (cbox3dOf6 cur) (wtTargetFun3d m4 sub008) r := by
  let b3 := cbox3dOf6 cur; let sb := mkSBox56 b3
  have hb : V2Sound.SBoxOk sb b3 := V2Sound.mkSBox56_ok (cbox3dOf6_valid hv)
  let y4 : SJet56 := if sb.a.a0 then .lin sb.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const sb.c.c0
  let y5 : SJet56 := if sb.a.a1 then .lin sb.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const sb.c.c1
  let y6 : SJet56 := if sb.a.a2 then .lin sb.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const sb.c.c2
  have hy4 : V2Sound.SActiveEncl sb b3 (fun z => z 0) y4 := V2Sound.sActiveEncl_coord hb 0 rfl
  have hy5 : V2Sound.SActiveEncl sb b3 (fun z => z 1) y5 := V2Sound.sActiveEncl_coord hb 1 rfl
  have hy6 : V2Sound.SActiveEncl sb b3 (fun z => z 2) y6 := V2Sound.sActiveEncl_coord hb 2 rfl
  have hx4 := V2Sound.sActiveEncl_sqr hb hy4; have hx5 := V2Sound.sActiveEncl_sqr hb hy5; have hx6 := V2Sound.sActiveEncl_sqr hb hy6
  have hsqSum := V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_sqr hb hx4) (V2Sound.sActiveEncl_sqr hb hx5)) (V2Sound.sActiveEncl_sqr hb hx6)
  have hx45 := V2Sound.sActiveEncl_mulS hb hx4 hx5
  have hpairSum := V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hx45 (V2Sound.sActiveEncl_mulS hb hx4 hx6)) (V2Sound.sActiveEncl_mulS hb hx5 hx6)
  have hd_raw := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_sub hb
    (V2Sound.sActiveEncl_mulK hb hpairSum (V2Sound.sActiveEncl_const _ siMem_siFour56W6))
    (V2Sound.sActiveEncl_mulK hb hsqSum (V2Sound.sActiveEncl_const _ siMem_siTwo56W6))) (V2Sound.sActiveEncl_mulS hb hx45 hx6)
  have hd := (show (fun z : Fin 6 → ℝ =>
      (z 0 * z 0 * (z 1 * z 1) + z 0 * z 0 * (z 2 * z 2) + z 1 * z 1 * (z 2 * z 2)) * 4 -
        (z 0 * z 0 * (z 0 * z 0) + z 1 * z 1 * (z 1 * z 1) + z 2 * z 2 * (z 2 * z 2)) * 2 -
        z 0 * z 0 * (z 1 * z 1) * (z 2 * z 2)) =
      fun (z : Fin 6 → ℝ) => wtDelta3d (z 0 * z 0) (z 1 * z 1) (z 2 * z 2) from funext fun z => by unfold wtDelta3d; ring) ▸ hd_raw
  have hd4x := V2Sound.sActiveEncl_mulK hb hd (V2Sound.sActiveEncl_const _ siMem_siFour56W6)
  unfold evalWtFlat56 evalWtFlat56Body at hr; dsimp only at hr
  cases hs1 : evalWtSol56 sb y5 y4 _ _ _ _ with
  | none => rw [hs1] at hr; cases hr
  | some s1 =>
  rw [hs1] at hr
  cases hs2 : evalWtSol56 sb y6 y5 _ _ _ _ with
  | none => rw [hs2] at hr; cases hr
  | some s2 =>
  rw [hs2] at hr
  cases hs3 : evalWtSol56 sb y4 y6 _ _ _ _ with
  | none => rw [hs3] at hr; cases hr
  | some s3 =>
  rw [hs3] at hr
  cases hd4 : evalWtDih56 sb y4 _ _ _ _ _ with
  | none => rw [hd4] at hr; cases hr
  | some d4 =>
  rw [hd4] at hr
  cases hd5 : evalWtDih56 sb y5 _ _ _ _ _ with
  | none => rw [hd5] at hr; cases hr
  | some d5 =>
  rw [hd5] at hr
  cases hd6 : evalWtDih56 sb y6 _ _ _ _ _ with
  | none => rw [hd6] at hr; cases hr
  | some d6 =>
  rw [hd6] at hr; injection hr with hr; subst hr
  have hs1E := evalWtSol56_sound hb hy5 hy4 hx5 hx4 hx6 hd hs1
  have hs2E := evalWtSol56_sound hb hy6 hy5 hx6 hx5 hx4 hd hs2
  have hs3E := evalWtSol56_sound hb hy4 hy6 hx4 hx6 hx5 hd hs3
  have hd4E := evalWtDih56_sound hb hy4 hx4 hx5 hx6 hd4x hd4
  have hd5E := evalWtDih56_sound hb hy5 hx5 hx6 hx4 hd4x hd5
  have hd6E := evalWtDih56_sound hb hy6 hx6 hx4 hx5 hd4x hd6
  have hacc0 := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_siOne12_56)
    (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hs1E hs2E) hs3E) (V2Sound.sActiveEncl_const _ siMem_siTwoMm1Pi_56))
  have hw5 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy5) hd5E
  have hw6 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy6) hd6E
  have hw4 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy4) hd4E
  cases m4 <;> cases sub008 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact V2Sound.sActiveEncl_add hb hacc0 (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb hw5 hw6) (V2Sound.sActiveEncl_const _ siMem_siGchi1_56))
  · exact V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hacc0 (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb hw5 hw6) (V2Sound.sActiveEncl_const _ siMem_siGchi1_56)))
      (V2Sound.sActiveEncl_mulK hb hd4E (V2Sound.sActiveEncl_const _ siMem_siOne125_56))
  · exact V2Sound.sActiveEncl_add hb hacc0 (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hw5 hw6) hw4) (V2Sound.sActiveEncl_const _ siMem_siGchi1_56))
  · exact V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hacc0 (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hw5 hw6) hw4) (V2Sound.sActiveEncl_const _ siMem_siGchi1_56)))
      (V2Sound.sActiveEncl_mulK hb hd4E (V2Sound.sActiveEncl_const _ siMem_siOne125_56))

private theorem mem_cbox3dOf6 {cur : CBox6} {y : Fin 6 → ℝ} (hy : (tBox cur).mem y) :
    (tBox (cbox3dOf6 cur)).mem (vec6 (y 3) (y 4) (y 5) 0 0 0) := fun i => by
  fin_cases i
  · exact hy 3
  · exact hy 4
  · exact hy 5
  · simp [tBox, cbox3dOf6, vec6, qrToQ_def]
  · simp [tBox, cbox3dOf6, vec6, qrToQ_def]
  · simp [tBox, cbox3dOf6, vec6, qrToQ_def]

/-- **MASTER `FlatCoreV2` SOUNDNESS FOR `W6_Wt0` & `W6_Wt1`**:
Proves `0 < wtTargetFun3d m4 sub008 (vec6 (y 3) (y 4) (y 5) 0 0 0)` on the entire root box! -/
theorem checkWtTreeFlat56_sound (m4 sub008 : Bool) :
    ∀ (t : MatanTree) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      checkWtTreeFlat56 m4 sub008 symPairs cur t = true →
      ∀ y, (tBox cur).mem y → (∀ p ∈ symPairs, y p.1 ≤ y p.2) →
        0 < wtTargetFun3d m4 sub008 (vec6 (y 3) (y 4) (y 5) 0 0 0)
  | .k2t, _, cur, hchk, y, hy, _ => by
    unfold checkWtTreeFlat56 at hchk; split at hchk
    · rename_i hv
      cases hr : evalWtFlat56 m4 sub008 (mkSBox56 (cbox3dOf6 cur)) with
      | none => simp [hr] at hchk
      | some r => simp only [hr] at hchk; exact V2Sound.sSlackOk56_pos (V2Sound.mkSBox56_ok (cbox3dOf6_valid hv)) (evalWtFlat56_sound hv hr) hchk _ (mem_cbox3dOf6 hy)
    · cases hchk
  | .dualChol lam, _, cur, hchk, y, hy, _ => by
    unfold checkWtTreeFlat56 at hchk; split at hchk
    · rename_i hv
      cases hr : evalWtFlat56 m4 sub008 (mkSBox56 (cbox3dOf6 cur)) with
      | none => simp [hr] at hchk
      | some r => simp only [hr] at hchk; exact sCheckDualChol56_pos (cbox3dOf6_valid hv) (evalWtFlat56_sound hv hr) (lam3dOf6 lam) hchk _ (mem_cbox3dOf6 hy)
    · cases hchk
  | .bisect dim cut l r, sp, cur, hchk, y, hy, hsp => by
    unfold checkWtTreeFlat56 at hchk; simp only [Bool.and_eq_true] at hchk
    rcases le_total (y dim) (qrToQ cut : ℝ) with hle | hge
    · refine checkWtTreeFlat56_sound m4 sub008 l sp (boxSplitLeft cur dim cut) hchk.1.2 y (fun i => ?_) hsp
      by_cases h : i = dim
      · subst h; simp [tBox, boxSplitLeft]; exact ⟨(hy i).1, hle⟩
      · simp [tBox, boxSplitLeft, h]; exact hy i
    · refine checkWtTreeFlat56_sound m4 sub008 r sp (boxSplitRight cur dim cut) hchk.2 y (fun i => ?_) hsp
      by_cases h : i = dim
      · subst h; simp [tBox, boxSplitRight]; exact ⟨hge, (hy i).2⟩
      · simp [tBox, boxSplitRight, h]; exact hy i
  | .monoPin dim toHi child, sp, cur, hchk, y, hy, hsp => by
    unfold checkWtTreeFlat56 at hchk; split at hchk
    · rename_i hstep; unfold checkWtMonoStepFlat56 at hstep; split at hstep
      · rename_i hv
        cases hd3 : dim3dOf6 dim with
        | none => simp [hd3] at hstep
        | some d3 =>
          simp only [hd3] at hstep
          cases hr : evalWtFlat56 m4 sub008 (mkSBox56 (cbox3dOf6 cur)) with
          | none => simp [hr] at hstep
          | some r =>
            simp only [hr] at hstep
            have hle := sCheckMonoDir56_sound (cbox3dOf6_valid hv) (evalWtFlat56_sound hv hr) d3 toHi hstep _ (mem_cbox3dOf6 hy)
            let y' : Fin 6 → ℝ := Function.update y dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ))
            have hpos_pin := checkWtTreeFlat56_sound m4 sub008 child _ (boxPinFace cur dim toHi) hchk y'
              (fun i => by
                by_cases h : i = dim
                · subst h; cases toHi <;> simp [y', tBox, boxPinFace]
                · simp [y', tBox, boxPinFace, h]; exact hy i)
              (fun p hp => by
                obtain ⟨hp_in, hfilt⟩ := List.mem_filter.mp hp; have horig := hsp p hp_in
                cases toHi with
                | true =>
                  simp only [↓reduceIte, bne_iff_ne, ne_eq] at hfilt
                  by_cases h2 : p.2 = dim
                  · simp only [y', Function.update_of_ne hfilt, h2, Function.update_self, ↓reduceIte]; rw [h2] at horig; exact le_trans horig (hy dim).2
                  · simp only [y', Function.update_of_ne hfilt, Function.update_of_ne h2]; exact horig
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hfilt
                  by_cases h1 : p.1 = dim
                  · simp only [y', h1, Function.update_self, Function.update_of_ne hfilt, Bool.false_eq_true, ↓reduceIte]; rw [h1] at horig; exact le_trans (hy dim).1 horig
                  · simp only [y', Function.update_of_ne h1, Function.update_of_ne hfilt]; exact horig)
            have hupd_eq : Function.update (vec6 (y 3) (y 4) (y 5) 0 0 0) d3
                (if toHi then (qrToQ ((cbox3dOf6 cur).hi d3) : ℝ) else (qrToQ ((cbox3dOf6 cur).lo d3) : ℝ)) = vec6 (y' 3) (y' 4) (y' 5) 0 0 0 := by
              funext i; fin_cases dim <;> simp only [dim3dOf6, Option.some.injEq, reduceCtorEq] at hd3
              · subst hd3; fin_cases i <;> cases toHi <;> simp [y', cbox3dOf6, vec6]
              · subst hd3; fin_cases i <;> cases toHi <;> simp [y', cbox3dOf6, vec6]
              · subst hd3; fin_cases i <;> cases toHi <;> simp [y', cbox3dOf6, vec6]
            rw [hupd_eq] at hle; exact lt_of_lt_of_le hpos_pin hle
      · cases hstep
    · cases hchk
  | .symPrune a b, sp, cur, hchk, y, hy, hsp => by
    unfold checkWtTreeFlat56 at hchk; simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨pa, pb⟩, hp_in, hp_eq⟩ := List.any_eq_true.mp hchk.1
    simp only [Bool.and_eq_true, beq_iff_eq] at hp_eq; rcases hp_eq with ⟨rfl, rfl⟩
    have hba : (qrToQ (cur.hi pb) : ℝ) < (qrToQ (cur.lo pa) : ℝ) := by exact_mod_cast (qrVal_lt _ _).mp hchk.2
    have hxa := (hy pa).1; have hxb := (hy pb).2; dsimp only [tBox] at hxa hxb
    linarith [hsp (pa, pb) hp_in, hxa, hxb]

/-! ## 5. Direct 3D Evaluator `evalWt2AFlat56` & `checkWt2ATreeFlat56` Soundness (Cell3) -/

noncomputable def wt2ATargetFun3d (m4 m5 sub016 : Bool) (z : Fin 6 → ℝ) : ℝ :=
  let y4 := z 0; let y5 := z 1; let y6 := z 2
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let d := wtDelta3d x4 x5 x6
  let s1 := wtSolTerm3d y5 y4 x5 x4 x6 d
  let s2 := wtSolTerm3d y6 y5 x6 x5 x4 d
  let s3 := wtSolTerm3d y4 y6 x4 x6 x5 d
  let d4 := wtDihTerm3d y4 x4 x5 x6 d
  let d5 := wtDihTerm3d y5 x5 x6 x4 d
  let d6 := wtDihTerm3d y6 x6 x4 x5 d
  let acc0 := (1 / 12 : ℝ) - (s1 + s2 + s3) * ((4 * mm1 / Real.pi) * (1 / 2))
  let w6 := ((63 / 25 : ℝ) - y6) * d6
  let w5 := if m5 then w6 + ((63 / 25 : ℝ) - y5) * d5 else w6
  let wSum := if m4 then w5 + ((63 / 25 : ℝ) - y4) * d4 else w5
  let acc1 := acc0 + wSum * gchi1R
  if sub016 then acc1 - d4 * (2 / 125 : ℝ) else acc1

theorem evalWt2AFlat56_sound {m4 m5 sub016 : Bool} {cur : CBox6}
    (hv : boxValidB cur.lo cur.hi = true) {r : SJet56}
    (hr : evalWt2AFlat56 m4 m5 sub016 (mkSBox56 (cbox3dOf6 cur)) = some r) :
    V2Sound.SActiveEncl (mkSBox56 (cbox3dOf6 cur)) (cbox3dOf6 cur) (wt2ATargetFun3d m4 m5 sub016) r := by
  let b3 := cbox3dOf6 cur; let sb := mkSBox56 b3
  have hb : V2Sound.SBoxOk sb b3 := V2Sound.mkSBox56_ok (cbox3dOf6_valid hv)
  let y4 : SJet56 := if sb.a.a0 then .lin sb.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const sb.c.c0
  let y5 : SJet56 := if sb.a.a1 then .lin sb.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const sb.c.c1
  let y6 : SJet56 := if sb.a.a2 then .lin sb.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const sb.c.c2
  have hy4 : V2Sound.SActiveEncl sb b3 (fun z => z 0) y4 := V2Sound.sActiveEncl_coord hb 0 rfl
  have hy5 : V2Sound.SActiveEncl sb b3 (fun z => z 1) y5 := V2Sound.sActiveEncl_coord hb 1 rfl
  have hy6 : V2Sound.SActiveEncl sb b3 (fun z => z 2) y6 := V2Sound.sActiveEncl_coord hb 2 rfl
  have hx4 := V2Sound.sActiveEncl_sqr hb hy4; have hx5 := V2Sound.sActiveEncl_sqr hb hy5; have hx6 := V2Sound.sActiveEncl_sqr hb hy6
  have hsqSum := V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_sqr hb hx4) (V2Sound.sActiveEncl_sqr hb hx5)) (V2Sound.sActiveEncl_sqr hb hx6)
  have hx45 := V2Sound.sActiveEncl_mulS hb hx4 hx5
  have hpairSum := V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hx45 (V2Sound.sActiveEncl_mulS hb hx4 hx6)) (V2Sound.sActiveEncl_mulS hb hx5 hx6)
  have hd_raw := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_sub hb
    (V2Sound.sActiveEncl_mulK hb hpairSum (V2Sound.sActiveEncl_const _ siMem_siFour56W6))
    (V2Sound.sActiveEncl_mulK hb hsqSum (V2Sound.sActiveEncl_const _ siMem_siTwo56W6))) (V2Sound.sActiveEncl_mulS hb hx45 hx6)
  have hd := (show (fun z : Fin 6 → ℝ =>
      (z 0 * z 0 * (z 1 * z 1) + z 0 * z 0 * (z 2 * z 2) + z 1 * z 1 * (z 2 * z 2)) * 4 -
        (z 0 * z 0 * (z 0 * z 0) + z 1 * z 1 * (z 1 * z 1) + z 2 * z 2 * (z 2 * z 2)) * 2 -
        z 0 * z 0 * (z 1 * z 1) * (z 2 * z 2)) =
      fun (z : Fin 6 → ℝ) => wtDelta3d (z 0 * z 0) (z 1 * z 1) (z 2 * z 2) from funext fun z => by unfold wtDelta3d; ring) ▸ hd_raw
  have hd4x := V2Sound.sActiveEncl_mulK hb hd (V2Sound.sActiveEncl_const _ siMem_siFour56W6)
  unfold evalWt2AFlat56 evalWt2AFlat56Body at hr; dsimp only at hr
  cases hs1 : evalWtSol56 sb y5 y4 _ _ _ _ with
  | none => rw [hs1] at hr; cases hr
  | some s1 =>
  rw [hs1] at hr
  cases hs2 : evalWtSol56 sb y6 y5 _ _ _ _ with
  | none => rw [hs2] at hr; cases hr
  | some s2 =>
  rw [hs2] at hr
  cases hs3 : evalWtSol56 sb y4 y6 _ _ _ _ with
  | none => rw [hs3] at hr; cases hr
  | some s3 =>
  rw [hs3] at hr
  cases hd6 : evalWtDih56 sb y6 _ _ _ _ _ with
  | none => rw [hd6] at hr; cases hr
  | some d6 =>
  rw [hd6] at hr
  cases hd5 : (if m5 then evalWtDih56 sb y5 _ _ _ _ _ else some (.const .zero)) with
  | none => rw [hd5] at hr; cases hr
  | some d5 =>
  rw [hd5] at hr
  cases hd4 : (if m4 || sub016 then evalWtDih56 sb y4 _ _ _ _ _ else some (.const .zero)) with
  | none => rw [hd4] at hr; cases hr
  | some d4 =>
  rw [hd4] at hr; injection hr with hr; subst hr
  have hs1E := evalWtSol56_sound hb hy5 hy4 hx5 hx4 hx6 hd hs1
  have hs2E := evalWtSol56_sound hb hy6 hy5 hx6 hx5 hx4 hd hs2
  have hs3E := evalWtSol56_sound hb hy4 hy6 hx4 hx6 hx5 hd hs3
  have hd6E := evalWtDih56_sound hb hy6 hx6 hx4 hx5 hd4x hd6
  have hacc0 := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_siOne12_56)
    (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hs1E hs2E) hs3E) (V2Sound.sActiveEncl_const _ siMem_siTwoMm1Pi_56))
  have hw6 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy6) hd6E
  have hd5E : m5 = true → V2Sound.SActiveEncl sb b3 (fun z => wtDihTerm3d (z 1) (z 1 * z 1) (z 2 * z 2) (z 0 * z 0) (wtDelta3d (z 0 * z 0) (z 1 * z 1) (z 2 * z 2))) d5 := by
    intro hm5; subst hm5; simp only [↓reduceIte] at hd5; exact evalWtDih56_sound hb hy5 hx5 hx6 hx4 hd4x hd5
  have hd4E : (m4 || sub016) = true → V2Sound.SActiveEncl sb b3 (fun z => wtDihTerm3d (z 0) (z 0 * z 0) (z 1 * z 1) (z 2 * z 2) (wtDelta3d (z 0 * z 0) (z 1 * z 1) (z 2 * z 2))) d4 := by
    intro h4; simp only [h4, ↓reduceIte] at hd4; exact evalWtDih56_sound hb hy4 hx4 hx5 hx6 hd4x hd4
  cases m4 <;> cases m5 <;> cases sub016 <;> simp only [Bool.false_eq_true, Bool.or_self, Bool.or_true, Bool.true_or, ↓reduceIte]
  · exact V2Sound.sActiveEncl_add hb hacc0 (V2Sound.sActiveEncl_mulK hb hw6 (V2Sound.sActiveEncl_const _ siMem_siGchi1_56))
  · exact V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hacc0 (V2Sound.sActiveEncl_mulK hb hw6 (V2Sound.sActiveEncl_const _ siMem_siGchi1_56)))
      (V2Sound.sActiveEncl_mulK hb (hd4E rfl) (V2Sound.sActiveEncl_const _ siMem_siTwo125_56))
  · have hw5 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy5) (hd5E rfl)
    exact V2Sound.sActiveEncl_add hb hacc0 (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb hw6 hw5) (V2Sound.sActiveEncl_const _ siMem_siGchi1_56))
  · have hw5 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy5) (hd5E rfl)
    exact V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hacc0 (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb hw6 hw5) (V2Sound.sActiveEncl_const _ siMem_siGchi1_56)))
      (V2Sound.sActiveEncl_mulK hb (hd4E rfl) (V2Sound.sActiveEncl_const _ siMem_siTwo125_56))
  · have hw4 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy4) (hd4E rfl)
    exact V2Sound.sActiveEncl_add hb hacc0 (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb hw6 hw4) (V2Sound.sActiveEncl_const _ siMem_siGchi1_56))
  · have hw4 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy4) (hd4E rfl)
    exact V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hacc0 (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb hw6 hw4) (V2Sound.sActiveEncl_const _ siMem_siGchi1_56)))
      (V2Sound.sActiveEncl_mulK hb (hd4E rfl) (V2Sound.sActiveEncl_const _ siMem_siTwo125_56))
  · have hw5 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy5) (hd5E rfl)
    have hw4 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy4) (hd4E rfl)
    exact V2Sound.sActiveEncl_add hb hacc0 (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hw6 hw5) hw4) (V2Sound.sActiveEncl_const _ siMem_siGchi1_56))
  · have hw5 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy5) (hd5E rfl)
    have hw4 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy4) (hd4E rfl)
    exact V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hacc0 (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hw6 hw5) hw4) (V2Sound.sActiveEncl_const _ siMem_siGchi1_56)))
      (V2Sound.sActiveEncl_mulK hb (hd4E rfl) (V2Sound.sActiveEncl_const _ siMem_siTwo125_56))

/-- **MASTER `FlatCoreV2` SOUNDNESS FOR Cell3 (`wt0sqrt8`, `wt2A`)**. -/
theorem checkWt2ATreeFlat56_sound (m4 m5 sub016 : Bool) :
    ∀ (t : MatanTree) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      checkWt2ATreeFlat56 m4 m5 sub016 symPairs cur t = true →
      ∀ y, (tBox cur).mem y → (∀ p ∈ symPairs, y p.1 ≤ y p.2) →
        0 < wt2ATargetFun3d m4 m5 sub016 (vec6 (y 3) (y 4) (y 5) 0 0 0)
  | .k2t, _, cur, hchk, y, hy, _ => by
    unfold checkWt2ATreeFlat56 at hchk; split at hchk
    · rename_i hv
      cases hr : evalWt2AFlat56 m4 m5 sub016 (mkSBox56 (cbox3dOf6 cur)) with
      | none => simp [hr] at hchk
      | some r => simp only [hr] at hchk; exact V2Sound.sSlackOk56_pos (V2Sound.mkSBox56_ok (cbox3dOf6_valid hv)) (evalWt2AFlat56_sound hv hr) hchk _ (mem_cbox3dOf6 hy)
    · cases hchk
  | .dualChol lam, _, cur, hchk, y, hy, _ => by
    unfold checkWt2ATreeFlat56 at hchk; split at hchk
    · rename_i hv
      cases hr : evalWt2AFlat56 m4 m5 sub016 (mkSBox56 (cbox3dOf6 cur)) with
      | none => simp [hr] at hchk
      | some r => simp only [hr] at hchk; exact sCheckDualChol56_pos (cbox3dOf6_valid hv) (evalWt2AFlat56_sound hv hr) (lam3dOf6 lam) hchk _ (mem_cbox3dOf6 hy)
    · cases hchk
  | .bisect dim cut l r, sp, cur, hchk, y, hy, hsp => by
    unfold checkWt2ATreeFlat56 at hchk; simp only [Bool.and_eq_true] at hchk
    rcases le_total (y dim) (qrToQ cut : ℝ) with hle | hge
    · refine checkWt2ATreeFlat56_sound m4 m5 sub016 l sp (boxSplitLeft cur dim cut) hchk.1.2 y (fun i => ?_) hsp
      by_cases h : i = dim
      · subst h; simp [tBox, boxSplitLeft]; exact ⟨(hy i).1, hle⟩
      · simp [tBox, boxSplitLeft, h]; exact hy i
    · refine checkWt2ATreeFlat56_sound m4 m5 sub016 r sp (boxSplitRight cur dim cut) hchk.2 y (fun i => ?_) hsp
      by_cases h : i = dim
      · subst h; simp [tBox, boxSplitRight]; exact ⟨hge, (hy i).2⟩
      · simp [tBox, boxSplitRight, h]; exact hy i
  | .monoPin dim toHi child, sp, cur, hchk, y, hy, hsp => by
    unfold checkWt2ATreeFlat56 at hchk; split at hchk
    · rename_i hv
      cases hd3 : dim3dOf6 dim with
      | none => simp [hd3] at hchk
      | some d3 =>
        simp only [hd3] at hchk
        cases hr : evalWt2AFlat56 m4 m5 sub016 (mkSBox56 (cbox3dOf6 cur)) with
        | none => simp [hr] at hchk
        | some r =>
          simp only [hr] at hchk; split at hchk
          · rename_i hstep
            have hle := sCheckMonoDir56_sound (cbox3dOf6_valid hv) (evalWt2AFlat56_sound hv hr) d3 toHi hstep _ (mem_cbox3dOf6 hy)
            let y' : Fin 6 → ℝ := Function.update y dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ))
            have hpos_pin := checkWt2ATreeFlat56_sound m4 m5 sub016 child _ (boxPinFace cur dim toHi) hchk y'
              (fun i => by
                by_cases h : i = dim
                · subst h; cases toHi <;> simp [y', tBox, boxPinFace]
                · simp [y', tBox, boxPinFace, h]; exact hy i)
              (fun p hp => by
                obtain ⟨hp_in, hfilt⟩ := List.mem_filter.mp hp; have horig := hsp p hp_in
                cases toHi with
                | true =>
                  simp only [↓reduceIte, bne_iff_ne, ne_eq] at hfilt
                  by_cases h2 : p.2 = dim
                  · simp only [y', Function.update_of_ne hfilt, h2, Function.update_self, ↓reduceIte]; rw [h2] at horig; exact le_trans horig (hy dim).2
                  · simp only [y', Function.update_of_ne hfilt, Function.update_of_ne h2]; exact horig
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hfilt
                  by_cases h1 : p.1 = dim
                  · simp only [y', h1, Function.update_self, Function.update_of_ne hfilt, Bool.false_eq_true, ↓reduceIte]; rw [h1] at horig; exact le_trans (hy dim).1 horig
                  · simp only [y', Function.update_of_ne h1, Function.update_of_ne hfilt]; exact horig)
            have hupd_eq : Function.update (vec6 (y 3) (y 4) (y 5) 0 0 0) d3
                (if toHi then (qrToQ ((cbox3dOf6 cur).hi d3) : ℝ) else (qrToQ ((cbox3dOf6 cur).lo d3) : ℝ)) = vec6 (y' 3) (y' 4) (y' 5) 0 0 0 := by
              funext i; fin_cases dim <;> simp only [dim3dOf6, Option.some.injEq, reduceCtorEq] at hd3
              · subst hd3; fin_cases i <;> cases toHi <;> simp [y', cbox3dOf6, vec6]
              · subst hd3; fin_cases i <;> cases toHi <;> simp [y', cbox3dOf6, vec6]
              · subst hd3; fin_cases i <;> cases toHi <;> simp [y', cbox3dOf6, vec6]
            rw [hupd_eq] at hle; exact lt_of_lt_of_le hpos_pin hle
          · cases hchk
    · cases hchk
  | .symPrune a b, sp, cur, hchk, y, hy, hsp => by
    unfold checkWt2ATreeFlat56 at hchk; simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨pa, pb⟩, hp_in, hp_eq⟩ := List.any_eq_true.mp hchk.1
    simp only [Bool.and_eq_true, beq_iff_eq] at hp_eq; rcases hp_eq with ⟨rfl, rfl⟩
    have hba : (qrToQ (cur.hi pb) : ℝ) < (qrToQ (cur.lo pa) : ℝ) := by exact_mod_cast (qrVal_lt _ _).mp hchk.2
    have hxa := (hy pa).1; have hxb := (hy pb).2; dsimp only [tBox] at hxa hxb
    linarith [hsp (pa, pb) hp_in, hxa, hxb]

end Kepler.Nli.Tier1Diet.W64b5b
