/-
Kepler.Nli.Tier1Diet.W64b5b.MatanSound — Soundness for `MatanCore` (`pMatanPt`, `pMatanInterval`,
`pEvalRootMatan`, `checkMatanTree`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.W64b5b.MatanSeries
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Matan96Sound

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI (pS)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight tBox qrToQ qrVal qrVal_le qrVal_lt FoldI
  evalOxFunI evalOxFun6I evalOxFunI_eq_evalOxFun6I evalNodeFunI pqiMem oxLit7R
  qrToQ_def qrMid qrMid_val)
open Kepler.Nli.Engines.OxCompact.PJet96 (pintR InBox JetEncl96 StackEncl Lit7Sound
  pqiMem_add pqiMem_pMulS pPB_mem pVB_mem pAtanLoPoly_le_arctan arctan_le_pAtanHiPoly
  jetEncl_comp_unary pRuleSymK2_sound lit7Sound_oxLit7P)
open Kepler.Nli.Engines.LpCompact (pFloorDiv pCeilDiv pCheckDualChol wpOfBox
  boxMidR boxRadR boxRadR_nonneg boxRadR_le_wp boxPinFace memSymPair
  pSlackOk_pos pCheckDualChol_pos pCheckMonoDir_sound)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 2500000

/-! ## 1. Fixed-Point Arithmetic & Series Loop Invariants -/

private theorem ms_pFloor_mul_le {a b : Int} {x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : (a : ℝ) / pS ≤ x) (hby : (b : ℝ) / pS ≤ y) :
    ((OxI.pFloor (a * b) : Int) : ℝ) / pS ≤ x * y := by
  have hpS := ms_pS_pos_R
  have h1 : ((OxI.pFloor (a * b) : Int) : ℝ) / pS ≤ ((a : ℝ) / pS) * ((b : ℝ) / pS) :=
    le_trans (div_le_div_of_nonneg_right (ms_pFloor_le (a * b)) hpS.le) (le_of_eq (by push_cast; field_simp [ne_of_gt hpS]))
  exact le_trans h1 (mul_le_mul hax hby (div_nonneg (by exact_mod_cast hb) hpS.le) (le_trans (div_nonneg (by exact_mod_cast ha) hpS.le) hax))

private theorem ms_le_pCeil_mul {a b : Int} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxa : x ≤ (a : ℝ) / pS) (hyb : y ≤ (b : ℝ) / pS) :
    x * y ≤ ((OxI.pCeil (a * b) : Int) : ℝ) / pS := by
  have hpS := ms_pS_pos_R
  have h1 : ((a : ℝ) / pS) * ((b : ℝ) / pS) ≤ ((OxI.pCeil (a * b) : Int) : ℝ) / pS :=
    le_trans (le_of_eq (by push_cast; field_simp [ne_of_gt hpS])) (div_le_div_of_nonneg_right (ms_div_le_pCeil (a * b)) hpS.le)
  exact le_trans (mul_le_mul hxa hyb hy (le_trans hx hxa)) h1

private theorem ms_pFloorDiv_term_le {p m d : Int} {val : ℝ} (hm : 0 ≤ m) (hd : 0 < d) (hval : (p : ℝ) / pS ≤ val) :
    ((pFloorDiv (p * m) d : Int) : ℝ) / pS ≤ (m : ℝ) * val / d := by
  have hpS := ms_pS_pos_R
  have h1 := div_le_div_of_nonneg_right (ms_pFloorDiv_le (p * m) d hd) hpS.le
  rw [show ((p * m : Int) : ℝ) / d / pS = (m : ℝ) * ((p : ℝ) / pS) / d by push_cast; ring] at h1
  exact le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hval (by exact_mod_cast hm)) (by exact_mod_cast hd.le))

private theorem ms_term_le_pCeilDiv {p m d : Int} {val : ℝ} (hm : 0 ≤ m) (hd : 0 < d) (hval : val ≤ (p : ℝ) / pS) :
    (m : ℝ) * val / d ≤ ((pCeilDiv (p * m) d : Int) : ℝ) / pS := by
  have hpS := ms_pS_pos_R
  have h1 := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (p * m) d hd) hpS.le
  rw [show ((p * m : Int) : ℝ) / d / pS = (m : ℝ) * ((p : ℝ) / pS) / d by push_cast; ring] at h1
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hval (by exact_mod_cast hm)) (by exact_mod_cast hd.le)) h1

private theorem ms_pFloorDiv_scale_le {a d : Int} (hd : 0 < d) :
    (pFloorDiv (a * (pS : Int)) d : ℝ) / pS ≤ ((a : ℝ) / pS) / ((d : ℝ) / pS) := by
  have hpS := ms_pS_pos_R
  refine le_trans (div_le_div_of_nonneg_right (ms_pFloorDiv_le (a * (pS : Int)) d hd) hpS.le) (le_of_eq ?_)
  push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < d by exact_mod_cast hd)]

private theorem ms_le_pCeilDiv_scale {a d : Int} (hd : 0 < d) :
    ((a : ℝ) / pS) / ((d : ℝ) / pS) ≤ (pCeilDiv (a * (pS : Int)) d : ℝ) / pS := by
  have hpS := ms_pS_pos_R
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (a * (pS : Int)) d hd) hpS.le)
  push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < d by exact_mod_cast hd)]

private theorem ms_int_add_div (a b : Int) : ((a + b : Int) : ℝ) / pS = (a : ℝ) / pS + (b : ℝ) / pS := by push_cast; ring
private theorem ms_int_sub_div (a b : Int) : ((a - b : Int) : ℝ) / pS = (a : ℝ) / pS - (b : ℝ) / pS := by push_cast; ring

private theorem ms_series_step_terms {k : Nat} {plo phi : Int} {vr : ℝ}
    (hplo : (plo : ℝ) / pS ≤ vr ^ k) (hphi : vr ^ k ≤ (phi : ℝ) / pS) :
    let d0 : Int := Int.ofNat (2 * k + 1); let d1 : Int := Int.ofNat (2 * k + 3); let d2 : Int := Int.ofNat (2 * k + 5)
    let m1 : Int := Int.ofNat (k + 1); let m2 : Int := Int.ofNat ((k + 2) * (k + 1))
    (((pFloorDiv plo d0 : Int) : ℝ) / pS ≤ vr ^ k / (2 * (k : ℕ) + 1 : ℝ) ∧ vr ^ k / (2 * (k : ℕ) + 1 : ℝ) ≤ ((pCeilDiv phi d0 : Int) : ℝ) / pS) ∧
    (((pFloorDiv (plo * m1) d1 : Int) : ℝ) / pS ≤ ((k : ℕ) + 1 : ℝ) * vr ^ k / (2 * (k : ℕ) + 3 : ℝ) ∧ ((k : ℕ) + 1 : ℝ) * vr ^ k / (2 * (k : ℕ) + 3 : ℝ) ≤ ((pCeilDiv (phi * m1) d1 : Int) : ℝ) / pS) ∧
    (((pFloorDiv (plo * m2) d2 : Int) : ℝ) / pS ≤ ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * vr ^ k / (2 * (k : ℕ) + 5 : ℝ) ∧ ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * vr ^ k / (2 * (k : ℕ) + 5 : ℝ) ≤ ((pCeilDiv (phi * m2) d2 : Int) : ℝ) / pS) :=
  ⟨⟨by simpa using ms_pFloorDiv_term_le (p := plo) (m := 1) (d := Int.ofNat (2 * k + 1)) (by decide) (Int.natCast_pos.mpr (by omega)) hplo,
    by simpa using ms_term_le_pCeilDiv (p := phi) (m := 1) (d := Int.ofNat (2 * k + 1)) (by decide) (Int.natCast_pos.mpr (by omega)) hphi⟩,
   ⟨by simpa using ms_pFloorDiv_term_le (p := plo) (m := Int.ofNat (k + 1)) (d := Int.ofNat (2 * k + 3)) (Int.natCast_nonneg _) (Int.natCast_pos.mpr (by omega)) hplo,
    by simpa using ms_term_le_pCeilDiv (p := phi) (m := Int.ofNat (k + 1)) (d := Int.ofNat (2 * k + 3)) (Int.natCast_nonneg _) (Int.natCast_pos.mpr (by omega)) hphi⟩,
   ⟨by simpa [mul_assoc] using ms_pFloorDiv_term_le (p := plo) (m := Int.ofNat ((k + 2) * (k + 1))) (d := Int.ofNat (2 * k + 5)) (Int.natCast_nonneg _) (Int.natCast_pos.mpr (by omega)) hplo,
    by simpa [mul_assoc] using ms_term_le_pCeilDiv (p := phi) (m := Int.ofNat ((k + 2) * (k + 1))) (d := Int.ofNat (2 * k + 5)) (Int.natCast_nonneg _) (Int.natCast_pos.mpr (by omega)) hphi⟩⟩

private theorem matanPosSeriesAux_inv (x : Int) (hx : 0 ≤ x) :
    ∀ (rem k : Nat) (plo phi flo fhi fplo fphi fpplo fpphi : Int),
      let xr : ℝ := (x : ℝ) / pS
      0 ≤ plo → (plo : ℝ) / pS ≤ xr ^ k → xr ^ k ≤ (phi : ℝ) / pS →
      let res := matanPosSeriesAux x rem k plo phi flo fhi fplo fphi fpplo fpphi
      let s0 := ∑ j ∈ Finset.range rem, (-1 : ℝ) ^ (k + j) * xr ^ (k + j) / (2 * (k + j : ℕ) + 1 : ℝ)
      let s1 := ∑ j ∈ Finset.range rem, (-1 : ℝ) ^ (k + j + 1) * ((k + j : ℕ) + 1 : ℝ) * xr ^ (k + j) / (2 * (k + j : ℕ) + 3 : ℝ)
      let s2 := ∑ j ∈ Finset.range rem, (-1 : ℝ) ^ (k + j) * ((k + j : ℕ) + 2 : ℝ) * ((k + j : ℕ) + 1 : ℝ) * xr ^ (k + j) / (2 * (k + j : ℕ) + 5 : ℝ)
      ((res.1.1 : ℝ) / pS ≤ (flo : ℝ) / pS + s0 ∧ (fhi : ℝ) / pS + s0 ≤ (res.1.2 : ℝ) / pS) ∧
      ((res.2.1.1 : ℝ) / pS ≤ (fplo : ℝ) / pS + s1 ∧ (fphi : ℝ) / pS + s1 ≤ (res.2.1.2 : ℝ) / pS) ∧
      ((res.2.2.1.1 : ℝ) / pS ≤ (fpplo : ℝ) / pS + s2 ∧ (fpphi : ℝ) / pS + s2 ≤ (res.2.2.1.2 : ℝ) / pS) ∧
      xr ^ (k + rem) ≤ (res.2.2.2 : ℝ) / pS := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ hphi; simp [matanPosSeriesAux, hphi]
  | succ r ih =>
    intro k plo phi flo fhi fplo fphi fpplo fpphi xr hplo_nn hplo hphi
    have hxr_nn : 0 ≤ xr := div_nonneg (by exact_mod_cast hx) ms_pS_pos_R.le
    have hplo' : (OxI.pFloor (plo * x) : ℝ) / pS ≤ xr ^ (k + 1) := by rw [pow_succ]; exact ms_pFloor_mul_le hplo_nn hx hplo le_rfl
    have hphi' : xr ^ (k + 1) ≤ (OxI.pCeil (phi * x) : ℝ) / pS := by rw [pow_succ]; exact ms_le_pCeil_mul (pow_nonneg hxr_nn k) hxr_nn hphi le_rfl
    have hplo'_nn : 0 ≤ OxI.pFloor (plo * x) := Int.ediv_nonneg (mul_nonneg hplo_nn hx) ms_pS_pos_I.le
    obtain ⟨⟨ht0l, ht0h⟩, ⟨ht1l, ht1h⟩, ⟨ht2l, ht2h⟩⟩ := ms_series_step_terms hplo hphi
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (r + 1), f (k + j) = f k + ∑ j ∈ Finset.range r, f (k + 1 + j) :=
      fun f => by rw [Finset.sum_range_succ', Nat.add_zero, add_comm]; congr 1; exact Finset.sum_congr rfl fun j _ => congrArg f (by omega)
    by_cases hev : k % 2 == 0
    · have hm1 : (-1 : ℝ) ^ k = 1 := by
        have hk2 : k % 2 = 0 := by simpa using hev
        rw [show k = 2 * (k / 2) by omega, pow_mul]; norm_num
      have hm1s : (-1 : ℝ) ^ (k + 1) = -1 := by rw [pow_succ, hm1]; ring
      have hih := ih (k + 1) (OxI.pFloor (plo * x)) (OxI.pCeil (phi * x))
        (flo + pFloorDiv plo (Int.ofNat (2 * k + 1))) (fhi + pCeilDiv phi (Int.ofNat (2 * k + 1)))
        (fplo - pCeilDiv (phi * Int.ofNat (k + 1)) (Int.ofNat (2 * k + 3)))
        (fphi - pFloorDiv (plo * Int.ofNat (k + 1)) (Int.ofNat (2 * k + 3)))
        (fpplo + pFloorDiv (plo * Int.ofNat ((k + 2) * (k + 1))) (Int.ofNat (2 * k + 5)))
        (fpphi + pCeilDiv (phi * Int.ofNat ((k + 2) * (k + 1))) (Int.ofNat (2 * k + 5))) hplo'_nn hplo' hphi'
      dsimp only [matanPosSeriesAux]; simp only [hev, ↓reduceIte]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2⟩
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * xr ^ n / (2 * n + 1 : ℝ)), hm1, one_mul]; have := hih.1.1; rw [ms_int_add_div] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * xr ^ n / (2 * n + 1 : ℝ)), hm1, one_mul]; have := hih.1.2; rw [ms_int_add_div] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ)), hm1s]
        have := hih.2.1.1; rw [ms_int_sub_div] at this; linarith [show (-1 : ℝ) * ((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 3) = -(((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 3)) by ring]
      · rw [hsplit (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ)), hm1s]
        have := hih.2.1.2; rw [ms_int_sub_div] at this; linarith [show (-1 : ℝ) * ((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 3) = -(((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 3)) by ring]
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ)), hm1, one_mul]; have := hih.2.2.1.1; rw [ms_int_add_div] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ)), hm1, one_mul]; have := hih.2.2.1.2; rw [ms_int_add_div] at this; linarith
    · have hm1 : (-1 : ℝ) ^ k = -1 := by simp only [beq_iff_eq] at hev; rw [show k = 2 * (k / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
      have hm1s : (-1 : ℝ) ^ (k + 1) = 1 := by rw [pow_succ, hm1]; ring
      have hih := ih (k + 1) (OxI.pFloor (plo * x)) (OxI.pCeil (phi * x))
        (flo - pCeilDiv phi (Int.ofNat (2 * k + 1))) (fhi - pFloorDiv plo (Int.ofNat (2 * k + 1)))
        (fplo + pFloorDiv (plo * Int.ofNat (k + 1)) (Int.ofNat (2 * k + 3)))
        (fphi + pCeilDiv (phi * Int.ofNat (k + 1)) (Int.ofNat (2 * k + 3)))
        (fpplo - pCeilDiv (phi * Int.ofNat ((k + 2) * (k + 1))) (Int.ofNat (2 * k + 5)))
        (fpphi - pFloorDiv (plo * Int.ofNat ((k + 2) * (k + 1))) (Int.ofNat (2 * k + 5))) hplo'_nn hplo' hphi'
      dsimp only [matanPosSeriesAux]; simp only [hev, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2⟩
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * xr ^ n / (2 * n + 1 : ℝ)), hm1]; have := hih.1.1; rw [ms_int_sub_div] at this
        linarith [show (-1 : ℝ) * xr ^ k / (2 * (k : ℝ) + 1) = -(xr ^ k / (2 * (k : ℝ) + 1)) by ring]
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * xr ^ n / (2 * n + 1 : ℝ)), hm1]; have := hih.1.2; rw [ms_int_sub_div] at this
        linarith [show (-1 : ℝ) * xr ^ k / (2 * (k : ℝ) + 1) = -(xr ^ k / (2 * (k : ℝ) + 1)) by ring]
      · rw [hsplit (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ)), hm1s, one_mul]; have := hih.2.1.1; rw [ms_int_add_div] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ)), hm1s, one_mul]; have := hih.2.1.2; rw [ms_int_add_div] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ)), hm1]; have := hih.2.2.1.1; rw [ms_int_sub_div] at this
        linarith [show (-1 : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 5) = -(((k : ℝ) + 2) * ((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 5)) by ring]
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ)), hm1]; have := hih.2.2.1.2; rw [ms_int_sub_div] at this
        linarith [show (-1 : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 5) = -(((k : ℝ) + 2) * ((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 5)) by ring]

private theorem matanNegSeriesAux_inv (rI : Int) (hr : 0 ≤ rI) :
    ∀ (rem k : Nat) (plo phi flo fhi fplo fphi fpplo fpphi : Int),
      let rr : ℝ := (rI : ℝ) / pS
      0 ≤ plo → (plo : ℝ) / pS ≤ rr ^ k → rr ^ k ≤ (phi : ℝ) / pS →
      let res := matanNegSeriesAux rI rem k plo phi flo fhi fplo fphi fpplo fpphi
      let s0 := ∑ j ∈ Finset.range rem, rr ^ (k + j) / (2 * (k + j : ℕ) + 1 : ℝ)
      let s1 := ∑ j ∈ Finset.range rem, ((k + j : ℕ) + 1 : ℝ) * rr ^ (k + j) / (2 * (k + j : ℕ) + 3 : ℝ)
      let s2 := ∑ j ∈ Finset.range rem, ((k + j : ℕ) + 2 : ℝ) * ((k + j : ℕ) + 1 : ℝ) * rr ^ (k + j) / (2 * (k + j : ℕ) + 5 : ℝ)
      ((res.1.1 : ℝ) / pS ≤ (flo : ℝ) / pS + s0 ∧ (fhi : ℝ) / pS + s0 ≤ (res.1.2 : ℝ) / pS) ∧
      ((res.2.1.1 : ℝ) / pS ≤ (fplo : ℝ) / pS - s1 ∧ (fphi : ℝ) / pS - s1 ≤ (res.2.1.2 : ℝ) / pS) ∧
      ((res.2.2.1.1 : ℝ) / pS ≤ (fpplo : ℝ) / pS + s2 ∧ (fpphi : ℝ) / pS + s2 ≤ (res.2.2.1.2 : ℝ) / pS) ∧
      rr ^ (k + rem) ≤ (res.2.2.2 : ℝ) / pS := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ hphi; simp [matanNegSeriesAux, hphi]
  | succ r ih =>
    intro k plo phi flo fhi fplo fphi fpplo fpphi rr hplo_nn hplo hphi
    have hrr_nn : 0 ≤ rr := div_nonneg (by exact_mod_cast hr) ms_pS_pos_R.le
    have hplo' : (OxI.pFloor (plo * rI) : ℝ) / pS ≤ rr ^ (k + 1) := by rw [pow_succ]; exact ms_pFloor_mul_le hplo_nn hr hplo le_rfl
    have hphi' : rr ^ (k + 1) ≤ (OxI.pCeil (phi * rI) : ℝ) / pS := by rw [pow_succ]; exact ms_le_pCeil_mul (pow_nonneg hrr_nn k) hrr_nn hphi le_rfl
    have hplo'_nn : 0 ≤ OxI.pFloor (plo * rI) := Int.ediv_nonneg (mul_nonneg hplo_nn hr) ms_pS_pos_I.le
    obtain ⟨⟨ht0l, ht0h⟩, ⟨ht1l, ht1h⟩, ⟨ht2l, ht2h⟩⟩ := ms_series_step_terms hplo hphi
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (r + 1), f (k + j) = f k + ∑ j ∈ Finset.range r, f (k + 1 + j) :=
      fun f => by rw [Finset.sum_range_succ', Nat.add_zero, add_comm]; congr 1; exact Finset.sum_congr rfl fun j _ => congrArg f (by omega)
    dsimp only [matanNegSeriesAux]
    have hih := ih (k + 1) (OxI.pFloor (plo * rI)) (OxI.pCeil (phi * rI))
      (flo + pFloorDiv plo (Int.ofNat (2 * k + 1))) (fhi + pCeilDiv phi (Int.ofNat (2 * k + 1)))
      (fplo - pCeilDiv (phi * Int.ofNat (k + 1)) (Int.ofNat (2 * k + 3)))
      (fphi - pFloorDiv (plo * Int.ofNat (k + 1)) (Int.ofNat (2 * k + 3)))
      (fpplo + pFloorDiv (plo * Int.ofNat ((k + 2) * (k + 1))) (Int.ofNat (2 * k + 5)))
      (fpphi + pCeilDiv (phi * Int.ofNat ((k + 2) * (k + 1))) (Int.ofNat (2 * k + 5))) hplo'_nn hplo' hphi'
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2⟩
    · rw [hsplit (fun n => rr ^ n / (2 * n + 1 : ℝ))]; have := hih.1.1; rw [ms_int_add_div] at this; linarith
    · rw [hsplit (fun n => rr ^ n / (2 * n + 1 : ℝ))]; have := hih.1.2; rw [ms_int_add_div] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 1) * rr ^ n / (2 * n + 3 : ℝ))]; have := hih.2.1.1; rw [ms_int_sub_div] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 1) * rr ^ n / (2 * n + 3 : ℝ))]; have := hih.2.1.2; rw [ms_int_sub_div] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 2) * ((n : ℝ) + 1) * rr ^ n / (2 * n + 5 : ℝ))]; have := hih.2.2.1.1; rw [ms_int_add_div] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 2) * ((n : ℝ) + 1) * rr ^ n / (2 * n + 5 : ℝ))]; have := hih.2.2.1.2; rw [ms_int_add_div] at this; linarith

/-! ## 2. `pMatanPt_sound` & `pMatanInterval_sound` -/

theorem pMatanPt_sound {x : Int} {F Fp Fpp : OxI.PQI} (h : pMatanPt x = some (F, Fp, Fpp)) :
    let xr : ℝ := (x : ℝ) / pS
    (-3 / 4 : ℝ) < xr ∧ pqiMem F (matan xr) ∧ pqiMem Fp (matanD xr) ∧ pqiMem Fpp (matanDD xr) := by
  have hpS := ms_pS_pos_R; unfold pMatanPt at h
  by_cases hlow : x ≤ -mThreeQuarter
  · simp [hlow] at h
  · push Not at hlow
    have hxr_gt : (-3 / 4 : ℝ) < (x : ℝ) / pS := by
      have hm34 : (mThreeQuarter : ℝ) = (3 / 4 : ℝ) * pS := by norm_num [mThreeQuarter, mQuarter, OxI.pS, pS]
      have hxR : -(mThreeQuarter : ℝ) < x := by exact_mod_cast hlow
      rw [lt_div_iff₀ hpS]; linarith
    simp only [decide_eq_false (not_le.mpr hlow), Bool.false_eq_true, ↓reduceIte] at h
    by_cases hz : x == 0
    · simp only [hz, ↓reduceIte, Option.some.injEq] at h
      rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      have hx0 : x = 0 := by simpa using hz
      subst hx0
      refine ⟨hxr_gt, ?_, ?_, ?_⟩
      · rw [show ((0 : Int) : ℝ) / pS = 0 by simp, lkB_matan_zero, ms_pqi_mem_iff]; push_cast [ms_oxI_pS]; rw [div_self (ne_of_gt hpS)]; exact ⟨le_rfl, le_rfl⟩
      · rw [show ((0 : Int) : ℝ) / pS = 0 by simp, matanD_zero, ms_pqi_mem_iff]
        have heq : ((-(pS : Int) : Int) : ℝ) / ((3 : Int) : ℝ) / pS = -(1 / 3) := by push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS]
        exact ⟨by linarith [div_le_div_of_nonneg_right (ms_pFloorDiv_le (-(pS : Int)) 3 (by decide)) hpS.le],
               by linarith [div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (-(pS : Int)) 3 (by decide)) hpS.le]⟩
      · rw [show ((0 : Int) : ℝ) / pS = 0 by simp, matanDD_zero, ms_pqi_mem_iff]
        have heq : ((2 * (pS : Int) : Int) : ℝ) / ((5 : Int) : ℝ) / pS = 2 / 5 := by push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS]
        exact ⟨by linarith [div_le_div_of_nonneg_right (ms_pFloorDiv_le (2 * (pS : Int)) 5 (by decide)) hpS.le],
               by linarith [div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (2 * (pS : Int)) 5 (by decide)) hpS.le]⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hposQ : (0 < x) ∧ (x ≤ mQuarter)
      · simp only [show (decide (0 < x) && decide (x ≤ mQuarter)) = true by simp [hposQ.1, hposQ.2], ↓reduceIte, Option.some.injEq] at h
        rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        have hxr_pos : (0 : ℝ) < (x : ℝ) / pS := div_pos (by exact_mod_cast hposQ.1) hpS
        have hinv := matanPosSeriesAux_inv x hposQ.1.le 41 0 (pS : Int) (pS : Int) 0 0 0 0 0 0
          (by omega) (by simp [div_self (ne_of_gt hpS)]) (by simp [div_self (ne_of_gt hpS)])
        have hser := matan_pos_series_bounds (N := 40) (by decide) hxr_pos
        set res := matanPosSeriesAux x 41 0 (pS : Int) (pS : Int) 0 0 0 0 0 0
        have hphi : ((x : ℝ) / pS) ^ 41 ≤ (res.2.2.2 : ℝ) / pS := by simpa [res] using hinv.2.2.2
        simp only [Int.cast_zero, zero_div, zero_add, zero_add] at hinv
        refine ⟨hxr_gt, ?_, ?_, ?_⟩
        · rw [ms_pqi_mem_iff, show (2 * Int.ofNat (40 + 1) + 1 : Int) = 83 from rfl, ms_int_sub_div]
          have ht0 : ((x : ℝ) / pS) ^ 41 / 83 ≤ (pCeilDiv res.2.2.2 83 : ℝ) / pS := by simpa using ms_term_le_pCeilDiv (p := res.2.2.2) (m := 1) (d := 83) (by decide) (by decide) hphi
          have h1 := hser.1; simp only [show (40 : ℕ) + 1 = 41 from rfl, Nat.cast_ofNat] at h1; norm_num at h1
          have hi := hinv.1; exact ⟨by linarith, by linarith⟩
        · rw [ms_pqi_mem_iff, show (Int.ofNat (40 + 1) + 1 : Int) = 42 from rfl, show (2 * Int.ofNat (40 + 1) + 3 : Int) = 85 from rfl, ms_int_add_div]
          have ht1 : (42 : ℝ) * ((x : ℝ) / pS) ^ 41 / 85 ≤ (pCeilDiv (res.2.2.2 * 42) 85 : ℝ) / pS := by simpa using ms_term_le_pCeilDiv (p := res.2.2.2) (m := 42) (d := 85) (by decide) (by decide) hphi
          have h1 := hser.2.1; simp only [show (40 : ℕ) + 1 = 41 from rfl, Nat.cast_ofNat] at h1; norm_num at h1
          have hi := hinv.2.1; exact ⟨by linarith, by linarith⟩
        · rw [ms_pqi_mem_iff, show (Int.ofNat (40 + 1) + 2 : Int) = 43 from rfl, show (Int.ofNat (40 + 1) + 1 : Int) = 42 from rfl, show (2 * Int.ofNat (40 + 1) + 5 : Int) = 87 from rfl, ms_int_sub_div]
          have ht2 : (43 : ℝ) * 42 * ((x : ℝ) / pS) ^ 41 / 87 ≤ (pCeilDiv (res.2.2.2 * 43 * 42) 87 : ℝ) / pS := by
            have := ms_term_le_pCeilDiv (p := res.2.2.2) (m := 43 * 42) (d := 87) (by decide) (by decide) hphi
            rw [← Int.mul_assoc] at this; norm_num at this ⊢; exact this
          have h1 := hser.2.2; simp only [show (40 : ℕ) + 1 = 41 from rfl, Nat.cast_ofNat] at h1; norm_num at h1
          have hi := hinv.2.2.1; exact ⟨by linarith, by linarith⟩
      · have hcond : (decide (0 < x) && decide (x ≤ mQuarter)) = false := by
          by_cases h1 : 0 < x; · simp [h1, show ¬x ≤ mQuarter from fun hle => hposQ ⟨h1, hle⟩]
          · simp [h1]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hneg : x < 0
        · simp only [decide_eq_true hneg, ↓reduceIte, Option.some.injEq] at h
          rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          set rI := -x; set omr := (pS : Int) - rI
          set N : Nat := if decide (rI ≤ mQuarter) then 40 else if decide (rI ≤ mHalf) then 80 else 190
          have hrI_pos : 0 < rI := by omega
          have homr_pos : 0 < omr := by
            have : mThreeQuarter < (pS : Int) := by decide
            omega
          have hrr_pos : (0 : ℝ) < (rI : ℝ) / pS := div_pos (by exact_mod_cast hrI_pos) hpS
          have homr_eq : (omr : ℝ) / pS = 1 - (rI : ℝ) / pS := by push_cast [omr, ms_oxI_pS]; field_simp [ne_of_gt hpS]
          have h1mr_pos : 0 < 1 - (rI : ℝ) / pS := by rw [← homr_eq]; exact div_pos (by exact_mod_cast homr_pos) hpS
          have hrr_lt1 : (rI : ℝ) / pS < 1 := by linarith
          have hx_eq : (x : ℝ) / pS = -((rI : ℝ) / pS) := by simp [rI, neg_div]
          have hinv := matanNegSeriesAux_inv rI hrI_pos.le (N + 1) 0 (pS : Int) (pS : Int) 0 0 0 0 0 0
            (by omega) (by simp [div_self (ne_of_gt hpS)]) (by simp [div_self (ne_of_gt hpS)])
          have hser := matan_neg_series_bounds N hrr_pos hrr_lt1
          set res := matanNegSeriesAux rI (N + 1) 0 (pS : Int) (pS : Int) 0 0 0 0 0 0
          have hphi : ((rI : ℝ) / pS) ^ (N + 1) ≤ (res.2.2.2 : ℝ) / pS := by simpa [res] using hinv.2.2.2
          have hdiv_omr : ∀ (a : Int) (v : ℝ), v ≤ (a : ℝ) / pS → v / (1 - (rI : ℝ) / pS) ≤ (pCeilDiv (a * (pS : Int)) omr : ℝ) / pS :=
            fun a v hva => le_trans (by rw [← homr_eq]; exact div_le_div_of_nonneg_right hva (by rw [homr_eq]; exact h1mr_pos.le)) (ms_le_pCeilDiv_scale homr_pos)
          set tail1 := pCeilDiv (res.2.2.2 * (pS : Int)) omr
          set tail2 := pCeilDiv (tail1 * (pS : Int)) omr
          set tail3 := pCeilDiv (tail2 * (pS : Int)) omr
          have ht1_bd := hdiv_omr res.2.2.2 _ hphi
          have ht2_bd : ((rI : ℝ) / pS) ^ (N + 1) / (1 - (rI : ℝ) / pS) ^ 2 ≤ (tail2 : ℝ) / pS := by rw [sq, ← div_div]; exact hdiv_omr tail1 _ ht1_bd
          have ht3_bd : ((rI : ℝ) / pS) ^ (N + 1) / (1 - (rI : ℝ) / pS) ^ 3 ≤ (tail3 : ℝ) / pS := by
            rw [show (1 - (rI : ℝ) / pS) ^ 3 = (1 - (rI : ℝ) / pS) ^ 2 * (1 - (rI : ℝ) / pS) by ring, ← div_div]; exact hdiv_omr tail2 _ ht2_bd
          simp only [Int.cast_zero, zero_div, zero_add, zero_sub] at hinv
          refine ⟨hxr_gt, ?_, ?_, ?_⟩
          · rw [hx_eq, ms_pqi_mem_iff]; change _ ≤ matan _ ∧ matan _ ≤ ((res.1.2 + pCeilDiv tail1 (2 * Int.ofNat (N + 1) + 1) : Int) : ℝ) / pS
            have htb : ((rI : ℝ) / pS) ^ (N + 1) / ((1 - (rI : ℝ) / pS) * (2 * (N + 1 : ℕ) + 1 : ℝ)) ≤ (pCeilDiv tail1 (2 * Int.ofNat (N + 1) + 1) : ℝ) / pS := by
              rw [← div_div]; simpa [Nat.cast_add] using ms_term_le_pCeilDiv (p := tail1) (m := 1) (d := 2 * Int.ofNat (N + 1) + 1) (by decide) (by change (0 : Int) < 2 * ((N + 1 : ℕ) : Int) + 1; omega) ht1_bd
            rw [ms_int_add_div]; have h1 := hinv.1; have h2 := hser.1; exact ⟨by linarith, by linarith⟩
          · rw [hx_eq, ms_pqi_mem_iff]; change ((res.2.1.1 - pCeilDiv (tail2 * (Int.ofNat (N + 1) + 1)) (2 * Int.ofNat (N + 1) + 3) : Int) : ℝ) / pS ≤ matanD _ ∧ _
            have htb : ((N + 1 : ℕ) + 1 : ℝ) * ((rI : ℝ) / pS) ^ (N + 1) / ((1 - (rI : ℝ) / pS) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ)) ≤
                (pCeilDiv (tail2 * (Int.ofNat (N + 1) + 1)) (2 * Int.ofNat (N + 1) + 3) : ℝ) / pS := by
              rw [mul_div_assoc, ← div_div, ← mul_div_assoc]
              simpa [Nat.cast_add] using ms_term_le_pCeilDiv (p := tail2) (m := Int.ofNat (N + 1) + 1) (d := 2 * Int.ofNat (N + 1) + 3)
                (by change (0 : Int) ≤ ((N + 1 : ℕ) : Int) + 1; omega) (by change (0 : Int) < 2 * ((N + 1 : ℕ) : Int) + 3; omega) ht2_bd
            rw [ms_int_sub_div]; have h1 := hinv.2.1; have h2 := hser.2.1; exact ⟨by linarith, by linarith⟩
          · rw [hx_eq, ms_pqi_mem_iff]; change _ ≤ matanDD _ ∧ matanDD _ ≤ ((res.2.2.1.2 + pCeilDiv (tail3 * (Int.ofNat (N + 1) + 2) * (Int.ofNat (N + 1) + 1)) (2 * Int.ofNat (N + 1) + 5) : Int) : ℝ) / pS
            have htb : ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * ((rI : ℝ) / pS) ^ (N + 1) / ((1 - (rI : ℝ) / pS) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ)) ≤
                (pCeilDiv (tail3 * (Int.ofNat (N + 1) + 2) * (Int.ofNat (N + 1) + 1)) (2 * Int.ofNat (N + 1) + 5) : ℝ) / pS := by
              rw [mul_div_assoc, ← div_div, ← mul_div_assoc]
              have := ms_term_le_pCeilDiv (p := tail3) (m := (Int.ofNat (N + 1) + 2) * (Int.ofNat (N + 1) + 1)) (d := 2 * Int.ofNat (N + 1) + 5)
                (mul_nonneg (by change (0 : Int) ≤ ((N + 1 : ℕ) : Int) + 2; omega) (by change (0 : Int) ≤ ((N + 1 : ℕ) : Int) + 1; omega))
                (by change (0 : Int) < 2 * ((N + 1 : ℕ) : Int) + 5; omega) ht3_bd
              rw [← Int.mul_assoc] at this; simpa [mul_assoc, Nat.cast_add] using this
            rw [ms_int_add_div]; have h1 := hinv.2.2.1; have h2 := hser.2.2; exact ⟨by linarith, by linarith⟩
        · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte] at h
          have hx_pos : 0 < x := by
            have : x ≠ 0 := by simpa using hz
            omega
          cases hsq : pSqrtPInt x with | none => simp [hsq] at h | some sp =>
          rcases sp with ⟨slo, shi⟩; simp only [hsq] at h
          cases hh4 : halfAngle4 slo shi with | none => simp [hh4] at h | some up =>
          rcases up with ⟨ulo, uhi⟩; simp only [hh4] at h
          split at h; swap; cases h
          injection h with hpair; rcases Prod.mk.inj hpair with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          set xr : ℝ := (x : ℝ) / pS; have hxr_pos : 0 < xr := div_pos (by exact_mod_cast hx_pos) hpS
          obtain ⟨_, hslo_pos, hslo_le, hle_shi⟩ := pSqrtPInt_sound hsq
          have hs_pos : 0 < Real.sqrt xr := Real.sqrt_pos.mpr hxr_pos
          have hshi_pos : 0 < shi := by exact_mod_cast (div_pos_iff_of_pos_right hpS).mp (lt_of_lt_of_le hs_pos hle_shi)
          obtain ⟨hulo_pos, hat_lo, hat_hi⟩ := halfAngle4_sound hh4 hslo_le hle_shi hs_pos
          have huloR_nn : (0 : ℝ) ≤ (ulo : ℝ) / pS := div_nonneg (by exact_mod_cast hulo_pos.le) hpS.le
          have huhiR_nn : (0 : ℝ) ≤ (uhi : ℝ) / pS := le_trans huloR_nn (Real.arctan_strictMono.le_iff_le.mp (by linarith))
          set atlo := (OxI.pAtanLoPoly ⟨ulo⟩).n * 16; set athi := (OxI.pAtanHiPoly ⟨uhi⟩).n * 16
          have hatlo_R : (atlo : ℝ) / pS ≤ Real.arctan (Real.sqrt xr) := by
            have := pAtanLoPoly_le_arctan (s := ⟨ulo⟩) huloR_nn; rw [show (atlo : ℝ) / pS = 16 * ((OxI.pAtanLoPoly ⟨ulo⟩).n / pS) by simp [atlo]; ring]
            have h1 : ((OxI.pAtanLoPoly ⟨ulo⟩).n : ℝ) / pS ≤ Real.arctan ((ulo : ℝ) / pS) := by simpa [pintR, ms_oxI_pS] using this
            linarith
          have hathi_R : Real.arctan (Real.sqrt xr) ≤ (athi : ℝ) / pS := by
            have := arctan_le_pAtanHiPoly (s := ⟨uhi⟩) huhiR_nn; rw [show (athi : ℝ) / pS = 16 * ((OxI.pAtanHiPoly ⟨uhi⟩).n / pS) by simp [athi]; ring]
            have h1 : Real.arctan ((uhi : ℝ) / pS) ≤ ((OxI.pAtanHiPoly ⟨uhi⟩).n : ℝ) / pS := by simpa [pintR, ms_oxI_pS] using this
            linarith
          have hmat_eq : matan xr = Real.arctan (Real.sqrt xr) / Real.sqrt xr := by unfold matan; simp [ne_of_gt hxr_pos, hxr_pos]
          set flo := pFloorDiv (atlo * (pS : Int)) shi; set fhi := pCeilDiv (athi * (pS : Int)) slo
          have hat_pos : 0 < Real.arctan (Real.sqrt xr) := Real.arctan_pos.mpr hs_pos
          have hflo_le : (flo : ℝ) / pS ≤ matan xr := by
            rw [hmat_eq]; refine le_trans (ms_pFloorDiv_scale_le hshi_pos) ?_
            rw [div_le_div_iff₀ (div_pos (by exact_mod_cast hshi_pos) hpS) hs_pos]; nlinarith
          have hfhi_ge : matan xr ≤ (fhi : ℝ) / pS := by
            rw [hmat_eq]; refine le_trans ?_ (ms_le_pCeilDiv_scale hslo_pos)
            rw [div_le_div_iff₀ hs_pos (div_pos (by exact_mod_cast hslo_pos) hpS)]; nlinarith
          set opx := (pS : Int) + x; have hopx_pos : 0 < opx := by omega
          have hopx_eq : (opx : ℝ) / pS = 1 + xr := by dsimp [opx, xr]; push_cast; rw [add_div, div_self (ne_of_gt hpS)]
          set invLo := pFloorDiv ((pS : Int) * (pS : Int)) opx; set invHi := pCeilDiv ((pS : Int) * (pS : Int)) opx
          have hinvLo : (invLo : ℝ) / pS ≤ 1 / (1 + xr) := by
            simpa [hopx_eq, div_self (ne_of_gt hpS)] using ms_pFloorDiv_scale_le (a := (pS : Int)) hopx_pos
          have hinvHi : 1 / (1 + xr) ≤ (invHi : ℝ) / pS := by
            simpa [hopx_eq, div_self (ne_of_gt hpS)] using ms_le_pCeilDiv_scale (a := (pS : Int)) hopx_pos
          set twoX := 2 * x; have htwoX_pos : 0 < twoX := by omega
          have htwoX_eq : (twoX : ℝ) / pS = 2 * xr := by simp [twoX, xr]; ring
          have hfp_lo : (pFloorDiv ((invLo - fhi) * (pS : Int)) twoX : ℝ) / pS ≤ matanD xr := by
            rw [matanD_of_ne (ne_of_gt hxr_pos), one_div_mul_eq_div]
            exact le_trans (ms_pFloorDiv_scale_le htwoX_pos) (by rw [htwoX_eq, ms_int_sub_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity))
          have hfp_hi : matanD xr ≤ (pCeilDiv ((invHi - flo) * (pS : Int)) twoX : ℝ) / pS := by
            rw [matanD_of_ne (ne_of_gt hxr_pos), one_div_mul_eq_div]
            exact le_trans (by rw [← htwoX_eq, ms_int_sub_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)) (ms_le_pCeilDiv_scale htwoX_pos)
          set opx2Lo := OxI.pFloor (opx * opx); set opx2Hi := OxI.pCeil (opx * opx)
          have hopx2_lo : (opx2Lo : ℝ) / pS ≤ (1 + xr) ^ 2 := by rw [sq]; exact ms_pFloor_mul_le hopx_pos.le hopx_pos.le hopx_eq.le hopx_eq.le
          have hopx2_hi : (1 + xr) ^ 2 ≤ (opx2Hi : ℝ) / pS := by rw [sq]; exact ms_le_pCeil_mul (by positivity) (by positivity) hopx_eq.symm.le hopx_eq.symm.le
          have hopx2Lo_pos : 0 < opx2Lo := by
            have hle_opx : (pS : Int) ≤ opx := by dsimp [opx]; omega
            have hq := Int.ediv_le_ediv ms_pS_pos_I (mul_le_mul hle_opx hle_opx ms_pS_pos_I.le hopx_pos.le)
            rw [Int.mul_ediv_cancel _ (ne_of_gt ms_pS_pos_I)] at hq; exact lt_of_lt_of_le ms_pS_pos_I hq
          have hopx2Hi_pos : 0 < opx2Hi := by exact_mod_cast (div_pos_iff_of_pos_right hpS).mp (lt_of_lt_of_le (by positivity) hopx2_hi)
          set num35 := 3 * (pS : Int) + 5 * x
          have hnum35_eq : (num35 : ℝ) / pS = 3 + 5 * xr := by dsimp [num35, xr]; push_cast; field_simp [ne_of_gt hpS]
          set qLo := pFloorDiv (num35 * (pS : Int)) opx2Hi; set qHi := pCeilDiv (num35 * (pS : Int)) opx2Lo
          have hqLo : (qLo : ℝ) / pS ≤ (3 + 5 * xr) / (1 + xr) ^ 2 :=
            le_trans (by simpa [hnum35_eq] using ms_pFloorDiv_scale_le (a := num35) hopx2Hi_pos) (div_le_div_of_nonneg_left (by positivity) (by positivity) hopx2_hi)
          have hqHi : (3 + 5 * xr) / (1 + xr) ^ 2 ≤ (qHi : ℝ) / pS :=
            le_trans (div_le_div_of_nonneg_left (by positivity) (div_pos (by exact_mod_cast hopx2Lo_pos) hpS) hopx2_lo) (by simpa [hnum35_eq] using ms_le_pCeilDiv_scale (a := num35) hopx2Lo_pos)
          set nlo := 3 * flo - qHi; set nhi := 3 * fhi - qLo
          set fx2Lo := OxI.pFloor (twoX * twoX); set fx2Hi := OxI.pCeil (twoX * twoX)
          have hfx2_lo : (fx2Lo : ℝ) / pS ≤ 4 * xr ^ 2 := by linarith [ms_pFloor_mul_le htwoX_pos.le htwoX_pos.le htwoX_eq.le htwoX_eq.le]
          have hfx2_hi : 4 * xr ^ 2 ≤ (fx2Hi : ℝ) / pS := by linarith [ms_le_pCeil_mul (by positivity) (by positivity) htwoX_eq.symm.le htwoX_eq.symm.le]
          have hfx2Lo_pos : 0 < fx2Lo := by
            have hxgt : mQuarter < x := by by_contra hle; push Not at hle; exact hposQ ⟨hx_pos, hle⟩
            have h2x : mHalf < twoX := by unfold mHalf mQuarter at *; omega
            have hq := Int.ediv_le_ediv ms_pS_pos_I (mul_le_mul h2x.le h2x.le (by decide) (by omega))
            exact lt_of_lt_of_le (by decide : (0 : Int) < (mHalf * mHalf).ediv (pS : Int)) hq
          have hfx2Hi_pos : 0 < fx2Hi := by exact_mod_cast (div_pos_iff_of_pos_right hpS).mp (lt_of_lt_of_le (by positivity) hfx2_hi)
          have hmatDD_eq : matanDD xr = (3 * matan xr - (3 + 5 * xr) / (1 + xr) ^ 2) / (4 * xr ^ 2) := by
            rw [matanDD_of_ne (ne_of_gt hxr_pos)]; field_simp [show (1 : ℝ) + xr ≠ 0 by positivity, ne_of_gt hxr_pos]; ring
          have hnlo_le : (nlo : ℝ) / pS ≤ 3 * matan xr - (3 + 5 * xr) / (1 + xr) ^ 2 := by rw [show (nlo : ℝ) / pS = 3 * ((flo : ℝ) / pS) - (qHi : ℝ) / pS by simp [nlo]; ring]; linarith
          have hnhi_ge : 3 * matan xr - (3 + 5 * xr) / (1 + xr) ^ 2 ≤ (nhi : ℝ) / pS := by rw [show (nhi : ℝ) / pS = 3 * ((fhi : ℝ) / pS) - (qLo : ℝ) / pS by simp [nhi]; ring]; linarith
          refine ⟨hxr_gt, ⟨hflo_le, hfhi_ge⟩, ⟨hfp_lo, hfp_hi⟩, ?_⟩
          rw [ms_pqi_mem_iff, hmatDD_eq]; constructor
          · by_cases hn : 0 ≤ nlo
            · simp only [decide_eq_true hn, ↓reduceIte]
              exact le_trans (ms_pFloorDiv_scale_le hfx2Hi_pos) (le_trans (div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hn) hpS.le) (by positivity) hfx2_hi) (div_le_div_of_nonneg_right hnlo_le (by positivity)))
            · simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]; push Not at hn
              have hstep : ((nlo : ℝ) / pS) / ((fx2Lo : ℝ) / pS) ≤ ((nlo : ℝ) / pS) / (4 * xr ^ 2) := by
                rw [div_le_div_iff₀ (div_pos (by exact_mod_cast hfx2Lo_pos) hpS) (by positivity)]
                have : (nlo : ℝ) / pS < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hpS; nlinarith
              exact le_trans (ms_pFloorDiv_scale_le hfx2Lo_pos) (le_trans hstep (div_le_div_of_nonneg_right hnlo_le (by positivity)))
          · by_cases hn : 0 ≤ nhi
            · simp only [decide_eq_true hn, ↓reduceIte]
              exact le_trans (div_le_div_of_nonneg_right hnhi_ge (by positivity))
                (le_trans (div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hn) hpS.le) (div_pos (by exact_mod_cast hfx2Lo_pos) hpS) hfx2_lo) (ms_le_pCeilDiv_scale hfx2Lo_pos))
            · simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]; push Not at hn
              have hstep : ((nhi : ℝ) / pS) / (4 * xr ^ 2) ≤ ((nhi : ℝ) / pS) / ((fx2Hi : ℝ) / pS) := by
                rw [div_le_div_iff₀ (by positivity) (div_pos (by exact_mod_cast hfx2Hi_pos) hpS)]
                have : (nhi : ℝ) / pS < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hpS; nlinarith
              exact le_trans (div_le_div_of_nonneg_right hnhi_ge (by positivity)) (le_trans hstep (ms_le_pCeilDiv_scale hfx2Hi_pos))

theorem pMatanInterval_sound {V F Fp Fpp : OxI.PQI} (h : pMatanInterval V = some (F, Fp, Fpp)) :
    (-3 / 4 : ℝ) < (V.lo.n : ℝ) / pS ∧
    (∀ t : ℝ, pqiMem V t → pqiMem F (matan t) ∧ pqiMem Fp (matanD t) ∧ pqiMem Fpp (matanDD t)) := by
  unfold pMatanInterval at h
  by_cases hord : V.hi.n < V.lo.n
  · simp [hord] at h
  · push Not at hord; simp only [decide_eq_false (not_lt.mpr hord), Bool.false_eq_true, ↓reduceIte] at h
    cases ha : pMatanPt V.lo.n with | none => simp [ha] at h | some pa =>
    rcases pa with ⟨fa, fpa, fppa⟩; rw [ha] at h
    cases hb : pMatanPt V.hi.n with | none => simp [hb] at h | some pb =>
    rcases pb with ⟨fb, fpb, fppb⟩; rw [hb] at h
    injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    obtain ⟨ha_gt, hfa, hfpa, hfppa⟩ := pMatanPt_sound ha; obtain ⟨_, hfb, hfpb, hfppb⟩ := pMatanPt_sound hb
    refine ⟨ha_gt, fun t ht => ?_⟩
    obtain ⟨hlo_t, ht_hi⟩ := ms_pqi_bounds ht
    have hm1_a : (-1 : ℝ) < (V.lo.n : ℝ) / pS := by linarith
    have hm1_t : (-1 : ℝ) < t := by linarith
    have hm1_b : (-1 : ℝ) < (V.hi.n : ℝ) / pS := by linarith
    exact ⟨ms_pqi_mem_iff.mpr ⟨le_trans (ms_pqi_bounds hfb).1 (nb12w_matan_strictAntiOn.antitoneOn hm1_t hm1_b ht_hi),
             le_trans (nb12w_matan_strictAntiOn.antitoneOn hm1_a hm1_t hlo_t) (ms_pqi_bounds hfa).2⟩,
           ms_pqi_mem_iff.mpr ⟨le_trans (ms_pqi_bounds hfpa).1 (lkB_matanD_monotoneOn hm1_a hm1_t hlo_t),
             le_trans (lkB_matanD_monotoneOn hm1_t hm1_b ht_hi) (ms_pqi_bounds hfpb).2⟩,
           ms_pqi_mem_iff.mpr ⟨le_trans (ms_pqi_bounds hfppb).1 (lkB_matanDD_antitoneOn hm1_t hm1_b ht_hi),
             le_trans (lkB_matanDD_antitoneOn hm1_a hm1_t hlo_t) (ms_pqi_bounds hfppa).2⟩⟩

/-! ## 3. `pMatanJet_sound`, `pEvalRootMatan_sound`, & `checkMatanTree_sound` -/

private theorem pMatanJet_sound {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → OxI.PInt}
    (hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {A R : OxI.PJet n} {fa : (Fin n → ℝ) → ℝ} (hA : JetEncl96 c wR fa A) (hR : pMatanJet wp A = some R) :
    Nonempty (JetEncl96 c wR (fun x => matan (fa x)) R) := by
  unfold pMatanJet at hR; dsimp only at hR
  cases h1 : pMatanInterval A.v with | none => simp [h1] at hR | some p1 =>
  rcases p1 with ⟨Fv, Fpv, Fppv⟩; simp only [h1] at hR
  cases h2 : pMatanInterval (OxI.pVB wp A) with | none => simp [h2] at hR | some p2 =>
  rcases p2 with ⟨Fb, Fpb, Fppb⟩; simp only [h2] at hR
  injection hR with hReq; subst hReq
  obtain ⟨_, hmem1⟩ := pMatanInterval_sound h1; obtain ⟨hgt2, hmem2⟩ := pMatanInterval_sound h2
  obtain ⟨hFv, hFpv, _⟩ := hmem1 (fa c) hA.hval
  refine ⟨jetEncl_comp_unary hA matan matanD matanDD
    (fun _ hx => matan_hasDerivAt (by linarith [(pVB_mem hw0 hwp hA hx).1]))
    (fun _ hx => matanD_hasDerivAt (by linarith [(pVB_mem hw0 hwp hA hx).1]))
    hFv (fun i => pqiMem_pMulS hFpv (hA.hgc i)) fun x hx i j => ?_⟩
  obtain ⟨_, hFpb, hFppb⟩ := hmem2 (fa x) (pVB_mem hw0 hwp hA hx)
  have hPAi := pPB_mem hw0 hwp hA hx i; have hPAj := pPB_mem hw0 hwp hA hx j; have hAe := hA.hh x hx i j
  unfold OxI.PJet.eL at hAe ⊢; split_ifs at hAe ⊢
  · exact pqiMem_add (pqiMem_pMulS (pqiMem_pMulS hFppb hPAj) hPAi) (pqiMem_pMulS hFpb hAe)
  · convert pqiMem_add (pqiMem_pMulS (pqiMem_pMulS hFppb hPAi) hPAj) (pqiMem_pMulS hFpb hAe) using 1; ring

/-- Real-function evaluator for W6 DAGs (`0..7, 11, 12`), adding `lit7 6 = √2` and `op 12 = matan`. -/
noncomputable def evalWtFunI (pre : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) : Option ((Fin 6 → ℝ) → ℝ) :=
  if nd.op = 12 then match OxI.idxGetG pre nd.a with | some fa => some (fun x => matan (fa x)) | none => none
  else if nd.op = 7 && nd.a == 6 then some (fun _ => Real.sqrt 2)
  else evalOxFunI pre nd

private noncomputable def wtLit7R (a : Nat) : Option ℝ := if a == 6 then some (Real.sqrt 2) else oxLit7R a

private theorem lit7Sound_wtLit7P : Lit7Sound wtLit7P wtLit7R := fun nd h7 R hR => by
  unfold wtLit7P at hR; unfold wtLit7R
  by_cases h6 : (nd.a == 6) = true
  · simp only [h6, ↓reduceIte, Option.some.injEq] at hR ⊢; subst hR
    exact ⟨Real.sqrt 2, rfl, pSqrt2_mem, fun _ => ⟨by simp [Kepler.Nli.Engines.OxCompact.pCst6], by simp [Kepler.Nli.Engines.OxCompact.pCst6]⟩,
      fun _ _ => by unfold OxI.PJet.eL; split_ifs <;> exact ⟨by simp [Kepler.Nli.Engines.OxCompact.pCst6], by simp [Kepler.Nli.Engines.OxCompact.pCst6]⟩⟩
  · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hR ⊢; exact lit7Sound_oxLit7P nd h7 R hR

private theorem evalWtFunI_eq_evalNodeFunI (pre : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) (h12 : nd.op ≠ 12) :
    evalWtFunI pre nd = evalNodeFunI wtLit7R pre nd := by
  unfold evalWtFunI; simp only [h12, ↓reduceIte]
  by_cases h7 : nd.op = 7
  · by_cases h6 : (nd.a == 6) = true
    · simp only [h7, h6, decide_true, Bool.and_self, ↓reduceIte]; unfold evalNodeFunI wtLit7R; simp [h7, h6]
    · simp only [h7, h6, decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rw [evalOxFunI_eq_evalOxFun6I]
      unfold evalOxFun6I evalNodeFunI wtLit7R; simp [h7, h6]
  · simp only [h7, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rw [evalOxFunI_eq_evalOxFun6I]
    rcases nd with ⟨op, _, _, _, _, _, _, _, _, _⟩; dsimp only at h7
    match op with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 11 => rfl | 7 => exact absurd rfl h7 | 8 | 9 | 10 | _ + 12 => rfl

private theorem ms_stackEncl_cons {n : Nat} {c wR : Fin n → ℝ}
    {fs : List ((Fin n → ℝ) → ℝ)} {ps : List (OxI.PJet n)} (hS : StackEncl c wR fs ps)
    {f : (Fin n → ℝ) → ℝ} {P : OxI.PJet n} (hE : Nonempty (JetEncl96 c wR f P)) :
    StackEncl c wR (f :: fs) (P :: ps) :=
  ⟨by simp [hS.1], fun k f' P' hf' hP' => by
    by_cases hlt : k < fs.length
    · have hc : ∀ {α : Type} (a : α) (l : List α), k < l.length → OxI.idxGetG (a :: l) k = OxI.idxGetG l k := fun a l hk => by
        unfold OxI.idxGetG; rw [show (a :: l).length - 1 - k = (l.length - 1 - k) + 1 by simp; omega]; rfl
      rw [hc f fs hlt] at hf'; rw [hc P ps (hS.1 ▸ hlt)] at hP'; exact hS.2 k f' P' hf' hP'
    · unfold OxI.idxGetG at hf' hP'
      rw [show (f :: fs).length - 1 - k = 0 by simp; omega] at hf'
      rw [show (P :: ps).length - 1 - k = 0 by simp [← hS.1]; omega] at hP'
      cases hf'; cases hP'; exact hE⟩

private theorem pFuseNodesMatan_sound {b : CBox6} {allNodes : List (OxI.NNode 6)} (hv : boxValidB b.lo b.hi = true) :
    ∀ (nodes : List (OxI.NNode 6)) (preP : List (OxI.PJet 6)) (preF : List ((Fin 6 → ℝ) → ℝ))
      (outP : List (OxI.PJet 6)) (outF : List ((Fin 6 → ℝ) → ℝ)),
      (∀ nd ∈ nodes, nd.op ≤ 5 ∨ nd.op = 7 ∨ nd.op = 12) → StackEncl (boxMidR b) (boxRadR b) preF preP →
      pFuseNodesMatan wtLit7P (wpOfBox b) (mkMatanCert b allNodes) nodes preP = some outP →
      FoldI evalWtFunI nodes preF = some outF → StackEncl (boxMidR b) (boxRadR b) outF outP := by
  intro nodes; induction nodes with
  | nil => intro _ _ _ _ _ hS hp hf; simp only [pFuseNodesMatan, FoldI, Option.some.injEq] at hp hf; subst hp; subst hf; exact hS
  | cons nd rest ih =>
    intro preP preF outP outF hvoc hS hp hf; simp only [pFuseNodesMatan] at hp; split at hp; swap; cases hp
    rename_i hkids
    cases hrule : pRuleMatan wtLit7P (wpOfBox b) (mkMatanCert b allNodes) preP nd with | none => simp [hrule] at hp | some Rp =>
    rw [hrule] at hp; simp only [FoldI] at hf
    cases hfn : evalWtFunI preF nd with | none => simp [hfn] at hf | some fn =>
    rw [hfn] at hf
    have hstep : Nonempty (JetEncl96 (boxMidR b) (boxRadR b) fn Rp) := by
      by_cases h12 : nd.op = 12
      · unfold pRuleMatan at hrule; unfold evalWtFunI at hfn; simp only [h12, ↓reduceIte] at hrule hfn
        cases hA : OxI.idxGetG preP nd.a with | none => simp [hA] at hrule | some A =>
        cases hfA : OxI.idxGetG preF nd.a with | none => simp [hfA] at hfn | some fa =>
        rw [hA] at hrule; rw [hfA] at hfn; injection hfn with hfn_eq; subst hfn_eq
        obtain ⟨hEA⟩ := hS.2 nd.a fa A hfA hA
        exact pMatanJet_sound (boxRadR_nonneg hv) (boxRadR_le_wp b) hEA hrule
      · unfold pRuleMatan at hrule; simp only [h12, ↓reduceIte] at hrule
        have htag : Kepler.Nli.Engines.OxCompact.PJet96.isOxTag nd.op := by
          unfold Kepler.Nli.Engines.OxCompact.PJet96.isOxTag
          rcases hvoc nd (by simp) with hle5 | h7 | h12'
          · omega
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))))
          · exact absurd h12' h12
        have hS' : StackEncl (fun i => (qrVal ((mkMatanCert b allNodes).cq i) : ℝ)) (boxRadR b) preF preP := hS
        obtain ⟨f', hf', hE'⟩ := pRuleSymK2_sound (boxRadR_nonneg hv) (boxRadR_le_wp b) lit7Sound_wtLit7P (fun _ => rfl) hS' htag hkids hrule
        rw [evalWtFunI_eq_evalNodeFunI preF nd h12, hf', Option.some.injEq] at hfn; subst hfn; exact hE'
    exact ih (Rp :: preP) (fn :: preF) outP outF (fun x hx => hvoc x (List.mem_cons_of_mem nd hx)) (ms_stackEncl_cons hS hstep) hp hf

theorem pEvalRootMatan_sound {b : CBox6} {nodes : List (OxI.NNode 6)} {root : OxI.PJet 6}
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hv : boxValidB b.lo b.hi = true) (hvocab : ∀ nd ∈ nodes, nd.op ≤ 5 ∨ nd.op = 7 ∨ nd.op = 12)
    (hfoldF : FoldI evalWtFunI nodes [] = some (ff :: fs))
    (heval : pEvalRootMatan (wpOfBox b) (mkMatanCert b nodes) = some root) :
    Nonempty (JetEncl96 (boxMidR b) (boxRadR b) ff root) := by
  unfold pEvalRootMatan at heval
  cases hwalk : pFuseNodesMatan wtLit7P (wpOfBox b) (mkMatanCert b nodes) (mkMatanCert b nodes).nodes [] with
  | none => simp [hwalk] at heval
  | some outP =>
    rw [hwalk] at heval; cases outP with | nil => cases heval | cons r0 restP =>
    injection heval with hr; subst hr
    have hS := pFuseNodesMatan_sound (b := b) (allNodes := nodes) hv nodes [] [] (r0 :: restP) (ff :: fs) hvocab
      ⟨rfl, fun _ _ _ hf => by simp [OxI.idxGetG, OxI.nthOptG] at hf⟩ hwalk hfoldF
    have hlen := hS.1
    exact hS.2 restP.length ff r0 (by unfold OxI.idxGetG; rw [show (ff :: fs).length - 1 - restP.length = 0 by simp at hlen ⊢; omega]; rfl)
      (by unfold OxI.idxGetG; rw [show (r0 :: restP).length - 1 - restP.length = 0 by simp]; rfl)


theorem checkMatanTree_sound (nodes : List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ) (root : CBox6)
    (hvocab : ∀ nd ∈ nodes, nd.op ≤ 5 ∨ nd.op = 7 ∨ nd.op = 12)
    (heval : ∃ ff fs, FoldI evalWtFunI nodes [] = some (ff :: fs) ∧ (∀ x, (tBox root).mem x → ff x = F x)) :
    ∀ (t : MatanTree) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) → checkMatanTree nodes symPairs cur t = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < F x := by
  obtain ⟨ff, fs, hfold, hff⟩ := heval; intro t; induction t with
  | k2t =>
    intro _ cur hsub hchk x hx _; unfold checkMatanTree at hchk; split at hchk; swap; cases hchk
    rename_i hv
    cases hr : Kepler.Nli.Engines.OxCompact.SymK2K.sEvalRootMatan96K cur nodes with
    | none => simp [hr] at hchk
    | some r =>
      simp only [hr] at hchk
      have heval_base : ∀ pre nd, nd.op ≠ 12 → evalWtFunI pre nd = evalNodeFunI Kepler.Nli.Engines.OxCompact.SymK2K.wtLit7KR pre nd := by
        intro pre nd h12
        rw [evalWtFunI_eq_evalNodeFunI pre nd h12]
        congr 1; funext a; unfold wtLit7R Kepler.Nli.Engines.OxCompact.SymK2K.wtLit7KR
        by_cases ha : a = 6 <;> simp [ha]
      have h12_sound : ∀ {pre : List ((Fin 6 → ℝ) → ℝ)} {st : Kepler.Nli.Engines.OxCompact.SymK2K.StackK96}
          {nd : OxI.NNode 6} {fa : (Fin 6 → ℝ) → ℝ} {A R : Kepler.Nli.Engines.OxCompact.SymK2K.SJet96},
          nd.op = 12 → st.get nd.a = some A → OxI.idxGetG pre nd.a = some fa →
          JetEncl96 (fun i => (qrVal (qrMid (cur.lo i) (cur.hi i)) : ℝ))
            (fun i => ((qrVal (cur.hi i) : ℝ) - (qrVal (cur.lo i) : ℝ)) / 2) fa A.toPJet →
          Kepler.Nli.Engines.OxCompact.SymK2K.sMatanJet96 (Kepler.Nli.Engines.OxCompact.SymK2K.mkSBox96 cur) A = some R →
          ∃ fn, evalWtFunI pre nd = some fn ∧
            Nonempty (JetEncl96 (fun i => (qrVal (qrMid (cur.lo i) (cur.hi i)) : ℝ))
              (fun i => ((qrVal (cur.hi i) : ℝ) - (qrVal (cur.lo i) : ℝ)) / 2) fn R.toPJet) := by
        intro pre st nd fa A R h12 _ hfa hEA hmat
        refine ⟨fun x => matan (fa x), by unfold evalWtFunI; simp [h12, hfa], ?_⟩
        exact sMatanJet96_sound (Kepler.Nli.Engines.OxCompact.SymK2K.mkSBox96_rad_ge hv) hEA hmat
      obtain ⟨hE⟩ := Kepler.Nli.Engines.OxCompact.SymK2K.sEvalRootMatan96K_sound hv heval_base h12_sound hvocab hfold hr
      have hx_in : InBox (fun i => (qrVal (qrMid (cur.lo i) (cur.hi i)) : ℝ))
          (fun i => ((qrVal (cur.hi i) : ℝ) - (qrVal (cur.lo i) : ℝ)) / 2) x := fun i => by
        have hxi := hx i
        dsimp only [tBox] at hxi
        change (qrVal (cur.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrVal (cur.hi i) : ℝ) at hxi
        have hmid : (qrVal (qrMid (cur.lo i) (cur.hi i)) : ℝ) = ((qrVal (cur.lo i) : ℝ) + (qrVal (cur.hi i) : ℝ)) / 2 := by
          exact_mod_cast qrMid_val (cur.lo i) (cur.hi i)
        dsimp only; rw [hmid, abs_le]; constructor <;> linarith [hxi.1, hxi.2]
      have hpos := Kepler.Nli.Engines.OxCompact.SymK2K.sSlackOk96_pos
        (Kepler.Nli.Engines.OxCompact.SymK2K.mkSBox96_rad_ge hv) hE hchk hx_in
      rwa [← hff x (hsub x hx)]
  | dualChol lam =>
    intro _ cur hsub hchk x hx _; unfold checkMatanTree at hchk; split at hchk; swap; cases hchk
    rename_i hv; cases hr : pEvalRootMatan (wpOfBox cur) (mkMatanCert cur nodes) with
    | none => simp [hr] at hchk | some r =>
    simp only [hr] at hchk; obtain ⟨hE⟩ := pEvalRootMatan_sound hv hvocab hfold hr
    have := pCheckDualChol_pos hv hE lam hchk x hx; rwa [← hff x (hsub x hx)]
  | bisect dim cut l r ihl ihr =>
    intro symPairs cur hsub hchk x hx hsym; unfold checkMatanTree at hchk; simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo, hhi⟩, hl⟩, hr⟩ := hchk
    rcases le_total (x dim) (qrToQ cut : ℝ) with hle | hge
    · exact ihl symPairs (boxSplitLeft cur dim cut) (fun y hy => hsub y fun i => by
        have hyi := hy i; dsimp only [tBox, boxSplitLeft] at hyi ⊢; by_cases hid : i = dim
        · subst hid; simp only [↓reduceIte] at hyi; exact ⟨hyi.1, le_trans hyi.2 (by exact_mod_cast (qrVal_le _ _).mp hhi)⟩
        · simp only [hid, ↓reduceIte] at hyi; exact hyi) hl x (fun i => by
        dsimp only [tBox, boxSplitLeft]; by_cases hid : i = dim
        · subst hid; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [hid, ↓reduceIte]; exact hx i) hsym
    · exact ihr symPairs (boxSplitRight cur dim cut) (fun y hy => hsub y fun i => by
        have hyi := hy i; dsimp only [tBox, boxSplitRight] at hyi ⊢; by_cases hid : i = dim
        · subst hid; simp only [↓reduceIte] at hyi; exact ⟨le_trans (by exact_mod_cast (qrVal_le _ _).mp hlo) hyi.1, hyi.2⟩
        · simp only [hid, ↓reduceIte] at hyi; exact hyi) hr x (fun i => by
        dsimp only [tBox, boxSplitRight]; by_cases hid : i = dim
        · subst hid; simp only [↓reduceIte]; exact ⟨hge, (hx i).2⟩
        · simp only [hid, ↓reduceIte]; exact hx i) hsym
  | monoPin dim toHi child ih =>
    intro symPairs cur hsub hchk x hx hsym; unfold checkMatanTree at hchk; split at hchk; swap; cases hchk
    rename_i hmstep; unfold checkMatanMonoStep at hmstep; split at hmstep; swap; cases hmstep
    rename_i hv; cases hr : pEvalRootMatan (wpOfBox cur) (mkMatanCert cur nodes) with
    | none => simp [hr] at hmstep | some r =>
    simp only [hr] at hmstep; obtain ⟨hE⟩ := pEvalRootMatan_sound hv hvocab hfold hr
    have hle := pCheckMonoDir_sound hv hE dim toHi hmstep x hx
    set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ))
    have hx' : (tBox (boxPinFace cur dim toHi)).mem x' := fun i => by
      by_cases hi : i = dim
      · subst hi; cases toHi <;> (simp only [x', tBox, boxPinFace, Function.update_self, ↓reduceIte, Bool.false_eq_true]; exact ⟨le_rfl, le_rfl⟩)
      · simp only [x', tBox, boxPinFace, hi, ↓reduceIte, Function.update_of_ne hi]; exact hx i
    have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y := fun y hy => hsub y fun i => by
      have hleB : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) := by exact_mod_cast (qrVal_le _ _).mp (List.all_eq_true.mp hv dim (List.mem_finRange dim))
      have hyi := hy i; dsimp only [tBox, boxPinFace] at hyi ⊢; by_cases hi : i = dim
      · subst hi; cases toHi <;> simp only [↓reduceIte, Bool.false_eq_true] at hyi
        · exact ⟨hyi.1, le_trans hyi.2 hleB⟩
        · exact ⟨le_trans hleB hyi.1, hyi.2⟩
      · simp only [hi, ↓reduceIte] at hyi; exact hyi
    have hsym' : ∀ p ∈ symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim), x' p.1 ≤ x' p.2 := fun p hp => by
      rw [List.mem_filter] at hp; have horig := hsym p hp.1; cases toHi
      · simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hp ⊢
        dsimp only [x']; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : p.1 = dim
        · rw [Function.update_of_ne hp.2, h1, Function.update_self]; rw [h1] at horig
          have hlo := (hx dim).1; dsimp only [tBox] at hlo; linarith
        · rw [Function.update_of_ne h1, Function.update_of_ne hp.2]; exact horig
      · simp only [↓reduceIte, bne_iff_ne] at hp ⊢
        dsimp only [x']; simp only [↓reduceIte]
        by_cases h2 : p.2 = dim
        · rw [Function.update_of_ne hp.2, h2, Function.update_self]; rw [h2] at horig
          have hhi := (hx dim).2; dsimp only [tBox] at hhi; linarith
        · rw [Function.update_of_ne hp.2, Function.update_of_ne h2]; exact horig
    have hpos' := ih _ (boxPinFace cur dim toHi) hsub' hchk x' hx' hsym'
    linarith [hff x' (hsub' x' hx'), hff x (hsub x hx)]
  | symPrune a b =>
    intro symPairs cur _ hchk x hx hsym; unfold checkMatanTree at hchk; rw [Bool.and_eq_true] at hchk
    obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hchk.1; rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b := by simpa using hp_eq.2
    have hxy : x a ≤ x b := by rw [← ha, ← hb]; exact hsym p hp_mem
    have hltR : (qrToQ (cur.hi b) : ℝ) < (qrToQ (cur.lo a) : ℝ) := by exact_mod_cast (qrVal_lt _ _).mp hchk.2
    have hxa := (hx a).1; have hxb := (hx b).2; dsimp only [tBox] at hxa hxb; linarith

end Kepler.Nli.Tier1Diet.W64b5b
