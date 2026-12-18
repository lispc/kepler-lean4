/-
Kepler.Nli.Tier1Diet.W64b5b.Matan96Sound — Soundness for `SymK2K` Pure-`Nat`
`sMatanPt96`, `sMatanInterval96`, `sMatanJet96`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.W64b5b.MatanSeries
public import Kepler.Nli.Engines.OxCompact.SymK2KernelSound

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI (pS)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 pqiMem atanPolyR atanPoly10_le_arctan arctan_le_atanPoly9)
open Kepler.Nli.Engines.OxCompact.PJet96 (InBox JetEncl96 pqiMem_eq_zero_of_pqiZeroB)
open Kepler.Nli.Engines.OxCompact.SymK2K

set_option autoImplicit false

private theorem m96_pS_pos_R : (0 : ℝ) < (pS : ℝ) := ms_pS_pos_R

private theorem m96_pS_pos_N : 0 < pS := by norm_num [pS]

private theorem m96_pS96_pos_N : 0 < pS96 := by rw [pS96_eq]; exact m96_pS_pos_N

private theorem m96_threeQuarter_lt : mThreeQuarter96 < pS96 := by
  unfold mThreeQuarter96 mQuarter96
  norm_num [pS96_eq, pS]

private noncomputable def si96EndPtR (isNeg : Bool) (mag : Nat) : ℝ :=
  if isNeg then -((mag : ℝ) / pS) else (mag : ℝ) / pS

private theorem si96Mem_endPtBounds {V : SI96} {t : ℝ} (h : si96Mem V t) :
    si96EndPtR V.loEndPt.1 V.loEndPt.2 ≤ t ∧ t ≤ si96EndPtR V.hiEndPt.1 V.hiEndPt.2 := by
  cases V with
  | zero =>
    have hz : t = 0 := pqiMem_eq_zero_of_pqiZeroB rfl h
    subst hz; simp [SI96.loEndPt, SI96.hiEndPt, si96EndPtR]
  | pos l hi =>
    rw [si96Mem_iff_pos] at h; simpa [SI96.loEndPt, SI96.hiEndPt, si96EndPtR] using h
  | neg lo h =>
    rw [si96Mem_iff_neg] at h; simpa [SI96.loEndPt, SI96.hiEndPt, si96EndPtR] using h
  | mix l hi =>
    rw [si96Mem_iff_mix] at h; simpa [SI96.loEndPt, SI96.hiEndPt, si96EndPtR] using h

private theorem pSqrtNat96_sound {a sl sh : Nat} (h : pSqrtNat96 a = some (sl, sh)) :
    0 < a ∧ 0 < sl ∧
      ((sl : ℝ) / pS) ^ 2 ≤ (a : ℝ) / pS ∧ (a : ℝ) / pS ≤ ((sh : ℝ) / pS) ^ 2 := by
  have hpS := m96_pS_pos_R
  unfold pSqrtNat96 at h
  cases ha : Nat.ble 1 a with
  | false => rw [ha] at h; have hnone : none = some (sl, sh) := h; cases hnone
  | true =>
    rw [ha, Bool.cond_true] at h
    generalize hs0 : heronLoop96 (a.shiftLeft 96) 14 (maxNat 1 ((a.shiftRight 1).add mHalf96)) = s0 at h
    clear hs0
    unfold pSqrtNat96Core at h; dsimp only at h
    have ha1 : 1 ≤ a := Nat.ble_eq.mp ha
    set sl' : Nat := cond ((s0.mul s0).ble (a.shiftLeft 96)) s0 (s0.sub 1)
    set sh' : Nat := cond ((sl'.mul sl').beq (a.shiftLeft 96)) sl' sl'.succ
    cases hok : (Nat.ble 1 sl' && (sl'.mul sl').ble (a.shiftLeft 96) && (a.shiftLeft 96).ble (sh'.mul sh')) with
    | false => rw [hok] at h; have hnone : none = some (sl, sh) := h; cases hnone
    | true =>
      rw [hok, Bool.cond_true] at h
      injection h with hpair
      obtain ⟨hsl_eq, hsh_eq⟩ := Prod.mk.inj hpair
      rw [hsl_eq, hsh_eq] at hok
      rw [Bool.and_eq_true, Bool.and_eq_true] at hok
      have hsl1 : 1 ≤ sl := Nat.ble_eq.mp hok.1.1
      have hmulN : ∀ u v : Nat, u.mul v = u * v := fun _ _ => rfl
      have hloN : sl * sl ≤ a * pS := by
        have hb := Nat.ble_eq.mp hok.1.2
        have hshL : a.shiftLeft 96 = a * 2 ^ 96 := Nat.shiftLeft_eq a 96
        rw [hmulN, hshL] at hb; simpa [pS] using hb
      have hhiN : a * pS ≤ sh * sh := by
        have hb := Nat.ble_eq.mp hok.2
        have hshL : a.shiftLeft 96 = a * 2 ^ 96 := Nat.shiftLeft_eq a 96
        rw [hmulN, hshL] at hb; simpa [pS] using hb
      have hloR : (sl : ℝ) ^ 2 ≤ (a : ℝ) * pS := by exact_mod_cast (by simpa [sq] using hloN)
      have hhiR : (a : ℝ) * pS ≤ (sh : ℝ) ^ 2 := by exact_mod_cast (by simpa [sq] using hhiN)
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hpS) hpS]; nlinarith
      · rw [div_pow, div_le_div_iff₀ hpS (sq_pos_of_pos hpS)]; nlinarith

private theorem halfAngleStep96_sound {ulo uhi tlo thi : Nat} {u : ℝ}
    (hstep : halfAngleStep96 ulo uhi = some (tlo, thi))
    (hlo : (ulo : ℝ) / pS ≤ u) (hu : u ≤ (uhi : ℝ) / pS) :
    0 < tlo ∧ (tlo : ℝ) / pS ≤ halfAngleG u ∧ halfAngleG u ≤ (thi : ℝ) / pS := by
  have hpS := m96_pS_pos_R
  unfold halfAngleStep96 at hstep
  cases hord : Nat.ble 1 ulo && ulo.ble uhi with
  | false => rw [hord] at hstep; have hnone : none = some (tlo, thi) := hstep; cases hnone
  | true =>
    rw [hord, Bool.cond_true] at hstep
    rw [Bool.and_eq_true] at hord
    have hulo1 : 1 ≤ ulo := Nat.ble_eq.mp hord.1
    have hulo_pos : (0 : ℝ) < (ulo : ℝ) / pS := div_pos (by exact_mod_cast (by omega : 0 < ulo)) hpS
    have hu_pos : 0 < u := lt_of_lt_of_le hulo_pos hlo
    cases hsq1 : pSqrtNat96 (pS96.add (ceil96 (ulo.mul ulo))) with
    | none => rw [hsq1] at hstep; have hnone : none = some (tlo, thi) := hstep; cases hnone
    | some p1 =>
      rcases p1 with ⟨r1Lo, r1Hi⟩; rw [hsq1, Option.bind_some] at hstep
      cases hsq2 : pSqrtNat96 (pS96.add (floor96 (uhi.mul uhi))) with
      | none => rw [hsq2] at hstep; have hnone : none = some (tlo, thi) := hstep; cases hnone
      | some p2 =>
        rcases p2 with ⟨r2Lo, r2Hi⟩; rw [hsq2, Option.bind_some] at hstep
        dsimp only at hstep
        set tlo' := (ulo.shiftLeft 96).div (pS96.add r1Hi)
        set thi' := ceilDivNat (uhi.shiftLeft 96) (pS96.add r2Lo)
        cases htok : Nat.ble 1 tlo' && tlo'.ble thi' with
        | false => rw [htok] at hstep; have hnone : none = some (tlo, thi) := hstep; cases hnone
        | true =>
          rw [htok, Bool.cond_true] at hstep
          injection hstep with hpair
          obtain ⟨htlo_eq, hthi_eq⟩ := Prod.mk.inj hpair
          have htlo_def : tlo = (ulo.shiftLeft 96).div (pS96.add r1Hi) := htlo_eq.symm
          have hthi_def : thi = ceilDivNat (uhi.shiftLeft 96) (pS96.add r2Lo) := hthi_eq.symm
          rw [htlo_eq, hthi_eq] at htok
          rw [Bool.and_eq_true] at htok
          have htlo1 : 1 ≤ tlo := Nat.ble_eq.mp htok.1
          obtain ⟨_, _, _, hr1⟩ := pSqrtNat96_sound hsq1
          obtain ⟨_, _, hr2, _⟩ := pSqrtNat96_sound hsq2
          have hr1_nn : (0 : ℝ) ≤ (r1Hi : ℝ) / pS := div_nonneg (Nat.cast_nonneg _) hpS.le
          have hadd_nat : ∀ a b : Nat, a.add b = a + b := fun _ _ => rfl
          have hmul_nat : ∀ a b : Nat, a.mul b = a * b := fun _ _ => rfl
          have hshL : ∀ a : Nat, a.shiftLeft 96 = a * 2 ^ 96 := fun a => Nat.shiftLeft_eq a 96
          have h1u2_le_r1 : 1 + ((ulo : ℝ) / pS) ^ 2 ≤ ((r1Hi : ℝ) / pS) ^ 2 := by
            refine le_trans ?_ hr1
            rw [hadd_nat, hmul_nat, Nat.cast_add, add_div, pS96_eq, div_self hpS.ne', sq]
            exact add_le_add_right (le_ceil96_mul (x := (ulo : ℝ) / pS) (y := (ulo : ℝ) / pS)
              (div_nonneg (Nat.cast_nonneg _) hpS.le)
              (div_nonneg (Nat.cast_nonneg _) hpS.le) le_rfl le_rfl) 1
          have hr2_le_1u2 : ((r2Lo : ℝ) / pS) ^ 2 ≤ 1 + ((uhi : ℝ) / pS) ^ 2 := by
            refine le_trans hr2 ?_
            rw [hadd_nat, hmul_nat, Nat.cast_add, add_div, pS96_eq, div_self hpS.ne', sq]
            exact add_le_add_right (floor96_mul_le (a := uhi) (b := uhi) le_rfl le_rfl) 1
          have hsqrt1 : Real.sqrt (1 + ((ulo : ℝ) / pS) ^ 2) ≤ (r1Hi : ℝ) / pS :=
            Real.sqrt_le_iff.mpr ⟨hr1_nn, h1u2_le_r1⟩
          have hsqrt2 : (r2Lo : ℝ) / pS ≤ Real.sqrt (1 + ((uhi : ℝ) / pS) ^ 2) :=
            Real.le_sqrt_of_sq_le hr2_le_1u2
          have hden1_pos : 0 < pS96.add r1Hi := by rw [hadd_nat]; exact Nat.add_pos_left m96_pS96_pos_N _
          have hden2_pos : 0 < pS96.add r2Lo := by rw [hadd_nat]; exact Nat.add_pos_left m96_pS96_pos_N _
          have htlo_le : (tlo : ℝ) / pS ≤ halfAngleG ((ulo : ℝ) / pS) := by
            rw [htlo_def]
            have hd := div_le_div_of_nonneg_right (natDiv_le_div (ulo.shiftLeft 96) (pS96.add r1Hi) hden1_pos) hpS.le
            have hleft : (ulo : ℝ) / pS / (1 + (r1Hi : ℝ) / pS) = ((ulo.shiftLeft 96 : Nat) : ℝ) / ((pS96.add r1Hi : Nat) : ℝ) / pS := by
              rw [hshL, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              have hp2 : (2 : ℝ) ^ 96 = (pS : ℝ) := by norm_num [pS]
              rw [hadd_nat, Nat.cast_add, pS96_eq, hp2]
              have hdenR : (0 : ℝ) < (pS : ℝ) + (r1Hi : ℝ) := by positivity
              field_simp [hpS.ne', hdenR.ne']
            refine le_trans hd (le_trans (le_of_eq hleft.symm) ?_)
            unfold halfAngleG
            exact div_le_div_of_nonneg_left hulo_pos.le (by positivity) (add_le_add_right hsqrt1 1)
          have hthi_ge : halfAngleG ((uhi : ℝ) / pS) ≤ (thi : ℝ) / pS := by
            rw [hthi_def]
            have hd := div_le_div_of_nonneg_right (div_le_ceilDivNat (uhi.shiftLeft 96) (pS96.add r2Lo) hden2_pos) hpS.le
            have hright : (uhi : ℝ) / pS / (1 + (r2Lo : ℝ) / pS) = ((uhi.shiftLeft 96 : Nat) : ℝ) / ((pS96.add r2Lo : Nat) : ℝ) / pS := by
              rw [hshL, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              have hp2 : (2 : ℝ) ^ 96 = (pS : ℝ) := by norm_num [pS]
              rw [hadd_nat, Nat.cast_add, pS96_eq, hp2]
              have hdenR : (0 : ℝ) < (pS : ℝ) + (r2Lo : ℝ) := by positivity
              field_simp [hpS.ne', hdenR.ne']
            refine le_trans ?_ (le_trans (le_of_eq hright) hd)
            unfold halfAngleG
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add_right hsqrt2 1)
          exact ⟨by omega,
            le_trans htlo_le (halfAngleG_mono hulo_pos hlo),
            le_trans (halfAngleG_mono hu_pos hu) hthi_ge⟩

private theorem halfAngle4_96_sound {slo shi ulo uhi : Nat} {s : ℝ}
    (h4 : halfAngle4_96 slo shi = some (ulo, uhi))
    (hs_lo : (slo : ℝ) / pS ≤ s) (hs_hi : s ≤ (shi : ℝ) / pS) (hs_pos : 0 < s) :
    0 < ulo ∧ 16 * Real.arctan ((ulo : ℝ) / pS) ≤ Real.arctan s ∧ Real.arctan s ≤ 16 * Real.arctan ((uhi : ℝ) / pS) := by
  unfold halfAngle4_96 at h4
  cases h1 : halfAngleStep96 slo shi with
  | none => rw [h1] at h4; cases h4
  | some p1 =>
    rcases p1 with ⟨u1l, u1h⟩; rw [h1] at h4; dsimp only [Bind.bind, Option.bind] at h4
    cases h2 : halfAngleStep96 u1l u1h with
    | none => rw [h2] at h4; cases h4
    | some p2 =>
      rcases p2 with ⟨u2l, u2h⟩; rw [h2] at h4; dsimp only [Bind.bind, Option.bind] at h4
      cases h3 : halfAngleStep96 u2l u2h with
      | none => rw [h3] at h4; cases h4
      | some p3 =>
        rcases p3 with ⟨u3l, u3h⟩; rw [h3] at h4; dsimp only [Bind.bind, Option.bind] at h4
        obtain ⟨_, h1_lo, h1_hi⟩ := halfAngleStep96_sound h1 hs_lo hs_hi
        obtain ⟨_, h2_lo, h2_hi⟩ := halfAngleStep96_sound h2 h1_lo h1_hi
        obtain ⟨_, h3_lo, h3_hi⟩ := halfAngleStep96_sound h3 h2_lo h2_hi
        obtain ⟨h4_pos, h4_lo, h4_hi⟩ := halfAngleStep96_sound h4 h3_lo h3_hi
        have hg1 : 0 < halfAngleG s := halfAngleG_pos hs_pos
        have hg2 : 0 < halfAngleG (halfAngleG s) := halfAngleG_pos hg1
        have hg3 : 0 < halfAngleG (halfAngleG (halfAngleG s)) := halfAngleG_pos hg2
        have h16 : Real.arctan s = 16 * Real.arctan (halfAngleG (halfAngleG (halfAngleG (halfAngleG s)))) := by
          rw [arctan_eq_two_mul_halfAngleG hs_pos, arctan_eq_two_mul_halfAngleG hg1,
              arctan_eq_two_mul_halfAngleG hg2, arctan_eq_two_mul_halfAngleG hg3]; ring
        rw [h16]
        exact ⟨h4_pos,
          mul_le_mul_of_nonneg_left (Real.arctan_strictMono.monotone h4_lo) (by norm_num),
          mul_le_mul_of_nonneg_left (Real.arctan_strictMono.monotone h4_hi) (by norm_num)⟩

private theorem si96Mem_atanPoly96 (k m : Nat) {X : SI96} {x : ℝ} (hx : si96Mem X x) :
    si96Mem (atanPoly96 k m X) (atanPolyR k m x) := by
  induction m generalizing k with
  | zero =>
    rw [atanPoly96.eq_1]; unfold atanPolyR; exact si96Mem_zero
  | succ m ih =>
    rw [atanPoly96.eq_2]
    have hcoef : si96Mem (atanCoef96 k) (1 / (2 * (k : ℝ) + 1)) := by
      unfold atanCoef96
      rw [si96Mem_iff_pos]
      have hd : 0 < (Nat.mul 2 k).add 1 := by change 0 < 2 * k + 1; omega
      have hdiv := natDiv_le_div pS96 ((Nat.mul 2 k).add 1) hd
      have hceil := div_le_ceilDivNat pS96 ((Nat.mul 2 k).add 1) hd
      have hden : (((Nat.mul 2 k).add 1 : Nat) : ℝ) = 2 * (k : ℝ) + 1 := by
        change ((2 * k + 1 : Nat) : ℝ) = _; push_cast; ring
      have hpS := m96_pS_pos_R
      have h1 : (pS96 : ℝ) / ((Nat.mul 2 k).add 1 : Nat) / pS = 1 / (2 * (k : ℝ) + 1) := by
        rw [pS96_eq, hden]; field_simp [hpS.ne']
      constructor
      · refine le_trans (div_le_div_of_nonneg_right hdiv hpS.le) (le_of_eq h1)
      · refine le_trans (le_of_eq h1.symm) (div_le_div_of_nonneg_right hceil hpS.le)
    have hsub := si96Mem_sub hcoef (si96Mem_mul hx (ih (k + 1)))
    have hR : atanPolyR k (m + 1) x = 1 / (2 * (k : ℝ) + 1) - x * atanPolyR (k + 1) m x := by
      rw [atanPolyR.eq_2]; ring
    rw [hR]; exact hsub

private theorem s96_series_step_terms {plo phi : Nat} {k : Nat} {vr : ℝ}
    (hplo : (plo : ℝ) / pS ≤ vr ^ k) (hphi : vr ^ k ≤ (phi : ℝ) / pS) :
    let d0 := (Nat.mul 2 k).add 1; let d1 := (Nat.mul 2 k).add 3; let d2 := (Nat.mul 2 k).add 5
    let m1 := k.succ; let m2 := (k.add 2).mul m1
    ((plo.div d0 : ℝ) / pS ≤ vr ^ k / (2 * (k : ℝ) + 1) ∧
      vr ^ k / (2 * (k : ℝ) + 1) ≤ (ceilDivNat phi d0 : ℝ) / pS) ∧
    (((plo.mul m1).div d1 : ℝ) / pS ≤ ((k : ℝ) + 1) * vr ^ k / (2 * (k : ℝ) + 3) ∧
      ((k : ℝ) + 1) * vr ^ k / (2 * (k : ℝ) + 3) ≤ (ceilDivNat (phi.mul m1) d1 : ℝ) / pS) ∧
    (((plo.mul m2).div d2 : ℝ) / pS ≤ ((k : ℝ) + 2) * ((k : ℝ) + 1) * vr ^ k / (2 * (k : ℝ) + 5) ∧
      ((k : ℝ) + 2) * ((k : ℝ) + 1) * vr ^ k / (2 * (k : ℝ) + 5) ≤ (ceilDivNat (phi.mul m2) d2 : ℝ) / pS) := by
  have hpS := m96_pS_pos_R
  have haddN : ∀ a b : Nat, a.add b = a + b := fun _ _ => rfl
  have hmulN : ∀ a b : Nat, a.mul b = a * b := fun _ _ => rfl
  have hd0p : 0 < (Nat.mul 2 k).add 1 := by rw [hmulN, haddN]; omega
  have hd1p : 0 < (Nat.mul 2 k).add 3 := by rw [hmulN, haddN]; omega
  have hd2p : 0 < (Nat.mul 2 k).add 5 := by rw [hmulN, haddN]; omega
  have hd0R : (((Nat.mul 2 k).add 1 : Nat) : ℝ) = 2 * (k : ℝ) + 1 := by rw [hmulN, haddN]; push_cast; ring
  have hd1R : (((Nat.mul 2 k).add 3 : Nat) : ℝ) = 2 * (k : ℝ) + 3 := by rw [hmulN, haddN]; push_cast; ring
  have hd2R : (((Nat.mul 2 k).add 5 : Nat) : ℝ) = 2 * (k : ℝ) + 5 := by rw [hmulN, haddN]; push_cast; ring
  have hm1R : (k.succ : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hm2R : (((k.add 2).mul k.succ : Nat) : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
    rw [hmulN, haddN]; push_cast; ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine le_trans (div_le_div_of_nonneg_right (natDiv_le_div plo _ hd0p) hpS.le) ?_
    rw [div_div, hd0R, mul_comm (2 * (k : ℝ) + 1) _, ← div_div]
    exact div_le_div_of_nonneg_right hplo (by positivity)
  · refine le_trans ?_ (div_le_div_of_nonneg_right (div_le_ceilDivNat phi _ hd0p) hpS.le)
    rw [div_div, hd0R, mul_comm (2 * (k : ℝ) + 1) _, ← div_div]
    exact div_le_div_of_nonneg_right hphi (by positivity)
  · refine le_trans (div_le_div_of_nonneg_right (natDiv_le_div (plo.mul k.succ) _ hd1p) hpS.le) ?_
    have hc_eq : ((plo.mul k.succ : Nat) : ℝ) / ((Nat.mul 2 k).add 3 : Nat) / pS =
        ((k : ℝ) + 1) / (2 * (k : ℝ) + 3) * ((plo : ℝ) / pS) := by
      rw [hmulN, Nat.cast_mul, hm1R, hd1R]; ring
    rw [hc_eq]
    have hgoal_eq : ((k : ℝ) + 1) * vr ^ k / (2 * (k : ℝ) + 3) =
        ((k : ℝ) + 1) / (2 * (k : ℝ) + 3) * vr ^ k := by ring
    rw [hgoal_eq]
    exact mul_le_mul_of_nonneg_left hplo (by positivity)
  · refine le_trans ?_ (div_le_div_of_nonneg_right (div_le_ceilDivNat (phi.mul k.succ) _ hd1p) hpS.le)
    have hc_eq : ((phi.mul k.succ : Nat) : ℝ) / ((Nat.mul 2 k).add 3 : Nat) / pS =
        ((k : ℝ) + 1) / (2 * (k : ℝ) + 3) * ((phi : ℝ) / pS) := by
      rw [hmulN, Nat.cast_mul, hm1R, hd1R]; ring
    rw [hc_eq]
    have hgoal_eq : ((k : ℝ) + 1) * vr ^ k / (2 * (k : ℝ) + 3) =
        ((k : ℝ) + 1) / (2 * (k : ℝ) + 3) * vr ^ k := by ring
    rw [hgoal_eq]
    exact mul_le_mul_of_nonneg_left hphi (by positivity)
  · refine le_trans (div_le_div_of_nonneg_right (natDiv_le_div (plo.mul ((k.add 2).mul k.succ)) _ hd2p) hpS.le) ?_
    have hc_eq : ((plo.mul ((k.add 2).mul k.succ) : Nat) : ℝ) / ((Nat.mul 2 k).add 5 : Nat) / pS =
        (((k : ℝ) + 2) * ((k : ℝ) + 1)) / (2 * (k : ℝ) + 5) * ((plo : ℝ) / pS) := by
      rw [hmulN, Nat.cast_mul, hm2R, hd2R]; ring
    rw [hc_eq]
    have hgoal_eq : ((k : ℝ) + 2) * ((k : ℝ) + 1) * vr ^ k / (2 * (k : ℝ) + 5) =
        (((k : ℝ) + 2) * ((k : ℝ) + 1)) / (2 * (k : ℝ) + 5) * vr ^ k := by ring
    rw [hgoal_eq]
    exact mul_le_mul_of_nonneg_left hplo (by positivity)
  · refine le_trans ?_ (div_le_div_of_nonneg_right (div_le_ceilDivNat (phi.mul ((k.add 2).mul k.succ)) _ hd2p) hpS.le)
    have hc_eq : ((phi.mul ((k.add 2).mul k.succ) : Nat) : ℝ) / ((Nat.mul 2 k).add 5 : Nat) / pS =
        (((k : ℝ) + 2) * ((k : ℝ) + 1)) / (2 * (k : ℝ) + 5) * ((phi : ℝ) / pS) := by
      rw [hmulN, Nat.cast_mul, hm2R, hd2R]; ring
    rw [hc_eq]
    have hgoal_eq : ((k : ℝ) + 2) * ((k : ℝ) + 1) * vr ^ k / (2 * (k : ℝ) + 5) =
        (((k : ℝ) + 2) * ((k : ℝ) + 1)) / (2 * (k : ℝ) + 5) * vr ^ k := by ring
    rw [hgoal_eq]
    exact mul_le_mul_of_nonneg_left hphi (by positivity)

private theorem matanPosSeries96_inv (x : Nat) :
    ∀ (rem k : Nat) (even : Bool) (plo phi e0l e0h o0l o0h e1l e1h o1l o1h e2l e2h o2l o2h : Nat),
      let xr : ℝ := (x : ℝ) / pS
      (even = true ↔ k % 2 = 0) →
      (plo : ℝ) / pS ≤ xr ^ k → xr ^ k ≤ (phi : ℝ) / pS →
      let res := matanPosSeries96 x rem k even plo phi e0l e0h o0l o0h e1l e1h o1l o1h e2l e2h o2l o2h
      let se0 := ∑ j ∈ Finset.range rem, if (k + j) % 2 = 0 then xr ^ (k + j) / (2 * (k + j : ℕ) + 1 : ℝ) else 0
      let so0 := ∑ j ∈ Finset.range rem, if (k + j) % 2 = 1 then xr ^ (k + j) / (2 * (k + j : ℕ) + 1 : ℝ) else 0
      let se1 := ∑ j ∈ Finset.range rem, if (k + j) % 2 = 1 then ((k + j : ℕ) + 1 : ℝ) * xr ^ (k + j) / (2 * (k + j : ℕ) + 3 : ℝ) else 0
      let so1 := ∑ j ∈ Finset.range rem, if (k + j) % 2 = 0 then ((k + j : ℕ) + 1 : ℝ) * xr ^ (k + j) / (2 * (k + j : ℕ) + 3 : ℝ) else 0
      let se2 := ∑ j ∈ Finset.range rem, if (k + j) % 2 = 0 then ((k + j : ℕ) + 2 : ℝ) * ((k + j : ℕ) + 1 : ℝ) * xr ^ (k + j) / (2 * (k + j : ℕ) + 5 : ℝ) else 0
      let so2 := ∑ j ∈ Finset.range rem, if (k + j) % 2 = 1 then ((k + j : ℕ) + 2 : ℝ) * ((k + j : ℕ) + 1 : ℝ) * xr ^ (k + j) / (2 * (k + j : ℕ) + 5 : ℝ) else 0
      ((res.1.1 : ℝ) / pS ≤ (e0l : ℝ) / pS + se0 ∧ (e0h : ℝ) / pS + se0 ≤ (res.1.2.1 : ℝ) / pS) ∧
      ((res.1.2.2.1 : ℝ) / pS ≤ (o0l : ℝ) / pS + so0 ∧ (o0h : ℝ) / pS + so0 ≤ (res.1.2.2.2 : ℝ) / pS) ∧
      ((res.2.1.1 : ℝ) / pS ≤ (e1l : ℝ) / pS + se1 ∧ (e1h : ℝ) / pS + se1 ≤ (res.2.1.2.1 : ℝ) / pS) ∧
      ((res.2.1.2.2.1 : ℝ) / pS ≤ (o1l : ℝ) / pS + so1 ∧ (o1h : ℝ) / pS + so1 ≤ (res.2.1.2.2.2 : ℝ) / pS) ∧
      ((res.2.2.1.1 : ℝ) / pS ≤ (e2l : ℝ) / pS + se2 ∧ (e2h : ℝ) / pS + se2 ≤ (res.2.2.1.2.1 : ℝ) / pS) ∧
      ((res.2.2.1.2.2.1 : ℝ) / pS ≤ (o2l : ℝ) / pS + so2 ∧ (o2h : ℝ) / pS + so2 ≤ (res.2.2.1.2.2.2 : ℝ) / pS) ∧
      xr ^ (k + rem) ≤ (res.2.2.2 : ℝ) / pS := by
  intro rem; induction rem with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hphi
    rw [matanPosSeries96.eq_1]; simp [hphi]
  | succ r ih =>
    intro k even plo phi e0l e0h o0l o0h e1l e1h o1l o1h e2l e2h o2l o2h xr heven hplo hphi
    have hpS := m96_pS_pos_R
    have hxr_nn : 0 ≤ xr := div_nonneg (Nat.cast_nonneg _) hpS.le
    have hplo' : (floor96 (plo.mul x) : ℝ) / pS ≤ xr ^ (k + 1) := by
      rw [pow_succ]; exact floor96_mul_le hplo le_rfl
    have hphi' : xr ^ (k + 1) ≤ (ceil96 (phi.mul x) : ℝ) / pS := by
      rw [pow_succ]; exact le_ceil96_mul (pow_nonneg hxr_nn k) hxr_nn hphi le_rfl
    obtain ⟨⟨ht0l, ht0h⟩, ⟨ht1l, ht1h⟩, ⟨ht2l, ht2h⟩⟩ := s96_series_step_terms hplo hphi
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (r + 1), f (k + j) = f k + ∑ j ∈ Finset.range r, f (k + 1 + j) :=
      fun f => by rw [Finset.sum_range_succ', Nat.add_zero, add_comm]; congr 1; exact Finset.sum_congr rfl fun j _ => congrArg f (by omega)
    have haddN : ∀ a b : Nat, a.add b = a + b := fun _ _ => rfl
    have hadd_div : ∀ a b : Nat, ((a.add b : Nat) : ℝ) / pS = (a : ℝ) / pS + (b : ℝ) / pS := fun a b => by
      rw [haddN, Nat.cast_add, add_div]
    rw [matanPosSeries96.eq_2]
    cases even with
    | true =>
      have hk0 : k % 2 = 0 := heven.mp rfl
      have hk1 : (k + 1) % 2 ≠ 0 := by omega
      have hih := ih (k + 1) false (floor96 (plo.mul x)) (ceil96 (phi.mul x))
        (e0l.add (plo.div ((Nat.mul 2 k).add 1))) (e0h.add (ceilDivNat phi ((Nat.mul 2 k).add 1)))
        o0l o0h e1l e1h
        (o1l.add ((plo.mul k.succ).div ((Nat.mul 2 k).add 3))) (o1h.add (ceilDivNat (phi.mul k.succ) ((Nat.mul 2 k).add 3)))
        (e2l.add ((plo.mul ((k.add 2).mul k.succ)).div ((Nat.mul 2 k).add 5)))
        (e2h.add (ceilDivNat (phi.mul ((k.add 2).mul k.succ)) ((Nat.mul 2 k).add 5)))
        o2l o2h (by simp [hk1]) hplo' hphi'
      dsimp only at hih ⊢
      have hk0_ne1 : k % 2 ≠ 1 := by omega
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [hsplit (fun n => if n % 2 = 0 then xr ^ n / (2 * n + 1 : ℝ) else 0)]; simp only [hk0, ↓reduceIte]
        have := hih.1.1; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => if n % 2 = 0 then xr ^ n / (2 * n + 1 : ℝ) else 0)]; simp only [hk0, ↓reduceIte]
        have := hih.1.2; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => if n % 2 = 1 then xr ^ n / (2 * n + 1 : ℝ) else 0)]; simp only [hk0_ne1, ↓reduceIte]
        linarith [hih.2.1.1]
      · rw [hsplit (fun n => if n % 2 = 1 then xr ^ n / (2 * n + 1 : ℝ) else 0)]; simp only [hk0_ne1, ↓reduceIte]
        linarith [hih.2.1.2]
      · rw [hsplit (fun n => if n % 2 = 1 then ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ) else 0)]; simp only [hk0_ne1, ↓reduceIte]
        linarith [hih.2.2.1.1]
      · rw [hsplit (fun n => if n % 2 = 1 then ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ) else 0)]; simp only [hk0_ne1, ↓reduceIte]
        linarith [hih.2.2.1.2]
      · rw [hsplit (fun n => if n % 2 = 0 then ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ) else 0)]; simp only [hk0, ↓reduceIte]
        have := hih.2.2.2.1.1; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => if n % 2 = 0 then ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ) else 0)]; simp only [hk0, ↓reduceIte]
        have := hih.2.2.2.1.2; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => if n % 2 = 0 then ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ) else 0)]; simp only [hk0, ↓reduceIte]
        have := hih.2.2.2.2.1.1; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => if n % 2 = 0 then ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ) else 0)]; simp only [hk0, ↓reduceIte]
        have := hih.2.2.2.2.1.2; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => if n % 2 = 1 then ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ) else 0)]; simp only [hk0_ne1, ↓reduceIte]
        linarith [hih.2.2.2.2.2.1.1]
      · rw [hsplit (fun n => if n % 2 = 1 then ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ) else 0)]; simp only [hk0_ne1, ↓reduceIte]
        linarith [hih.2.2.2.2.2.1.2]
      · rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2.2.2.2
    | false =>
      have hk1 : k % 2 = 1 := by
        have hne : k % 2 ≠ 0 := fun hc => Bool.false_ne_true (heven.mpr hc)
        omega
      have hk1_ne0 : k % 2 ≠ 0 := by omega
      have hk1' : (k + 1) % 2 = 0 := by omega
      have hih := ih (k + 1) true (floor96 (plo.mul x)) (ceil96 (phi.mul x))
        e0l e0h
        (o0l.add (plo.div ((Nat.mul 2 k).add 1))) (o0h.add (ceilDivNat phi ((Nat.mul 2 k).add 1)))
        (e1l.add ((plo.mul k.succ).div ((Nat.mul 2 k).add 3))) (e1h.add (ceilDivNat (phi.mul k.succ) ((Nat.mul 2 k).add 3)))
        o1l o1h e2l e2h
        (o2l.add ((plo.mul ((k.add 2).mul k.succ)).div ((Nat.mul 2 k).add 5)))
        (o2h.add (ceilDivNat (phi.mul ((k.add 2).mul k.succ)) ((Nat.mul 2 k).add 5)))
        (by simp [hk1']) hplo' hphi'
      dsimp only at hih ⊢
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [hsplit (fun n => if n % 2 = 0 then xr ^ n / (2 * n + 1 : ℝ) else 0)]; simp only [hk1_ne0, ↓reduceIte]
        linarith [hih.1.1]
      · rw [hsplit (fun n => if n % 2 = 0 then xr ^ n / (2 * n + 1 : ℝ) else 0)]; simp only [hk1_ne0, ↓reduceIte]
        linarith [hih.1.2]
      · rw [hsplit (fun n => if n % 2 = 1 then xr ^ n / (2 * n + 1 : ℝ) else 0)]; simp only [hk1, ↓reduceIte]
        have := hih.2.1.1; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => if n % 2 = 1 then xr ^ n / (2 * n + 1 : ℝ) else 0)]; simp only [hk1, ↓reduceIte]
        have := hih.2.1.2; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => if n % 2 = 1 then ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ) else 0)]; simp only [hk1, ↓reduceIte]
        have := hih.2.2.1.1; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => if n % 2 = 1 then ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ) else 0)]; simp only [hk1, ↓reduceIte]
        have := hih.2.2.1.2; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => if n % 2 = 0 then ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ) else 0)]; simp only [hk1_ne0, ↓reduceIte]
        linarith [hih.2.2.2.1.1]
      · rw [hsplit (fun n => if n % 2 = 0 then ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ) else 0)]; simp only [hk1_ne0, ↓reduceIte]
        linarith [hih.2.2.2.1.2]
      · rw [hsplit (fun n => if n % 2 = 0 then ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ) else 0)]; simp only [hk1_ne0, ↓reduceIte]
        linarith [hih.2.2.2.2.1.1]
      · rw [hsplit (fun n => if n % 2 = 0 then ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ) else 0)]; simp only [hk1_ne0, ↓reduceIte]
        linarith [hih.2.2.2.2.1.2]
      · rw [hsplit (fun n => if n % 2 = 1 then ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ) else 0)]; simp only [hk1, ↓reduceIte]
        have := hih.2.2.2.2.2.1.1; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => if n % 2 = 1 then ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ) else 0)]; simp only [hk1, ↓reduceIte]
        have := hih.2.2.2.2.2.1.2; rw [hadd_div] at this; linarith
      · rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2.2.2.2

private theorem matanNegSeries96_inv (r : Nat) :
    ∀ (rem k : Nat) (plo phi flo fhi fplo fphi fpplo fpphi : Nat),
      let rr : ℝ := (r : ℝ) / pS
      (plo : ℝ) / pS ≤ rr ^ k → rr ^ k ≤ (phi : ℝ) / pS →
      let res := matanNegSeries96 r rem k plo phi flo fhi fplo fphi fpplo fpphi
      let s0 := ∑ j ∈ Finset.range rem, rr ^ (k + j) / (2 * (k + j : ℕ) + 1 : ℝ)
      let s1 := ∑ j ∈ Finset.range rem, ((k + j : ℕ) + 1 : ℝ) * rr ^ (k + j) / (2 * (k + j : ℕ) + 3 : ℝ)
      let s2 := ∑ j ∈ Finset.range rem, ((k + j : ℕ) + 2 : ℝ) * ((k + j : ℕ) + 1 : ℝ) * rr ^ (k + j) / (2 * (k + j : ℕ) + 5 : ℝ)
      ((res.1.1 : ℝ) / pS ≤ (flo : ℝ) / pS + s0 ∧ (fhi : ℝ) / pS + s0 ≤ (res.1.2 : ℝ) / pS) ∧
      ((res.2.1.1 : ℝ) / pS ≤ (fplo : ℝ) / pS + s1 ∧ (fphi : ℝ) / pS + s1 ≤ (res.2.1.2 : ℝ) / pS) ∧
      ((res.2.2.1.1 : ℝ) / pS ≤ (fpplo : ℝ) / pS + s2 ∧ (fpphi : ℝ) / pS + s2 ≤ (res.2.2.1.2 : ℝ) / pS) ∧
      rr ^ (k + rem) ≤ (res.2.2.2 : ℝ) / pS := by
  intro rem; induction rem with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ hphi
    rw [matanNegSeries96.eq_1]; simp [hphi]
  | succ rem ih =>
    intro k plo phi flo fhi fplo fphi fpplo fpphi rr hplo hphi
    have hpS := m96_pS_pos_R
    have hrr_nn : 0 ≤ rr := div_nonneg (Nat.cast_nonneg _) hpS.le
    have hplo' : (floor96 (plo.mul r) : ℝ) / pS ≤ rr ^ (k + 1) := by
      rw [pow_succ]; exact floor96_mul_le hplo le_rfl
    have hphi' : rr ^ (k + 1) ≤ (ceil96 (phi.mul r) : ℝ) / pS := by
      rw [pow_succ]; exact le_ceil96_mul (pow_nonneg hrr_nn k) hrr_nn hphi le_rfl
    obtain ⟨⟨ht0l, ht0h⟩, ⟨ht1l, ht1h⟩, ⟨ht2l, ht2h⟩⟩ := s96_series_step_terms hplo hphi
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (rem + 1), f (k + j) = f k + ∑ j ∈ Finset.range rem, f (k + 1 + j) :=
      fun f => by rw [Finset.sum_range_succ', Nat.add_zero, add_comm]; congr 1; exact Finset.sum_congr rfl fun j _ => congrArg f (by omega)
    have haddN : ∀ a b : Nat, a.add b = a + b := fun _ _ => rfl
    have hadd_div : ∀ a b : Nat, ((a.add b : Nat) : ℝ) / pS = (a : ℝ) / pS + (b : ℝ) / pS := fun a b => by
      rw [haddN, Nat.cast_add, add_div]
    rw [matanNegSeries96.eq_2]
    have hih := ih (k + 1) (floor96 (plo.mul r)) (ceil96 (phi.mul r))
      (flo.add (plo.div ((Nat.mul 2 k).add 1))) (fhi.add (ceilDivNat phi ((Nat.mul 2 k).add 1)))
      (fplo.add ((plo.mul k.succ).div ((Nat.mul 2 k).add 3))) (fphi.add (ceilDivNat (phi.mul k.succ) ((Nat.mul 2 k).add 3)))
      (fpplo.add ((plo.mul ((k.add 2).mul k.succ)).div ((Nat.mul 2 k).add 5)))
      (fpphi.add (ceilDivNat (phi.mul ((k.add 2).mul k.succ)) ((Nat.mul 2 k).add 5))) hplo' hphi'
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by rw [show k + (rem + 1) = k + 1 + rem by omega]; exact hih.2.2.2⟩
    · rw [hsplit (fun n => rr ^ n / (2 * n + 1 : ℝ))]; have := hih.1.1; rw [hadd_div] at this; linarith
    · rw [hsplit (fun n => rr ^ n / (2 * n + 1 : ℝ))]; have := hih.1.2; rw [hadd_div] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 1) * rr ^ n / (2 * n + 3 : ℝ))]; have := hih.2.1.1; rw [hadd_div] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 1) * rr ^ n / (2 * n + 3 : ℝ))]; have := hih.2.1.2; rw [hadd_div] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 2) * ((n : ℝ) + 1) * rr ^ n / (2 * n + 5 : ℝ))]; have := hih.2.2.1.1; rw [hadd_div] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 2) * ((n : ℝ) + 1) * rr ^ n / (2 * n + 5 : ℝ))]; have := hih.2.2.1.2; rw [hadd_div] at this; linarith

private theorem sMatanPt96Large_sound {mag slo shi ulo uhi : Nat} {F Fp Fpp : SI96}
    (h : sMatanPt96Large mag slo shi ulo uhi = some (F, Fp, Fpp))
    (hmag_pos : 0 < mag) (hslo_pos : 0 < slo)
    (hslo_le : (slo : ℝ) / pS ≤ Real.sqrt ((mag : ℝ) / pS))
    (hle_shi : Real.sqrt ((mag : ℝ) / pS) ≤ (shi : ℝ) / pS)
    (hulo_pos : 0 < ulo)
    (hat_lo : 16 * Real.arctan ((ulo : ℝ) / pS) ≤ Real.arctan (Real.sqrt ((mag : ℝ) / pS)))
    (hat_hi : Real.arctan (Real.sqrt ((mag : ℝ) / pS)) ≤ 16 * Real.arctan ((uhi : ℝ) / pS)) :
    let xr : ℝ := (mag : ℝ) / pS
    (-3 / 4 : ℝ) < xr ∧ si96Mem F (matan xr) ∧ si96Mem Fp (matanD xr) ∧ si96Mem Fpp (matanDD xr) := by
  let _ := hulo_pos
  have hpS := m96_pS_pos_R
  have haddN : ∀ a b : Nat, a.add b = a + b := fun _ _ => rfl
  have hmulN : ∀ a b : Nat, a.mul b = a * b := fun _ _ => rfl
  set xr : ℝ := (mag : ℝ) / pS
  have hxr_gt : (-3 / 4 : ℝ) < xr := lt_of_lt_of_le (by norm_num) (div_nonneg (Nat.cast_nonneg _) hpS.le)
  have hxr_pos : 0 < xr := div_pos (by exact_mod_cast hmag_pos) hpS
  have hs_pos : 0 < Real.sqrt xr := Real.sqrt_pos.mpr hxr_pos
  unfold sMatanPt96Large at h
  generalize hpLo_def : (SI96.pos ulo ulo).mul (atanPoly96 0 10 ((SI96.pos ulo ulo).mul (SI96.pos ulo ulo))) = pLo at h
  generalize hpHi_def : (SI96.pos uhi uhi).mul (atanPoly96 0 9 ((SI96.pos uhi uhi).mul (SI96.pos uhi uhi))) = pHi at h
  unfold sMatanPt96LargeTail at h; dsimp only at h
  cases pLo with
  | zero => dsimp only at h; cases h
  | neg _ _ => dsimp only at h; cases h
  | mix _ _ => dsimp only at h; cases h
  | pos pLoL pLoHi =>
  dsimp only at h
  set atlo := pLoL.shiftLeft 4
  set athi := pHi.absMax.shiftLeft 4
  have hshL : ∀ a : Nat, a.shiftLeft 96 = a * 2 ^ 96 := fun a => Nat.shiftLeft_eq a 96
  by_cases hposOK : (Nat.ble 1 atlo && Nat.ble 1 slo && Nat.ble 1 shi) = true
  · rw [hposOK, Bool.cond_true] at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at hposOK
    have hatlo1 : 1 ≤ atlo := Nat.ble_eq.mp hposOK.1.1
    have hslo1 : 1 ≤ slo := Nat.ble_eq.mp hposOK.1.2
    have hshi1 : 1 ≤ shi := Nat.ble_eq.mp hposOK.2
    set twoX := mag.shiftLeft 1
    set opx := pS96.add mag
    set num35 := (Nat.mul 3 pS96).add (Nat.mul 5 mag)
    set opx2Lo := floor96 (opx.mul opx)
    set opx2Hi := ceil96 (opx.mul opx)
    set flo := (atlo.shiftLeft 96).div shi
    set fhi := ceilDivNat (athi.shiftLeft 96) slo
    set invLo := pS96Sq.div opx
    set invHi := ceilDivNat pS96Sq opx
    set fp := ((SI96.pos invLo invHi).sub (SI96.pos flo fhi)).divPosNat twoX
    set qLo := (num35.shiftLeft 96).div opx2Hi
    set qHi := ceilDivNat (num35.shiftLeft 96) opx2Lo
    set numDD := (SI96.pos (Nat.mul 3 flo) (Nat.mul 3 fhi)).sub (SI96.pos qLo qHi)
    set fx2 := SI96.pos (floor96 (twoX.mul twoX)) (ceil96 (twoX.mul twoX))
    cases hdiv : numDD.divPosSI96 fx2 with
    | none => rw [hdiv] at h; have hnone : none = some (F, Fp, Fpp) := h; cases hnone
    | some fpp =>
    rw [hdiv, Option.bind_some] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have huLo_mem : si96Mem (SI96.pos ulo ulo) ((ulo : ℝ) / pS) := by rw [si96Mem_iff_pos]; exact ⟨le_rfl, le_rfl⟩
    have huHi_mem : si96Mem (SI96.pos uhi uhi) ((uhi : ℝ) / pS) := by rw [si96Mem_iff_pos]; exact ⟨le_rfl, le_rfl⟩
    have hpLo_mem : si96Mem (SI96.pos pLoL pLoHi) ((ulo : ℝ) / pS * atanPolyR 0 10 (((ulo : ℝ) / pS) * ((ulo : ℝ) / pS))) := by
      rw [← hpLo_def]; exact si96Mem_mul huLo_mem (si96Mem_atanPoly96 0 10 (si96Mem_mul huLo_mem huLo_mem))
    have hpHi_mem : si96Mem pHi ((uhi : ℝ) / pS * atanPolyR 0 9 (((uhi : ℝ) / pS) * ((uhi : ℝ) / pS))) := by
      rw [← hpHi_def]; exact si96Mem_mul huHi_mem (si96Mem_atanPoly96 0 9 (si96Mem_mul huHi_mem huHi_mem))
    have huloR_nn : (0 : ℝ) ≤ (ulo : ℝ) / pS := div_nonneg (Nat.cast_nonneg _) hpS.le
    have huhiR_nn : (0 : ℝ) ≤ (uhi : ℝ) / pS := le_trans huloR_nn (Real.arctan_strictMono.le_iff_le.mp (by linarith))
    have hpLo_le : (pLoL : ℝ) / pS ≤ Real.arctan ((ulo : ℝ) / pS) := by
      rw [si96Mem_iff_pos] at hpLo_mem
      exact le_trans hpLo_mem.1 (atanPoly10_le_arctan huloR_nn)
    have hshL4 : ∀ a : Nat, a.shiftLeft 4 = a * 2 ^ 4 := fun a => Nat.shiftLeft_eq a 4
    have hshL1 : ∀ a : Nat, a.shiftLeft 1 = a * 2 ^ 1 := fun a => Nat.shiftLeft_eq a 1
    have hatlo_le : (atlo : ℝ) / pS ≤ Real.arctan (Real.sqrt xr) := by
      have h16 : (atlo : ℝ) / pS = 16 * ((pLoL : ℝ) / pS) := by
        change ((pLoL.shiftLeft 4 : Nat) : ℝ) / pS = _
        rw [hshL4]; push_cast; ring
      rw [h16]; linarith
    have hathi_ge : Real.arctan (Real.sqrt xr) ≤ (athi : ℝ) / pS := by
      have habs := si96AbsMax_bound hpHi_mem
      have h1 : Real.arctan ((uhi : ℝ) / pS) ≤ (pHi.absMax : ℝ) / pS :=
        le_trans (arctan_le_atanPoly9 huhiR_nn) (le_trans (le_abs_self _) habs)
      have h16 : (athi : ℝ) / pS = 16 * ((pHi.absMax : ℝ) / pS) := by
        dsimp only [athi]; rw [hshL4]; push_cast; ring
      rw [h16]; linarith
    have hmat_eq : matan xr = Real.arctan (Real.sqrt xr) / Real.sqrt xr := by unfold matan; simp [hxr_pos.ne', hxr_pos]
    have hflo_le : (flo : ℝ) / pS ≤ matan xr := by
      rw [hmat_eq]
      have hc := div_le_div_of_nonneg_right (natDiv_le_div (atlo.shiftLeft 96) shi (by omega)) hpS.le
      have hleft : (atlo : ℝ) / pS / ((shi : ℝ) / pS) = ((atlo.shiftLeft 96 : Nat) : ℝ) / (shi : ℝ) / pS := by
        rw [hshL, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hp2 : (2 : ℝ) ^ 96 = (pS : ℝ) := by norm_num [pS]
        rw [hp2]; field_simp [hpS.ne', (by positivity : (0 : ℝ) < shi)]
      refine le_trans hc (le_trans (le_of_eq hleft.symm) ?_)
      rw [div_le_div_iff₀ (div_pos (by exact_mod_cast hshi1) hpS) hs_pos]; nlinarith [Real.arctan_pos.mpr hs_pos]
    have hfhi_ge : matan xr ≤ (fhi : ℝ) / pS := by
      rw [hmat_eq]
      have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat (athi.shiftLeft 96) slo (by omega)) hpS.le
      have hright : (athi : ℝ) / pS / ((slo : ℝ) / pS) = ((athi.shiftLeft 96 : Nat) : ℝ) / (slo : ℝ) / pS := by
        rw [hshL, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hp2 : (2 : ℝ) ^ 96 = (pS : ℝ) := by norm_num [pS]
        rw [hp2]; field_simp [hpS.ne', (by positivity : (0 : ℝ) < slo)]
      refine le_trans ?_ (le_trans (le_of_eq hright) hc)
      rw [div_le_div_iff₀ hs_pos (div_pos (by exact_mod_cast hslo1) hpS)]; nlinarith [Real.arctan_pos.mpr hs_pos]
    have hf_mem : si96Mem (SI96.pos flo fhi) (matan xr) := si96Mem_iff_pos.mpr ⟨hflo_le, hfhi_ge⟩
    have hopx_pos : 0 < opx := by dsimp only [opx]; rw [haddN]; exact Nat.add_pos_left m96_pS96_pos_N _
    have hopx_eq : (opx : ℝ) / pS = 1 + xr := by
      dsimp only [opx, xr]; rw [haddN, Nat.cast_add, add_div, pS96_eq, div_self hpS.ne']
    have hinvLo : (invLo : ℝ) / pS ≤ 1 / (1 + xr) := by
      have hc := div_le_div_of_nonneg_right (natDiv_le_div pS96Sq opx hopx_pos) hpS.le
      have hleft : (pS96Sq : ℝ) / (opx : ℝ) / pS = 1 / (1 + xr) := by
        rw [pS96Sq_eq, ← hopx_eq]; push_cast; field_simp [hpS.ne', (by positivity : (0 : ℝ) < opx)]
      rwa [hleft] at hc
    have hinvHi : 1 / (1 + xr) ≤ (invHi : ℝ) / pS := by
      have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat pS96Sq opx hopx_pos) hpS.le
      have hright : (pS96Sq : ℝ) / (opx : ℝ) / pS = 1 / (1 + xr) := by
        rw [pS96Sq_eq, ← hopx_eq]; push_cast; field_simp [hpS.ne', (by positivity : (0 : ℝ) < opx)]
      rwa [hright] at hc
    have hinv_mem : si96Mem (SI96.pos invLo invHi) (1 / (1 + xr)) := si96Mem_iff_pos.mpr ⟨hinvLo, hinvHi⟩
    have htwoX_pos : 0 < twoX := by dsimp only [twoX]; rw [hshL1]; omega
    have htwoX_eq : (twoX : ℝ) / pS = 2 * xr := by
      dsimp only [twoX, xr]; rw [hshL1, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
    have hfp_mem : si96Mem fp (matanD xr) := by
      rw [matanD_of_ne hxr_pos.ne', one_div_mul_eq_div, ← htwoX_eq]
      exact si96Mem_divPosNat htwoX_pos (si96Mem_sub hinv_mem hf_mem)
    have hopx2_lo : (opx2Lo : ℝ) / pS ≤ (1 + xr) ^ 2 := by
      dsimp only [opx2Lo]; rw [sq, hmulN]; exact floor96_mul_le (a := opx) (b := opx) hopx_eq.le hopx_eq.le
    have hopx2_hi : (1 + xr) ^ 2 ≤ (opx2Hi : ℝ) / pS := by
      dsimp only [opx2Hi]; rw [sq, hmulN]; exact le_ceil96_mul (by positivity) (by positivity) hopx_eq.symm.le hopx_eq.symm.le
    have hopx2Lo_pos : 0 < opx2Lo := by
      have hle : pS96 ≤ opx := by dsimp only [opx]; rw [haddN]; omega
      have hm2 : pS96 * pS96 ≤ opx * opx := Nat.mul_le_mul hle hle
      have hdiv1 : (pS96 * pS96) / pS ≤ (opx * opx) / pS := Nat.div_le_div_right hm2
      have hp0 := m96_pS_pos_N
      have hps_le : pS96 ≤ (pS96 * pS96) / pS := by rw [pS96_eq, Nat.mul_div_cancel _ hp0]
      have hfl_eq : opx2Lo = (opx * opx) / pS := by
        dsimp only [opx2Lo]; rw [hmulN, floor96]
        have hsr : (opx * opx).shiftRight 96 = (opx * opx) / 2 ^ 96 := Nat.shiftRight_eq_div_pow _ 96
        rw [hsr, show (2 : Nat) ^ 96 = pS by norm_num [pS]]
      rw [hfl_eq]; have hp96 := m96_pS96_pos_N; omega
    have hopx2Hi_pos : 0 < opx2Hi := by exact_mod_cast (div_pos_iff_of_pos_right hpS).mp (lt_of_lt_of_le (by positivity) hopx2_hi)
    have hnum35_eq : (num35 : ℝ) / pS = 3 + 5 * xr := by
      dsimp only [num35, xr]; rw [haddN, hmulN, hmulN]; push_cast [pS96_eq]; field_simp [hpS.ne']
    have hqLo : (qLo : ℝ) / pS ≤ (3 + 5 * xr) / (1 + xr) ^ 2 := by
      have hc := div_le_div_of_nonneg_right (natDiv_le_div (num35.shiftLeft 96) opx2Hi hopx2Hi_pos) hpS.le
      have hleft : (3 + 5 * xr) / ((opx2Hi : ℝ) / pS) = ((num35.shiftLeft 96 : Nat) : ℝ) / (opx2Hi : ℝ) / pS := by
        rw [hshL, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hnum35_eq]
        have hp2 : (2 : ℝ) ^ 96 = (pS : ℝ) := by norm_num [pS]
        rw [hp2]; field_simp [hpS.ne', (by positivity : (0 : ℝ) < opx2Hi)]
      exact le_trans hc (le_trans (le_of_eq hleft.symm) (div_le_div_of_nonneg_left (by positivity) (by positivity) hopx2_hi))
    have hqHi : (3 + 5 * xr) / (1 + xr) ^ 2 ≤ (qHi : ℝ) / pS := by
      have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat (num35.shiftLeft 96) opx2Lo hopx2Lo_pos) hpS.le
      have hright : (3 + 5 * xr) / ((opx2Lo : ℝ) / pS) = ((num35.shiftLeft 96 : Nat) : ℝ) / (opx2Lo : ℝ) / pS := by
        rw [hshL, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hnum35_eq]
        have hp2 : (2 : ℝ) ^ 96 = (pS : ℝ) := by norm_num [pS]
        rw [hp2]; field_simp [hpS.ne', (by positivity : (0 : ℝ) < opx2Lo)]
      exact le_trans (div_le_div_of_nonneg_left (by positivity) (div_pos (by exact_mod_cast hopx2Lo_pos) hpS) hopx2_lo) (le_trans (le_of_eq hright) hc)
    have h3f_mem : si96Mem (SI96.pos (Nat.mul 3 flo) (Nat.mul 3 fhi)) (3 * matan xr) := by
      rw [si96Mem_iff_pos, hmulN, hmulN]; push_cast; constructor <;> [rw [mul_div_assoc]; rw [mul_div_assoc]] <;> linarith
    have hq_mem : si96Mem (SI96.pos qLo qHi) ((3 + 5 * xr) / (1 + xr) ^ 2) := si96Mem_iff_pos.mpr ⟨hqLo, hqHi⟩
    have hnumDD_mem := si96Mem_sub h3f_mem hq_mem
    have hfx2_mem : si96Mem fx2 (4 * xr ^ 2) := by
      rw [si96Mem_iff_pos, show (4 : ℝ) * xr ^ 2 = (2 * xr) * (2 * xr) by ring, ← htwoX_eq]
      rw [hmulN]
      exact ⟨floor96_mul_le (a := twoX) (b := twoX) le_rfl le_rfl,
             le_ceil96_mul (x := (twoX : ℝ) / pS) (y := (twoX : ℝ) / pS) (by positivity) (by positivity) le_rfl le_rfl⟩
    have hmatDD_eq : matanDD xr = (3 * matan xr - (3 + 5 * xr) / (1 + xr) ^ 2) / (4 * xr ^ 2) := by
      rw [matanDD_of_ne hxr_pos.ne']; field_simp [show (1 : ℝ) + xr ≠ 0 by positivity, hxr_pos.ne']; ring
    obtain ⟨_, hfpp_mem⟩ := si96Mem_divPosSI96 hdiv hnumDD_mem hfx2_mem
    rw [← hmatDD_eq] at hfpp_mem
    exact ⟨hxr_gt, hf_mem, hfp_mem, hfpp_mem⟩
  · have hposF : (Nat.ble 1 atlo && Nat.ble 1 slo && Nat.ble 1 shi) = false := Bool.eq_false_iff.mpr hposOK
    rw [hposF] at h; cases h

private theorem sMatanPt96_sound {isNeg : Bool} {mag : Nat} {F Fp Fpp : SI96}
    (h : sMatanPt96 isNeg mag = some (F, Fp, Fpp)) :
    let xr : ℝ := si96EndPtR isNeg mag
    (-3 / 4 : ℝ) < xr ∧ si96Mem F (matan xr) ∧ si96Mem Fp (matanD xr) ∧ si96Mem Fpp (matanDD xr) := by
  have hpS := m96_pS_pos_R
  have haddN : ∀ a b : Nat, a.add b = a + b := fun _ _ => rfl
  have hmulN : ∀ a b : Nat, a.mul b = a * b := fun _ _ => rfl
  cases isNeg with
  | true =>
    unfold sMatanPt96 at h; dsimp only at h
    by_cases hlow : mag.succ.ble mThreeQuarter96 = true
    · simp only [hlow, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hlt : mag < mThreeQuarter96 := Nat.ble_eq.mp hlow
      have hm34 : (mThreeQuarter96 : ℝ) = (3 / 4 : ℝ) * pS := by norm_num [mThreeQuarter96, mQuarter96, pS96, pS]
      have hxr_gt : (-3 / 4 : ℝ) < si96EndPtR true mag := by
        simp only [si96EndPtR, ↓reduceIte]
        have hltR : (mag : ℝ) < (mThreeQuarter96 : ℝ) := by exact_mod_cast hlt
        rw [lt_neg, div_lt_iff₀ hpS]; linarith
      set omr := pS96.sub mag
      have homr_pos : 0 < omr := by
        have hm_lt := m96_threeQuarter_lt
        change 0 < pS96 - mag; omega
      have homr_eq : (omr : ℝ) / pS = 1 - (mag : ℝ) / pS := by
        change ((pS96 - mag : Nat) : ℝ) / pS = _
        have hm_lt := m96_threeQuarter_lt
        have hle : mag ≤ pS96 := by omega
        rw [Nat.cast_sub hle, sub_div, pS96_eq, div_self hpS.ne']
      set nTerms : Nat := Bool.casesOn (mag.ble mQuarter96) (Bool.casesOn (mag.ble mHalf96) (190 : Nat) (80 : Nat)) (40 : Nat)
      set m := nTerms.succ
      set res := matanNegSeries96 mag m 0 pS96 pS96 0 0 0 0 0 0
      have hinv := matanNegSeries96_inv mag m 0 pS96 pS96 0 0 0 0 0 0
        (by rw [pow_zero, pS96_eq, div_self hpS.ne']) (by rw [pow_zero, pS96_eq, div_self hpS.ne'])
      dsimp only at hinv
      simp only [Nat.cast_zero, zero_div, zero_add] at hinv
      by_cases hmag0 : mag = 0
      · have hrr0 : (mag : ℝ) / pS = 0 := by simp [hmag0]
        have hm_pos : 0 < m := Nat.succ_pos _
        obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨nTerms, rfl⟩
        have hs0_0 : (∑ j ∈ Finset.range m, ((mag : ℝ) / pS) ^ j / (2 * (j : ℕ) + 1 : ℝ)) = 1 := by
          rw [hrr0, hm', Finset.sum_range_succ']; simp [zero_pow (Nat.succ_ne_zero _)]
        have hs1_0 : (∑ j ∈ Finset.range m, ((j : ℕ) + 1 : ℝ) * ((mag : ℝ) / pS) ^ j / (2 * (j : ℕ) + 3 : ℝ)) = 1 / 3 := by
          rw [hrr0, hm', Finset.sum_range_succ']; simp [zero_pow (Nat.succ_ne_zero _)]
        have hs2_0 : (∑ j ∈ Finset.range m, ((j : ℕ) + 2 : ℝ) * ((j : ℕ) + 1 : ℝ) * ((mag : ℝ) / pS) ^ j / (2 * (j : ℕ) + 5 : ℝ)) = 2 / 5 := by
          rw [hrr0, hm', Finset.sum_range_succ']; simp [zero_pow (Nat.succ_ne_zero _)]
        have hxr0 : si96EndPtR true mag = 0 := by simp [si96EndPtR, hmag0]
        dsimp only; rw [hxr0, lkB_matan_zero, matanD_zero, matanDD_zero]
        refine ⟨by norm_num, ?_, ?_, ?_⟩
        · rw [si96Mem_iff_pos]; have h1 := hinv.1; rw [hs0_0] at h1
          exact ⟨h1.1, by have := h1.2; rw [haddN, Nat.cast_add, add_div]; linarith [div_nonneg (Nat.cast_nonneg (ceilDivNat (ceilDivNat (res.2.2.2.shiftLeft 96) omr) ((Nat.mul 2 m).add 1))) hpS.le]⟩
        · rw [si96Mem_iff_neg]; have h1 := hinv.2.1; rw [hs1_0] at h1
          exact ⟨by have := h1.2; rw [haddN, Nat.cast_add, add_div]; linarith [div_nonneg (Nat.cast_nonneg (ceilDivNat ((ceilDivNat ((ceilDivNat (res.2.2.2.shiftLeft 96) omr).shiftLeft 96) omr).mul m.succ) ((Nat.mul 2 m).add 3))) hpS.le],
                 by linarith [h1.1]⟩
        · rw [si96Mem_iff_pos]; have h1 := hinv.2.2.1; rw [hs2_0] at h1
          exact ⟨h1.1, by have := h1.2; rw [haddN, Nat.cast_add, add_div]; linarith [div_nonneg (Nat.cast_nonneg (ceilDivNat (((ceilDivNat ((ceilDivNat ((ceilDivNat (res.2.2.2.shiftLeft 96) omr).shiftLeft 96) omr).shiftLeft 96) omr).mul (m.add 2)).mul m.succ) ((Nat.mul 2 m).add 5))) hpS.le]⟩
      · have hrr_pos : (0 : ℝ) < (mag : ℝ) / pS := div_pos (by exact_mod_cast (by omega : 0 < mag)) hpS
        have h1mr_pos : 0 < 1 - (mag : ℝ) / pS := by rw [← homr_eq]; exact div_pos (by exact_mod_cast homr_pos) hpS
        have hrr_lt1 : (mag : ℝ) / pS < 1 := by linarith
        have hser := matan_neg_series_bounds nTerms hrr_pos hrr_lt1
        dsimp only at hser
        have hphi : ((mag : ℝ) / pS) ^ m ≤ (res.2.2.2 : ℝ) / pS := by
          simpa [Nat.zero_add] using hinv.2.2.2
        have hshL : ∀ a : Nat, a.shiftLeft 96 = a * 2 ^ 96 := fun a => Nat.shiftLeft_eq a 96
        have hdiv_omr : ∀ (a : Nat) (v : ℝ), v ≤ (a : ℝ) / pS → v / (1 - (mag : ℝ) / pS) ≤ (ceilDivNat (a.shiftLeft 96) omr : ℝ) / pS := fun a v hva => by
          have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat (a.shiftLeft 96) omr homr_pos) hpS.le
          have hleft : (a : ℝ) / pS / (1 - (mag : ℝ) / pS) = ((a.shiftLeft 96 : Nat) : ℝ) / (omr : ℝ) / pS := by
            rw [hshL, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            have hp2 : (2 : ℝ) ^ 96 = (pS : ℝ) := by norm_num [pS]
            rw [hp2, ← homr_eq]; field_simp [hpS.ne', h1mr_pos.ne', (by positivity : (omr : ℝ) ≠ 0)]
          refine le_trans (div_le_div_of_nonneg_right hva h1mr_pos.le) (le_trans (le_of_eq hleft) hc)
        set tail1 := ceilDivNat (res.2.2.2.shiftLeft 96) omr
        set tail2 := ceilDivNat (tail1.shiftLeft 96) omr
        set tail3 := ceilDivNat (tail2.shiftLeft 96) omr
        have ht1 := hdiv_omr res.2.2.2 _ hphi
        have ht2 : ((mag : ℝ) / pS) ^ m / (1 - (mag : ℝ) / pS) ^ 2 ≤ (tail2 : ℝ) / pS := by rw [sq, ← div_div]; exact hdiv_omr tail1 _ ht1
        have ht3 : ((mag : ℝ) / pS) ^ m / (1 - (mag : ℝ) / pS) ^ 3 ≤ (tail3 : ℝ) / pS := by
          rw [show (1 - (mag : ℝ) / pS) ^ 3 = (1 - (mag : ℝ) / pS) ^ 2 * (1 - (mag : ℝ) / pS) by ring, ← div_div]; exact hdiv_omr tail2 _ ht2
        have hxr_eq : si96EndPtR true mag = -((mag : ℝ) / pS) := rfl
        dsimp only; rw [hxr_eq]
        have hm_eq : m = nTerms + 1 := rfl
        refine ⟨hxr_gt, ?_, ?_, ?_⟩
        · rw [si96Mem_iff_pos]
          have hd0 : 0 < (Nat.mul 2 m).add 1 := by rw [hmulN, haddN]; omega
          have htb : ((mag : ℝ) / pS) ^ (nTerms + 1) / ((1 - (mag : ℝ) / pS) * (2 * (nTerms + 1 : ℕ) + 1 : ℝ)) ≤
              (ceilDivNat tail1 ((Nat.mul 2 m).add 1) : ℝ) / pS := by
            have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat tail1 ((Nat.mul 2 m).add 1) hd0) hpS.le
            have hdenR : (((Nat.mul 2 m).add 1 : Nat) : ℝ) = 2 * (nTerms + 1 : ℕ) + 1 := by
              rw [hmulN, haddN, hm_eq]; push_cast; ring
            rw [div_div, hdenR, mul_comm (2 * (nTerms + 1 : ℕ) + 1 : ℝ) _, ← div_div] at hc
            rw [← div_div]; exact le_trans (div_le_div_of_nonneg_right ht1 (by positivity)) hc
          have h1 := hinv.1; have h2 := hser.1
          exact ⟨by linarith, by rw [haddN, Nat.cast_add, add_div]; linarith⟩
        · rw [si96Mem_iff_neg]
          have hd1 : 0 < (Nat.mul 2 m).add 3 := by rw [hmulN, haddN]; omega
          have htb : ((nTerms + 1 : ℕ) + 1 : ℝ) * ((mag : ℝ) / pS) ^ (nTerms + 1) / ((1 - (mag : ℝ) / pS) ^ 2 * (2 * (nTerms + 1 : ℕ) + 3 : ℝ)) ≤
              (ceilDivNat (tail2.mul m.succ) ((Nat.mul 2 m).add 3) : ℝ) / pS := by
            have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat (tail2.mul m.succ) ((Nat.mul 2 m).add 3) hd1) hpS.le
            have hdenR : (((Nat.mul 2 m).add 3 : Nat) : ℝ) = 2 * (nTerms + 1 : ℕ) + 3 := by
              rw [hmulN, haddN, hm_eq]; push_cast; ring
            have hmR : (m.succ : ℝ) = ((nTerms + 1 : ℕ) + 1 : ℝ) := by rw [hm_eq]; push_cast; ring
            have hc2 : ((nTerms + 1 : ℕ) + 1 : ℝ) * ((tail2 : ℝ) / pS) / (2 * (nTerms + 1 : ℕ) + 3 : ℝ) ≤
                (ceilDivNat (tail2.mul m.succ) ((Nat.mul 2 m).add 3) : ℝ) / pS := by
              refine le_trans (le_of_eq ?_) hc
              rw [hmulN, Nat.cast_mul, hmR, hdenR]; ring
            rw [mul_div_assoc, ← div_div, ← mul_div_assoc]
            exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 (by positivity)) (by positivity)) hc2
          have h1 := hinv.2.1; have h2 := hser.2.1
          exact ⟨by rw [haddN, Nat.cast_add, add_div]; linarith, by linarith⟩
        · rw [si96Mem_iff_pos]
          have hd2 : 0 < (Nat.mul 2 m).add 5 := by rw [hmulN, haddN]; omega
          have htb : ((nTerms + 1 : ℕ) + 2 : ℝ) * ((nTerms + 1 : ℕ) + 1 : ℝ) * ((mag : ℝ) / pS) ^ (nTerms + 1) / ((1 - (mag : ℝ) / pS) ^ 3 * (2 * (nTerms + 1 : ℕ) + 5 : ℝ)) ≤
              (ceilDivNat ((tail3.mul (m.add 2)).mul m.succ) ((Nat.mul 2 m).add 5) : ℝ) / pS := by
            have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat ((tail3.mul (m.add 2)).mul m.succ) ((Nat.mul 2 m).add 5) hd2) hpS.le
            have hdenR : (((Nat.mul 2 m).add 5 : Nat) : ℝ) = 2 * (nTerms + 1 : ℕ) + 5 := by
              rw [hmulN, haddN, hm_eq]; push_cast; ring
            have hc2 : ((nTerms + 1 : ℕ) + 2 : ℝ) * ((nTerms + 1 : ℕ) + 1 : ℝ) * ((tail3 : ℝ) / pS) / (2 * (nTerms + 1 : ℕ) + 5 : ℝ) ≤
                (ceilDivNat ((tail3.mul (m.add 2)).mul m.succ) ((Nat.mul 2 m).add 5) : ℝ) / pS := by
              refine le_trans (le_of_eq ?_) hc
              rw [hmulN, hmulN, Nat.cast_mul, Nat.cast_mul, hdenR,
                  show ((m.add 2 : Nat) : ℝ) = (nTerms + 1 : ℕ) + 2 by rw [haddN, hm_eq]; push_cast; ring,
                  show (m.succ : ℝ) = (nTerms + 1 : ℕ) + 1 by rw [hm_eq]; push_cast; ring]; ring
            rw [mul_div_assoc, ← div_div, ← mul_div_assoc]
            exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht3 (by positivity)) (by positivity)) hc2
          have h1 := hinv.2.2.1; have h2 := hser.2.2
          exact ⟨by linarith, by rw [haddN, Nat.cast_add, add_div]; linarith⟩
    · have hlowF : mag.succ.ble mThreeQuarter96 = false := Bool.eq_false_iff.mpr hlow
      rw [hlowF] at h; cases h
  | false =>
    unfold sMatanPt96 at h; dsimp only at h
    have hxr_eq : si96EndPtR false mag = (mag : ℝ) / pS := rfl
    have hxr_gt : (-3 / 4 : ℝ) < (mag : ℝ) / pS := lt_of_lt_of_le (by norm_num) (div_nonneg (Nat.cast_nonneg _) hpS.le)
    by_cases hmag0 : mag.beq 0 = true
    · simp only [hmag0, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hm0 : mag = 0 := by simpa using hmag0
      subst hm0
      rw [hxr_eq]; simp only [Nat.cast_zero, zero_div, lkB_matan_zero, matanD_zero, matanDD_zero]
      refine ⟨by norm_num, ?_, ?_, ?_⟩
      · rw [si96Mem_iff_pos, pS96_eq, div_self hpS.ne']; exact ⟨le_rfl, le_rfl⟩
      · rw [si96Mem_iff_neg, pS96_eq]
        have hd : (pS : ℝ) / 3 / pS = 1 / 3 := by field_simp [hpS.ne']
        exact ⟨by linarith [div_le_div_of_nonneg_right (div_le_ceilDivNat pS 3 (by decide)) hpS.le],
               by linarith [div_le_div_of_nonneg_right (natDiv_le_div pS 3 (by decide)) hpS.le]⟩
      · rw [si96Mem_iff_pos, pS96_eq]
        have h25 : ((Nat.mul 2 pS : Nat) : ℝ) / 5 / pS = 2 / 5 := by rw [hmulN]; push_cast; field_simp [hpS.ne']
        exact ⟨by linarith [div_le_div_of_nonneg_right (natDiv_le_div (Nat.mul 2 pS) 5 (by decide)) hpS.le],
               by linarith [div_le_div_of_nonneg_right (div_le_ceilDivNat (Nat.mul 2 pS) 5 (by decide)) hpS.le]⟩
    · have hmag0F : mag.beq 0 = false := Bool.eq_false_iff.mpr hmag0
      have hmag_pos : 0 < mag := by
        have hne : mag ≠ 0 := fun hc => hmag0 (by simp [hc])
        omega
      simp only [hmag0F] at h
      have hxr_pos : (0 : ℝ) < (mag : ℝ) / pS := div_pos (by exact_mod_cast hmag_pos) hpS
      by_cases hq : mag.ble mQuarter96 = true
      · simp only [hq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        set res := matanPosSeries96 mag 41 0 true pS96 pS96 0 0 0 0 0 0 0 0 0 0 0 0
        have hinv := matanPosSeries96_inv mag 41 0 true pS96 pS96 0 0 0 0 0 0 0 0 0 0 0 0
          (by simp) (by rw [pow_zero, pS96_eq, div_self hpS.ne']) (by rw [pow_zero, pS96_eq, div_self hpS.ne'])
        dsimp only at hinv; simp only [Nat.cast_zero, zero_div, zero_add] at hinv
        have hser := matan_pos_series_bounds (N := 40) (by decide) hxr_pos
        dsimp only at hser
        have hphi : ((mag : ℝ) / pS) ^ 41 ≤ (res.2.2.2 : ℝ) / pS := hinv.2.2.2.2.2.2
        rw [hxr_eq]
        refine ⟨hxr_gt, ?_, ?_, ?_⟩
        · set se0 := ∑ j ∈ Finset.range 41, if j % 2 = 0 then ((mag : ℝ) / pS) ^ j / (2 * (j : ℕ) + 1 : ℝ) else 0
          set so0 := ∑ j ∈ Finset.range 41, if j % 2 = 1 then ((mag : ℝ) / pS) ^ j / (2 * (j : ℕ) + 1 : ℝ) else 0
          have hS0 : (∑ k ∈ Finset.range (40 + 1), (-1 : ℝ) ^ k * ((mag : ℝ) / pS) ^ k / (2 * (k : ℕ) + 1 : ℝ)) = se0 - so0 := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
            rcases Nat.mod_two_eq_zero_or_one j with hj | hj
            · have hj1 : j % 2 ≠ 1 := by omega
              rw [ite_eq_left hj, ite_eq_right hj1, sub_zero, show j = 2 * (j / 2) by omega, pow_mul]; norm_num
            · have hj0 : j % 2 ≠ 0 := by omega
              rw [ite_eq_right hj0, ite_eq_left hj, zero_sub, show j = 2 * (j / 2) + 1 by omega, pow_succ, pow_mul]; norm_num; ring
          have ht0 : ((mag : ℝ) / pS) ^ 41 / 83 ≤ (ceilDivNat res.2.2.2 83 : ℝ) / pS := by
            have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat res.2.2.2 83 (by decide)) hpS.le
            have hc2 : (res.2.2.2 : ℝ) / pS / 83 ≤ (ceilDivNat res.2.2.2 83 : ℝ) / pS := by
              refine le_trans (le_of_eq ?_) hc; push_cast; ring
            exact le_trans (div_le_div_of_nonneg_right hphi (by positivity)) hc2
          have h0b := hser.1; norm_num at h0b; rw [hS0] at h0b
          rw [show matan ((mag : ℝ) / pS) = se0 - (se0 - matan ((mag : ℝ) / pS)) by ring]
          exact si96Mem_subBand ⟨hinv.1.1, hinv.1.2⟩
            ⟨by linarith [hinv.2.1.1, h0b.2], by rw [haddN, Nat.cast_add, add_div]; linarith [hinv.2.1.2, h0b.1]⟩
        · set se1 := ∑ j ∈ Finset.range 41, if j % 2 = 1 then ((j : ℕ) + 1 : ℝ) * ((mag : ℝ) / pS) ^ j / (2 * (j : ℕ) + 3 : ℝ) else 0
          set so1 := ∑ j ∈ Finset.range 41, if j % 2 = 0 then ((j : ℕ) + 1 : ℝ) * ((mag : ℝ) / pS) ^ j / (2 * (j : ℕ) + 3 : ℝ) else 0
          have hS1 : (∑ k ∈ Finset.range (40 + 1), (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * ((mag : ℝ) / pS) ^ k / (2 * (k : ℕ) + 3 : ℝ)) = se1 - so1 := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
            rcases Nat.mod_two_eq_zero_or_one j with hj | hj
            · have hj1 : j % 2 ≠ 1 := by omega
              rw [ite_eq_right hj1, ite_eq_left hj, zero_sub, show j = 2 * (j / 2) by omega, pow_succ, pow_mul]; norm_num; ring
            · have hj0 : j % 2 ≠ 0 := by omega
              rw [ite_eq_left hj, ite_eq_right hj0, sub_zero, show j = 2 * (j / 2) + 1 by omega, show 2 * (j / 2) + 1 + 1 = 2 * (j / 2 + 1) by omega, pow_mul]; norm_num
          have ht1 : (42 : ℝ) * ((mag : ℝ) / pS) ^ 41 / 85 ≤ (ceilDivNat (res.2.2.2.mul 42) 85 : ℝ) / pS := by
            have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat (res.2.2.2.mul 42) 85 (by decide)) hpS.le
            have hc2 : (42 : ℝ) * (((res.2.2.2 : ℝ) / pS) / 85) ≤ (ceilDivNat (res.2.2.2.mul 42) 85 : ℝ) / pS := by
              refine le_trans (le_of_eq ?_) hc; rw [hmulN, Nat.cast_mul]; push_cast; ring
            rw [mul_div_assoc]
            exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hphi (by positivity)) (by norm_num)) hc2
          have h1b := hser.2.1; norm_num at h1b; rw [hS1] at h1b
          rw [show matanD ((mag : ℝ) / pS) = (matanD ((mag : ℝ) / pS) + so1) - so1 by ring]
          exact si96Mem_subBand
            ⟨by linarith [hinv.2.2.1.1, h1b.1], by rw [haddN, Nat.cast_add, add_div]; linarith [hinv.2.2.1.2, h1b.2]⟩
            ⟨hinv.2.2.2.1.1, hinv.2.2.2.1.2⟩
        · set se2 := ∑ j ∈ Finset.range 41, if j % 2 = 0 then ((j : ℕ) + 2 : ℝ) * ((j : ℕ) + 1 : ℝ) * ((mag : ℝ) / pS) ^ j / (2 * (j : ℕ) + 5 : ℝ) else 0
          set so2 := ∑ j ∈ Finset.range 41, if j % 2 = 1 then ((j : ℕ) + 2 : ℝ) * ((j : ℕ) + 1 : ℝ) * ((mag : ℝ) / pS) ^ j / (2 * (j : ℕ) + 5 : ℝ) else 0
          have hS2 : (∑ k ∈ Finset.range (40 + 1), (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((mag : ℝ) / pS) ^ k / (2 * (k : ℕ) + 5 : ℝ)) = se2 - so2 := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
            rcases Nat.mod_two_eq_zero_or_one j with hj | hj
            · have hj1 : j % 2 ≠ 1 := by omega
              rw [ite_eq_left hj, ite_eq_right hj1, sub_zero, show j = 2 * (j / 2) by omega, pow_mul]; norm_num
            · have hj0 : j % 2 ≠ 0 := by omega
              rw [ite_eq_right hj0, ite_eq_left hj, zero_sub, show j = 2 * (j / 2) + 1 by omega, pow_succ, pow_mul]; norm_num; ring
          have ht2 : (43 : ℝ) * 42 * ((mag : ℝ) / pS) ^ 41 / 87 ≤ (ceilDivNat (res.2.2.2.mul 1806) 87 : ℝ) / pS := by
            have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat (res.2.2.2.mul 1806) 87 (by decide)) hpS.le
            have hc2 : (1806 : ℝ) * (((res.2.2.2 : ℝ) / pS) / 87) ≤ (ceilDivNat (res.2.2.2.mul 1806) 87 : ℝ) / pS := by
              refine le_trans (le_of_eq ?_) hc; rw [hmulN, Nat.cast_mul]; push_cast; ring
            rw [show (43 : ℝ) * 42 * ((mag : ℝ) / pS) ^ 41 / 87 = (1806 : ℝ) * (((mag : ℝ) / pS) ^ 41 / 87) by ring]
            exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hphi (by positivity)) (by norm_num)) hc2
          have h2b := hser.2.2; norm_num at h2b; rw [hS2] at h2b
          rw [show matanDD ((mag : ℝ) / pS) = se2 - (se2 - matanDD ((mag : ℝ) / pS)) by ring]
          exact si96Mem_subBand ⟨hinv.2.2.2.2.1.1, hinv.2.2.2.2.1.2⟩
            ⟨by linarith [hinv.2.2.2.2.2.1.1, h2b.2], by rw [haddN, Nat.cast_add, add_div]; linarith [hinv.2.2.2.2.2.1.2, h2b.1]⟩
      · have hqF : mag.ble mQuarter96 = false := Bool.eq_false_iff.mpr hq
        rw [hqF] at h
        change Option.bind (pSqrtNat96 mag) _ = some (F, Fp, Fpp) at h
        cases hsq : pSqrtNat96 mag with
        | none => rw [hsq] at h; have hnone : none = some (F, Fp, Fpp) := h; cases hnone
        | some sp =>
        rcases sp with ⟨slo, shi⟩; rw [hsq, Option.bind_some] at h
        cases hh4 : halfAngle4_96 slo shi with
        | none => rw [hh4] at h; have hnone : none = some (F, Fp, Fpp) := h; cases hnone
        | some up =>
        rcases up with ⟨ulo, uhi⟩; rw [hh4, Option.bind_some] at h
        obtain ⟨_, hslo_pos, hslo_le2, hle_shi2⟩ := pSqrtNat96_sound hsq
        set xr : ℝ := (mag : ℝ) / pS
        have hs_pos : 0 < Real.sqrt xr := Real.sqrt_pos.mpr hxr_pos
        have hslo_le : (slo : ℝ) / pS ≤ Real.sqrt xr := Real.le_sqrt_of_sq_le hslo_le2
        have hle_shi : Real.sqrt xr ≤ (shi : ℝ) / pS := Real.sqrt_le_iff.mpr ⟨div_nonneg (Nat.cast_nonneg _) hpS.le, hle_shi2⟩
        obtain ⟨hulo_pos, hat_lo, hat_hi⟩ := halfAngle4_96_sound hh4 hslo_le hle_shi hs_pos
        have hfst : ∀ a b : Nat, (a, b).1 = a := fun _ _ => rfl
        have hsnd : ∀ a b : Nat, (a, b).2 = b := fun _ _ => rfl
        rw [hfst, hsnd] at h
        rw [hxr_eq]
        exact sMatanPt96Large_sound h hmag_pos hslo_pos hslo_le hle_shi hulo_pos hat_lo hat_hi

private theorem sMatanInterval96_sound {V F Fp Fpp : SI96}
    (h : sMatanInterval96 V = some (F, Fp, Fpp)) :
    ∀ t : ℝ, si96Mem V t →
      (-3 / 4 : ℝ) < t ∧ si96Mem F (matan t) ∧ si96Mem Fp (matanD t) ∧ si96Mem Fpp (matanDD t) := by
  unfold sMatanInterval96 at h
  cases hlo_ep : V.loEndPt with | mk nl ml =>
  cases hhi_ep : V.hiEndPt with | mk nh mh =>
  rw [hlo_ep, hhi_ep] at h; dsimp only at h
  cases ha : sMatanPt96 nl ml with | none => rw [ha] at h; cases h | some pa =>
  rcases pa with ⟨fa, fpa, fppa⟩; simp only [ha] at h
  cases hb : sMatanPt96 nh mh with | none => rw [hb] at h; cases h | some pb =>
  rcases pb with ⟨fb, fpb, fppb⟩; simp only [hb] at h
  injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
  obtain ⟨ha_gt, hfa, hfpa, hfppa⟩ := sMatanPt96_sound ha
  obtain ⟨_, hfb, hfpb, hfppb⟩ := sMatanPt96_sound hb
  intro t ht
  obtain ⟨hlo_t, ht_hi⟩ := si96Mem_endPtBounds ht
  rw [hlo_ep] at hlo_t
  rw [hhi_ep] at ht_hi
  have hm1_a : (-1 : ℝ) < si96EndPtR nl ml := by linarith
  have hm1_t : (-1 : ℝ) < t := by linarith
  have hm1_b : (-1 : ℝ) < si96EndPtR nh mh := by linarith
  exact ⟨by linarith,
    si96Mem_hull hfb hfa (nb12w_matan_strictAntiOn.antitoneOn hm1_t hm1_b ht_hi) (nb12w_matan_strictAntiOn.antitoneOn hm1_a hm1_t hlo_t),
    si96Mem_hull hfpa hfpb (lkB_matanD_monotoneOn hm1_a hm1_t hlo_t) (lkB_matanD_monotoneOn hm1_t hm1_b ht_hi),
    si96Mem_hull hfppb hfppa (lkB_matanDD_antitoneOn hm1_t hm1_b ht_hi) (lkB_matanDD_antitoneOn hm1_a hm1_t hlo_t)⟩

theorem sMatanJet96_sound {sb : SBox96} {c wR : Fin 6 → ℝ}
    (hsb : ∀ k : Fin 6, wR k ≤ (sbRad sb k : ℝ) / pS)
    {A R : SJet96} {fa : (Fin 6 → ℝ) → ℝ} (hA : JetEncl96 c wR fa A.toPJet)
    (hR : sMatanJet96 sb A = some R) :
    Nonempty (JetEncl96 c wR (fun x => matan (fa x)) R.toPJet) := by
  unfold sMatanJet96 at hR
  cases h1 : sMatanInterval96 (sjetVal96 A) with | none => rw [h1] at hR; cases hR | some p1 =>
  rcases p1 with ⟨Fv, Fpv, Fppv⟩; simp only [h1] at hR
  cases h2 : sMatanInterval96 (sVB96 sb A) with | none => rw [h2] at hR; cases hR | some p2 =>
  rcases p2 with ⟨Fb, Fpb, Fppb⟩; simp only [h2] at hR
  injection hR with hReq; subst hReq
  have hAc : si96Mem (sjetVal96 A) (fa c) := by
    change pqiMem (sjetVal96 A).toPQI (fa c); rw [← toPJet_v]; exact hA.hval
  obtain ⟨_, hFv, hFpv, _⟩ := sMatanInterval96_sound h1 (fa c) hAc
  have hvb : ∀ x, InBox c wR x →
      (-3 / 4 : ℝ) < fa x ∧ si96Mem Fpb (matanD (fa x)) ∧ si96Mem Fppb (matanDD (fa x)) := fun x hx => by
    obtain ⟨hgt, _, hpb, hppb⟩ := sMatanInterval96_sound h2 (fa x) (sVB96_mem hsb hA hx)
    exact ⟨hgt, hpb, hppb⟩
  exact ⟨sUnaryJet96_encl hsb hA matan matanD matanDD Fv Fpv Fpb Fppb
    (fun x hx => matan_hasDerivAt (by linarith [(hvb x hx).1]))
    (fun x hx => matanD_hasDerivAt (by linarith [(hvb x hx).1]))
    hFv hFpv (fun x hx => (hvb x hx).2.1) (fun x hx => (hvb x hx).2.2)⟩

end Kepler.Nli.Tier1Diet.W64b5b
