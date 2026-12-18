/-
Kepler.Nli.Engines.OxCompact.SymK2KernelSI96Sound — Real-Arithmetic Soundness for `SI96`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.OxCompact.SymK2Kernel
public import Kepler.Nli.Engines.OxCompact.PJet96Sound

@[expose] public section

namespace Kepler.Nli.Engines.OxCompact.SymK2K

open OxI
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.OxCompact.PJet96

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 2500000

theorem pS96_eq : pS96 = pS := rfl
theorem pS96_pos_R : (0 : ℝ) < (pS : ℝ) := by norm_num [pS]
theorem pMask96_eq : pMask96 = pS - 1 := rfl
theorem pS96Sq_eq : pS96Sq = pS * pS := rfl

def si96Mem (I : SI96) (v : ℝ) : Prop :=
  pqiMem I.toPQI v

theorem si96Mem_zero : si96Mem .zero 0 := by
  unfold si96Mem SI96.toPQI pqiMem; simp [OxI.pS]

theorem si96Mem_iff_pos {l h : Nat} {v : ℝ} :
    si96Mem (.pos l h) v ↔ (l : ℝ) / pS ≤ v ∧ v ≤ (h : ℝ) / pS := by
  unfold si96Mem SI96.toPQI pqiMem; simp

theorem si96Mem_iff_neg {l h : Nat} {v : ℝ} :
    si96Mem (.neg l h) v ↔ -((h : ℝ) / pS) ≤ v ∧ v ≤ -((l : ℝ) / pS) := by
  unfold si96Mem SI96.toPQI pqiMem; simp [neg_div]

theorem si96Mem_iff_mix {l h : Nat} {v : ℝ} :
    si96Mem (.mix l h) v ↔ -((l : ℝ) / pS) ≤ v ∧ v ≤ (h : ℝ) / pS := by
  unfold si96Mem SI96.toPQI pqiMem; simp [neg_div]

theorem floor96_le (a : Nat) : (floor96 a : ℝ) ≤ (a : ℝ) / pS := by
  have hpS := pS96_pos_R
  have h1 : floor96 a * pS ≤ a := by
    unfold floor96; change (a >>> 96) * pS ≤ a; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self a (2 ^ 96)
  have h1R : (floor96 a : ℝ) * pS ≤ a := by exact_mod_cast h1
  exact (le_div_iff₀ hpS).mpr h1R

theorem div_le_ceil96 (a : Nat) : (a : ℝ) / pS ≤ (ceil96 a : ℝ) := by
  have hpS := pS96_pos_R
  have hps_pos : 0 < pS := by decide
  have h1 : a ≤ ceil96 a * pS := by
    unfold ceil96 pMask96 pS96
    change a ≤ ((a + (pS - 1)) >>> 96) * pS
    rw [Nat.shiftRight_eq_div_pow, show (2 ^ 96 : Nat) = pS from rfl]
    have hdm := Nat.div_add_mod (a + (pS - 1)) pS
    have hmod := Nat.mod_lt (a + (pS - 1)) hps_pos
    rw [Nat.mul_comm] at hdm; omega
  have h1R : (a : ℝ) ≤ (ceil96 a : ℝ) * pS := by exact_mod_cast h1
  exact (div_le_iff₀ hpS).mpr h1R

theorem natDiv_le_div (a d : Nat) (hd : 0 < d) : ((Nat.div a d : Nat) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : Nat.div a d * d ≤ a := Nat.div_mul_le_self a d
  have h1R : (Nat.div a d : ℝ) * d ≤ a := by exact_mod_cast h1
  exact (le_div_iff₀ hdR).mpr h1R

theorem div_le_ceilDivNat (a d : Nat) (hd : 0 < d) : (a : ℝ) / (d : ℝ) ≤ (ceilDivNat a d : ℝ) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : a ≤ ceilDivNat a d * d := by
    unfold ceilDivNat
    have hdm := Nat.div_add_mod (a + (d - 1)) d
    have hmod := Nat.mod_lt (a + (d - 1)) hd
    change a ≤ ((a + (d - 1)) / d) * d
    rw [Nat.mul_comm] at hdm; omega
  have h1R : (a : ℝ) ≤ (ceilDivNat a d : ℝ) * d := by exact_mod_cast h1
  exact (div_le_iff₀ hdR).mpr h1R

theorem si96Mem_negate {I : SI96} {v : ℝ} (h : si96Mem I v) : si96Mem I.negate (-v) := by
  cases I with
  | zero =>
    have hv : v = 0 := by unfold si96Mem SI96.toPQI pqiMem at h; simp at h; linarith
    rw [hv, neg_zero]; exact si96Mem_zero
  | pos l h' => rw [si96Mem_iff_pos] at h; rw [SI96.negate, si96Mem_iff_neg]; exact ⟨by linarith, by linarith⟩
  | neg l h' => rw [si96Mem_iff_neg] at h; rw [SI96.negate, si96Mem_iff_pos]; exact ⟨by linarith, by linarith⟩
  | mix l h' => rw [si96Mem_iff_mix] at h; rw [SI96.negate, si96Mem_iff_mix]; exact ⟨by linarith, by linarith⟩

theorem si96Mem_add {I J : SI96} {a b : ℝ} (ha : si96Mem I a) (hb : si96Mem J b) :
    si96Mem (I.add J) (a + b) := by
  have hpS := pS96_pos_R
  have hadd : ∀ u v : Nat, u.add v = u + v := fun _ _ => rfl
  have hsub : ∀ u v : Nat, u.sub v = u - v := fun _ _ => rfl
  have div_le_nat : ∀ u v : Nat, (u : ℝ) / pS ≤ (v : ℝ) / pS → u ≤ v := fun u v huv => by
    have h' := mul_le_mul_of_nonneg_right huv hpS.le
    rw [div_mul_cancel₀ _ hpS.ne', div_mul_cancel₀ _ hpS.ne'] at h'
    exact_mod_cast h'
  cases I with
  | zero =>
    have ha0 : a = 0 := by unfold si96Mem SI96.toPQI pqiMem at ha; simp at ha; linarith
    simpa [SI96.add, ha0] using hb
  | pos l1 h1 =>
    rw [si96Mem_iff_pos] at ha
    cases J with
    | zero =>
      have hb0 : b = 0 := by unfold si96Mem SI96.toPQI pqiMem at hb; simp at hb; linarith
      simpa [SI96.add, hb0, si96Mem_iff_pos] using ha
    | pos l2 h2 =>
      rw [si96Mem_iff_pos] at hb; rw [SI96.add, si96Mem_iff_pos]; simp only [hadd]; push_cast
      rw [add_div, add_div]; exact ⟨by linarith, by linarith⟩
    | neg l2 h2 =>
      rw [si96Mem_iff_neg] at hb; dsimp only [SI96.add]
      cases hc1 : Nat.ble h2 l1
      · have hlt1 : l1 ≤ h2 := (Nat.lt_of_not_le (fun hc => by have := Nat.ble_eq.mpr hc; rw [this] at hc1; cases hc1)).le
        cases hc2 : Nat.ble h1 l2
        · have hlt2 : l2 ≤ h1 := (Nat.lt_of_not_le (fun hc => by have := Nat.ble_eq.mpr hc; rw [this] at hc2; cases hc2)).le
          rw [si96Mem_iff_mix]; simp only [hsub]; rw [Nat.cast_sub hlt1, Nat.cast_sub hlt2, sub_div, sub_div]
          exact ⟨by linarith, by linarith⟩
        · have hle2 : h1 ≤ l2 := Nat.ble_eq.mp hc2
          rw [si96Mem_iff_neg]; simp only [hsub]; rw [Nat.cast_sub hle2, Nat.cast_sub hlt1, sub_div, sub_div]
          exact ⟨by linarith, by linarith⟩
      · have hle1 : h2 ≤ l1 := Nat.ble_eq.mp hc1
        have hlt2 : l2 ≤ h1 := by
          have ha_ord : l1 ≤ h1 := div_le_nat l1 h1 (le_trans ha.1 ha.2)
          have hb_ord : l2 ≤ h2 := div_le_nat l2 h2 (by linarith [hb.1, hb.2])
          omega
        rw [si96Mem_iff_pos]; simp only [hsub]; rw [Nat.cast_sub hle1, Nat.cast_sub hlt2, sub_div, sub_div]
        exact ⟨by linarith, by linarith⟩
    | mix l2 h2 =>
      rw [si96Mem_iff_mix] at hb; dsimp only [SI96.add]
      cases hc1 : Nat.ble l2 l1
      · have hlt : l1 ≤ l2 := (Nat.lt_of_not_le (fun hc => by have := Nat.ble_eq.mpr hc; rw [this] at hc1; cases hc1)).le
        rw [si96Mem_iff_mix]; simp only [hsub, hadd]; rw [Nat.cast_sub hlt, Nat.cast_add, sub_div, add_div]
        exact ⟨by linarith, by linarith⟩
      · have hle : l2 ≤ l1 := Nat.ble_eq.mp hc1
        rw [si96Mem_iff_pos]; simp only [hsub, hadd]; rw [Nat.cast_sub hle, Nat.cast_add, sub_div, add_div]
        exact ⟨by linarith, by linarith⟩
  | neg l1 h1 =>
    rw [si96Mem_iff_neg] at ha
    cases J with
    | zero =>
      have hb0 : b = 0 := by unfold si96Mem SI96.toPQI pqiMem at hb; simp at hb; linarith
      simpa [SI96.add, hb0, si96Mem_iff_neg] using ha
    | neg l2 h2 =>
      rw [si96Mem_iff_neg] at hb; rw [SI96.add, si96Mem_iff_neg]; simp only [hadd]; push_cast
      rw [add_div, add_div]; exact ⟨by linarith, by linarith⟩
    | pos l2 h2 =>
      rw [si96Mem_iff_pos] at hb; dsimp only [SI96.add]
      cases hc1 : Nat.ble h1 l2
      · have hlt1 : l2 ≤ h1 := (Nat.lt_of_not_le (fun hc => by have := Nat.ble_eq.mpr hc; rw [this] at hc1; cases hc1)).le
        cases hc2 : Nat.ble h2 l1
        · have hlt2 : l1 ≤ h2 := (Nat.lt_of_not_le (fun hc => by have := Nat.ble_eq.mpr hc; rw [this] at hc2; cases hc2)).le
          rw [si96Mem_iff_mix]; simp only [hsub]; rw [Nat.cast_sub hlt1, Nat.cast_sub hlt2, sub_div, sub_div]
          exact ⟨by linarith, by linarith⟩
        · have hle2 : h2 ≤ l1 := Nat.ble_eq.mp hc2
          rw [si96Mem_iff_neg]; simp only [hsub]; rw [Nat.cast_sub hle2, Nat.cast_sub hlt1, sub_div, sub_div]
          exact ⟨by linarith, by linarith⟩
      · have hle1 : h1 ≤ l2 := Nat.ble_eq.mp hc1
        have hlt2 : l1 ≤ h2 := by
          have ha_ord : l1 ≤ h1 := div_le_nat l1 h1 (by linarith [ha.1, ha.2])
          have hb_ord : l2 ≤ h2 := div_le_nat l2 h2 (le_trans hb.1 hb.2)
          omega
        rw [si96Mem_iff_pos]; simp only [hsub]; rw [Nat.cast_sub hle1, Nat.cast_sub hlt2, sub_div, sub_div]
        exact ⟨by linarith, by linarith⟩
    | mix l2 h2 =>
      rw [si96Mem_iff_mix] at hb; dsimp only [SI96.add]
      cases hc1 : Nat.ble h2 l1
      · have hlt : l1 ≤ h2 := (Nat.lt_of_not_le (fun hc => by have := Nat.ble_eq.mpr hc; rw [this] at hc1; cases hc1)).le
        rw [si96Mem_iff_mix]; simp only [hsub, hadd]; rw [Nat.cast_add, Nat.cast_sub hlt, add_div, sub_div]
        exact ⟨by linarith, by linarith⟩
      · have hle : h2 ≤ l1 := Nat.ble_eq.mp hc1
        rw [si96Mem_iff_neg]; simp only [hsub, hadd]; rw [Nat.cast_sub hle, Nat.cast_add, sub_div, add_div]
        exact ⟨by linarith, by linarith⟩
  | mix l1 h1 =>
    rw [si96Mem_iff_mix] at ha
    cases J with
    | zero =>
      have hb0 : b = 0 := by unfold si96Mem SI96.toPQI pqiMem at hb; simp at hb; linarith
      simpa [SI96.add, hb0, si96Mem_iff_mix] using ha
    | pos l2 h2 =>
      rw [si96Mem_iff_pos] at hb; dsimp only [SI96.add]
      cases hc1 : Nat.ble l1 l2
      · have hlt : l2 ≤ l1 := (Nat.lt_of_not_le (fun hc => by have := Nat.ble_eq.mpr hc; rw [this] at hc1; cases hc1)).le
        rw [si96Mem_iff_mix]; simp only [hsub, hadd]; rw [Nat.cast_sub hlt, Nat.cast_add, sub_div, add_div]
        exact ⟨by linarith, by linarith⟩
      · have hle : l1 ≤ l2 := Nat.ble_eq.mp hc1
        rw [si96Mem_iff_pos]; simp only [hsub, hadd]; rw [Nat.cast_sub hle, Nat.cast_add, sub_div, add_div]
        exact ⟨by linarith, by linarith⟩
    | neg l2 h2 =>
      rw [si96Mem_iff_neg] at hb; dsimp only [SI96.add]
      cases hc1 : Nat.ble h1 l2
      · have hlt : l2 ≤ h1 := (Nat.lt_of_not_le (fun hc => by have := Nat.ble_eq.mpr hc; rw [this] at hc1; cases hc1)).le
        rw [si96Mem_iff_mix]; simp only [hsub, hadd]; rw [Nat.cast_add, Nat.cast_sub hlt, add_div, sub_div]
        exact ⟨by linarith, by linarith⟩
      · have hle : h1 ≤ l2 := Nat.ble_eq.mp hc1
        rw [si96Mem_iff_neg]; simp only [hsub, hadd]; rw [Nat.cast_sub hle, Nat.cast_add, sub_div, add_div]
        exact ⟨by linarith, by linarith⟩
    | mix l2 h2 =>
      rw [si96Mem_iff_mix] at hb; rw [SI96.add, si96Mem_iff_mix]; simp only [hadd]; push_cast
      rw [add_div, add_div]; exact ⟨by linarith, by linarith⟩

theorem si96Mem_sub {I J : SI96} {a b : ℝ} (ha : si96Mem I a) (hb : si96Mem J b) :
    si96Mem (I.sub J) (a - b) := by
  rw [sub_eq_add_neg]; exact si96Mem_add ha (si96Mem_negate hb)

theorem floor96_mul_le {a b : Nat} {x y : ℝ}
    (hx : (a : ℝ) / pS ≤ x) (hy : (b : ℝ) / pS ≤ y) :
    (floor96 (Nat.mul a b) : ℝ) / pS ≤ x * y := by
  have hpS := pS96_pos_R
  have h1 : (floor96 (a * b) : ℝ) / pS ≤ ((a * b : Nat) : ℝ) / (pS * pS) := by
    have hfl := div_le_div_of_nonneg_right (floor96_le (a * b)) hpS.le
    rwa [div_div] at hfl
  have h2 : ((a * b : Nat) : ℝ) / (pS * pS) = ((a : ℝ) / pS) * ((b : ℝ) / pS) := by
    push_cast; ring
  have h3 : ((a : ℝ) / pS) * ((b : ℝ) / pS) ≤ x * y :=
    mul_le_mul hx hy (by positivity) (le_trans (by positivity) hx)
  exact le_trans h1 (by rw [h2]; exact h3)

theorem le_ceil96_mul {a b : Nat} {x y : ℝ} (_hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / pS) (hy : y ≤ (b : ℝ) / pS) :
    x * y ≤ (ceil96 (Nat.mul a b) : ℝ) / pS := by
  have hpS := pS96_pos_R
  have h1 : ((a * b : Nat) : ℝ) / (pS * pS) ≤ (ceil96 (a * b) : ℝ) / pS := by
    have hce := div_le_div_of_nonneg_right (div_le_ceil96 (a * b)) hpS.le
    rwa [div_div] at hce
  have h2 : ((a * b : Nat) : ℝ) / (pS * pS) = ((a : ℝ) / pS) * ((b : ℝ) / pS) := by
    push_cast; ring
  have h3 : x * y ≤ ((a : ℝ) / pS) * ((b : ℝ) / pS) :=
    mul_le_mul hx hy hy0 (by positivity)
  exact le_trans h3 (by rw [← h2]; exact h1)

theorem maxNat_eq (a b : Nat) : maxNat a b = max a b := by
  unfold maxNat
  cases h : Nat.ble a b
  · have hlt : b ≤ a := (Nat.lt_of_not_le (fun hc => by have := Nat.ble_eq.mpr hc; rw [this] at h; cases h)).le
    exact (max_eq_left hlt).symm
  · exact (max_eq_right (Nat.ble_eq.mp h)).symm

theorem minNat_eq (a b : Nat) : minNat a b = min a b := by
  unfold minNat
  cases h : Nat.ble a b
  · have hlt : b ≤ a := (Nat.lt_of_not_le (fun hc => by have := Nat.ble_eq.mpr hc; rw [this] at h; cases h)).le
    exact (min_eq_right hlt).symm
  · exact (min_eq_left (Nat.ble_eq.mp h)).symm

theorem si96Mem_mul {I J : SI96} {a b : ℝ} (ha : si96Mem I a) (hb : si96Mem J b) :
    si96Mem (I.mul J) (a * b) := by
  have hpS := pS96_pos_R
  have hpos : ∀ n : Nat, (0 : ℝ) ≤ (n : ℝ) / pS := fun n => by positivity
  have hmul : ∀ u v : Nat, u.mul v = u * v := fun _ _ => rfl
  cases I with
  | zero =>
    have ha0 : a = 0 := by unfold si96Mem SI96.toPQI pqiMem at ha; simp at ha; linarith
    simp [SI96.mul, ha0, si96Mem_zero]
  | pos l1 h1 =>
    rw [si96Mem_iff_pos] at ha
    have ha0 : 0 ≤ a := le_trans (by positivity) ha.1
    cases J with
    | zero =>
      have hb0 : b = 0 := by unfold si96Mem SI96.toPQI pqiMem at hb; simp at hb; linarith
      simp [SI96.mul, hb0, si96Mem_zero]
    | pos l2 h2 =>
      rw [si96Mem_iff_pos] at hb; rw [SI96.mul, si96Mem_iff_pos]
      exact ⟨floor96_mul_le ha.1 hb.1, le_ceil96_mul ha0 (le_trans (by positivity) hb.1) ha.2 hb.2⟩
    | neg l2 h2 =>
      rw [si96Mem_iff_neg] at hb; rw [SI96.mul, si96Mem_iff_neg]
      have hnb0 : 0 ≤ -b := by linarith [hb.2, hpos l2]
      have hlo := floor96_mul_le ha.1 (by linarith [hb.2] : (l2 : ℝ) / pS ≤ -b)
      have hhi := le_ceil96_mul ha0 hnb0 ha.2 (by linarith [hb.1] : -b ≤ (h2 : ℝ) / pS)
      exact ⟨by linarith [show -(a * b) = a * (-b) by ring], by linarith [show -(a * b) = a * (-b) by ring]⟩
    | mix l2 h2 =>
      rw [si96Mem_iff_mix] at hb; rw [SI96.mul, si96Mem_iff_mix]
      by_cases hb0 : 0 ≤ b
      · have hhi := le_ceil96_mul ha0 hb0 ha.2 hb.2
        have hlo : 0 ≤ (ceil96 (Nat.mul h1 l2) : ℝ) / pS := by positivity
        exact ⟨by linarith [mul_nonneg ha0 hb0], hhi⟩
      · push Not at hb0
        have hnb := le_ceil96_mul ha0 (by linarith : 0 ≤ -b) ha.2 (by linarith [hb.1] : -b ≤ (l2 : ℝ) / pS)
        have hhi : 0 ≤ (ceil96 (Nat.mul h1 h2) : ℝ) / pS := by positivity
        exact ⟨by linarith [show -(a * b) = a * (-b) by ring], by nlinarith⟩
  | neg l1 h1 =>
    rw [si96Mem_iff_neg] at ha
    have hna0 : 0 ≤ -a := by linarith [ha.2, hpos l1]
    cases J with
    | zero =>
      have hb0 : b = 0 := by unfold si96Mem SI96.toPQI pqiMem at hb; simp at hb; linarith
      simp [SI96.mul, hb0, si96Mem_zero]
    | pos l2 h2 =>
      rw [si96Mem_iff_pos] at hb; rw [SI96.mul, si96Mem_iff_neg]
      have hb0 : 0 ≤ b := le_trans (by positivity) hb.1
      have hlo := floor96_mul_le (by linarith [ha.2] : (l1 : ℝ) / pS ≤ -a) hb.1
      have hhi := le_ceil96_mul hna0 hb0 (by linarith [ha.1] : -a ≤ (h1 : ℝ) / pS) hb.2
      exact ⟨by linarith [show -(a * b) = (-a) * b by ring], by linarith [show -(a * b) = (-a) * b by ring]⟩
    | neg l2 h2 =>
      rw [si96Mem_iff_neg] at hb; rw [SI96.mul, si96Mem_iff_pos]
      have hnb0 : 0 ≤ -b := by linarith [hb.2, hpos l2]
      have hlo := floor96_mul_le (by linarith [ha.2] : (l1 : ℝ) / pS ≤ -a) (by linarith [hb.2] : (l2 : ℝ) / pS ≤ -b)
      have hhi := le_ceil96_mul hna0 hnb0 (by linarith [ha.1] : -a ≤ (h1 : ℝ) / pS) (by linarith [hb.1] : -b ≤ (h2 : ℝ) / pS)
      exact ⟨by linarith [show a * b = (-a) * (-b) by ring], by linarith [show a * b = (-a) * (-b) by ring]⟩
    | mix l2 h2 =>
      rw [si96Mem_iff_mix] at hb; rw [SI96.mul, si96Mem_iff_mix]
      by_cases hb0 : 0 ≤ b
      · have hb1 := le_ceil96_mul hna0 hb0 (by linarith [ha.1] : -a ≤ (h1 : ℝ) / pS) hb.2
        have hb2 : 0 ≤ (ceil96 (Nat.mul h1 l2) : ℝ) / pS := by positivity
        exact ⟨by linarith [show -(a * b) = (-a) * b by ring], by nlinarith⟩
      · push Not at hb0
        have hb2 := le_ceil96_mul hna0 (by linarith : 0 ≤ -b) (by linarith [ha.1] : -a ≤ (h1 : ℝ) / pS) (by linarith [hb.1] : -b ≤ (l2 : ℝ) / pS)
        have hb1 : 0 ≤ (ceil96 (Nat.mul h1 h2) : ℝ) / pS := by positivity
        exact ⟨by nlinarith, by linarith [show a * b = (-a) * (-b) by ring]⟩
  | mix l1 h1 =>
    rw [si96Mem_iff_mix] at ha
    cases J with
    | zero =>
      have hb0 : b = 0 := by unfold si96Mem SI96.toPQI pqiMem at hb; simp at hb; linarith
      simp [SI96.mul, hb0, si96Mem_zero]
    | pos l2 h2 =>
      rw [si96Mem_iff_pos] at hb; rw [SI96.mul, si96Mem_iff_mix]
      have hb0 : 0 ≤ b := le_trans (by positivity) hb.1
      by_cases ha0 : 0 ≤ a
      · have hhi := le_ceil96_mul ha0 hb0 ha.2 hb.2
        have hlo : 0 ≤ (ceil96 (Nat.mul l1 h2) : ℝ) / pS := by positivity
        exact ⟨by nlinarith, hhi⟩
      · push Not at ha0
        have hlo := le_ceil96_mul (by linarith : 0 ≤ -a) hb0 (by linarith [ha.1] : -a ≤ (l1 : ℝ) / pS) hb.2
        have hhi : 0 ≤ (ceil96 (Nat.mul h1 h2) : ℝ) / pS := by positivity
        exact ⟨by linarith [show -(a * b) = (-a) * b by ring], by nlinarith⟩
    | neg l2 h2 =>
      rw [si96Mem_iff_neg] at hb; rw [SI96.mul, si96Mem_iff_mix]
      have hnb0 : 0 ≤ -b := by linarith [hb.2, hpos l2]
      by_cases ha0 : 0 ≤ a
      · have hlo := le_ceil96_mul ha0 hnb0 ha.2 (by linarith [hb.1] : -b ≤ (h2 : ℝ) / pS)
        have hhi : 0 ≤ (ceil96 (Nat.mul l1 h2) : ℝ) / pS := by positivity
        exact ⟨by linarith [show -(a * b) = a * (-b) by ring], by nlinarith⟩
      · push Not at ha0
        have hhi := le_ceil96_mul (by linarith : 0 ≤ -a) hnb0 (by linarith [ha.1] : -a ≤ (l1 : ℝ) / pS) (by linarith [hb.1] : -b ≤ (h2 : ℝ) / pS)
        have hlo : 0 ≤ (ceil96 (Nat.mul h1 h2) : ℝ) / pS := by positivity
        exact ⟨by nlinarith, by linarith [show a * b = (-a) * (-b) by ring]⟩
    | mix l2 h2 =>
      rw [si96Mem_iff_mix] at hb; rw [SI96.mul, si96Mem_iff_mix]
      have hce_lo : ∀ u v : Nat, Nat.mul u v ≤ maxNat (Nat.mul l1 h2) (Nat.mul h1 l2) →
          0 ≤ (u : ℝ) / pS → 0 ≤ (v : ℝ) / pS → ∀ s t : ℝ, 0 ≤ s → s ≤ (u : ℝ) / pS → 0 ≤ t → t ≤ (v : ℝ) / pS →
          s * t ≤ (ceil96 (max (l1 * h2) (h1 * l2)) : ℝ) / pS := by
        intro u v huv _ _ s t hs0 hsu ht0 htv
        have hce := div_le_div_of_nonneg_right (div_le_ceil96 (max (l1 * h2) (h1 * l2))) hpS.le
        rw [div_div] at hce
        have hmul' : s * t ≤ ((u * v : Nat) : ℝ) / (pS * pS) := by
          have : s * t ≤ ((u : ℝ) / pS) * ((v : ℝ) / pS) := mul_le_mul hsu htv ht0 (by positivity)
          rwa [show ((u : ℝ) / pS) * ((v : ℝ) / pS) = ((u * v : Nat) : ℝ) / (pS * pS) by push_cast; ring] at this
        have huvR : ((u * v : Nat) : ℝ) / (pS * pS) ≤ ((max (l1 * h2) (h1 * l2) : Nat) : ℝ) / (pS * pS) := by
          rw [maxNat_eq, hmul, hmul] at huv; exact div_le_div_of_nonneg_right (by exact_mod_cast huv) (by positivity)
        exact le_trans hmul' (le_trans huvR hce)
      have hce_hi : ∀ u v : Nat, Nat.mul u v ≤ maxNat (Nat.mul l1 l2) (Nat.mul h1 h2) →
          ∀ s t : ℝ, 0 ≤ s → s ≤ (u : ℝ) / pS → 0 ≤ t → t ≤ (v : ℝ) / pS →
          s * t ≤ (ceil96 (max (l1 * l2) (h1 * h2)) : ℝ) / pS := by
        intro u v huv s t hs0 hsu ht0 htv
        have hce := div_le_div_of_nonneg_right (div_le_ceil96 (max (l1 * l2) (h1 * h2))) hpS.le
        rw [div_div] at hce
        have hmul' : s * t ≤ ((u * v : Nat) : ℝ) / (pS * pS) := by
          have : s * t ≤ ((u : ℝ) / pS) * ((v : ℝ) / pS) := mul_le_mul hsu htv ht0 (by positivity)
          rwa [show ((u : ℝ) / pS) * ((v : ℝ) / pS) = ((u * v : Nat) : ℝ) / (pS * pS) by push_cast; ring] at this
        have huvR : ((u * v : Nat) : ℝ) / (pS * pS) ≤ ((max (l1 * l2) (h1 * h2) : Nat) : ℝ) / (pS * pS) := by
          rw [maxNat_eq, hmul, hmul] at huv; exact div_le_div_of_nonneg_right (by exact_mod_cast huv) (by positivity)
        exact le_trans hmul' (le_trans huvR hce)
      rw [maxNat_eq, maxNat_eq]; simp only [hmul]
      by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
      · refine ⟨by linarith [mul_nonneg ha0 hb0, show (0 : ℝ) ≤ (ceil96 (max (l1 * h2) (h1 * l2)) : ℝ) / pS by positivity],
                hce_hi h1 h2 (by rw [maxNat_eq]; exact le_max_right _ _) a b ha0 ha.2 hb0 hb.2⟩
      · push Not at hb0
        have hbd := hce_lo h1 l2 (by rw [maxNat_eq]; exact le_max_right _ _) (by positivity) (by positivity) a (-b) ha0 ha.2 (by linarith) (by linarith [hb.1])
        refine ⟨by linarith [show -(a * b) = a * (-b) by ring],
                by linarith [mul_nonneg ha0 (by linarith : 0 ≤ -b), show (0 : ℝ) ≤ (ceil96 (max (l1 * l2) (h1 * h2)) : ℝ) / pS by positivity]⟩
      · push Not at ha0
        have hbd := hce_lo l1 h2 (by rw [maxNat_eq]; exact le_max_left _ _) (by positivity) (by positivity) (-a) b (by linarith) (by linarith [ha.1]) hb0 hb.2
        refine ⟨by linarith [show -(a * b) = (-a) * b by ring],
                by linarith [mul_nonneg (by linarith : 0 ≤ -a) hb0, show (0 : ℝ) ≤ (ceil96 (max (l1 * l2) (h1 * h2)) : ℝ) / pS by positivity]⟩
      · push Not at ha0 hb0
        have hbd := hce_hi l1 l2 (by rw [maxNat_eq]; exact le_max_left _ _) (-a) (-b) (by linarith) (by linarith [ha.1]) (by linarith) (by linarith [hb.1])
        refine ⟨by linarith [mul_nonneg (by linarith : 0 ≤ -a) (by linarith : 0 ≤ -b), show (0 : ℝ) ≤ (ceil96 (max (l1 * h2) (h1 * l2)) : ℝ) / pS by positivity],
                by linarith [show a * b = (-a) * (-b) by ring]⟩

theorem si96Mem_mulPosNat (k : Nat) {I : SI96} {v : ℝ} (hv : si96Mem I v) :
    si96Mem (I.mulPosNat k) ((k : ℝ) * v) := by
  have hmul : ∀ u v : Nat, u.mul v = u * v := fun _ _ => rfl
  cases I with
  | zero =>
    have hv0 : v = 0 := by unfold si96Mem SI96.toPQI pqiMem at hv; simp at hv; linarith
    simp [SI96.mulPosNat, hv0, si96Mem_zero]
  | pos l h =>
    rw [si96Mem_iff_pos] at hv; rw [SI96.mulPosNat, si96Mem_iff_pos]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [hmul]; push_cast; rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hv.1 hk, mul_le_mul_of_nonneg_left hv.2 hk⟩
  | neg l h =>
    rw [si96Mem_iff_neg] at hv; rw [SI96.mulPosNat, si96Mem_iff_neg]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [hmul]; push_cast; rw [mul_div_assoc, mul_div_assoc]
    exact ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  | mix l h =>
    rw [si96Mem_iff_mix] at hv; rw [SI96.mulPosNat, si96Mem_iff_mix]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [hmul]; push_cast; rw [mul_div_assoc, mul_div_assoc]
    exact ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩

theorem si96AbsMax_bound {I : SI96} {v : ℝ} (hv : si96Mem I v) :
    |v| ≤ (I.absMax : ℝ) / pS := by
  have hpS := pS96_pos_R
  cases I with
  | zero =>
    have hv0 : v = 0 := by unfold si96Mem SI96.toPQI pqiMem at hv; simp at hv; linarith
    simp [SI96.absMax, hv0]
  | pos l h =>
    rw [si96Mem_iff_pos] at hv; rw [SI96.absMax, abs_le]
    exact ⟨by linarith [hv.1, show (0 : ℝ) ≤ (l : ℝ) / pS by positivity, show (0 : ℝ) ≤ (h : ℝ) / pS by positivity], hv.2⟩
  | neg l h =>
    rw [si96Mem_iff_neg] at hv; rw [SI96.absMax, abs_le]
    exact ⟨hv.1, by linarith [hv.2, show (0 : ℝ) ≤ (l : ℝ) / pS by positivity, show (0 : ℝ) ≤ (h : ℝ) / pS by positivity]⟩
  | mix l h =>
    rw [si96Mem_iff_mix] at hv; rw [SI96.absMax, maxNat_eq, abs_le]
    have hl : (l : ℝ) ≤ max l h := by exact_mod_cast le_max_left l h
    have hh : (h : ℝ) ≤ max l h := by exact_mod_cast le_max_right l h
    exact ⟨by linarith [hv.1, div_le_div_of_nonneg_right hl hpS.le],
           le_trans hv.2 (div_le_div_of_nonneg_right hh hpS.le)⟩

theorem si96MulUpNat_bound {w : Nat} {x : ℝ} (hx : |x| ≤ (w : ℝ) / pS)
    {I : SI96} {v : ℝ} (hv : si96Mem I v) :
    |x * v| ≤ (I.mulUpNat w : ℝ) / pS := by
  rw [abs_mul]
  have hpS := pS96_pos_R
  have h1 : |x| * |v| ≤ ((w : ℝ) / pS) * ((I.absMax : ℝ) / pS) :=
    mul_le_mul hx (si96AbsMax_bound hv) (abs_nonneg v) (by positivity)
  have h2 : ((w : ℝ) / pS) * ((I.absMax : ℝ) / pS) = ((Nat.mul w I.absMax : Nat) : ℝ) / (pS * pS) := by
    change ((w : ℝ) / pS) * ((I.absMax : ℝ) / pS) = ((w * I.absMax : Nat) : ℝ) / (pS * pS)
    push_cast; ring
  have h3 : ((Nat.mul w I.absMax : Nat) : ℝ) / (pS * pS) ≤ (ceil96 (Nat.mul w I.absMax) : ℝ) / pS := by
    have hc := div_le_div_of_nonneg_right (div_le_ceil96 (Nat.mul w I.absMax)) hpS.le
    rwa [div_div] at hc
  have hmul : I.mulUpNat w = ceil96 (Nat.mul w I.absMax) := by
    cases I <;> simp [SI96.mulUpNat, SI96.absMax]
    rfl
  rw [hmul]; exact le_trans h1 (by rw [h2]; exact h3)

theorem si96Mem_inv {I R : SI96} {v : ℝ} (hinv : I.inv = some R) (hv : si96Mem I v) :
    v ≠ 0 ∧ si96Mem R v⁻¹ := by
  have hpS := pS96_pos_R
  cases I with
  | zero => simp [SI96.inv] at hinv
  | mix _ _ => simp [SI96.inv] at hinv
  | pos lo hi =>
    rw [si96Mem_iff_pos] at hv; dsimp only [SI96.inv] at hinv
    cases hle : Nat.ble 1 lo
    · simp [hle] at hinv
    · have hlo1 : 1 ≤ lo := Nat.ble_eq.mp hle
      rw [hle] at hinv; dsimp only at hinv; injection hinv with hReq; subst hReq
      have hlo_pos : (0 : ℝ) < (lo : ℝ) / pS := div_pos (Nat.cast_pos.mpr hlo1) hpS
      have hv_pos : 0 < v := lt_of_lt_of_le hlo_pos hv.1
      have hhi_pos : (0 : ℝ) < (hi : ℝ) / pS := lt_of_lt_of_le hv_pos hv.2
      have hhi_nat : 0 < hi := by
        by_contra h0; have : hi = 0 := by omega
        subst this; simp at hhi_pos
      refine ⟨ne_of_gt hv_pos, ?_⟩; rw [si96Mem_iff_pos]
      have h1 : (Nat.div pS96Sq hi : ℝ) / pS ≤ ((pS : ℝ) / hi) := by
        have hd := div_le_div_of_nonneg_right (natDiv_le_div pS96Sq hi hhi_nat) hpS.le
        have hr : (pS96Sq : ℝ) / (hi : ℝ) / pS = (pS : ℝ) / (hi : ℝ) := by
          rw [pS96Sq_eq]; push_cast; field_simp [hpS.ne']
        linarith
      have h1' : (pS : ℝ) / (hi : ℝ) ≤ v⁻¹ := by
        rw [← one_div, div_le_div_iff₀ (Nat.cast_pos.mpr hhi_nat) hv_pos]; linarith [(le_div_iff₀ hpS).mp hv.2]
      have h2 : v⁻¹ ≤ (pS : ℝ) / (lo : ℝ) := by
        rw [← one_div, div_le_div_iff₀ hv_pos (Nat.cast_pos.mpr hlo1)]; linarith [(div_le_iff₀ hpS).mp hv.1]
      have h2' : (pS : ℝ) / (lo : ℝ) ≤ (ceilDivNat pS96Sq lo : ℝ) / pS := by
        have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat pS96Sq lo hlo1) hpS.le
        have hr : (pS96Sq : ℝ) / (lo : ℝ) / pS = (pS : ℝ) / (lo : ℝ) := by
          rw [pS96Sq_eq]; push_cast; field_simp [hpS.ne']
        linarith
      exact ⟨le_trans h1 h1', le_trans h2 h2'⟩
  | neg lo hi =>
    rw [si96Mem_iff_neg] at hv; dsimp only [SI96.inv] at hinv
    cases hle : Nat.ble 1 lo
    · simp [hle] at hinv
    · have hlo1 : 1 ≤ lo := Nat.ble_eq.mp hle
      rw [hle] at hinv; dsimp only at hinv; injection hinv with hReq; subst hReq
      have hlo_pos : (0 : ℝ) < (lo : ℝ) / pS := div_pos (Nat.cast_pos.mpr hlo1) hpS
      have hv_neg : v < 0 := by linarith [hv.2]
      have hhi_nat : 0 < hi := by
        have h : -((hi : ℝ) / pS) < 0 := lt_of_le_of_lt hv.1 hv_neg
        by_contra h0; have : hi = 0 := by omega
        subst this; simp at h
      refine ⟨ne_of_lt hv_neg, ?_⟩; rw [si96Mem_iff_neg]
      have hnv_pos : 0 < -v := by linarith
      have hnv1 : (lo : ℝ) / pS ≤ -v := by linarith [hv.2]
      have hnv2 : -v ≤ (hi : ℝ) / pS := by linarith [hv.1]
      have h1 : (Nat.div pS96Sq hi : ℝ) / pS ≤ (-v)⁻¹ := by
        have hd := div_le_div_of_nonneg_right (natDiv_le_div pS96Sq hi hhi_nat) hpS.le
        have hr : (pS96Sq : ℝ) / (hi : ℝ) / pS = (pS : ℝ) / (hi : ℝ) := by
          rw [pS96Sq_eq]; push_cast; field_simp [hpS.ne']
        have h1' : (pS : ℝ) / (hi : ℝ) ≤ (-v)⁻¹ := by
          rw [← one_div, div_le_div_iff₀ (Nat.cast_pos.mpr hhi_nat) hnv_pos]; linarith [(le_div_iff₀ hpS).mp hnv2]
        linarith
      have h2 : (-v)⁻¹ ≤ (ceilDivNat pS96Sq lo : ℝ) / pS := by
        have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat pS96Sq lo hlo1) hpS.le
        have hr : (pS96Sq : ℝ) / (lo : ℝ) / pS = (pS : ℝ) / (lo : ℝ) := by
          rw [pS96Sq_eq]; push_cast; field_simp [hpS.ne']
        have h2' : (-v)⁻¹ ≤ (pS : ℝ) / (lo : ℝ) := by
          rw [← one_div, div_le_div_iff₀ hnv_pos (Nat.cast_pos.mpr hlo1)]; linarith [(div_le_iff₀ hpS).mp hnv1]
        linarith
      rw [show (-v)⁻¹ = -v⁻¹ by rw [inv_neg]] at h1 h2
      exact ⟨by linarith, by linarith⟩

theorem si96Mem_ofQR (q : OxI.QR) : si96Mem (SI96.ofQR q) (qrVal q : ℝ) := by
  have hpS := pS96_pos_R
  have hd_pos : 0 < Nat.succ q.d := Nat.succ_pos q.d
  have hsh96 : ∀ n : Nat, (Nat.shiftLeft n 96 : ℝ) = (n : ℝ) * pS := fun n => by
    change ((n <<< 96 : Nat) : ℝ) = _; rw [Nat.shiftLeft_eq]; push_cast; rfl
  rw [qrVal_toR]; unfold SI96.ofQR
  cases hqn : q.n with
  | ofNat k =>
    dsimp only
    cases hk : Nat.beq k 0
    · dsimp only; rw [si96Mem_iff_pos]
      have h1 := div_le_div_of_nonneg_right (natDiv_le_div (Nat.shiftLeft k 96) (Nat.succ q.d) hd_pos) hpS.le
      have h2 := div_le_div_of_nonneg_right (div_le_ceilDivNat (Nat.shiftLeft k 96) (Nat.succ q.d) hd_pos) hpS.le
      rw [hsh96] at h1 h2
      have hqr : (Int.ofNat k : ℝ) / ((q.d : ℝ) + 1) = (k : ℝ) * pS / (Nat.succ q.d : ℝ) / pS := by
        change ((k : Int) : ℝ) / ((q.d : ℝ) + 1) = _
        push_cast; field_simp [hpS.ne', show ((q.d : ℝ) + 1) ≠ 0 by positivity]
      exact ⟨by linarith, by linarith⟩
    · have hk0 : k = 0 := Nat.eq_of_beq_eq_true hk; subst hk0
      dsimp only; simp [si96Mem_zero]
  | negSucc k =>
    dsimp only; rw [si96Mem_iff_neg]
    have h1 := div_le_div_of_nonneg_right (natDiv_le_div (Nat.shiftLeft (Nat.succ k) 96) (Nat.succ q.d) hd_pos) hpS.le
    have h2 := div_le_div_of_nonneg_right (div_le_ceilDivNat (Nat.shiftLeft (Nat.succ k) 96) (Nat.succ q.d) hd_pos) hpS.le
    rw [hsh96] at h1 h2
    have hqr : (Int.negSucc k : ℝ) / ((q.d : ℝ) + 1) = -(((Nat.succ k : Nat) : ℝ) * pS / (Nat.succ q.d : ℝ) / pS) := by
      rw [Int.negSucc_eq]; push_cast; field_simp [hpS.ne', show ((q.d : ℝ) + 1) ≠ 0 by positivity]
    exact ⟨by linarith, by linarith⟩

theorem si96Mem_subBand {pLo pHi nLo nHi : Nat} {a b : ℝ}
    (ha : (pLo : ℝ) / pS ≤ a ∧ a ≤ (pHi : ℝ) / pS)
    (hb : (nLo : ℝ) / pS ≤ b ∧ b ≤ (nHi : ℝ) / pS) :
    si96Mem (SI96.subBand pLo pHi nLo nHi) (a - b) := by
  rw [SI96.subBand, sub_eq_add_neg]
  exact si96Mem_add (si96Mem_iff_pos.mpr ha) (si96Mem_iff_neg.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩)

theorem si96Mem_divPosNat {I : SI96} {d : Nat} (hd : 0 < d) {a : ℝ} (ha : si96Mem I a) :
    si96Mem (I.divPosNat d) (a / ((d : ℝ) / pS)) := by
  have hpS := pS96_pos_R
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsh96 : ∀ n : Nat, (Nat.shiftLeft n 96 : ℝ) = (n : ℝ) * pS := fun n => by
    change ((n <<< 96 : Nat) : ℝ) = _; rw [Nat.shiftLeft_eq]; push_cast; rfl
  cases I with
  | zero =>
    have ha0 : a = 0 := by unfold si96Mem SI96.toPQI pqiMem at ha; simp at ha; linarith
    simp [SI96.divPosNat, ha0, si96Mem_zero]
  | pos l h =>
    rw [si96Mem_iff_pos] at ha; rw [SI96.divPosNat, si96Mem_iff_pos]
    have h1 := div_le_div_of_nonneg_right (natDiv_le_div (Nat.shiftLeft l 96) d hd) hpS.le
    have h2 := div_le_div_of_nonneg_right (div_le_ceilDivNat (Nat.shiftLeft h 96) d hd) hpS.le
    rw [hsh96] at h1 h2
    have hlo : (l : ℝ) * pS / d / pS = ((l : ℝ) / pS) / ((d : ℝ) / pS) := by field_simp [hpS.ne', hdR.ne']
    have hhi : (h : ℝ) * pS / d / pS = ((h : ℝ) / pS) / ((d : ℝ) / pS) := by field_simp [hpS.ne', hdR.ne']
    exact ⟨le_trans h1 (by rw [hlo]; exact div_le_div_of_nonneg_right ha.1 (by positivity)),
           le_trans (div_le_div_of_nonneg_right ha.2 (by positivity)) (by rw [← hhi]; exact h2)⟩
  | neg l h =>
    rw [si96Mem_iff_neg] at ha; rw [SI96.divPosNat, si96Mem_iff_neg]
    have h1 := div_le_div_of_nonneg_right (natDiv_le_div (Nat.shiftLeft l 96) d hd) hpS.le
    have h2 := div_le_div_of_nonneg_right (div_le_ceilDivNat (Nat.shiftLeft h 96) d hd) hpS.le
    rw [hsh96] at h1 h2
    have hlo : (l : ℝ) * pS / d / pS = ((l : ℝ) / pS) / ((d : ℝ) / pS) := by field_simp [hpS.ne', hdR.ne']
    have hhi : (h : ℝ) * pS / d / pS = ((h : ℝ) / pS) / ((d : ℝ) / pS) := by field_simp [hpS.ne', hdR.ne']
    exact ⟨by have : -((h : ℝ) / pS) / ((d : ℝ) / pS) ≤ a / ((d : ℝ) / pS) :=
                div_le_div_of_nonneg_right ha.1 (by positivity)
              linarith [h2, hhi, show -((h : ℝ) / pS) / ((d : ℝ) / pS) = -(((h : ℝ) / pS) / ((d : ℝ) / pS)) by ring],
           by have : a / ((d : ℝ) / pS) ≤ -((l : ℝ) / pS) / ((d : ℝ) / pS) :=
                div_le_div_of_nonneg_right ha.2 (by positivity)
              linarith [h1, hlo, show -((l : ℝ) / pS) / ((d : ℝ) / pS) = -(((l : ℝ) / pS) / ((d : ℝ) / pS)) by ring]⟩
  | mix l h =>
    rw [si96Mem_iff_mix] at ha; rw [SI96.divPosNat, si96Mem_iff_mix]
    have h1 := div_le_div_of_nonneg_right (div_le_ceilDivNat (Nat.shiftLeft l 96) d hd) hpS.le
    have h2 := div_le_div_of_nonneg_right (div_le_ceilDivNat (Nat.shiftLeft h 96) d hd) hpS.le
    rw [hsh96] at h1 h2
    have hlo : (l : ℝ) * pS / d / pS = ((l : ℝ) / pS) / ((d : ℝ) / pS) := by field_simp [hpS.ne', hdR.ne']
    have hhi : (h : ℝ) * pS / d / pS = ((h : ℝ) / pS) / ((d : ℝ) / pS) := by field_simp [hpS.ne', hdR.ne']
    exact ⟨by have : -((l : ℝ) / pS) / ((d : ℝ) / pS) ≤ a / ((d : ℝ) / pS) :=
                div_le_div_of_nonneg_right ha.1 (by positivity)
              linarith [h1, hlo, show -((l : ℝ) / pS) / ((d : ℝ) / pS) = -(((l : ℝ) / pS) / ((d : ℝ) / pS)) by ring],
           by have : a / ((d : ℝ) / pS) ≤ ((h : ℝ) / pS) / ((d : ℝ) / pS) :=
                div_le_div_of_nonneg_right ha.2 (by positivity)
              linarith [h2, hhi]⟩

theorem si96Mem_divPosSI96 {I J R : SI96} {a b : ℝ} (hdiv : I.divPosSI96 J = some R)
    (ha : si96Mem I a) (hb : si96Mem J b) :
    0 < b ∧ si96Mem R (a / b) := by
  have hpS := pS96_pos_R
  have hsh96 : ∀ n : Nat, (Nat.shiftLeft n 96 : ℝ) = (n : ℝ) * pS := fun n => by
    change ((n <<< 96 : Nat) : ℝ) = _; rw [Nat.shiftLeft_eq]; push_cast; rfl
  cases J with
  | zero | neg _ _ | mix _ _ => simp [SI96.divPosSI96] at hdiv
  | pos bl bh =>
    rw [si96Mem_iff_pos] at hb; dsimp only [SI96.divPosSI96] at hdiv
    cases hbl : Nat.ble 1 bl
    · simp [hbl] at hdiv
    · have hbl1 : 1 ≤ bl := Nat.ble_eq.mp hbl
      rw [hbl] at hdiv; dsimp only at hdiv
      have hbl_pos : (0 : ℝ) < (bl : ℝ) / pS := div_pos (Nat.cast_pos.mpr hbl1) hpS
      have hb_pos : 0 < b := lt_of_lt_of_le hbl_pos hb.1
      have hbh_pos : 0 < bh := by
        have : (0 : ℝ) < (bh : ℝ) / pS := lt_of_lt_of_le hb_pos hb.2
        by_contra h0; have : bh = 0 := by omega
        subst this; simp at this
      refine ⟨hb_pos, ?_⟩
      have hbhR_pos : (0 : ℝ) < (bh : ℝ) / pS := div_pos (Nat.cast_pos.mpr hbh_pos) hpS
      cases I with
      | zero =>
        injection hdiv with hReq; subst hReq
        have ha0 : a = 0 := by unfold si96Mem SI96.toPQI pqiMem at ha; simp at ha; linarith
        simp [ha0, si96Mem_zero]
      | pos l h =>
        injection hdiv with hReq; subst hReq
        rw [si96Mem_iff_pos] at ha; rw [si96Mem_iff_pos]
        have h1 : (Nat.div (Nat.shiftLeft l 96) bh : ℝ) / pS ≤ a / b := by
          have hd := div_le_div_of_nonneg_right (natDiv_le_div (Nat.shiftLeft l 96) bh hbh_pos) hpS.le
          rw [hsh96] at hd
          have hr : (l : ℝ) * pS / bh / pS = ((l : ℝ) / pS) / ((bh : ℝ) / pS) := by
            field_simp [hpS.ne', (Nat.cast_pos.mpr hbh_pos).ne']
          have h1' : ((l : ℝ) / pS) / ((bh : ℝ) / pS) ≤ a / b :=
            (div_le_div_iff₀ hbhR_pos hb_pos).mpr (mul_le_mul ha.1 hb.2 hb_pos.le (le_trans (div_nonneg (Nat.cast_nonneg l) hpS.le) ha.1))
          linarith
        have h2 : a / b ≤ (ceilDivNat (Nat.shiftLeft h 96) bl : ℝ) / pS := by
          have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat (Nat.shiftLeft h 96) bl hbl1) hpS.le
          rw [hsh96] at hc
          have hr : (h : ℝ) * pS / bl / pS = ((h : ℝ) / pS) / ((bl : ℝ) / pS) := by
            field_simp [hpS.ne', (Nat.cast_pos.mpr hbl1).ne']
          have h2' : a / b ≤ ((h : ℝ) / pS) / ((bl : ℝ) / pS) :=
            (div_le_div_iff₀ hb_pos hbl_pos).mpr (mul_le_mul ha.2 hb.1 hbl_pos.le (le_trans (le_trans (by positivity) ha.1) ha.2))
          linarith
        exact ⟨h1, h2⟩
      | neg l h =>
        injection hdiv with hReq; subst hReq
        rw [si96Mem_iff_neg] at ha; rw [si96Mem_iff_neg]
        have h1 : -((ceilDivNat (Nat.shiftLeft h 96) bl : ℝ) / pS) ≤ a / b := by
          have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat (Nat.shiftLeft h 96) bl hbl1) hpS.le
          rw [hsh96] at hc
          have hr : (h : ℝ) * pS / bl / pS = ((h : ℝ) / pS) / ((bl : ℝ) / pS) := by
            field_simp [hpS.ne', (Nat.cast_pos.mpr hbl1).ne']
          have h1' : -a / b ≤ ((h : ℝ) / pS) / ((bl : ℝ) / pS) :=
            (div_le_div_iff₀ hb_pos hbl_pos).mpr (mul_le_mul (by linarith [ha.1]) hb.1 hbl_pos.le (div_nonneg (Nat.cast_nonneg h) hpS.le))
          rw [neg_div] at h1'; linarith
        have h2 : a / b ≤ -((Nat.div (Nat.shiftLeft l 96) bh : ℝ) / pS) := by
          have hd := div_le_div_of_nonneg_right (natDiv_le_div (Nat.shiftLeft l 96) bh hbh_pos) hpS.le
          rw [hsh96] at hd
          have hr : (l : ℝ) * pS / bh / pS = ((l : ℝ) / pS) / ((bh : ℝ) / pS) := by
            field_simp [hpS.ne', (Nat.cast_pos.mpr hbh_pos).ne']
          have h2' : ((l : ℝ) / pS) / ((bh : ℝ) / pS) ≤ -a / b :=
            (div_le_div_iff₀ hbhR_pos hb_pos).mpr (mul_le_mul (by linarith [ha.2]) hb.2 hb_pos.le
              (by linarith [ha.2, show (0 : ℝ) ≤ (l : ℝ) / pS by positivity]))
          rw [neg_div] at h2'; linarith
        exact ⟨h1, h2⟩
      | mix l h =>
        injection hdiv with hReq; subst hReq
        rw [si96Mem_iff_mix] at ha; rw [si96Mem_iff_mix]
        have h1 : -((ceilDivNat (Nat.shiftLeft l 96) bl : ℝ) / pS) ≤ a / b := by
          have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat (Nat.shiftLeft l 96) bl hbl1) hpS.le
          rw [hsh96] at hc
          have hr : (l : ℝ) * pS / bl / pS = ((l : ℝ) / pS) / ((bl : ℝ) / pS) := by
            field_simp [hpS.ne', (Nat.cast_pos.mpr hbl1).ne']
          have h1' : -a / b ≤ ((l : ℝ) / pS) / ((bl : ℝ) / pS) :=
            (div_le_div_iff₀ hb_pos hbl_pos).mpr (mul_le_mul (by linarith [ha.1]) hb.1 hbl_pos.le (div_nonneg (Nat.cast_nonneg l) hpS.le))
          rw [neg_div] at h1'; linarith
        have h2 : a / b ≤ (ceilDivNat (Nat.shiftLeft h 96) bl : ℝ) / pS := by
          have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat (Nat.shiftLeft h 96) bl hbl1) hpS.le
          rw [hsh96] at hc
          have hr : (h : ℝ) * pS / bl / pS = ((h : ℝ) / pS) / ((bl : ℝ) / pS) := by
            field_simp [hpS.ne', (Nat.cast_pos.mpr hbl1).ne']
          have h2' : a / b ≤ ((h : ℝ) / pS) / ((bl : ℝ) / pS) :=
            (div_le_div_iff₀ hb_pos hbl_pos).mpr (mul_le_mul ha.2 hb.1 hbl_pos.le (div_nonneg (Nat.cast_nonneg h) hpS.le))
          linarith
        exact ⟨h1, h2⟩

theorem si96Mem_hull {A B : SI96} {va vb x : ℝ}
    (ha : si96Mem A va) (hb : si96Mem B vb) (hva : va ≤ x) (hxb : x ≤ vb) :
    si96Mem (SI96.hull A B) x := by
  have hlo : (A.loEndPt.1 = false → (A.loEndPt.2 : ℝ) / pS ≤ va) ∧
      (A.loEndPt.1 = true → -((A.loEndPt.2 : ℝ) / pS) ≤ va) := by
    cases A with
    | zero => simp [SI96.loEndPt]; have := ha.1; simp [SI96.toPQI] at this; linarith
    | pos l h => rw [si96Mem_iff_pos] at ha; simp [SI96.loEndPt, ha.1]
    | neg l h => rw [si96Mem_iff_neg] at ha; simp [SI96.loEndPt, ha.1]
    | mix l h => rw [si96Mem_iff_mix] at ha; simp [SI96.loEndPt, ha.1]
  have hhi : (B.hiEndPt.1 = false → vb ≤ (B.hiEndPt.2 : ℝ) / pS) ∧
      (B.hiEndPt.1 = true → vb ≤ -((B.hiEndPt.2 : ℝ) / pS)) := by
    cases B with
    | zero => simp [SI96.hiEndPt]; have := hb.2; simp [SI96.toPQI] at this; linarith
    | pos l h => rw [si96Mem_iff_pos] at hb; simp [SI96.hiEndPt, hb.2]
    | neg l h => rw [si96Mem_iff_neg] at hb; simp [SI96.hiEndPt, hb.2]
    | mix l h => rw [si96Mem_iff_mix] at hb; simp [SI96.hiEndPt, hb.2]
  cases hnl : A.loEndPt.1 <;> cases hnh : B.hiEndPt.1
  · simp only [SI96.hull, hnl, hnh, si96Mem_iff_pos]; exact ⟨le_trans (hlo.1 hnl) hva, le_trans hxb (hhi.1 hnh)⟩
  · have hpos : (A.loEndPt.2 : ℝ) / pS ≤ -((B.hiEndPt.2 : ℝ) / pS) :=
      le_trans (hlo.1 hnl) (le_trans (le_trans hva hxb) (hhi.2 hnh))
    have hneg : (B.hiEndPt.2 : ℝ) = 0 := by
      have h0a : (0 : ℝ) ≤ A.loEndPt.2 := Nat.cast_nonneg _
      have h0b : (0 : ℝ) ≤ B.hiEndPt.2 := Nat.cast_nonneg _
      have hpS := pS96_pos_R
      have h1 := mul_le_mul_of_nonneg_right hpos hpS.le
      rw [div_mul_cancel₀ _ hpS.ne', neg_mul, div_mul_cancel₀ _ hpS.ne'] at h1
      linarith
    simp only [SI96.hull, hnl, hnh, si96Mem_iff_pos]
    exact ⟨le_trans (hlo.1 hnl) hva, by have := hhi.2 hnh; rw [hneg, zero_div, neg_zero] at this; rw [hneg, zero_div]; linarith⟩
  · simp only [SI96.hull, hnl, hnh, si96Mem_iff_mix]; exact ⟨le_trans (hlo.2 hnl) hva, le_trans hxb (hhi.1 hnh)⟩
  · simp only [SI96.hull, hnl, hnh, si96Mem_iff_neg]; exact ⟨le_trans (hlo.2 hnl) hva, le_trans hxb (hhi.2 hnh)⟩

theorem si96GtB_lt {I : SI96} {bound : Nat} (h : I.gtB bound = true) {v : ℝ} (hv : si96Mem I v) :
    (bound : ℝ) / pS < v := by
  cases I with
  | zero | neg _ _ | mix _ _ => simp [SI96.gtB] at h
  | pos l h' =>
    have hlt : bound < l := Nat.ble_eq.mp (by simpa [SI96.gtB] using h)
    rw [si96Mem_iff_pos] at hv
    exact lt_of_lt_of_le (div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) pS96_pos_R) hv.1

end Kepler.Nli.Engines.OxCompact.SymK2K
