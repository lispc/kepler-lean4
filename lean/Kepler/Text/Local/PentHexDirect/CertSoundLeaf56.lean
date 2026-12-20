/-
Kepler.Text.Local.PentHexDirect.CertSoundLeaf56 — Direct Pure-`Nat` `SJet56` Leaf Soundness.

Proves `sCheckMonoDir56_sound`, `sCheckQuadCert56_pos`, and `sCheckDualChol56_pos` directly
against `V2Sound.SActiveEncl` and `OxCompact.Partial2.taylorN_exact_point` (ZERO `FlatCore` /
`FlatCoreSound` / `FlatCoreNatLeafEq` / `FlatCoreDualCholEq` imports).

Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCoreNatLeaf
public import Kepler.Nli.Engines.LpCompact.FlatCoreV2Sound

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Nli.Engines
open Kepler.Nli.Engines.OxCompact (CBox6)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false

/-! ## 4. Direct Pure-`Nat` `SJet56` Leaf Soundness (Zero `FlatCore` / `FlatCoreSound`) -/

private def snZ : SN → ℤ
  | .pos n => (n : ℤ)
  | .neg n => -(n : ℤ)

private theorem pSNat56_val : (pSNat56 : ℝ) = 72057594037927936 := by
  norm_num [pSNat56]

private theorem bool_c_f {α : Sort*} (a b : α) : Bool.casesOn false a b = a := rfl
private theorem bool_c_t {α : Sort*} (a b : α) : Bool.casesOn true a b = b := rfl
private theorem bool_c_eq_ite {α : Sort*} (c : Bool) (a b : α) : Bool.casesOn c a b = if c then b else a := by cases c <;> rfl
private theorem nat_ble_f {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  by_contra hle; have ht := Nat.ble_eq.mpr (Nat.le_of_not_lt hle); rw [h] at ht; cases ht
private theorem nat_beq_f {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro he; have ht := Nat.beq_eq.mpr he; rw [h] at ht; cases ht
private theorem nat_beq_t {a b : Nat} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h
private theorem bool_c_add (b : Bool) (x y : ℝ) :
    (if b then x + y else (0 : ℝ)) = (if b then x else 0) + (if b then y else 0) := by
  cases b <;> simp
private theorem sn_c_pos {α : Sort*} (f : Nat → α) (g : Nat → α) (n : Nat) :
    SN.casesOn (.pos n) f g = f n := rfl
private theorem sn_c_neg {α : Sort*} (f : Nat → α) (g : Nat → α) (n : Nat) :
    SN.casesOn (.neg n) f g = g n := rfl

private theorem snZ_add (x y : SN) : snZ (snAdd x y) = snZ x + snZ y := by
  cases x with
  | pos a =>
    cases y with
    | pos b => simp [snAdd, snZ]
    | neg b =>
      unfold snAdd
      cases hb : Nat.ble b a
      · have hlt : a < b := nat_ble_f hb
        simp only [sn_c_pos, sn_c_neg, bool_c_eq_ite, hb, Bool.false_eq_true, ↓reduceIte, snZ, Nat.add_eq, Nat.sub_eq]; omega
      · have hle : b ≤ a := Nat.ble_eq.mp hb
        simp only [sn_c_pos, sn_c_neg, bool_c_eq_ite, hb, ↓reduceIte, snZ, Nat.add_eq, Nat.sub_eq]; omega
  | neg a =>
    cases y with
    | pos b =>
      unfold snAdd
      cases hb : Nat.ble a b
      · have hlt : b < a := nat_ble_f hb
        simp only [sn_c_pos, sn_c_neg, bool_c_eq_ite, hb, Bool.false_eq_true, ↓reduceIte, snZ, Nat.add_eq, Nat.sub_eq]; omega
      · have hle : a ≤ b := Nat.ble_eq.mp hb
        simp only [sn_c_pos, sn_c_neg, bool_c_eq_ite, hb, ↓reduceIte, snZ, Nat.add_eq, Nat.sub_eq]; omega
    | neg b => simp [snAdd, snZ, Nat.add_eq]; omega

private theorem snZ_sub (x y : SN) : snZ (snSub x y) = snZ x - snZ y := by
  cases x with
  | pos a =>
    cases y with
    | pos b =>
      unfold snSub
      cases hb : Nat.ble b a
      · have hlt : a < b := nat_ble_f hb
        simp only [sn_c_pos, sn_c_neg, bool_c_eq_ite, hb, Bool.false_eq_true, ↓reduceIte, snZ, Nat.add_eq, Nat.sub_eq]; omega
      · have hle : b ≤ a := Nat.ble_eq.mp hb
        simp only [sn_c_pos, sn_c_neg, bool_c_eq_ite, hb, ↓reduceIte, snZ, Nat.add_eq, Nat.sub_eq]; omega
    | neg b => simp [snSub, snZ]
  | neg a =>
    cases y with
    | pos b => simp [snSub, snZ, Nat.add_eq]; omega
    | neg b =>
      unfold snSub
      cases hb : Nat.ble a b
      · have hlt : b < a := nat_ble_f hb
        simp only [sn_c_pos, sn_c_neg, bool_c_eq_ite, hb, Bool.false_eq_true, ↓reduceIte, snZ, Nat.add_eq, Nat.sub_eq]; omega
      · have hle : a ≤ b := Nat.ble_eq.mp hb
        simp only [sn_c_pos, sn_c_neg, bool_c_eq_ite, hb, ↓reduceIte, snZ, Nat.add_eq, Nat.sub_eq]; omega

private theorem snZ_mul (x y : SN) : snZ (snMul x y) = snZ x * snZ y := by
  cases x <;> cases y <;> simp [snMul, snZ]

private theorem snZ_mulNat (x : SN) (k : Nat) : snZ (snMulNat x k) = snZ x * (k : ℤ) := by
  cases x <;> simp [snMulNat, snZ]

private theorem snAbs_cast (x : SN) : (snAbs x : ℝ) = |(snZ x : ℝ)| := by
  cases x with
  | pos a => simp [snAbs, snZ, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)]
  | neg a => simp [snAbs, snZ, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)]

private theorem nat_shiftRight_eq_div (a k : Nat) : Nat.shiftRight a k = a / 2 ^ k :=
  Nat.shiftRight_eq_div_pow a k

private theorem nat_land_mask_eq_mod (a k : Nat) : Nat.land a (2 ^ k - 1) = a % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod a k

private theorem snFloorCeil_spec (k : Nat) (x : SN) (mask : Nat) (hmask : mask = 2 ^ k - 1) :
    let q_fn (y : SN) : SN × SN :=
      SN.casesOn y
        (fun a =>
          let q := Nat.shiftRight a k
          (if (Nat.beq (Nat.land a mask) Nat.zero) then (.pos q, .pos q) else (.pos q, .pos (Nat.add q (Nat.succ Nat.zero)))))
        (fun a =>
          let q := Nat.shiftRight a k
          (if (Nat.beq (Nat.land a mask) Nat.zero) then (.neg q, .neg q) else (.neg (Nat.add q (Nat.succ Nat.zero)), .neg q)))
    snZ (q_fn x).1 * (2 ^ k : ℤ) ≤ snZ x ∧ snZ x ≤ snZ (q_fn x).2 * (2 ^ k : ℤ) := by
  subst hmask
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  cases x with
  | pos a =>
    simp only [nat_shiftRight_eq_div, nat_land_mask_eq_mod, snZ]
    have hdm : (2 ^ k : ℤ) * ((a / 2 ^ k : Nat) : ℤ) + ((a % 2 ^ k : Nat) : ℤ) = (a : ℤ) := by have := Nat.div_add_mod a (2 ^ k); zify at this; exact this
    have hlt : ((a % 2 ^ k : Nat) : ℤ) < (2 ^ k : ℤ) := by have := Nat.mod_lt a hpos; zify at this; exact this
    have hnn : (0 : ℤ) ≤ ((a % 2 ^ k : Nat) : ℤ) := Int.natCast_nonneg _
    cases hrem : Nat.beq (a % 2 ^ k) 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Int.natCast_add, Int.natCast_one]; constructor <;> nlinarith
    · have hz : a % 2 ^ k = 0 := nat_beq_t hrem
      have hzZ : ((a % 2 ^ k : Nat) : ℤ) = 0 := by exact_mod_cast hz
      simp only [↓reduceIte]; rw [hzZ, add_zero] at hdm; constructor <;> nlinarith
  | neg a =>
    simp only [nat_shiftRight_eq_div, nat_land_mask_eq_mod, snZ]
    have hdm : (2 ^ k : ℤ) * ((a / 2 ^ k : Nat) : ℤ) + ((a % 2 ^ k : Nat) : ℤ) = (a : ℤ) := by have := Nat.div_add_mod a (2 ^ k); zify at this; exact this
    have hlt : ((a % 2 ^ k : Nat) : ℤ) < (2 ^ k : ℤ) := by have := Nat.mod_lt a hpos; zify at this; exact this
    have hnn : (0 : ℤ) ≤ ((a % 2 ^ k : Nat) : ℤ) := Int.natCast_nonneg _
    cases hrem : Nat.beq (a % 2 ^ k) 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Int.natCast_add, Int.natCast_one]; constructor <;> nlinarith
    · have hz : a % 2 ^ k = 0 := nat_beq_t hrem
      have hzZ : ((a % 2 ^ k : Nat) : ℤ) = 0 := by exact_mod_cast hz
      simp only [↓reduceIte]; rw [hzZ, add_zero] at hdm; constructor <;> nlinarith

private theorem snFloorCeil28_spec (x : SN) :
    (snZ (snFloorCeil28 x).1 : ℝ) * 268435456 ≤ (snZ x : ℝ) ∧
    (snZ x : ℝ) ≤ (snZ (snFloorCeil28 x).2 : ℝ) * 268435456 := by
  have h := snFloorCeil_spec 28 x 268435455 (by decide)
  simp only [bool_c_eq_ite] at h
  have h1 : ((snZ (snFloorCeil28 x).1 : ℤ) : ℝ) * (268435456 : ℝ) ≤ (snZ x : ℝ) := by
    have : snZ (snFloorCeil28 x).1 * 268435456 ≤ snZ x := by simpa [snFloorCeil28, bool_c_eq_ite] using h.1
    exact_mod_cast this
  have h2 : (snZ x : ℝ) ≤ ((snZ (snFloorCeil28 x).2 : ℤ) : ℝ) * (268435456 : ℝ) := by
    have : snZ x ≤ snZ (snFloorCeil28 x).2 * 268435456 := by simpa [snFloorCeil28, bool_c_eq_ite] using h.2
    exact_mod_cast this
  exact ⟨h1, h2⟩

private theorem snFloorCeil56_spec (x : SN) :
    (snZ (snFloorCeil56 x).1 : ℝ) * (pSNat56 : ℝ) ≤ (snZ x : ℝ) ∧
    (snZ x : ℝ) ≤ (snZ (snFloorCeil56 x).2 : ℝ) * (pSNat56 : ℝ) := by
  have h := snFloorCeil_spec 56 x 72057594037927935 (by decide)
  simp only [bool_c_eq_ite] at h
  rw [pSNat56_val]
  have h1 : ((snZ (snFloorCeil56 x).1 : ℤ) : ℝ) * (72057594037927936 : ℝ) ≤ (snZ x : ℝ) := by
    have : snZ (snFloorCeil56 x).1 * 72057594037927936 ≤ snZ x := by simpa [snFloorCeil56, bool_c_eq_ite] using h.1
    exact_mod_cast this
  have h2 : (snZ x : ℝ) ≤ ((snZ (snFloorCeil56 x).2 : ℤ) : ℝ) * (72057594037927936 : ℝ) := by
    have : snZ x ≤ snZ (snFloorCeil56 x).2 * 72057594037927936 := by simpa [snFloorCeil56, bool_c_eq_ite] using h.2
    exact_mod_cast this
  exact ⟨h1, h2⟩

private theorem snSubPos_spec (a b : SN) :
    (snZ a : ℝ) - (snZ b : ℝ) ≤ (snSubPos a b : ℝ) := by
  have h : snZ a - snZ b ≤ (snSubPos a b : ℤ) := by
    rw [← snZ_sub]
    unfold snSubPos
    cases snSub a b <;> simp [snZ] <;> omega
  exact_mod_cast h

private theorem snBracketRes_spec (target sLo sHi : SN) {t : ℝ}
    (hlo : (snZ sLo : ℝ) ≤ t) (hhi : t ≤ (snZ sHi : ℝ)) :
    |(snZ target : ℝ) - t| ≤ (snBracketRes target sLo sHi : ℝ) := by
  have hd1 := snSubPos_spec target sLo
  have hd2 := snSubPos_spec sHi target
  have hm : max (snSubPos target sLo : ℝ) (snSubPos sHi target : ℝ) ≤ (snBracketRes target sLo sHi : ℝ) := by
    unfold snBracketRes
    cases hb : Nat.ble (snSubPos target sLo) (snSubPos sHi target)
    · have : snSubPos sHi target ≤ snSubPos target sLo := Nat.le_of_lt (nat_ble_f hb)
      simp only [bool_c_eq_ite, hb, Bool.false_eq_true, ↓reduceIte, max_le_iff, le_refl, true_and]; exact Nat.cast_le.mpr this
    · have : snSubPos target sLo ≤ snSubPos sHi target := Nat.ble_eq.mp hb
      simp only [bool_c_eq_ite, hb, ↓reduceIte, max_le_iff, le_refl, and_true]; exact Nat.cast_le.mpr this
  rw [abs_le]
  exact ⟨by linarith [le_max_right (snSubPos target sLo : ℝ) (snSubPos sHi target : ℝ)],
         by linarith [le_max_left (snSubPos target sLo : ℝ) (snSubPos sHi target : ℝ)]⟩

private theorem snNatCeilDiv_spec (a b : Nat) (hb : 0 < b) :
    (a : ℝ) ≤ (snNatCeilDiv a b : ℝ) * (b : ℝ) := by
  have h : a ≤ snNatCeilDiv a b * b := by
    unfold snNatCeilDiv
    cases ha : Nat.beq a 0
    · have hpos : 0 < a := by have := nat_beq_f ha; omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [Nat.add_eq, Nat.sub_eq]
      have hdm := Nat.div_add_mod (a - 1 + b) b
      have hlt := Nat.mod_lt (a - 1 + b) hb
      change a ≤ (a - 1 + b) / b * b
      rw [Nat.mul_comm] at hdm; omega
    · have hz : a = 0 := nat_beq_t ha
      simp [hz]
  exact_mod_cast h

private theorem snNatCeilShift56_spec (a : Nat) :
    (a : ℝ) ≤ (snNatCeilShift56 a : ℝ) * (pSNat56 : ℝ) := by
  have h : a ≤ snNatCeilShift56 a * pSNat56 := by
    unfold snNatCeilShift56 pSNat56
    simp only [nat_shiftRight_eq_div]
    cases ha : Nat.beq a 0
    · have hpos : 0 < a := by have := nat_beq_f ha; omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [Nat.add_eq, Nat.sub_eq]
      have hdm := Nat.div_add_mod (a - 1) (2 ^ 56)
      have hlt := Nat.mod_lt (a - 1) (Nat.two_pow_pos 56)
      have hp : 2 ^ 56 = 72057594037927936 := by decide
      rw [hp] at hdm hlt ⊢; omega
    · have hz : a = 0 := nat_beq_t ha
      simp [hz]
  exact_mod_cast h

private theorem snNatCeilShift113_spec (a : Nat) :
    (a : ℝ) ≤ (snNatCeilShift113 a : ℝ) * (2 * (pSNat56 : ℝ) * (pSNat56 : ℝ)) := by
  have h : a ≤ snNatCeilShift113 a * (2 * pSNat56 * pSNat56) := by
    unfold snNatCeilShift113 pSNat56
    simp only [nat_shiftRight_eq_div]
    cases ha : Nat.beq a 0
    · have hpos : 0 < a := by have := nat_beq_f ha; omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [Nat.add_eq, Nat.sub_eq]
      have hdm := Nat.div_add_mod (a - 1) (2 ^ 113)
      have hlt := Nat.mod_lt (a - 1) (Nat.two_pow_pos 113)
      have hp : 2 ^ 113 = 2 * 72057594037927936 * 72057594037927936 := by decide
      rw [hp] at hdm hlt ⊢; omega
    · have hz : a = 0 := nat_beq_t ha
      simp [hz]
  exact_mod_cast h

private theorem snNatFloorShift113_spec (a : Nat) :
    (Nat.shiftRight a 113 : ℝ) * (2 * (pSNat56 : ℝ) * (pSNat56 : ℝ)) ≤ (a : ℝ) := by
  have h : Nat.shiftRight a 113 * (2 * pSNat56 * pSNat56) ≤ a := by
    rw [nat_shiftRight_eq_div]
    have hp : 2 ^ 113 = 2 * pSNat56 * pSNat56 := by decide
    rw [hp]
    exact Nat.div_mul_le_self a _
  exact_mod_cast h

private theorem siLoSN_spec {I : SI} {v : ℝ} (h : V2Sound.siMem I v) :
    (snZ (siLoSN I) : ℝ) / (pSNat56 : ℝ) ≤ v := by
  cases I with
  | zero => simpa [siLoSN, snZ, V2Sound.siMem] using le_of_eq h.symm
  | pos a b => exact h.1
  | neg a b => simpa [siLoSN, snZ, neg_div] using h.1
  | mix a b => simpa [siLoSN, snZ, neg_div] using h.1

private theorem siAbsK_spec {I : SI} {v : ℝ} (h : V2Sound.siMem I v) :
    |v| ≤ (siAbsK I : ℝ) / (pSNat56 : ℝ) := by
  have hpS := V2Sound.pSNat56_pos_R
  cases I with
  | zero => rw [show v = 0 from h]; simp [siAbsK]
  | pos a b =>
    dsimp only [V2Sound.siMem] at h
    have hnonneg : 0 ≤ v := le_trans (div_nonneg (Nat.cast_nonneg a) (le_of_lt hpS)) h.1
    rw [abs_of_nonneg hnonneg]; exact h.2
  | neg a b =>
    dsimp only [V2Sound.siMem] at h
    have hnonpos : v ≤ 0 := le_trans h.2 (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg b) (le_of_lt hpS)))
    have h1 := h.1; rw [neg_div] at h1
    rw [abs_of_nonpos hnonpos]; unfold siAbsK; dsimp only; linarith
  | mix a b =>
    dsimp only [V2Sound.siMem] at h
    rw [abs_le]
    have hsi : siAbsK (.mix a b) = if a.ble b then b else a := by unfold siAbsK; dsimp only; cases a.ble b <;> rfl
    rw [hsi]
    cases hb : Nat.ble a b
    · have hlt : b ≤ a := Nat.le_of_lt (nat_ble_f hb)
      have hcast : (b : ℝ) / (pSNat56 : ℝ) ≤ (a : ℝ) / (pSNat56 : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt) (le_of_lt hpS)
      have h1 := h.1; rw [neg_div] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, neg_div]; exact ⟨by linarith, by linarith [h.2]⟩
    · have hle : a ≤ b := Nat.ble_eq.mp hb
      have hcast : (a : ℝ) / (pSNat56 : ℝ) ≤ (b : ℝ) / (pSNat56 : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (le_of_lt hpS)
      have h1 := h.1; rw [neg_div] at h1
      simp only [↓reduceIte, neg_div]; exact ⟨by linarith, h.2⟩

private theorem siMidRad_spec {I : SI} {v : ℝ} (h : V2Sound.siMem I v) :
    |v - (snZ (siMidRad I).1 : ℝ) / (pSNat56 : ℝ)| ≤ ((siMidRad I).2 : ℝ) / (pSNat56 : ℝ) := by
  have hpS := V2Sound.pSNat56_pos_R
  cases I with
  | zero => rw [show v = 0 from h]; simp [siMidRad, snZ]
  | pos a b =>
    have h1 := mul_le_mul_of_nonneg_right h.1 (le_of_lt hpS)
    have h2 := mul_le_mul_of_nonneg_right h.2 (le_of_lt hpS)
    rw [div_mul_cancel₀ _ (ne_of_gt hpS)] at h1 h2
    simp only [siMidRad, nat_shiftRight_eq_div, Nat.pow_one, snZ, Nat.add_eq, Nat.sub_eq, Int.cast_natCast]
    rw [show v - (((a + b) / 2 : Nat) : ℝ) / (pSNat56 : ℝ) = (v * (pSNat56 : ℝ) - (((a + b) / 2 : Nat) : ℝ)) / (pSNat56 : ℝ) by field_simp,
        abs_div, abs_of_pos hpS]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hpS)
    rw [abs_le]
    have hab : (a : ℝ) ≤ (b : ℝ) := by
      exact (div_le_div_iff_of_pos_right hpS).mp (le_trans h.1 h.2)
    have habN : a ≤ b := by exact_mod_cast hab
    have hL : (a + b) / 2 ≤ a + (b - a + 1) / 2 := by omega
    have hR : b ≤ (a + b) / 2 + (b - a + 1) / 2 := by omega
    have hLR : (((a + b) / 2 : Nat) : ℝ) ≤ (a : ℝ) + (((b - a + 1) / 2 : Nat) : ℝ) := by have := Nat.cast_le (α := ℝ).mpr hL; push_cast at this; linarith
    have hRR : (b : ℝ) ≤ (((a + b) / 2 : Nat) : ℝ) + (((b - a + 1) / 2 : Nat) : ℝ) := by have := Nat.cast_le (α := ℝ).mpr hR; push_cast at this; linarith
    constructor <;> linarith
  | neg a b =>
    have h1 := mul_le_mul_of_nonneg_right h.1 (le_of_lt hpS)
    have h2 := mul_le_mul_of_nonneg_right h.2 (le_of_lt hpS)
    rw [show (-(a : ℝ) / (pSNat56 : ℝ)) * (pSNat56 : ℝ) = -(a : ℝ) by field_simp] at h1
    rw [show (-(b : ℝ) / (pSNat56 : ℝ)) * (pSNat56 : ℝ) = -(b : ℝ) by field_simp] at h2
    simp only [siMidRad, nat_shiftRight_eq_div, Nat.pow_one, snZ, Nat.add_eq, Nat.sub_eq, Int.cast_neg, Int.cast_natCast]
    rw [show v - (-(((a + b + 1) / 2 : Nat) : ℝ)) / (pSNat56 : ℝ) = (v * (pSNat56 : ℝ) - (-(((a + b + 1) / 2 : Nat) : ℝ))) / (pSNat56 : ℝ) by field_simp,
        abs_div, abs_of_pos hpS]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hpS)
    rw [abs_le]
    have hab : (b : ℝ) ≤ (a : ℝ) := by linarith [h1, h2]
    have habN : b ≤ a := by exact_mod_cast hab
    have hL : (a + b + 1) / 2 ≤ b + (a - b + 1) / 2 := by omega
    have hR : a ≤ (a + b + 1) / 2 + (a - b + 1) / 2 := by omega
    have hLR : (((a + b + 1) / 2 : Nat) : ℝ) ≤ (b : ℝ) + (((a - b + 1) / 2 : Nat) : ℝ) := by have := Nat.cast_le (α := ℝ).mpr hL; push_cast at this; linarith
    have hRR : (a : ℝ) ≤ (((a + b + 1) / 2 : Nat) : ℝ) + (((a - b + 1) / 2 : Nat) : ℝ) := by have := Nat.cast_le (α := ℝ).mpr hR; push_cast at this; linarith
    constructor <;> linarith
  | mix a b =>
    have h1 := mul_le_mul_of_nonneg_right h.1 (le_of_lt hpS)
    have h2 := mul_le_mul_of_nonneg_right h.2 (le_of_lt hpS)
    rw [show (-(a : ℝ) / (pSNat56 : ℝ)) * (pSNat56 : ℝ) = -(a : ℝ) by field_simp] at h1
    rw [div_mul_cancel₀ _ (ne_of_gt hpS)] at h2
    rw [show v - (snZ (siMidRad (.mix a b)).1 : ℝ) / (pSNat56 : ℝ) = (v * (pSNat56 : ℝ) - (snZ (siMidRad (.mix a b)).1 : ℝ)) / (pSNat56 : ℝ) by field_simp,
        abs_div, abs_of_pos hpS]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hpS)
    rw [abs_le]
    simp only [siMidRad, nat_shiftRight_eq_div, Nat.pow_one]
    simp only [bool_c_eq_ite]
    cases hb : Nat.ble a b
    · have hlt : b < a := nat_ble_f hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, snZ, Nat.add_eq, Nat.sub_eq, Int.cast_neg, Int.cast_natCast]
      have hL : a ≤ (a - b + 1) / 2 + (a + b + 1) / 2 := by omega
      have hR : b + (a - b + 1) / 2 ≤ (a + b + 1) / 2 := by omega
      have hLR : (a : ℝ) ≤ (((a - b + 1) / 2 : Nat) : ℝ) + (((a + b + 1) / 2 : Nat) : ℝ) := by have := Nat.cast_le (α := ℝ).mpr hL; push_cast at this; linarith
      have hRR : (b : ℝ) + (((a - b + 1) / 2 : Nat) : ℝ) ≤ (((a + b + 1) / 2 : Nat) : ℝ) := by have := Nat.cast_le (α := ℝ).mpr hR; push_cast at this; linarith
      constructor <;> linarith
    · have hle : a ≤ b := Nat.ble_eq.mp hb
      simp only [hb, ↓reduceIte, snZ, Nat.add_eq, Nat.sub_eq, Int.cast_natCast]
      have hL : a + (b - a) / 2 ≤ (a + b + 1) / 2 := by omega
      have hR : b ≤ (b - a) / 2 + (a + b + 1) / 2 := by omega
      have hLR : (a : ℝ) + (((b - a) / 2 : Nat) : ℝ) ≤ (((a + b + 1) / 2 : Nat) : ℝ) := by have := Nat.cast_le (α := ℝ).mpr hL; push_cast at this; linarith
      have hRR : (b : ℝ) ≤ (((b - a) / 2 : Nat) : ℝ) + (((a + b + 1) / 2 : Nat) : ℝ) := by have := Nat.cast_le (α := ℝ).mpr hR; push_cast at this; linarith
      constructor <;> linarith

private theorem snToPosNat?_spec {x : SN} {d : Nat} (h : snToPosNat? x = some d) :
    0 < d ∧ snZ x = (d : ℤ) := by
  cases x with
  | neg _ => cases h
  | pos n =>
    unfold snToPosNat? at h; dsimp only at h
    cases hb : Nat.beq n 0 with
    | true => rw [hb] at h; cases h
    | false =>
      rw [hb] at h; injection h with hd; subst hd
      exact ⟨by have := nat_beq_f hb; omega, rfl⟩

private theorem amgm_pair {hi hj r wi wj : ℝ} (hwi : 0 < wi) (hwj : 0 < wj) (hr : 0 ≤ r) :
    2 * r * |hi * hj| ≤ (r * wj / wi) * hi ^ 2 + (r * wi / wj) * hj ^ 2 := by
  have hsq : 0 ≤ r * (wj * |hi| - wi * |hj|) ^ 2 := mul_nonneg hr (sq_nonneg _)
  have hden : 0 < wi * wj := mul_pos hwi hwj
  rw [abs_mul]
  have hdiff : (r * wj / wi) * hi ^ 2 + (r * wi / wj) * hj ^ 2 - 2 * r * (|hi| * |hj|) =
      r * (wj * |hi| - wi * |hj|) ^ 2 / (wi * wj) := by
    field_simp
    rw [show (wj * |hi| - wi * |hj|) ^ 2 = wj ^ 2 * |hi| ^ 2 - 2 * wi * wj * (|hi| * |hj|) + wi ^ 2 * |hj| ^ 2 by ring, sq_abs, sq_abs]; ring
  linarith [div_nonneg hsq (le_of_lt hden)]

private theorem siNonNeg_of_lo {I : SI} {v : ℝ}
    (h : SI.casesOn I true (fun _ _ => true) (fun a _ => Nat.beq a 0) (fun a _ => Nat.beq a 0) = true)
    (hv : V2Sound.siMem I v) : 0 ≤ v := by
  have hpS := V2Sound.pSNat56_pos_R
  cases I with
  | zero => exact le_of_eq hv.symm
  | pos a b => exact le_trans (div_nonneg (Nat.cast_nonneg a) (le_of_lt hpS)) hv.1
  | neg a b =>
    have ha : a = 0 := nat_beq_t h; subst ha
    have := hv.1; simpa using this
  | mix a b =>
    have ha : a = 0 := nat_beq_t h; subst ha
    simpa using hv.1

private theorem siNonPos_of_hi {I : SI} {v : ℝ}
    (h : SI.casesOn I true (fun _ b => Nat.beq b 0) (fun _ _ => true) (fun _ b => Nat.beq b 0) = true)
    (hv : V2Sound.siMem I v) : v ≤ 0 := by
  have hpS := V2Sound.pSNat56_pos_R
  cases I with
  | zero => exact le_of_eq hv
  | pos a b =>
    have hb : b = 0 := nat_beq_t h; subst hb
    simpa using hv.2
  | neg a b => have h2 := hv.2; rw [neg_div] at h2; linarith [h2, div_nonneg (Nat.cast_nonneg (α := ℝ) b) (le_of_lt hpS)]
  | mix a b =>
    have hb : b = 0 := nat_beq_t h; subst hb
    simpa using hv.2

/-- Pure-`SJet56` monotonicity soundness (replaces `FlatCoreSound.sCheckMonoDir56_sound`). -/
theorem sCheckMonoDir56_sound {b : CBox6} {root : SJet56} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : OxCompact.boxValidB b.lo b.hi = true)
    (hAE : V2Sound.SActiveEncl (mkSBox56 b) b ff root)
    (dim : Fin 6) (toHi : Bool)
    (hchk : sCheckMonoDir56 (mkSBox56 b) root dim toHi = true) :
    ∀ x, V2Sound.boxMemV2 b x →
      ff (Function.update x dim (if toHi then (V2Sound.qrToQ (b.hi dim) : ℝ) else (V2Sound.qrToQ (b.lo dim) : ℝ))) ≤ ff x := by
  have hb := V2Sound.mkSBox56_ok hv
  unfold sCheckMonoDir56 at hchk
  have hpair : (mkSBox56 b).a.get dim = true ∧
      (if toHi then (SI.casesOn ((sPB56 (mkSBox56 b) root).get dim) true (fun _ b => Nat.beq b 0) (fun _ _ => true) (fun _ b => Nat.beq b 0)) else (SI.casesOn ((sPB56 (mkSBox56 b) root).get dim) true (fun _ _ => true) (fun a _ => Nat.beq a 0) (fun a _ => Nat.beq a 0))) = true := by
    revert hchk
    fin_cases dim
    · intro h; dsimp only [Fin.zero_eta, Fin.val_zero, SBoxA.get, SVec6.get] at h ⊢
      cases ha : (mkSBox56 b).a.a0 <;> simp only [ha, bool_c_f, bool_c_t, bool_c_eq_ite] at h ⊢ <;> first | cases h | exact ⟨trivial, h⟩
    · intro h; dsimp only [Fin.mk_one, Fin.val_one, SBoxA.get, SVec6.get] at h ⊢
      cases ha : (mkSBox56 b).a.a1 <;> simp only [ha, bool_c_f, bool_c_t, bool_c_eq_ite] at h ⊢ <;> first | cases h | exact ⟨trivial, h⟩
    · intro h; dsimp only [Fin.reduceFinMk, Fin.val_two, SBoxA.get, SVec6.get] at h ⊢
      cases ha : (mkSBox56 b).a.a2 <;> simp only [ha, bool_c_f, bool_c_t, bool_c_eq_ite] at h ⊢ <;> first | cases h | exact ⟨trivial, h⟩
    · intro h; dsimp only [Fin.reduceFinMk, SBoxA.get, SVec6.get] at h ⊢
      cases ha : (mkSBox56 b).a.a3 <;> simp only [ha, bool_c_f, bool_c_t, bool_c_eq_ite] at h ⊢ <;> first | cases h | exact ⟨trivial, h⟩
    · intro h; dsimp only [Fin.reduceFinMk, SBoxA.get, SVec6.get] at h ⊢
      cases ha : (mkSBox56 b).a.a4 <;> simp only [ha, bool_c_f, bool_c_t, bool_c_eq_ite] at h ⊢ <;> first | cases h | exact ⟨trivial, h⟩
    · intro h; dsimp only [Fin.reduceFinMk, SBoxA.get, SVec6.get] at h ⊢
      cases ha : (mkSBox56 b).a.a5 <;> simp only [ha, bool_c_f, bool_c_t, bool_c_eq_ite] at h ⊢ <;> first | cases h | exact ⟨trivial, h⟩
  obtain ⟨hact, hsign⟩ := hpair
  intro x hx
  set g : ℝ → ℝ := fun t => ff (Function.update x dim t)
  set lo : ℝ := (V2Sound.qrToQ (b.lo dim) : ℝ)
  set hi : ℝ := (V2Sound.qrToQ (b.hi dim) : ℝ)
  have hmem : ∀ t ∈ Set.Icc lo hi, V2Sound.boxMemV2 b (Function.update x dim t) := fun t ht i => by
    by_cases hi' : i = dim
    · subst hi'; simpa using ht
    · simpa [hi'] using hx i
  have hderiv : ∀ t ∈ Set.Icc lo hi, HasDerivAt g (OxCompact.Partial2.partial1 dim ff (Function.update x dim t)) t := by
    intro t ht
    have hD := (hAE.diff2 _ (hmem t ht)).differentiableAt (by norm_num)
    have hupd_eq : (fun s : ℝ => Function.update x dim s) =
        fun s : ℝ => Function.update x dim t + (s - t) • OxCompact.Partial2.coord dim := by
      funext s i; by_cases hi' : i = dim <;> simp [hi', OxCompact.Partial2.coord]
    have hupd : HasDerivAt (fun s : ℝ => Function.update x dim s) (OxCompact.Partial2.coord dim) t := by
      rw [hupd_eq]
      exact (((hasDerivAt_id t).sub_const t).smul_const (OxCompact.Partial2.coord dim) |>.const_add (Function.update x dim t)).congr_deriv (by simp)
    exact hD.hasFDerivAt.comp_hasDerivAt t hupd
  have hcont : ContinuousOn g (Set.Icc lo hi) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiffIoo : DifferentiableOn ℝ g (Set.Ioo lo hi) := fun t ht => (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have hxd : x dim ∈ Set.Icc lo hi := hx dim
  have hgx : g (x dim) = ff x := by simp [g]
  cases toHi
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmono : MonotoneOn g (Set.Icc lo hi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc lo hi) hcont
        (by simpa [interior_Icc] using hdiffIoo)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
          exact siNonNeg_of_lo hsign (V2Sound.sPB56_mem hb hAE (hmem t (Set.Ioo_subset_Icc_self ht)) dim hact))
    rw [← hgx]; exact hmono ⟨le_rfl, le_trans hxd.1 hxd.2⟩ hxd hxd.1
  · simp only [↓reduceIte]
    have hanti : AntitoneOn g (Set.Icc lo hi) :=
      antitoneOn_of_deriv_nonpos (convex_Icc lo hi) hcont
        (by simpa [interior_Icc] using hdiffIoo)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
          exact siNonPos_of_hi hsign (V2Sound.sPB56_mem hb hAE (hmem t (Set.Ioo_subset_Icc_self ht)) dim hact))
    rw [← hgx]; exact hanti hxd ⟨le_trans hxd.1 hxd.2, le_rfl⟩ hxd.2

private theorem sQuadCostOne_bound {act : Bool} {wi : Nat} {gi eii : SI} {off : Nat}
    {h g H offR : ℝ} (hact_f : act = false → h = 0)
    (hh : |h| ≤ (wi : ℝ) / (pSNat56 : ℝ))
    (hg : act = true → V2Sound.siMem gi g)
    (he : act = true → V2Sound.siMem eii H)
    (hoff : offR ≤ (off : ℝ) / (pSNat56 : ℝ)) :
    -((snZ (sQuadCostOne act wi gi eii off) : ℝ) / (pSNat56 : ℝ)) ≤
      h * g + (1 / 2 : ℝ) * (H - offR) * h ^ 2 := by
  have hpS := V2Sound.pSNat56_pos_R
  cases act with
  | false => simp [hact_f rfl, sQuadCostOne, snZero, snZ]
  | true =>
    have hgB : |g| ≤ (siAbsK gi : ℝ) / (pSNat56 : ℝ) := siAbsK_spec (hg rfl)
    have hHlo : (snZ (siLoSN eii) : ℝ) / (pSNat56 : ℝ) ≤ H := siLoSN_spec (he rfl)
    have hhg : -(|h| * ((siAbsK gi : ℝ) / (pSNat56 : ℝ))) ≤ h * g := by
      have h1 := neg_abs_le (h * g); rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left hgB (abs_nonneg h)
      linarith
    have hdiag : (snZ (snSub (siLoSN eii) (.pos off)) : ℝ) / (pSNat56 : ℝ) ≤ H - offR := by
      rw [snZ_sub, Int.cast_sub, sub_div]
      have ho : ((snZ (.pos off) : ℤ) : ℝ) / (pSNat56 : ℝ) = (off : ℝ) / (pSNat56 : ℝ) := by simp [snZ]
      rw [ho]; linarith
    set Gi : ℝ := (siAbsK gi : ℝ)
    set wR : ℝ := (wi : ℝ)
    set P : ℝ := (pSNat56 : ℝ)
    set t : ℝ := |h|
    have ht0 : 0 ≤ t := abs_nonneg h
    have ht1 : t ≤ wR / P := hh
    have ht2 : h ^ 2 = t ^ 2 := (sq_abs h).symm
    have hlow : -(t * (Gi / P)) + (1 / 2 : ℝ) * ((snZ (snSub (siLoSN eii) (.pos off)) : ℝ) / P) * t ^ 2 ≤
        h * g + (1 / 2 : ℝ) * (H - offR) * h ^ 2 := by
      rw [ht2]; nlinarith [sq_nonneg t, hdiag, hhg]
    refine le_trans ?_ hlow
    unfold sQuadCostOne; simp only [bool_c_eq_ite, ↓reduceIte]
    cases hdi : snSub (siLoSN eii) (.pos off) with
    | pos d =>
      rw [hdi] at hlow; dsimp only [sn_c_pos]
      have hdZ : (snZ (.pos d) : ℝ) = (d : ℝ) := by simp [snZ]
      rw [hdZ] at hlow
      cases hdz : Nat.beq d 0 with
      | true =>
        have hd0 : d = 0 := nat_beq_t hdz; subst hd0
        simp only [↓reduceIte, snZ, Int.cast_natCast, Nat.cast_zero, zero_div, mul_zero, add_zero] at hlow ⊢
        have hc := snNatCeilShift56_spec (Nat.mul (siAbsK gi) wi); simp only [Nat.mul_eq, Nat.add_eq] at hc; push_cast at hc
        rw [show t * (Gi / P) = (Gi * t) / P by ring]
        have hmul : Gi * t ≤ Gi * (wR / P) := mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg _)
        have hb1 : Gi * (wR / P) / P ≤ (snNatCeilShift56 (Nat.mul (siAbsK gi) wi) : ℝ) / P := by
          rw [show Gi * (wR / P) / P = (Gi * wR) / (P * P) by ring, div_le_div_iff₀ (mul_pos hpS hpS) hpS]
          have hc' : Gi * wR ≤ (snNatCeilShift56 (Nat.mul (siAbsK gi) wi) : ℝ) * P := hc
          nlinarith [hc', hpS]
        have hd' := div_le_div_of_nonneg_right hmul (le_of_lt hpS)
        have hgoal := le_trans hd' hb1
        have hgoal' : -((snNatCeilShift56 (Nat.mul (siAbsK gi) wi) : ℝ) / P) ≤ -(Gi * t / P) := neg_le_neg hgoal
        simpa [Nat.cast_zero] using hgoal'
      | false =>
        have hdpos : 0 < d := by have := nat_beq_f hdz; omega
        have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hble : Nat.ble (Nat.mul (siAbsK gi) 72057594037927936) (Nat.mul d wi) with
        | true =>
          simp only [↓reduceIte, snZ, Int.cast_natCast]
          have hc := snNatCeilDiv_spec (Nat.mul (siAbsK gi) (siAbsK gi)) (Nat.mul 2 d) (by change 0 < 2 * d; omega); simp only [Nat.mul_eq, Nat.add_eq] at hc; push_cast at hc
          have hcomp : -((Gi * Gi) / (2 * (d : ℝ) * P)) ≤ -(t * (Gi / P)) + (1 / 2 : ℝ) * ((d : ℝ) / P) * t ^ 2 := by
            have : (-(t * (Gi / P)) + (1 / 2 : ℝ) * ((d : ℝ) / P) * t ^ 2) + (Gi * Gi) / (2 * (d : ℝ) * P) =
                ((d : ℝ) * t - Gi) ^ 2 / (2 * (d : ℝ) * P) := by field_simp; ring
            linarith [div_nonneg (sq_nonneg ((d : ℝ) * t - Gi)) (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ) * P)]
          have hcb : (Gi * Gi) / (2 * (d : ℝ) * P) ≤ (snNatCeilDiv (Nat.mul (siAbsK gi) (siAbsK gi)) (Nat.mul 2 d) : ℝ) / P := by
            rw [div_le_div_iff₀ (by positivity) hpS]
            have hcm := mul_le_mul_of_nonneg_right hc (le_of_lt hpS)
            change Gi * Gi ≤ (snNatCeilDiv (Nat.mul (siAbsK gi) (siAbsK gi)) (Nat.mul 2 d) : ℝ) * (2 * (d : ℝ)) at hc
            nlinarith [hc, hpS]
          have hcb' : -((snNatCeilDiv (Nat.mul (siAbsK gi) (siAbsK gi)) (Nat.mul 2 d) : ℝ) / P) ≤ -((Gi * Gi) / (2 * (d : ℝ) * P)) := neg_le_neg hcb
          exact le_trans hcb' hcomp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hgtN : d * wi < siAbsK gi * 72057594037927936 := by
            simpa only [Nat.mul_eq] using nat_ble_f hble
          have hgt : (d : ℝ) * wR < Gi * P := by
            have hcast : (d : ℝ) * (wi : ℝ) < (siAbsK gi : ℝ) * (72057594037927936 : ℝ) := by exact_mod_cast hgtN
            change (d : ℝ) * (wi : ℝ) < (siAbsK gi : ℝ) * (pSNat56 : ℝ); rwa [pSNat56_val]
          have hmin : -(wR / P * (Gi / P)) + (1 / 2 : ℝ) * ((d : ℝ) / P) * (wR / P) ^ 2 ≤
              -(t * (Gi / P)) + (1 / 2 : ℝ) * ((d : ℝ) / P) * t ^ 2 := by
            have hid : (-(t * (Gi / P)) + (1 / 2 : ℝ) * ((d : ℝ) / P) * t ^ 2) -
                (-(wR / P * (Gi / P)) + (1 / 2 : ℝ) * ((d : ℝ) / P) * (wR / P) ^ 2) =
                (wR / P - t) * (Gi / P - (d : ℝ) / (2 * P) * (t + wR / P)) := by field_simp; ring
            have hfac : 0 ≤ Gi / P - (d : ℝ) / (2 * P) * (t + wR / P) := by
              have h1 : (d : ℝ) / (2 * P) * (t + wR / P) ≤ (d : ℝ) / (2 * P) * (2 * (wR / P)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              have h2 : (d : ℝ) / (2 * P) * (2 * (wR / P)) = (d : ℝ) * wR / (P * P) := by field_simp
              have h3 : (d : ℝ) * wR / (P * P) ≤ Gi / P := by rw [div_le_div_iff₀ (mul_pos hpS hpS) hpS]; nlinarith [hgt, hpS]
              linarith
            linarith [mul_nonneg (by linarith : 0 ≤ wR / P - t) hfac]
          rw [snZ_sub]; simp only [snZ, Int.cast_sub, Int.cast_natCast]
          have h1 := snNatCeilShift56_spec (Nat.mul (siAbsK gi) wi); simp only [Nat.mul_eq, Nat.add_eq] at h1; push_cast at h1
          have h2 := snNatFloorShift113_spec (Nat.mul (Nat.mul d wi) wi); simp only [Nat.mul_eq, Nat.add_eq] at h2; push_cast at h2
          have hb1 : wR / P * (Gi / P) ≤ (snNatCeilShift56 (Nat.mul (siAbsK gi) wi) : ℝ) / P := by
            rw [show wR / P * (Gi / P) = (Gi * wR) / (P * P) by ring, div_le_div_iff₀ (mul_pos hpS hpS) hpS]
            have h1' : Gi * wR ≤ (snNatCeilShift56 (Nat.mul (siAbsK gi) wi) : ℝ) * P := h1
            nlinarith [h1', hpS]
          have hb2 : (Nat.shiftRight (Nat.mul (Nat.mul d wi) wi) 113 : ℝ) / P ≤
              (1 / 2 : ℝ) * ((d : ℝ) / P) * (wR / P) ^ 2 := by
            rw [show (1 / 2 : ℝ) * ((d : ℝ) / P) * (wR / P) ^ 2 = ((d : ℝ) * wR * wR) / (2 * P * P * P) by ring,
                div_le_div_iff₀ hpS (by positivity)]
            have h2' : (Nat.shiftRight (Nat.mul (Nat.mul d wi) wi) 113 : ℝ) * (2 * P * P) ≤ (d : ℝ) * wR * wR := h2
            nlinarith [h2', hpS]
          rw [sub_div]; linarith
    | neg d =>
      rw [hdi] at hlow; dsimp only [sn_c_neg]
      have hdZ : (snZ (.neg d) : ℝ) = -(d : ℝ) := by simp [snZ]
      rw [hdZ] at hlow
      simp only [snZ, Int.cast_natCast]
      have h1 := snNatCeilShift56_spec (Nat.mul (siAbsK gi) wi); simp only [Nat.mul_eq, Nat.add_eq] at h1; push_cast at h1
      have h2 := snNatCeilShift113_spec (Nat.mul (Nat.mul d wi) wi); simp only [Nat.mul_eq, Nat.add_eq] at h2; push_cast at h2
      have htb1 : t * (Gi / P) ≤ (snNatCeilShift56 (Nat.mul (siAbsK gi) wi) : ℝ) / P := by
        have htG : t * (Gi / P) ≤ (wR / P) * (Gi / P) := mul_le_mul_of_nonneg_right ht1 (by positivity)
        have hG : (wR / P) * (Gi / P) ≤ (snNatCeilShift56 (Nat.mul (siAbsK gi) wi) : ℝ) / P := by
          rw [show (wR / P) * (Gi / P) = (Gi * wR) / (P * P) by ring, div_le_div_iff₀ (mul_pos hpS hpS) hpS]
          have h1' : Gi * wR ≤ (snNatCeilShift56 (Nat.mul (siAbsK gi) wi) : ℝ) * P := h1
          nlinarith [h1', hpS]
        linarith
      have htb2 : (1 / 2 : ℝ) * ((d : ℝ) / P) * t ^ 2 ≤
          (snNatCeilShift113 (Nat.mul (Nat.mul d wi) wi) : ℝ) / P := by
        have hsq : t ^ 2 ≤ (wR / P) ^ 2 := by nlinarith
        have hmul : (1 / 2 : ℝ) * ((d : ℝ) / P) * t ^ 2 ≤ (1 / 2 : ℝ) * ((d : ℝ) / P) * (wR / P) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have hc : (1 / 2 : ℝ) * ((d : ℝ) / P) * (wR / P) ^ 2 ≤
            (snNatCeilShift113 (Nat.mul (Nat.mul d wi) wi) : ℝ) / P := by
          rw [show (1 / 2 : ℝ) * ((d : ℝ) / P) * (wR / P) ^ 2 = ((d : ℝ) * wR * wR) / (2 * P * P * P) by ring,
              div_le_div_iff₀ (by positivity) hpS]
          have h2' : (d : ℝ) * wR * wR ≤ (snNatCeilShift113 (Nat.mul (Nat.mul d wi) wi) : ℝ) * (2 * P * P) := h2
          have hcm := mul_le_mul_of_nonneg_right h2' (le_of_lt hpS)
          linarith
        linarith
      rw [show ((Nat.add (snNatCeilShift56 (Nat.mul (siAbsK gi) wi)) (snNatCeilShift113 (Nat.mul (Nat.mul d wi) wi)) : Nat) : ℝ) / P = (snNatCeilShift56 (Nat.mul (siAbsK gi) wi) : ℝ) / P + (snNatCeilShift113 (Nat.mul (Nat.mul d wi) wi) : ℝ) / P by simp only [Nat.add_eq, Nat.cast_add, add_div]]
      have hnegd : (1 / 2 : ℝ) * (((-(d : ℤ) : ℤ) : ℝ) / P) * t ^ 2 = -((1 / 2 : ℝ) * ((d : ℝ) / P) * t ^ 2) := by push_cast; ring
      rw [hnegd]
      linarith [htb1, htb2]

private theorem pair_ceil_bound {r wi wj hi hj : ℝ} {rN wiN wjN : Nat}
    (hwi : 0 < wi) (hwj : 0 < wj) (hwiE : wi = (wiN : ℝ)) (hwjE : wj = (wjN : ℝ))
    (hr : 0 ≤ r) (hrE : r = (rN : ℝ) / (pSNat56 : ℝ)) :
    2 * r * |hi * hj| ≤
      ((snNatCeilDiv (Nat.mul rN wjN) wiN : ℝ) / (pSNat56 : ℝ)) * hi ^ 2 +
      ((snNatCeilDiv (Nat.mul rN wiN) wjN : ℝ) / (pSNat56 : ℝ)) * hj ^ 2 := by
  have hpS := V2Sound.pSNat56_pos_R
  have hwiN : 0 < wiN := by rw [hwiE] at hwi; exact_mod_cast hwi
  have hwjN : 0 < wjN := by rw [hwjE] at hwj; exact_mod_cast hwj
  have ham := amgm_pair (hi := hi) (hj := hj) (r := r) hwi hwj hr
  have hc1 := snNatCeilDiv_spec (Nat.mul rN wjN) wiN hwiN; simp only [Nat.mul_eq, Nat.add_eq] at hc1; push_cast at hc1
  have hc2 := snNatCeilDiv_spec (Nat.mul rN wiN) wjN hwjN; simp only [Nat.mul_eq, Nat.add_eq] at hc2; push_cast at hc2
  have h1 : r * wj / wi ≤ (snNatCeilDiv (Nat.mul rN wjN) wiN : ℝ) / (pSNat56 : ℝ) := by
    rw [hrE, hwiE, hwjE, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (mul_pos hpS (by exact_mod_cast hwiN)) hpS]; simp only [Nat.mul_eq] at ⊢; nlinarith [hc1, hpS]
  have h2 : r * wi / wj ≤ (snNatCeilDiv (Nat.mul rN wiN) wjN : ℝ) / (pSNat56 : ℝ) := by
    rw [hrE, hwiE, hwjE, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (mul_pos hpS (by exact_mod_cast hwjN)) hpS]; simp only [Nat.mul_eq] at ⊢; nlinarith [hc2, hpS]
  nlinarith [sq_nonneg hi, sq_nonneg hj]

private theorem off_matrix_lb
    (h : Fin 6 → ℝ) (w : Fin 6 → Nat) (act : Fin 6 → Bool) (r : Fin 6 → Fin 6 → Nat)
    (err : Fin 6 → Fin 6 → ℝ)
    (hact_f : ∀ i, act i = false → h i = 0)
    (hact_w : ∀ i, act i = true → 0 < (w i : ℝ))
    (herr : ∀ i j, i.val > j.val → act i = true → act j = true →
      |err i j| ≤ (r i j : ℝ) / (pSNat56 : ℝ)) :
    -(∑ i : Fin 6, ((if (act i) then (∑ j : Fin 6, if j ≠ i then (snNatCeilDiv (Nat.mul (r (max i j) (min i j)) (w j)) (w i) : ℝ) else 0) else (0 : ℝ)) / (pSNat56 : ℝ)) * (h i) ^ 2) ≤
    2 * (h 1 * h 0 * err 1 0 + h 2 * h 0 * err 2 0 + h 2 * h 1 * err 2 1 +
         h 3 * h 0 * err 3 0 + h 3 * h 1 * err 3 1 + h 3 * h 2 * err 3 2 +
         h 4 * h 0 * err 4 0 + h 4 * h 1 * err 4 1 + h 4 * h 2 * err 4 2 + h 4 * h 3 * err 4 3 +
         h 5 * h 0 * err 5 0 + h 5 * h 1 * err 5 1 + h 5 * h 2 * err 5 2 + h 5 * h 3 * err 5 3 + h 5 * h 4 * err 5 4) := by
  have hpS := V2Sound.pSNat56_pos_R
  have ht : ∀ i j : Fin 6, i.val > j.val →
      -(((if (act i) then ((snNatCeilDiv (Nat.mul (r i j) (w j)) (w i) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ))) * (h i) ^ 2 +
        ((if (act j) then ((snNatCeilDiv (Nat.mul (r i j) (w i)) (w j) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ))) * (h j) ^ 2) ≤
      2 * (h i * h j * err i j) := by
    intro i j hij
    cases hi : act i with
    | false =>
      have hhi := hact_f i hi
      simp only [hhi, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), bool_c_f, zero_add]
      cases hj : act j with
      | false => simp [hact_f j hj]
      | true => simp only [↓reduceIte]; have hnn := mul_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) (snNatCeilDiv (Nat.mul (r i j) (w i)) (w j))) (le_of_lt hpS)) (sq_nonneg (h j)); linarith
    | true =>
      cases hj : act j with
      | false =>
        have hhj := hact_f j hj
        simp only [hhj, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), bool_c_f, add_zero, bool_c_t]
        simp only [if_true]; have hnn := mul_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) (snNatCeilDiv (Nat.mul (r i j) (w j)) (w i))) (le_of_lt hpS)) (sq_nonneg (h i)); linarith
      | true =>
        simp only [↓reduceIte]
        have hp := pair_ceil_bound (hi := h i) (hj := h j) (hact_w i hi) (hact_w j hj) rfl rfl
          (r := (r i j : ℝ) / (pSNat56 : ℝ)) (by positivity) rfl
        have hle : -(h i * h j * err i j) ≤ ((r i j : ℝ) / (pSNat56 : ℝ)) * |h i * h j| := by
          have := abs_le.mp (show |h i * h j * err i j| ≤ |h i * h j| * ((r i j : ℝ) / (pSNat56 : ℝ)) by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (herr i j hij hi hj) (abs_nonneg _))
          linarith
        linarith
  have hsum := add_le_add (add_le_add (add_le_add (ht 1 0 (by decide)) (ht 2 0 (by decide))) (add_le_add (ht 2 1 (by decide)) (ht 3 0 (by decide))))
    (add_le_add (add_le_add (add_le_add (ht 3 1 (by decide)) (ht 3 2 (by decide))) (add_le_add (ht 4 0 (by decide)) (ht 4 1 (by decide))))
      (add_le_add (add_le_add (add_le_add (ht 4 2 (by decide)) (ht 4 3 (by decide))) (add_le_add (ht 5 0 (by decide)) (ht 5 1 (by decide))))
        (add_le_add (add_le_add (ht 5 2 (by decide)) (ht 5 3 (by decide))) (ht 5 4 (by decide)))))
  have hlhs :
      (∑ i : Fin 6, ((if (act i) then (∑ j : Fin 6, if j ≠ i then (snNatCeilDiv (Nat.mul (r (max i j) (min i j)) (w j)) (w i) : ℝ) else 0) else (0 : ℝ)) / (pSNat56 : ℝ)) * (h i) ^ 2) =
      ((if (act 1) then ((snNatCeilDiv (Nat.mul (r 1 0) (w 0)) (w 1) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 1) ^ 2 +
        (if (act 0) then ((snNatCeilDiv (Nat.mul (r 1 0) (w 1)) (w 0) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 0) ^ 2) +
      ((if (act 2) then ((snNatCeilDiv (Nat.mul (r 2 0) (w 0)) (w 2) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 2) ^ 2 +
        (if (act 0) then ((snNatCeilDiv (Nat.mul (r 2 0) (w 2)) (w 0) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 0) ^ 2) +
      (((if (act 2) then ((snNatCeilDiv (Nat.mul (r 2 1) (w 1)) (w 2) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 2) ^ 2 +
          (if (act 1) then ((snNatCeilDiv (Nat.mul (r 2 1) (w 2)) (w 1) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 1) ^ 2) +
        ((if (act 3) then ((snNatCeilDiv (Nat.mul (r 3 0) (w 0)) (w 3) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 3) ^ 2 +
          (if (act 0) then ((snNatCeilDiv (Nat.mul (r 3 0) (w 3)) (w 0) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 0) ^ 2)) +
      (((if (act 3) then ((snNatCeilDiv (Nat.mul (r 3 1) (w 1)) (w 3) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 3) ^ 2 +
          (if (act 1) then ((snNatCeilDiv (Nat.mul (r 3 1) (w 3)) (w 1) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 1) ^ 2) +
        ((if (act 3) then ((snNatCeilDiv (Nat.mul (r 3 2) (w 2)) (w 3) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 3) ^ 2 +
          (if (act 2) then ((snNatCeilDiv (Nat.mul (r 3 2) (w 3)) (w 2) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 2) ^ 2) +
        (((if (act 4) then ((snNatCeilDiv (Nat.mul (r 4 0) (w 0)) (w 4) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 4) ^ 2 +
            (if (act 0) then ((snNatCeilDiv (Nat.mul (r 4 0) (w 4)) (w 0) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 0) ^ 2) +
          ((if (act 4) then ((snNatCeilDiv (Nat.mul (r 4 1) (w 1)) (w 4) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 4) ^ 2 +
            (if (act 1) then ((snNatCeilDiv (Nat.mul (r 4 1) (w 4)) (w 1) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 1) ^ 2))) +
      ((((if (act 4) then ((snNatCeilDiv (Nat.mul (r 4 2) (w 2)) (w 4) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 4) ^ 2 +
            (if (act 2) then ((snNatCeilDiv (Nat.mul (r 4 2) (w 4)) (w 2) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 2) ^ 2) +
          ((if (act 4) then ((snNatCeilDiv (Nat.mul (r 4 3) (w 3)) (w 4) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 4) ^ 2 +
            (if (act 3) then ((snNatCeilDiv (Nat.mul (r 4 3) (w 4)) (w 3) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 3) ^ 2) +
          (((if (act 5) then ((snNatCeilDiv (Nat.mul (r 5 0) (w 0)) (w 5) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 5) ^ 2 +
              (if (act 0) then ((snNatCeilDiv (Nat.mul (r 5 0) (w 5)) (w 0) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 0) ^ 2) +
            ((if (act 5) then ((snNatCeilDiv (Nat.mul (r 5 1) (w 1)) (w 5) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 5) ^ 2 +
              (if (act 1) then ((snNatCeilDiv (Nat.mul (r 5 1) (w 5)) (w 1) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 1) ^ 2))) +
        (((if (act 5) then ((snNatCeilDiv (Nat.mul (r 5 2) (w 2)) (w 5) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 5) ^ 2 +
            (if (act 2) then ((snNatCeilDiv (Nat.mul (r 5 2) (w 5)) (w 2) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 2) ^ 2) +
          ((if (act 5) then ((snNatCeilDiv (Nat.mul (r 5 3) (w 3)) (w 5) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 5) ^ 2 +
            (if (act 3) then ((snNatCeilDiv (Nat.mul (r 5 3) (w 5)) (w 3) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 3) ^ 2) +
          ((if (act 5) then ((snNatCeilDiv (Nat.mul (r 5 4) (w 4)) (w 5) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 5) ^ 2 +
            (if (act 4) then ((snNatCeilDiv (Nat.mul (r 5 4) (w 5)) (w 4) : ℝ) / (pSNat56 : ℝ)) else (0 : ℝ)) * (h 4) ^ 2))) := by
    simp only [Fin.sum_univ_six, ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, ↓reduceIte,
      Fin.isValue, show max (0 : Fin 6) 1 = 1 by decide, show min (0 : Fin 6) 1 = 0 by decide,
      show max (0 : Fin 6) 2 = 2 by decide, show min (0 : Fin 6) 2 = 0 by decide,
      show max (0 : Fin 6) 3 = 3 by decide, show min (0 : Fin 6) 3 = 0 by decide,
      show max (0 : Fin 6) 4 = 4 by decide, show min (0 : Fin 6) 4 = 0 by decide,
      show max (0 : Fin 6) 5 = 5 by decide, show min (0 : Fin 6) 5 = 0 by decide,
      show max (1 : Fin 6) 0 = 1 by decide, show min (1 : Fin 6) 0 = 0 by decide,
      show max (1 : Fin 6) 2 = 2 by decide, show min (1 : Fin 6) 2 = 1 by decide,
      show max (1 : Fin 6) 3 = 3 by decide, show min (1 : Fin 6) 3 = 1 by decide,
      show max (1 : Fin 6) 4 = 4 by decide, show min (1 : Fin 6) 4 = 1 by decide,
      show max (1 : Fin 6) 5 = 5 by decide, show min (1 : Fin 6) 5 = 1 by decide,
      show max (2 : Fin 6) 0 = 2 by decide, show min (2 : Fin 6) 0 = 0 by decide,
      show max (2 : Fin 6) 1 = 2 by decide, show min (2 : Fin 6) 1 = 1 by decide,
      show max (2 : Fin 6) 3 = 3 by decide, show min (2 : Fin 6) 3 = 2 by decide,
      show max (2 : Fin 6) 4 = 4 by decide, show min (2 : Fin 6) 4 = 2 by decide,
      show max (2 : Fin 6) 5 = 5 by decide, show min (2 : Fin 6) 5 = 2 by decide,
      show max (3 : Fin 6) 0 = 3 by decide, show min (3 : Fin 6) 0 = 0 by decide,
      show max (3 : Fin 6) 1 = 3 by decide, show min (3 : Fin 6) 1 = 1 by decide,
      show max (3 : Fin 6) 2 = 3 by decide, show min (3 : Fin 6) 2 = 2 by decide,
      show max (3 : Fin 6) 4 = 4 by decide, show min (3 : Fin 6) 4 = 3 by decide,
      show max (3 : Fin 6) 5 = 5 by decide, show min (3 : Fin 6) 5 = 3 by decide,
      show max (4 : Fin 6) 0 = 4 by decide, show min (4 : Fin 6) 0 = 0 by decide,
      show max (4 : Fin 6) 1 = 4 by decide, show min (4 : Fin 6) 1 = 1 by decide,
      show max (4 : Fin 6) 2 = 4 by decide, show min (4 : Fin 6) 2 = 2 by decide,
      show max (4 : Fin 6) 3 = 4 by decide, show min (4 : Fin 6) 3 = 3 by decide,
      show max (4 : Fin 6) 5 = 5 by decide, show min (4 : Fin 6) 5 = 4 by decide,
      show max (5 : Fin 6) 0 = 5 by decide, show min (5 : Fin 6) 0 = 0 by decide,
      show max (5 : Fin 6) 1 = 5 by decide, show min (5 : Fin 6) 1 = 1 by decide,
      show max (5 : Fin 6) 2 = 5 by decide, show min (5 : Fin 6) 2 = 2 by decide,
      show max (5 : Fin 6) 3 = 5 by decide, show min (5 : Fin 6) 3 = 3 by decide,
      show max (5 : Fin 6) 4 = 5 by decide, show min (5 : Fin 6) 4 = 4 by decide]
    have hite_div : ∀ (b : Bool) (x : ℝ), (if b = true then x else 0) / (pSNat56 : ℝ) = if b = true then x / (pSNat56 : ℝ) else 0 := fun b x => by cases b <;> simp
    have hite_add : ∀ (b : Bool) (x y : ℝ), (if b = true then x + y else 0) = (if b = true then x else 0) + (if b = true then y else 0) := fun b x y => by cases b <;> simp
    simp only [Fin.reduceEq, not_false_eq_true, if_true, hite_add, hite_div, add_div, add_mul, zero_div, zero_mul, add_zero, zero_add]; ring
  linarith

/-- Pure-`SJet56` Gershgorin quadratic leaf soundness (replaces `FlatCoreSound.sCheckQuadCert56_pos`). -/
theorem sCheckQuadCert56_pos {b : CBox6} {root : SJet56} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : OxCompact.boxValidB b.lo b.hi = true)
    (hAE : V2Sound.SActiveEncl (mkSBox56 b) b ff root)
    (hchk : sCheckQuadCert56 (mkSBox56 b) root = true) :
    ∀ x, V2Sound.boxMemV2 b x → 0 < ff x := by
  have hb := V2Sound.mkSBox56_ok hv
  set box := mkSBox56 b
  unfold sCheckQuadCert56 at hchk
  cases hval : root.val with
  | zero | neg _ _ | mix _ _ => rw [hval] at hchk; cases hchk
  | pos vLo vHi =>
    rw [hval] at hchk; dsimp (config := { zeta := false }) only at hchk
    set g : SVec6 := SJet56.casesOn root (fun _ => sVecZeroN) (fun _ g => g) (fun _ g _ => g)
    set e : SHess6 := SJet56.casesOn root (fun _ => sHessZero) (fun _ _ => sHessZero) (fun _ _ e => e)
    have hg_eq : ∀ i : Fin 6, g.get i = root.getG i := fun i => by cases root <;> fin_cases i <;> rfl
    have he_eq : ∀ i j : Fin 6, e.get i j = root.getE i j := fun i j => by cases root <;> fin_cases i <;> fin_cases j <;> rfl
    have hr3_eq : (e.r3.getD sRow3Zero) = Option.casesOn e.r3 sRow3Zero (fun r => r) := by cases e.r3 <;> rfl
    have hr4_eq : (e.r4.getD sRow4Zero) = Option.casesOn e.r4 sRow4Zero (fun r => r) := by cases e.r4 <;> rfl
    have hr5_eq : (e.r5.getD sRow5Zero) = Option.casesOn e.r5 sRow5Zero (fun r => r) := by cases e.r5 <;> rfl
    intro x hx
    set c := V2Sound.boxMidV2 b
    obtain ⟨ξ, hξ, hTaylor⟩ := OxCompact.Partial2.taylorN_exact_point (D := {y | V2Sound.boxMemV2 b y}) (V2Sound.sBoxOk_mid_mem hb)
      (fun y hy t ht => V2Sound.sBoxOk_convex hb hy t ht) hAE.diff2 hx
    set h : Fin 6 → ℝ := fun i => x i - c i
    set P : ℝ := (pSNat56 : ℝ)
    have hpS : 0 < P := V2Sound.pSNat56_pos_R
    have hvLo : (vLo : ℝ) / P ≤ ff c := by have := hAE.v_mem; rw [hval] at this; exact this.1
    have hact_f : ∀ i : Fin 6, box.a.get i = false → h i = 0 :=
      fun i hi => V2Sound.sBoxOk_inactive_delta_zero hb hx hi
    have hact_w : ∀ i : Fin 6, box.a.get i = true → 0 < (box.w.get i : ℝ) := by
      intro i hi; rw [hb.a_eq, decide_eq_true_eq] at hi; exact_mod_cast hi
    let rMat (i j : Fin 6) : Nat := (if (box.a.get i) then ((if (box.a.get j) then (siAbsK (e.get i j)) else 0)) else 0)
    let offNat (i : Fin 6) : Nat :=
      (if (box.a.get i) then (∑ j : Fin 6, if j ≠ i then snNatCeilDiv (Nat.mul (rMat (max i j) (min i j)) (box.w.get j)) (box.w.get i) else 0) else 0)
    have hmat := off_matrix_lb h box.w.get box.a.get rMat (fun i j => OxCompact.Partial2.partial2 j i ff ξ) hact_f hact_w
      (fun i j _ hi hj => by
        simp only [rMat, hi, hj, ↓reduceIte]
        exact siAbsK_spec (by rw [he_eq i j]; exact hAE.e_mem i j hi hj ξ hξ))
    have hoff_eq : ∀ i : Fin 6,
        (if (box.a.get i) then (∑ j : Fin 6, if j ≠ i then (snNatCeilDiv (Nat.mul (rMat (max i j) (min i j)) (box.w.get j)) (box.w.get i) : ℝ) else 0) else (0 : ℝ)) / P =
        (offNat i : ℝ) / P := by
      intro i; unfold offNat; cases box.a.get i <;> simp
    have hsym_p2 : ∀ i j : Fin 6, OxCompact.Partial2.partial2 j i ff ξ = OxCompact.Partial2.partial2 i j ff ξ :=
      fun i j => OxCompact.Partial2.partial2_comm (hAE.diff2 ξ hξ) j i
    have hexp : ∑ i : Fin 6, ∑ j : Fin 6, h i * h j * OxCompact.Partial2.partial2 j i ff ξ =
        (∑ i : Fin 6, OxCompact.Partial2.partial2 i i ff ξ * (h i) ^ 2) +
        2 * (h 1 * h 0 * OxCompact.Partial2.partial2 0 1 ff ξ + h 2 * h 0 * OxCompact.Partial2.partial2 0 2 ff ξ +
             h 2 * h 1 * OxCompact.Partial2.partial2 1 2 ff ξ + h 3 * h 0 * OxCompact.Partial2.partial2 0 3 ff ξ +
             h 3 * h 1 * OxCompact.Partial2.partial2 1 3 ff ξ + h 3 * h 2 * OxCompact.Partial2.partial2 2 3 ff ξ +
             h 4 * h 0 * OxCompact.Partial2.partial2 0 4 ff ξ + h 4 * h 1 * OxCompact.Partial2.partial2 1 4 ff ξ +
             h 4 * h 2 * OxCompact.Partial2.partial2 2 4 ff ξ + h 4 * h 3 * OxCompact.Partial2.partial2 3 4 ff ξ +
             h 5 * h 0 * OxCompact.Partial2.partial2 0 5 ff ξ + h 5 * h 1 * OxCompact.Partial2.partial2 1 5 ff ξ +
             h 5 * h 2 * OxCompact.Partial2.partial2 2 5 ff ξ + h 5 * h 3 * OxCompact.Partial2.partial2 3 5 ff ξ +
             h 5 * h 4 * OxCompact.Partial2.partial2 4 5 ff ξ) := by
      simp only [Fin.sum_univ_six, hsym_p2 1 0, hsym_p2 2 0, hsym_p2 2 1, hsym_p2 3 0, hsym_p2 3 1, hsym_p2 3 2,
        hsym_p2 4 0, hsym_p2 4 1, hsym_p2 4 2, hsym_p2 4 3, hsym_p2 5 0, hsym_p2 5 1, hsym_p2 5 2, hsym_p2 5 3, hsym_p2 5 4]
      ring
    have hsum_c : -(∑ i : Fin 6, (snZ (sQuadCostOne (box.a.get i) (box.w.get i) (g.get i) (e.get i i) (offNat i)) : ℝ)) / P ≤
        ∑ i : Fin 6, (h i * OxCompact.Partial2.partial1 i ff c +
          (1 / 2 : ℝ) * (OxCompact.Partial2.partial2 i i ff ξ - (offNat i : ℝ) / P) * (h i) ^ 2) := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => by
        exact sQuadCostOne_bound (hact_f i) (V2Sound.sBoxOk_delta_bound hb hx i)
          (fun hi => by rw [hg_eq i]; exact hAE.g_mem i hi)
          (fun hi => by rw [he_eq i i]; exact hAE.e_mem i i hi hi ξ hξ) le_rfl
    have hsum_ge :
        ∑ i : Fin 6, (h i * OxCompact.Partial2.partial1 i ff c +
          (1 / 2 : ℝ) * (OxCompact.Partial2.partial2 i i ff ξ - (offNat i : ℝ) / P) * (h i) ^ 2) ≤
        (∑ i : Fin 6, h i * OxCompact.Partial2.partial1 i ff c) +
          (1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, h i * h j * OxCompact.Partial2.partial2 j i ff ξ := by
      rw [Finset.sum_add_distrib, hexp]
      have hd : ∑ i : Fin 6, (1 / 2 : ℝ) * (OxCompact.Partial2.partial2 i i ff ξ - (offNat i : ℝ) / P) * (h i) ^ 2 =
          (1 / 2 : ℝ) * ((∑ i : Fin 6, OxCompact.Partial2.partial2 i i ff ξ * (h i) ^ 2) -
            ∑ i : Fin 6, ((offNat i : ℝ) / P) * (h i) ^ 2) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hd]
      have hmat' : -(∑ i : Fin 6, ((offNat i : ℝ) / P) * (h i) ^ 2) ≤ 2 * (h 1 * h 0 * OxCompact.Partial2.partial2 0 1 ff ξ + h 2 * h 0 * OxCompact.Partial2.partial2 0 2 ff ξ + h 2 * h 1 * OxCompact.Partial2.partial2 1 2 ff ξ + h 3 * h 0 * OxCompact.Partial2.partial2 0 3 ff ξ + h 3 * h 1 * OxCompact.Partial2.partial2 1 3 ff ξ + h 3 * h 2 * OxCompact.Partial2.partial2 2 3 ff ξ + h 4 * h 0 * OxCompact.Partial2.partial2 0 4 ff ξ + h 4 * h 1 * OxCompact.Partial2.partial2 1 4 ff ξ + h 4 * h 2 * OxCompact.Partial2.partial2 2 4 ff ξ + h 4 * h 3 * OxCompact.Partial2.partial2 3 4 ff ξ + h 5 * h 0 * OxCompact.Partial2.partial2 0 5 ff ξ + h 5 * h 1 * OxCompact.Partial2.partial2 1 5 ff ξ + h 5 * h 2 * OxCompact.Partial2.partial2 2 5 ff ξ + h 5 * h 3 * OxCompact.Partial2.partial2 3 5 ff ξ + h 5 * h 4 * OxCompact.Partial2.partial2 4 5 ff ξ) := by simpa only [hoff_eq, P] using hmat
      linarith
    have hoff_match : ∀ i : Fin 6, offNat i =
      match i.val with
      | 0 => (if box.a.a0 then (Nat.add (Nat.add (Nat.add (Nat.add
          (snNatCeilDiv (Nat.mul (rMat 1 0) box.w.w1) box.w.w0) (snNatCeilDiv (Nat.mul (rMat 2 0) box.w.w2) box.w.w0))
          (snNatCeilDiv (Nat.mul (rMat 3 0) box.w.w3) box.w.w0)) (snNatCeilDiv (Nat.mul (rMat 4 0) box.w.w4) box.w.w0))
          (snNatCeilDiv (Nat.mul (rMat 5 0) box.w.w5) box.w.w0)) else 0)
      | 1 => (if box.a.a1 then (Nat.add (Nat.add (Nat.add (Nat.add
          (snNatCeilDiv (Nat.mul (rMat 1 0) box.w.w0) box.w.w1) (snNatCeilDiv (Nat.mul (rMat 2 1) box.w.w2) box.w.w1))
          (snNatCeilDiv (Nat.mul (rMat 3 1) box.w.w3) box.w.w1)) (snNatCeilDiv (Nat.mul (rMat 4 1) box.w.w4) box.w.w1))
          (snNatCeilDiv (Nat.mul (rMat 5 1) box.w.w5) box.w.w1)) else 0)
      | 2 => (if box.a.a2 then (Nat.add (Nat.add (Nat.add (Nat.add
          (snNatCeilDiv (Nat.mul (rMat 2 0) box.w.w0) box.w.w2) (snNatCeilDiv (Nat.mul (rMat 2 1) box.w.w1) box.w.w2))
          (snNatCeilDiv (Nat.mul (rMat 3 2) box.w.w3) box.w.w2)) (snNatCeilDiv (Nat.mul (rMat 4 2) box.w.w4) box.w.w2))
          (snNatCeilDiv (Nat.mul (rMat 5 2) box.w.w5) box.w.w2)) else 0)
      | 3 => (if box.a.a3 then (Nat.add (Nat.add (Nat.add (Nat.add
          (snNatCeilDiv (Nat.mul (rMat 3 0) box.w.w0) box.w.w3) (snNatCeilDiv (Nat.mul (rMat 3 1) box.w.w1) box.w.w3))
          (snNatCeilDiv (Nat.mul (rMat 3 2) box.w.w2) box.w.w3)) (snNatCeilDiv (Nat.mul (rMat 4 3) box.w.w4) box.w.w3))
          (snNatCeilDiv (Nat.mul (rMat 5 3) box.w.w5) box.w.w3)) else 0)
      | 4 => (if box.a.a4 then (Nat.add (Nat.add (Nat.add (Nat.add
          (snNatCeilDiv (Nat.mul (rMat 4 0) box.w.w0) box.w.w4) (snNatCeilDiv (Nat.mul (rMat 4 1) box.w.w1) box.w.w4))
          (snNatCeilDiv (Nat.mul (rMat 4 2) box.w.w2) box.w.w4)) (snNatCeilDiv (Nat.mul (rMat 4 3) box.w.w3) box.w.w4))
          (snNatCeilDiv (Nat.mul (rMat 5 4) box.w.w5) box.w.w4)) else 0)
      | _ => (if box.a.a5 then (Nat.add (Nat.add (Nat.add (Nat.add
          (snNatCeilDiv (Nat.mul (rMat 5 0) box.w.w0) box.w.w5) (snNatCeilDiv (Nat.mul (rMat 5 1) box.w.w1) box.w.w5))
          (snNatCeilDiv (Nat.mul (rMat 5 2) box.w.w2) box.w.w5)) (snNatCeilDiv (Nat.mul (rMat 5 3) box.w.w3) box.w.w5))
          (snNatCeilDiv (Nat.mul (rMat 5 4) box.w.w4) box.w.w5)) else 0) := by
      intro i; fin_cases i <;> (unfold offNat; simp [Fin.sum_univ_six, SBoxA.get, SBoxW.get, Nat.add_assoc])
    set c0 := sQuadCostOne box.a.a0 box.w.w0 g.p0 e.r012.e00 (offNat 0)
    set c1 := sQuadCostOne box.a.a1 box.w.w1 g.p1 e.r012.e11 (offNat 1)
    set c2 := sQuadCostOne box.a.a2 box.w.w2 g.p2 e.r012.e22 (offNat 2)
    set c3 := sQuadCostOne box.a.a3 box.w.w3 g.p3 (e.r3.getD sRow3Zero).e33 (offNat 3)
    set c4 := sQuadCostOne box.a.a4 box.w.w4 g.p4 (e.r4.getD sRow4Zero).e44 (offNat 4)
    set c5 := sQuadCostOne box.a.a5 box.w.w5 g.p5 (e.r5.getD sRow5Zero).e55 (offNat 5)
    have hsum_sn : snZ (snAdd (snAdd (snAdd c0 c1) (snAdd c2 c3)) (snAdd c4 c5)) < (vLo : ℤ) := by
      have hchk' : SN.casesOn (snAdd (snAdd (snAdd c0 c1) (snAdd c2 c3)) (snAdd c4 c5))
          (fun tot => Nat.ble (Nat.add tot (Nat.succ Nat.zero)) vLo)
          (fun tot => (if (Nat.beq tot Nat.zero) then (Nat.ble (Nat.succ Nat.zero) vLo) else true)) = true := by
        have h0 := hoff_match 0; have h1 := hoff_match 1; have h2 := hoff_match 2
        have h3 := hoff_match 3; have h4 := hoff_match 4; have h5 := hoff_match 5
        dsimp only [c0, c1, c2, c3, c4, c5]
        rw [h0, h1, h2, h3, h4, h5]
        simp only [show (0 : Fin 6).val = 0 from rfl, show (1 : Fin 6).val = 1 from rfl,
          show (2 : Fin 6).val = 2 from rfl, show (3 : Fin 6).val = 3 from rfl,
          show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl]
        dsimp only [rMat, SBoxA.get, SBoxW.get]
        rw [show e.get 1 0 = e.r012.e10 from rfl, show e.get 2 0 = e.r012.e20 from rfl,
            show e.get 2 1 = e.r012.e21 from rfl, show e.get 3 0 = (e.r3.getD sRow3Zero).e30 from rfl,
            show e.get 3 1 = (e.r3.getD sRow3Zero).e31 from rfl, show e.get 3 2 = (e.r3.getD sRow3Zero).e32 from rfl,
            show e.get 4 0 = (e.r4.getD sRow4Zero).e40 from rfl, show e.get 4 1 = (e.r4.getD sRow4Zero).e41 from rfl,
            show e.get 4 2 = (e.r4.getD sRow4Zero).e42 from rfl, show e.get 4 3 = (e.r4.getD sRow4Zero).e43 from rfl,
            show e.get 5 0 = (e.r5.getD sRow5Zero).e50 from rfl, show e.get 5 1 = (e.r5.getD sRow5Zero).e51 from rfl,
            show e.get 5 2 = (e.r5.getD sRow5Zero).e52 from rfl, show e.get 5 3 = (e.r5.getD sRow5Zero).e53 from rfl,
            show e.get 5 4 = (e.r5.getD sRow5Zero).e54 from rfl]
        simp only [hr3_eq, hr4_eq, hr5_eq]
        dsimp only [g, e]
        simp only [Nat.zero_eq, bool_c_eq_ite] at hchk ⊢
        exact hchk
      cases hs : snAdd (snAdd (snAdd c0 c1) (snAdd c2 c3)) (snAdd c4 c5) with
      | pos tot => rw [hs] at hchk'; dsimp only at hchk'; rw [Nat.ble_eq] at hchk'; simp only [snZ, Nat.add_eq, Nat.succ_eq_add_one, Nat.zero_eq] at hchk' ⊢; omega
      | neg tot =>
        rw [hs] at hchk'; dsimp only at hchk'; simp only [snZ]
        cases htz : Nat.beq tot 0 with
        | true => rw [htz] at hchk'; simp only [↓reduceIte, Nat.ble_eq, Nat.succ_eq_add_one, Nat.zero_eq] at hchk'; omega
        | false => have := nat_beq_f htz; omega
    have hltR : (∑ i : Fin 6, (snZ (sQuadCostOne (box.a.get i) (box.w.get i) (g.get i) (e.get i i) (offNat i)) : ℝ)) < (vLo : ℝ) := by
      simp only [snZ_add] at hsum_sn
      have hR : ((snZ c0 + snZ c1 + (snZ c2 + snZ c3) + (snZ c4 + snZ c5) : ℤ) : ℝ) < (vLo : ℝ) := by exact_mod_cast hsum_sn
      have he0 : e.get 0 0 = e.r012.e00 := rfl
      have he1 : e.get 1 1 = e.r012.e11 := rfl
      have he2 : e.get 2 2 = e.r012.e22 := rfl
      have he3 : e.get 3 3 = (e.r3.getD sRow3Zero).e33 := rfl
      have he4 : e.get 4 4 = (e.r4.getD sRow4Zero).e44 := rfl
      have he5 : e.get 5 5 = (e.r5.getD sRow5Zero).e55 := rfl
      rw [Fin.sum_univ_six]; simp only [SBoxA.get, SBoxW.get, SVec6.get, he0, he1, he2, he3, he4, he5]
      simp only [c0, c1, c2, c3, c4, c5] at hR; push_cast at hR; linarith
    have hltD := div_lt_div_of_pos_right hltR hpS
    have hT : ff x = ff c + ((∑ i : Fin 6, h i * OxCompact.Partial2.partial1 i ff c) +
        (1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, h i * h j * OxCompact.Partial2.partial2 j i ff ξ) := by
      rw [hTaylor]; ring
    have hsc := le_trans hsum_c hsum_ge; rw [neg_div] at hsc; rw [hT]; linarith

private theorem ldl_expand (h : Fin 6 → ℝ) (D : Fin 6 → ℝ) (L : Fin 6 → Fin 6 → ℝ) :
    let z (k : Fin 6) : ℝ := h k + ∑ i : Fin 6, if i.val > k.val then L i k * h i else 0
    ∑ k : Fin 6, D k * (z k) ^ 2 =
      (D 0 * (h 0) ^ 2 +
       (L 1 0 * L 1 0 * D 0 + D 1) * (h 1) ^ 2 +
       (L 2 0 * L 2 0 * D 0 + L 2 1 * L 2 1 * D 1 + D 2) * (h 2) ^ 2 +
       (L 3 0 * L 3 0 * D 0 + L 3 1 * L 3 1 * D 1 + L 3 2 * L 3 2 * D 2 + D 3) * (h 3) ^ 2 +
       (L 4 0 * L 4 0 * D 0 + L 4 1 * L 4 1 * D 1 + L 4 2 * L 4 2 * D 2 + L 4 3 * L 4 3 * D 3 + D 4) * (h 4) ^ 2 +
       (L 5 0 * L 5 0 * D 0 + L 5 1 * L 5 1 * D 1 + L 5 2 * L 5 2 * D 2 + L 5 3 * L 5 3 * D 3 + L 5 4 * L 5 4 * D 4 + D 5) * (h 5) ^ 2) +
      2 * (h 1 * h 0 * (L 1 0 * D 0) +
           h 2 * h 0 * (L 2 0 * D 0) +
           h 2 * h 1 * (L 2 0 * L 1 0 * D 0 + L 2 1 * D 1) +
           h 3 * h 0 * (L 3 0 * D 0) +
           h 3 * h 1 * (L 3 0 * L 1 0 * D 0 + L 3 1 * D 1) +
           h 3 * h 2 * (L 3 0 * L 2 0 * D 0 + L 3 1 * L 2 1 * D 1 + L 3 2 * D 2) +
           h 4 * h 0 * (L 4 0 * D 0) +
           h 4 * h 1 * (L 4 0 * L 1 0 * D 0 + L 4 1 * D 1) +
           h 4 * h 2 * (L 4 0 * L 2 0 * D 0 + L 4 1 * L 2 1 * D 1 + L 4 2 * D 2) +
           h 4 * h 3 * (L 4 0 * L 3 0 * D 0 + L 4 1 * L 3 1 * D 1 + L 4 2 * L 3 2 * D 2 + L 4 3 * D 3) +
           h 5 * h 0 * (L 5 0 * D 0) +
           h 5 * h 1 * (L 5 0 * L 1 0 * D 0 + L 5 1 * D 1) +
           h 5 * h 2 * (L 5 0 * L 2 0 * D 0 + L 5 1 * L 2 1 * D 1 + L 5 2 * D 2) +
           h 5 * h 3 * (L 5 0 * L 3 0 * D 0 + L 5 1 * L 3 1 * D 1 + L 5 2 * L 3 2 * D 2 + L 5 3 * D 3) +
           h 5 * h 4 * (L 5 0 * L 4 0 * D 0 + L 5 1 * L 4 1 * D 1 + L 5 2 * L 4 2 * D 2 + L 5 3 * L 4 3 * D 3 + L 5 4 * D 4)) := by
  dsimp only
  simp only [Fin.sum_univ_six, Fin.isValue, gt_iff_lt,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
    show ¬ (0 < 0) by decide, show ¬ (1 < 0) by decide, show ¬ (2 < 0) by decide,
    show ¬ (3 < 0) by decide, show ¬ (4 < 0) by decide, show ¬ (5 < 0) by decide,
    show (0 < 1) by decide, show (0 < 2) by decide, show (0 < 3) by decide, show (0 < 4) by decide, show (0 < 5) by decide,
    show (1 < 2) by decide, show (1 < 3) by decide, show (1 < 4) by decide, show (1 < 5) by decide,
    show (2 < 3) by decide, show (2 < 4) by decide, show (2 < 5) by decide,
    show (3 < 4) by decide, show (3 < 5) by decide, show (4 < 5) by decide,
    show ¬ (1 < 1) by decide, show ¬ (2 < 1) by decide, show ¬ (3 < 1) by decide, show ¬ (4 < 1) by decide, show ¬ (5 < 1) by decide,
    show ¬ (2 < 2) by decide, show ¬ (3 < 2) by decide, show ¬ (4 < 2) by decide, show ¬ (5 < 2) by decide,
    show ¬ (3 < 3) by decide, show ¬ (4 < 3) by decide, show ¬ (5 < 3) by decide,
    show ¬ (4 < 4) by decide, show ¬ (5 < 4) by decide, show ¬ (5 < 5) by decide, ↓reduceIte]
  ring

private theorem sqC_bound (l : SN) (d : Nat) :
    ((snZ l : ℝ) / 268435456) * ((snZ l : ℝ) / 268435456) * ((d : ℝ) / (pSNat56 : ℝ)) ≤
    (snNatCeilShift56 (Nat.mul (Nat.mul (snAbs l) (snAbs l)) d) : ℝ) / (pSNat56 : ℝ) := by
  have hpS := V2Sound.pSNat56_pos_R
  have hPQ : (268435456 : ℝ) * 268435456 = (pSNat56 : ℝ) := by norm_num [pSNat56]
  have hc := snNatCeilShift56_spec (Nat.mul (Nat.mul (snAbs l) (snAbs l)) d); simp only [Nat.mul_eq, Nat.add_eq] at hc; push_cast at hc
  rw [snAbs_cast] at hc
  have hsq : |(snZ l : ℝ)| * |(snZ l : ℝ)| = (snZ l : ℝ) * (snZ l : ℝ) := by rw [← sq, ← sq, sq_abs]
  rw [hsq] at hc
  rw [show ((snZ l : ℝ) / 268435456) * ((snZ l : ℝ) / 268435456) * ((d : ℝ) / (pSNat56 : ℝ)) =
        ((snZ l : ℝ) * (snZ l : ℝ) * (d : ℝ)) / ((pSNat56 : ℝ) * (pSNat56 : ℝ)) by rw [← hPQ]; ring,
      div_le_div_iff₀ (mul_pos hpS hpS) hpS]
  simp only [Nat.mul_eq]
  have := mul_le_mul_of_nonneg_right hc (le_of_lt hpS); linarith

private theorem fcL_bound (l : SN) (d : Nat) :
    (snZ (snFloorCeil28 (snMulNat l d)).1 : ℝ) / (pSNat56 : ℝ) ≤ ((snZ l : ℝ) / 268435456) * ((d : ℝ) / (pSNat56 : ℝ)) ∧
    ((snZ l : ℝ) / 268435456) * ((d : ℝ) / (pSNat56 : ℝ)) ≤ (snZ (snFloorCeil28 (snMulNat l d)).2 : ℝ) / (pSNat56 : ℝ) := by
  have hpS := V2Sound.pSNat56_pos_R
  have h := snFloorCeil28_spec (snMulNat l d); rw [snZ_mulNat] at h; push_cast at h
  constructor <;> [rw [div_le_iff₀ hpS]; rw [le_div_iff₀ hpS]] <;>
    (have : ((snZ l : ℝ) / 268435456) * ((d : ℝ) / (pSNat56 : ℝ)) * (pSNat56 : ℝ) = (snZ l : ℝ) * (d : ℝ) / 268435456 := by field_simp
     rw [this]; linarith)

private theorem fcT_bound (l1 l2 : SN) (d : Nat) :
    (snZ (snFloorCeil56 (snMulNat (snMul l1 l2) d)).1 : ℝ) / (pSNat56 : ℝ) ≤
      ((snZ l1 : ℝ) / 268435456) * ((snZ l2 : ℝ) / 268435456) * ((d : ℝ) / (pSNat56 : ℝ)) ∧
    ((snZ l1 : ℝ) / 268435456) * ((snZ l2 : ℝ) / 268435456) * ((d : ℝ) / (pSNat56 : ℝ)) ≤
      (snZ (snFloorCeil56 (snMulNat (snMul l1 l2) d)).2 : ℝ) / (pSNat56 : ℝ) := by
  have hpS := V2Sound.pSNat56_pos_R
  have hPQ : (268435456 : ℝ) * 268435456 = (pSNat56 : ℝ) := by norm_num [pSNat56]
  have h := snFloorCeil56_spec (snMulNat (snMul l1 l2) d); rw [snZ_mulNat, snZ_mul] at h; push_cast at h
  have heq : ((snZ l1 : ℝ) / 268435456) * ((snZ l2 : ℝ) / 268435456) * ((d : ℝ) / (pSNat56 : ℝ)) * (pSNat56 : ℝ) =
      (snZ l1 : ℝ) * (snZ l2 : ℝ) * (d : ℝ) / (pSNat56 : ℝ) := by
    rw [show ((snZ l1 : ℝ) / 268435456) * ((snZ l2 : ℝ) / 268435456) = ((snZ l1 : ℝ) * (snZ l2 : ℝ)) / (pSNat56 : ℝ) by rw [← hPQ]; ring]
    field_simp
  exact ⟨by rw [div_le_iff₀ hpS, heq]; exact (le_div_iff₀ hpS).mpr h.1,
         by rw [le_div_iff₀ hpS, heq]; exact (div_le_iff₀ hpS).mpr h.2⟩

private theorem mOff_sum_eq (act : Fin 6 → Bool) (w : Fin 6 → Nat) (r : Fin 6 → Fin 6 → Nat) (i : Fin 6) :
    (if act i then ∑ j : Fin 6, if j ≠ i then snNatCeilDiv (Nat.mul (r (max i j) (min i j)) (w j)) (w i) else 0 else 0) =
      match i.val with
      | 0 => (if (act 0) then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul (r 1 0) (w 1)) (w 0)) (snNatCeilDiv (Nat.mul (r 2 0) (w 2)) (w 0))) (snNatCeilDiv (Nat.mul (r 3 0) (w 3)) (w 0))) (snNatCeilDiv (Nat.mul (r 4 0) (w 4)) (w 0))) (snNatCeilDiv (Nat.mul (r 5 0) (w 5)) (w 0))) else 0)
      | 1 => (if (act 1) then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul (r 1 0) (w 0)) (w 1)) (snNatCeilDiv (Nat.mul (r 2 1) (w 2)) (w 1))) (snNatCeilDiv (Nat.mul (r 3 1) (w 3)) (w 1))) (snNatCeilDiv (Nat.mul (r 4 1) (w 4)) (w 1))) (snNatCeilDiv (Nat.mul (r 5 1) (w 5)) (w 1))) else 0)
      | 2 => (if (act 2) then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul (r 2 0) (w 0)) (w 2)) (snNatCeilDiv (Nat.mul (r 2 1) (w 1)) (w 2))) (snNatCeilDiv (Nat.mul (r 3 2) (w 3)) (w 2))) (snNatCeilDiv (Nat.mul (r 4 2) (w 4)) (w 2))) (snNatCeilDiv (Nat.mul (r 5 2) (w 5)) (w 2))) else 0)
      | 3 => (if (act 3) then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul (r 3 0) (w 0)) (w 3)) (snNatCeilDiv (Nat.mul (r 3 1) (w 1)) (w 3))) (snNatCeilDiv (Nat.mul (r 3 2) (w 2)) (w 3))) (snNatCeilDiv (Nat.mul (r 4 3) (w 4)) (w 3))) (snNatCeilDiv (Nat.mul (r 5 3) (w 5)) (w 3))) else 0)
      | 4 => (if (act 4) then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul (r 4 0) (w 0)) (w 4)) (snNatCeilDiv (Nat.mul (r 4 1) (w 1)) (w 4))) (snNatCeilDiv (Nat.mul (r 4 2) (w 2)) (w 4))) (snNatCeilDiv (Nat.mul (r 4 3) (w 3)) (w 4))) (snNatCeilDiv (Nat.mul (r 5 4) (w 5)) (w 4))) else 0)
      | _ => (if (act 5) then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul (r 5 0) (w 0)) (w 5)) (snNatCeilDiv (Nat.mul (r 5 1) (w 1)) (w 5))) (snNatCeilDiv (Nat.mul (r 5 2) (w 2)) (w 5))) (snNatCeilDiv (Nat.mul (r 5 3) (w 3)) (w 5))) (snNatCeilDiv (Nat.mul (r 5 4) (w 4)) (w 5))) else 0) := by
  fin_cases i <;> (simp [Fin.sum_univ_six, Nat.add_assoc])

private theorem sCholUnpack (vLo : Nat) (act0 act1 act2 act3 act4 act5 : Bool)
    (w0 w1 w2 w3 w4 w5 lam0 lam1 lam2 lam3 lam4 lam5 : Nat)
    (a00 a11 a22 a33 a44 a55 a10 a20 a21 a30 a31 a32 a40 a41 a42 a43 a50 a51 a52 a53 a54 : SN)
    (g0 g1 g2 g3 g4 g5 : SN) (rg0 rg1 rg2 rg3 rg4 rg5 : Nat)
    (h : (Option.casesOn (Bool.casesOn act0 (some (Nat.succ Nat.zero)) (snToPosNat? a00) : Option Nat) false fun d0 =>
      let l10 : SN := Bool.casesOn act0 snZero (Bool.casesOn act1 snZero (snFloorDivPos (snMulNat a10 268435456) d0))
      let l20 : SN := Bool.casesOn act0 snZero (Bool.casesOn act2 snZero (snFloorDivPos (snMulNat a20 268435456) d0))
      let l30 : SN := Bool.casesOn act0 snZero (Bool.casesOn act3 snZero (snFloorDivPos (snMulNat a30 268435456) d0))
      let l40 : SN := Bool.casesOn act0 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat a40 268435456) d0))
      let l50 : SN := Bool.casesOn act0 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat a50 268435456) d0))
      let d1s : SN := Bool.casesOn act1 (.pos (Nat.succ Nat.zero)) (snSub a11 (Bool.casesOn act0 snZero (snSubT l10 l10 d0)))
      Option.casesOn (Bool.casesOn act1 (some (Nat.succ Nat.zero)) (snToPosNat? d1s) : Option Nat) false fun d1 =>
        let l21 : SN := Bool.casesOn act1 snZero (Bool.casesOn act2 snZero (snFloorDivPos (snMulNat (snSub a21 (Bool.casesOn act0 snZero (snSubT l20 l10 d0))) 268435456) d1))
        let l31 : SN := Bool.casesOn act1 snZero (Bool.casesOn act3 snZero (snFloorDivPos (snMulNat (snSub a31 (Bool.casesOn act0 snZero (snSubT l30 l10 d0))) 268435456) d1))
        let l41 : SN := Bool.casesOn act1 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat (snSub a41 (Bool.casesOn act0 snZero (snSubT l40 l10 d0))) 268435456) d1))
        let l51 : SN := Bool.casesOn act1 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub a51 (Bool.casesOn act0 snZero (snSubT l50 l10 d0))) 268435456) d1))
        let d2s : SN := Bool.casesOn act2 (.pos (Nat.succ Nat.zero)) (snSub (snSub a22 (Bool.casesOn act0 snZero (snSubT l20 l20 d0))) (Bool.casesOn act1 snZero (snSubT l21 l21 d1)))
        Option.casesOn (Bool.casesOn act2 (some (Nat.succ Nat.zero)) (snToPosNat? d2s) : Option Nat) false fun d2 =>
          let l32 : SN := Bool.casesOn act2 snZero (Bool.casesOn act3 snZero (snFloorDivPos (snMulNat (snSub (snSub a32 (Bool.casesOn act0 snZero (snSubT l30 l20 d0))) (Bool.casesOn act1 snZero (snSubT l31 l21 d1))) 268435456) d2))
          let l42 : SN := Bool.casesOn act2 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat (snSub (snSub a42 (Bool.casesOn act0 snZero (snSubT l40 l20 d0))) (Bool.casesOn act1 snZero (snSubT l41 l21 d1))) 268435456) d2))
          let l52 : SN := Bool.casesOn act2 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub (snSub a52 (Bool.casesOn act0 snZero (snSubT l50 l20 d0))) (Bool.casesOn act1 snZero (snSubT l51 l21 d1))) 268435456) d2))
          let d3s : SN := Bool.casesOn act3 (.pos (Nat.succ Nat.zero)) (snSub (snSub (snSub a33 (Bool.casesOn act0 snZero (snSubT l30 l30 d0))) (Bool.casesOn act1 snZero (snSubT l31 l31 d1))) (Bool.casesOn act2 snZero (snSubT l32 l32 d2)))
          Option.casesOn (Bool.casesOn act3 (some (Nat.succ Nat.zero)) (snToPosNat? d3s) : Option Nat) false fun d3 =>
            let l43 : SN := Bool.casesOn act3 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat (snSub (snSub (snSub a43 (Bool.casesOn act0 snZero (snSubT l40 l30 d0))) (Bool.casesOn act1 snZero (snSubT l41 l31 d1))) (Bool.casesOn act2 snZero (snSubT l42 l32 d2))) 268435456) d3))
            let l53 : SN := Bool.casesOn act3 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub (snSub (snSub a53 (Bool.casesOn act0 snZero (snSubT l50 l30 d0))) (Bool.casesOn act1 snZero (snSubT l51 l31 d1))) (Bool.casesOn act2 snZero (snSubT l52 l32 d2))) 268435456) d3))
            let d4s : SN := Bool.casesOn act4 (.pos (Nat.succ Nat.zero)) (snSub (snSub (snSub (snSub a44 (Bool.casesOn act0 snZero (snSubT l40 l40 d0))) (Bool.casesOn act1 snZero (snSubT l41 l41 d1))) (Bool.casesOn act2 snZero (snSubT l42 l42 d2))) (Bool.casesOn act3 snZero (snSubT l43 l43 d3)))
            Option.casesOn (Bool.casesOn act4 (some (Nat.succ Nat.zero)) (snToPosNat? d4s) : Option Nat) false fun d4 =>
              let l54 : SN := Bool.casesOn act4 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub (snSub (snSub (snSub a54 (Bool.casesOn act0 snZero (snSubT l50 l40 d0))) (Bool.casesOn act1 snZero (snSubT l51 l41 d1))) (Bool.casesOn act2 snZero (snSubT l52 l42 d2))) (Bool.casesOn act3 snZero (snSubT l53 l43 d3))) 268435456) d4))
              let d5s : SN := Bool.casesOn act5 (.pos (Nat.succ Nat.zero)) (snSub (snSub (snSub (snSub (snSub a55 (Bool.casesOn act0 snZero (snSubT l50 l50 d0))) (Bool.casesOn act1 snZero (snSubT l51 l51 d1))) (Bool.casesOn act2 snZero (snSubT l52 l52 d2))) (Bool.casesOn act3 snZero (snSubT l53 l53 d3))) (Bool.casesOn act4 snZero (snSubT l54 l54 d4)))
              Option.casesOn (Bool.casesOn act5 (some (Nat.succ Nat.zero)) (snToPosNat? d5s) : Option Nat) false fun d5 =>
                let q10 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act1 (snZero, snZero) (snFloorCeil28 (snMul l10 g0)))
                let y1 : SN := Bool.casesOn act1 snZero (snSub g1 q10.1)
                let q20 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act2 (snZero, snZero) (snFloorCeil28 (snMul l20 g0)))
                let q21 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act2 (snZero, snZero) (snFloorCeil28 (snMul l21 y1)))
                let y2 : SN := Bool.casesOn act2 snZero (snSub (snSub g2 q20.1) q21.1)
                let q30 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act3 (snZero, snZero) (snFloorCeil28 (snMul l30 g0)))
                let q31 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act3 (snZero, snZero) (snFloorCeil28 (snMul l31 y1)))
                let q32 : SN × SN := Bool.casesOn act2 (snZero, snZero) (Bool.casesOn act3 (snZero, snZero) (snFloorCeil28 (snMul l32 y2)))
                let y3 : SN := Bool.casesOn act3 snZero (snSub (snSub (snSub g3 q30.1) q31.1) q32.1)
                let q40 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l40 g0)))
                let q41 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l41 y1)))
                let q42 : SN × SN := Bool.casesOn act2 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l42 y2)))
                let q43 : SN × SN := Bool.casesOn act3 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l43 y3)))
                let y4 : SN := Bool.casesOn act4 snZero (snSub (snSub (snSub (snSub g4 q40.1) q41.1) q42.1) q43.1)
                let q50 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l50 g0)))
                let q51 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l51 y1)))
                let q52 : SN × SN := Bool.casesOn act2 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l52 y2)))
                let q53 : SN × SN := Bool.casesOn act3 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l53 y3)))
                let q54 : SN × SN := Bool.casesOn act4 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l54 y4)))
                let y5 : SN := Bool.casesOn act5 snZero (snSub (snSub (snSub (snSub (snSub g5 q50.1) q51.1) q52.1) q53.1) q54.1)
                sCholCheckCosts vLo act0 act1 act2 act3 act4 act5 w0 w1 w2 w3 w4 w5
                  lam0 lam1 lam2 lam3 lam4 lam5 a00 a11 a22 a33 a44 a55
                  a10 a20 a21 a30 a31 a32 a40 a41 a42 a43 a50 a51 a52 a53 a54
                  g0 g1 g2 g3 g4 g5 rg0 rg1 rg2 rg3 rg4 rg5 d0 d1 d2 d3 d4 d5
                  l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54
                  y1 y2 y3 y4 y5
                  q10.1 q10.2 q20.1 q20.2 q21.1 q21.2 q30.1 q30.2 q31.1 q31.2 q32.1 q32.2
                  q40.1 q40.2 q41.1 q41.2 q42.1 q42.2 q43.1 q43.2
                  q50.1 q50.2 q51.1 q51.2 q52.1 q52.2 q53.1 q53.2 q54.1 q54.2) = true) :
    ∃ (d0 d1 d2 d3 d4 d5 : Nat)
      (l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54 : SN)
      (y1 y2 y3 y4 y5 : SN)
      (q10 q20 q21 q30 q31 q32 q40 q41 q42 q43 q50 q51 q52 q53 q54 : SN × SN),
      (act0 = true → 0 < d0) ∧ (act1 = true → 0 < d1) ∧ (act2 = true → 0 < d2) ∧
      (act3 = true → 0 < d3) ∧ (act4 = true → 0 < d4) ∧ (act5 = true → 0 < d5) ∧
      (act0 = false ∨ act1 = false → l10 = snZero) ∧ (act0 = false ∨ act2 = false → l20 = snZero) ∧
      (act1 = false ∨ act2 = false → l21 = snZero) ∧ (act0 = false ∨ act3 = false → l30 = snZero) ∧
      (act1 = false ∨ act3 = false → l31 = snZero) ∧ (act2 = false ∨ act3 = false → l32 = snZero) ∧
      (act0 = false ∨ act4 = false → l40 = snZero) ∧ (act1 = false ∨ act4 = false → l41 = snZero) ∧
      (act2 = false ∨ act4 = false → l42 = snZero) ∧ (act3 = false ∨ act4 = false → l43 = snZero) ∧
      (act0 = false ∨ act5 = false → l50 = snZero) ∧ (act1 = false ∨ act5 = false → l51 = snZero) ∧
      (act2 = false ∨ act5 = false → l52 = snZero) ∧ (act3 = false ∨ act5 = false → l53 = snZero) ∧
      (act4 = false ∨ act5 = false → l54 = snZero) ∧
      (act1 = true → act0 = true → q10 = snFloorCeil28 (snMul l10 g0)) ∧ (act1 = true → act0 = false → q10 = (snZero, snZero)) ∧
      (act2 = true → act0 = true → q20 = snFloorCeil28 (snMul l20 g0)) ∧ (act2 = true → act0 = false → q20 = (snZero, snZero)) ∧
      (act2 = true → act1 = true → q21 = snFloorCeil28 (snMul l21 y1)) ∧ (act2 = true → act1 = false → q21 = (snZero, snZero)) ∧
      (act3 = true → act0 = true → q30 = snFloorCeil28 (snMul l30 g0)) ∧ (act3 = true → act0 = false → q30 = (snZero, snZero)) ∧
      (act3 = true → act1 = true → q31 = snFloorCeil28 (snMul l31 y1)) ∧ (act3 = true → act1 = false → q31 = (snZero, snZero)) ∧
      (act3 = true → act2 = true → q32 = snFloorCeil28 (snMul l32 y2)) ∧ (act3 = true → act2 = false → q32 = (snZero, snZero)) ∧
      (act4 = true → act0 = true → q40 = snFloorCeil28 (snMul l40 g0)) ∧ (act4 = true → act0 = false → q40 = (snZero, snZero)) ∧
      (act4 = true → act1 = true → q41 = snFloorCeil28 (snMul l41 y1)) ∧ (act4 = true → act1 = false → q41 = (snZero, snZero)) ∧
      (act4 = true → act2 = true → q42 = snFloorCeil28 (snMul l42 y2)) ∧ (act4 = true → act2 = false → q42 = (snZero, snZero)) ∧
      (act4 = true → act3 = true → q43 = snFloorCeil28 (snMul l43 y3)) ∧ (act4 = true → act3 = false → q43 = (snZero, snZero)) ∧
      (act5 = true → act0 = true → q50 = snFloorCeil28 (snMul l50 g0)) ∧ (act5 = true → act0 = false → q50 = (snZero, snZero)) ∧
      (act5 = true → act1 = true → q51 = snFloorCeil28 (snMul l51 y1)) ∧ (act5 = true → act1 = false → q51 = (snZero, snZero)) ∧
      (act5 = true → act2 = true → q52 = snFloorCeil28 (snMul l52 y2)) ∧ (act5 = true → act2 = false → q52 = (snZero, snZero)) ∧
      (act5 = true → act3 = true → q53 = snFloorCeil28 (snMul l53 y3)) ∧ (act5 = true → act3 = false → q53 = (snZero, snZero)) ∧
      (act5 = true → act4 = true → q54 = snFloorCeil28 (snMul l54 y4)) ∧ (act5 = true → act4 = false → q54 = (snZero, snZero)) ∧
      sCholCheckCosts vLo act0 act1 act2 act3 act4 act5 w0 w1 w2 w3 w4 w5
        lam0 lam1 lam2 lam3 lam4 lam5 a00 a11 a22 a33 a44 a55
        a10 a20 a21 a30 a31 a32 a40 a41 a42 a43 a50 a51 a52 a53 a54
        g0 g1 g2 g3 g4 g5 rg0 rg1 rg2 rg3 rg4 rg5 d0 d1 d2 d3 d4 d5
        l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54
        y1 y2 y3 y4 y5
        q10.1 q10.2 q20.1 q20.2 q21.1 q21.2 q30.1 q30.2 q31.1 q31.2 q32.1 q32.2
        q40.1 q40.2 q41.1 q41.2 q42.1 q42.2 q43.1 q43.2
        q50.1 q50.2 q51.1 q51.2 q52.1 q52.2 q53.1 q53.2 q54.1 q54.2 = true := by
  have hstep : ∀ {f : Bool} {x : SN} {k : Nat → Bool},
      Option.casesOn (Bool.casesOn f (some (Nat.succ Nat.zero)) (snToPosNat? x)) false k = true →
      ∃ d : Nat, (f = true → 0 < d) ∧ k d = true := by
    intro f x k hk
    cases f
    · simp only [bool_c_f] at hk; exact ⟨1, (fun hf => by cases hf), hk⟩
    · simp only [bool_c_t] at hk
      cases hopt : snToPosNat? x with
      | none => rw [hopt] at hk; cases hk
      | some d => rw [hopt] at hk; exact ⟨d, fun _ => (snToPosNat?_spec hopt).1, hk⟩
  obtain ⟨d0, hd0, h⟩ := hstep h
  let l10 : SN := Bool.casesOn act0 snZero (Bool.casesOn act1 snZero (snFloorDivPos (snMulNat a10 268435456) d0))
  let l20 : SN := Bool.casesOn act0 snZero (Bool.casesOn act2 snZero (snFloorDivPos (snMulNat a20 268435456) d0))
  let l30 : SN := Bool.casesOn act0 snZero (Bool.casesOn act3 snZero (snFloorDivPos (snMulNat a30 268435456) d0))
  let l40 : SN := Bool.casesOn act0 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat a40 268435456) d0))
  let l50 : SN := Bool.casesOn act0 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat a50 268435456) d0))
  obtain ⟨d1, hd1, h⟩ := hstep h
  let l21 : SN := Bool.casesOn act1 snZero (Bool.casesOn act2 snZero (snFloorDivPos (snMulNat (snSub a21 (Bool.casesOn act0 snZero (snSubT l20 l10 d0))) 268435456) d1))
  let l31 : SN := Bool.casesOn act1 snZero (Bool.casesOn act3 snZero (snFloorDivPos (snMulNat (snSub a31 (Bool.casesOn act0 snZero (snSubT l30 l10 d0))) 268435456) d1))
  let l41 : SN := Bool.casesOn act1 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat (snSub a41 (Bool.casesOn act0 snZero (snSubT l40 l10 d0))) 268435456) d1))
  let l51 : SN := Bool.casesOn act1 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub a51 (Bool.casesOn act0 snZero (snSubT l50 l10 d0))) 268435456) d1))
  obtain ⟨d2, hd2, h⟩ := hstep h
  let l32 : SN := Bool.casesOn act2 snZero (Bool.casesOn act3 snZero (snFloorDivPos (snMulNat (snSub (snSub a32 (Bool.casesOn act0 snZero (snSubT l30 l20 d0))) (Bool.casesOn act1 snZero (snSubT l31 l21 d1))) 268435456) d2))
  let l42 : SN := Bool.casesOn act2 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat (snSub (snSub a42 (Bool.casesOn act0 snZero (snSubT l40 l20 d0))) (Bool.casesOn act1 snZero (snSubT l41 l21 d1))) 268435456) d2))
  let l52 : SN := Bool.casesOn act2 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub (snSub a52 (Bool.casesOn act0 snZero (snSubT l50 l20 d0))) (Bool.casesOn act1 snZero (snSubT l51 l21 d1))) 268435456) d2))
  obtain ⟨d3, hd3, h⟩ := hstep h
  let l43 : SN := Bool.casesOn act3 snZero (Bool.casesOn act4 snZero (snFloorDivPos (snMulNat (snSub (snSub (snSub a43 (Bool.casesOn act0 snZero (snSubT l40 l30 d0))) (Bool.casesOn act1 snZero (snSubT l41 l31 d1))) (Bool.casesOn act2 snZero (snSubT l42 l32 d2))) 268435456) d3))
  let l53 : SN := Bool.casesOn act3 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub (snSub (snSub a53 (Bool.casesOn act0 snZero (snSubT l50 l30 d0))) (Bool.casesOn act1 snZero (snSubT l51 l31 d1))) (Bool.casesOn act2 snZero (snSubT l52 l32 d2))) 268435456) d3))
  obtain ⟨d4, hd4, h⟩ := hstep h
  let l54 : SN := Bool.casesOn act4 snZero (Bool.casesOn act5 snZero (snFloorDivPos (snMulNat (snSub (snSub (snSub (snSub a54 (Bool.casesOn act0 snZero (snSubT l50 l40 d0))) (Bool.casesOn act1 snZero (snSubT l51 l41 d1))) (Bool.casesOn act2 snZero (snSubT l52 l42 d2))) (Bool.casesOn act3 snZero (snSubT l53 l43 d3))) 268435456) d4))
  obtain ⟨d5, hd5, h⟩ := hstep h
  let q10 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act1 (snZero, snZero) (snFloorCeil28 (snMul l10 g0)))
  let y1 : SN := Bool.casesOn act1 snZero (snSub g1 q10.1)
  let q20 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act2 (snZero, snZero) (snFloorCeil28 (snMul l20 g0)))
  let q21 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act2 (snZero, snZero) (snFloorCeil28 (snMul l21 y1)))
  let y2 : SN := Bool.casesOn act2 snZero (snSub (snSub g2 q20.1) q21.1)
  let q30 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act3 (snZero, snZero) (snFloorCeil28 (snMul l30 g0)))
  let q31 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act3 (snZero, snZero) (snFloorCeil28 (snMul l31 y1)))
  let q32 : SN × SN := Bool.casesOn act2 (snZero, snZero) (Bool.casesOn act3 (snZero, snZero) (snFloorCeil28 (snMul l32 y2)))
  let y3 : SN := Bool.casesOn act3 snZero (snSub (snSub (snSub g3 q30.1) q31.1) q32.1)
  let q40 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l40 g0)))
  let q41 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l41 y1)))
  let q42 : SN × SN := Bool.casesOn act2 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l42 y2)))
  let q43 : SN × SN := Bool.casesOn act3 (snZero, snZero) (Bool.casesOn act4 (snZero, snZero) (snFloorCeil28 (snMul l43 y3)))
  let y4 : SN := Bool.casesOn act4 snZero (snSub (snSub (snSub (snSub g4 q40.1) q41.1) q42.1) q43.1)
  let q50 : SN × SN := Bool.casesOn act0 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l50 g0)))
  let q51 : SN × SN := Bool.casesOn act1 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l51 y1)))
  let q52 : SN × SN := Bool.casesOn act2 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l52 y2)))
  let q53 : SN × SN := Bool.casesOn act3 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l53 y3)))
  let q54 : SN × SN := Bool.casesOn act4 (snZero, snZero) (Bool.casesOn act5 (snZero, snZero) (snFloorCeil28 (snMul l54 y4)))
  let y5 : SN := Bool.casesOn act5 snZero (snSub (snSub (snSub (snSub (snSub g5 q50.1) q51.1) q52.1) q53.1) q54.1)
  refine ⟨d0, d1, d2, d3, d4, d5,
    l10, l20, l21, l30, l31, l32, l40, l41, l42, l43, l50, l51, l52, l53, l54,
    y1, y2, y3, y4, y5,
    q10, q20, q21, q30, q31, q32, q40, q41, q42, q43, q50, q51, q52, q53, q54,
    hd0, hd1, hd2, hd3, hd4, hd5,
    by rintro (hf | hf) <;> simp only [l10, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self], by rintro (hf | hf) <;> simp only [l20, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self],
    by rintro (hf | hf) <;> simp only [l21, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self], by rintro (hf | hf) <;> simp only [l30, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self],
    by rintro (hf | hf) <;> simp only [l31, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self], by rintro (hf | hf) <;> simp only [l32, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self],
    by rintro (hf | hf) <;> simp only [l40, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self], by rintro (hf | hf) <;> simp only [l41, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self],
    by rintro (hf | hf) <;> simp only [l42, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self], by rintro (hf | hf) <;> simp only [l43, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self],
    by rintro (hf | hf) <;> simp only [l50, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self], by rintro (hf | hf) <;> simp only [l51, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self],
    by rintro (hf | hf) <;> simp only [l52, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self], by rintro (hf | hf) <;> simp only [l53, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self],
    by rintro (hf | hf) <;> simp only [l54, hf, bool_c_f, bool_c_eq_ite, Bool.false_eq_true, ↓reduceIte, ite_self],
    fun ha hb => by simp only [q10, ha, hb, bool_c_t], fun _ hb => by simp only [q10, hb, bool_c_f],
    fun ha hb => by simp only [q20, ha, hb, bool_c_t], fun _ hb => by simp only [q20, hb, bool_c_f],
    fun ha hb => by simp only [q21, ha, hb, bool_c_t], fun _ hb => by simp only [q21, hb, bool_c_f],
    fun ha hb => by simp only [q30, ha, hb, bool_c_t], fun _ hb => by simp only [q30, hb, bool_c_f],
    fun ha hb => by simp only [q31, ha, hb, bool_c_t], fun _ hb => by simp only [q31, hb, bool_c_f],
    fun ha hb => by simp only [q32, ha, hb, bool_c_t], fun _ hb => by simp only [q32, hb, bool_c_f],
    fun ha hb => by simp only [q40, ha, hb, bool_c_t], fun _ hb => by simp only [q40, hb, bool_c_f],
    fun ha hb => by simp only [q41, ha, hb, bool_c_t], fun _ hb => by simp only [q41, hb, bool_c_f],
    fun ha hb => by simp only [q42, ha, hb, bool_c_t], fun _ hb => by simp only [q42, hb, bool_c_f],
    fun ha hb => by simp only [q43, ha, hb, bool_c_t], fun _ hb => by simp only [q43, hb, bool_c_f],
    fun ha hb => by simp only [q50, ha, hb, bool_c_t], fun _ hb => by simp only [q50, hb, bool_c_f],
    fun ha hb => by simp only [q51, ha, hb, bool_c_t], fun _ hb => by simp only [q51, hb, bool_c_f],
    fun ha hb => by simp only [q52, ha, hb, bool_c_t], fun _ hb => by simp only [q52, hb, bool_c_f],
    fun ha hb => by simp only [q53, ha, hb, bool_c_t], fun _ hb => by simp only [q53, hb, bool_c_f],
    fun ha hb => by simp only [q54, ha, hb, bool_c_t], fun _ hb => by simp only [q54, hb, bool_c_f],
    h⟩

set_option maxHeartbeats 1200000 in
/-- Pure-`SJet56` dual Cholesky leaf soundness (replaces `FlatCoreSound.sCheckDualChol56_pos`). -/
theorem sCheckDualChol56_pos {b : CBox6} {root : SJet56} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : OxCompact.boxValidB b.lo b.hi = true)
    (hAE : V2Sound.SActiveEncl (mkSBox56 b) b ff root)
    (lam1024 : Fin 6 → Nat)
    (hchk : sCheckDualChol56 (mkSBox56 b) root lam1024 = true) :
    ∀ x, V2Sound.boxMemV2 b x → 0 < ff x := by
  have hb := V2Sound.mkSBox56_ok hv
  set box := mkSBox56 b
  unfold sCheckDualChol56 at hchk
  cases hval : root.val with
  | zero | neg _ _ | mix _ _ => rw [hval] at hchk; cases hchk
  | pos vLo vHi =>
    rw [hval] at hchk; dsimp (config := { zeta := false }) only at hchk
    set g : SVec6 := SJet56.casesOn root (fun _ => sVecZeroN) (fun _ g => g) (fun _ g _ => g)
    set e : SHess6 := SJet56.casesOn root (fun _ => sHessZero) (fun _ _ => sHessZero) (fun _ _ e => e)
    have hg_eq : ∀ i : Fin 6, g.get i = root.getG i := fun i => by cases root <;> fin_cases i <;> rfl
    have he_eq : ∀ i j : Fin 6, e.get i j = root.getE i j := fun i j => by cases root <;> fin_cases i <;> fin_cases j <;> rfl
    have hr3_eq : (e.r3.getD sRow3Zero) = Option.casesOn e.r3 sRow3Zero (fun r => r) := by cases e.r3 <;> rfl
    have hr4_eq : (e.r4.getD sRow4Zero) = Option.casesOn e.r4 sRow4Zero (fun r => r) := by cases e.r4 <;> rfl
    have hr5_eq : (e.r5.getD sRow5Zero) = Option.casesOn e.r5 sRow5Zero (fun r => r) := by cases e.r5 <;> rfl
    -- Generalize all let-bound values cleanly
    let act := box.a.get
    let w := box.w.get
    let lam (i : Fin 6) : Nat := Nat.mul (lam1024 i) 70368744177664
    let pMR (i j : Fin 6) : SN × Nat := (if (act i) then ((if (act j) then (siMidRad (e.get i j)) else (snZero, 0))) else (snZero, 0))
    let aOff (i j : Fin 6) : SN := (pMR i j).1
    let hr (i j : Fin 6) : Nat := (pMR i j).2
    let off (i : Fin 6) : Nat := (if (act i) then (∑ j : Fin 6, if j ≠ i then snNatCeilDiv (Nat.mul (hr (max i j) (min i j)) (w j)) (w i) else 0) else 0)
    let aDiag (i : Fin 6) : SN := (if (act i) then (snAdd (snSub (siLoSN (e.get i i)) (.pos (off i))) (.pos (lam i))) else snZero)
    let gp (i : Fin 6) := (if (act i) then (siMidRad (g.get i)) else (snZero, 0))
    have hoff_eq : ∀ i : Fin 6, off i =
      match i.val with
      | 0 => (if box.a.a0 then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul (hr 1 0) box.w.w1) box.w.w0) (snNatCeilDiv (Nat.mul (hr 2 0) box.w.w2) box.w.w0)) (snNatCeilDiv (Nat.mul (hr 3 0) box.w.w3) box.w.w0)) (snNatCeilDiv (Nat.mul (hr 4 0) box.w.w4) box.w.w0)) (snNatCeilDiv (Nat.mul (hr 5 0) box.w.w5) box.w.w0)) else 0)
      | 1 => (if box.a.a1 then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul (hr 1 0) box.w.w0) box.w.w1) (snNatCeilDiv (Nat.mul (hr 2 1) box.w.w2) box.w.w1)) (snNatCeilDiv (Nat.mul (hr 3 1) box.w.w3) box.w.w1)) (snNatCeilDiv (Nat.mul (hr 4 1) box.w.w4) box.w.w1)) (snNatCeilDiv (Nat.mul (hr 5 1) box.w.w5) box.w.w1)) else 0)
      | 2 => (if box.a.a2 then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul (hr 2 0) box.w.w0) box.w.w2) (snNatCeilDiv (Nat.mul (hr 2 1) box.w.w1) box.w.w2)) (snNatCeilDiv (Nat.mul (hr 3 2) box.w.w3) box.w.w2)) (snNatCeilDiv (Nat.mul (hr 4 2) box.w.w4) box.w.w2)) (snNatCeilDiv (Nat.mul (hr 5 2) box.w.w5) box.w.w2)) else 0)
      | 3 => (if box.a.a3 then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul (hr 3 0) box.w.w0) box.w.w3) (snNatCeilDiv (Nat.mul (hr 3 1) box.w.w1) box.w.w3)) (snNatCeilDiv (Nat.mul (hr 3 2) box.w.w2) box.w.w3)) (snNatCeilDiv (Nat.mul (hr 4 3) box.w.w4) box.w.w3)) (snNatCeilDiv (Nat.mul (hr 5 3) box.w.w5) box.w.w3)) else 0)
      | 4 => (if box.a.a4 then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul (hr 4 0) box.w.w0) box.w.w4) (snNatCeilDiv (Nat.mul (hr 4 1) box.w.w1) box.w.w4)) (snNatCeilDiv (Nat.mul (hr 4 2) box.w.w2) box.w.w4)) (snNatCeilDiv (Nat.mul (hr 4 3) box.w.w3) box.w.w4)) (snNatCeilDiv (Nat.mul (hr 5 4) box.w.w5) box.w.w4)) else 0)
      | _ => (if box.a.a5 then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul (hr 5 0) box.w.w0) box.w.w5) (snNatCeilDiv (Nat.mul (hr 5 1) box.w.w1) box.w.w5)) (snNatCeilDiv (Nat.mul (hr 5 2) box.w.w2) box.w.w5)) (snNatCeilDiv (Nat.mul (hr 5 3) box.w.w3) box.w.w5)) (snNatCeilDiv (Nat.mul (hr 5 4) box.w.w4) box.w.w5)) else 0) := by
      intro i; fin_cases i <;> (unfold off; simp [Fin.sum_univ_six, act, w, SBoxA.get, SBoxW.get, Nat.add_assoc])
    let r012 := e.r012
    let r3 : SRow3 := Option.casesOn e.r3 sRow3Zero (fun r => r)
    let r4 : SRow4 := Option.casesOn e.r4 sRow4Zero (fun r => r)
    let r5 : SRow5 := Option.casesOn e.r5 sRow5Zero (fun r => r)
    let p10 : SN × Nat := Bool.casesOn box.a.a1 (snZero, Nat.zero) (Bool.casesOn box.a.a0 (snZero, Nat.zero) (siMidRad r012.e10))
    let p20 : SN × Nat := Bool.casesOn box.a.a2 (snZero, Nat.zero) (Bool.casesOn box.a.a0 (snZero, Nat.zero) (siMidRad r012.e20))
    let p21 : SN × Nat := Bool.casesOn box.a.a2 (snZero, Nat.zero) (Bool.casesOn box.a.a1 (snZero, Nat.zero) (siMidRad r012.e21))
    let p30 : SN × Nat := Bool.casesOn box.a.a3 (snZero, Nat.zero) (Bool.casesOn box.a.a0 (snZero, Nat.zero) (siMidRad r3.e30))
    let p31 : SN × Nat := Bool.casesOn box.a.a3 (snZero, Nat.zero) (Bool.casesOn box.a.a1 (snZero, Nat.zero) (siMidRad r3.e31))
    let p32 : SN × Nat := Bool.casesOn box.a.a3 (snZero, Nat.zero) (Bool.casesOn box.a.a2 (snZero, Nat.zero) (siMidRad r3.e32))
    let p40 : SN × Nat := Bool.casesOn box.a.a4 (snZero, Nat.zero) (Bool.casesOn box.a.a0 (snZero, Nat.zero) (siMidRad r4.e40))
    let p41 : SN × Nat := Bool.casesOn box.a.a4 (snZero, Nat.zero) (Bool.casesOn box.a.a1 (snZero, Nat.zero) (siMidRad r4.e41))
    let p42 : SN × Nat := Bool.casesOn box.a.a4 (snZero, Nat.zero) (Bool.casesOn box.a.a2 (snZero, Nat.zero) (siMidRad r4.e42))
    let p43 : SN × Nat := Bool.casesOn box.a.a4 (snZero, Nat.zero) (Bool.casesOn box.a.a3 (snZero, Nat.zero) (siMidRad r4.e43))
    let p50 : SN × Nat := Bool.casesOn box.a.a5 (snZero, Nat.zero) (Bool.casesOn box.a.a0 (snZero, Nat.zero) (siMidRad r5.e50))
    let p51 : SN × Nat := Bool.casesOn box.a.a5 (snZero, Nat.zero) (Bool.casesOn box.a.a1 (snZero, Nat.zero) (siMidRad r5.e51))
    let p52 : SN × Nat := Bool.casesOn box.a.a5 (snZero, Nat.zero) (Bool.casesOn box.a.a2 (snZero, Nat.zero) (siMidRad r5.e52))
    let p53 : SN × Nat := Bool.casesOn box.a.a5 (snZero, Nat.zero) (Bool.casesOn box.a.a3 (snZero, Nat.zero) (siMidRad r5.e53))
    let p54 : SN × Nat := Bool.casesOn box.a.a5 (snZero, Nat.zero) (Bool.casesOn box.a.a4 (snZero, Nat.zero) (siMidRad r5.e54))
    let off0 : Nat := Bool.casesOn box.a.a0 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p10.2 box.w.w1) box.w.w0) (snNatCeilDiv (Nat.mul p20.2 box.w.w2) box.w.w0)) (snNatCeilDiv (Nat.mul p30.2 box.w.w3) box.w.w0)) (snNatCeilDiv (Nat.mul p40.2 box.w.w4) box.w.w0)) (snNatCeilDiv (Nat.mul p50.2 box.w.w5) box.w.w0))
    let off1 : Nat := Bool.casesOn box.a.a1 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p10.2 box.w.w0) box.w.w1) (snNatCeilDiv (Nat.mul p21.2 box.w.w2) box.w.w1)) (snNatCeilDiv (Nat.mul p31.2 box.w.w3) box.w.w1)) (snNatCeilDiv (Nat.mul p41.2 box.w.w4) box.w.w1)) (snNatCeilDiv (Nat.mul p51.2 box.w.w5) box.w.w1))
    let off2 : Nat := Bool.casesOn box.a.a2 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p20.2 box.w.w0) box.w.w2) (snNatCeilDiv (Nat.mul p21.2 box.w.w1) box.w.w2)) (snNatCeilDiv (Nat.mul p32.2 box.w.w3) box.w.w2)) (snNatCeilDiv (Nat.mul p42.2 box.w.w4) box.w.w2)) (snNatCeilDiv (Nat.mul p52.2 box.w.w5) box.w.w2))
    let off3 : Nat := Bool.casesOn box.a.a3 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p30.2 box.w.w0) box.w.w3) (snNatCeilDiv (Nat.mul p31.2 box.w.w1) box.w.w3)) (snNatCeilDiv (Nat.mul p32.2 box.w.w2) box.w.w3)) (snNatCeilDiv (Nat.mul p43.2 box.w.w4) box.w.w3)) (snNatCeilDiv (Nat.mul p53.2 box.w.w5) box.w.w3))
    let off4 : Nat := Bool.casesOn box.a.a4 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p40.2 box.w.w0) box.w.w4) (snNatCeilDiv (Nat.mul p41.2 box.w.w1) box.w.w4)) (snNatCeilDiv (Nat.mul p42.2 box.w.w2) box.w.w4)) (snNatCeilDiv (Nat.mul p43.2 box.w.w3) box.w.w4)) (snNatCeilDiv (Nat.mul p54.2 box.w.w5) box.w.w4))
    let off5 : Nat := Bool.casesOn box.a.a5 Nat.zero (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul p50.2 box.w.w0) box.w.w5) (snNatCeilDiv (Nat.mul p51.2 box.w.w1) box.w.w5)) (snNatCeilDiv (Nat.mul p52.2 box.w.w2) box.w.w5)) (snNatCeilDiv (Nat.mul p53.2 box.w.w3) box.w.w5)) (snNatCeilDiv (Nat.mul p54.2 box.w.w4) box.w.w5))
    let a00 : SN := Bool.casesOn box.a.a0 snZero (snAdd (snSub (siLoSN r012.e00) (.pos off0)) (.pos (lam 0)))
    let a11 : SN := Bool.casesOn box.a.a1 snZero (snAdd (snSub (siLoSN r012.e11) (.pos off1)) (.pos (lam 1)))
    let a22 : SN := Bool.casesOn box.a.a2 snZero (snAdd (snSub (siLoSN r012.e22) (.pos off2)) (.pos (lam 2)))
    let a33 : SN := Bool.casesOn box.a.a3 snZero (snAdd (snSub (siLoSN r3.e33) (.pos off3)) (.pos (lam 3)))
    let a44 : SN := Bool.casesOn box.a.a4 snZero (snAdd (snSub (siLoSN r4.e44) (.pos off4)) (.pos (lam 4)))
    let a55 : SN := Bool.casesOn box.a.a5 snZero (snAdd (snSub (siLoSN r5.e55) (.pos off5)) (.pos (lam 5)))
    let gp0 : SN × Nat := Bool.casesOn box.a.a0 (snZero, Nat.zero) (siMidRad g.p0)
    let gp1 : SN × Nat := Bool.casesOn box.a.a1 (snZero, Nat.zero) (siMidRad g.p1)
    let gp2 : SN × Nat := Bool.casesOn box.a.a2 (snZero, Nat.zero) (siMidRad g.p2)
    let gp3 : SN × Nat := Bool.casesOn box.a.a3 (snZero, Nat.zero) (siMidRad g.p3)
    let gp4 : SN × Nat := Bool.casesOn box.a.a4 (snZero, Nat.zero) (siMidRad g.p4)
    let gp5 : SN × Nat := Bool.casesOn box.a.a5 (snZero, Nat.zero) (siMidRad g.p5)
    obtain ⟨d0, d1, d2, d3, d4, d5,
      l10, l20, l21, l30, l31, l32, l40, l41, l42, l43, l50, l51, l52, l53, l54,
      y1, y2, y3, y4, y5,
      q10, q20, q21, q30, q31, q32, q40, q41, q42, q43, q50, q51, q52, q53, q54,
      hd0p, hd1p, hd2p, hd3p, hd4p, hd5p,
      hl10_f, hl20_f, hl21_f, hl30_f, hl31_f, hl32_f, hl40_f, hl41_f, hl42_f, hl43_f,
      hl50_f, hl51_f, hl52_f, hl53_f, hl54_f,
      hq10T, hq10F, hq20T, hq20F, hq21T, hq21F, hq30T, hq30F, hq31T, hq31F, hq32T, hq32F,
      hq40T, hq40F, hq41T, hq41F, hq42T, hq42F, hq43T, hq43F,
      hq50T, hq50F, hq51T, hq51F, hq52T, hq52F, hq53T, hq53F, hq54T, hq54F, hcost_f⟩ :=
      sCholUnpack vLo box.a.a0 box.a.a1 box.a.a2 box.a.a3 box.a.a4 box.a.a5
        box.w.w0 box.w.w1 box.w.w2 box.w.w3 box.w.w4 box.w.w5
        (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) (lam 5)
        a00 a11 a22 a33 a44 a55
        p10.1 p20.1 p21.1 p30.1 p31.1 p32.1 p40.1 p41.1 p42.1 p43.1 p50.1 p51.1 p52.1 p53.1 p54.1
        gp0.1 gp1.1 gp2.1 gp3.1 gp4.1 gp5.1 gp0.2 gp1.2 gp2.2 gp3.2 gp4.2 gp5.2 hchk
    clear hchk
    have hp10e : p10 = pMR 1 0 := by simp only [p10, pMR, act, SBoxA.get, r012, show e.get 1 0 = e.r012.e10 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp20e : p20 = pMR 2 0 := by simp only [p20, pMR, act, SBoxA.get, r012, show e.get 2 0 = e.r012.e20 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp21e : p21 = pMR 2 1 := by simp only [p21, pMR, act, SBoxA.get, r012, show e.get 2 1 = e.r012.e21 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp30e : p30 = pMR 3 0 := by simp only [p30, pMR, act, SBoxA.get, r3, ← hr3_eq, show e.get 3 0 = (e.r3.getD sRow3Zero).e30 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp31e : p31 = pMR 3 1 := by simp only [p31, pMR, act, SBoxA.get, r3, ← hr3_eq, show e.get 3 1 = (e.r3.getD sRow3Zero).e31 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp32e : p32 = pMR 3 2 := by simp only [p32, pMR, act, SBoxA.get, r3, ← hr3_eq, show e.get 3 2 = (e.r3.getD sRow3Zero).e32 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp40e : p40 = pMR 4 0 := by simp only [p40, pMR, act, SBoxA.get, r4, ← hr4_eq, show e.get 4 0 = (e.r4.getD sRow4Zero).e40 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp41e : p41 = pMR 4 1 := by simp only [p41, pMR, act, SBoxA.get, r4, ← hr4_eq, show e.get 4 1 = (e.r4.getD sRow4Zero).e41 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp42e : p42 = pMR 4 2 := by simp only [p42, pMR, act, SBoxA.get, r4, ← hr4_eq, show e.get 4 2 = (e.r4.getD sRow4Zero).e42 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp43e : p43 = pMR 4 3 := by simp only [p43, pMR, act, SBoxA.get, r4, ← hr4_eq, show e.get 4 3 = (e.r4.getD sRow4Zero).e43 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp50e : p50 = pMR 5 0 := by simp only [p50, pMR, act, SBoxA.get, r5, ← hr5_eq, show e.get 5 0 = (e.r5.getD sRow5Zero).e50 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp51e : p51 = pMR 5 1 := by simp only [p51, pMR, act, SBoxA.get, r5, ← hr5_eq, show e.get 5 1 = (e.r5.getD sRow5Zero).e51 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp52e : p52 = pMR 5 2 := by simp only [p52, pMR, act, SBoxA.get, r5, ← hr5_eq, show e.get 5 2 = (e.r5.getD sRow5Zero).e52 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp53e : p53 = pMR 5 3 := by simp only [p53, pMR, act, SBoxA.get, r5, ← hr5_eq, show e.get 5 3 = (e.r5.getD sRow5Zero).e53 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hp54e : p54 = pMR 5 4 := by simp only [p54, pMR, act, SBoxA.get, r5, ← hr5_eq, show e.get 5 4 = (e.r5.getD sRow5Zero).e54 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have ha0e : a00 = aDiag 0 := by simp only [a00, off0, aDiag, act, SBoxA.get, r012, show e.get 0 0 = e.r012.e00 from rfl, hoff_eq 0, show (0 : Fin 6).val = 0 from rfl, hp10e, hp20e, hp30e, hp40e, hp50e, hr, bool_c_eq_ite, Nat.zero_eq]
    have ha1e : a11 = aDiag 1 := by simp only [a11, off1, aDiag, act, SBoxA.get, r012, show e.get 1 1 = e.r012.e11 from rfl, hoff_eq 1, show (1 : Fin 6).val = 1 from rfl, hp10e, hp21e, hp31e, hp41e, hp51e, hr, bool_c_eq_ite, Nat.zero_eq]
    have ha2e : a22 = aDiag 2 := by simp only [a22, off2, aDiag, act, SBoxA.get, r012, show e.get 2 2 = e.r012.e22 from rfl, hoff_eq 2, show (2 : Fin 6).val = 2 from rfl, hp20e, hp21e, hp32e, hp42e, hp52e, hr, bool_c_eq_ite, Nat.zero_eq]
    have ha3e : a33 = aDiag 3 := by simp only [a33, off3, aDiag, act, SBoxA.get, r3, ← hr3_eq, show e.get 3 3 = (e.r3.getD sRow3Zero).e33 from rfl, hoff_eq 3, show (3 : Fin 6).val = 3 from rfl, hp30e, hp31e, hp32e, hp43e, hp53e, hr, bool_c_eq_ite, Nat.zero_eq]
    have ha4e : a44 = aDiag 4 := by simp only [a44, off4, aDiag, act, SBoxA.get, r4, ← hr4_eq, show e.get 4 4 = (e.r4.getD sRow4Zero).e44 from rfl, hoff_eq 4, show (4 : Fin 6).val = 4 from rfl, hp40e, hp41e, hp42e, hp43e, hp54e, hr, bool_c_eq_ite, Nat.zero_eq]
    have ha5e : a55 = aDiag 5 := by simp only [a55, off5, aDiag, act, SBoxA.get, r5, ← hr5_eq, show e.get 5 5 = (e.r5.getD sRow5Zero).e55 from rfl, hoff_eq 5, show (5 : Fin 6).val = 5 from rfl, hp50e, hp51e, hp52e, hp53e, hp54e, hr, bool_c_eq_ite, Nat.zero_eq]
    have hg0e : gp0 = gp 0 := by simp only [gp0, gp, act, SBoxA.get, show g.get 0 = g.p0 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hg1e : gp1 = gp 1 := by simp only [gp1, gp, act, SBoxA.get, show g.get 1 = g.p1 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hg2e : gp2 = gp 2 := by simp only [gp2, gp, act, SBoxA.get, show g.get 2 = g.p2 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hg3e : gp3 = gp 3 := by simp only [gp3, gp, act, SBoxA.get, show g.get 3 = g.p3 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hg4e : gp4 = gp 4 := by simp only [gp4, gp, act, SBoxA.get, show g.get 4 = g.p4 from rfl, bool_c_eq_ite, Nat.zero_eq]
    have hg5e : gp5 = gp 5 := by simp only [gp5, gp, act, SBoxA.get, show g.get 5 = g.p5 from rfl, bool_c_eq_ite, Nat.zero_eq]
    simp only [hp10e, hp20e, hp21e, hp30e, hp31e, hp32e, hp40e, hp41e, hp42e, hp43e, hp50e, hp51e, hp52e, hp53e, hp54e,
      ha0e, ha1e, ha2e, ha3e, ha4e, ha5e, hg0e, hg1e, hg2e, hg3e, hg4e, hg5e] at hcost_f
    simp only [hg0e] at hq10T hq20T hq30T hq40T hq50T
    clear hp10e hp20e hp21e hp30e hp31e hp32e hp40e hp41e hp42e hp43e hp50e hp51e hp52e hp53e hp54e
      ha0e ha1e ha2e ha3e ha4e ha5e hg0e hg1e hg2e hg3e hg4e hg5e
    let dVec : Fin 6 → Nat | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | 4 => d4 | 5 => d5
    have hd_pos : ∀ i : Fin 6, act i = true → 0 < dVec i := fun i => by fin_cases i <;> assumption
    set g0 := (gp 0).1; set g1 := (gp 1).1; set g2 := (gp 2).1; set g3 := (gp 3).1; set g4 := (gp 4).1; set g5 := (gp 5).1
    change sCholCheckCosts vLo (act 0) (act 1) (act 2) (act 3) (act 4) (act 5)
      (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (lam 0) (lam 1) (lam 2) (lam 3) (lam 4) (lam 5)
      (aDiag 0) (aDiag 1) (aDiag 2) (aDiag 3) (aDiag 4) (aDiag 5)
      (aOff 1 0) (aOff 2 0) (aOff 2 1) (aOff 3 0) (aOff 3 1) (aOff 3 2)
      (aOff 4 0) (aOff 4 1) (aOff 4 2) (aOff 4 3) (aOff 5 0) (aOff 5 1) (aOff 5 2) (aOff 5 3) (aOff 5 4)
      g0 g1 g2 g3 g4 g5 (gp 0).2 (gp 1).2 (gp 2).2 (gp 3).2 (gp 4).2 (gp 5).2
      d0 d1 d2 d3 d4 d5 l10 l20 l21 l30 l31 l32 l40 l41 l42 l43 l50 l51 l52 l53 l54
      y1 y2 y3 y4 y5 q10.1 q10.2 q20.1 q20.2 q21.1 q21.2 q30.1 q30.2 q31.1 q31.2 q32.1 q32.2
      q40.1 q40.2 q41.1 q41.2 q42.1 q42.2 q43.1 q43.2 q50.1 q50.2 q51.1 q51.2 q52.1 q52.2 q53.1 q53.2 q54.1 q54.2 = true at hcost_f
    unfold sCholCheckCosts at hcost_f; dsimp only at hcost_f
    simp only [bool_c_eq_ite, Nat.zero_eq] at hcost_f
    cases hpre : Nat.ble vLo _ with
    | true => rw [hpre] at hcost_f; simp only [↓reduceIte] at hcost_f; cases hcost_f
    | false =>
      rw [hpre] at hcost_f; simp only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hcost_f
      clear hpre
      intro x hx
      set c := V2Sound.boxMidV2 b
      obtain ⟨ξ, hξ, hTaylor⟩ := OxCompact.Partial2.taylorN_exact_point (D := {y | V2Sound.boxMemV2 b y}) (V2Sound.sBoxOk_mid_mem hb)
        (fun y hy t ht => V2Sound.sBoxOk_convex hb hy t ht) hAE.diff2 hx
      set h : Fin 6 → ℝ := fun i => x i - c i
      set P : ℝ := (pSNat56 : ℝ)
      set Q28 : ℝ := 268435456
      have hpS : 0 < P := V2Sound.pSNat56_pos_R
      have hQpos : 0 < Q28 := by norm_num [Q28]
      have hPQ : Q28 * Q28 = P := by norm_num [Q28, P, pSNat56]
      have hvLo : (vLo : ℝ) / P ≤ ff c := by have := hAE.v_mem; rw [hval] at this; exact this.1
      have hact_f : ∀ i : Fin 6, act i = false → h i = 0 :=
        fun i hi => V2Sound.sBoxOk_inactive_delta_zero hb hx hi
      have hact_w : ∀ i : Fin 6, act i = true → 0 < (w i : ℝ) := by
        intro i hi; have hax : act i = decide (0 < w i) := hb.a_eq i; rw [hi] at hax; have hp : 0 < w i := of_decide_eq_true hax.symm; exact_mod_cast hp
      let LR (i j : Fin 6) : ℝ :=
        match i.val, j.val with
        | 1, 0 => (snZ l10 : ℝ) / Q28 | 2, 0 => (snZ l20 : ℝ) / Q28 | 2, 1 => (snZ l21 : ℝ) / Q28
        | 3, 0 => (snZ l30 : ℝ) / Q28 | 3, 1 => (snZ l31 : ℝ) / Q28 | 3, 2 => (snZ l32 : ℝ) / Q28
        | 4, 0 => (snZ l40 : ℝ) / Q28 | 4, 1 => (snZ l41 : ℝ) / Q28 | 4, 2 => (snZ l42 : ℝ) / Q28 | 4, 3 => (snZ l43 : ℝ) / Q28
        | 5, 0 => (snZ l50 : ℝ) / Q28 | 5, 1 => (snZ l51 : ℝ) / Q28 | 5, 2 => (snZ l52 : ℝ) / Q28 | 5, 3 => (snZ l53 : ℝ) / Q28 | 5, 4 => (snZ l54 : ℝ) / Q28
        | _, _ => 0
      let DR (k : Fin 6) : ℝ := (dVec k : ℝ) / P
      let yS : Fin 6 → SN | 0 => g0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | 5 => y5
      let yR (k : Fin 6) : ℝ := (snZ (yS k) : ℝ) / P
      let z (k : Fin 6) : ℝ := h k + ∑ i : Fin 6, if i.val > k.val then LR i k * h i else 0
      have hLR_zero : ∀ i j : Fin 6, i.val > j.val → (act i = false ∨ act j = false) → LR i j = 0 := by
        have hz : ∀ (x : SN), x = snZero → (snZ x : ℝ) / Q28 = 0 := fun x hx => by rw [hx]; simp [snZero, snZ]
        intro i j hij hfa
        have hi0 : ∀ (k : Fin 6) (n : Nat) (hn : n < 6), k.val = n → k = ⟨n, hn⟩ := fun _ _ _ h => Fin.ext h
        have hiv_lt : i.val < 6 := i.isLt
        have hjv_lt : j.val < 6 := j.isLt
        match hiv : i.val, hjv : j.val with
        | 1, 0 => rw [hi0 i 1 (by omega) hiv, hi0 j 0 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl10_f hfa.symm)
        | 2, 0 => rw [hi0 i 2 (by omega) hiv, hi0 j 0 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl20_f hfa.symm)
        | 2, 1 => rw [hi0 i 2 (by omega) hiv, hi0 j 1 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl21_f hfa.symm)
        | 3, 0 => rw [hi0 i 3 (by omega) hiv, hi0 j 0 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl30_f hfa.symm)
        | 3, 1 => rw [hi0 i 3 (by omega) hiv, hi0 j 1 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl31_f hfa.symm)
        | 3, 2 => rw [hi0 i 3 (by omega) hiv, hi0 j 2 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl32_f hfa.symm)
        | 4, 0 => rw [hi0 i 4 (by omega) hiv, hi0 j 0 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl40_f hfa.symm)
        | 4, 1 => rw [hi0 i 4 (by omega) hiv, hi0 j 1 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl41_f hfa.symm)
        | 4, 2 => rw [hi0 i 4 (by omega) hiv, hi0 j 2 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl42_f hfa.symm)
        | 4, 3 => rw [hi0 i 4 (by omega) hiv, hi0 j 3 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl43_f hfa.symm)
        | 5, 0 => rw [hi0 i 5 (by omega) hiv, hi0 j 0 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl50_f hfa.symm)
        | 5, 1 => rw [hi0 i 5 (by omega) hiv, hi0 j 1 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl51_f hfa.symm)
        | 5, 2 => rw [hi0 i 5 (by omega) hiv, hi0 j 2 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl52_f hfa.symm)
        | 5, 3 => rw [hi0 i 5 (by omega) hiv, hi0 j 3 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl53_f hfa.symm)
        | 5, 4 => rw [hi0 i 5 (by omega) hiv, hi0 j 4 (by omega) hjv] at hfa; dsimp only [LR]; rw [hiv, hjv]; exact hz _ (hl54_f hfa.symm)
        | 0, _ => omega
        | 1, _ + 1 => omega
        | 2, _ + 2 => omega
        | 3, _ + 3 => omega
        | 4, _ + 4 => omega
        | 5, _ + 5 => omega
        | _ + 6, _ => omega
      -- 1. Quadratic completion: ∑ (DR k / 2 * z_k^2 + yR k * z_k) ≥ -totQ / P
      have hq_k : ∀ k : Fin 6,
          -(((if (act k) then (snNatCeilDiv (Nat.mul (snAbs (yS k)) (snAbs (yS k))) (Nat.mul 2 (dVec k))) else 0) : Nat) : ℝ) / P ≤
          (1 / 2 : ℝ) * DR k * (z k) ^ 2 + yR k * z k := by
        intro k
        cases hk : act k with
        | false =>
          have hz : z k = 0 := by
            unfold z; rw [hact_f k hk, zero_add]
            exact Finset.sum_eq_zero fun i _ => by
              split_ifs with hgt
              · have hLz : LR i k = 0 := hLR_zero i k hgt (Or.inr hk)
                simp [hLz]
              · rfl
          simp [hz]
        | true =>
          have hdR : (0 : ℝ) < (dVec k : ℝ) := by exact_mod_cast hd_pos k hk
          have hc := snNatCeilDiv_spec (Nat.mul (snAbs (yS k)) (snAbs (yS k))) (Nat.mul 2 (dVec k)) (by change 0 < 2 * dVec k; have := hd_pos k hk; omega)
          simp only [Nat.mul_eq] at hc; push_cast at hc; rw [snAbs_cast] at hc
          have hsqa : |(snZ (yS k) : ℝ)| * |(snZ (yS k) : ℝ)| = (snZ (yS k) : ℝ) ^ 2 := by rw [← sq, sq_abs]
          rw [hsqa] at hc
          have hcomp : (1 / 2 : ℝ) * DR k * (z k) ^ 2 + yR k * z k + (snZ (yS k) : ℝ) ^ 2 / (2 * (dVec k : ℝ) * P) =
              ((dVec k : ℝ) * z k + (snZ (yS k) : ℝ)) ^ 2 / (2 * (dVec k : ℝ) * P) := by
            unfold DR yR; field_simp; ring
          have hcb : (snZ (yS k) : ℝ) ^ 2 / (2 * (dVec k : ℝ) * P) ≤
              (snNatCeilDiv (Nat.mul (snAbs (yS k)) (snAbs (yS k))) (Nat.mul 2 (dVec k)) : ℝ) / P := by
            rw [div_le_div_iff₀ (by positivity) hpS]
            change (snZ (yS k) : ℝ) ^ 2 ≤ (snNatCeilDiv (Nat.mul (snAbs (yS k)) (snAbs (yS k))) (Nat.mul 2 (dVec k)) : ℝ) * (2 * (dVec k : ℝ)) at hc
            have hcm := mul_le_mul_of_nonneg_right hc (le_of_lt hpS); linarith only [hcm]
          simp only [↓reduceIte, neg_div]
          have hnn := div_nonneg (sq_nonneg ((dVec k : ℝ) * z k + (snZ (yS k) : ℝ))) (by positivity : (0 : ℝ) ≤ 2 * (dVec k : ℝ) * P)
          linarith only [hcomp, hcb, hnn]
      -- 2. Linear residual: ∑ h_i (∂_i f(c) - (L y)_i) ≥ -totLin / P
      have hlin_pair : ∀ (i j : Fin 6) (l : SN) (q : SN × SN) (hij : i.val > j.val),
          LR i j = (snZ l : ℝ) / Q28 →
          (act i = true → act j = true → q = snFloorCeil28 (snMul l (yS j))) →
          (act i = true → act j = false → q = (snZero, snZero)) →
          act i = true →
          (snZ q.1 : ℝ) ≤ LR i j * yR j * P ∧ LR i j * yR j * P ≤ (snZ q.2 : ℝ) := by
        intro i j l q hij hLr hT hF hi
        cases hj : act j with
        | false =>
          have hq := hF hi hj; subst hq
          have hLz : LR i j = 0 := hLR_zero i j hij (Or.inr hj)
          simp [hLz, snZero, snZ]
        | true =>
          have hq := hT hi hj; subst hq
          have hfc := snFloorCeil28_spec (snMul l (yS j)); rw [snZ_mul] at hfc; push_cast at hfc
          have hLeq : LR i j * yR j * P = (snZ l : ℝ) * (snZ (yS j) : ℝ) / Q28 := by
            rw [hLr]; dsimp only [yR]; rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hpS), div_mul_eq_mul_div]
          rw [hLeq]; exact ⟨by rw [le_div_iff₀ hQpos]; exact hfc.1, by rw [div_le_iff₀ hQpos]; exact hfc.2⟩
      have hlin_i : ∀ (i : Fin 6) (sL sH : SN),
          (act i = true → (snZ sL : ℝ) ≤ (∑ j : Fin 6, if i.val > j.val then LR i j * yR j else 0) * P ∧
            (∑ j : Fin 6, if i.val > j.val then LR i j * yR j else 0) * P ≤ (snZ sH : ℝ)) →
          -(((if (act i) then (snNatCeilShift56 (Nat.mul (Nat.add (snBracketRes (gp i).1 (snAdd sL (yS i)) (snAdd sH (yS i))) (gp i).2) (w i))) else 0) : Nat) : ℝ) / P ≤
          h i * (OxCompact.Partial2.partial1 i ff c - (yR i + ∑ j : Fin 6, if i.val > j.val then LR i j * yR j else 0)) := by
        intro i sL sH hLH
        cases hi : act i with
        | false => simp [hact_f i hi]
        | true =>
          obtain ⟨hL, hH⟩ := hLH hi
          have hgy : yR i * P = (snZ (yS i) : ℝ) := div_mul_cancel₀ _ (ne_of_gt hpS)
          have hbr := snBracketRes_spec (gp i).1 (snAdd sL (yS i)) (snAdd sH (yS i))
            (t := (yR i + ∑ j : Fin 6, if i.val > j.val then LR i j * yR j else 0) * P)
            (by rw [snZ_add]; push_cast; rw [add_mul]; linarith only [hL, hgy])
            (by rw [snZ_add]; push_cast; rw [add_mul]; linarith only [hH, hgy])
          have hgm : |OxCompact.Partial2.partial1 i ff c - (snZ (gp i).1 : ℝ) / P| ≤ ((gp i).2 : ℝ) / P := by
            simp only [gp, hi, ↓reduceIte]
            exact siMidRad_spec (by rw [hg_eq i]; exact hAE.g_mem i hi)
          set ri := snBracketRes (gp i).1 (snAdd sL (yS i)) (snAdd sH (yS i))
          have htot : |OxCompact.Partial2.partial1 i ff c - (yR i + ∑ j : Fin 6, if i.val > j.val then LR i j * yR j else 0)| ≤
              ((ri : ℝ) + ((gp i).2 : ℝ)) / P := by
            have hb1 : |(snZ (gp i).1 : ℝ) / P - (yR i + ∑ j : Fin 6, if i.val > j.val then LR i j * yR j else 0)| ≤ (ri : ℝ) / P := by
              rw [show (snZ (gp i).1 : ℝ) / P - (yR i + ∑ j : Fin 6, if i.val > j.val then LR i j * yR j else 0) =
                ((snZ (gp i).1 : ℝ) - (yR i + ∑ j : Fin 6, if i.val > j.val then LR i j * yR j else 0) * P) / P by
                  rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hpS)],
                abs_div, abs_of_pos hpS]
              exact div_le_div_of_nonneg_right hbr (le_of_lt hpS)
            calc |OxCompact.Partial2.partial1 i ff c - (yR i + ∑ j : Fin 6, if i.val > j.val then LR i j * yR j else 0)|
                = |(OxCompact.Partial2.partial1 i ff c - (snZ (gp i).1 : ℝ) / P) +
                   ((snZ (gp i).1 : ℝ) / P - (yR i + ∑ j : Fin 6, if i.val > j.val then LR i j * yR j else 0))| := by
                    congr 1; exact (sub_add_sub_cancel _ _ _).symm
              _ ≤ _ := abs_add_le _ _
              _ ≤ ((gp i).2 : ℝ) / P + (ri : ℝ) / P := add_le_add hgm hb1
              _ = ((ri : ℝ) + ((gp i).2 : ℝ)) / P := by rw [add_div, add_comm]
          have hc := snNatCeilShift56_spec (Nat.mul (Nat.add ri (gp i).2) (w i)); simp only [Nat.mul_eq, Nat.add_eq] at hc; push_cast at hc
          have habs : |h i * (OxCompact.Partial2.partial1 i ff c - (yR i + ∑ j : Fin 6, if i.val > j.val then LR i j * yR j else 0))| ≤
              (snNatCeilShift56 (Nat.mul (Nat.add ri (gp i).2) (w i)) : ℝ) / P := by
            rw [abs_mul]
            calc |h i| * _ ≤ ((w i : ℝ) / P) * (((ri : ℝ) + ((gp i).2 : ℝ)) / P) :=
                  mul_le_mul (V2Sound.sBoxOk_delta_bound hb hx i) htot (abs_nonneg _) (by positivity)
              _ = (((ri : ℝ) + ((gp i).2 : ℝ)) * (w i : ℝ)) / (P * P) := by ring
              _ ≤ (snNatCeilShift56 (Nat.mul (Nat.add ri (gp i).2) (w i)) : ℝ) / P := by
                rw [div_le_div_iff₀ (mul_pos hpS hpS) hpS]; simp only [Nat.mul_eq, Nat.add_eq] at hc ⊢; nlinarith only [hc, hpS]
          simp only [↓reduceIte, neg_div]
          have hna := neg_abs_le (h i * (OxCompact.Partial2.partial1 i ff c - (yR i + ∑ j : Fin 6, if i.val > j.val then LR i j * yR j else 0)))
          linarith only [habs, hna]
      have hp10 := hlin_pair 1 0 l10 q10 (by decide) rfl hq10T hq10F
      have hp20 := hlin_pair 2 0 l20 q20 (by decide) rfl hq20T hq20F
      have hp21 := hlin_pair 2 1 l21 q21 (by decide) rfl hq21T hq21F
      have hp30 := hlin_pair 3 0 l30 q30 (by decide) rfl hq30T hq30F
      have hp31 := hlin_pair 3 1 l31 q31 (by decide) rfl hq31T hq31F
      have hp32 := hlin_pair 3 2 l32 q32 (by decide) rfl hq32T hq32F
      have hp40 := hlin_pair 4 0 l40 q40 (by decide) rfl hq40T hq40F
      have hp41 := hlin_pair 4 1 l41 q41 (by decide) rfl hq41T hq41F
      have hp42 := hlin_pair 4 2 l42 q42 (by decide) rfl hq42T hq42F
      have hp43 := hlin_pair 4 3 l43 q43 (by decide) rfl hq43T hq43F
      have hp50 := hlin_pair 5 0 l50 q50 (by decide) rfl hq50T hq50F
      have hp51 := hlin_pair 5 1 l51 q51 (by decide) rfl hq51T hq51F
      have hp52 := hlin_pair 5 2 l52 q52 (by decide) rfl hq52T hq52F
      have hp53 := hlin_pair 5 3 l53 q53 (by decide) rfl hq53T hq53F
      have hp54 := hlin_pair 5 4 l54 q54 (by decide) rfl hq54T hq54F
      have hl0 : -(((if (act 0) then (snNatCeilShift56 (Nat.mul (gp 0).2 (w 0))) else 0) : Nat) : ℝ) / P ≤
          h 0 * (OxCompact.Partial2.partial1 0 ff c - yR 0) := by
        cases h0 : act 0 with
        | false => simp [hact_f 0 h0]
        | true =>
          have hgm : |OxCompact.Partial2.partial1 0 ff c - yR 0| ≤ ((gp 0).2 : ℝ) / P := by
            simp only [yR, yS, g0, gp, h0, ↓reduceIte]
            exact siMidRad_spec (by rw [hg_eq 0]; exact hAE.g_mem 0 h0)
          have hc := snNatCeilShift56_spec (Nat.mul (gp 0).2 (w 0)); simp only [Nat.mul_eq, Nat.add_eq] at hc; push_cast at hc
          have habs : |h 0 * (OxCompact.Partial2.partial1 0 ff c - yR 0)| ≤ (snNatCeilShift56 (Nat.mul (gp 0).2 (w 0)) : ℝ) / P := by
            rw [abs_mul]
            calc |h 0| * _ ≤ ((w 0 : ℝ) / P) * (((gp 0).2 : ℝ) / P) :=
                  mul_le_mul (V2Sound.sBoxOk_delta_bound hb hx 0) hgm (abs_nonneg _) (by positivity)
              _ = (((gp 0).2 : ℝ) * (w 0 : ℝ)) / (P * P) := by ring
              _ ≤ _ := by rw [div_le_div_iff₀ (mul_pos hpS hpS) hpS]; simp only [Nat.mul_eq] at hc ⊢; nlinarith only [hc, hpS]
          simp only [↓reduceIte, neg_div]; have hna := neg_abs_le (h 0 * (OxCompact.Partial2.partial1 0 ff c - yR 0)); linarith only [habs, hna]
      have hl1 := hlin_i 1 q10.1 q10.2 (fun h1 => by simp only [Fin.sum_univ_six, Fin.isValue, gt_iff_lt, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl, show (0 < 1) by decide, show ¬ (1 < 1) by decide, show ¬ (2 < 1) by decide, show ¬ (3 < 1) by decide, show ¬ (4 < 1) by decide, show ¬ (5 < 1) by decide, ↓reduceIte, add_zero]; exact hp10 h1)
      have hl2 := hlin_i 2 (snAdd q20.1 q21.1) (snAdd q20.2 q21.2) (fun h2 => by
        simp only [Fin.sum_univ_six, Fin.isValue, gt_iff_lt, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
          show (0 < 2) by decide, show (1 < 2) by decide, show ¬ (2 < 2) by decide, show ¬ (3 < 2) by decide,
          show ¬ (4 < 2) by decide, show ¬ (5 < 2) by decide, ↓reduceIte, add_zero, add_mul, zero_mul, snZ_add]
        push_cast; exact ⟨by linarith only [(hp20 h2).1, (hp21 h2).1], by linarith only [(hp20 h2).2, (hp21 h2).2]⟩)
      have hl3 := hlin_i 3 (snAdd (snAdd q30.1 q31.1) q32.1) (snAdd (snAdd q30.2 q31.2) q32.2) (fun h3 => by
        simp only [Fin.sum_univ_six, Fin.isValue, gt_iff_lt, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
          show (0 < 3) by decide, show (1 < 3) by decide, show (2 < 3) by decide, show ¬ (3 < 3) by decide,
          show ¬ (4 < 3) by decide, show ¬ (5 < 3) by decide, ↓reduceIte, add_zero, add_mul, zero_mul, snZ_add]
        push_cast; exact ⟨by linarith only [(hp30 h3).1, (hp31 h3).1, (hp32 h3).1], by linarith only [(hp30 h3).2, (hp31 h3).2, (hp32 h3).2]⟩)
      have hl4 := hlin_i 4 (snAdd (snAdd (snAdd q40.1 q41.1) q42.1) q43.1) (snAdd (snAdd (snAdd q40.2 q41.2) q42.2) q43.2) (fun h4 => by
        simp only [Fin.sum_univ_six, Fin.isValue, gt_iff_lt, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
          show (0 < 4) by decide, show (1 < 4) by decide, show (2 < 4) by decide,
          show (3 < 4) by decide, show ¬ (4 < 4) by decide, show ¬ (5 < 4) by decide, ↓reduceIte, add_zero, add_mul, zero_mul, snZ_add]
        push_cast; exact ⟨by linarith only [(hp40 h4).1, (hp41 h4).1, (hp42 h4).1, (hp43 h4).1],
                          by linarith only [(hp40 h4).2, (hp41 h4).2, (hp42 h4).2, (hp43 h4).2]⟩)
      have hl5 := hlin_i 5 (snAdd (snAdd (snAdd (snAdd q50.1 q51.1) q52.1) q53.1) q54.1)
        (snAdd (snAdd (snAdd (snAdd q50.2 q51.2) q52.2) q53.2) q54.2) (fun h5 => by
        simp only [Fin.sum_univ_six, Fin.isValue, gt_iff_lt, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
          show (0 < 5) by decide, show (1 < 5) by decide,
          show (2 < 5) by decide, show (3 < 5) by decide, show (4 < 5) by decide, show ¬ (5 < 5) by decide, ↓reduceIte, add_zero, add_mul, zero_mul, snZ_add]
        push_cast; exact ⟨by linarith only [(hp50 h5).1, (hp51 h5).1, (hp52 h5).1, (hp53 h5).1, (hp54 h5).1],
                          by linarith only [(hp50 h5).2, (hp51 h5).2, (hp52 h5).2, (hp53 h5).2, (hp54 h5).2]⟩)
      -- 3. Hessian residual: H(ξ) - L D L^T
      let fcT (a b : SN) (d : Nat) : SN × SN := snFloorCeil56 (snMulNat (snMul a b) d)
      let fcL (a : SN) (d : Nat) : SN × SN := snFloorCeil28 (snMulNat a d)
      let r10 : Nat := (if (act 1) then ((if (act 0) then (let p := fcL l10 d0; snBracketRes (aOff 1 0) p.1 p.2) else 0)) else 0)
      let r20 : Nat := (if (act 2) then ((if (act 0) then (let p := fcL l20 d0; snBracketRes (aOff 2 0) p.1 p.2) else 0)) else 0)
      let r21 : Nat := (if (act 2) then ((if (act 1) then (let p0 := (if (act 0) then (fcT l20 l10 d0) else (snZero, snZero)); let p1 := fcL l21 d1; snBracketRes (aOff 2 1) (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)) else 0)) else 0)
      let r30 : Nat := (if (act 3) then ((if (act 0) then (let p := fcL l30 d0; snBracketRes (aOff 3 0) p.1 p.2) else 0)) else 0)
      let r31 : Nat := (if (act 3) then ((if (act 1) then (let p0 := (if (act 0) then (fcT l30 l10 d0) else (snZero, snZero)); let p1 := fcL l31 d1; snBracketRes (aOff 3 1) (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)) else 0)) else 0)
      let r32 : Nat := (if (act 3) then ((if (act 2) then (let p0 := (if (act 0) then (fcT l30 l20 d0) else (snZero, snZero)); let p1 := (if (act 1) then (fcT l31 l21 d1) else (snZero, snZero)); let p2 := fcL l32 d2; snBracketRes (aOff 3 2) (snAdd (snAdd p0.1 p1.1) p2.1) (snAdd (snAdd p0.2 p1.2) p2.2)) else 0)) else 0)
      let r40 : Nat := (if (act 4) then ((if (act 0) then (let p := fcL l40 d0; snBracketRes (aOff 4 0) p.1 p.2) else 0)) else 0)
      let r41 : Nat := (if (act 4) then ((if (act 1) then (let p0 := (if (act 0) then (fcT l40 l10 d0) else (snZero, snZero)); let p1 := fcL l41 d1; snBracketRes (aOff 4 1) (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)) else 0)) else 0)
      let r42 : Nat := (if (act 4) then ((if (act 2) then (let p0 := (if (act 0) then (fcT l40 l20 d0) else (snZero, snZero)); let p1 := (if (act 1) then (fcT l41 l21 d1) else (snZero, snZero)); let p2 := fcL l42 d2; snBracketRes (aOff 4 2) (snAdd (snAdd p0.1 p1.1) p2.1) (snAdd (snAdd p0.2 p1.2) p2.2)) else 0)) else 0)
      let r43 : Nat := (if (act 4) then ((if (act 3) then (let p0 := (if (act 0) then (fcT l40 l30 d0) else (snZero, snZero)); let p1 := (if (act 1) then (fcT l41 l31 d1) else (snZero, snZero)); let p2 := (if (act 2) then (fcT l42 l32 d2) else (snZero, snZero)); let p3 := fcL l43 d3; snBracketRes (aOff 4 3) (snAdd (snAdd (snAdd p0.1 p1.1) p2.1) p3.1) (snAdd (snAdd (snAdd p0.2 p1.2) p2.2) p3.2)) else 0)) else 0)
      let r50 : Nat := (if (act 5) then ((if (act 0) then (let p := fcL l50 d0; snBracketRes (aOff 5 0) p.1 p.2) else 0)) else 0)
      let r51 : Nat := (if (act 5) then ((if (act 1) then (let p0 := (if (act 0) then (fcT l50 l10 d0) else (snZero, snZero)); let p1 := fcL l51 d1; snBracketRes (aOff 5 1) (snAdd p0.1 p1.1) (snAdd p0.2 p1.2)) else 0)) else 0)
      let r52 : Nat := (if (act 5) then ((if (act 2) then (let p0 := (if (act 0) then (fcT l50 l20 d0) else (snZero, snZero)); let p1 := (if (act 1) then (fcT l51 l21 d1) else (snZero, snZero)); let p2 := fcL l52 d2; snBracketRes (aOff 5 2) (snAdd (snAdd p0.1 p1.1) p2.1) (snAdd (snAdd p0.2 p1.2) p2.2)) else 0)) else 0)
      let r53 : Nat := (if (act 5) then ((if (act 3) then (let p0 := (if (act 0) then (fcT l50 l30 d0) else (snZero, snZero)); let p1 := (if (act 1) then (fcT l51 l31 d1) else (snZero, snZero)); let p2 := (if (act 2) then (fcT l52 l32 d2) else (snZero, snZero)); let p3 := fcL l53 d3; snBracketRes (aOff 5 3) (snAdd (snAdd (snAdd p0.1 p1.1) p2.1) p3.1) (snAdd (snAdd (snAdd p0.2 p1.2) p2.2) p3.2)) else 0)) else 0)
      let r54 : Nat := (if (act 5) then ((if (act 4) then (let p0 := (if (act 0) then (fcT l50 l40 d0) else (snZero, snZero)); let p1 := (if (act 1) then (fcT l51 l41 d1) else (snZero, snZero)); let p2 := (if (act 2) then (fcT l52 l42 d2) else (snZero, snZero)); let p3 := (if (act 3) then (fcT l53 l43 d3) else (snZero, snZero)); let p4 := fcL l54 d4; snBracketRes (aOff 5 4) (snAdd (snAdd (snAdd (snAdd p0.1 p1.1) p2.1) p3.1) p4.1) (snAdd (snAdd (snAdd (snAdd p0.2 p1.2) p2.2) p3.2) p4.2)) else 0)) else 0)
      let rRes (i j : Fin 6) : Nat :=
        match i.val, j.val with
        | 1, 0 => r10 | 2, 0 => r20 | 2, 1 => r21 | 3, 0 => r30 | 3, 1 => r31 | 3, 2 => r32
        | 4, 0 => r40 | 4, 1 => r41 | 4, 2 => r42 | 4, 3 => r43
        | 5, 0 => r50 | 5, 1 => r51 | 5, 2 => r52 | 5, 3 => r53 | 5, 4 => r54 | _, _ => 0
      let ldlOff (i j : Fin 6) : ℝ :=
        match i.val, j.val with
        | 1, 0 => LR 1 0 * DR 0 | 2, 0 => LR 2 0 * DR 0
        | 2, 1 => LR 2 0 * LR 1 0 * DR 0 + LR 2 1 * DR 1
        | 3, 0 => LR 3 0 * DR 0 | 3, 1 => LR 3 0 * LR 1 0 * DR 0 + LR 3 1 * DR 1
        | 3, 2 => LR 3 0 * LR 2 0 * DR 0 + LR 3 1 * LR 2 1 * DR 1 + LR 3 2 * DR 2
        | 4, 0 => LR 4 0 * DR 0 | 4, 1 => LR 4 0 * LR 1 0 * DR 0 + LR 4 1 * DR 1
        | 4, 2 => LR 4 0 * LR 2 0 * DR 0 + LR 4 1 * LR 2 1 * DR 1 + LR 4 2 * DR 2
        | 4, 3 => LR 4 0 * LR 3 0 * DR 0 + LR 4 1 * LR 3 1 * DR 1 + LR 4 2 * LR 3 2 * DR 2 + LR 4 3 * DR 3
        | 5, 0 => LR 5 0 * DR 0 | 5, 1 => LR 5 0 * LR 1 0 * DR 0 + LR 5 1 * DR 1
        | 5, 2 => LR 5 0 * LR 2 0 * DR 0 + LR 5 1 * LR 2 1 * DR 1 + LR 5 2 * DR 2
        | 5, 3 => LR 5 0 * LR 3 0 * DR 0 + LR 5 1 * LR 3 1 * DR 1 + LR 5 2 * LR 3 2 * DR 2 + LR 5 3 * DR 3
        | 5, 4 => LR 5 0 * LR 4 0 * DR 0 + LR 5 1 * LR 4 1 * DR 1 + LR 5 2 * LR 4 2 * DR 2 + LR 5 3 * LR 4 3 * DR 3 + LR 5 4 * DR 4
        | _, _ => 0
      have hr_bd : ∀ i j : Fin 6, i.val > j.val → act i = true → act j = true →
          |(snZ (aOff i j) : ℝ) / P - ldlOff i j| ≤ (rRes i j : ℝ) / P := by
        have hT0 : ∀ (b0 : Bool) (a b : SN) (d : Nat),
            b0 = false → (b0 = false → a = snZero ∨ b = snZero) →
            (snZ ((if b0 then (fcT a b d) else (snZero, snZero))).1 : ℝ) / P ≤
              ((snZ a : ℝ) / Q28) * ((snZ b : ℝ) / Q28) * ((d : ℝ) / P) ∧
            ((snZ a : ℝ) / Q28) * ((snZ b : ℝ) / Q28) * ((d : ℝ) / P) ≤
              (snZ ((if b0 then (fcT a b d) else (snZero, snZero))).2 : ℝ) / P := by
          intro b0 a b d hf hab; subst hf; rcases hab rfl with rfl | rfl <;> simp [snZero, snZ]
        have hT : ∀ (b0 : Bool) (a b : SN) (d : Nat), (b0 = false → a = snZero ∨ b = snZero) →
            (snZ ((if b0 then (fcT a b d) else (snZero, snZero))).1 : ℝ) / P ≤
              ((snZ a : ℝ) / Q28) * ((snZ b : ℝ) / Q28) * ((d : ℝ) / P) ∧
            ((snZ a : ℝ) / Q28) * ((snZ b : ℝ) / Q28) * ((d : ℝ) / P) ≤
              (snZ ((if b0 then (fcT a b d) else (snZero, snZero))).2 : ℝ) / P := by
          intro b0 a b d hab; cases b0
          · exact hT0 false a b d rfl hab
          · exact fcT_bound a b d
        have hbrP : ∀ (t sL sH : SN) (x : ℝ), (snZ sL : ℝ) / P ≤ x → x ≤ (snZ sH : ℝ) / P →
            |(snZ t : ℝ) / P - x| ≤ (snBracketRes t sL sH : ℝ) / P := fun t sL sH x h1 h2 => by
          have hb := snBracketRes_spec t sL sH (t := x * P) ((div_le_iff₀ hpS).mp h1) ((le_div_iff₀ hpS).mp h2)
          rw [show (snZ t : ℝ) / P - x = ((snZ t : ℝ) - x * P) / P by field_simp, abs_div, abs_of_pos hpS]
          exact div_le_div_of_nonneg_right hb (le_of_lt hpS)
        have hfcL : ∀ (l : SN) (d : Nat),
            (snZ (fcL l d).1 : ℝ) / P ≤ ((snZ l : ℝ) / Q28) * ((d : ℝ) / P) ∧
            ((snZ l : ℝ) / Q28) * ((d : ℝ) / P) ≤ (snZ (fcL l d).2 : ℝ) / P := fun l d => fcL_bound l d
        intro i j hij hi hj
        have hiv_lt : i.val < 6 := i.isLt
        have hjv_lt : j.val < 6 := j.isLt
        have hv0 : (0 : Fin 6).val = 0 := rfl; have hv1 : (1 : Fin 6).val = 1 := rfl
        have hv2 : (2 : Fin 6).val = 2 := rfl; have hv3 : (3 : Fin 6).val = 3 := rfl
        have hv4 : (4 : Fin 6).val = 4 := rfl; have hv5 : (5 : Fin 6).val = 5 := rfl
        match hiv : i.val, hjv : j.val with
        | 1, 0 =>
          have h1 : i = (1 : Fin 6) := Fin.ext hiv; have h0' : j = (0 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r10, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          exact hbrP (aOff 1 0) _ _ _ (hfcL l10 d0).1 (hfcL l10 d0).2
        | 2, 0 =>
          have h1 : i = (2 : Fin 6) := Fin.ext hiv; have h0' : j = (0 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r20, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          exact hbrP (aOff 2 0) _ _ _ (hfcL l20 d0).1 (hfcL l20 d0).2
        | 2, 1 =>
          have h1 : i = (2 : Fin 6) := Fin.ext hiv; have h0' : j = (1 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r21, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          have h0 := hT (act 0) l20 l10 d0 (fun hf => Or.inl (hl20_f (Or.inl hf)))
          exact hbrP (aOff 2 1) _ _ _ (by rw [snZ_add]; push_cast; rw [add_div]; linarith only [h0.1, (hfcL l21 d1).1])
                                      (by rw [snZ_add]; push_cast; rw [add_div]; linarith only [h0.2, (hfcL l21 d1).2])
        | 3, 0 =>
          have h1 : i = (3 : Fin 6) := Fin.ext hiv; have h0' : j = (0 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r30, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          exact hbrP (aOff 3 0) _ _ _ (hfcL l30 d0).1 (hfcL l30 d0).2
        | 3, 1 =>
          have h1 : i = (3 : Fin 6) := Fin.ext hiv; have h0' : j = (1 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r31, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          have h0 := hT (act 0) l30 l10 d0 (fun hf => Or.inl (hl30_f (Or.inl hf)))
          exact hbrP (aOff 3 1) _ _ _ (by rw [snZ_add]; push_cast; rw [add_div]; linarith only [h0.1, (hfcL l31 d1).1])
                                      (by rw [snZ_add]; push_cast; rw [add_div]; linarith only [h0.2, (hfcL l31 d1).2])
        | 3, 2 =>
          have h1 : i = (3 : Fin 6) := Fin.ext hiv; have h0' : j = (2 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r32, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          have h0 := hT (act 0) l30 l20 d0 (fun hf => Or.inl (hl30_f (Or.inl hf)))
          have h1' := hT (act 1) l31 l21 d1 (fun hf => Or.inl (hl31_f (Or.inl hf)))
          exact hbrP (aOff 3 2) _ _ _ (by simp only [snZ_add]; push_cast; simp only [add_div]; linarith only [h0.1, h1'.1, (hfcL l32 d2).1])
                                      (by simp only [snZ_add]; push_cast; simp only [add_div]; linarith only [h0.2, h1'.2, (hfcL l32 d2).2])
        | 4, 0 =>
          have h1 : i = (4 : Fin 6) := Fin.ext hiv; have h0' : j = (0 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r40, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          exact hbrP (aOff 4 0) _ _ _ (hfcL l40 d0).1 (hfcL l40 d0).2
        | 4, 1 =>
          have h1 : i = (4 : Fin 6) := Fin.ext hiv; have h0' : j = (1 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r41, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          have h0 := hT (act 0) l40 l10 d0 (fun hf => Or.inl (hl40_f (Or.inl hf)))
          exact hbrP (aOff 4 1) _ _ _ (by rw [snZ_add]; push_cast; rw [add_div]; linarith only [h0.1, (hfcL l41 d1).1])
                                      (by rw [snZ_add]; push_cast; rw [add_div]; linarith only [h0.2, (hfcL l41 d1).2])
        | 4, 2 =>
          have h1 : i = (4 : Fin 6) := Fin.ext hiv; have h0' : j = (2 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r42, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          have h0 := hT (act 0) l40 l20 d0 (fun hf => Or.inl (hl40_f (Or.inl hf)))
          have h1' := hT (act 1) l41 l21 d1 (fun hf => Or.inl (hl41_f (Or.inl hf)))
          exact hbrP (aOff 4 2) _ _ _ (by simp only [snZ_add]; push_cast; simp only [add_div]; linarith only [h0.1, h1'.1, (hfcL l42 d2).1])
                                      (by simp only [snZ_add]; push_cast; simp only [add_div]; linarith only [h0.2, h1'.2, (hfcL l42 d2).2])
        | 4, 3 =>
          have h1 : i = (4 : Fin 6) := Fin.ext hiv; have h0' : j = (3 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r43, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          have h0 := hT (act 0) l40 l30 d0 (fun hf => Or.inl (hl40_f (Or.inl hf)))
          have h1' := hT (act 1) l41 l31 d1 (fun hf => Or.inl (hl41_f (Or.inl hf)))
          have h2 := hT (act 2) l42 l32 d2 (fun hf => Or.inl (hl42_f (Or.inl hf)))
          exact hbrP (aOff 4 3) _ _ _ (by simp only [snZ_add]; push_cast; simp only [add_div]; linarith only [h0.1, h1'.1, h2.1, (hfcL l43 d3).1])
                                      (by simp only [snZ_add]; push_cast; simp only [add_div]; linarith only [h0.2, h1'.2, h2.2, (hfcL l43 d3).2])
        | 5, 0 =>
          have h1 : i = (5 : Fin 6) := Fin.ext hiv; have h0' : j = (0 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r50, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          exact hbrP (aOff 5 0) _ _ _ (hfcL l50 d0).1 (hfcL l50 d0).2
        | 5, 1 =>
          have h1 : i = (5 : Fin 6) := Fin.ext hiv; have h0' : j = (1 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r51, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          have h0 := hT (act 0) l50 l10 d0 (fun hf => Or.inl (hl50_f (Or.inl hf)))
          exact hbrP (aOff 5 1) _ _ _ (by rw [snZ_add]; push_cast; rw [add_div]; linarith only [h0.1, (hfcL l51 d1).1])
                                      (by rw [snZ_add]; push_cast; rw [add_div]; linarith only [h0.2, (hfcL l51 d1).2])
        | 5, 2 =>
          have h1 : i = (5 : Fin 6) := Fin.ext hiv; have h0' : j = (2 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r52, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          have h0 := hT (act 0) l50 l20 d0 (fun hf => Or.inl (hl50_f (Or.inl hf)))
          have h1' := hT (act 1) l51 l21 d1 (fun hf => Or.inl (hl51_f (Or.inl hf)))
          exact hbrP (aOff 5 2) _ _ _ (by simp only [snZ_add]; push_cast; simp only [add_div]; linarith only [h0.1, h1'.1, (hfcL l52 d2).1])
                                      (by simp only [snZ_add]; push_cast; simp only [add_div]; linarith only [h0.2, h1'.2, (hfcL l52 d2).2])
        | 5, 3 =>
          have h1 : i = (5 : Fin 6) := Fin.ext hiv; have h0' : j = (3 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r53, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          have h0 := hT (act 0) l50 l30 d0 (fun hf => Or.inl (hl50_f (Or.inl hf)))
          have h1' := hT (act 1) l51 l31 d1 (fun hf => Or.inl (hl51_f (Or.inl hf)))
          have h2 := hT (act 2) l52 l32 d2 (fun hf => Or.inl (hl52_f (Or.inl hf)))
          exact hbrP (aOff 5 3) _ _ _ (by simp only [snZ_add]; push_cast; simp only [add_div]; linarith only [h0.1, h1'.1, h2.1, (hfcL l53 d3).1])
                                      (by simp only [snZ_add]; push_cast; simp only [add_div]; linarith only [h0.2, h1'.2, h2.2, (hfcL l53 d3).2])
        | 5, 4 =>
          have h1 : i = (5 : Fin 6) := Fin.ext hiv; have h0' : j = (4 : Fin 6) := Fin.ext hjv; subst h1 h0'
          simp only [rRes, r54, ldlOff, LR, DR, dVec, hi, hj, ↓reduceIte, hv0, hv1, hv2, hv3, hv4, hv5]
          have h0 := hT (act 0) l50 l40 d0 (fun hf => Or.inl (hl50_f (Or.inl hf)))
          have h1' := hT (act 1) l51 l41 d1 (fun hf => Or.inl (hl51_f (Or.inl hf)))
          have h2 := hT (act 2) l52 l42 d2 (fun hf => Or.inl (hl52_f (Or.inl hf)))
          have h3 := hT (act 3) l53 l43 d3 (fun hf => Or.inl (hl53_f (Or.inl hf)))
          exact hbrP (aOff 5 4) _ _ _ (by simp only [snZ_add]; push_cast; simp only [add_div]; linarith only [h0.1, h1'.1, h2.1, h3.1, (hfcL l54 d4).1])
                                      (by simp only [snZ_add]; push_cast; simp only [add_div]; linarith only [h0.2, h1'.2, h2.2, h3.2, (hfcL l54 d4).2])
        | 0, _ => omega
        | 1, _ + 1 => omega
        | 2, _ + 2 => omega
        | 3, _ + 3 => omega
        | 4, _ + 4 => omega
        | 5, _ + 5 => omega
        | _ + 6, _ => omega
      have hmOff1 := off_matrix_lb h w act hr (fun i j => OxCompact.Partial2.partial2 j i ff ξ - (snZ (aOff i j) : ℝ) / P) hact_f hact_w
        (fun i j _ hi hj => by simp only [hr, aOff, pMR, hi, hj, ↓reduceIte]; exact siMidRad_spec (by rw [he_eq i j]; exact hAE.e_mem i j hi hj ξ hξ))
      have hmOff2 := off_matrix_lb h w act rRes (fun i j => (snZ (aOff i j) : ℝ) / P - ldlOff i j) hact_f hact_w hr_bd
      -- 4. Diagonal shift bound
      let sqC (l : SN) (d : Nat) : Nat := snNatCeilShift56 (Nat.mul (Nat.mul (snAbs l) (snAbs l)) d)
      let mOff (i : Fin 6) : Nat := (if (act i) then (∑ j : Fin 6, if j ≠ i then snNatCeilDiv (Nat.mul (rRes (max i j) (min i j)) (w j)) (w i) else 0) else 0)
      let mDiag (i : Fin 6) : Nat :=
        match i.val with
        | 0 => d0
        | 1 => Nat.add ((if (act 0) then (sqC l10 d0) else 0)) d1
        | 2 => Nat.add (Nat.add ((if (act 0) then (sqC l20 d0) else 0)) ((if (act 1) then (sqC l21 d1) else 0))) d2
        | 3 => Nat.add (Nat.add (Nat.add ((if (act 0) then (sqC l30 d0) else 0)) ((if (act 1) then (sqC l31 d1) else 0))) ((if (act 2) then (sqC l32 d2) else 0))) d3
        | 4 => Nat.add (Nat.add (Nat.add (Nat.add ((if (act 0) then (sqC l40 d0) else 0)) ((if (act 1) then (sqC l41 d1) else 0))) ((if (act 2) then (sqC l42 d2) else 0))) ((if (act 3) then (sqC l43 d3) else 0))) d4
        | _ => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add ((if (act 0) then (sqC l50 d0) else 0)) ((if (act 1) then (sqC l51 d1) else 0))) ((if (act 2) then (sqC l52 d2) else 0))) ((if (act 3) then (sqC l53 d3) else 0))) ((if (act 4) then (sqC l54 d4) else 0))) d5
      let ldlDiag (i : Fin 6) : ℝ :=
        match i.val with
        | 0 => DR 0 | 1 => LR 1 0 * LR 1 0 * DR 0 + DR 1
        | 2 => LR 2 0 * LR 2 0 * DR 0 + LR 2 1 * LR 2 1 * DR 1 + DR 2
        | 3 => LR 3 0 * LR 3 0 * DR 0 + LR 3 1 * LR 3 1 * DR 1 + LR 3 2 * LR 3 2 * DR 2 + DR 3
        | 4 => LR 4 0 * LR 4 0 * DR 0 + LR 4 1 * LR 4 1 * DR 1 + LR 4 2 * LR 4 2 * DR 2 + LR 4 3 * LR 4 3 * DR 3 + DR 4
        | _ => LR 5 0 * LR 5 0 * DR 0 + LR 5 1 * LR 5 1 * DR 1 + LR 5 2 * LR 5 2 * DR 2 + LR 5 3 * LR 5 3 * DR 3 + LR 5 4 * LR 5 4 * DR 4 + DR 5
      have hdiag_lb : ∀ i : Fin 6,
          -(((if (act i) then (snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (lam i) (snSubPos (.pos (Nat.add (mDiag i) (mOff i))) (aDiag i))) (w i)) (w i))) else 0) : Nat) : ℝ) / P ≤
          (1 / 2 : ℝ) * (OxCompact.Partial2.partial2 i i ff ξ - (off i : ℝ) / P - ldlDiag i - (mOff i : ℝ) / P) * (h i) ^ 2 := by
        intro i
        cases hi : act i with
        | false => simp [hact_f i hi]
        | true =>
          have hsqB : ∀ (b0 : Bool) (l : SN) (d : Nat), (b0 = false → l = snZero) →
              ((snZ l : ℝ) / Q28) * ((snZ l : ℝ) / Q28) * ((d : ℝ) / P) ≤ (((if b0 then (sqC l d) else 0) : Nat) : ℝ) / P := by
            intro b0 l d hl; cases b0
            · simp [hl rfl, snZero, snZ]
            · exact sqC_bound l d
          have hmd : ldlDiag i ≤ (mDiag i : ℝ) / P := by
            have hv0 : (0 : Fin 6).val = 0 := rfl; have hv1 : (1 : Fin 6).val = 1 := rfl
            have hv2 : (2 : Fin 6).val = 2 := rfl; have hv3 : (3 : Fin 6).val = 3 := rfl
            have hv4 : (4 : Fin 6).val = 4 := rfl; have hv5 : (5 : Fin 6).val = 5 := rfl
            fin_cases i
            · simp only [ldlDiag, mDiag, DR, dVec, le_refl]
            · simp only [ldlDiag, mDiag, LR, DR, dVec, hv0, hv1, hv2, hv3, hv4, hv5, Nat.add_eq, Nat.cast_add, add_div]
              exact add_le_add (hsqB (act 0) l10 d0 (fun hf => hl10_f (Or.inl hf))) le_rfl
            · simp only [ldlDiag, mDiag, LR, DR, dVec, hv0, hv1, hv2, hv3, hv4, hv5, Nat.add_eq, Nat.cast_add, add_div]
              exact add_le_add (add_le_add (hsqB (act 0) l20 d0 (fun hf => hl20_f (Or.inl hf))) (hsqB (act 1) l21 d1 (fun hf => hl21_f (Or.inl hf)))) le_rfl
            · simp only [ldlDiag, mDiag, LR, DR, dVec, hv0, hv1, hv2, hv3, hv4, hv5, Nat.add_eq, Nat.cast_add, add_div]
              exact add_le_add (add_le_add (add_le_add (hsqB (act 0) l30 d0 (fun hf => hl30_f (Or.inl hf))) (hsqB (act 1) l31 d1 (fun hf => hl31_f (Or.inl hf))))
                (hsqB (act 2) l32 d2 (fun hf => hl32_f (Or.inl hf)))) le_rfl
            · simp only [ldlDiag, mDiag, LR, DR, dVec, hv0, hv1, hv2, hv3, hv4, hv5, Nat.add_eq, Nat.cast_add, add_div]
              exact add_le_add (add_le_add (add_le_add (add_le_add (hsqB (act 0) l40 d0 (fun hf => hl40_f (Or.inl hf))) (hsqB (act 1) l41 d1 (fun hf => hl41_f (Or.inl hf))))
                (hsqB (act 2) l42 d2 (fun hf => hl42_f (Or.inl hf)))) (hsqB (act 3) l43 d3 (fun hf => hl43_f (Or.inl hf)))) le_rfl
            · simp only [ldlDiag, mDiag, LR, DR, dVec, hv0, hv1, hv2, hv3, hv4, hv5, Nat.add_eq, Nat.cast_add, add_div]
              exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hsqB (act 0) l50 d0 (fun hf => hl50_f (Or.inl hf))) (hsqB (act 1) l51 d1 (fun hf => hl51_f (Or.inl hf))))
                (hsqB (act 2) l52 d2 (fun hf => hl52_f (Or.inl hf)))) (hsqB (act 3) l53 d3 (fun hf => hl53_f (Or.inl hf))))
                (hsqB (act 4) l54 d4 (fun hf => hl54_f (Or.inl hf)))) le_rfl
          have hHlo : (snZ (siLoSN (e.get i i)) : ℝ) / P ≤ OxCompact.Partial2.partial2 i i ff ξ :=
            siLoSN_spec (by rw [he_eq i i]; exact hAE.e_mem i i hi hi ξ hξ)
          have haD : (snZ (aDiag i) : ℝ) / P = (snZ (siLoSN (e.get i i)) : ℝ) / P - (off i : ℝ) / P + (lam i : ℝ) / P := by
            simp only [aDiag, hi, ↓reduceIte]; rw [snZ_add, snZ_sub]; simp only [snZ]; push_cast; ring
          set defI := snSubPos (.pos (Nat.add (mDiag i) (mOff i))) (aDiag i)
          have hdef : ((mDiag i : ℝ) + (mOff i : ℝ) - (snZ (aDiag i) : ℝ)) ≤ (defI : ℝ) := by
            have hd := snSubPos_spec (.pos (Nat.add (mDiag i) (mOff i))) (aDiag i)
            change ((Nat.add (mDiag i) (mOff i) : Nat) : ℝ) - (snZ (aDiag i) : ℝ) ≤ (defI : ℝ) at hd
            rw [Nat.add_eq, Nat.cast_add] at hd; exact hd
          have hgap : -(((lam i : ℝ) + (defI : ℝ)) / P) ≤
              OxCompact.Partial2.partial2 i i ff ξ - (off i : ℝ) / P - ldlDiag i - (mOff i : ℝ) / P := by
            have hd := div_le_div_of_nonneg_right hdef (le_of_lt hpS)
            rw [sub_div, add_div] at hd; rw [add_div]; linarith only [hd, hHlo, haD, hmd]
          have hsqh : (h i) ^ 2 ≤ ((w i : ℝ) / P) ^ 2 := by
            have hdb := V2Sound.sBoxOk_delta_bound hb hx i
            exact (sq_abs (h i)) ▸ by nlinarith only [abs_nonneg (h i), hdb]
          have hc := snNatCeilShift113_spec (Nat.mul (Nat.mul (Nat.add (lam i) defI) (w i)) (w i)); simp only [Nat.mul_eq, Nat.add_eq] at hc; push_cast at hc
          have hsh : (1 / 2 : ℝ) * (((lam i : ℝ) + (defI : ℝ)) / P) * ((w i : ℝ) / P) ^ 2 ≤
              (snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (lam i) defI) (w i)) (w i)) : ℝ) / P := by
            rw [show (1 / 2 : ℝ) * (((lam i : ℝ) + (defI : ℝ)) / P) * ((w i : ℝ) / P) ^ 2 =
                  ((lam i : ℝ) + (defI : ℝ)) * (w i : ℝ) * (w i : ℝ) / (2 * P * P * P) by ring,
                div_le_div_iff₀ (by positivity) hpS]; simp only [Nat.mul_eq, Nat.add_eq] at hc ⊢; nlinarith only [hc, hpS]
          simp only [↓reduceIte, neg_div]
          have h1 : (1 / 2 : ℝ) * (-(((lam i : ℝ) + (defI : ℝ)) / P)) * (h i) ^ 2 ≤
              (1 / 2 : ℝ) * (OxCompact.Partial2.partial2 i i ff ξ - (off i : ℝ) / P - ldlDiag i - (mOff i : ℝ) / P) * (h i) ^ 2 := by
            nlinarith only [hgap, sq_nonneg (h i)]
          have h2 : (1 / 2 : ℝ) * (((lam i : ℝ) + (defI : ℝ)) / P) * (h i) ^ 2 ≤
              (1 / 2 : ℝ) * (((lam i : ℝ) + (defI : ℝ)) / P) * ((w i : ℝ) / P) ^ 2 :=
            mul_le_mul_of_nonneg_left hsqh (by positivity)
          linarith only [h1, h2, hsh]
      have hsym_p2 : ∀ i j : Fin 6, OxCompact.Partial2.partial2 j i ff ξ = OxCompact.Partial2.partial2 i j ff ξ :=
        fun i j => OxCompact.Partial2.partial2_comm (hAE.diff2 ξ hξ) j i
      have hquad_exp : ∑ i : Fin 6, ∑ j : Fin 6, h i * h j * OxCompact.Partial2.partial2 j i ff ξ =
          (∑ i : Fin 6, OxCompact.Partial2.partial2 i i ff ξ * (h i) ^ 2) +
          2 * (h 1 * h 0 * OxCompact.Partial2.partial2 0 1 ff ξ + h 2 * h 0 * OxCompact.Partial2.partial2 0 2 ff ξ +
               h 2 * h 1 * OxCompact.Partial2.partial2 1 2 ff ξ + h 3 * h 0 * OxCompact.Partial2.partial2 0 3 ff ξ +
               h 3 * h 1 * OxCompact.Partial2.partial2 1 3 ff ξ + h 3 * h 2 * OxCompact.Partial2.partial2 2 3 ff ξ +
               h 4 * h 0 * OxCompact.Partial2.partial2 0 4 ff ξ + h 4 * h 1 * OxCompact.Partial2.partial2 1 4 ff ξ +
               h 4 * h 2 * OxCompact.Partial2.partial2 2 4 ff ξ + h 4 * h 3 * OxCompact.Partial2.partial2 3 4 ff ξ +
               h 5 * h 0 * OxCompact.Partial2.partial2 0 5 ff ξ + h 5 * h 1 * OxCompact.Partial2.partial2 1 5 ff ξ +
               h 5 * h 2 * OxCompact.Partial2.partial2 2 5 ff ξ + h 5 * h 3 * OxCompact.Partial2.partial2 3 5 ff ξ +
               h 5 * h 4 * OxCompact.Partial2.partial2 4 5 ff ξ) := by
        simp only [Fin.sum_univ_six, hsym_p2 1 0, hsym_p2 2 0, hsym_p2 2 1, hsym_p2 3 0, hsym_p2 3 1, hsym_p2 3 2,
          hsym_p2 4 0, hsym_p2 4 1, hsym_p2 4 2, hsym_p2 4 3, hsym_p2 5 0, hsym_p2 5 1, hsym_p2 5 2, hsym_p2 5 3, hsym_p2 5 4]
        ring
      have hldl := ldl_expand h DR LR
      have hmOff_eq : ∀ i : Fin 6, mOff i =
        match i.val with
        | 0 => (if (act 0) then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 (w 1)) (w 0)) (snNatCeilDiv (Nat.mul r20 (w 2)) (w 0))) (snNatCeilDiv (Nat.mul r30 (w 3)) (w 0))) (snNatCeilDiv (Nat.mul r40 (w 4)) (w 0))) (snNatCeilDiv (Nat.mul r50 (w 5)) (w 0))) else 0)
        | 1 => (if (act 1) then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r10 (w 0)) (w 1)) (snNatCeilDiv (Nat.mul r21 (w 2)) (w 1))) (snNatCeilDiv (Nat.mul r31 (w 3)) (w 1))) (snNatCeilDiv (Nat.mul r41 (w 4)) (w 1))) (snNatCeilDiv (Nat.mul r51 (w 5)) (w 1))) else 0)
        | 2 => (if (act 2) then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r20 (w 0)) (w 2)) (snNatCeilDiv (Nat.mul r21 (w 1)) (w 2))) (snNatCeilDiv (Nat.mul r32 (w 3)) (w 2))) (snNatCeilDiv (Nat.mul r42 (w 4)) (w 2))) (snNatCeilDiv (Nat.mul r52 (w 5)) (w 2))) else 0)
        | 3 => (if (act 3) then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r30 (w 0)) (w 3)) (snNatCeilDiv (Nat.mul r31 (w 1)) (w 3))) (snNatCeilDiv (Nat.mul r32 (w 2)) (w 3))) (snNatCeilDiv (Nat.mul r43 (w 4)) (w 3))) (snNatCeilDiv (Nat.mul r53 (w 5)) (w 3))) else 0)
        | 4 => (if (act 4) then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r40 (w 0)) (w 4)) (snNatCeilDiv (Nat.mul r41 (w 1)) (w 4))) (snNatCeilDiv (Nat.mul r42 (w 2)) (w 4))) (snNatCeilDiv (Nat.mul r43 (w 3)) (w 4))) (snNatCeilDiv (Nat.mul r54 (w 5)) (w 4))) else 0)
        | _ => (if (act 5) then (Nat.add (Nat.add (Nat.add (Nat.add (snNatCeilDiv (Nat.mul r50 (w 0)) (w 5)) (snNatCeilDiv (Nat.mul r51 (w 1)) (w 5))) (snNatCeilDiv (Nat.mul r52 (w 2)) (w 5))) (snNatCeilDiv (Nat.mul r53 (w 3)) (w 5))) (snNatCeilDiv (Nat.mul r54 (w 4)) (w 5))) else 0) :=
        fun i => mOff_sum_eq act w rRes i
      let linC (i : Fin 6) : Nat := (if (act i) then (snNatCeilShift56 (Nat.mul (Nat.add (match i.val with
        | 0 => 0 | 1 => snBracketRes g1 (snAdd q10.1 y1) (snAdd q10.2 y1)
        | 2 => snBracketRes g2 (snAdd (snAdd q20.1 q21.1) y2) (snAdd (snAdd q20.2 q21.2) y2)
        | 3 => snBracketRes g3 (snAdd (snAdd (snAdd q30.1 q31.1) q32.1) y3) (snAdd (snAdd (snAdd q30.2 q31.2) q32.2) y3)
        | 4 => snBracketRes g4 (snAdd (snAdd (snAdd (snAdd q40.1 q41.1) q42.1) q43.1) y4) (snAdd (snAdd (snAdd (snAdd q40.2 q41.2) q42.2) q43.2) y4)
        | _ => snBracketRes g5 (snAdd (snAdd (snAdd (snAdd (snAdd q50.1 q51.1) q52.1) q53.1) q54.1) y5) (snAdd (snAdd (snAdd (snAdd (snAdd q50.2 q51.2) q52.2) q53.2) q54.2) y5)) (gp i).2) (w i))) else 0)
      let shC (i : Fin 6) : Nat := (if (act i) then (snNatCeilShift113 (Nat.mul (Nat.mul (Nat.add (lam i) (snSubPos (.pos (Nat.add (mDiag i) (mOff i))) (aDiag i))) (w i)) (w i))) else 0)
      let qC (i : Fin 6) : Nat := (if (act i) then (snNatCeilDiv (Nat.mul (snAbs (yS i)) (snAbs (yS i))) (Nat.mul 2 (dVec i))) else 0)
      have hcostR : (∑ i : Fin 6, (linC i : ℝ)) + (∑ i : Fin 6, (shC i : ℝ)) + (∑ i : Fin 6, (qC i : ℝ)) < (vLo : ℝ) := by
        have hN : (∑ i : Fin 6, linC i) + (∑ i : Fin 6, shC i) + (∑ i : Fin 6, qC i) + 1 ≤ vLo := by
          have hv0 : (0 : Fin 6).val = 0 := rfl; have hv1 : (1 : Fin 6).val = 1 := rfl
          have hv2 : (2 : Fin 6).val = 2 := rfl; have hv3 : (3 : Fin 6).val = 3 := rfl
          have hv4 : (4 : Fin 6).val = 4 := rfl; have hv5 : (5 : Fin 6).val = 5 := rfl
          have hsh_id : ∀ (b : Bool) (l d : Nat) (a : SN) (wv n : Nat),
              (if b = true then snNatCeilShift113 (Nat.mul (Nat.mul (l + snSubPos (.pos (d + if b = true then n else 0)) a) wv) wv) else 0) =
              (if b = true then snNatCeilShift113 (Nat.mul (Nat.mul (l + snSubPos (.pos (d + n)) a) wv) wv) else 0) := by
            intro b l d a wv n; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [Fin.sum_univ_six, linC, shC, qC, hmOff_eq, mDiag, sqC, r10, r20, r21, r30, r31, r32, r40, r41, r42, r43, r50, r51, r52, r53, r54,
            fcL, fcT, yS, dVec, g0, g1, g2, g3, g4, g5, gp, hv0, hv1, hv2, hv3, hv4, hv5, Nat.zero_add, Nat.add_eq] at hcost_f ⊢
          simp only [hsh_id]
          omega
        have hR : (((∑ i : Fin 6, linC i) + (∑ i : Fin 6, shC i) + (∑ i : Fin 6, qC i) + 1 : Nat) : ℝ) ≤ (vLo : ℝ) := Nat.cast_le.mpr hN
        push_cast at hR; linarith only [hR]
      have hcostD := div_lt_div_of_pos_right hcostR hpS
      have hq_sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hq_k k
      have hd_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hdiag_lb i
      have hlin_sum : -(∑ i : Fin 6, (linC i : ℝ)) / P ≤
          (∑ i : Fin 6, h i * OxCompact.Partial2.partial1 i ff c) - (∑ k : Fin 6, yR k * z k) := by
        have hid : (∑ i : Fin 6, h i * OxCompact.Partial2.partial1 i ff c) - (∑ k : Fin 6, yR k * z k) =
            (h 0 * (OxCompact.Partial2.partial1 0 ff c - yR 0)) +
            (h 1 * (OxCompact.Partial2.partial1 1 ff c - (yR 1 + ∑ j : Fin 6, if (1 : Fin 6).val > j.val then LR 1 j * yR j else 0))) +
            (h 2 * (OxCompact.Partial2.partial1 2 ff c - (yR 2 + ∑ j : Fin 6, if (2 : Fin 6).val > j.val then LR 2 j * yR j else 0))) +
            (h 3 * (OxCompact.Partial2.partial1 3 ff c - (yR 3 + ∑ j : Fin 6, if (3 : Fin 6).val > j.val then LR 3 j * yR j else 0))) +
            (h 4 * (OxCompact.Partial2.partial1 4 ff c - (yR 4 + ∑ j : Fin 6, if (4 : Fin 6).val > j.val then LR 4 j * yR j else 0))) +
            (h 5 * (OxCompact.Partial2.partial1 5 ff c - (yR 5 + ∑ j : Fin 6, if (5 : Fin 6).val > j.val then LR 5 j * yR j else 0))) := by
          simp only [z, Fin.sum_univ_six, Fin.isValue, gt_iff_lt, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
            show ¬ (0 < 0) by decide, show ¬ (1 < 0) by decide, show ¬ (2 < 0) by decide, show ¬ (3 < 0) by decide, show ¬ (4 < 0) by decide, show ¬ (5 < 0) by decide,
            show (0 < 1) by decide, show (0 < 2) by decide, show (0 < 3) by decide, show (0 < 4) by decide, show (0 < 5) by decide,
            show (1 < 2) by decide, show (1 < 3) by decide, show (1 < 4) by decide, show (1 < 5) by decide,
            show (2 < 3) by decide, show (2 < 4) by decide, show (2 < 5) by decide,
            show (3 < 4) by decide, show (3 < 5) by decide, show (4 < 5) by decide,
            show ¬ (1 < 1) by decide, show ¬ (2 < 1) by decide, show ¬ (3 < 1) by decide, show ¬ (4 < 1) by decide, show ¬ (5 < 1) by decide,
            show ¬ (2 < 2) by decide, show ¬ (3 < 2) by decide, show ¬ (4 < 2) by decide, show ¬ (5 < 2) by decide,
            show ¬ (3 < 3) by decide, show ¬ (4 < 3) by decide, show ¬ (5 < 3) by decide,
            show ¬ (4 < 4) by decide, show ¬ (5 < 4) by decide, show ¬ (5 < 5) by decide, ↓reduceIte]
          ring
        rw [hid, Fin.sum_univ_six]
        have hv0 : (0 : Fin 6).val = 0 := rfl; have hv1 : (1 : Fin 6).val = 1 := rfl
        have hv2 : (2 : Fin 6).val = 2 := rfl; have hv3 : (3 : Fin 6).val = 3 := rfl
        have hv4 : (4 : Fin 6).val = 4 := rfl; have hv5 : (5 : Fin 6).val = 5 := rfl
        simp only [linC, yS, g0, g1, g2, g3, g4, g5, gp, hv0, hv1, hv2, hv3, hv4, hv5, Nat.zero_add, Nat.add_eq, neg_div] at hl0 hl1 hl2 hl3 hl4 hl5 ⊢
        rw [add_div, add_div, add_div, add_div, add_div]
        linarith only [hl0, hl1, hl2, hl3, hl4, hl5]
      have hmo1 : -(∑ i : Fin 6, ((off i : ℝ) / P) * (h i) ^ 2) ≤
          2 * (h 1 * h 0 * (OxCompact.Partial2.partial2 0 1 ff ξ - (snZ (aOff 1 0) : ℝ) / P) +
               h 2 * h 0 * (OxCompact.Partial2.partial2 0 2 ff ξ - (snZ (aOff 2 0) : ℝ) / P) +
               h 2 * h 1 * (OxCompact.Partial2.partial2 1 2 ff ξ - (snZ (aOff 2 1) : ℝ) / P) +
               h 3 * h 0 * (OxCompact.Partial2.partial2 0 3 ff ξ - (snZ (aOff 3 0) : ℝ) / P) +
               h 3 * h 1 * (OxCompact.Partial2.partial2 1 3 ff ξ - (snZ (aOff 3 1) : ℝ) / P) +
               h 3 * h 2 * (OxCompact.Partial2.partial2 2 3 ff ξ - (snZ (aOff 3 2) : ℝ) / P) +
               h 4 * h 0 * (OxCompact.Partial2.partial2 0 4 ff ξ - (snZ (aOff 4 0) : ℝ) / P) +
               h 4 * h 1 * (OxCompact.Partial2.partial2 1 4 ff ξ - (snZ (aOff 4 1) : ℝ) / P) +
               h 4 * h 2 * (OxCompact.Partial2.partial2 2 4 ff ξ - (snZ (aOff 4 2) : ℝ) / P) +
               h 4 * h 3 * (OxCompact.Partial2.partial2 3 4 ff ξ - (snZ (aOff 4 3) : ℝ) / P) +
               h 5 * h 0 * (OxCompact.Partial2.partial2 0 5 ff ξ - (snZ (aOff 5 0) : ℝ) / P) +
               h 5 * h 1 * (OxCompact.Partial2.partial2 1 5 ff ξ - (snZ (aOff 5 1) : ℝ) / P) +
               h 5 * h 2 * (OxCompact.Partial2.partial2 2 5 ff ξ - (snZ (aOff 5 2) : ℝ) / P) +
               h 5 * h 3 * (OxCompact.Partial2.partial2 3 5 ff ξ - (snZ (aOff 5 3) : ℝ) / P) +
               h 5 * h 4 * (OxCompact.Partial2.partial2 4 5 ff ξ - (snZ (aOff 5 4) : ℝ) / P)) := by
        have : ∀ i : Fin 6, (if (act i) then (∑ j : Fin 6, if j ≠ i then (snNatCeilDiv (Nat.mul (hr (max i j) (min i j)) (w j)) (w i) : ℝ) else 0) else (0 : ℝ)) / P = (off i : ℝ) / P :=
          fun i => by unfold off; cases act i <;> simp
        simp only [show (pSNat56 : ℝ) = P from rfl, this, hsym_p2 0 1, hsym_p2 0 2, hsym_p2 1 2, hsym_p2 0 3, hsym_p2 1 3, hsym_p2 2 3,
          hsym_p2 0 4, hsym_p2 1 4, hsym_p2 2 4, hsym_p2 3 4, hsym_p2 0 5, hsym_p2 1 5, hsym_p2 2 5, hsym_p2 3 5, hsym_p2 4 5] at hmOff1
        exact hmOff1
      have hmo2 : -(∑ i : Fin 6, ((mOff i : ℝ) / P) * (h i) ^ 2) ≤
          2 * (h 1 * h 0 * ((snZ (aOff 1 0) : ℝ) / P - ldlOff 1 0) +
               h 2 * h 0 * ((snZ (aOff 2 0) : ℝ) / P - ldlOff 2 0) +
               h 2 * h 1 * ((snZ (aOff 2 1) : ℝ) / P - ldlOff 2 1) +
               h 3 * h 0 * ((snZ (aOff 3 0) : ℝ) / P - ldlOff 3 0) +
               h 3 * h 1 * ((snZ (aOff 3 1) : ℝ) / P - ldlOff 3 1) +
               h 3 * h 2 * ((snZ (aOff 3 2) : ℝ) / P - ldlOff 3 2) +
               h 4 * h 0 * ((snZ (aOff 4 0) : ℝ) / P - ldlOff 4 0) +
               h 4 * h 1 * ((snZ (aOff 4 1) : ℝ) / P - ldlOff 4 1) +
               h 4 * h 2 * ((snZ (aOff 4 2) : ℝ) / P - ldlOff 4 2) +
               h 4 * h 3 * ((snZ (aOff 4 3) : ℝ) / P - ldlOff 4 3) +
               h 5 * h 0 * ((snZ (aOff 5 0) : ℝ) / P - ldlOff 5 0) +
               h 5 * h 1 * ((snZ (aOff 5 1) : ℝ) / P - ldlOff 5 1) +
               h 5 * h 2 * ((snZ (aOff 5 2) : ℝ) / P - ldlOff 5 2) +
               h 5 * h 3 * ((snZ (aOff 5 3) : ℝ) / P - ldlOff 5 3) +
               h 5 * h 4 * ((snZ (aOff 5 4) : ℝ) / P - ldlOff 5 4)) := by
        have : ∀ i : Fin 6, (if (act i) then (∑ j : Fin 6, if j ≠ i then (snNatCeilDiv (Nat.mul (rRes (max i j) (min i j)) (w j)) (w i) : ℝ) else 0) else (0 : ℝ)) / P = (mOff i : ℝ) / P :=
          fun i => by unfold mOff; cases act i <;> simp
        simpa only [show (pSNat56 : ℝ) = P from rfl, this] using hmOff2
      have hsum_q' : -(∑ k : Fin 6, (qC k : ℝ)) / P ≤
          (1 / 2 : ℝ) * (∑ k : Fin 6, DR k * (z k) ^ 2) + ∑ k : Fin 6, yR k * z k := by
        have hrhs : ∑ k : Fin 6, (1 / 2 * DR k * (z k) ^ 2 + yR k * z k) =
            (1 / 2 : ℝ) * (∑ k : Fin 6, DR k * (z k) ^ 2) + ∑ k : Fin 6, yR k * z k := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hrhs] at hq_sum
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact le_trans (Finset.sum_le_sum fun k _ => by rw [neg_div]) hq_sum
      have hsum_d' : -(∑ i : Fin 6, (shC i : ℝ)) / P ≤
          (1 / 2 : ℝ) * ((∑ i : Fin 6, OxCompact.Partial2.partial2 i i ff ξ * (h i) ^ 2) -
            (∑ i : Fin 6, ((off i : ℝ) / P) * (h i) ^ 2) -
            (∑ i : Fin 6, ldlDiag i * (h i) ^ 2) -
            (∑ i : Fin 6, ((mOff i : ℝ) / P) * (h i) ^ 2)) := by
        have hrhs : ∑ i : Fin 6, (1 / 2 : ℝ) * (OxCompact.Partial2.partial2 i i ff ξ - (off i : ℝ) / P - ldlDiag i - (mOff i : ℝ) / P) * (h i) ^ 2 =
            (1 / 2 : ℝ) * ((∑ i : Fin 6, OxCompact.Partial2.partial2 i i ff ξ * (h i) ^ 2) -
              (∑ i : Fin 6, ((off i : ℝ) / P) * (h i) ^ 2) -
              (∑ i : Fin 6, ldlDiag i * (h i) ^ 2) -
              (∑ i : Fin 6, ((mOff i : ℝ) / P) * (h i) ^ 2)) := by
          simp only [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [hrhs] at hd_sum
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact le_trans (Finset.sum_le_sum fun i _ => by rw [neg_div]) hd_sum
      have hdiag_sum : ∑ i : Fin 6, ldlDiag i * (h i) ^ 2 =
          DR 0 * (h 0) ^ 2 +
          (LR 1 0 * LR 1 0 * DR 0 + DR 1) * (h 1) ^ 2 +
          (LR 2 0 * LR 2 0 * DR 0 + LR 2 1 * LR 2 1 * DR 1 + DR 2) * (h 2) ^ 2 +
          (LR 3 0 * LR 3 0 * DR 0 + LR 3 1 * LR 3 1 * DR 1 + LR 3 2 * LR 3 2 * DR 2 + DR 3) * (h 3) ^ 2 +
          (LR 4 0 * LR 4 0 * DR 0 + LR 4 1 * LR 4 1 * DR 1 + LR 4 2 * LR 4 2 * DR 2 + LR 4 3 * LR 4 3 * DR 3 + DR 4) * (h 4) ^ 2 +
          (LR 5 0 * LR 5 0 * DR 0 + LR 5 1 * LR 5 1 * DR 1 + LR 5 2 * LR 5 2 * DR 2 + LR 5 3 * LR 5 3 * DR 3 + LR 5 4 * LR 5 4 * DR 4 + DR 5) * (h 5) ^ 2 := by
        simp [Fin.sum_univ_six, ldlDiag]
      rw [hTaylor, hquad_exp]
      rw [hdiag_sum] at hsum_d'
      have hdiv_add :
          ((∑ i : Fin 6, (linC i : ℝ)) + (∑ i : Fin 6, (shC i : ℝ)) + (∑ i : Fin 6, (qC i : ℝ))) / P =
          (∑ i : Fin 6, (linC i : ℝ)) / P + (∑ i : Fin 6, (shC i : ℝ)) / P + (∑ i : Fin 6, (qC i : ℝ)) / P := by ring
      rw [hdiv_add] at hcostD
      have hv0 : (0 : Fin 6).val = 0 := rfl; have hv1 : (1 : Fin 6).val = 1 := rfl
      have hv2 : (2 : Fin 6).val = 2 := rfl; have hv3 : (3 : Fin 6).val = 3 := rfl
      have hv4 : (4 : Fin 6).val = 4 := rfl; have hv5 : (5 : Fin 6).val = 5 := rfl
      simp only [ldlOff, hv0, hv1, hv2, hv3, hv4, hv5] at hmo2
      have hmo12 : -(∑ i : Fin 6, ((off i : ℝ) / P) * (h i) ^ 2) + -(∑ i : Fin 6, ((mOff i : ℝ) / P) * (h i) ^ 2) ≤
          2 * (h 1 * h 0 * OxCompact.Partial2.partial2 0 1 ff ξ + h 2 * h 0 * OxCompact.Partial2.partial2 0 2 ff ξ +
               h 2 * h 1 * OxCompact.Partial2.partial2 1 2 ff ξ + h 3 * h 0 * OxCompact.Partial2.partial2 0 3 ff ξ +
               h 3 * h 1 * OxCompact.Partial2.partial2 1 3 ff ξ + h 3 * h 2 * OxCompact.Partial2.partial2 2 3 ff ξ +
               h 4 * h 0 * OxCompact.Partial2.partial2 0 4 ff ξ + h 4 * h 1 * OxCompact.Partial2.partial2 1 4 ff ξ +
               h 4 * h 2 * OxCompact.Partial2.partial2 2 4 ff ξ + h 4 * h 3 * OxCompact.Partial2.partial2 3 4 ff ξ +
               h 5 * h 0 * OxCompact.Partial2.partial2 0 5 ff ξ + h 5 * h 1 * OxCompact.Partial2.partial2 1 5 ff ξ +
               h 5 * h 2 * OxCompact.Partial2.partial2 2 5 ff ξ + h 5 * h 3 * OxCompact.Partial2.partial2 3 5 ff ξ +
               h 5 * h 4 * OxCompact.Partial2.partial2 4 5 ff ξ) -
          2 * (h 1 * h 0 * (LR 1 0 * DR 0) + h 2 * h 0 * (LR 2 0 * DR 0) +
               h 2 * h 1 * (LR 2 0 * LR 1 0 * DR 0 + LR 2 1 * DR 1) + h 3 * h 0 * (LR 3 0 * DR 0) +
               h 3 * h 1 * (LR 3 0 * LR 1 0 * DR 0 + LR 3 1 * DR 1) +
               h 3 * h 2 * (LR 3 0 * LR 2 0 * DR 0 + LR 3 1 * LR 2 1 * DR 1 + LR 3 2 * DR 2) +
               h 4 * h 0 * (LR 4 0 * DR 0) + h 4 * h 1 * (LR 4 0 * LR 1 0 * DR 0 + LR 4 1 * DR 1) +
               h 4 * h 2 * (LR 4 0 * LR 2 0 * DR 0 + LR 4 1 * LR 2 1 * DR 1 + LR 4 2 * DR 2) +
               h 4 * h 3 * (LR 4 0 * LR 3 0 * DR 0 + LR 4 1 * LR 3 1 * DR 1 + LR 4 2 * LR 3 2 * DR 2 + LR 4 3 * DR 3) +
               h 5 * h 0 * (LR 5 0 * DR 0) + h 5 * h 1 * (LR 5 0 * LR 1 0 * DR 0 + LR 5 1 * DR 1) +
               h 5 * h 2 * (LR 5 0 * LR 2 0 * DR 0 + LR 5 1 * LR 2 1 * DR 1 + LR 5 2 * DR 2) +
               h 5 * h 3 * (LR 5 0 * LR 3 0 * DR 0 + LR 5 1 * LR 3 1 * DR 1 + LR 5 2 * LR 3 2 * DR 2 + LR 5 3 * DR 3) +
               h 5 * h 4 * (LR 5 0 * LR 4 0 * DR 0 + LR 5 1 * LR 4 1 * DR 1 + LR 5 2 * LR 4 2 * DR 2 + LR 5 3 * LR 4 3 * DR 3 + LR 5 4 * DR 4)) := by
        refine le_trans (add_le_add hmo1 hmo2) (le_of_eq ?_); ring
      have hldl' : ∑ k : Fin 6, DR k * (z k) ^ 2 = _ := hldl
      rw [hldl'] at hsum_q'
      rw [neg_div] at hlin_sum hsum_q' hsum_d'
      rw [mul_add] at hsum_q'
      rw [mul_sub, mul_sub, mul_sub] at hsum_d'
      rw [mul_add]
      linarith only [hvLo, hcostD, hlin_sum, hsum_q', hsum_d', hmo12]

end Kepler.Text.Local.PentHexDirect
