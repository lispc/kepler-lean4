-- Wave 3A LP DenseCore kernel-twin soundness bridge (leaf half)
-- NOTE: Pure-Init exact equivalence proof `checkDenseLeaf_eq_spec` (zero Mathlib)
module

public import Kepler.LP.DenseCore.CheckerSoundCache

@[expose] public section

set_option maxRecDepth 2000000
set_option Elab.async false
set_option linter.unusedVariables false

namespace Kepler.Text.LP.DenseCore.Core

open KSound

/-! ## §1 Local arithmetic bridges -/

private theorem nat_add_def (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_land_def (a b : Nat) : Nat.land a b = a &&& b := rfl
private theorem nat_shl_def (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
private theorem nat_shr_def (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
private theorem ble_succ_eq_blt (a b : Nat) : Nat.ble (Nat.succ a) b = Nat.blt a b := rfl

private theorem nf_bt {α : Type} (m i : Nat) (t f : α) :
    Bool.rec (motive := fun _ => α) t f (Nat.beq (Nat.land m (Nat.shiftLeft 1 i)) 0) =
    (if bitTest m i = true then t else f) := by
  unfold bitTest; cases Nat.beq (Nat.land m (Nat.shiftLeft 1 i)) 0 <;> rfl

private theorem nf_rec {α : Type} (b : Bool) (f t : α) :
    Bool.rec (motive := fun _ => α) f t b = (if b = true then t else f) := by
  cases b <;> rfl

private theorem beq_eq_of_iff {a b c d : Nat} (h : a = b ↔ c = d) : Nat.beq a b = Nat.beq c d := by
  apply Bool.eq_iff_iff.mpr; rw [Nat.beq_eq, Nat.beq_eq]; exact h

/-! ## §4 64-Bit vs 128-Bit Slot Equivalence (`SlotMatch`) -/

private def slot64 (x k : Nat) : Nat :=
  Nat.land (Nat.shiftRight x (Nat.shiftLeft k 6)) MASK64

private def slot128 (x k : Nat) : Nat :=
  Nat.land (Nat.shiftRight x (Nat.shiftLeft k 7)) PN_MASK

private theorem slot64_eq_div_mod (x k : Nat) :
    slot64 x k = (x / 2 ^ (64 * k)) % 2 ^ 64 := by
  unfold slot64 MASK64
  rw [nat_land_def, nat_shr_def, nat_shl_def, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h1 : k * 2 ^ 6 = 64 * k := by omega
  have h2 : (18446744073709551615 : Nat) = 2 ^ 64 - 1 := by decide
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod]

private theorem slot128_eq_div_mod (x k : Nat) :
    slot128 x k = (x / 2 ^ (128 * k)) % 2 ^ 128 := by
  unfold slot128 PN_MASK
  rw [nat_land_def, nat_shr_def, nat_shl_def, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h1 : k * 2 ^ 7 = 128 * k := by omega
  have h2 : (340282366920938463463374607431768211455 : Nat) = 2 ^ 128 - 1 := by decide
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod]

private theorem pow_mul_split (W j k : Nat) (h : j ≤ k) :
    2 ^ (W * k) = 2 ^ (W * j) * 2 ^ (W * (k - j)) := by
  rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_sub_of_le h]

private theorem pow_mul_succ (W m : Nat) (h : 0 < m) :
    2 ^ (W * m) = 2 ^ W * 2 ^ (W * (m - 1)) := by
  rw [← Nat.pow_add]; congr 1
  have : m = 1 + (m - 1) := by omega
  conv => lhs; rw [this]
  rw [Nat.mul_add, Nat.mul_one]

private theorem div_mod_add_pow (W x k d j : Nat)
    (hno : (x / 2 ^ (W * k)) % 2 ^ W + d < 2 ^ W) :
    ((x + d * 2 ^ (W * k)) / 2 ^ (W * j)) % 2 ^ W =
    (x / 2 ^ (W * j)) % 2 ^ W + if j = k then d else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hpos : 0 < 2 ^ (W * j) := Nat.two_pow_pos _
    rw [Nat.add_mul_div_right x d hpos]
    have hq := Nat.mod_add_div (x / 2 ^ (W * j)) (2 ^ W)
    have hadd : x / 2 ^ (W * j) + d =
        ((x / 2 ^ (W * j)) % 2 ^ W + d) + 2 ^ W * ((x / 2 ^ (W * j)) / 2 ^ W) := by omega
    rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hno]
  · simp only [hjk, ↓reduceIte, Nat.add_zero]
    rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
    · rw [pow_mul_split W j k (Nat.le_of_lt hlt), pow_mul_succ W (k - j) (by omega)]
      have hmul : d * (2 ^ (W * j) * (2 ^ W * 2 ^ (W * (k - j - 1)))) =
          (d * 2 ^ (W * (k - j - 1)) * 2 ^ W) * 2 ^ (W * j) := by ac_rfl
      rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
    · rw [pow_mul_split W k j (Nat.le_of_lt hgt), ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        pow_mul_succ W (j - k) (by omega), ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have hd : (x / 2 ^ (W * k) + d) / 2 ^ W = x / 2 ^ (W * k) / 2 ^ W := by
        generalize x / 2 ^ (W * k) = q at hno ⊢
        have h1 := Nat.mod_add_div q (2 ^ W)
        rw [show q + d = (q % 2 ^ W + d) + 2 ^ W * (q / 2 ^ W) by omega,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hno, Nat.zero_add]
      rw [hd]

private def SlotMatch (a64 a128 tot : Nat) : Prop :=
  (∀ k, slot64 a64 k ≤ tot) ∧ (∀ k, slot64 a64 k = slot128 a128 k)

private theorem slotMatch_zero : SlotMatch 0 0 0 := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [slot64_eq_div_mod]; simp
  · rw [slot64_eq_div_mod, slot128_eq_div_mod]; simp

private theorem slotMatch_add {a64 a128 tot k d : Nat}
    (hm : SlotMatch a64 a128 tot) (hlim : Nat.add tot d < LIM64) :
    SlotMatch
      (Nat.add a64 (Nat.shiftLeft d (Nat.shiftLeft k 6)))
      (Nat.add a128 (Nat.shiftLeft d (Nat.shiftLeft k 7)))
      (Nat.add tot d) := by
  have hlim' : tot + d < 2 ^ 64 := hlim
  have hno64 : (a64 / 2 ^ (64 * k)) % 2 ^ 64 + d < 2 ^ 64 := by
    have hle := hm.1 k; rw [slot64_eq_div_mod] at hle; omega
  have hno128 : (a128 / 2 ^ (128 * k)) % 2 ^ 128 + d < 2 ^ 128 := by
    have heq := hm.2 k; have hle := hm.1 k
    rw [slot64_eq_div_mod, slot128_eq_div_mod] at heq
    rw [slot64_eq_div_mod] at hle
    have hpow : (2 ^ 64 : Nat) < 2 ^ 128 := by decide
    omega
  have hsh64 : Nat.add a64 (Nat.shiftLeft d (Nat.shiftLeft k 6)) = a64 + d * 2 ^ (64 * k) := by
    rw [nat_add_def, nat_shl_def, nat_shl_def, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have : k * 2 ^ 6 = 64 * k := by omega
    rw [this]
  have hsh128 : Nat.add a128 (Nat.shiftLeft d (Nat.shiftLeft k 7)) = a128 + d * 2 ^ (128 * k) := by
    rw [nat_add_def, nat_shl_def, nat_shl_def, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have : k * 2 ^ 7 = 128 * k := by omega
    rw [this]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [slot64_eq_div_mod, hsh64, div_mod_add_pow 64 a64 k d j hno64]
    have hle := hm.1 j; rw [slot64_eq_div_mod] at hle
    split <;> simp <;> omega
  · rw [slot64_eq_div_mod, slot128_eq_div_mod, hsh64, hsh128,
        div_mod_add_pow 64 a64 k d j hno64, div_mod_add_pow 128 a128 k d j hno128]
    have heq := hm.2 j; rw [slot64_eq_div_mod, slot128_eq_div_mod] at heq
    rw [heq]

private theorem slot_shift_eq (p64 p128 : Nat) (h : ∀ k, slot64 p64 k = slot128 p128 k) :
    Nat.land p64 MASK64 = Nat.land p128 PN_MASK ∧
    (∀ k, slot64 (Nat.shiftRight p64 64) k = slot128 (Nat.shiftRight p128 128) k) := by
  refine ⟨?_, fun k => ?_⟩
  · have h0 := h 0; simpa [slot64, slot128] using h0
  · have hk := h (k + 1)
    rw [slot64_eq_div_mod, slot128_eq_div_mod] at hk ⊢
    rw [nat_shr_def, nat_shr_def, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.pow_add]
    have h1 : 64 + 64 * k = 64 * (k + 1) := by omega
    have h2 : 128 + 128 * k = 128 * (k + 1) := by omega
    rw [h1, h2]; exact hk

private theorem eq_zero_of_forall_div_mod_zero (W : Nat) (hW : 0 < W) :
    ∀ x : Nat, (∀ k, (x / 2 ^ (W * k)) % 2 ^ W = 0) → x = 0 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro h
    have h0 : x % 2 ^ W = 0 := by simpa using h 0
    have hlt_or : x = 0 ∨ x / 2 ^ W < x := by
      cases x with
      | zero => exact Or.inl rfl
      | succ m =>
        refine Or.inr (Nat.div_lt_self (Nat.succ_pos m) ?_)
        have : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
        exact this
    rcases hlt_or with rfl | hlt
    · rfl
    · have hdiv0 : x / 2 ^ W = 0 := by
        apply ih (x / 2 ^ W) hlt
        intro k
        have hk := h (k + 1)
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
        have heq : W + W * k = W * (k + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        rw [heq]; exact hk
      have := Nat.mod_add_div x (2 ^ W)
      rw [hdiv0, Nat.mul_zero, h0] at this; omega

private theorem zero_iff_of_slot_eq (p64 p128 : Nat) (h : ∀ k, slot64 p64 k = slot128 p128 k) :
    p64 = 0 ↔ p128 = 0 := by
  constructor
  · rintro rfl
    apply eq_zero_of_forall_div_mod_zero 128 (by decide)
    intro k; have hk := h k; rw [slot64_eq_div_mod, slot128_eq_div_mod] at hk; simpa using hk.symm
  · rintro rfl
    apply eq_zero_of_forall_div_mod_zero 64 (by decide)
    intro k; have hk := h k; rw [slot64_eq_div_mod, slot128_eq_div_mod] at hk; simpa using hk

/-! ## §5 `close*64` & `finish64` Equivalence -/

private theorem closeYn64_cons (dps : DenseDynState) (c200 c218 c236 c252 v : Nat) (vs : List Nat)
    (contK : Nat → Nat → Nat → Nat → Bool) (p n gp gn : Nat) :
    closeYn64 dps c200 c218 c236 c252 (v :: vs) contK p n gp gn =
    Bool.rec (motive := fun _ => Bool)
      (closeYn64 dps c200 c218 c236 c252 vs contK (Nat.shiftRight p 64) (Nat.shiftRight n 64)
        (Nat.add gp (Nat.mul (Nat.sub (Nat.land n MASK64) (Nat.land p MASK64))
          (if bitTest dps.ynLe218 v = true then c218 else if bitTest dps.ynLe236 v = true then c236 else c252)))
        gn)
      (closeYn64 dps c200 c218 c236 c252 vs contK (Nat.shiftRight p 64) (Nat.shiftRight n 64) gp
        (Nat.add gn (Nat.mul (Nat.sub (Nat.land p MASK64) (Nat.land n MASK64))
          (if bitTest dps.ynGe236 v = true then c236 else if bitTest dps.ynGe218 v = true then c218 else c200))))
      (Nat.ble (Nat.land n MASK64) (Nat.land p MASK64)) := by
  simp only [closeYn64, nf_bt]

private theorem closeYn64_eq (dps : DenseDynState) (c200 c218 c236 c252 : Nat)
    (vs : List Nat) (contK : Nat → Nat → Nat → Nat → Bool) (contS : Nat → Nat → Nat → Nat → Bool)
    (hcont : ∀ p64 n64 p128 n128 gp gn,
      (∀ k, slot64 p64 k = slot128 p128 k) → (∀ k, slot64 n64 k = slot128 n128 k) →
      contK p64 n64 gp gn = contS p128 n128 gp gn) :
    ∀ p64 n64 p128 n128 gp gn,
      (∀ k, slot64 p64 k = slot128 p128 k) → (∀ k, slot64 n64 k = slot128 n128 k) →
      closeYn64 dps c200 c218 c236 c252 vs contK p64 n64 gp gn =
      let r := closeSeqYn dps c200 c218 c236 c252 vs p128 n128 gp gn
      contS r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  induction vs with
  | nil => intro p64 n64 p128 n128 gp gn hp hn; exact hcont p64 n64 p128 n128 gp gn hp hn
  | cons v vs ih =>
    intro p64 n64 p128 n128 gp gn hp hn
    obtain ⟨hp0, hps⟩ := slot_shift_eq p64 p128 hp
    obtain ⟨hn0, hns⟩ := slot_shift_eq n64 n128 hn
    rw [closeYn64_cons, hp0, hn0]
    simp only [closeSeqYn, closeSlot]
    cases Nat.ble (Nat.land n128 PN_MASK) (Nat.land p128 PN_MASK) <;>
      exact ih _ _ _ _ _ _ hps hns

private theorem closeLn64_eq (sBnd sRowSub : Nat) (k : Nat)
    (contK : Nat → Nat → Nat → Bool) (contS : Nat → Nat → Nat → Bool)
    (hcont : ∀ p64 n64 p128 n128 gp,
      (∀ j, slot64 p64 j = slot128 p128 j) → (∀ j, slot64 n64 j = slot128 n128 j) →
      contK p64 n64 gp = contS p128 n128 gp) :
    ∀ p64 n64 p128 n128 gp,
      (∀ j, slot64 p64 j = slot128 p128 j) → (∀ j, slot64 n64 j = slot128 n128 j) →
      closeLn64 sBnd sRowSub k contK p64 n64 gp =
      let r := closeSeqLn sBnd sRowSub k p128 n128 gp
      contS r.1 r.2.1 r.2.2 := by
  induction k with
  | zero => intro p64 n64 p128 n128 gp hp hn; exact hcont p64 n64 p128 n128 gp hp hn
  | succ k ih =>
    intro p64 n64 p128 n128 gp hp hn
    obtain ⟨hp0, hps⟩ := slot_shift_eq p64 p128 hp
    obtain ⟨hn0, hns⟩ := slot_shift_eq n64 n128 hn
    simp only [closeLn64, closeSeqLn]
    simp only [hp0, hn0, ble_succ_eq_blt]
    cases Nat.blt (Nat.land p128 PN_MASK) (Nat.add (Nat.land n128 PN_MASK) sRowSub) <;>
      exact ih _ _ _ _ _ hps hns

private theorem closeConst64_eq (lo hi : Nat) (k : Nat)
    (contK : Nat → Nat → Nat → Nat → Bool) (contS : Nat → Nat → Nat → Nat → Bool)
    (hcont : ∀ p64 n64 p128 n128 gp gn,
      (∀ j, slot64 p64 j = slot128 p128 j) → (∀ j, slot64 n64 j = slot128 n128 j) →
      contK p64 n64 gp gn = contS p128 n128 gp gn) :
    ∀ p64 n64 p128 n128 gp gn,
      (∀ j, slot64 p64 j = slot128 p128 j) → (∀ j, slot64 n64 j = slot128 n128 j) →
      closeConst64 lo hi k contK p64 n64 gp gn =
      let r := closeSeqConst lo hi k p128 n128 gp gn
      contS r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  induction k with
  | zero => intro p64 n64 p128 n128 gp gn hp hn; exact hcont p64 n64 p128 n128 gp gn hp hn
  | succ k ih =>
    intro p64 n64 p128 n128 gp gn hp hn
    obtain ⟨hp0, hps⟩ := slot_shift_eq p64 p128 hp
    obtain ⟨hn0, hns⟩ := slot_shift_eq n64 n128 hn
    simp only [closeConst64, closeSeqConst, closeSlot]
    simp only [hp0, hn0]
    cases Nat.ble (Nat.land n128 PN_MASK) (Nat.land p128 PN_MASK) <;>
      exact ih _ _ _ _ _ _ hps hns

private theorem closeYe64_cons (dps : DenseDynState) (c200 c225 c252 c300 s8Lo s8Hi ec : Nat)
    (ecs : List Nat) (contK : Nat → Nat → Nat → Nat → Bool) (ei p n gp gn : Nat) :
    closeYe64 dps c200 c225 c252 c300 s8Lo s8Hi (ec :: ecs) contK ei p n gp gn =
    Bool.rec (motive := fun _ => Bool)
      (closeYe64 dps c200 c225 c252 c300 s8Lo s8Hi ecs contK (Nat.succ ei) (Nat.shiftRight p 64)
        (Nat.shiftRight n 64)
        (Nat.add gp (Nat.mul (Nat.sub (Nat.land n MASK64) (Nat.land p MASK64))
          (Bool.rec (motive := fun _ => Nat)
            (Bool.rec (motive := fun _ => Nat)
              (if bitTest dps.yeLe225 ei = true then c225 else c252) s8Hi (Nat.beq ec 1)) c300 (Nat.beq ec 2))))
        gn)
      (closeYe64 dps c200 c225 c252 c300 s8Lo s8Hi ecs contK (Nat.succ ei) (Nat.shiftRight p 64)
        (Nat.shiftRight n 64) gp
        (Nat.add gn (Nat.mul (Nat.sub (Nat.land p MASK64) (Nat.land n MASK64))
          (Bool.rec (motive := fun _ => Nat)
            (Bool.rec (motive := fun _ => Nat)
              (if bitTest dps.yeGe225 ei = true then c225 else c200) c252 (Nat.beq ec 1)) s8Lo (Nat.beq ec 2)))))
      (Nat.ble (Nat.land n MASK64) (Nat.land p MASK64)) := by
  simp only [closeYe64, nf_bt]

private theorem closeYe64_eq (dps : DenseDynState) (c200 c225 c252 c300 s8Lo s8Hi : Nat)
    (ecs : List Nat) (contK : Nat → Nat → Nat → Nat → Bool) (contS : Nat → Nat → Nat → Nat → Bool)
    (hcont : ∀ p64 n64 p128 n128 gp gn,
      (∀ j, slot64 p64 j = slot128 p128 j) → (∀ j, slot64 n64 j = slot128 n128 j) →
      contK p64 n64 gp gn = contS p128 n128 gp gn) :
    ∀ ei p64 n64 p128 n128 gp gn,
      (∀ j, slot64 p64 j = slot128 p128 j) → (∀ j, slot64 n64 j = slot128 n128 j) →
      closeYe64 dps c200 c225 c252 c300 s8Lo s8Hi ecs contK ei p64 n64 gp gn =
      let r := closeSeqYe dps c200 c225 c252 c300 s8Lo s8Hi ei ecs p128 n128 gp gn
      contS r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  induction ecs with
  | nil => intro ei p64 n64 p128 n128 gp gn hp hn; exact hcont p64 n64 p128 n128 gp gn hp hn
  | cons ec ecs ih =>
    intro ei p64 n64 p128 n128 gp gn hp hn
    obtain ⟨hp0, hps⟩ := slot_shift_eq p64 p128 hp
    obtain ⟨hn0, hns⟩ := slot_shift_eq n64 n128 hn
    rw [closeYe64_cons, hp0, hn0]
    simp only [closeSeqYe, closeSlot]
    cases Nat.beq ec 2 <;> cases Nat.beq ec 1 <;>
      cases Nat.ble (Nat.land n128 PN_MASK) (Nat.land p128 PN_MASK) <;>
      exact ih (Nat.succ ei) _ _ _ _ _ _ hps hns

private theorem closeZLo64_eq (hi : Nat) (k : Nat)
    (contK : Nat → Nat → Nat → Bool) (contS : Nat → Nat → Nat → Bool)
    (hcont : ∀ p64 n64 p128 n128 gp,
      (∀ j, slot64 p64 j = slot128 p128 j) → (∀ j, slot64 n64 j = slot128 n128 j) →
      contK p64 n64 gp = contS p128 n128 gp) :
    ∀ p64 n64 p128 n128 gp,
      (∀ j, slot64 p64 j = slot128 p128 j) → (∀ j, slot64 n64 j = slot128 n128 j) →
      closeZLo64 hi k contK p64 n64 gp =
      let r := closeSeqZeroLo hi k p128 n128 gp
      contS r.1 r.2.1 r.2.2 := by
  induction k with
  | zero => intro p64 n64 p128 n128 gp hp hn; exact hcont p64 n64 p128 n128 gp hp hn
  | succ k ih =>
    intro p64 n64 p128 n128 gp hp hn
    obtain ⟨hp0, hps⟩ := slot_shift_eq p64 p128 hp
    obtain ⟨hn0, hns⟩ := slot_shift_eq n64 n128 hn
    have hpz : Nat.beq p64 0 = Nat.beq p128 0 := beq_eq_of_iff (zero_iff_of_slot_eq p64 p128 hp)
    have hnz : Nat.beq n64 0 = Nat.beq n128 0 := beq_eq_of_iff (zero_iff_of_slot_eq n64 n128 hn)
    simp only [closeZLo64, closeSeqZeroLo]
    simp only [hpz, hnz]
    cases hp128 : Nat.beq p128 0 with
    | false =>
      simp only [hp0, hn0, ble_succ_eq_blt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases Nat.blt (Nat.land p128 PN_MASK) (Nat.land n128 PN_MASK) <;>
        exact ih _ _ _ _ _ hps hns
    | true =>
      have hp128_eq : p128 = 0 := Nat.beq_eq.mp hp128
      subst hp128_eq
      have hp64_eq : p64 = 0 := (zero_iff_of_slot_eq p64 0 hp).mpr rfl
      subst hp64_eq
      cases hn128 : Nat.beq n128 0 with
      | true =>
        have hn128_eq : n128 = 0 := Nat.beq_eq.mp hn128
        subst hn128_eq
        simp only [Bool.and_self, ↓reduceIte]
        exact hcont 0 0 0 0 gp (fun _ => by rw [slot64_eq_div_mod, slot128_eq_div_mod]; simp)
          (fun _ => by rw [slot64_eq_div_mod, slot128_eq_div_mod]; simp)
      | false =>
        simp only [hn0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hneg_if :
            Bool.rec (motive := fun _ => Nat) (Nat.add gp (Nat.mul (Nat.land n128 PN_MASK) hi)) gp
              (Nat.beq (Nat.land n128 PN_MASK) 0) =
            if Nat.blt (Nat.land 0 PN_MASK) (Nat.land n128 PN_MASK) = true then
              Nat.add gp (Nat.mul (Nat.sub (Nat.land n128 PN_MASK) (Nat.land 0 PN_MASK)) hi)
            else gp := by
          have hz0 : Nat.land 0 PN_MASK = 0 := rfl
          rw [hz0]
          cases hne : Nat.beq (Nat.land n128 PN_MASK) 0
          · have hgt : Nat.blt 0 (Nat.land n128 PN_MASK) = true := by
              rw [Nat.blt_eq]; have : Nat.land n128 PN_MASK ≠ 0 := fun hz => by rw [hz] at hne; cases hne
              omega
            rw [hgt]; rfl
          · have hz : Nat.land n128 PN_MASK = 0 := Nat.beq_eq.mp hne
            rw [hz]; rfl
        rw [hneg_if]
        exact ih 0 _ 0 _ _ hps hns

private def prToNat : Prec → Nat
  | .p3 => 3 | .p4 => 4 | .p5 => 5 | .p6 => 6 | .p7 => 7

private theorem selPK_eq (pr : Prec) (v3 v4 v5 v6 v7 : Nat) :
    selPK pr v3 v4 v5 v6 v7 = selP (prToNat pr) v3 v4 v5 v6 v7 := by
  cases pr <;> rfl

private theorem autoClose64_eq (dgc : DenseGraphCache) (dps : DenseDynState) (p sRowSub : Nat)
    (t : PNTree8) (gp gn aP aN : Nat) (F : Nat → Nat → Bool)
    (hsP : ∀ k, slot64 aP k = slot128 t.accP k) (hsN : ∀ k, slot64 aN k = slot128 t.accN k) :
    closeYn64 dps (selP p 2000 20000 200000 2000000 20000000) (selP p 2180 21800 218000 2180000 21800000)
      (selP p 2360 23600 236000 2360000 23600000) (selP p 2520 25200 252000 2520000 25200000) dgc.elems
      (fun p1 n1 gp1 gn1 =>
        closeLn64 (selP p 1000 10000 100000 1000000 10000000) sRowSub dgc.nE
          (fun p2 n2 gp2 =>
            closeConst64 (selP p 1000 10000 100000 1000000 10000000)
              (selP p 1176 11755 117548 1175480 11754797) dgc.nE
              (fun p3 n3 gp3 gn3 =>
                closeYe64 dps (selP p 2000 20000 200000 2000000 20000000)
                  (selP p 2250 22500 225000 2250000 22500000) (selP p 2520 25200 252000 2520000 25200000)
                  (selP p 3000 30000 300000 3000000 30000000) (selP p 2828 28284 282842 2828427 28284271)
                  (selP p 2829 28285 282843 2828428 28284272) dgc.edgeClasses
                  (fun p4 n4 gp4 gn4 =>
                    closeZLo64 (selP p 12567 125664 1256638 12566371 125663707) dgc.nF
                      (fun p5 n5 gp5 =>
                        closeZLo64 (selP p 1541 15410 154100 1541000 15410000) dgc.nF
                          (fun p6 n6 gp6 =>
                            closeZLo64 (selP p 3142 31416 314160 3141593 31415927) dgc.nD
                              (fun p7 n7 gp7 =>
                                closeZLo64 (selP p 3693 36929 369288 3692879 36928783) dgc.nD
                                  (fun _ _ gp8 => F gp8 gn4) p7 n7 gp7)
                              p6 n6 gp6)
                          p5 n5 gp5)
                      p4 n4 gp4)
                  0 p3 n3 gp3 gn3)
              p2 n2 gp2 gn1)
          p1 n1 gp1)
      aP aN gp gn =
    F (autoCloseBounds dgc dps p sRowSub t gp gn).1 (autoCloseBounds dgc dps p sRowSub t gp gn).2 := by
  unfold autoCloseBounds
  exact closeYn64_eq dps _ _ _ _ dgc.elems _ _
    (fun p1 n1 p1' n1' gp1 gn1 hp1 hn1 => closeLn64_eq _ _ dgc.nE _ _
      (fun p2 n2 p2' n2' gp2 hp2 hn2 => closeConst64_eq _ _ dgc.nE _ _
        (fun p3 n3 p3' n3' gp3 gn3 hp3 hn3 => closeYe64_eq dps _ _ _ _ _ _ dgc.edgeClasses _ _
          (fun p4 n4 p4' n4' gp4 gn4 hp4 hn4 => closeZLo64_eq _ dgc.nF _ _
            (fun p5 n5 p5' n5' gp5 hp5 hn5 => closeZLo64_eq _ dgc.nF _ _
              (fun p6 n6 p6' n6' gp6 hp6 hn6 => closeZLo64_eq _ dgc.nD _ _
                (fun p7 n7 p7' n7' gp7 hp7 hn7 => closeZLo64_eq _ dgc.nD _ _
                  (fun _ _ _ _ gp8 _ _ => (rfl : F gp8 gn4 = F gp8 gn4))
                  p7 n7 p7' n7' gp7 hp7 hn7)
                p6 n6 p6' n6' gp6 hp6 hn6)
              p5 n5 p5' n5' gp5 hp5 hn5)
            p4 n4 p4' n4' gp4 hp4 hn4)
          0 p3 n3 p3' n3' gp3 gn3 hp3 hn3)
        p2 n2 p2' n2' gp2 gn1 hp2 hn2)
      p1 n1 p1' n1' gp1 hp1 hn1)
    aP aN t.accP t.accN gp gn hsP hsN

private theorem finish64_eq (dgc : DenseGraphCache) (dps : DenseDynState)
    (infeas : Bool) (pr : Prec) (allRows : List Nat) (t1 : PNTree8)
    (aP aN tP tN gp1 gn1 : Nat)
    (hrun : runDenseRows dgc dps (prToNat pr) allRows .e 0 0 = some (t1, gp1, gn1))
    (htP : tP = t1.totP) (htN : tN = t1.totN)
    (hmP : tP < LIM64 → SlotMatch aP t1.accP tP)
    (hmN : tN < LIM64 → SlotMatch aN t1.accN tN) :
    finish64 dgc dps infeas (prToNat pr) allRows pr aP aN tP tN gp1 gn1 =
    checkDenseLeafSpec dgc dps infeas (prToNat pr) allRows := by
  unfold finish64
  rw [ble_succ_eq_blt, ble_succ_eq_blt]
  cases hltP : Nat.blt tP LIM64 with
  | false => rfl
  | true =>
    cases hltN : Nat.blt tN LIM64 with
    | false => rfl
    | true =>
      dsimp only
      have hP : tP < LIM64 := Nat.blt_eq.mp hltP
      have hN : tN < LIM64 := Nat.blt_eq.mp hltN
      have hsP := (hmP hP).2
      have hsN := (hmN hN).2
      have hpr_ok : (Nat.blt (prToNat pr) 3 || Nat.blt 7 (prToNat pr)) = false := by cases pr <;> rfl
      have hlimP : Nat.blt t1.totP PN_LIMIT = true := by
        rw [Nat.blt_eq, ← htP]; have : LIM64 < PN_LIMIT := (by decide); omega
      have hlimN : Nat.blt t1.totN PN_LIMIT = true := by
        rw [Nat.blt_eq, ← htN]; have : LIM64 < PN_LIMIT := (by decide); omega
      unfold checkDenseLeafSpec
      rw [hpr_ok, hrun]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hlimP, hlimN]
      simp only [Bool.and_self, ↓reduceIte, selPK_eq]
      cases infeas with
      | true =>
        simp only [↓reduceIte]
        rw [autoClose64_eq dgc dps (prToNat pr) 0 t1 gp1 gn1 aP aN
          (fun a b => Nat.ble (Nat.succ a) (Nat.add b 0)) hsP hsN]
        generalize autoCloseBounds dgc dps (prToNat pr) 0 t1 gp1 gn1 = r
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [autoClose64_eq dgc dps (prToNat pr) _ t1 gp1 gn1 aP aN
          (fun a b => Nat.ble (Nat.succ a) (Nat.add b (Nat.mul 12
            (selP (prToNat pr) 1000000000 1000000000000 1000000000000000 1000000000000000000
              1000000000000000000000)))) hsP hsN]
        generalize autoCloseBounds dgc dps (prToNat pr) _ t1 gp1 gn1 = r
        rfl

/-! ## §6 Row-Step Continuation Invariant & Peel Combinators -/

private def RowContOk (dgc : DenseGraphCache) (dps : DenseDynState) (p : Nat)
    (allRows rest : List Nat) (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (ret : Option (PNTree8 × Nat × Nat) → Bool) : Prop :=
  ∀ (aP aN tP tN gp gn : Nat) (t : PNTree8),
    runDenseRows dgc dps p allRows .e 0 0 = runDenseRows dgc dps p rest t gp gn →
    tP = t.totP → tN = t.totN →
    (tP < LIM64 → SlotMatch aP t.accP tP) →
    (tN < LIM64 → SlotMatch aN t.accN tN) →
    cont aP aN tP tN gp gn = ret (runDenseRows dgc dps p rest t gp gn)

private theorem sm_addP {aP tP k d : Nat} {t : PNTree8}
    (htP : tP = t.totP) (hmP : tP < LIM64 → SlotMatch aP t.accP tP) :
    Nat.add tP d = (t.addP k d).totP ∧
    (Nat.add tP d < LIM64 → SlotMatch (Nat.add aP (Nat.shiftLeft d (Nat.shiftLeft k 6))) (t.addP k d).accP (Nat.add tP d)) := by
  refine ⟨by simp [PNTree8.addP, htP], fun hlim => ?_⟩
  have h1 : tP < LIM64 := by rw [nat_add_def] at hlim; omega
  exact slotMatch_add (hmP h1) hlim

private theorem sm_addN {aN tN k d : Nat} {t : PNTree8}
    (htN : tN = t.totN) (hmN : tN < LIM64 → SlotMatch aN t.accN tN) :
    Nat.add tN d = (t.addN k d).totN ∧
    (Nat.add tN d < LIM64 → SlotMatch (Nat.add aN (Nat.shiftLeft d (Nat.shiftLeft k 6))) (t.addN k d).accN (Nat.add tN d)) := by
  refine ⟨by simp [PNTree8.addN, htN], fun hlim => ?_⟩
  have h1 : tN < LIM64 := by rw [nat_add_def] at hlim; omega
  exact slotMatch_add (hmN h1) hlim

private theorem addAcc64K_spec (ks : List Nat) (d : Nat) (cont : Nat → Nat → Bool) :
    ∀ (a64 a128 tot64 tot128 : Nat),
      tot64 = tot128 →
      (tot64 < LIM64 → SlotMatch a64 a128 tot64) →
      ∀ (res : Bool),
        (∀ a64' tot64',
          let pr := addAccList ks d a128 tot128
          tot64' = pr.2 →
          (tot64' < LIM64 → SlotMatch a64' pr.1 tot64') →
          cont a64' tot64' = res) →
        addAcc64K ks d cont a64 tot64 = res := by
  induction ks with
  | nil =>
    intro a64 a128 tot64 tot128 htot hm res hfin
    exact hfin a64 tot64 htot hm
  | cons k ks ih =>
    intro a64 a128 tot64 tot128 htot hm res hfin
    show addAcc64K ks d cont (Nat.add a64 (Nat.shiftLeft d (Nat.shiftLeft k 6))) (Nat.add tot64 d) = res
    apply ih _ (Nat.add a128 (Nat.shiftLeft d (Nat.shiftLeft k 7))) _ (Nat.add tot128 d)
    · rw [htot]
    · intro hlim
      have h1 : tot64 < LIM64 := by rw [nat_add_def] at hlim; omega
      exact slotMatch_add (hm h1) hlim
    · exact hfin

private theorem sm_addPList (ks : List Nat) (d aP tP : Nat) (t : PNTree8)
    (cont : Nat → Nat → Bool) (res : Bool)
    (htP : tP = t.totP) (hmP : tP < LIM64 → SlotMatch aP t.accP tP)
    (hfin : ∀ aP' tP',
      tP' = (addPList ks d t).totP →
      (tP' < LIM64 → SlotMatch aP' (addPList ks d t).accP tP') →
      cont aP' tP' = res) :
    addAcc64K ks d cont aP tP = res :=
  addAcc64K_spec ks d cont aP t.accP tP t.totP htP hmP res hfin

private theorem sm_addNList (ks : List Nat) (d aN tN : Nat) (t : PNTree8)
    (cont : Nat → Nat → Bool) (res : Bool)
    (htN : tN = t.totN) (hmN : tN < LIM64 → SlotMatch aN t.accN tN)
    (hfin : ∀ aN' tN',
      tN' = (addNList ks d t).totN →
      (tN' < LIM64 → SlotMatch aN' (addNList ks d t).accN tN') →
      cont aN' tN' = res) :
    addAcc64K ks d cont aN tN = res :=
  addAcc64K_spec ks d cont aN t.accN tN t.totN htN hmN res hfin

/-! ## §7 142 Modular Family Step Equivalences (`rowK_c_spec`) -/

private abbrev RowStepSpec
    (rf : DenseGraphCache → DenseDynState → Prec → Nat → Nat → Nat →
          Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat → Bool) → Bool)
    (fam : DenseFam) : Prop :=
  ∀ (dgc : DenseGraphCache) (dps : DenseDynState) (pr : Prec) (s1 i mult : Nat)
    (allRows rest : List Nat) (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (ret : Option (PNTree8 × Nat × Nat) → Bool),
    s1 = selP (prToNat pr) 1000 10000 100000 1000000 10000000 →
    ret none = false → RowContOk dgc dps (prToNat pr) allRows rest cont ret →
    ∀ (aP aN tP tN gp gn : Nat) (t : PNTree8),
    runDenseRows dgc dps (prToNat pr) allRows .e 0 0 =
      (match denseRowStep dgc dps (prToNat pr) fam i mult t gp gn with
       | none => none | some (t', gp', gn') => runDenseRows dgc dps (prToNat pr) rest t' gp' gn') →
    tP = t.totP → tN = t.totN →
    (tP < LIM64 → SlotMatch aP t.accP tP) → (tN < LIM64 → SlotMatch aN t.accN tN) →
    rf dgc dps pr s1 i mult aP aN tP tN gp gn cont =
    ret (match denseRowStep dgc dps (prToNat pr) fam i mult t gp gn with
         | none => none | some (t', gp', gn') => runDenseRows dgc dps (prToNat pr) rest t' gp' gn')

private theorem sm_listP (dgc : DenseGraphCache) (dps : DenseDynState) (p : Nat) (rest : List Nat)
    (ret : Option (PNTree8 × Nat × Nat) → Bool) (ks : List Nat) (d aP tP gp gn : Nat) (t : PNTree8)
    (cont : Nat → Nat → Bool)
    (htP : tP = t.totP) (hmP : tP < LIM64 → SlotMatch aP t.accP tP)
    (hfin : ∀ aP' tP', tP' = (addPList ks d t).totP →
      (tP' < LIM64 → SlotMatch aP' (addPList ks d t).accP tP') →
      cont aP' tP' = ret (runDenseRows dgc dps p rest (addPList ks d t) gp gn)) :
    addAcc64K ks d cont aP tP = ret (runDenseRows dgc dps p rest (addPList ks d t) gp gn) :=
  sm_addPList ks d aP tP t cont _ htP hmP hfin

private theorem sm_listN (dgc : DenseGraphCache) (dps : DenseDynState) (p : Nat) (rest : List Nat)
    (ret : Option (PNTree8 × Nat × Nat) → Bool) (ks : List Nat) (d aN tN gp gn : Nat) (t : PNTree8)
    (cont : Nat → Nat → Bool)
    (htN : tN = t.totN) (hmN : tN < LIM64 → SlotMatch aN t.accN tN)
    (hfin : ∀ aN' tN', tN' = (addNList ks d t).totN →
      (tN' < LIM64 → SlotMatch aN' (addNList ks d t).accN tN') →
      cont aN' tN' = ret (runDenseRows dgc dps p rest (addNList ks d t) gp gn)) :
    addAcc64K ks d cont aN tN = ret (runDenseRows dgc dps p rest (addNList ks d t) gp gn) :=
  sm_addNList ks d aN tN t cont _ htN hmN hfin

private def SInv (a64 t64 a128 t128 : Nat) : Prop :=
  t64 = t128 ∧ (t64 < LIM64 → SlotMatch a64 a128 t64)

private theorem si_addP {a64 t64 k d : Nat} {t : PNTree8}
    (h : SInv a64 t64 t.accP t.totP) :
    SInv (Nat.add a64 (Nat.shiftLeft d (Nat.shiftLeft k 6))) (Nat.add t64 d)
      (t.addP k d).accP (t.addP k d).totP :=
  sm_addP h.1 h.2

private theorem si_addN {a64 t64 k d : Nat} {t : PNTree8}
    (h : SInv a64 t64 t.accN t.totN) :
    SInv (Nat.add a64 (Nat.shiftLeft d (Nat.shiftLeft k 6))) (Nat.add t64 d)
      (t.addN k d).accN (t.addN k d).totN :=
  sm_addN h.1 h.2

private theorem si_passPN {a64 t64 k d : Nat} {t : PNTree8}
    (h : SInv a64 t64 t.accP t.totP) : SInv a64 t64 (t.addN k d).accP (t.addN k d).totP := h

private theorem si_passNP {a64 t64 k d : Nat} {t : PNTree8}
    (h : SInv a64 t64 t.accN t.totN) : SInv a64 t64 (t.addP k d).accN (t.addP k d).totN := h

private theorem si_passPL {a64 t64 : Nat} {ks : List Nat} {d : Nat} {t : PNTree8}
    (h : SInv a64 t64 t.accN t.totN) : SInv a64 t64 (addPList ks d t).accN (addPList ks d t).totN := h

private theorem si_passNL {a64 t64 : Nat} {ks : List Nat} {d : Nat} {t : PNTree8}
    (h : SInv a64 t64 t.accP t.totP) : SInv a64 t64 (addNList ks d t).accP (addNList ks d t).totP := h

private theorem sm_listP_inv {dgc : DenseGraphCache} {dps : DenseDynState} {p : Nat} {rest : List Nat}
    {ret : Option (PNTree8 × Nat × Nat) → Bool} {ks : List Nat} {d aP tP gp gn : Nat} {t : PNTree8}
    {cont : Nat → Nat → Bool}
    (hP : SInv aP tP t.accP t.totP)
    (hfin : ∀ aP' tP', SInv aP' tP' (addPList ks d t).accP (addPList ks d t).totP →
      cont aP' tP' = ret (runDenseRows dgc dps p rest (addPList ks d t) gp gn)) :
    addAcc64K ks d cont aP tP = ret (runDenseRows dgc dps p rest (addPList ks d t) gp gn) :=
  sm_listP dgc dps p rest ret ks d aP tP gp gn t cont hP.1 hP.2 fun aP' tP' h1 h2 => hfin aP' tP' ⟨h1, h2⟩

private theorem sm_listN_inv {dgc : DenseGraphCache} {dps : DenseDynState} {p : Nat} {rest : List Nat}
    {ret : Option (PNTree8 × Nat × Nat) → Bool} {ks : List Nat} {d aN tN gp gn : Nat} {t : PNTree8}
    {cont : Nat → Nat → Bool}
    (hN : SInv aN tN t.accN t.totN)
    (hfin : ∀ aN' tN', SInv aN' tN' (addNList ks d t).accN (addNList ks d t).totN →
      cont aN' tN' = ret (runDenseRows dgc dps p rest (addNList ks d t) gp gn)) :
    addAcc64K ks d cont aN tN = ret (runDenseRows dgc dps p rest (addNList ks d t) gp gn) :=
  sm_listN dgc dps p rest ret ks d aN tN gp gn t cont hN.1 hN.2 fun aN' tN' h1 h2 => hfin aN' tN' ⟨h1, h2⟩

private theorem if_bt {α : Type} (m i : Nat) (f t : α) :
    (if Nat.beq (Nat.land m (Nat.shiftLeft 1 i)) 0 = true then f else t) =
    (if bitTest m i = true then t else f) := by
  unfold bitTest; cases Nat.beq (Nat.land m (Nat.shiftLeft 1 i)) 0 <;> rfl

private theorem if_and_eq {α : Type} (a b : Bool) (t e : α) :
    (if (a && b) = true then t else e) = (if a = true then (if b = true then t else e) else e) := by
  cases a <;> cases b <;> rfl

private noncomputable def optRun (dgc : DenseGraphCache) (dps : DenseDynState) (p : Nat)
    (rest : List Nat) : Option (PNTree8 × Nat × Nat) → Option (PNTree8 × Nat × Nat)
  | none => none
  | some (t', gp', gn') => runDenseRows dgc dps p rest t' gp' gn'

private theorem guard_peel {dgc : DenseGraphCache} {dps : DenseDynState} {p : Nat}
    {allRows rest : List Nat} {c : Bool} {lhsT : Bool}
    {rhsT : Option (PNTree8 × Nat × Nat)} {ret : Option (PNTree8 × Nat × Nat) → Bool}
    (hnone : ret none = false)
    (ht : c = true →
      runDenseRows dgc dps p allRows .e 0 0 = optRun dgc dps p rest rhsT →
      lhsT = ret (optRun dgc dps p rest rhsT))
    (hall : runDenseRows dgc dps p allRows .e 0 0 =
      optRun dgc dps p rest (if c = true then rhsT else none)) :
    (if c = true then lhsT else false) =
    ret (optRun dgc dps p rest (if c = true then rhsT else none)) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hnone.symm
  · simp only [↓reduceIte] at hall ⊢
    exact ht rfl hall

private theorem row_cont_inv {dgc : DenseGraphCache} {dps : DenseDynState} {p : Nat}
    {allRows rest : List Nat} {cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    {ret : Option (PNTree8 × Nat × Nat) → Bool}
    (hcont : RowContOk dgc dps p allRows rest cont ret)
    {aP aN tP tN gp gn : Nat} {t : PNTree8}
    (hall : runDenseRows dgc dps p allRows .e 0 0 = runDenseRows dgc dps p rest t gp gn)
    (hP : SInv aP tP t.accP t.totP) (hN : SInv aN tN t.accN t.totN) :
    cont aP aN tP tN gp gn = ret (runDenseRows dgc dps p rest t gp gn) :=
  hcont aP aN tP tN gp gn t hall hP.1 hN.1 hP.2 hN.2

set_option hygiene false in
local macro "sinvP" h0:ident : tactic => `(tactic| (
  repeat' first
    | with_reducible exact $h0:ident
    | with_reducible refine si_addP ?_
    | with_reducible refine si_passPN ?_
    | with_reducible refine si_passNL ?_))

set_option hygiene false in
local macro "sinvN" h0:ident : tactic => `(tactic| (
  repeat' first
    | with_reducible exact $h0:ident
    | with_reducible refine si_addN ?_
    | with_reducible refine si_passNP ?_
    | with_reducible refine si_passPL ?_))

set_option hygiene false in
local macro "row_tac" rk:ident : tactic => `(tactic| (
  intro dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  subst hs1
  have hP0 : SInv aP tP t.accP t.totP := ⟨htP, hmP⟩
  have hN0 : SInv aN tN t.accN t.totN := ⟨htN, hmN⟩
  change runDenseRows dgc dps (prToNat pr) allRows .e 0 0 =
    optRun dgc dps (prToNat pr) rest (denseRowStep dgc dps (prToNat pr) _ i mult t gp gn) at hall
  change _ = ret (optRun dgc dps (prToNat pr) rest (denseRowStep dgc dps (prToNat pr) _ i mult t gp gn))
  dsimp only [denseRowStep, denseRowStepM3, denseRowStepM2, denseRowStepMX] at hall ⊢
  try simp only [if_and_eq] at hall ⊢
  simp only [$rk:ident, ble_succ_eq_blt, selPK_eq, l8_get3K_eq, l8_get2K_eq, nf_bt, nf_rec, if_bt]
  repeat (refine guard_peel hnone (fun _ hall => ?_) hall)
  dsimp only [optRun] at hall ⊢
  first
    | with_reducible exact row_cont_inv hcont hall (by sinvP hP0) (by sinvN hN0)
    | (with_reducible refine sm_listP_inv (by sinvP hP0) ?_
       intro aP' tP' hPF
       with_reducible exact row_cont_inv hcont hall hPF (by sinvN hN0))
    | (with_reducible refine sm_listN_inv (by sinvN hN0) ?_
       intro aN' tN' hNF
       with_reducible exact row_cont_inv hcont hall (by sinvP hP0) hNF)))

private theorem rowK_0_spec : RowStepSpec rowK_0 (DenseFam.m3 DenseFamM3.RHA) := by row_tac rowK_0
private theorem rowK_1_spec : RowStepSpec rowK_1 (DenseFam.m3 DenseFamM3.RHB) := by row_tac rowK_1
private theorem rowK_2_spec : RowStepSpec rowK_2 (DenseFam.m3 DenseFamM3.azim_sum) := by row_tac rowK_2
private theorem rowK_3_spec : RowStepSpec rowK_3 (DenseFam.m3 DenseFamM3.azim_sum_neg) := by row_tac rowK_3
private theorem rowK_4_spec : RowStepSpec rowK_4 (DenseFam.m3 DenseFamM3.ineq106) := by row_tac rowK_4
private theorem rowK_5_spec : RowStepSpec rowK_5 (DenseFam.m3 DenseFamM3.ineq107) := by row_tac rowK_5
private theorem rowK_6_spec : RowStepSpec rowK_6 (DenseFam.m3 DenseFamM3.ineq108) := by row_tac rowK_6
private theorem rowK_7_spec : RowStepSpec rowK_7 (DenseFam.m3 DenseFamM3.ineq109) := by row_tac rowK_7
private theorem rowK_9_spec : RowStepSpec rowK_9 (DenseFam.m3 DenseFamM3.ineq111) := by row_tac rowK_9
private theorem rowK_10_spec : RowStepSpec rowK_10 (DenseFam.m3 DenseFamM3.ineq112) := by row_tac rowK_10
private theorem rowK_11_spec : RowStepSpec rowK_11 (DenseFam.m3 DenseFamM3.ineq113) := by row_tac rowK_11
private theorem rowK_12_spec : RowStepSpec rowK_12 (DenseFam.m3 DenseFamM3.ineq114) := by row_tac rowK_12
private theorem rowK_13_spec : RowStepSpec rowK_13 (DenseFam.m3 DenseFamM3.ineq115) := by row_tac rowK_13
private theorem rowK_15_spec : RowStepSpec rowK_15 (DenseFam.m3 DenseFamM3.ineq117) := by row_tac rowK_15
private theorem rowK_16_spec : RowStepSpec rowK_16 (DenseFam.m3 DenseFamM3.ineq119) := by row_tac rowK_16
private theorem rowK_17_spec : RowStepSpec rowK_17 (DenseFam.m3 DenseFamM3.ineq120) := by row_tac rowK_17
private theorem rowK_18_spec : RowStepSpec rowK_18 (DenseFam.m3 DenseFamM3.ln_def) := by row_tac rowK_18
private theorem rowK_19_spec : RowStepSpec rowK_19 (DenseFam.m3 DenseFamM3.ln_def_neg) := by row_tac rowK_19
private theorem rowK_20_spec : RowStepSpec rowK_20 (DenseFam.m3 DenseFamM3.rhazim_sum) := by row_tac rowK_20
private theorem rowK_21_spec : RowStepSpec rowK_21 (DenseFam.m3 DenseFamM3.rhazim_sum_neg) := by row_tac rowK_21
private theorem rowK_22_spec : RowStepSpec rowK_22 (DenseFam.m3 DenseFamM3.rho_def) := by row_tac rowK_22
private theorem rowK_23_spec : RowStepSpec rowK_23 (DenseFam.m3 DenseFamM3.rho_def_neg) := by row_tac rowK_23
private theorem rowK_25_spec : RowStepSpec rowK_25 (DenseFam.m3 DenseFamM3.sol_sum3_neg) := by row_tac rowK_25
private theorem rowK_32_spec : RowStepSpec rowK_32 (DenseFam.m3 DenseFamM3.tau4) := by row_tac rowK_32
private theorem rowK_33_spec : RowStepSpec rowK_33 (DenseFam.m3 DenseFamM3.tau5) := by row_tac rowK_33
private theorem rowK_34_spec : RowStepSpec rowK_34 (DenseFam.m3 DenseFamM3.tau6) := by row_tac rowK_34
private theorem rowK_36_spec : RowStepSpec rowK_36 (DenseFam.m3 DenseFamM3.tau_sum3_neg) := by row_tac rowK_36
private theorem rowK_38_spec : RowStepSpec rowK_38 (DenseFam.m3 DenseFamM3.tau_sum4_neg) := by row_tac rowK_38
private theorem rowK_40_spec : RowStepSpec rowK_40 (DenseFam.m3 DenseFamM3.tau_sum5_neg) := by row_tac rowK_40
private theorem rowK_42_spec : RowStepSpec rowK_42 (DenseFam.m3 DenseFamM3.tau_sum6_neg) := by row_tac rowK_42
private theorem rowK_43_spec : RowStepSpec rowK_43 (DenseFam.m2 DenseFamM2.crossdiag) := by row_tac rowK_43
private theorem rowK_44_spec : RowStepSpec rowK_44 (DenseFam.m2 DenseFamM2.ineq100) := by row_tac rowK_44
private theorem rowK_45_spec : RowStepSpec rowK_45 (DenseFam.m2 DenseFamM2.ineq101) := by row_tac rowK_45
private theorem rowK_46_spec : RowStepSpec rowK_46 (DenseFam.m2 DenseFamM2.ineq102) := by row_tac rowK_46
private theorem rowK_47_spec : RowStepSpec rowK_47 (DenseFam.m2 DenseFamM2.ineq103) := by row_tac rowK_47
private theorem rowK_48_spec : RowStepSpec rowK_48 (DenseFam.m2 DenseFamM2.ineq104) := by row_tac rowK_48
private theorem rowK_49_spec : RowStepSpec rowK_49 (DenseFam.m2 DenseFamM2.ineq105) := by row_tac rowK_49
private theorem rowK_50_spec : RowStepSpec rowK_50 (DenseFam.m2 DenseFamM2.ineq118) := by row_tac rowK_50
private theorem rowK_52_spec : RowStepSpec rowK_52 (DenseFam.m2 DenseFamM2.ineq17) := by row_tac rowK_52
private theorem rowK_54_spec : RowStepSpec rowK_54 (DenseFam.m2 DenseFamM2.ineq21) := by row_tac rowK_54
private theorem rowK_55_spec : RowStepSpec rowK_55 (DenseFam.m2 DenseFamM2.ineq3) := by row_tac rowK_55
private theorem rowK_57_spec : RowStepSpec rowK_57 (DenseFam.m2 DenseFamM2.ineq31) := by row_tac rowK_57
private theorem rowK_58_spec : RowStepSpec rowK_58 (DenseFam.m2 DenseFamM2.ineq35) := by row_tac rowK_58
private theorem rowK_59_spec : RowStepSpec rowK_59 (DenseFam.m2 DenseFamM2.ineq38) := by row_tac rowK_59
private theorem rowK_62_spec : RowStepSpec rowK_62 (DenseFam.m2 DenseFamM2.ineq49) := by row_tac rowK_62
private theorem rowK_64_spec : RowStepSpec rowK_64 (DenseFam.m2 DenseFamM2.ineq53) := by row_tac rowK_64
private theorem rowK_65_spec : RowStepSpec rowK_65 (DenseFam.m2 DenseFamM2.ineq6) := by row_tac rowK_65
private theorem rowK_67_spec : RowStepSpec rowK_67 (DenseFam.m2 DenseFamM2.ineq73) := by row_tac rowK_67
private theorem rowK_68_spec : RowStepSpec rowK_68 (DenseFam.m2 DenseFamM2.ineq74) := by row_tac rowK_68
private theorem rowK_69_spec : RowStepSpec rowK_69 (DenseFam.m2 DenseFamM2.ineq75) := by row_tac rowK_69
private theorem rowK_70_spec : RowStepSpec rowK_70 (DenseFam.m2 DenseFamM2.ineq76) := by row_tac rowK_70
private theorem rowK_71_spec : RowStepSpec rowK_71 (DenseFam.m2 DenseFamM2.ineq82) := by row_tac rowK_71
private theorem rowK_74_spec : RowStepSpec rowK_74 (DenseFam.m2 DenseFamM2.ineq85) := by row_tac rowK_74
private theorem rowK_75_spec : RowStepSpec rowK_75 (DenseFam.m2 DenseFamM2.ineq86) := by row_tac rowK_75
private theorem rowK_79_spec : RowStepSpec rowK_79 (DenseFam.m2 DenseFamM2.ineq95) := by row_tac rowK_79
private theorem rowK_80_spec : RowStepSpec rowK_80 (DenseFam.m2 DenseFamM2.ineq96) := by row_tac rowK_80
private theorem rowK_82_spec : RowStepSpec rowK_82 (DenseFam.m2 DenseFamM2.ineq98) := by row_tac rowK_82
private theorem rowK_83_spec : RowStepSpec rowK_83 (DenseFam.m2 DenseFamM2.ineq99) := by row_tac rowK_83
private theorem rowK_84_spec : RowStepSpec rowK_84 (DenseFam.m2 DenseFamM2.perimZ) := by row_tac rowK_84
private theorem rowK_85_spec : RowStepSpec rowK_85 (DenseFam.m2 DenseFamM2.tau5h) := by row_tac rowK_85
private theorem rowK_86_spec : RowStepSpec rowK_86 (DenseFam.m2 DenseFamM2.tauB4h) := by row_tac rowK_86
private theorem rowK_88_spec : RowStepSpec rowK_88 (DenseFam.mx DenseFamMX.RHBHI) := by row_tac rowK_88
private theorem rowK_89_spec : RowStepSpec rowK_89 (DenseFam.mx DenseFamMX.RHBLO) := by row_tac rowK_89
private theorem rowK_90_spec : RowStepSpec rowK_90 (DenseFam.mx DenseFamMX.ineq0) := by row_tac rowK_90
private theorem rowK_91_spec : RowStepSpec rowK_91 (DenseFam.mx DenseFamMX.ineq1) := by row_tac rowK_91
private theorem rowK_92_spec : RowStepSpec rowK_92 (DenseFam.mx DenseFamMX.ineq10) := by row_tac rowK_92
private theorem rowK_93_spec : RowStepSpec rowK_93 (DenseFam.mx DenseFamMX.ineq11) := by row_tac rowK_93
private theorem rowK_94_spec : RowStepSpec rowK_94 (DenseFam.mx DenseFamMX.ineq13) := by row_tac rowK_94
private theorem rowK_96_spec : RowStepSpec rowK_96 (DenseFam.mx DenseFamMX.ineq15) := by row_tac rowK_96
private theorem rowK_97_spec : RowStepSpec rowK_97 (DenseFam.mx DenseFamMX.ineq16) := by row_tac rowK_97
private theorem rowK_98_spec : RowStepSpec rowK_98 (DenseFam.mx DenseFamMX.ineq18) := by row_tac rowK_98
private theorem rowK_101_spec : RowStepSpec rowK_101 (DenseFam.mx DenseFamMX.ineq22) := by row_tac rowK_101
private theorem rowK_102_spec : RowStepSpec rowK_102 (DenseFam.mx DenseFamMX.ineq23) := by row_tac rowK_102
private theorem rowK_104_spec : RowStepSpec rowK_104 (DenseFam.mx DenseFamMX.ineq25) := by row_tac rowK_104
private theorem rowK_106_spec : RowStepSpec rowK_106 (DenseFam.mx DenseFamMX.ineq27) := by row_tac rowK_106
private theorem rowK_109_spec : RowStepSpec rowK_109 (DenseFam.mx DenseFamMX.ineq32) := by row_tac rowK_109
private theorem rowK_110_spec : RowStepSpec rowK_110 (DenseFam.mx DenseFamMX.ineq33) := by row_tac rowK_110
private theorem rowK_115_spec : RowStepSpec rowK_115 (DenseFam.mx DenseFamMX.ineq40) := by row_tac rowK_115
private theorem rowK_117_spec : RowStepSpec rowK_117 (DenseFam.mx DenseFamMX.ineq42) := by row_tac rowK_117
private theorem rowK_118_spec : RowStepSpec rowK_118 (DenseFam.mx DenseFamMX.ineq43) := by row_tac rowK_118
private theorem rowK_119_spec : RowStepSpec rowK_119 (DenseFam.mx DenseFamMX.ineq45) := by row_tac rowK_119
private theorem rowK_121_spec : RowStepSpec rowK_121 (DenseFam.mx DenseFamMX.ineq47) := by row_tac rowK_121
private theorem rowK_122_spec : RowStepSpec rowK_122 (DenseFam.mx DenseFamMX.ineq48) := by row_tac rowK_122
private theorem rowK_124_spec : RowStepSpec rowK_124 (DenseFam.mx DenseFamMX.ineq50) := by row_tac rowK_124
private theorem rowK_126_spec : RowStepSpec rowK_126 (DenseFam.mx DenseFamMX.ineq54) := by row_tac rowK_126
private theorem rowK_127_spec : RowStepSpec rowK_127 (DenseFam.mx DenseFamMX.ineq55) := by row_tac rowK_127
private theorem rowK_129_spec : RowStepSpec rowK_129 (DenseFam.mx DenseFamMX.ineq57) := by row_tac rowK_129
private theorem rowK_133_spec : RowStepSpec rowK_133 (DenseFam.mx DenseFamMX.ineq61) := by row_tac rowK_133
private theorem rowK_135_spec : RowStepSpec rowK_135 (DenseFam.mx DenseFamMX.ineq63) := by row_tac rowK_135
private theorem rowK_140_spec : RowStepSpec rowK_140 (DenseFam.mx DenseFamMX.ineq68) := by row_tac rowK_140
private theorem rowK_141_spec : RowStepSpec rowK_141 (DenseFam.mx DenseFamMX.ineq69) := by row_tac rowK_141
private theorem rowK_145_spec : RowStepSpec rowK_145 (DenseFam.mx DenseFamMX.ineq79) := by row_tac rowK_145
private theorem rowK_146_spec : RowStepSpec rowK_146 (DenseFam.mx DenseFamMX.ineq8) := by row_tac rowK_146
private theorem rowK_147_spec : RowStepSpec rowK_147 (DenseFam.mx DenseFamMX.ineq80) := by row_tac rowK_147
private theorem rowK_148_spec : RowStepSpec rowK_148 (DenseFam.mx DenseFamMX.ineq81) := by row_tac rowK_148
private theorem rowK_154_spec : RowStepSpec rowK_154 (DenseFam.mx DenseFamMX.yy1) := by row_tac rowK_154
private theorem rowK_155_spec : RowStepSpec rowK_155 (DenseFam.mx DenseFamMX.yy2) := by row_tac rowK_155

private abbrev GrpStepSpec
    (gf : DenseGraphCache → DenseDynState → Prec → Nat → Nat → Nat → Nat →
          Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat → Bool) → Bool)
    (base : Nat) : Prop :=
  ∀ (dgc : DenseGraphCache) (dps : DenseDynState) (pr : Prec) (s1 lo i mult : Nat),
    lo < 16 → base + lo < 156 →
    ∀ (allRows rest : List Nat) (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
      (ret : Option (PNTree8 × Nat × Nat) → Bool),
      s1 = selP (prToNat pr) 1000 10000 100000 1000000 10000000 →
      ret none = false → RowContOk dgc dps (prToNat pr) allRows rest cont ret →
      ∀ (aP aN tP tN gp gn : Nat) (t : PNTree8),
      runDenseRows dgc dps (prToNat pr) allRows .e 0 0 =
        (match decodeDenseFam (base + lo) with
         | none => none
         | some fam => match denseRowStep dgc dps (prToNat pr) fam i mult t gp gn with
           | none => none | some (t', gp', gn') => runDenseRows dgc dps (prToNat pr) rest t' gp' gn') →
      tP = t.totP → tN = t.totN →
      (tP < LIM64 → SlotMatch aP t.accP tP) → (tN < LIM64 → SlotMatch aN t.accN tN) →
      gf dgc dps pr s1 lo i mult aP aN tP tN gp gn cont =
      ret (match decodeDenseFam (base + lo) with
           | none => none
           | some fam => match denseRowStep dgc dps (prToNat pr) fam i mult t gp gn with
             | none => none | some (t', gp', gn') => runDenseRows dgc dps (prToNat pr) rest t' gp' gn')

private theorem grpK_0_spec : GrpStepSpec grpK_0 0 := by
  intro dgc dps pr s1 lo i mult hlo hcode allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  match lo with
  | 0 => exact rowK_0_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 1 => exact rowK_1_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 2 => exact rowK_2_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 3 => exact rowK_3_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 4 => exact rowK_4_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 5 => exact rowK_5_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 6 => exact rowK_6_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 7 => exact rowK_7_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 8 => exact hnone.symm
  | 9 => exact rowK_9_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 10 => exact rowK_10_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 11 => exact rowK_11_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 12 => exact rowK_12_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 13 => exact rowK_13_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 14 => exact hnone.symm
  | 15 => exact rowK_15_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | n + 16 => omega
private theorem grpK_1_spec : GrpStepSpec grpK_1 16 := by
  intro dgc dps pr s1 lo i mult hlo hcode allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  match lo with
  | 0 => exact rowK_16_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 1 => exact rowK_17_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 2 => exact rowK_18_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 3 => exact rowK_19_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 4 => exact rowK_20_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 5 => exact rowK_21_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 6 => exact rowK_22_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 7 => exact rowK_23_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 8 => exact hnone.symm
  | 9 => exact rowK_25_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 10 => exact hnone.symm
  | 11 => exact hnone.symm
  | 12 => exact hnone.symm
  | 13 => exact hnone.symm
  | 14 => exact hnone.symm
  | 15 => exact hnone.symm
  | n + 16 => omega
private theorem grpK_2_spec : GrpStepSpec grpK_2 32 := by
  intro dgc dps pr s1 lo i mult hlo hcode allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  match lo with
  | 0 => exact rowK_32_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 1 => exact rowK_33_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 2 => exact rowK_34_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 3 => exact hnone.symm
  | 4 => exact rowK_36_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 5 => exact hnone.symm
  | 6 => exact rowK_38_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 7 => exact hnone.symm
  | 8 => exact rowK_40_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 9 => exact hnone.symm
  | 10 => exact rowK_42_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 11 => exact rowK_43_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 12 => exact rowK_44_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 13 => exact rowK_45_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 14 => exact rowK_46_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 15 => exact rowK_47_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | n + 16 => omega
private theorem grpK_3_spec : GrpStepSpec grpK_3 48 := by
  intro dgc dps pr s1 lo i mult hlo hcode allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  match lo with
  | 0 => exact rowK_48_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 1 => exact rowK_49_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 2 => exact rowK_50_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 3 => exact hnone.symm
  | 4 => exact rowK_52_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 5 => exact hnone.symm
  | 6 => exact rowK_54_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 7 => exact rowK_55_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 8 => exact hnone.symm
  | 9 => exact rowK_57_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 10 => exact rowK_58_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 11 => exact rowK_59_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 12 => exact hnone.symm
  | 13 => exact hnone.symm
  | 14 => exact rowK_62_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 15 => exact hnone.symm
  | n + 16 => omega
private theorem grpK_4_spec : GrpStepSpec grpK_4 64 := by
  intro dgc dps pr s1 lo i mult hlo hcode allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  match lo with
  | 0 => exact rowK_64_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 1 => exact rowK_65_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 2 => exact hnone.symm
  | 3 => exact rowK_67_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 4 => exact rowK_68_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 5 => exact rowK_69_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 6 => exact rowK_70_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 7 => exact rowK_71_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 8 => exact hnone.symm
  | 9 => exact hnone.symm
  | 10 => exact rowK_74_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 11 => exact rowK_75_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 12 => exact hnone.symm
  | 13 => exact hnone.symm
  | 14 => exact hnone.symm
  | 15 => exact rowK_79_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | n + 16 => omega
private theorem grpK_5_spec : GrpStepSpec grpK_5 80 := by
  intro dgc dps pr s1 lo i mult hlo hcode allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  match lo with
  | 0 => exact rowK_80_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 1 => exact hnone.symm
  | 2 => exact rowK_82_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 3 => exact rowK_83_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 4 => exact rowK_84_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 5 => exact rowK_85_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 6 => exact rowK_86_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 7 => exact hnone.symm
  | 8 => exact rowK_88_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 9 => exact rowK_89_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 10 => exact rowK_90_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 11 => exact rowK_91_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 12 => exact rowK_92_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 13 => exact rowK_93_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 14 => exact rowK_94_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 15 => exact hnone.symm
  | n + 16 => omega
private theorem grpK_6_spec : GrpStepSpec grpK_6 96 := by
  intro dgc dps pr s1 lo i mult hlo hcode allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  match lo with
  | 0 => exact rowK_96_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 1 => exact rowK_97_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 2 => exact rowK_98_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 3 => exact hnone.symm
  | 4 => exact hnone.symm
  | 5 => exact rowK_101_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 6 => exact rowK_102_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 7 => exact hnone.symm
  | 8 => exact rowK_104_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 9 => exact hnone.symm
  | 10 => exact rowK_106_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 11 => exact hnone.symm
  | 12 => exact hnone.symm
  | 13 => exact rowK_109_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 14 => exact rowK_110_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 15 => exact hnone.symm
  | n + 16 => omega
private theorem grpK_7_spec : GrpStepSpec grpK_7 112 := by
  intro dgc dps pr s1 lo i mult hlo hcode allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  match lo with
  | 0 => exact hnone.symm
  | 1 => exact hnone.symm
  | 2 => exact hnone.symm
  | 3 => exact rowK_115_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 4 => exact hnone.symm
  | 5 => exact rowK_117_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 6 => exact rowK_118_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 7 => exact rowK_119_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 8 => exact hnone.symm
  | 9 => exact rowK_121_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 10 => exact rowK_122_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 11 => exact hnone.symm
  | 12 => exact rowK_124_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 13 => exact hnone.symm
  | 14 => exact rowK_126_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 15 => exact rowK_127_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | n + 16 => omega
private theorem grpK_8_spec : GrpStepSpec grpK_8 128 := by
  intro dgc dps pr s1 lo i mult hlo hcode allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  match lo with
  | 0 => exact hnone.symm
  | 1 => exact rowK_129_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 2 => exact hnone.symm
  | 3 => exact hnone.symm
  | 4 => exact hnone.symm
  | 5 => exact rowK_133_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 6 => exact hnone.symm
  | 7 => exact rowK_135_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 8 => exact hnone.symm
  | 9 => exact hnone.symm
  | 10 => exact hnone.symm
  | 11 => exact hnone.symm
  | 12 => exact rowK_140_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 13 => exact rowK_141_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 14 => exact hnone.symm
  | 15 => exact hnone.symm
  | n + 16 => omega
private theorem grpK_9_spec : GrpStepSpec grpK_9 144 := by
  intro dgc dps pr s1 lo i mult hlo hcode allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  match lo with
  | 0 => exact hnone.symm
  | 1 => exact rowK_145_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 2 => exact rowK_146_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 3 => exact rowK_147_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 4 => exact rowK_148_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 5 => exact hnone.symm
  | 6 => exact hnone.symm
  | 7 => exact hnone.symm
  | 8 => exact hnone.symm
  | 9 => exact hnone.symm
  | 10 => exact rowK_154_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 11 => exact rowK_155_spec dgc dps pr s1 i mult allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
  | 12 => exact hnone.symm
  | 13 => exact hnone.symm
  | 14 => exact hnone.symm
  | 15 => exact hnone.symm
  | n + 16 => omega

private theorem stepRowK_spec (dgc : DenseGraphCache) (dps : DenseDynState) (pr : Prec) (s1 word : Nat)
    (allRows rest : List Nat) (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (ret : Option (PNTree8 × Nat × Nat) → Bool)
    (hs1 : s1 = selP (prToNat pr) 1000 10000 100000 1000000 10000000)
    (hnone : ret none = false) (hcont : RowContOk dgc dps (prToNat pr) allRows rest cont ret)
    (aP aN tP tN gp gn : Nat) (t : PNTree8)
    (hall : runDenseRows dgc dps (prToNat pr) allRows .e 0 0 = runDenseRows dgc dps (prToNat pr) (word :: rest) t gp gn)
    (htP : tP = t.totP) (htN : tN = t.totN)
    (hmP : tP < LIM64 → SlotMatch aP t.accP tP) (hmN : tN < LIM64 → SlotMatch aN t.accN tN) :
    stepRowK dgc dps pr s1 word aP aN tP tN gp gn cont =
    ret (runDenseRows dgc dps (prToNat pr) (word :: rest) t gp gn) := by
  unfold stepRowK
  dsimp only
  have hstep : runDenseRows dgc dps (prToNat pr) (word :: rest) t gp gn =
      (match decodeDenseFam (Nat.land word 255) with
       | none => none
       | some fam => match denseRowStep dgc dps (prToNat pr) fam (Nat.land (Nat.shiftRight word 8) 127) (Nat.shiftRight word 15) t gp gn with
         | none => none
         | some (t', gp', gn') => runDenseRows dgc dps (prToNat pr) rest t' gp' gn') := rfl
  rw [hstep] at hall ⊢
  generalize Nat.land word 255 = fcode at hall ⊢
  generalize Nat.land (Nat.shiftRight word 8) 127 = i at hall ⊢
  generalize Nat.shiftRight word 15 = mult at hall ⊢
  have h155 : Nat.ble fcode 155 = Nat.blt fcode 156 := by
    apply Bool.eq_iff_iff.mpr; rw [Nat.ble_eq, Nat.blt_eq]; omega
  cases hle : Nat.ble fcode 155 with
  | false =>
    have hge : Nat.blt fcode 156 = false := by rw [← h155, hle]
    have hdec : decodeDenseFam fcode = none := by unfold decodeDenseFam; rw [hge]; rfl
    rw [hdec]; exact hnone.symm
  | true =>
    have hlt : fcode < 156 := by have := Nat.ble_eq.mp hle; omega
    have hhi_eq : Nat.shiftRight fcode 4 = fcode / 16 := by
      rw [nat_shr_def, Nat.shiftRight_eq_div_pow]
    have hlo_eq : Nat.land fcode 15 = fcode % 16 := by
      simpa [nat_land_def] using Nat.and_two_pow_sub_one_eq_mod fcode 4
    have hhi_lt : fcode / 16 < 10 := by omega
    have hlo_lt : fcode % 16 < 16 := Nat.mod_lt fcode (by decide)
    have hkey : decodeDenseFam fcode = decodeDenseFam (16 * (fcode / 16) + fcode % 16) := by
      rw [Nat.div_add_mod]
    rw [hkey] at hall ⊢
    simp only [hhi_eq, hlo_eq]
    have hfc : 16 * (fcode / 16) + fcode % 16 < 156 := by rw [Nat.div_add_mod]; exact hlt
    generalize fcode / 16 = h at hall hhi_lt hfc ⊢
    match h with
    | 0 => exact grpK_0_spec dgc dps pr s1 (fcode % 16) i mult hlo_lt (by omega) allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
    | 1 => exact grpK_1_spec dgc dps pr s1 (fcode % 16) i mult hlo_lt (by omega) allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
    | 2 => exact grpK_2_spec dgc dps pr s1 (fcode % 16) i mult hlo_lt (by omega) allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
    | 3 => exact grpK_3_spec dgc dps pr s1 (fcode % 16) i mult hlo_lt (by omega) allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
    | 4 => exact grpK_4_spec dgc dps pr s1 (fcode % 16) i mult hlo_lt (by omega) allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
    | 5 => exact grpK_5_spec dgc dps pr s1 (fcode % 16) i mult hlo_lt (by omega) allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
    | 6 => exact grpK_6_spec dgc dps pr s1 (fcode % 16) i mult hlo_lt (by omega) allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
    | 7 => exact grpK_7_spec dgc dps pr s1 (fcode % 16) i mult hlo_lt (by omega) allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
    | 8 => exact grpK_8_spec dgc dps pr s1 (fcode % 16) i mult hlo_lt (by omega) allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
    | 9 => exact grpK_9_spec dgc dps pr s1 (fcode % 16) i mult hlo_lt (by omega) allRows rest cont ret hs1 hnone hcont aP aN tP tN gp gn t hall htP htN hmP hmN
    | n + 10 => omega

private theorem runDenseRowsK_spec (dgc : DenseGraphCache) (dps : DenseDynState)
    (infeas : Bool) (pr : Prec) (allRows : List Nat) (s1 : Nat)
    (hs1 : s1 = selP (prToNat pr) 1000 10000 100000 1000000 10000000) :
    ∀ (rows : List Nat),
      RowContOk dgc dps (prToNat pr) allRows rows
        (runDenseRowsK dgc dps infeas (prToNat pr) allRows pr s1 rows)
        (fun res => match res with
          | none => false
          | some _ => checkDenseLeafSpec dgc dps infeas (prToNat pr) allRows) := by
  intro rows
  induction rows with
  | nil =>
    intro aP aN tP tN gp gn t hall htP htN hmP hmN
    show finish64 dgc dps infeas (prToNat pr) allRows pr aP aN tP tN gp gn = _
    dsimp only [runDenseRows] at hall ⊢
    exact finish64_eq dgc dps infeas pr allRows t aP aN tP tN gp gn hall htP htN hmP hmN
  | cons word rest ih =>
    intro aP aN tP tN gp gn t hall htP htN hmP hmN
    show stepRowK dgc dps pr s1 word aP aN tP tN gp gn (runDenseRowsK dgc dps infeas (prToNat pr) allRows pr s1 rest) = _
    exact stepRowK_spec dgc dps pr s1 word allRows rest _ _ hs1 rfl ih aP aN tP tN gp gn t hall htP htN hmP hmN

private theorem checkDenseLeafK_pr_eq (dgc : DenseGraphCache) (dps : DenseDynState)
    (infeas : Bool) (pr : Prec) (s1 : Nat) (rows : List Nat)
    (hs1 : s1 = selP (prToNat pr) 1000 10000 100000 1000000 10000000) :
    runDenseRowsK dgc dps infeas (prToNat pr) rows pr s1 rows 0 0 0 0 0 0 =
    checkDenseLeafSpec dgc dps infeas (prToNat pr) rows := by
  have h := runDenseRowsK_spec dgc dps infeas pr rows s1 hs1 rows 0 0 0 0 0 0 .e rfl rfl rfl
    (fun _ => slotMatch_zero) (fun _ => slotMatch_zero)
  rw [h]
  cases hrun : runDenseRows dgc dps (prToNat pr) rows .e 0 0 with
  | some _ => rfl
  | none =>
    unfold checkDenseLeafSpec
    have hpr_ok : (Nat.blt (prToNat pr) 3 || Nat.blt 7 (prToNat pr)) = false := by cases pr <;> rfl
    rw [hpr_ok, hrun]; rfl

public theorem checkDenseLeaf_eq_spec (dgc : DenseGraphCache) (dps : DenseDynState)
    (infeas : Bool) (p : Nat) (rows : List Nat) :
    checkDenseLeaf dgc dps infeas p rows = checkDenseLeafSpec dgc dps infeas p rows := by
  unfold checkDenseLeaf checkDenseLeafK
  match p with
  | 3 => exact checkDenseLeafK_pr_eq dgc dps infeas .p3 1000 rows rfl
  | 4 => exact checkDenseLeafK_pr_eq dgc dps infeas .p4 10000 rows rfl
  | 5 => exact checkDenseLeafK_pr_eq dgc dps infeas .p5 100000 rows rfl
  | 6 => exact checkDenseLeafK_pr_eq dgc dps infeas .p6 1000000 rows rfl
  | 7 => exact checkDenseLeafK_pr_eq dgc dps infeas .p7 10000000 rows rfl
  | 0 | 1 | 2 => rfl
  | n + 8 =>
    have hgt : Nat.blt 7 (n + 8) = true := by rw [Nat.blt_eq]; omega
    have hne : ∀ k ≤ 7, Nat.beq (n + 8) k = false := fun k hk => by
      cases h : Nat.beq (n + 8) k
      · rfl
      · have := Nat.beq_eq.mp h; omega
    rw [hne 3 (by decide), hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide)]
    unfold checkDenseLeafSpec; rw [hgt, Bool.or_true]; rfl

/-! ## §5 `RowCmd` Fast Dispatch Soundness -/

private theorem packRowCmd_eq_of_lt {fc i m : Nat} (hi : i < 128) :
    packRowCmd fc i m = Nat.lor fc (Nat.lor (Nat.shiftLeft i 8) (Nat.shiftLeft m 15)) := by
  unfold packRowCmd
  have hlt : Nat.blt i 128 = true := by rw [Nat.blt_eq]; exact hi
  rw [hlt]

private theorem packRowCmd_eq_of_ge {fc i m : Nat} (hi : ¬ i < 128) :
    packRowCmd fc i m = 156 := by
  unfold packRowCmd
  have hlt : Nat.blt i 128 = false := by
    cases h : Nat.blt i 128
    · rfl
    · exact absurd (Nat.blt_eq.mp h) hi
  rw [hlt]

private theorem nat_lor_def (a b : Nat) : Nat.lor a b = a ||| b := rfl

private theorem packRowCmd_fcode (fc i m : Nat) (hfc : fc < 256) (hi : i < 128) :
    Nat.land (packRowCmd fc i m) 255 = fc := by
  rw [packRowCmd_eq_of_lt hi, nat_land_def, nat_lor_def, nat_lor_def, nat_shl_def, nat_shl_def]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 8
  · have h255 : Nat.testBit 255 k = true := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h8 : decide (8 ≤ k) = false := by simp; omega
    have h15 : decide (15 ≤ k) = false := by simp; omega
    simp [h255, h8, h15]
  · have h255 : Nat.testBit 255 k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (show 8 ≤ k by omega)))
    have hfc_b : Nat.testBit fc k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show fc < 2 ^ 8 from hfc) (Nat.pow_le_pow_right (by decide) (show 8 ≤ k by omega)))
    simp [h255, hfc_b]

private theorem packRowCmd_i (fc i m : Nat) (hfc : fc < 256) (hi : i < 128) :
    Nat.land (Nat.shiftRight (packRowCmd fc i m) 8) 127 = i := by
  rw [packRowCmd_eq_of_lt hi, nat_land_def, nat_shr_def, nat_lor_def, nat_lor_def, nat_shl_def, nat_shl_def]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < 7
  · have h127 : Nat.testBit 127 k = true := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hfc_b : Nat.testBit fc (8 + k) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show fc < 2 ^ 8 from hfc) (Nat.pow_le_pow_right (by decide) (show 8 ≤ 8 + k by omega)))
    have h8 : decide (8 ≤ 8 + k) = true := by simp
    have h15 : decide (15 ≤ 8 + k) = false := by simp; omega
    simp [h127, hfc_b, h8, h15]
  · have h127 : Nat.testBit 127 k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 127 < 2 ^ 7) (Nat.pow_le_pow_right (by decide) (show 7 ≤ k by omega)))
    have hi_b : Nat.testBit i k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show i < 2 ^ 7 from hi) (Nat.pow_le_pow_right (by decide) (show 7 ≤ k by omega)))
    simp [h127, hi_b]

private theorem packRowCmd_mult (fc i m : Nat) (hfc : fc < 256) (hi : i < 128) :
    Nat.shiftRight (packRowCmd fc i m) 15 = m := by
  rw [packRowCmd_eq_of_lt hi, nat_shr_def, nat_lor_def, nat_lor_def, nat_shl_def, nat_shl_def]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hfc_b : Nat.testBit fc (15 + k) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show fc < 2 ^ 8 from hfc) (Nat.pow_le_pow_right (by decide) (show 8 ≤ 15 + k by omega)))
  have hi_b : Nat.testBit i (15 + k - 8) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show i < 2 ^ 7 from hi) (Nat.pow_le_pow_right (by decide) (show 7 ≤ 15 + k - 8 by omega)))
  have h8 : decide (8 ≤ 15 + k) = true := by simp; omega
  have h15 : decide (15 ≤ 15 + k) = true := by simp
  simp [hfc_b, hi_b, h8, h15]

private theorem dimsOkK_spec {dgc : DenseGraphCache} (h : dimsOkK dgc = true) :
    dgc.nE ≤ 128 ∧ dgc.nF ≤ 128 ∧ dgc.nD ≤ 128 ∧ dgc.nD3 ≤ 128 ∧
    dgc.nD4 ≤ 128 ∧ dgc.nD5 ≤ 128 ∧ dgc.nD6 ≤ 128 := by
  unfold dimsOkK at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  omega

private theorem ble_succ_false_of_ge {i n : Nat} (hn : n ≤ 128) (hge : ¬ i < 128) :
    Nat.ble (Nat.succ i) n = false := by
  cases h : Nat.ble (Nat.succ i) n
  · rfl
  · have := Nat.ble_eq.mp h; omega

private theorem stepRowK_156 (dgc : DenseGraphCache) (dps : DenseDynState)
    (pr : Prec) (s1 aP aN tP tN gp gn : Nat)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    stepRowK dgc dps pr s1 156 aP aN tP tN gp gn cont = false := rfl

private theorem stepRowCmdK_eq (dgc : DenseGraphCache) (dps : DenseDynState)
    (pr : Prec) (s1 : Nat) (hdims : dimsOkK dgc = true) (cmd : RowCmd)
    (aP aN tP tN gp gn : Nat) (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    (match cmd with
      | .r0 i m => rowK_0 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r13 i m => rowK_13 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r36 i m => rowK_36 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r22 i m => rowK_22 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r20 i m => rowK_20 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r5 i m => rowK_5 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r18 i m => rowK_18 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r6 i m => rowK_6 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r25 i m => rowK_25 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r9 i m => rowK_9 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r7 i m => rowK_7 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r10 i m => rowK_10 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r2 i m => rowK_2 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r19 i m => rowK_19 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r3 i m => rowK_3 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r12 i m => rowK_12 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r46 i m => rowK_46 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r38 i m => rowK_38 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r148 i m => rowK_148 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r145 i m => rowK_145 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r74 i m => rowK_74 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r17 i m => rowK_17 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r45 i m => rowK_45 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .r147 i m => rowK_147 dgc dps pr s1 i m aP aN tP tN gp gn cont
      | .other w => stepRowK dgc dps pr s1 w aP aN tP tN gp gn cont) =
    stepRowK dgc dps pr s1 cmd.toWord aP aN tP tN gp gn cont := by
  have hd := dimsOkK_spec hdims
  have step_lt : ∀ fc i m, fc ≤ 155 → i < 128 →
      stepRowK dgc dps pr s1 (packRowCmd fc i m) aP aN tP tN gp gn cont =
      (let hi := Nat.shiftRight fc 4
       let lo := Nat.land fc 15
       Bool.casesOn (Nat.beq (Nat.land hi 8) 0)
         (Bool.casesOn (Nat.beq (Nat.land hi 4) 0) rowK_fail
           (Bool.casesOn (Nat.beq (Nat.land hi 2) 0) rowK_fail
             (Bool.casesOn (Nat.beq (Nat.land hi 1) 0) (grpK_9 dgc dps pr s1 lo i m) (grpK_8 dgc dps pr s1 lo i m))))
         (Bool.casesOn (Nat.beq (Nat.land hi 4) 0)
           (Bool.casesOn (Nat.beq (Nat.land hi 2) 0)
             (Bool.casesOn (Nat.beq (Nat.land hi 1) 0) (grpK_7 dgc dps pr s1 lo i m) (grpK_6 dgc dps pr s1 lo i m))
             (Bool.casesOn (Nat.beq (Nat.land hi 1) 0) (grpK_5 dgc dps pr s1 lo i m) (grpK_4 dgc dps pr s1 lo i m)))
           (Bool.casesOn (Nat.beq (Nat.land hi 2) 0)
             (Bool.casesOn (Nat.beq (Nat.land hi 1) 0) (grpK_3 dgc dps pr s1 lo i m) (grpK_2 dgc dps pr s1 lo i m))
             (Bool.casesOn (Nat.beq (Nat.land hi 1) 0) (grpK_1 dgc dps pr s1 lo i m) (grpK_0 dgc dps pr s1 lo i m))))
         aP aN tP tN gp gn cont) := by
    intro fc i m hle hi
    have hfc : fc < 256 := by omega
    unfold stepRowK
    rw [packRowCmd_fcode fc i m hfc hi, packRowCmd_i fc i m hfc hi, packRowCmd_mult fc i m hfc hi]
    have hble : Nat.ble fc 155 = true := by rw [Nat.ble_eq]; exact hle
    simp only [hble]
  cases cmd with
  | r0 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 0 i m (by decide) hi]; rfl
              · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_0; rw [ble_succ_false_of_ge hd.2.2.1 hi]
  | r13 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 13 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_13; rw [ble_succ_false_of_ge hd.2.2.2.1 hi]
  | r36 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 36 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_36; rw [ble_succ_false_of_ge hd.2.1 hi]
  | r22 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 22 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_22; rw [ble_succ_false_of_ge hd.1 hi]
  | r20 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 20 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_20; rw [ble_succ_false_of_ge hd.1 hi]
  | r5 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 5 i m (by decide) hi]; rfl
              · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_5; rw [ble_succ_false_of_ge hd.2.2.2.1 hi]
  | r18 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 18 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_18; rw [ble_succ_false_of_ge hd.1 hi]
  | r6 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 6 i m (by decide) hi]; rfl
              · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_6; rw [ble_succ_false_of_ge hd.2.2.2.1 hi]
  | r25 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 25 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_25; rw [ble_succ_false_of_ge hd.2.1 hi]
  | r9 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 9 i m (by decide) hi]; rfl
              · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_9; rw [ble_succ_false_of_ge hd.2.2.2.1 hi]
  | r7 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 7 i m (by decide) hi]; rfl
              · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_7; rw [ble_succ_false_of_ge hd.2.2.2.1 hi]
  | r10 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 10 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_10; rw [ble_succ_false_of_ge hd.2.2.2.1 hi]
  | r2 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 2 i m (by decide) hi]; rfl
              · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_2; rw [ble_succ_false_of_ge hd.1 hi]
  | r19 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 19 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_19; rw [ble_succ_false_of_ge hd.1 hi]
  | r3 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 3 i m (by decide) hi]; rfl
              · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_3; rw [ble_succ_false_of_ge hd.1 hi]
  | r12 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 12 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_12; rw [ble_succ_false_of_ge hd.2.2.2.1 hi]
  | r46 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 46 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_46; rw [ble_succ_false_of_ge hd.2.2.2.1 hi]
  | r38 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 38 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_38; rw [ble_succ_false_of_ge hd.2.1 hi]
  | r148 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 148 i m (by decide) hi]; rfl
                · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_148; rw [ble_succ_false_of_ge hd.2.2.2.1 hi]
  | r145 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 145 i m (by decide) hi]; rfl
                · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_145; rw [ble_succ_false_of_ge hd.2.2.2.1 hi]
  | r74 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 74 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_74; rw [ble_succ_false_of_ge hd.2.2.2.1 hi]
  | r17 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 17 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_17; rw [ble_succ_false_of_ge hd.2.2.2.2.1 hi]
  | r45 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 45 i m (by decide) hi]; rfl
               · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_45; rw [ble_succ_false_of_ge hd.2.2.2.1 hi]
  | r147 i m => dsimp only; by_cases hi : i < 128; · rw [RowCmd.toWord, step_lt 147 i m (by decide) hi]; rfl
                · rw [RowCmd.toWord, packRowCmd_eq_of_ge hi, stepRowK_156]; unfold rowK_147; rw [ble_succ_false_of_ge hd.2.2.2.1 hi]
  | other w => rfl

private theorem runDenseRowsCmdK_eq (dgc : DenseGraphCache) (dps : DenseDynState)
    (infeas : Bool) (p : Nat) (allCmds : List RowCmd) (pr : Prec) (s1 : Nat)
    (hdims : dimsOkK dgc = true) :
    ∀ (cmds : List RowCmd) (aP aN tP tN gp gn : Nat),
      runDenseRowsCmdK dgc dps infeas p allCmds pr s1 cmds aP aN tP tN gp gn =
      runDenseRowsK dgc dps infeas p (allCmds.map RowCmd.toWord) pr s1 (cmds.map RowCmd.toWord) aP aN tP tN gp gn := by
  intro cmds
  induction cmds with
  | nil => intro aP aN tP tN gp gn; rfl
  | cons cmd rest ih =>
    intro aP aN tP tN gp gn
    have hcont : runDenseRowsCmdK dgc dps infeas p allCmds pr s1 rest =
        runDenseRowsK dgc dps infeas p (allCmds.map RowCmd.toWord) pr s1 (rest.map RowCmd.toWord) := by
      funext a1 a2 a3 a4 a5 a6; exact ih a1 a2 a3 a4 a5 a6
    show _ = stepRowK dgc dps pr s1 cmd.toWord aP aN tP tN gp gn
      (runDenseRowsK dgc dps infeas p (allCmds.map RowCmd.toWord) pr s1 (rest.map RowCmd.toWord))
    rw [← hcont]
    exact stepRowCmdK_eq dgc dps pr s1 hdims cmd aP aN tP tN gp gn _

public theorem checkDenseLeafCmdK_sound (dgc : DenseGraphCache) (dps : DenseDynState)
    (infeas : Bool) (p : Nat) (cmds : List RowCmd)
    (h : checkDenseLeafCmdK dgc dps infeas p cmds = true) :
    checkDenseLeaf dgc dps infeas p (cmds.map RowCmd.toWord) = true := by
  unfold checkDenseLeafCmdK at h
  cases hd : dimsOkK dgc
  · rw [hd] at h; cases h
  · rw [hd] at h
    unfold checkDenseLeaf checkDenseLeafK
    cases h3 : Nat.beq p 3
    · rw [h3] at h
      cases h4 : Nat.beq p 4
      · rw [h4] at h
        cases h5 : Nat.beq p 5
        · rw [h5] at h
          cases h6 : Nat.beq p 6
          · rw [h6] at h
            cases h7 : Nat.beq p 7
            · rw [h7] at h; cases h
            · rw [h7] at h; rw [← runDenseRowsCmdK_eq dgc dps infeas p cmds .p7 10000000 hd cmds]; exact h
          · rw [h6] at h; rw [← runDenseRowsCmdK_eq dgc dps infeas p cmds .p6 1000000 hd cmds]; exact h
        · rw [h5] at h; rw [← runDenseRowsCmdK_eq dgc dps infeas p cmds .p5 100000 hd cmds]; exact h
      · rw [h4] at h; rw [← runDenseRowsCmdK_eq dgc dps infeas p cmds .p4 10000 hd cmds]; exact h
    · rw [h3] at h; rw [← runDenseRowsCmdK_eq dgc dps infeas p cmds .p3 1000 hd cmds]; exact h

public theorem checkDenseTreeAuxC_sound :
    ∀ (cert : DenseTreeCertC) (fs : DenseFaceState) (dgc : DenseGraphCache) (dps : DenseDynState),
      checkDenseTreeAuxC fs dgc dps cert = true →
      checkDenseTreeAux fs dgc dps cert.toDenseTreeCert = true
  | .leaf infeas p rows, _, dgc, dps, h =>
      checkDenseLeafCmdK_sound dgc dps infeas p rows h
  | .quad v0 v1 v2 v3 k0 k1 k2 k3 k4, fs, dgc, dps, h => by
      simp only [checkDenseTreeAuxC, DenseTreeCertC.toDenseTreeCert, checkDenseTreeAux, Bool.and_eq_true] at h ⊢
      obtain ⟨⟨⟨⟨⟨⟨hd, hn⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
      refine ⟨⟨⟨⟨⟨⟨hd, hn⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · cases hc : buildDenseCache (fs.stepQuad v0 v1 v2 v3 0) with
        | none => rw [hc] at h0; cases h0
        | some d => rw [hc] at h0; exact checkDenseTreeAuxC_sound k0 _ d _ h0
      · cases hc : buildDenseCache (fs.stepQuad v0 v1 v2 v3 1) with
        | none => rw [hc] at h1; cases h1
        | some d => rw [hc] at h1; exact checkDenseTreeAuxC_sound k1 _ d _ h1
      · cases hc : buildDenseCache (fs.stepQuad v0 v1 v2 v3 2) with
        | none => rw [hc] at h2; cases h2
        | some d => rw [hc] at h2; exact checkDenseTreeAuxC_sound k2 _ d _ h2
      · cases hc : buildDenseCache (fs.stepQuad v0 v1 v2 v3 3) with
        | none => rw [hc] at h3; cases h3
        | some d => rw [hc] at h3; exact checkDenseTreeAuxC_sound k3 _ d _ h3
      · cases hc : buildDenseCache (fs.stepQuad v0 v1 v2 v3 4) with
        | none => rw [hc] at h4; cases h4
        | some d => rw [hc] at h4; exact checkDenseTreeAuxC_sound k4 _ d _ h4
  | .pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10, fs, dgc, dps, h => by
      simp only [checkDenseTreeAuxC, DenseTreeCertC.toDenseTreeCert, checkDenseTreeAux, Bool.and_eq_true] at h ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hn⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hn⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · cases hc : buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 0) with | none => rw [hc] at h0; cases h0 | some d => rw [hc] at h0; exact checkDenseTreeAuxC_sound k0 _ d _ h0
      · cases hc : buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 1) with | none => rw [hc] at h1; cases h1 | some d => rw [hc] at h1; exact checkDenseTreeAuxC_sound k1 _ d _ h1
      · cases hc : buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 2) with | none => rw [hc] at h2; cases h2 | some d => rw [hc] at h2; exact checkDenseTreeAuxC_sound k2 _ d _ h2
      · cases hc : buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 3) with | none => rw [hc] at h3; cases h3 | some d => rw [hc] at h3; exact checkDenseTreeAuxC_sound k3 _ d _ h3
      · cases hc : buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 4) with | none => rw [hc] at h4; cases h4 | some d => rw [hc] at h4; exact checkDenseTreeAuxC_sound k4 _ d _ h4
      · cases hc : buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 5) with | none => rw [hc] at h5; cases h5 | some d => rw [hc] at h5; exact checkDenseTreeAuxC_sound k5 _ d _ h5
      · cases hc : buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 6) with | none => rw [hc] at h6; cases h6 | some d => rw [hc] at h6; exact checkDenseTreeAuxC_sound k6 _ d _ h6
      · cases hc : buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 7) with | none => rw [hc] at h7; cases h7 | some d => rw [hc] at h7; exact checkDenseTreeAuxC_sound k7 _ d _ h7
      · cases hc : buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 8) with | none => rw [hc] at h8; cases h8 | some d => rw [hc] at h8; exact checkDenseTreeAuxC_sound k8 _ d _ h8
      · cases hc : buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 9) with | none => rw [hc] at h9; cases h9 | some d => rw [hc] at h9; exact checkDenseTreeAuxC_sound k9 _ d _ h9
      · cases hc : buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 10) with | none => rw [hc] at h10; cases h10 | some d => rw [hc] at h10; exact checkDenseTreeAuxC_sound k10 _ d _ h10
  | .tri v0 v1 v2 k0 k1, fs, dgc, dps, h => by
      simp only [checkDenseTreeAuxC, DenseTreeCertC.toDenseTreeCert, checkDenseTreeAux] at h ⊢
      cases hf : findTriFace dgc v0 v1 v2 with
      | none => rw [hf] at h; cases h
      | some fi =>
        cases h01 : findEdgeIdx dgc v0 v1 with
        | none => rw [hf, h01] at h; cases h
        | some e01 =>
          cases h12 : findEdgeIdx dgc v1 v2 with
          | none => rw [hf, h01, h12] at h; cases h
          | some e12 =>
            cases h20 : findEdgeIdx dgc v2 v0 with
            | none => rw [hf, h01, h12, h20] at h; cases h
            | some e20 =>
              rw [hf, h01, h12, h20] at h
              simp only [Bool.and_eq_true] at h ⊢
              exact ⟨checkDenseTreeAuxC_sound k0 fs dgc _ h.1, checkDenseTreeAuxC_sound k1 fs dgc _ h.2⟩
  | .s218 v k0 k1, fs, dgc, dps, h => by
      simp only [checkDenseTreeAuxC, DenseTreeCertC.toDenseTreeCert, checkDenseTreeAux, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, checkDenseTreeAuxC_sound k0 fs dgc _ h.1.2⟩, checkDenseTreeAuxC_sound k1 fs dgc _ h.2⟩
  | .s236 v k0 k1, fs, dgc, dps, h => by
      simp only [checkDenseTreeAuxC, DenseTreeCertC.toDenseTreeCert, checkDenseTreeAux, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, checkDenseTreeAuxC_sound k0 fs dgc _ h.1.2⟩, checkDenseTreeAuxC_sound k1 fs dgc _ h.2⟩
  | .edge v0 v1 v2 k0 k1, fs, dgc, dps, h => by
      simp only [checkDenseTreeAuxC, DenseTreeCertC.toDenseTreeCert, checkDenseTreeAux] at h ⊢
      cases h01 : findEdgeIdx dgc v0 v1 with
      | none => rw [h01] at h; cases h
      | some e01 =>
        rw [h01] at h; simp only [Bool.and_eq_true] at h ⊢
        exact ⟨checkDenseTreeAuxC_sound k0 fs dgc _ h.1, checkDenseTreeAuxC_sound k1 fs dgc _ h.2⟩
  | .addBig v0 v1 v2 k0, fs, dgc, dps, h => by
      simp only [checkDenseTreeAuxC, DenseTreeCertC.toDenseTreeCert, checkDenseTreeAux] at h ⊢
      cases hf : findTriFace dgc v0 v1 v2 with
      | none => rw [hf] at h; cases h
      | some fi =>
        cases h01 : findEdgeIdx dgc v0 v1 with
        | none => rw [hf, h01] at h; cases h
        | some e01 =>
          rw [hf, h01] at h; simp only [Bool.and_eq_true] at h ⊢
          exact ⟨h.1, checkDenseTreeAuxC_sound k0 fs dgc _ h.2⟩
  | .mid vi vj k0, fs, dgc, dps, h => by
      simp only [checkDenseTreeAuxC, DenseTreeCertC.toDenseTreeCert, checkDenseTreeAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, checkDenseTreeAuxC_sound k0 fs dgc _ h.2⟩
  | .high vi k0, fs, dgc, dps, h => by
      simp only [checkDenseTreeAuxC, DenseTreeCertC.toDenseTreeCert, checkDenseTreeAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, checkDenseTreeAuxC_sound k0 fs dgc _ h.2⟩

public theorem checkDenseFaceC_sound (fs : DenseFaceState) (cert : DenseTreeCertC)
    (h : checkDenseFaceC fs cert = true) :
    checkDenseFace fs cert.toDenseTreeCert = true := by
  unfold checkDenseFaceC at h; unfold checkDenseFace
  cases hc : buildDenseCache fs with
  | none => rw [hc] at h; cases h
  | some d => rw [hc] at h; exact checkDenseTreeAuxC_sound cert fs d DenseDynState.empty h

public theorem checkDenseTreeC_sound (rootFaces : List (List Nat)) (cert : DenseTreeCertC)
    (h : checkDenseTreeC rootFaces cert = true) :
    checkDenseTree rootFaces cert.toDenseTreeCert = true :=
  checkDenseFaceC_sound (DenseFaceState.root rootFaces) cert h

public theorem checkDenseM3BatchC_mem_sound
    (xs : List (List (List Nat) × Nat × List RowCmd))
    (hchk : checkDenseM3BatchC xs = true) :
    ∀ x ∈ xs, checkDenseTree x.1 (.leaf false x.2.1 (x.2.2.map RowCmd.toWord)) = true :=
  fun x hx => checkDenseTreeC_sound x.1 (.leaf false x.2.1 x.2.2) (checkDenseM3BatchC_mem xs hchk x hx)

end Kepler.Text.LP.DenseCore.Core
