/-
Kepler.Nli.OxCompact.Masters.WingAA1Sound — Complete Soundness Bridge for `WingAA1Core`.

Proves `oxD2Wing_pos_of_aa1` (exact drop-in replacement for `FlatJet56.oxD2Wing_pos_of_flat56`!),
reusing `WingConcavSound.oxD2WingTarget` and `OxCompact.{mm1_bounds_real, mm2_bounds_real, pi_bounds_real}`.

Pure elementary real algebra (`abs_le`, `nlinarith`, `ring`, `field_simp`):
ZERO `HasDerivAt`, ZERO `MVT`, ZERO `SJet56`, ZERO `Tree8`, ZERO `FoldI`, ZERO `sorry`!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Certs.OxCompact.Masters.WingAA1Core
public import Kepler.Nli.Certs.OxCompact.Masters.WingConcavSound
public import Kepler.Nli.Engines.LpCompact.CoreSound

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact


set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

/-! ## 1. Scale Constants & Basic `Int`/`Nat` Rounding Bounds -/

private theorem aaPS56_R : (aaPS56 : ℝ) = 72057594037927936 := by norm_num [aaPS56]
private theorem aaPS56_pos_R : (0 : ℝ) < (aaPS56 : ℝ) := by norm_num [aaPS56]
private theorem aaPS56_ne_R : (aaPS56 : ℝ) ≠ 0 := ne_of_gt aaPS56_pos_R
private theorem aaPSSq56_R : (aaPSSq56 : ℝ) = (aaPS56 : ℝ) * (aaPS56 : ℝ) := by
  norm_num [aaPSSq56, aaPS56]
private theorem aaFourPSSq56_R : (aaFourPSSq56 : ℝ) = 4 * ((aaPS56 : ℝ) * (aaPS56 : ℝ)) := by
  norm_num [aaFourPSSq56, aaPS56]
private theorem aaFourPCube56_R :
    (aaFourPCube56 : ℝ) = 4 * ((aaPS56 : ℝ) * (aaPS56 : ℝ) * (aaPS56 : ℝ)) := by
  norm_num [aaFourPCube56, aaPS56]


private theorem natAdd_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem natMul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem aaIAdd_eq (a b : Int) : aaIAdd a b = a + b := rfl
private theorem aaISub_eq (a b : Int) : aaISub a b = a - b := rfl
private theorem aaIMul_eq (a b : Int) : aaIMul a b = a * b := rfl
private theorem intNeg_eq (a : Int) : Int.neg a = -a := rfl
private theorem aaINeg_eq (a : Int) : aaINeg a = -a := rfl
private theorem intOfNat_eq (n : Nat) : Int.ofNat n = (n : Int) := rfl

private theorem aaAbs_R (x : Int) : (aaAbs x : ℝ) = |(x : ℝ)| := by
  cases x with
  | ofNat m =>
      simp only [aaAbs, Int.ofNat_eq_natCast, Int.cast_natCast]
      exact (abs_of_nonneg (Nat.cast_nonneg m)).symm
  | negSucc m =>
      simp only [aaAbs, Int.cast_negSucc]
      have hm : (0 : ℝ) < ((m + 1 : Nat) : ℝ) := by positivity
      rw [abs_of_neg (neg_lt_zero.mpr hm)]
      push_cast; ring

private theorem nat_shiftRight_eq_div_pow (n k : Nat) : Nat.shiftRight n k = n / 2 ^ k := by
  simp [Nat.shiftRight_eq_div_pow]

private theorem nat_shiftLeft_56_R (n : Nat) :
    (Nat.shiftLeft n 56 : ℝ) = (n : ℝ) * (aaPS56 : ℝ) := by
  rw [show Nat.shiftLeft n 56 = n * 2 ^ 56 from Nat.shiftLeft_eq n 56]; push_cast; norm_num [aaPS56]

private theorem aaFloor56_err (n : Int) :
    |(n : ℝ) / (aaPS56 : ℝ) - (aaFloor56 n : ℝ)| ≤ 1 := by
  have hP : (0 : ℝ) < (aaPS56 : ℝ) := aaPS56_pos_R
  have h2p : 2 ^ 56 = aaPS56 := by norm_num [aaPS56]
  rw [abs_le]
  cases n with
  | ofNat m =>
      simp only [aaFloor56, Int.ofNat_eq_natCast, Int.cast_natCast]
      rw [nat_shiftRight_eq_div_pow, h2p]
      have hlo : m / aaPS56 * aaPS56 ≤ m := Nat.div_mul_le_self m aaPS56
      have hhi : m < (m / aaPS56 + 1) * aaPS56 := by
        have := Nat.lt_div_mul_add (a := m) (b := aaPS56) (by norm_num [aaPS56])
        linarith
      have hloR : ((m / aaPS56 : Nat) : ℝ) * (aaPS56 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo
      have hhiR : (m : ℝ) ≤ (((m / aaPS56 : Nat) : ℝ) + 1) * (aaPS56 : ℝ) := by
        exact_mod_cast (le_of_lt hhi)
      constructor
      · have : ((m / aaPS56 : Nat) : ℝ) ≤ (m : ℝ) / (aaPS56 : ℝ) :=
          (le_div_iff₀ hP).mpr hloR
        linarith
      · have : (m : ℝ) / (aaPS56 : ℝ) ≤ ((m / aaPS56 : Nat) : ℝ) + 1 :=
          (div_le_iff₀ hP).mpr hhiR
        linarith
  | negSucc m =>
      simp only [aaFloor56, Int.cast_negSucc]
      rw [nat_shiftRight_eq_div_pow, h2p]
      have hlo : m / aaPS56 * aaPS56 ≤ m := Nat.div_mul_le_self m aaPS56
      have hhi : m < (m / aaPS56 + 1) * aaPS56 := by
        have := Nat.lt_div_mul_add (a := m) (b := aaPS56) (by norm_num [aaPS56])
        linarith
      have hloR : ((m / aaPS56 : Nat) : ℝ) * (aaPS56 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo
      have hhiR : (m : ℝ) + 1 ≤ (((m / aaPS56 : Nat) : ℝ) + 1) * (aaPS56 : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hhi)
      constructor
      · have : -(((m / aaPS56 : Nat) : ℝ) + 1) ≤ -((m : ℝ) + 1) / (aaPS56 : ℝ) := by
          rw [le_div_iff₀ hP]; linarith
        push_cast; linarith
      · have : -((m : ℝ) + 1) / (aaPS56 : ℝ) ≤ -((m / aaPS56 : Nat) : ℝ) := by
          rw [div_le_iff₀ hP]; linarith
        push_cast; linarith

private theorem aaFloor57_err (n : Int) :
    |(n : ℝ) / (2 * (aaPS56 : ℝ)) - (aaFloor57 n : ℝ)| ≤ 1 := by
  have hP : (0 : ℝ) < 2 * (aaPS56 : ℝ) := by linarith [aaPS56_pos_R]
  have h2p : 2 ^ 57 = 2 * aaPS56 := by norm_num [aaPS56]
  rw [abs_le]
  cases n with
  | ofNat m =>
      simp only [aaFloor57, Int.ofNat_eq_natCast, Int.cast_natCast]
      rw [nat_shiftRight_eq_div_pow, h2p]
      have hlo : m / (2 * aaPS56) * (2 * aaPS56) ≤ m := Nat.div_mul_le_self m _
      have hhi : m < (m / (2 * aaPS56) + 1) * (2 * aaPS56) := by
        have := Nat.lt_div_mul_add (a := m) (b := 2 * aaPS56) (by norm_num [aaPS56])
        linarith
      have hloR : ((m / (2 * aaPS56) : Nat) : ℝ) * (2 * (aaPS56 : ℝ)) ≤ (m : ℝ) := by
        exact_mod_cast hlo
      have hhiR : (m : ℝ) ≤ (((m / (2 * aaPS56) : Nat) : ℝ) + 1) * (2 * (aaPS56 : ℝ)) := by
        exact_mod_cast (le_of_lt hhi)
      exact ⟨by linarith [(le_div_iff₀ hP).mpr hloR], by linarith [(div_le_iff₀ hP).mpr hhiR]⟩
  | negSucc m =>
      simp only [aaFloor57, Int.cast_negSucc]
      rw [nat_shiftRight_eq_div_pow, h2p]
      have hlo : m / (2 * aaPS56) * (2 * aaPS56) ≤ m := Nat.div_mul_le_self m _
      have hhi : m < (m / (2 * aaPS56) + 1) * (2 * aaPS56) := by
        have := Nat.lt_div_mul_add (a := m) (b := 2 * aaPS56) (by norm_num [aaPS56])
        linarith
      have hloR : ((m / (2 * aaPS56) : Nat) : ℝ) * (2 * (aaPS56 : ℝ)) ≤ (m : ℝ) := by
        exact_mod_cast hlo
      have hhiR : (m : ℝ) + 1 ≤ (((m / (2 * aaPS56) : Nat) : ℝ) + 1) * (2 * (aaPS56 : ℝ)) := by
        exact_mod_cast (Nat.succ_le_of_lt hhi)
      push_cast; exact ⟨by linarith [(le_div_iff₀ hP).mpr (show -(((m / (2 * aaPS56) : Nat) : ℝ) + 1) * (2 * (aaPS56 : ℝ)) ≤ -((m : ℝ) + 1) by linarith)],
             by linarith [(div_le_iff₀ hP).mpr (show -((m : ℝ) + 1) ≤ -((m / (2 * aaPS56) : Nat) : ℝ) * (2 * (aaPS56 : ℝ)) by linarith)]⟩

private theorem aaCeilShift56_ge (n : Nat) :
    (n : ℝ) / (aaPS56 : ℝ) ≤ (aaCeilShift56 n : ℝ) := by
  have hP : (0 : ℝ) < (aaPS56 : ℝ) := aaPS56_pos_R
  unfold aaCeilShift56
  cases h : Nat.beq n 0
  · simp only
    rw [nat_shiftRight_eq_div_pow, show 2 ^ 56 = aaPS56 by norm_num [aaPS56]]
    have hhi : n < (n / aaPS56 + 1) * aaPS56 := by
      have := Nat.lt_div_mul_add (a := n) (b := aaPS56) (by norm_num [aaPS56])
      linarith
    have hhiR : (n : ℝ) ≤ ((n / aaPS56 : Nat) : ℝ) * (aaPS56 : ℝ) + (aaPS56 : ℝ) := by
      have : (n : ℝ) ≤ (((n / aaPS56 + 1) * aaPS56 : Nat) : ℝ) := by exact_mod_cast (le_of_lt hhi)
      push_cast at this; linarith
    rw [div_le_iff₀ hP]
    simp only [natAdd_eq, Nat.succ_eq_add_one, Nat.zero_add, Nat.cast_add, Nat.cast_one]
    linarith
  · have hn0 : n = 0 := Nat.eq_of_beq_eq_true h
    subst hn0; simp

private theorem aaCeilDiv_ge (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (aaCeilDiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  unfold aaCeilDiv
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have h1 := Nat.lt_div_mul_add (a := a + b - 1) (b := b) hb
    have h2 : (a + b - 1) / b * b + b = ((a + b - 1) / b + 1) * b := by ring
    omega
  change (a : ℝ) ≤ (((a + b - 1) / b : Nat) : ℝ) * (b : ℝ)
  exact_mod_cast hnat

private theorem nat_div_le_R (a b : Nat) (hb : 0 < b) :
    ((Nat.div a b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

/-! ## 2. Affine Enclosure Semantics `aaMem` -/

def aaMem (u : Fin 6 → ℝ) (X : AA6) (v : ℝ) : Prop :=
  match X with
  | .const c e => |v * (aaPS56 : ℝ) - (c : ℝ)| ≤ (e : ℝ)
  | .aff c a0 a1 a2 a3 a4 a5 e =>
      |v * (aaPS56 : ℝ) -
        ((c : ℝ) + (a0 : ℝ) * u 0 + (a1 : ℝ) * u 1 + (a2 : ℝ) * u 2 +
          (a3 : ℝ) * u 3 + (a4 : ℝ) * u 4 + (a5 : ℝ) * u 5)| ≤ (e : ℝ)


@[simp] private theorem aaMem_const_iff (u : Fin 6 → ℝ) (c : Int) (e : Nat) (v : ℝ) :
    aaMem u (.const c e) v ↔ |v * (aaPS56 : ℝ) - (c : ℝ)| ≤ (e : ℝ) := Iff.rfl

@[simp] private theorem aaMem_aff_iff (u : Fin 6 → ℝ) (c a0 a1 a2 a3 a4 a5 : Int) (e : Nat) (v : ℝ) :
    aaMem u (.aff c a0 a1 a2 a3 a4 a5 e) v ↔
      |v * (aaPS56 : ℝ) -
        ((c : ℝ) + (a0 : ℝ) * u 0 + (a1 : ℝ) * u 1 + (a2 : ℝ) * u 2 +
          (a3 : ℝ) * u 3 + (a4 : ℝ) * u 4 + (a5 : ℝ) * u 5)| ≤ (e : ℝ) := Iff.rfl

private def aaLin (u : Fin 6 → ℝ) (a0 a1 a2 a3 a4 a5 : Int) : ℝ :=
  (a0 : ℝ) * u 0 + (a1 : ℝ) * u 1 + (a2 : ℝ) * u 2 +
  (a3 : ℝ) * u 3 + (a4 : ℝ) * u 4 + (a5 : ℝ) * u 5

private def aaLinAbs (a0 a1 a2 a3 a4 a5 : Int) : Nat :=
  Nat.add (Nat.add (aaAbs a0) (aaAbs a1))
    (Nat.add (Nat.add (aaAbs a2) (aaAbs a3)) (Nat.add (aaAbs a4) (aaAbs a5)))

private theorem aaLin_abs_le {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    (a0 a1 a2 a3 a4 a5 : Int) :
    |aaLin u a0 a1 a2 a3 a4 a5| ≤ (aaLinAbs a0 a1 a2 a3 a4 a5 : ℝ) := by
  have hb : ∀ (a : Int) (i : Fin 6), |(a : ℝ) * u i| ≤ (aaAbs a : ℝ) := fun a i => by
    rw [abs_mul, aaAbs_R]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu i)
  unfold aaLin aaLinAbs
  simp only [natAdd_eq, Nat.cast_add]
  have h0 := hb a0 0; have h1 := hb a1 1; have h2 := hb a2 2
  have h3 := hb a3 3; have h4 := hb a4 4; have h5 := hb a5 5
  rw [abs_le] at h0 h1 h2 h3 h4 h5 ⊢
  constructor <;> linarith

private theorem aaMem_interval {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {c a0 a1 a2 a3 a4 a5 : Int} {e : Nat} {v : ℝ}
    (hv : aaMem u (.aff c a0 a1 a2 a3 a4 a5 e) v) :
    ((aaISub c (Int.ofNat (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5))) : Int) : ℝ) ≤ v * (aaPS56 : ℝ) ∧
    v * (aaPS56 : ℝ) ≤ ((aaIAdd c (Int.ofNat (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5))) : Int) : ℝ) := by
  have hl := aaLin_abs_le hu a0 a1 a2 a3 a4 a5
  rw [aaMem_aff_iff] at hv
  have hv' : |v * (aaPS56 : ℝ) - ((c : ℝ) + aaLin u a0 a1 a2 a3 a4 a5)| ≤ (e : ℝ) := by
    dsimp only [aaLin]; convert hv using 2; ring
  rw [abs_le] at hv' hl
  simp only [aaISub_eq, aaIAdd_eq, Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_add, Int.cast_natCast, natAdd_eq, Nat.cast_add]
  constructor <;> linarith

private theorem aaPosB_pos {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {X : AA6} {v : ℝ} (hv : aaMem u X v) (hpos : aaPosB X = true) : 0 < v := by
  have hlo : (0 : ℝ) < (aaLoInt X : ℝ) := by
    unfold aaPosB at hpos
    cases h : aaLoInt X with
    | ofNat m =>
        cases m with
        | zero => simp [h] at hpos
        | succ k => simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; positivity
    | negSucc m => simp [h] at hpos
  have hvp : (aaLoInt X : ℝ) ≤ v * (aaPS56 : ℝ) := by
    cases X with
    | const c e =>
        rw [aaMem_const_iff, abs_le] at hv
        simp only [aaLoInt, aaISub_eq, Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast]; linarith
    | aff c a0 a1 a2 a3 a4 a5 e =>
        exact (aaMem_interval hu hv).1
  have hpos' : 0 < v * (aaPS56 : ℝ) := lt_of_lt_of_le hlo hvp
  exact (mul_pos_iff_of_pos_right aaPS56_pos_R).mp hpos'

/-! ## 3. Constants & Input Box Soundness -/

private theorem aaMem_const_of_bounds {u : Fin 6 → ℝ} {c : Int} {e : Nat} {v : ℝ}
    (h1 : ((c : ℝ) - (e : ℝ)) ≤ v * (aaPS56 : ℝ))
    (h2 : v * (aaPS56 : ℝ) ≤ (c : ℝ) + (e : ℝ)) :
    aaMem u (.const c e) v := by
  rw [aaMem_const_iff, abs_le]; constructor <;> linarith

private theorem aaMem_4Mm1Pi (u : Fin 6 → ℝ) : aaMem u aa4Mm1Pi (4 * mm1 / Real.pi) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  apply aaMem_const_of_bounds
  · rw [aaPS56_R]
    have : 92854953177363685 / 72057594037927936 ≤ 4 * mm1 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
    linarith [show (92854955965992574 : ℝ) - 2788628890 = 92854953177363684 by norm_num]
  · rw [aaPS56_R]
    have : 4 * mm1 / Real.pi ≤ 92854958754621464 / 72057594037927936 := by
      rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
    linarith [show (92854955965992574 : ℝ) + 2788628890 = 92854958754621464 by norm_num]

private theorem aaMem_Gchi0 (u : Fin 6 → ℝ) : aaMem u aaGchi0 gchi0R := by
  obtain ⟨hm1a, hm1b⟩ := mm1_bounds_real
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h4a : 4 * (2024161663 / 2000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ 4 * mm1 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have h4b : 4 * mm1 / Real.pi ≤ 4 * (5060404461 / 5000000000 : ℝ) / (157079632679489661923 / 50000000000000000000) := by
    rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  have hm2pa : (127072521 / 5000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ mm2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (254145093 / 10000000000 : ℝ) / (157079632679489661923 / 50000000000000000000) := by
    rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  unfold gchi0R aaGchi0
  exact aaMem_const_of_bounds (by norm_num [aaPS56] at h4a hm2pb ⊢; linarith)
    (by norm_num [aaPS56] at h4b hm2pa ⊢; linarith)

private theorem aaMem_Gchi1 (u : Fin 6 → ℝ) : aaMem u aaGchi1 gchi1R := by
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hm2pa : (127072521 / 5000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ mm2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (254145093 / 10000000000 : ℝ) / (157079632679489661923 / 50000000000000000000) := by
    rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  unfold gchi1R aaGchi1
  exact aaMem_const_of_bounds (by norm_num [aaPS56] at hm2pa ⊢; linarith)
    (by norm_num [aaPS56] at hm2pb ⊢; linarith)

private theorem aaMem_two (u : Fin 6 → ℝ) : aaMem u aaTwo 2 := by
  apply aaMem_const_of_bounds <;> norm_num [aaTwo, aaPS56, Nat.shiftLeft_eq]
private theorem aaMem_three (u : Fin 6 → ℝ) : aaMem u aaThree 3 := by
  apply aaMem_const_of_bounds <;> norm_num [aaThree, aaPS56, Nat.shiftLeft_eq]
private theorem aaMem_four (u : Fin 6 → ℝ) : aaMem u aaFour 4 := by
  apply aaMem_const_of_bounds <;> norm_num [aaFour, aaPS56, Nat.shiftLeft_eq]
private theorem aaMem_negFour (u : Fin 6 → ℝ) : aaMem u aaNegFour (-4) := by
  apply aaMem_const_of_bounds <;> norm_num [aaNegFour, intNeg_eq, aaPS56, Nat.shiftLeft_eq]
private theorem aaMem_negHalf (u : Fin 6 → ℝ) : aaMem u aaNegHalf (-(1 / 2 : ℝ)) := by
  apply aaMem_const_of_bounds <;> norm_num [aaNegHalf, intNeg_eq, aaPS56, Nat.shiftLeft_eq]
private theorem aaMem_negOne (u : Fin 6 → ℝ) : aaMem u aaNegOne (-1) := by
  have h : aaNegOne = .const (-(72057594037927936 : Int)) 0 := rfl
  rw [h]; apply aaMem_const_of_bounds <;> norm_num [aaPS56]

private theorem aaPackQR_spec (q : QR) :
    ∃ (c : Int) (e : Nat), aaPackQR q = .const c e ∧ |(qrVal q : ℝ) * (aaPS56 : ℝ) - (c : ℝ)| ≤ (e : ℝ) := by
  have haux : ∀ (num den : Nat), 0 < den →
      |((num : ℝ) / (den : ℝ)) - ((Nat.div num den : Nat) : ℝ)| ≤
        ((Bool.casesOn (Nat.beq (Nat.mod num den) 0) 1 0 : Nat) : ℝ) := by
    intro num den hd
    have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
    have hdm : num / den * den + num % den = num := Nat.div_add_mod' num den
    have hmlt : num % den < den := Nat.mod_lt num hd
    change |((num : ℝ) / (den : ℝ)) - ((num / den : Nat) : ℝ)| ≤
      ((Bool.casesOn (Nat.beq (num % den) 0) 1 0 : Nat) : ℝ)
    rw [abs_le]
    cases hrem : Nat.beq (num % den) 0
    · simp only [Nat.cast_one]
      have h1 : ((num / den : Nat) : ℝ) * (den : ℝ) ≤ (num : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self num den
      have h2 : (num : ℝ) ≤ (((num / den : Nat) : ℝ) + 1) * (den : ℝ) := by
        have hnat : num ≤ (num / den + 1) * den := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact_mod_cast hnat
      exact ⟨by linarith [(le_div_iff₀ hdR).mpr h1], by linarith [(div_le_iff₀ hdR).mpr h2]⟩
    · have hm0 : num % den = 0 := Nat.eq_of_beq_eq_true hrem
      have hEqN : num = num / den * den := by omega
      have hEq : (num : ℝ) = ((num / den : Nat) : ℝ) * (den : ℝ) := by exact_mod_cast hEqN
      rw [hEq, mul_div_cancel_right₀ _ (ne_of_gt hdR)]; simp
  have hpos_br : ∀ (num den : Nat), 0 < den →
      ∃ (c : Int) (e : Nat),
        AA6.const (Int.ofNat (Nat.div num den)) (Bool.casesOn (Nat.beq (Nat.mod num den) Nat.zero) 1 0) = .const c e ∧
        |(num : ℝ) / (den : ℝ) - (c : ℝ)| ≤ (e : ℝ) := fun num den hd =>
    ⟨Int.ofNat (Nat.div num den), Bool.casesOn (Nat.beq (Nat.mod num den) Nat.zero) 1 0, rfl, haux num den hd⟩
  have hneg_br : ∀ (num den : Nat), 0 < den →
      ∃ (c : Int) (e : Nat),
        AA6.const (Int.negOfNat (Nat.div num den)) (Bool.casesOn (Nat.beq (Nat.mod num den) Nat.zero) 1 0) = .const c e ∧
        |-((num : ℝ) / (den : ℝ)) - (c : ℝ)| ≤ (e : ℝ) := fun num den hd => by
    refine ⟨Int.negOfNat (Nat.div num den), Bool.casesOn (Nat.beq (Nat.mod num den) Nat.zero) 1 0, rfl, ?_⟩
    have hcast : ∀ q0 : Nat, ((Int.negOfNat q0 : Int) : ℝ) = -((q0 : Nat) : ℝ) := by
      intro q0; cases q0 with
      | zero => simp [Int.negOfNat]
      | succ k => simp [Int.negOfNat, Int.cast_negSucc]
    rw [hcast, show -((num : ℝ) / (den : ℝ)) - -((Nat.div num den : Nat) : ℝ) =
      -((num : ℝ) / (den : ℝ) - ((Nat.div num den : Nat) : ℝ)) by ring, abs_neg]
    exact haux num den hd
  rcases q with ⟨n, d⟩
  have hden_pos : 0 < Nat.add d Nat.zero.succ := Nat.succ_pos d
  have hden_R : ((Nat.add d Nat.zero.succ : Nat) : ℝ) = (d : ℝ) + 1 := by
    change ((d + 1 : Nat) : ℝ) = _; push_cast; rfl
  rw [qrVal_eq_div, ← hden_R]
  cases n with
  | ofNat m =>
      have hval : (({ n := Int.ofNat m, d := d } : QR).n : ℝ) / ((Nat.add d Nat.zero.succ : Nat) : ℝ) * (aaPS56 : ℝ) =
          ((Nat.mul m aaPS56 : Nat) : ℝ) / ((Nat.add d Nat.zero.succ : Nat) : ℝ) := by
        change (m : ℝ) / ((Nat.add d Nat.zero.succ : Nat) : ℝ) * (aaPS56 : ℝ) = _
        rw [natMul_eq, Nat.cast_mul]; ring
      rw [show aaPackQR { n := Int.ofNat m, d := d } = aaPackNatPos m (Nat.add d Nat.zero.succ) from rfl,
          aaPackNatPos.eq_1, hval]
      exact hpos_br (Nat.mul m aaPS56) (Nat.add d Nat.zero.succ) hden_pos
  | negSucc m =>
      have hval : (({ n := Int.negSucc m, d := d } : QR).n : ℝ) / ((Nat.add d Nat.zero.succ : Nat) : ℝ) * (aaPS56 : ℝ) =
          -(((Nat.mul (Nat.succ m) aaPS56 : Nat) : ℝ) / ((Nat.add d Nat.zero.succ : Nat) : ℝ)) := by
        dsimp only; rw [Int.cast_negSucc, natMul_eq, Nat.cast_mul, Nat.cast_succ]; ring
      rw [show aaPackQR { n := Int.negSucc m, d := d } = aaPackNatNeg (Nat.succ m) (Nat.add d Nat.zero.succ) from rfl,
          aaPackNatNeg.eq_1, hval]
      exact hneg_br (Nat.mul (Nat.succ m) aaPS56) (Nat.add d Nat.zero.succ) hden_pos

private theorem aaMem_packQR (u : Fin 6 → ℝ) (q : QR) : aaMem u (aaPackQR q) (qrVal q : ℝ) := by
  obtain ⟨c, e, hEq, hB⟩ := aaPackQR_spec q
  rw [hEq]; exact hB

private theorem aaPackQRUp_ge (q : QR) : (qrVal q : ℝ) * (aaPS56 : ℝ) ≤ (aaPackQRUp q : ℝ) := by
  unfold aaPackQRUp
  set den : Nat := Nat.add q.d (Nat.succ Nat.zero)
  have hden_pos : 0 < den := by dsimp [den]; simp [natAdd_eq]
  have hden_R : (den : ℝ) = (q.d : ℝ) + 1 := by dsimp [den]; simp [natAdd_eq]
  rw [qrVal_eq_div, ← hden_R]
  cases hn : q.n with
  | ofNat n =>
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      rw [show (n : ℝ) / (den : ℝ) * (aaPS56 : ℝ) = (Nat.shiftLeft n 56 : ℝ) / (den : ℝ) by
            rw [nat_shiftLeft_56_R]; ring]
      exact aaCeilDiv_ge (Nat.shiftLeft n 56) den hden_pos
  | negSucc n =>
      simp only [Int.cast_negSucc, Nat.cast_zero]
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg den))
        (le_of_lt aaPS56_pos_R)

private theorem qrMid_val_R (lo hi : QR) : (qrVal (qrMid lo hi) : ℝ) = ((qrVal lo : ℝ) + (qrVal hi : ℝ)) / 2 := by
  have h : (qrToQ (qrMid lo hi) : ℝ) = ((qrToQ lo : ℝ) + (qrToQ hi : ℝ)) / 2 := by
    have hq := qrMid_toQ lo hi; exact_mod_cast hq
  exact h

private theorem qrRad_val_R (lo hi : QR) : (qrVal (qrRad lo hi) : ℝ) = ((qrVal hi : ℝ) - (qrVal lo : ℝ)) / 2 := by
  have h : (qrToQ (qrRad lo hi) : ℝ) = ((qrToQ hi : ℝ) - (qrToQ lo : ℝ)) / 2 := by
    have hq := qrRad_toQ lo hi; exact_mod_cast hq
  exact h

private noncomputable def boxU (b : CBox6) (x : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  let m := ((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2
  let r := ((qrVal (b.hi i) : ℝ) - (qrVal (b.lo i) : ℝ)) / 2
  let w := (aaPackQRUp (qrRad (b.lo i) (b.hi i)) : ℝ) / (aaPS56 : ℝ)
  if w = 0 then 0 else (x i - m) / w

private theorem boxU_spec {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x) (i : Fin 6) :
    |boxU b x i| ≤ 1 ∧
    x i = ((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2 +
          ((aaPackQRUp (qrRad (b.lo i) (b.hi i)) : ℝ) / (aaPS56 : ℝ)) * boxU b x i := by
  have hxi := hx i
  change (qrVal (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrVal (b.hi i) : ℝ) at hxi
  set m := ((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2
  set r := ((qrVal (b.hi i) : ℝ) - (qrVal (b.lo i) : ℝ)) / 2
  set w := (aaPackQRUp (qrRad (b.lo i) (b.hi i)) : ℝ) / (aaPS56 : ℝ)
  have hr_le_w : r ≤ w := by
    have hge := aaPackQRUp_ge (qrRad (b.lo i) (b.hi i))
    rw [qrRad_val_R] at hge
    exact (le_div_iff₀ aaPS56_pos_R).mpr hge
  have hxm : |x i - m| ≤ r := by rw [abs_le]; dsimp only [m, r]; constructor <;> linarith
  have hw0 : 0 ≤ w := le_trans (by dsimp [r]; linarith [hxi.1, hxi.2]) hr_le_w
  unfold boxU; dsimp only
  change |(if w = 0 then 0 else (x i - m) / w)| ≤ 1 ∧ x i = m + w * (if w = 0 then 0 else (x i - m) / w)
  by_cases hwz : w = 0
  · simp only [hwz, ↓reduceIte, abs_zero, zero_le_one, zero_mul, add_zero, true_and]
    rw [hwz] at hr_le_w; linarith [abs_nonpos_iff.mp (le_trans hxm hr_le_w)]
  · have hwp : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hwz)
    simp only [hwz, ↓reduceIte]
    exact ⟨by rw [abs_div, abs_of_pos hwp, div_le_one hwp]; exact le_trans hxm hr_le_w,
           by field_simp [hwz]; ring⟩

private theorem aaMem_var {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x) (i : Fin 6) :
    aaMem (boxU b x) (aaVar i.val (b.lo i) (b.hi i)) (x i) := by
  obtain ⟨c, e, hEq, hce⟩ := aaPackQR_spec (qrMid (b.lo i) (b.hi i))
  rw [qrMid_val_R] at hce
  have hu := (boxU_spec hx i).2
  set w := (aaPackQRUp (qrRad (b.lo i) (b.hi i)) : ℝ)
  have hw_eq : w / (aaPS56 : ℝ) * boxU b x i * (aaPS56 : ℝ) = w * boxU b x i := by
    have hne := aaPS56_ne_R; rw [show w / (aaPS56 : ℝ) * boxU b x i * (aaPS56 : ℝ) = (w * boxU b x i) * ((aaPS56 : ℝ) / (aaPS56 : ℝ)) by ring, div_self hne, mul_one]
  have hsub : x i * (aaPS56 : ℝ) - (((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2 * (aaPS56 : ℝ) + w * boxU b x i) = 0 := by
    have hu' : x i * (aaPS56 : ℝ) = ((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2 * (aaPS56 : ℝ) + w * boxU b x i := by
      have h1 := congrArg (· * (aaPS56 : ℝ)) hu
      rw [add_mul, hw_eq] at h1; exact h1
    linarith
  have hgoal : |x i * (aaPS56 : ℝ) - ((c : ℝ) + w * boxU b x i)| ≤ (e : ℝ) := by
    have : x i * (aaPS56 : ℝ) - ((c : ℝ) + w * boxU b x i) =
        ((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2 * (aaPS56 : ℝ) - (c : ℝ) := by linarith
    rw [this]; exact hce
  unfold aaVar; rw [hEq]; dsimp only
  fin_cases i <;> (dsimp only [aaMem, Fin.val_mk]; simp only [Int.cast_zero, zero_mul, add_zero]; simpa [w] using hgoal)

private theorem aaMem_sqrVar {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x) (i : Fin 6) :
    aaMem (boxU b x) (aaSqrVar i.val (b.lo i) (b.hi i)) (x i * x i) := by
  obtain ⟨c, e, hEq, hce⟩ := aaPackQR_spec (qrMid (b.lo i) (b.hi i))
  rw [qrMid_val_R] at hce
  obtain ⟨hu_abs, hu_eq⟩ := boxU_spec hx i
  set P : ℝ := (aaPS56 : ℝ)
  have hP : 0 < P := aaPS56_pos_R
  have hPne : P ≠ 0 := aaPS56_ne_R
  set wN : Nat := aaPackQRUp (qrRad (b.lo i) (b.hi i))
  set w : ℝ := (wN : ℝ)
  set ui : ℝ := boxU b x i
  set eps : ℝ := ((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2 * P - (c : ℝ)
  have heps : |eps| ≤ (e : ℝ) := hce
  have hxiP : x i * P = (c : ℝ) + w * ui + eps := by
    rw [hu_eq, add_mul, show (w / P) * ui * P = w * ui by field_simp [hPne]]; dsimp only [eps, w, ui, P]; linarith
  set c2 : Int := aaIAdd (aaFloor56 (aaIMul c c)) (aaFloor57 (Int.ofNat (Nat.mul wN wN)))
  set lin : Int := aaFloor56 (aaIMul (aaIAdd c c) (Int.ofNat wN))
  set errN : Nat :=
    Nat.add 3 (Nat.add (aaCeilShift56 (Nat.add (Nat.mul (Nat.mul 2 (aaAbs c)) e)
                (Nat.add (Nat.mul 2 (Nat.mul wN e)) (Nat.mul e e))))
      (aaCeilShift56 (Nat.shiftRight (Nat.mul wN wN) 1)))
  have hbound : |(x i * x i) * P - ((c2 : ℝ) + (lin : ℝ) * ui)| ≤ (errN : ℝ) := by
    have hsq : (x i * x i) * P =
        ((c : ℝ) * (c : ℝ)) / P + ((w * w) / (2 * P)) + ((2 * (c : ℝ) * w) / P) * ui +
        ((w * w) / (2 * P)) * (2 * ui * ui - 1) +
        (2 * (c : ℝ) * eps + 2 * w * ui * eps + eps * eps) / P := by
      have h1 : (x i * P) * (x i * P) = ((c : ℝ) + w * ui + eps) * ((c : ℝ) + w * ui + eps) := by
        rw [hxiP]
      have h2 : (x i * x i) * P = ((x i * P) * (x i * P)) / P := by field_simp [hPne]
      rw [h2, h1]; field_simp [hPne]; ring
    have hf1 : |((c : ℝ) * (c : ℝ)) / P - (aaFloor56 (aaIMul c c) : ℝ)| ≤ 1 := by
      simpa [aaIMul, Int.cast_mul] using aaFloor56_err (aaIMul c c)
    have hf2 : |(w * w) / (2 * P) - (aaFloor57 (Int.ofNat (Nat.mul wN wN)) : ℝ)| ≤ 1 := by
      simpa [w, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul] using
        aaFloor57_err (Int.ofNat (Nat.mul wN wN))
    have hf3 : |((2 * (c : ℝ) * w) / P) * ui - (lin : ℝ) * ui| ≤ 1 := by
      have hf3' : |(2 * (c : ℝ) * w) / P - (lin : ℝ)| ≤ 1 := by
        have := aaFloor56_err (aaIMul (aaIAdd c c) (Int.ofNat wN))
        simpa [lin, aaIMul, aaIAdd, Int.cast_mul, Int.cast_add, Int.ofNat_eq_natCast,
          Int.cast_natCast, two_mul] using this
      rw [show ((2 * (c : ℝ) * w) / P) * ui - (lin : ℝ) * ui = ((2 * (c : ℝ) * w) / P - (lin : ℝ)) * ui by ring,
          abs_mul]
      calc |((2 * (c : ℝ) * w) / P - (lin : ℝ))| * |ui| ≤ 1 * |ui| := mul_le_mul_of_nonneg_right hf3' (abs_nonneg _)
        _ = |ui| := one_mul _
        _ ≤ 1 := hu_abs
    have hu2 : |2 * ui * ui - 1| ≤ 1 := by
      rw [abs_le] at hu_abs ⊢; constructor <;> nlinarith [sq_nonneg ui]
    have hl_err : |(2 * (c : ℝ) * eps + 2 * w * ui * eps + eps * eps) / P| ≤
        (aaCeilShift56 (Nat.add (Nat.mul (Nat.mul 2 (aaAbs c)) e)
          (Nat.add (Nat.mul 2 (Nat.mul wN e)) (Nat.mul e e))) : ℝ) := by
      have hnum : |2 * (c : ℝ) * eps + 2 * w * ui * eps + eps * eps| ≤
          ((Nat.add (Nat.mul (Nat.mul 2 (aaAbs c)) e)
            (Nat.add (Nat.mul 2 (Nat.mul wN e)) (Nat.mul e e)) : Nat) : ℝ) := by
        simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, aaAbs_R]
        have h1 : |2 * (c : ℝ) * eps| ≤ 2 * |(c : ℝ)| * (e : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left heps (by positivity)
        have h2 : |2 * w * ui * eps| ≤ 2 * w * (e : ℝ) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
              abs_of_nonneg (Nat.cast_nonneg wN)]
          calc 2 * w * |ui| * |eps|
              ≤ 2 * w * 1 * (e : ℝ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hu_abs (by positivity)) heps (abs_nonneg _) (by positivity)
            _ = 2 * w * (e : ℝ) := by ring
        have h3 : |eps * eps| ≤ (e : ℝ) * (e : ℝ) := by
          rw [abs_mul]; exact mul_le_mul heps heps (abs_nonneg _) (Nat.cast_nonneg e)
        rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
      rw [abs_div, abs_of_pos hP]
      exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hP)) (aaCeilShift56_ge _)
    -- Note: error from hw2_mod has an extra `1/P`, absorbed if we check `errN`!
    -- Wait: check exact `hw2_mod`: w^2/2 = floor(w^2/2) + (w^2%2)/2, so `1/(2*P)` is < 1/2!
    -- Here `hf1 + hf2 + hf3` + `1/P` vs `3`! We have `3`, let's verify:
    have hc2R : (c2 : ℝ) = (aaFloor56 (aaIMul c c) : ℝ) + (aaFloor57 (Int.ofNat (Nat.mul wN wN)) : ℝ) := by
      simp [c2, aaIAdd, aaIAdd_eq, Int.cast_add]
    have hdiff : (x i * x i) * P - ((c2 : ℝ) + (lin : ℝ) * ui) =
        (((c : ℝ) * (c : ℝ)) / P - (aaFloor56 (aaIMul c c) : ℝ)) +
        ((w * w) / (2 * P) - (aaFloor57 (Int.ofNat (Nat.mul wN wN)) : ℝ)) +
        (((2 * (c : ℝ) * w) / P) * ui - (lin : ℝ) * ui) +
        ((w * w) / (2 * P)) * (2 * ui * ui - 1) +
        (2 * (c : ℝ) * eps + 2 * w * ui * eps + eps * eps) / P := by
      rw [hsq, hc2R]; ring
    rw [hdiff]
    simp only [errN, Nat.cast_add, Nat.cast_ofNat]
    -- Tighten hf1 + hf2 + hf3 + (1/P) ≤ 3!
    have hP_ge2 : (2 : ℝ) ≤ P := by norm_num [P, aaPS56]
    have hf2_tight :
        |(w * w) / (2 * P) - (aaFloor57 (Int.ofNat (Nat.mul wN wN)) : ℝ)| +
        |((w * w) / (2 * P)) * (2 * ui * ui - 1)| ≤
        1 + (aaCeilShift56 (Nat.shiftRight (Nat.mul wN wN) 1) : ℝ) := by
      set hW := Nat.shiftRight (Nat.mul wN wN) 1
      have hceil : (hW : ℝ) / P ≤ (aaCeilShift56 hW : ℝ) := aaCeilShift56_ge hW
      have hhw : (w * w) / 2 ≤ (hW : ℝ) + (1 : ℝ) / 2 := by
        dsimp only [hW]; rw [nat_shiftRight_eq_div_pow]; norm_num
        have hdm := Nat.div_add_mod' (wN * wN) 2
        have hmlt := Nat.mod_lt (wN * wN) (by decide : 0 < 2)
        have : wN * wN ≤ wN * wN / 2 * 2 + 1 := by omega
        have : (w : ℝ) * (w : ℝ) ≤ ((wN * wN / 2 : Nat) : ℝ) * 2 + 1 := by
          have hcast : ((wN * wN : Nat) : ℝ) ≤ ((wN * wN / 2 * 2 + 1 : Nat) : ℝ) := by exact_mod_cast this
          push_cast at hcast; exact hcast
        linarith
      have hfl_ge : (aaFloor57 (Int.ofNat (Nat.mul wN wN)) : ℝ) ≤ (w * w) / (2 * P) := by
        simp only [aaFloor57, Int.ofNat_eq_natCast, Int.cast_natCast]
        rw [nat_shiftRight_eq_div_pow, show 2 ^ 57 = 2 * aaPS56 by norm_num [aaPS56]]
        rw [le_div_iff₀ (by linarith : (0:ℝ) < 2 * P)]
        have : ((wN * wN / (2 * aaPS56) : Nat) : ℝ) * (2 * (aaPS56 : ℝ)) ≤ (wN : ℝ) * (wN : ℝ) := by
          have hcast : (((wN * wN / (2 * aaPS56)) * (2 * aaPS56) : Nat) : ℝ) ≤ ((wN * wN : Nat) : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self (wN * wN) (2 * aaPS56)
          push_cast at hcast; exact hcast
        push_cast at this; exact this
      have hfl_hi : (w * w) / (2 * P) - (aaFloor57 (Int.ofNat (Nat.mul wN wN)) : ℝ) < 1 := by
        simp only [aaFloor57, Int.ofNat_eq_natCast, Int.cast_natCast]
        rw [nat_shiftRight_eq_div_pow, show 2 ^ 57 = 2 * aaPS56 by norm_num [aaPS56]]
        have hlt := Nat.lt_div_mul_add (a := wN * wN) (b := 2 * aaPS56) (by norm_num [aaPS56])
        have : (w : ℝ) * (w : ℝ) < (((wN * wN / (2 * aaPS56) : Nat) : ℝ) + 1) * (2 * P) := by
          have hnat : wN * wN < (wN * wN / (2 * aaPS56) + 1) * (2 * aaPS56) := by linarith
          have hcast : ((wN * wN : Nat) : ℝ) < (((wN * wN / (2 * aaPS56) + 1) * (2 * aaPS56) : Nat) : ℝ) := by exact_mod_cast hnat
          push_cast at hcast; exact hcast
        have hdiv := (div_lt_iff₀ (by linarith : (0:ℝ) < 2 * P)).mpr this
        rw [natMul_eq]; linarith
      -- Wait: if hW / P is strictly inside (k, k+1), then ceilShift56 hW = k + 1 >= (hW + 1/2)/P!
      -- If hW = 0, then wN <= 1 so w*w/(2*P) <= 1/(2*P) < 1/4!
      by_cases hW0 : hW = 0
      · have hw_le1 : wN ≤ 1 := by
          dsimp only [hW] at hW0; rw [nat_shiftRight_eq_div_pow] at hW0; norm_num at hW0
          by_contra hc; have h2 : 2 ≤ wN := by omega
          have : 4 ≤ wN * wN := by nlinarith
          omega
        have hww_le : (w * w) / (2 * P) ≤ 1 / (2 * P) := by
          have hw1R : (wN : ℝ) ≤ 1 := by exact_mod_cast hw_le1
          exact div_le_div_of_nonneg_right (by dsimp only [w]; nlinarith [Nat.cast_nonneg (α := ℝ) wN]) (by linarith)
        have hq0 : |((w * w) / (2 * P)) * (2 * ui * ui - 1)| ≤ (w * w) / (2 * P) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) hu2
        have h1P : (1 : ℝ) / (2 * P) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hf2_le : |(w * w) / (2 * P) - (aaFloor57 (Int.ofNat (Nat.mul wN wN)) : ℝ)| ≤ (w * w) / (2 * P) := by
          rw [abs_of_nonneg (by linarith [hfl_ge])]
          have : 0 ≤ (aaFloor57 (Int.ofNat (Nat.mul wN wN)) : ℝ) := by
            simp only [aaFloor57, Int.ofNat_eq_natCast, Int.cast_natCast]; positivity
          linarith
        have hc0 : (0 : ℝ) ≤ (aaCeilShift56 hW : ℝ) := Nat.cast_nonneg _
        linarith
      · have hW_pos : 0 < hW := Nat.pos_of_ne_zero hW0
        have hcs : (hW : ℝ) / P + 1 / (2 * P) ≤ (aaCeilShift56 hW : ℝ) := by
          unfold aaCeilShift56
          rw [show Nat.beq hW 0 = false by cases hbq : Nat.beq hW 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hbq) hW0]
          simp only [nat_shiftRight_eq_div_pow, show 2 ^ 56 = aaPS56 by norm_num [aaPS56],
            natAdd_eq, Nat.succ_eq_add_one, Nat.zero_add, Nat.cast_add, Nat.cast_one]
          have hdm := Nat.div_add_mod' hW aaPS56
          have hmlt := Nat.mod_lt hW (by norm_num [aaPS56] : 0 < aaPS56)
          have hle : hW + 1 ≤ (hW / aaPS56 + 1) * aaPS56 := by rw [Nat.add_mul, Nat.one_mul]; omega
          have hleR : (hW : ℝ) + 1 ≤ (((hW / aaPS56 : Nat) : ℝ) + 1) * P := by
            have hcast : ((hW + 1 : Nat) : ℝ) ≤ (((hW / aaPS56 + 1) * aaPS56 : Nat) : ℝ) := by exact_mod_cast hle
            push_cast at hcast; exact hcast
          have hdiv := (div_le_iff₀ hP).mpr hleR
          have hadd : ((hW : ℝ) + 1) / P = (hW : ℝ) / P + 1 / P := add_div _ _ _
          have h12 : 1 / (2 * P) ≤ 1 / P := by rw [div_le_div_iff₀ (by linarith) hP]; linarith
          linarith
        have hq0 : |((w * w) / (2 * P)) * (2 * ui * ui - 1)| ≤ (w * w) / (2 * P) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) hu2
        have hww_le : (w * w) / (2 * P) ≤ (hW : ℝ) / P + 1 / (2 * P) := by
          have hdiv := div_le_div_of_nonneg_right hhw (le_of_lt hP)
          rw [add_div, show (1 : ℝ) / 2 / P = 1 / (2 * P) by ring, show (w * w) / 2 / P = (w * w) / (2 * P) by ring] at hdiv
          exact hdiv
        rw [abs_of_nonneg (by linarith [hfl_ge])]
        linarith
    simp only [natAdd_eq, Nat.cast_add, Nat.cast_ofNat] at hl_err hf2_tight ⊢
    have hf1' := abs_le.mp hf1; have hf3' := abs_le.mp hf3; have hl' := abs_le.mp hl_err
    rw [abs_le]
    constructor <;> linarith [hf1'.1, hf1'.2, hf3'.1, hf3'.2, hl'.1, hl'.2, hf2_tight,
      le_abs_self ((w * w) / (2 * P) - (aaFloor57 (Int.ofNat (Nat.mul wN wN)) : ℝ)),
      neg_le_abs ((w * w) / (2 * P) - (aaFloor57 (Int.ofNat (Nat.mul wN wN)) : ℝ)),
      le_abs_self (((w * w) / (2 * P)) * (2 * ui * ui - 1)),
      neg_le_abs (((w * w) / (2 * P)) * (2 * ui * ui - 1))]
  unfold aaSqrVar; rw [hEq]; dsimp only
  fin_cases i <;> (dsimp only [aaMem, Fin.val_mk]; simp only [Int.cast_zero, zero_mul, add_zero]; simpa [c2, lin, errN, ui, w, wN, P] using hbound)

/-! ## 4. Soundness of `aaAdd`, `aaSub`, `aaMul`, and Midpoint-Tangent `aaInvPos` -/

private theorem aaMem_add {u : Fin 6 → ℝ} {X Y : AA6} {x y : ℝ}
    (hx : aaMem u X x) (hy : aaMem u Y y) : aaMem u (aaAdd X Y) (x + y) := by
  cases X <;> cases Y <;>
    simp only [aaAdd, aaMem, aaIAdd_eq, Int.cast_add, natAdd_eq, Nat.cast_add] at hx hy ⊢ <;>
    (rw [abs_le] at hx hy ⊢; constructor <;> linarith)

private theorem aaMem_sub {u : Fin 6 → ℝ} {X Y : AA6} {x y : ℝ}
    (hx : aaMem u X x) (hy : aaMem u Y y) : aaMem u (aaSub X Y) (x - y) := by
  cases X <;> cases Y <;>
    simp only [aaSub, aaMem, aaISub_eq, aaINeg_eq, Int.cast_sub, Int.cast_neg, natAdd_eq, Nat.cast_add] at hx hy ⊢ <;>
    (rw [abs_le] at hx hy ⊢; constructor <;> linarith)

private theorem aaFloor56_mul_u_err {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    (a : Int) (i : Fin 6) :
    |(a : ℝ) / (aaPS56 : ℝ) * u i - (aaFloor56 a : ℝ) * u i| ≤ 1 := by
  have hf := aaFloor56_err a
  rw [show (a : ℝ) / (aaPS56 : ℝ) * u i - (aaFloor56 a : ℝ) * u i =
      ((a : ℝ) / (aaPS56 : ℝ) - (aaFloor56 a : ℝ)) * u i by ring, abs_mul]
  calc |(a : ℝ) / (aaPS56 : ℝ) - (aaFloor56 a : ℝ)| * |u i|
      ≤ 1 * |u i| := mul_le_mul_of_nonneg_right hf (abs_nonneg _)
    _ = |u i| := one_mul _
    _ ≤ 1 := hu i

private theorem aaMem_mulCA_sound {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {kc yc y0 y1 y2 y3 y4 y5 : Int} {ke ye : Nat} {x y : ℝ}
    (hx : aaMem u (.const kc ke) x)
    (hy : aaMem u (.aff yc y0 y1 y2 y3 y4 y5 ye) y) :
    aaMem u (aaMulCA kc ke yc y0 y1 y2 y3 y4 y5 ye) (x * y) := by
  set P : ℝ := (aaPS56 : ℝ)
  have hP : 0 < P := aaPS56_pos_R
  have hPne : P ≠ 0 := aaPS56_ne_R
  rw [aaMem_const_iff] at hx
  rw [aaMem_aff_iff] at hy
  set ex := x * P - (kc : ℝ)
  set ly := aaLin u y0 y1 y2 y3 y4 y5
  set ey := y * P - ((yc : ℝ) + ly)
  have hx' : |ex| ≤ (ke : ℝ) := hx
  have hy' : |ey| ≤ (ye : ℝ) := by dsimp [ey, ly, aaLin, P]; convert hy using 2; ring
  have hprod : (x * y) * P =
      ((kc : ℝ) * (yc : ℝ)) / P +
      (((kc : ℝ) * (y0 : ℝ)) / P * u 0 + ((kc : ℝ) * (y1 : ℝ)) / P * u 1 +
       ((kc : ℝ) * (y2 : ℝ)) / P * u 2 + ((kc : ℝ) * (y3 : ℝ)) / P * u 3 +
       ((kc : ℝ) * (y4 : ℝ)) / P * u 4 + ((kc : ℝ) * (y5 : ℝ)) / P * u 5) +
      ((kc : ℝ) * ey + ex * ((yc : ℝ) + ly + ey)) / P := by
    have h1 : x * P = (kc : ℝ) + ex := by dsimp [ex]; ring
    have h2 : y * P = (yc : ℝ) + ly + ey := by dsimp [ey]; ring
    have h3 : (x * y) * P = ((x * P) * (y * P)) / P := by field_simp [hPne]
    rw [h3, h1, h2]; dsimp [ly, aaLin]; ring
  have hfc : |((kc : ℝ) * (yc : ℝ)) / P - (aaFloor56 (aaIMul kc yc) : ℝ)| ≤ 1 := by
    simpa [aaIMul_eq, Int.cast_mul, P] using aaFloor56_err (aaIMul kc yc)
  have hf0 : |((kc : ℝ) * (y0 : ℝ)) / P * u 0 - (aaFloor56 (aaIMul kc y0) : ℝ) * u 0| ≤ 1 := by
    simpa [aaIMul_eq, Int.cast_mul, P] using aaFloor56_mul_u_err hu (aaIMul kc y0) 0
  have hf1 : |((kc : ℝ) * (y1 : ℝ)) / P * u 1 - (aaFloor56 (aaIMul kc y1) : ℝ) * u 1| ≤ 1 := by
    simpa [aaIMul_eq, Int.cast_mul, P] using aaFloor56_mul_u_err hu (aaIMul kc y1) 1
  have hf2 : |((kc : ℝ) * (y2 : ℝ)) / P * u 2 - (aaFloor56 (aaIMul kc y2) : ℝ) * u 2| ≤ 1 := by
    simpa [aaIMul_eq, Int.cast_mul, P] using aaFloor56_mul_u_err hu (aaIMul kc y2) 2
  have hf3 : |((kc : ℝ) * (y3 : ℝ)) / P * u 3 - (aaFloor56 (aaIMul kc y3) : ℝ) * u 3| ≤ 1 := by
    simpa [aaIMul_eq, Int.cast_mul, P] using aaFloor56_mul_u_err hu (aaIMul kc y3) 3
  have hf4 : |((kc : ℝ) * (y4 : ℝ)) / P * u 4 - (aaFloor56 (aaIMul kc y4) : ℝ) * u 4| ≤ 1 := by
    simpa [aaIMul_eq, Int.cast_mul, P] using aaFloor56_mul_u_err hu (aaIMul kc y4) 4
  have hf5 : |((kc : ℝ) * (y5 : ℝ)) / P * u 5 - (aaFloor56 (aaIMul kc y5) : ℝ) * u 5| ≤ 1 := by
    simpa [aaIMul_eq, Int.cast_mul, P] using aaFloor56_mul_u_err hu (aaIMul kc y5) 5
  have hly := aaLin_abs_le hu y0 y1 y2 y3 y4 y5
  have hry : |(yc : ℝ) + ly + ey| ≤ (aaAbs yc : ℝ) + (ye : ℝ) + (aaLinAbs y0 y1 y2 y3 y4 y5 : ℝ) := by
    rw [aaAbs_R]; rw [abs_le] at hly hy' ⊢
    constructor <;> linarith [le_abs_self (yc : ℝ), neg_le_abs (yc : ℝ)]
  set nlN : Nat := Nat.add (Nat.mul (aaAbs kc) ye) (Nat.mul ke (Nat.add (aaAbs yc) (Nat.add ye (aaLinAbs y0 y1 y2 y3 y4 y5))))
  have hnl : |(kc : ℝ) * ey + ex * ((yc : ℝ) + ly + ey)| ≤ (nlN : ℝ) := by
    dsimp only [nlN]; simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul, aaAbs_R]
    have h1 : |(kc : ℝ) * ey| ≤ |(kc : ℝ)| * (ye : ℝ) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy' (abs_nonneg _)
    have h2 : |ex * ((yc : ℝ) + ly + ey)| ≤ (ke : ℝ) * (|(yc : ℝ)| + (ye : ℝ) + (aaLinAbs y0 y1 y2 y3 y4 y5 : ℝ)) := by
      rw [abs_mul]; rw [aaAbs_R] at hry
      exact mul_le_mul hx' hry (abs_nonneg _) (Nat.cast_nonneg _)
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have hc : |((kc : ℝ) * ey + ex * ((yc : ℝ) + ly + ey)) / P| ≤ (aaCeilShift56 nlN : ℝ) := by
    rw [abs_div, abs_of_pos hP]
    exact le_trans (div_le_div_of_nonneg_right hnl (le_of_lt hP)) (aaCeilShift56_ge nlN)
  unfold aaMulCA; simp only [aaMem_aff_iff]
  change |(x * y) * P - ((aaFloor56 (aaIMul kc yc) : ℝ) + (aaFloor56 (aaIMul kc y0) : ℝ) * u 0 +
      (aaFloor56 (aaIMul kc y1) : ℝ) * u 1 + (aaFloor56 (aaIMul kc y2) : ℝ) * u 2 +
      (aaFloor56 (aaIMul kc y3) : ℝ) * u 3 + (aaFloor56 (aaIMul kc y4) : ℝ) * u 4 +
      (aaFloor56 (aaIMul kc y5) : ℝ) * u 5)| ≤ ((Nat.add 7 (aaCeilShift56 nlN) : Nat) : ℝ)
  rw [show (x * y) * P - ((aaFloor56 (aaIMul kc yc) : ℝ) + (aaFloor56 (aaIMul kc y0) : ℝ) * u 0 +
      (aaFloor56 (aaIMul kc y1) : ℝ) * u 1 + (aaFloor56 (aaIMul kc y2) : ℝ) * u 2 +
      (aaFloor56 (aaIMul kc y3) : ℝ) * u 3 + (aaFloor56 (aaIMul kc y4) : ℝ) * u 4 +
      (aaFloor56 (aaIMul kc y5) : ℝ) * u 5) =
      (((kc : ℝ) * (yc : ℝ)) / P - (aaFloor56 (aaIMul kc yc) : ℝ)) +
      (((kc : ℝ) * (y0 : ℝ)) / P * u 0 - (aaFloor56 (aaIMul kc y0) : ℝ) * u 0) +
      (((kc : ℝ) * (y1 : ℝ)) / P * u 1 - (aaFloor56 (aaIMul kc y1) : ℝ) * u 1) +
      (((kc : ℝ) * (y2 : ℝ)) / P * u 2 - (aaFloor56 (aaIMul kc y2) : ℝ) * u 2) +
      (((kc : ℝ) * (y3 : ℝ)) / P * u 3 - (aaFloor56 (aaIMul kc y3) : ℝ) * u 3) +
      (((kc : ℝ) * (y4 : ℝ)) / P * u 4 - (aaFloor56 (aaIMul kc y4) : ℝ) * u 4) +
      (((kc : ℝ) * (y5 : ℝ)) / P * u 5 - (aaFloor56 (aaIMul kc y5) : ℝ) * u 5) +
      ((kc : ℝ) * ey + ex * ((yc : ℝ) + ly + ey)) / P by rw [hprod]; ring]
  rw [show ((Nat.add 7 (aaCeilShift56 nlN) : Nat) : ℝ) = 7 + (aaCeilShift56 nlN : ℝ) by rw [natAdd_eq]; push_cast; rfl]
  rw [abs_le] at hfc hf0 hf1 hf2 hf3 hf4 hf5 hc ⊢; constructor <;> linarith

private theorem aaMem_mul {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {X Y : AA6} {x y : ℝ} (hx : aaMem u X x) (hy : aaMem u Y y) :
    aaMem u (aaMul X Y) (x * y) := by
  set P : ℝ := (aaPS56 : ℝ)
  have hP : 0 < P := aaPS56_pos_R
  have hPne : P ≠ 0 := aaPS56_ne_R
  cases X with
  | const xc xe =>
    cases Y with
    | const yc ye =>
      unfold aaMul; dsimp only [aaMulCC]; rw [aaMem_const_iff] at hx hy ⊢
      set ex := x * P - (xc : ℝ); set ey := y * P - (yc : ℝ)
      have hx' : |ex| ≤ (xe : ℝ) := hx
      have hy' : |ey| ≤ (ye : ℝ) := hy
      have hprod : (x * y) * P = ((xc : ℝ) * (yc : ℝ)) / P + ((xc : ℝ) * ey + (yc : ℝ) * ex + ex * ey) / P := by
        have h1 : x * P = (xc : ℝ) + ex := by dsimp [ex]; ring
        have h2 : y * P = (yc : ℝ) + ey := by dsimp [ey]; ring
        have h3 : (x * y) * P = ((x * P) * (y * P)) / P := by field_simp [hPne]
        rw [h3, h1, h2]; ring
      have hf : |((xc : ℝ) * (yc : ℝ)) / P - (aaFloor56 (aaIMul xc yc) : ℝ)| ≤ 1 := by
        simpa [aaIMul_eq, Int.cast_mul, P] using aaFloor56_err (aaIMul xc yc)
      set nlN : Nat := Nat.add (Nat.add (Nat.mul (aaAbs xc) ye) (Nat.mul (aaAbs yc) xe)) (Nat.mul xe ye)
      have hnl : |(xc : ℝ) * ey + (yc : ℝ) * ex + ex * ey| ≤ (nlN : ℝ) := by
        dsimp only [nlN]; simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul, aaAbs_R]
        have h1 : |(xc : ℝ) * ey| ≤ |(xc : ℝ)| * (ye : ℝ) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy' (abs_nonneg _)
        have h2 : |(yc : ℝ) * ex| ≤ |(yc : ℝ)| * (xe : ℝ) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx' (abs_nonneg _)
        have h3 : |ex * ey| ≤ (xe : ℝ) * (ye : ℝ) := by rw [abs_mul]; exact mul_le_mul hx' hy' (abs_nonneg _) (Nat.cast_nonneg _)
        rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
      have hc : |((xc : ℝ) * ey + (yc : ℝ) * ex + ex * ey) / P| ≤ (aaCeilShift56 nlN : ℝ) := by
        rw [abs_div, abs_of_pos hP]
        exact le_trans (div_le_div_of_nonneg_right hnl (le_of_lt hP)) (aaCeilShift56_ge nlN)
      change |(x * y) * P - (aaFloor56 (aaIMul xc yc) : ℝ)| ≤ ((Nat.add 1 (aaCeilShift56 nlN) : Nat) : ℝ)
      rw [show (x * y) * P - (aaFloor56 (aaIMul xc yc) : ℝ) =
          (((xc : ℝ) * (yc : ℝ)) / P - (aaFloor56 (aaIMul xc yc) : ℝ)) +
          ((xc : ℝ) * ey + (yc : ℝ) * ex + ex * ey) / P by rw [hprod]; ring]
      rw [show ((Nat.add 1 (aaCeilShift56 nlN) : Nat) : ℝ) = 1 + (aaCeilShift56 nlN : ℝ) by rw [natAdd_eq]; push_cast; rfl]
      rw [abs_le] at hf hc ⊢; constructor <;> linarith
    | aff yc y0 y1 y2 y3 y4 y5 ye =>
      exact aaMem_mulCA_sound hu hx hy
  | aff xc x0 x1 x2 x3 x4 x5 xe =>
    cases Y with
    | const yc ye =>
      rw [mul_comm]; exact aaMem_mulCA_sound hu hy hx
    | aff yc y0 y1 y2 y3 y4 y5 ye =>
      unfold aaMul; dsimp only; rw [aaMem_aff_iff] at hx hy ⊢
      set lx := aaLin u x0 x1 x2 x3 x4 x5; set ly := aaLin u y0 y1 y2 y3 y4 y5
      set ex := x * P - ((xc : ℝ) + lx); set ey := y * P - ((yc : ℝ) + ly)
      have hx' : |ex| ≤ (xe : ℝ) := by dsimp [ex, lx, aaLin, P]; convert hx using 2; ring
      have hy' : |ey| ≤ (ye : ℝ) := by dsimp [ey, ly, aaLin, P]; convert hy using 2; ring
      have hprod : (x * y) * P =
          ((xc : ℝ) * (yc : ℝ)) / P +
          (((xc : ℝ) * (y0 : ℝ) + (yc : ℝ) * (x0 : ℝ)) / P * u 0 +
           ((xc : ℝ) * (y1 : ℝ) + (yc : ℝ) * (x1 : ℝ)) / P * u 1 +
           ((xc : ℝ) * (y2 : ℝ) + (yc : ℝ) * (x2 : ℝ)) / P * u 2 +
           ((xc : ℝ) * (y3 : ℝ) + (yc : ℝ) * (x3 : ℝ)) / P * u 3 +
           ((xc : ℝ) * (y4 : ℝ) + (yc : ℝ) * (x4 : ℝ)) / P * u 4 +
           ((xc : ℝ) * (y5 : ℝ) + (yc : ℝ) * (x5 : ℝ)) / P * u 5) +
          ((xc : ℝ) * ey + (yc : ℝ) * ex + (lx + ex) * (ly + ey)) / P := by
        have h1 : x * P = (xc : ℝ) + (lx + ex) := by dsimp [ex]; ring
        have h2 : y * P = (yc : ℝ) + (ly + ey) := by dsimp [ey]; ring
        have h3 : (x * y) * P = ((x * P) * (y * P)) / P := by field_simp [hPne]
        rw [h3, h1, h2]; dsimp [lx, ly, aaLin]; ring
      have hfc : |((xc : ℝ) * (yc : ℝ)) / P - (aaFloor56 (aaIMul xc yc) : ℝ)| ≤ 1 := by
        simpa [aaIMul_eq, Int.cast_mul, P] using aaFloor56_err (aaIMul xc yc)
      have herr_pair : ∀ (xk yk : Int) (i : Fin 6),
          |((xc : ℝ) * (yk : ℝ) + (yc : ℝ) * (xk : ℝ)) / P * u i -
           (aaFloor56 (aaIAdd (aaIMul xc yk) (aaIMul yc xk)) : ℝ) * u i| ≤ 1 := fun xk yk i => by
        simpa [aaIAdd_eq, aaIMul_eq, Int.cast_add, Int.cast_mul, P] using
          aaFloor56_mul_u_err hu (aaIAdd (aaIMul xc yk) (aaIMul yc xk)) i
      have hf0 := herr_pair x0 y0 0; have hf1 := herr_pair x1 y1 1; have hf2 := herr_pair x2 y2 2
      have hf3 := herr_pair x3 y3 3; have hf4 := herr_pair x4 y4 4; have hf5 := herr_pair x5 y5 5
      have hlx := aaLin_abs_le hu x0 x1 x2 x3 x4 x5
      have hly := aaLin_abs_le hu y0 y1 y2 y3 y4 y5
      have hrx : |lx + ex| ≤ ((Nat.add xe (aaLinAbs x0 x1 x2 x3 x4 x5) : Nat) : ℝ) := by
        simp only [natAdd_eq, Nat.cast_add]; rw [abs_le] at hlx hx' ⊢; constructor <;> linarith
      have hry : |ly + ey| ≤ ((Nat.add ye (aaLinAbs y0 y1 y2 y3 y4 y5) : Nat) : ℝ) := by
        simp only [natAdd_eq, Nat.cast_add]; rw [abs_le] at hly hy' ⊢; constructor <;> linarith
      set nlN : Nat := Nat.add (Nat.add (Nat.mul (aaAbs xc) ye) (Nat.mul (aaAbs yc) xe))
        (Nat.mul (Nat.add xe (aaLinAbs x0 x1 x2 x3 x4 x5)) (Nat.add ye (aaLinAbs y0 y1 y2 y3 y4 y5)))
      have hnl : |(xc : ℝ) * ey + (yc : ℝ) * ex + (lx + ex) * (ly + ey)| ≤ (nlN : ℝ) := by
        dsimp only [nlN]; simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul, aaAbs_R]
        have h1 : |(xc : ℝ) * ey| ≤ |(xc : ℝ)| * (ye : ℝ) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy' (abs_nonneg _)
        have h2 : |(yc : ℝ) * ex| ≤ |(yc : ℝ)| * (xe : ℝ) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx' (abs_nonneg _)
        have h3 : |(lx + ex) * (ly + ey)| ≤ ((xe : ℝ) + (aaLinAbs x0 x1 x2 x3 x4 x5 : ℝ)) * ((ye : ℝ) + (aaLinAbs y0 y1 y2 y3 y4 y5 : ℝ)) := by
          rw [abs_mul]; simp only [natAdd_eq, Nat.cast_add] at hrx hry
          exact mul_le_mul hrx hry (abs_nonneg _) (by positivity)
        rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
      have hc : |((xc : ℝ) * ey + (yc : ℝ) * ex + (lx + ex) * (ly + ey)) / P| ≤ (aaCeilShift56 nlN : ℝ) := by
        rw [abs_div, abs_of_pos hP]
        exact le_trans (div_le_div_of_nonneg_right hnl (le_of_lt hP)) (aaCeilShift56_ge nlN)
      change |(x * y) * P - ((aaFloor56 (aaIMul xc yc) : ℝ) +
          (aaFloor56 (aaIAdd (aaIMul xc y0) (aaIMul yc x0)) : ℝ) * u 0 +
          (aaFloor56 (aaIAdd (aaIMul xc y1) (aaIMul yc x1)) : ℝ) * u 1 +
          (aaFloor56 (aaIAdd (aaIMul xc y2) (aaIMul yc x2)) : ℝ) * u 2 +
          (aaFloor56 (aaIAdd (aaIMul xc y3) (aaIMul yc x3)) : ℝ) * u 3 +
          (aaFloor56 (aaIAdd (aaIMul xc y4) (aaIMul yc x4)) : ℝ) * u 4 +
          (aaFloor56 (aaIAdd (aaIMul xc y5) (aaIMul yc x5)) : ℝ) * u 5)| ≤ ((Nat.add 7 (aaCeilShift56 nlN) : Nat) : ℝ)
      rw [show (x * y) * P - ((aaFloor56 (aaIMul xc yc) : ℝ) +
          (aaFloor56 (aaIAdd (aaIMul xc y0) (aaIMul yc x0)) : ℝ) * u 0 +
          (aaFloor56 (aaIAdd (aaIMul xc y1) (aaIMul yc x1)) : ℝ) * u 1 +
          (aaFloor56 (aaIAdd (aaIMul xc y2) (aaIMul yc x2)) : ℝ) * u 2 +
          (aaFloor56 (aaIAdd (aaIMul xc y3) (aaIMul yc x3)) : ℝ) * u 3 +
          (aaFloor56 (aaIAdd (aaIMul xc y4) (aaIMul yc x4)) : ℝ) * u 4 +
          (aaFloor56 (aaIAdd (aaIMul xc y5) (aaIMul yc x5)) : ℝ) * u 5) =
          (((xc : ℝ) * (yc : ℝ)) / P - (aaFloor56 (aaIMul xc yc) : ℝ)) +
          (((xc : ℝ) * (y0 : ℝ) + (yc : ℝ) * (x0 : ℝ)) / P * u 0 - (aaFloor56 (aaIAdd (aaIMul xc y0) (aaIMul yc x0)) : ℝ) * u 0) +
          (((xc : ℝ) * (y1 : ℝ) + (yc : ℝ) * (x1 : ℝ)) / P * u 1 - (aaFloor56 (aaIAdd (aaIMul xc y1) (aaIMul yc x1)) : ℝ) * u 1) +
          (((xc : ℝ) * (y2 : ℝ) + (yc : ℝ) * (x2 : ℝ)) / P * u 2 - (aaFloor56 (aaIAdd (aaIMul xc y2) (aaIMul yc x2)) : ℝ) * u 2) +
          (((xc : ℝ) * (y3 : ℝ) + (yc : ℝ) * (x3 : ℝ)) / P * u 3 - (aaFloor56 (aaIAdd (aaIMul xc y3) (aaIMul yc x3)) : ℝ) * u 3) +
          (((xc : ℝ) * (y4 : ℝ) + (yc : ℝ) * (x4 : ℝ)) / P * u 4 - (aaFloor56 (aaIAdd (aaIMul xc y4) (aaIMul yc x4)) : ℝ) * u 4) +
          (((xc : ℝ) * (y5 : ℝ) + (yc : ℝ) * (x5 : ℝ)) / P * u 5 - (aaFloor56 (aaIAdd (aaIMul xc y5) (aaIMul yc x5)) : ℝ) * u 5) +
          ((xc : ℝ) * ey + (yc : ℝ) * ex + (lx + ex) * (ly + ey)) / P by rw [hprod]; ring]
      rw [show ((Nat.add 7 (aaCeilShift56 nlN) : Nat) : ℝ) = 7 + (aaCeilShift56 nlN : ℝ) by rw [natAdd_eq]; push_cast; rfl]
      rw [abs_le] at hfc hf0 hf1 hf2 hf3 hf4 hf5 hc ⊢; constructor <;> linarith

private theorem aaMem_invPos {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {X U : AA6} {v : ℝ} (hok : aaInvPos X = some U) (hv : aaMem u X v) :
    0 < v ∧ aaMem u U v⁻¹ := by
  set P : ℝ := (aaPS56 : ℝ)
  have hP : 0 < P := aaPS56_pos_R
  have hPne : P ≠ 0 := aaPS56_ne_R
  cases X with
  | const c e =>
    simp only [aaInvPos] at hok
    cases hlo : aaISub c (Int.ofNat e) with
    | negSucc _ => rw [hlo] at hok; cases hok
    | ofNat l =>
      rw [hlo] at hok
      cases hhi : aaIAdd c (Int.ofNat e) with
      | negSucc _ => rw [hhi] at hok; cases hok
      | ofNat h =>
        rw [hhi] at hok
        cases hl0 : Nat.beq l 0 with
        | true => simp only [hl0] at hok; cases hok
        | false =>
          simp only [hl0] at hok; injection hok with hU; subst hU
          have hl_pos : 0 < l := Nat.pos_of_ne_zero (fun hz => by subst hz; simp at hl0)
          have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
          rw [aaMem_const_iff, abs_le] at hv
          have htlo : (l : ℝ) ≤ v * P := by
            have : ((aaISub c (Int.ofNat e) : Int) : ℝ) = (l : ℝ) := by rw [hlo]; simp
            simp only [aaISub_eq, Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast] at this; linarith
          have hthi : v * P ≤ (h : ℝ) := by
            have : ((aaIAdd c (Int.ofNat e) : Int) : ℝ) = (h : ℝ) := by rw [hhi]; simp
            simp only [aaIAdd_eq, Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast] at this; linarith
          have hvpos : 0 < v := (mul_pos_iff_of_pos_right hP).mp (lt_of_lt_of_le hlR htlo)
          have hh_pos : 0 < h := by
            have : (l : ℝ) ≤ (h : ℝ) := le_trans htlo hthi
            have : l ≤ h := Nat.cast_le (α := ℝ).mp this
            omega
          have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
          set lo := Nat.div aaPSSq56 h
          set hi := aaCeilDiv aaPSSq56 l
          have hlo_le : (lo : ℝ) ≤ v⁻¹ * P := by
            have h1 := nat_div_le_R aaPSSq56 h hh_pos
            have h2 : (aaPSSq56 : ℝ) / (h : ℝ) ≤ (aaPSSq56 : ℝ) / (v * P) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hvpos hP) hthi
            have hsq : (aaPSSq56 : ℝ) / (v * P) = v⁻¹ * P := by dsimp only [P]; rw [aaPSSq56_R]; field_simp [ne_of_gt hvpos, hPne]
            rw [hsq] at h2
            exact le_trans h1 h2
          have hhi_ge : v⁻¹ * P ≤ (hi : ℝ) := by
            have h1 := aaCeilDiv_ge aaPSSq56 l hl_pos
            have h2 : (aaPSSq56 : ℝ) / (v * P) ≤ (aaPSSq56 : ℝ) / (l : ℝ) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlR htlo
            have hsq : (aaPSSq56 : ℝ) / (v * P) = v⁻¹ * P := by dsimp only [P]; rw [aaPSSq56_R]; field_simp [ne_of_gt hvpos, hPne]
            rw [hsq] at h2
            exact le_trans h2 h1
          have hlohi : lo ≤ hi := Nat.cast_le (α := ℝ).mp (le_trans hlo_le hhi_ge)
          set mid := Nat.shiftRight (Nat.add lo hi) 1
          have hmid_eq : mid = (lo + hi) / 2 := by dsimp only [mid]; rw [nat_shiftRight_eq_div_pow]; norm_num
          have hmid_le : mid ≤ hi := by rw [hmid_eq]; omega
          have hmid_sub : (mid : ℝ) - (lo : ℝ) ≤ (hi : ℝ) - (mid : ℝ) := by
            have : 2 * mid ≤ lo + hi := by rw [hmid_eq]; omega
            have : 2 * (mid : ℝ) ≤ (lo : ℝ) + (hi : ℝ) := by exact_mod_cast this
            linarith
          refine ⟨hvpos, ?_⟩; rw [aaMem_const_iff]
          change |v⁻¹ * P - (mid : ℝ)| ≤ ((hi - mid : Nat) : ℝ)
          rw [Nat.cast_sub hmid_le, abs_le]; constructor <;> linarith
  | aff c a0 a1 a2 a3 a4 a5 e =>
    simp only [aaInvPos] at hok
    set rad : Nat := Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5)
    change (match aaISub c (Int.ofNat rad), aaIAdd c (Int.ofNat rad) with | Int.ofNat l, Int.ofNat h => _ | _, _ => none) = some U at hok
    cases hlo : aaISub c (Int.ofNat rad) with
    | negSucc _ => rw [hlo] at hok; cases hok
    | ofNat l =>
      simp only [hlo] at hok
      cases hhi : aaIAdd c (Int.ofNat rad) with
      | negSucc _ => simp only [hhi] at hok; cases hok
      | ofNat h =>
        simp only [hhi] at hok
        cases hl0 : Nat.beq l 0 with
        | true => simp only [hl0] at hok; cases hok
        | false =>
          simp only [hl0] at hok; injection hok with hU; subst hU
          have hl_pos : 0 < l := Nat.pos_of_ne_zero (fun hz => by subst hz; simp at hl0)
          have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
          have ⟨htlo', hthi'⟩ := aaMem_interval hu hv
          change ((aaISub c (Int.ofNat rad) : Int) : ℝ) ≤ v * P at htlo'
          change v * P ≤ ((aaIAdd c (Int.ofNat rad) : Int) : ℝ) at hthi'
          have htlo : (l : ℝ) ≤ v * P := by rw [hlo] at htlo'; simpa using htlo'
          have hthi : v * P ≤ (h : ℝ) := by rw [hhi] at hthi'; simpa using hthi'
          set t : ℝ := v * P
          have ht_pos : 0 < t := lt_of_lt_of_le hlR htlo
          have hvpos : 0 < v := (mul_pos_iff_of_pos_right hP).mp ht_pos
          have hlh_nat : l ≤ h := Nat.cast_le (α := ℝ).mp (le_trans htlo hthi)
          have hh_pos : 0 < h := lt_of_lt_of_le hl_pos hlh_nat
          have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh_pos
          set lh : Nat := Nat.add l h
          have hlh_pos : 0 < lh := by dsimp [lh]; omega
          have hlh2_pos : 0 < Nat.mul lh lh := Nat.mul_pos hlh_pos hlh_pos
          set aNeg : Nat := aaCeilDiv aaFourPCube56 (Nat.mul lh lh)
          set aNegR : ℝ := (aNeg : ℝ)
          set s : ℝ := aNegR / (P * P * P)
          have hs_ge : 4 / ((lh : ℝ) * (lh : ℝ)) ≤ s := by
            have h1 := aaCeilDiv_ge aaFourPCube56 (Nat.mul lh lh) hlh2_pos
            rw [aaFourPCube56_R, show ((Nat.mul lh lh : Nat) : ℝ) = (lh : ℝ) * (lh : ℝ) by simp [natMul_eq]] at h1
            have : 4 / ((lh : ℝ) * (lh : ℝ)) ≤ aNegR / (P * P * P) := by
              have hP3 : 0 < P * P * P := by positivity
              have hlh2 : 0 < (lh : ℝ) * (lh : ℝ) := by positivity
              rw [div_le_div_iff₀ hlh2 hP3]
              have := (div_le_iff₀ hlh2).mp h1
              linarith
            exact this
          -- Exact elementary bounds on g(t) = P^2/t + (aNegR / P) * t = P * (1/v + s*t)!
          set g : ℝ → ℝ := fun z => (P * P) / z + (aNegR / P) * z
          have hg_lo : 4 * (P * P) / (lh : ℝ) ≤ g t := by
            have h1 : 4 * (P * P) / (lh : ℝ) ≤ (P * P) / t + (4 * (P * P) / ((lh : ℝ) * (lh : ℝ))) * t := by
              have hsq : 0 ≤ (2 * t - (lh : ℝ)) ^ 2 := sq_nonneg _
              have hlhR : (0 : ℝ) < (lh : ℝ) := by exact_mod_cast hlh_pos
              have hid : (P * P) / t + (4 * (P * P) / ((lh : ℝ) * (lh : ℝ))) * t - 4 * (P * P) / (lh : ℝ) =
                    (P * P) * (2 * t - (lh : ℝ)) ^ 2 / (t * ((lh : ℝ) * (lh : ℝ))) := by
                field_simp [ne_of_gt ht_pos, ne_of_gt hlhR]; ring
              linarith [show 0 ≤ (P * P) * (2 * t - (lh : ℝ)) ^ 2 / (t * ((lh : ℝ) * (lh : ℝ))) by positivity]
            have h2 : (4 * (P * P) / ((lh : ℝ) * (lh : ℝ))) * t ≤ (aNegR / P) * t := by
              have hmul : 4 * (P * P) / ((lh : ℝ) * (lh : ℝ)) ≤ aNegR / P := by
                have := mul_le_mul_of_nonneg_right hs_ge (show 0 ≤ P * P by positivity)
                simpa [s, show aNegR / (P * P * P) * (P * P) = aNegR / P by field_simp [hPne],
                       show 4 / ((lh : ℝ) * (lh : ℝ)) * (P * P) = 4 * (P * P) / ((lh : ℝ) * (lh : ℝ)) by ring] using this
              exact mul_le_mul_of_nonneg_right hmul (le_of_lt ht_pos)
            dsimp only [g]; linarith
          have hg_hi : g t ≤ max (g (l : ℝ)) (g (h : ℝ)) := by
            rcases eq_or_lt_of_le (show (l : ℝ) ≤ (h : ℝ) by exact_mod_cast hlh_nat) with heq | hlt
            · have : t = (l : ℝ) := le_antisymm (heq ▸ hthi) htlo
              rw [this]; exact le_max_left _ _
            · have hconv : ((h : ℝ) - t) * g (l : ℝ) + (t - (l : ℝ)) * g (h : ℝ) - ((h : ℝ) - (l : ℝ)) * g t =
                  (P * P) * ((h : ℝ) - t) * (t - (l : ℝ)) * ((h : ℝ) - (l : ℝ)) / ((l : ℝ) * (h : ℝ) * t) := by
                dsimp only [g]; field_simp [ne_of_gt hlR, ne_of_gt hhR, ne_of_gt ht_pos]; ring
              have hnn : 0 ≤ (P * P) * ((h : ℝ) - t) * (t - (l : ℝ)) * ((h : ℝ) - (l : ℝ)) / ((l : ℝ) * (h : ℝ) * t) := by
                have : 0 ≤ (h : ℝ) - t := by linarith
                have : 0 ≤ t - (l : ℝ) := by linarith
                have : 0 ≤ (h : ℝ) - (l : ℝ) := by linarith
                positivity
              have hlin_le : ((h : ℝ) - t) * g (l : ℝ) + (t - (l : ℝ)) * g (h : ℝ) ≤
                  ((h : ℝ) - (l : ℝ)) * max (g (l : ℝ)) (g (h : ℝ)) := by
                have := mul_le_mul_of_nonneg_left (le_max_left (g (l : ℝ)) (g (h : ℝ))) (show 0 ≤ (h : ℝ) - t by linarith)
                have := mul_le_mul_of_nonneg_left (le_max_right (g (l : ℝ)) (g (h : ℝ))) (show 0 ≤ t - (l : ℝ) by linarith)
                linarith
              have : ((h : ℝ) - (l : ℝ)) * g t ≤ ((h : ℝ) - (l : ℝ)) * max (g (l : ℝ)) (g (h : ℝ)) := by linarith
              exact le_of_mul_le_mul_left this (by linarith)
          set gLo : Nat := Nat.div aaFourPSSq56 lh
          set glHi : Nat := Nat.add (aaCeilDiv aaPSSq56 l) (aaCeilShift56 (Nat.mul aNeg l))
          set ghHi : Nat := Nat.add (aaCeilDiv aaPSSq56 h) (aaCeilShift56 (Nat.mul aNeg h))
          set gHi : Nat := Bool.casesOn (Nat.ble glHi ghHi) glHi ghHi
          have hgLo_le : (gLo : ℝ) ≤ g t := by
            have h1 := nat_div_le_R aaFourPSSq56 lh hlh_pos
            rw [aaFourPSSq56_R] at h1; exact le_trans h1 hg_lo
          have hgl_le : g (l : ℝ) ≤ (glHi : ℝ) := by
            have h1 := aaCeilDiv_ge aaPSSq56 l hl_pos
            have h2 := aaCeilShift56_ge (Nat.mul aNeg l)
            rw [aaPSSq56_R] at h1
            have h2' : (aNegR / P) * (l : ℝ) ≤ (aaCeilShift56 (Nat.mul aNeg l) : ℝ) := by
              have hlhs : (aNegR / P) * (l : ℝ) = ((Nat.mul aNeg l : Nat) : ℝ) / (aaPS56 : ℝ) := by
                simp only [natMul_eq, Nat.cast_mul, aNegR, P]; ring
              rw [hlhs]; exact h2
            have h1' : P * P / (l : ℝ) ≤ (aaCeilDiv aaPSSq56 l : ℝ) := by simpa only [P] using h1
            dsimp only [g, glHi]; simp only [natAdd_eq, Nat.cast_add]; linarith
          have hgh_le : g (h : ℝ) ≤ (ghHi : ℝ) := by
            have h1 := aaCeilDiv_ge aaPSSq56 h hh_pos
            have h2 := aaCeilShift56_ge (Nat.mul aNeg h)
            rw [aaPSSq56_R] at h1
            have h2' : (aNegR / P) * (h : ℝ) ≤ (aaCeilShift56 (Nat.mul aNeg h) : ℝ) := by
              have hlhs : (aNegR / P) * (h : ℝ) = ((Nat.mul aNeg h : Nat) : ℝ) / (aaPS56 : ℝ) := by
                simp only [natMul_eq, Nat.cast_mul, aNegR, P]; ring
              rw [hlhs]; exact h2
            have h1' : P * P / (h : ℝ) ≤ (aaCeilDiv aaPSSq56 h : ℝ) := by simpa only [P] using h1
            dsimp only [g, ghHi]; simp only [natAdd_eq, Nat.cast_add]; linarith
          have hgHi_ge : max (g (l : ℝ)) (g (h : ℝ)) ≤ (gHi : ℝ) := by
            dsimp only [gHi]
            cases hble : Nat.ble glHi ghHi
            · simp only; have : ghHi ≤ glHi := by
                have hnot : ¬ glHi ≤ ghHi := fun hle => by
                  have htr : Nat.ble glHi ghHi = true := by rw [Nat.ble_eq]; exact hle
                  simp [hble] at htr
                omega
              exact max_le hgl_le (le_trans hgh_le (by exact_mod_cast this))
            · simp only; have : glHi ≤ ghHi := by simpa [Nat.ble_eq] using hble
              exact max_le (le_trans hgl_le (by exact_mod_cast this)) hgh_le
          have hg_bounds : (gLo : ℝ) ≤ g t ∧ g t ≤ (gHi : ℝ) := ⟨hgLo_le, le_trans hg_hi hgHi_ge⟩
          have hg_nat : gLo ≤ gHi := Nat.cast_le (α := ℝ).mp (le_trans hg_bounds.1 hg_bounds.2)
          set mid : Nat := Nat.shiftRight (Nat.add gLo gHi) 1
          have hmid_eq : mid = (gLo + gHi) / 2 := by dsimp only [mid]; rw [nat_shiftRight_eq_div_pow]; norm_num
          have hmid_le : mid ≤ gHi := by rw [hmid_eq]; omega
          have hmid_sub : (mid : ℝ) - (gLo : ℝ) ≤ (gHi : ℝ) - (mid : ℝ) := by
            have : 2 * mid ≤ gLo + gHi := by rw [hmid_eq]; omega
            have : 2 * (mid : ℝ) ≤ (gLo : ℝ) + (gHi : ℝ) := by exact_mod_cast this
            linarith
          have hg_mid : |g t - (mid : ℝ)| ≤ ((Nat.sub gHi mid : Nat) : ℝ) := by
            change |g t - (mid : ℝ)| ≤ ((gHi - mid : Nat) : ℝ)
            rw [Nat.cast_sub hmid_le, abs_le]; constructor <;> linarith
          -- Expand v⁻¹ * P = g t + (-aNegR / P) * (c + sum a_i u_i + eps)!
          set aNegI : Int := Int.neg (Int.ofNat aNeg)
          rw [aaMem_aff_iff] at hv
          have hv : |t - ((c : ℝ) + aaLin u a0 a1 a2 a3 a4 a5)| ≤ (e : ℝ) := by dsimp [t, P, aaLin]; convert hv using 2; ring
          set eps : ℝ := t - ((c : ℝ) + aaLin u a0 a1 a2 a3 a4 a5)
          have hinv_eq : v⁻¹ * P = g t + (aNegI : ℝ) / P * ((c : ℝ) + aaLin u a0 a1 a2 a3 a4 a5 + eps) := by
            have h1 : (aNegI : ℝ) = -aNegR := by simp [aNegI, aNegR, intNeg_eq]
            have h2 : (c : ℝ) + aaLin u a0 a1 a2 a3 a4 a5 + eps = t := by dsimp [eps]; ring
            rw [h1, h2]; dsimp only [g, t]; field_simp [ne_of_gt hvpos, hPne]; ring
          have herr_a : ∀ (k : Int) (i : Fin 6), |((aNegI : ℝ) * (k : ℝ)) / P * u i - (aaFloor56 (aaIMul aNegI k) : ℝ) * u i| ≤ 1 := fun k i => by
            have hf : |((aNegI : ℝ) * (k : ℝ)) / P - (aaFloor56 (aaIMul aNegI k) : ℝ)| ≤ 1 := by
              simpa [aaIMul_eq, Int.cast_mul, P] using aaFloor56_err (aaIMul aNegI k)
            rw [show ((aNegI : ℝ) * (k : ℝ)) / P * u i - (aaFloor56 (aaIMul aNegI k) : ℝ) * u i =
              (((aNegI : ℝ) * (k : ℝ)) / P - (aaFloor56 (aaIMul aNegI k) : ℝ)) * u i by ring, abs_mul]
            exact le_trans (mul_le_mul_of_nonneg_right hf (abs_nonneg _)) (by linarith [hu i])
          have hfc : |((aNegI : ℝ) * (c : ℝ)) / P - (aaFloor56 (aaIMul aNegI c) : ℝ)| ≤ 1 := by
            simpa [aaIMul_eq, Int.cast_mul, P] using aaFloor56_err (aaIMul aNegI c)
          have hf0 := herr_a a0 0; have hf1 := herr_a a1 1; have hf2 := herr_a a2 2
          have hf3 := herr_a a3 3; have hf4 := herr_a a4 4; have hf5 := herr_a a5 5
          have heps_err : |(aNegI : ℝ) / P * eps| ≤ (aaCeilShift56 (Nat.mul aNeg e) : ℝ) := by
            rw [show (aNegI : ℝ) / P * eps = (-(aNegR * eps)) / P by simp [aNegI, aNegR, intNeg_eq]; ring,
                abs_div, abs_neg, abs_mul, abs_of_pos hP, abs_of_nonneg (Nat.cast_nonneg aNeg)]
            have h1 : aNegR * |eps| ≤ ((Nat.mul aNeg e : Nat) : ℝ) := by
              simp only [natMul_eq, Nat.cast_mul]
              exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg aNeg)
            exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hP)) (aaCeilShift56_ge _)
          refine ⟨hvpos, ?_⟩
          rw [aaMem_aff_iff]
          change |v⁻¹ * P - ((aaIAdd (Int.ofNat mid) (aaFloor56 (aaIMul aNegI c)) : ℝ) +
            (aaFloor56 (aaIMul aNegI a0) : ℝ) * u 0 + (aaFloor56 (aaIMul aNegI a1) : ℝ) * u 1 +
            (aaFloor56 (aaIMul aNegI a2) : ℝ) * u 2 + (aaFloor56 (aaIMul aNegI a3) : ℝ) * u 3 +
            (aaFloor56 (aaIMul aNegI a4) : ℝ) * u 4 + (aaFloor56 (aaIMul aNegI a5) : ℝ) * u 5)| ≤ _
          rw [show v⁻¹ * P - ((aaIAdd (Int.ofNat mid) (aaFloor56 (aaIMul aNegI c)) : ℝ) +
            (aaFloor56 (aaIMul aNegI a0) : ℝ) * u 0 + (aaFloor56 (aaIMul aNegI a1) : ℝ) * u 1 +
            (aaFloor56 (aaIMul aNegI a2) : ℝ) * u 2 + (aaFloor56 (aaIMul aNegI a3) : ℝ) * u 3 +
            (aaFloor56 (aaIMul aNegI a4) : ℝ) * u 4 + (aaFloor56 (aaIMul aNegI a5) : ℝ) * u 5) =
            (g t - (mid : ℝ)) +
            (((aNegI : ℝ) * (c : ℝ)) / P - (aaFloor56 (aaIMul aNegI c) : ℝ)) +
            (((aNegI : ℝ) * (a0 : ℝ)) / P * u 0 - (aaFloor56 (aaIMul aNegI a0) : ℝ) * u 0) +
            (((aNegI : ℝ) * (a1 : ℝ)) / P * u 1 - (aaFloor56 (aaIMul aNegI a1) : ℝ) * u 1) +
            (((aNegI : ℝ) * (a2 : ℝ)) / P * u 2 - (aaFloor56 (aaIMul aNegI a2) : ℝ) * u 2) +
            (((aNegI : ℝ) * (a3 : ℝ)) / P * u 3 - (aaFloor56 (aaIMul aNegI a3) : ℝ) * u 3) +
            (((aNegI : ℝ) * (a4 : ℝ)) / P * u 4 - (aaFloor56 (aaIMul aNegI a4) : ℝ) * u 4) +
            (((aNegI : ℝ) * (a5 : ℝ)) / P * u 5 - (aaFloor56 (aaIMul aNegI a5) : ℝ) * u 5) +
            (aNegI : ℝ) / P * eps by
              rw [hinv_eq]; simp [aaIAdd, aaIAdd_eq, Int.cast_add, aaLin]; ring]
          rw [show ((Nat.add (Nat.add (Nat.sub gHi mid) 7) (aaCeilShift56 (Nat.mul aNeg e)) : Nat) : ℝ) = ((Nat.sub gHi mid : Nat) : ℝ) + 7 + (aaCeilShift56 (Nat.mul aNeg e) : ℝ) by simp only [natAdd_eq]; push_cast; rfl]
          rw [abs_le] at hg_mid hfc hf0 hf1 hf2 hf3 hf4 hf5 heps_err ⊢
          constructor <;> linarith

/-! ## 5. Algebraic Equivalence & Full `WingAA1Core` Soundness -/

private theorem oxD2WingTarget_eq_simp (cfg : OxDebtCfg) (x : Fin 6 → ℝ)
    (h1 : cfg.lmMask 1 = true) (h2 : cfg.lmMask 2 = true)
    (h4 : cfg.lmMask 4 = true) (h5 : cfg.lmMask 5 = true) :
    let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
    let negG : ℝ := -gR
    let ng0 : ℝ := gchi0R * negG
    let dc1 : ℝ := gchi1R * negG
    let twoDc1 : ℝ := dc1 + dc1
    let cm : ℝ := (4 * mm1 / Real.pi) * negG
    let cB : ℝ := (qrVal cfg.cB : ℝ)
    let ng0B : ℝ := ng0 + cB
    let cmB : ℝ := cm + cB
    let cVol : ℝ := gR / 12
    let x0 := x 0 * x 0; let x1 := x 1 * x 1; let x2 := x 2 * x 2
    let x3 := x 3 * x 3; let x4 := x 4 * x 4; let x5 := x 5 * x 5
    let S := x0 + x1 + x2 + (x3 + x4 + x5)
    let t18 := x1 + x2 - x3; let t22 := x0 + x2 - x4; let t26 := x0 + x1 - x5
    let D := (x0 * 4) * (x1 * x2) - x0 * (t18 * t18) - x1 * (t22 * t22) - x2 * (t26 * t26) + (t18 * t22) * t26
    let dX0 := (x5 - x4) * (x2 - x1) + x3 * (S - x3 * 2 - x0 * 3)
    let dX1 := (x3 - x5) * (x0 - x2) + x4 * (S - x4 * 2 - x1 * 3)
    let dX2 := (x3 - x4) * (x0 - x1) + x5 * (S - x5 * 2 - x2 * 3)
    let dX3 := (x4 - x2) * (x1 - x5) + x0 * (S - x0 * 2 - x3 * 3)
    let dX5 := (x3 - x1) * (x0 - x4) + x2 * (S - x2 * 2 - x5 * 3)
    let Ua := (x 1 + x 0 + x 5) * (x 1 + x 0 - x 5) * ((x 1 + x 5 - x 0) * (x 0 + x 5 - x 1))
    let Ub := (x 1 + x 2 + x 3) * (x 1 + x 2 - x 3) * ((x 1 + x 3 - x 2) * (x 2 + x 3 - x 1))
    let c1 := ng0 + x 1 * dc1
    let cm2_0 := if cfg.lmMask 0 then ng0B - x 0 * dc1 else cmB - x 0 * twoDc1
    let cd0 := if cfg.lmMask 0 then ng0 * (x 1 - x 0) + cB * x 1 else cmB * x 1 - c1 * x 0
    let cm2_2 := ng0 - x 2 * dc1; let cd2 := ng0 * (x 1 - x 2)
    let cm2_3 := if cfg.lmMask 3 then ng0 - x 3 * dc1 else cm - x 3 * twoDc1
    let cd3 := if cfg.lmMask 3 then ng0 * (x 1 - x 3) else cm * x 1 - c1 * x 3
    let cm2_4 := ng0 - x 4 * dc1; let cd4 := ng0 * (x 1 - x 4)
    let cm2_5 := ng0 - x 5 * dc1; let cd5 := ng0 * (x 1 - x 5)
    let termA := (cd0 * x 0 * dX2 + cd5 * x 5 * dX3) * Ua⁻¹
    let termB := (cd2 * x 2 * dX0 + cd3 * x 3 * dX5) * Ub⁻¹
    let alg1 := x 1 * dX1 * cVol + (cd4 * x 4 - termA - termB) * 2
    let twoY1 := x 1 * 2
    let ddX0 := twoY1 * (x3 + x4 - x5); let ddX1 := x 1 * x4 * (-4)
    let ddX2 := twoY1 * (x5 + x4 - x3); let ddX3 := twoY1 * (x0 + x4 - x2); let ddX5 := twoY1 * (x2 + x4 - x0)
    let fourY1 := x 1 * 4
    let dUa := fourY1 * (x0 + x5 - x1); let dUb := fourY1 * (x2 + x3 - x1)
    let mDnA := x 0 * (cm2_0 * dX2 + cd0 * ddX2) + x 5 * (cm2_5 * dX3 + cd5 * ddX3)
    let mDnB := x 2 * (cm2_2 * dX0 + cd2 * ddX0) + x 3 * (cm2_3 * dX5 + cd3 * ddX5)
    let mAlg1 := (dX1 + x 1 * ddX1) * cVol + (cm2_4 * x 4 - (mDnA - termA * dUa) * Ua⁻¹ - (mDnB - termB * dUb) * Ub⁻¹) * 2
    oxD2WingTarget cfg x = alg1 * (x 1 * dX1 * D⁻¹) - mAlg1 := by
  dsimp only
  have hD : (x 0 * x 0 * 4) * (x 1 * x 1 * (x 2 * x 2)) - x 0 * x 0 * ((x 1 * x 1 + x 2 * x 2 - x 3 * x 3) * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3)) -
      x 1 * x 1 * ((x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4)) -
      x 2 * x 2 * ((x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)) +
      (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) = deltaXY x := by
    unfold deltaXY deltaX; ring
  have hd0 : (x 5 * x 5 - x 4 * x 4) * (x 2 * x 2 - x 1 * x 1) +
      x 3 * x 3 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) - x 3 * x 3 * 2 - x 0 * x 0 * 3) = dXPartY 0 x := by
    simp only [dXPartY]; unfold g4dDX1; ring
  have hd1 : (x 3 * x 3 - x 5 * x 5) * (x 0 * x 0 - x 2 * x 2) +
      x 4 * x 4 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) - x 4 * x 4 * 2 - x 1 * x 1 * 3) = dXPartY 1 x := by
    simp only [dXPartY]; unfold g4dDX2; ring
  have hd2 : (x 3 * x 3 - x 4 * x 4) * (x 0 * x 0 - x 1 * x 1) +
      x 5 * x 5 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) - x 5 * x 5 * 2 - x 2 * x 2 * 3) = dXPartY 2 x := by
    simp only [dXPartY]; unfold g4dDX3; ring
  have hd3 : (x 4 * x 4 - x 2 * x 2) * (x 1 * x 1 - x 5 * x 5) +
      x 0 * x 0 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) - x 0 * x 0 * 2 - x 3 * x 3 * 3) = dXPartY 3 x := by
    simp only [dXPartY]; unfold deltaX4; ring
  have hd5 : (x 3 * x 3 - x 1 * x 1) * (x 0 * x 0 - x 4 * x 4) +
      x 2 * x 2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) - x 2 * x 2 * 2 - x 5 * x 5 * 3) = dXPartY 5 x := by
    simp only [dXPartY]; unfold g4dDX6; ring
  have hUa : (x 1 + x 0 + x 5) * (x 1 + x 0 - x 5) * ((x 1 + x 5 - x 0) * (x 0 + x 5 - x 1)) =
      upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) := upsX_sq_heron (x 1) (x 0) (x 5)
  have hUb : (x 1 + x 2 + x 3) * (x 1 + x 2 - x 3) * ((x 1 + x 3 - x 2) * (x 2 + x 3 - x 1)) =
      upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) := upsX_sq_heron (x 1) (x 2) (x 3)
  rw [hD, hd0, hd1, hd2, hd3, hd5, hUa, hUb]
  unfold oxD2WingTarget oxDerivAlg2 oxDerivCoef
  simp only [h1, h2, h4, h5, show (1:Fin 6) ≠ 0 by decide, show (2:Fin 6) ≠ 0 by decide,
    show (3:Fin 6) ≠ 0 by decide, show (4:Fin 6) ≠ 0 by decide, show (5:Fin 6) ≠ 0 by decide, ↓reduceIte]
  cases cfg.lmMask 0 <;> cases cfg.lmMask 3 <;> cases cfg.gHalf <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem packWingAA1Cfg_sound (u : Fin 6 → ℝ) (hu : ∀ i : Fin 6, |u i| ≤ 1)
    (cfg : OxDebtCfg) (hok : (packWingAA1Cfg cfg).lmWingsOk = true) :
    let p := packWingAA1Cfg cfg
    let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
    let negG : ℝ := -gR
    cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true ∧
    p.lm0 = cfg.lmMask 0 ∧ p.lm3 = cfg.lmMask 3 ∧
    aaMem u p.ng0 (gchi0R * negG) ∧
    aaMem u p.dc1 (gchi1R * negG) ∧
    aaMem u p.twoDc1 (gchi1R * negG + gchi1R * negG) ∧
    aaMem u p.cm ((4 * mm1 / Real.pi) * negG) ∧
    aaMem u p.cB (qrVal cfg.cB : ℝ) ∧
    aaMem u p.ng0B (gchi0R * negG + (qrVal cfg.cB : ℝ)) ∧
    aaMem u p.cmB ((4 * mm1 / Real.pi) * negG + (qrVal cfg.cB : ℝ)) ∧
    aaMem u p.cVol (gR / 12) := by
  dsimp only [packWingAA1Cfg] at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have hnegG : aaMem u (Bool.casesOn cfg.gHalf aaNegOne aaNegHalf) (-(if cfg.gHalf then (1:ℝ)/2 else 1)) := by
    cases cfg.gHalf
    · simpa using aaMem_negOne u
    · simpa using aaMem_negHalf u
  have hng0 := aaMem_mul hu (aaMem_Gchi0 u) hnegG
  have hdc1 := aaMem_mul hu (aaMem_Gchi1 u) hnegG
  have hcm := aaMem_mul hu (aaMem_4Mm1Pi u) hnegG
  have hcB := aaMem_packQR u cfg.cB
  have hcVol : aaMem u (aaPackQR (Bool.casesOn cfg.gHalf ⟨1, 11⟩ ⟨1, 23⟩))
      ((if cfg.gHalf then (1:ℝ)/2 else 1) / 12) := by
    cases cfg.gHalf
    · convert aaMem_packQR u ⟨1, 11⟩ using 1; norm_num [qrVal]
    · convert aaMem_packQR u ⟨1, 23⟩ using 1; norm_num [qrVal]
  exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2, rfl, rfl, hng0, hdc1, aaMem_add hdc1 hdc1, hcm, hcB,
    aaMem_add hng0 hcB, aaMem_add hcm hcB, hcVol⟩

private theorem evalD2WingAA1_sound (cfg : OxDebtCfg) (b : CBox6) (r : AA6)
    (hlm : (packWingAA1Cfg cfg).lmWingsOk = true)
    (heval : evalD2WingAA1 (packWingAA1Cfg cfg) b = some r)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    aaMem (boxU b x) r (oxD2WingTarget cfg x) := by
  set u := boxU b x
  have hu : ∀ i : Fin 6, |u i| ≤ 1 := fun i => (boxU_spec hx i).1
  set p := packWingAA1Cfg cfg
  obtain ⟨h1, h2, h4, h5, hlm0, hlm3, hng0, hdc1, htwoDc1, hcm, hcB, hng0B, hcmB, hcVol⟩ :=
    packWingAA1Cfg_sound u hu cfg hlm
  have hy : ∀ i : Fin 6, aaMem u (aaVar i.val (b.lo i) (b.hi i)) (x i) := aaMem_var hx
  have hsq : ∀ i : Fin 6, aaMem u (aaSqrVar i.val (b.lo i) (b.hi i)) (x i * x i) := aaMem_sqrVar hx
  have hy0 : aaMem u (aaVar 0 (b.lo 0) (b.hi 0)) (x 0) := hy 0
  have hy1 : aaMem u (aaVar 1 (b.lo 1) (b.hi 1)) (x 1) := hy 1
  have hy2 : aaMem u (aaVar 2 (b.lo 2) (b.hi 2)) (x 2) := hy 2
  have hy3 : aaMem u (aaVar 3 (b.lo 3) (b.hi 3)) (x 3) := hy 3
  have hy4 : aaMem u (aaVar 4 (b.lo 4) (b.hi 4)) (x 4) := hy 4
  have hy5 : aaMem u (aaVar 5 (b.lo 5) (b.hi 5)) (x 5) := hy 5
  have hx0 : aaMem u (aaSqrVar 0 (b.lo 0) (b.hi 0)) (x 0 * x 0) := hsq 0
  have hx1 : aaMem u (aaSqrVar 1 (b.lo 1) (b.hi 1)) (x 1 * x 1) := hsq 1
  have hx2 : aaMem u (aaSqrVar 2 (b.lo 2) (b.hi 2)) (x 2 * x 2) := hsq 2
  have hx3 : aaMem u (aaSqrVar 3 (b.lo 3) (b.hi 3)) (x 3 * x 3) := hsq 3
  have hx4 : aaMem u (aaSqrVar 4 (b.lo 4) (b.hi 4)) (x 4 * x 4) := hsq 4
  have hx5 : aaMem u (aaSqrVar 5 (b.lo 5) (b.hi 5)) (x 5 * x 5) := hsq 5
  have hc2 := aaMem_two u; have hc3 := aaMem_three u; have hc4 := aaMem_four u; have hcM4 := aaMem_negFour u
  have ht18 := aaMem_sub (aaMem_add hx1 hx2) hx3
  have ht22 := aaMem_sub (aaMem_add hx0 hx2) hx4
  have ht25 := aaMem_add hx0 hx1
  have ht26 := aaMem_sub ht25 hx5
  have hd31 := aaMem_mul hu (aaMem_mul hu hx0 hc4) (aaMem_mul hu hx1 hx2)
  have hD := aaMem_add (aaMem_sub (aaMem_sub (aaMem_sub hd31 (aaMem_mul hu hx0 (aaMem_mul hu ht18 ht18)))
    (aaMem_mul hu hx1 (aaMem_mul hu ht22 ht22))) (aaMem_mul hu hx2 (aaMem_mul hu ht26 ht26)))
    (aaMem_mul hu (aaMem_mul hu ht18 ht22) ht26)
  have hS := aaMem_add (aaMem_add ht25 hx2) (aaMem_add (aaMem_add hx3 hx4) hx5)
  have hdX0 := aaMem_add (aaMem_mul hu (aaMem_sub hx5 hx4) (aaMem_sub hx2 hx1))
    (aaMem_mul hu hx3 (aaMem_sub (aaMem_sub hS (aaMem_mul hu hx3 hc2)) (aaMem_mul hu hx0 hc3)))
  have hdX1 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx5) (aaMem_sub hx0 hx2))
    (aaMem_mul hu hx4 (aaMem_sub (aaMem_sub hS (aaMem_mul hu hx4 hc2)) (aaMem_mul hu hx1 hc3)))
  have hdX2 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx4) (aaMem_sub hx0 hx1))
    (aaMem_mul hu hx5 (aaMem_sub (aaMem_sub hS (aaMem_mul hu hx5 hc2)) (aaMem_mul hu hx2 hc3)))
  have hdX3 := aaMem_add (aaMem_mul hu (aaMem_sub hx4 hx2) (aaMem_sub hx1 hx5))
    (aaMem_mul hu hx0 (aaMem_sub (aaMem_sub hS (aaMem_mul hu hx0 hc2)) (aaMem_mul hu hx3 hc3)))
  have hdX5 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx1) (aaMem_sub hx0 hx4))
    (aaMem_mul hu hx2 (aaMem_sub (aaMem_sub hS (aaMem_mul hu hx2 hc2)) (aaMem_mul hu hx5 hc3)))
  have habA := aaMem_add hy1 hy0; have hacA := aaMem_add hy1 hy5; have hbcA := aaMem_add hy0 hy5
  have hUa := aaMem_mul hu (aaMem_mul hu (aaMem_add habA hy5) (aaMem_sub habA hy5))
    (aaMem_mul hu (aaMem_sub hacA hy0) (aaMem_sub hbcA hy1))
  have habB := aaMem_add hy1 hy2; have hacB := aaMem_add hy1 hy3; have hbcB := aaMem_add hy2 hy3
  have hUb := aaMem_mul hu (aaMem_mul hu (aaMem_add habB hy3) (aaMem_sub habB hy3))
    (aaMem_mul hu (aaMem_sub hacB hy2) (aaMem_sub hbcB hy1))
  unfold evalD2WingAA1 at heval; dsimp only at heval
  cases hiUa : aaInvPos (aaMul (aaMul (aaAdd (aaAdd (aaVar 1 (b.lo 1) (b.hi 1)) (aaVar 0 (b.lo 0) (b.hi 0))) (aaVar 5 (b.lo 5) (b.hi 5)))
      (aaSub (aaAdd (aaVar 1 (b.lo 1) (b.hi 1)) (aaVar 0 (b.lo 0) (b.hi 0))) (aaVar 5 (b.lo 5) (b.hi 5))))
      (aaMul (aaSub (aaAdd (aaVar 1 (b.lo 1) (b.hi 1)) (aaVar 5 (b.lo 5) (b.hi 5))) (aaVar 0 (b.lo 0) (b.hi 0)))
      (aaSub (aaAdd (aaVar 0 (b.lo 0) (b.hi 0)) (aaVar 5 (b.lo 5) (b.hi 5))) (aaVar 1 (b.lo 1) (b.hi 1))))) with
  | none => rw [hiUa] at heval; cases heval
  | some invUa =>
    cases hiUb : aaInvPos (aaMul (aaMul (aaAdd (aaAdd (aaVar 1 (b.lo 1) (b.hi 1)) (aaVar 2 (b.lo 2) (b.hi 2))) (aaVar 3 (b.lo 3) (b.hi 3)))
        (aaSub (aaAdd (aaVar 1 (b.lo 1) (b.hi 1)) (aaVar 2 (b.lo 2) (b.hi 2))) (aaVar 3 (b.lo 3) (b.hi 3))))
        (aaMul (aaSub (aaAdd (aaVar 1 (b.lo 1) (b.hi 1)) (aaVar 3 (b.lo 3) (b.hi 3))) (aaVar 2 (b.lo 2) (b.hi 2)))
        (aaSub (aaAdd (aaVar 2 (b.lo 2) (b.hi 2)) (aaVar 3 (b.lo 3) (b.hi 3))) (aaVar 1 (b.lo 1) (b.hi 1))))) with
    | none => rw [hiUa, hiUb] at heval; cases heval
    | some invUb =>
      rw [hiUa, hiUb] at heval
      cases hiD : aaInvPos _ with
      | none => rw [hiD] at heval; cases heval
      | some invD =>
        rw [hiD] at heval; injection heval with hr; subst hr
        have hinvUa := (aaMem_invPos hu hiUa hUa).2
        have hinvUb := (aaMem_invPos hu hiUb hUb).2
        have hinvD := (aaMem_invPos hu hiD hD).2
        have hc1 := aaMem_add hng0 (aaMem_mul hu hy1 hdc1)
        have hcm2_0 : aaMem u (Bool.casesOn p.lm0 (aaSub p.cmB (aaMul (aaVar 0 (b.lo 0) (b.hi 0)) p.twoDc1))
            (aaSub p.ng0B (aaMul (aaVar 0 (b.lo 0) (b.hi 0)) p.dc1)))
            (if cfg.lmMask 0 then (gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) + (qrVal cfg.cB : ℝ)) - x 0 * (gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1))
             else ((4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1) + (qrVal cfg.cB : ℝ)) - x 0 * (gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1) + gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1))) := by
          rw [hlm0]; cases cfg.lmMask 0
          · exact aaMem_sub hcmB (aaMem_mul hu hy0 htwoDc1)
          · exact aaMem_sub hng0B (aaMem_mul hu hy0 hdc1)
        have hcd0 : aaMem u (Bool.casesOn p.lm0 (aaSub (aaMul p.cmB (aaVar 1 (b.lo 1) (b.hi 1))) (aaMul (aaAdd p.ng0 (aaMul (aaVar 1 (b.lo 1) (b.hi 1)) p.dc1)) (aaVar 0 (b.lo 0) (b.hi 0))))
            (aaAdd (aaMul p.ng0 (aaSub (aaVar 1 (b.lo 1) (b.hi 1)) (aaVar 0 (b.lo 0) (b.hi 0)))) (aaMul p.cB (aaVar 1 (b.lo 1) (b.hi 1)))))
            (if cfg.lmMask 0 then gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) * (x 1 - x 0) + (qrVal cfg.cB : ℝ) * x 1
             else ((4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1) + (qrVal cfg.cB : ℝ)) * x 1 -
               (gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) + x 1 * (gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1))) * x 0) := by
          rw [hlm0]; cases cfg.lmMask 0
          · exact aaMem_sub (aaMem_mul hu hcmB hy1) (aaMem_mul hu hc1 hy0)
          · exact aaMem_add (aaMem_mul hu hng0 (aaMem_sub hy1 hy0)) (aaMem_mul hu hcB hy1)
        have hcm2_2 := aaMem_sub hng0 (aaMem_mul hu hy2 hdc1)
        have hcd2 := aaMem_mul hu hng0 (aaMem_sub hy1 hy2)
        have hcm2_3 : aaMem u (Bool.casesOn p.lm3 (aaSub p.cm (aaMul (aaVar 3 (b.lo 3) (b.hi 3)) p.twoDc1))
            (aaSub p.ng0 (aaMul (aaVar 3 (b.lo 3) (b.hi 3)) p.dc1)))
            (if cfg.lmMask 3 then gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) - x 3 * (gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1))
             else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1) - x 3 * (gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1) + gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1))) := by
          rw [hlm3]; cases cfg.lmMask 3
          · exact aaMem_sub hcm (aaMem_mul hu hy3 htwoDc1)
          · exact aaMem_sub hng0 (aaMem_mul hu hy3 hdc1)
        have hcd3 : aaMem u (Bool.casesOn p.lm3 (aaSub (aaMul p.cm (aaVar 1 (b.lo 1) (b.hi 1))) (aaMul (aaAdd p.ng0 (aaMul (aaVar 1 (b.lo 1) (b.hi 1)) p.dc1)) (aaVar 3 (b.lo 3) (b.hi 3))))
            (aaMul p.ng0 (aaSub (aaVar 1 (b.lo 1) (b.hi 1)) (aaVar 3 (b.lo 3) (b.hi 3)))))
            (if cfg.lmMask 3 then gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) * (x 1 - x 3)
             else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1) * x 1 -
               (gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) + x 1 * (gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1))) * x 3) := by
          rw [hlm3]; cases cfg.lmMask 3
          · exact aaMem_sub (aaMem_mul hu hcm hy1) (aaMem_mul hu hc1 hy3)
          · exact aaMem_mul hu hng0 (aaMem_sub hy1 hy3)
        have hcm2_4 := aaMem_sub hng0 (aaMem_mul hu hy4 hdc1)
        have hcd4 := aaMem_mul hu hng0 (aaMem_sub hy1 hy4)
        have hcm2_5 := aaMem_sub hng0 (aaMem_mul hu hy5 hdc1)
        have hcd5 := aaMem_mul hu hng0 (aaMem_sub hy1 hy5)
        have hopp := aaMem_mul hu hcd4 hy4
        have hnumA := aaMem_add (aaMem_mul hu (aaMem_mul hu hcd0 hy0) hdX2) (aaMem_mul hu (aaMem_mul hu hcd5 hy5) hdX3)
        have htermA := aaMem_mul hu hnumA hinvUa
        have hnumB := aaMem_add (aaMem_mul hu (aaMem_mul hu hcd2 hy2) hdX0) (aaMem_mul hu (aaMem_mul hu hcd3 hy3) hdX5)
        have htermB := aaMem_mul hu hnumB hinvUb
        have halg1 := aaMem_add (aaMem_mul hu (aaMem_mul hu hy1 hdX1) hcVol)
          (aaMem_mul hu (aaMem_sub (aaMem_sub hopp htermA) htermB) hc2)
        have htwoY1 := aaMem_mul hu hy1 hc2
        have hddX0 := aaMem_mul hu htwoY1 (aaMem_sub (aaMem_add hx3 hx4) hx5)
        have hddX1 := aaMem_mul hu (aaMem_mul hu hy1 hx4) hcM4
        have hddX2 := aaMem_mul hu htwoY1 (aaMem_sub (aaMem_add hx5 hx4) hx3)
        have hddX3 := aaMem_mul hu htwoY1 (aaMem_sub (aaMem_add hx0 hx4) hx2)
        have hddX5 := aaMem_mul hu htwoY1 (aaMem_sub (aaMem_add hx2 hx4) hx0)
        have hfourY1 := aaMem_mul hu hy1 hc4
        have hdUa := aaMem_mul hu hfourY1 (aaMem_sub (aaMem_add hx0 hx5) hx1)
        have hdUb := aaMem_mul hu hfourY1 (aaMem_sub (aaMem_add hx2 hx3) hx1)
        have hmOpp := aaMem_mul hu hcm2_4 hy4
        have hmDnA := aaMem_add (aaMem_mul hu hy0 (aaMem_add (aaMem_mul hu hcm2_0 hdX2) (aaMem_mul hu hcd0 hddX2)))
          (aaMem_mul hu hy5 (aaMem_add (aaMem_mul hu hcm2_5 hdX3) (aaMem_mul hu hcd5 hddX3)))
        have hmDnB := aaMem_add (aaMem_mul hu hy2 (aaMem_add (aaMem_mul hu hcm2_2 hdX0) (aaMem_mul hu hcd2 hddX0)))
          (aaMem_mul hu hy3 (aaMem_add (aaMem_mul hu hcm2_3 hdX5) (aaMem_mul hu hcd3 hddX5)))
        have hmDTermA := aaMem_mul hu (aaMem_sub hmDnA (aaMem_mul hu htermA hdUa)) hinvUa
        have hmDTermB := aaMem_mul hu (aaMem_sub hmDnB (aaMem_mul hu htermB hdUb)) hinvUb
        have hmAlg1 := aaMem_add (aaMem_mul hu (aaMem_add hdX1 (aaMem_mul hu hy1 hddX1)) hcVol)
          (aaMem_mul hu (aaMem_sub (aaMem_sub hmOpp hmDTermA) hmDTermB) hc2)
        have hres := aaMem_sub (aaMem_mul hu halg1 (aaMem_mul hu (aaMem_mul hu hy1 hdX1) hinvD)) hmAlg1
        rw [oxD2WingTarget_eq_simp cfg x h1 h2 h4 h5]
        exact hres

private theorem box_split_mem {b : CBox6} (dim : Fin 6) (mid : QR) {x : Fin 6 → ℝ}
    (hx : (tBox b).mem x) :
    (tBox (boxSplitLeft b dim mid)).mem x ∨ (tBox (boxSplitRight b dim mid)).mem x := by
  by_cases hle : x dim ≤ (qrVal mid : ℝ)
  · left; intro i; by_cases hi : i = dim
    · subst hi; simp only [tBox, boxSplitLeft, ↓reduceIte]; exact ⟨(hx i).1, hle⟩
    · simp only [tBox, boxSplitLeft, hi, ↓reduceIte]; exact hx i
  · right; intro i; by_cases hi : i = dim
    · subst hi; simp only [tBox, boxSplitRight, ↓reduceIte]; exact ⟨le_of_not_ge hle, (hx i).2⟩
    · simp only [tBox, boxSplitRight, hi, ↓reduceIte]; exact hx i

theorem checkD2WingBoxAA1Depth_sound (cfg : OxDebtCfg)
    (hlm : (packWingAA1Cfg cfg).lmWingsOk = true) :
    ∀ (d : Nat) (b : CBox6), checkD2WingBoxAA1Depth (packWingAA1Cfg cfg) d b = true →
      ∀ x, (tBox b).mem x → 0 < oxD2WingTarget cfg x
  | 0, b, hchk, x, hx => by
      unfold checkD2WingBoxAA1Depth at hchk
      cases hr : evalD2WingAA1 (packWingAA1Cfg cfg) b with
      | none => simp [hr] at hchk
      | some r =>
          simp only [hr] at hchk
          exact aaPosB_pos (fun i => (boxU_spec hx i).1) (evalD2WingAA1_sound cfg b r hlm hr hx) hchk
  | d + 1, b, hchk, x, hx => by
      unfold checkD2WingBoxAA1Depth at hchk
      cases hr : evalD2WingAA1 (packWingAA1Cfg cfg) b with
      | none =>
          simp only [hr, Bool.and_eq_true] at hchk
          rcases box_split_mem (pickSplitDimAA none b) (qrMid (b.lo (pickSplitDimAA none b)) (b.hi (pickSplitDimAA none b))) hx with hl | hr'
          · exact checkD2WingBoxAA1Depth_sound cfg hlm d _ hchk.1 x hl
          · exact checkD2WingBoxAA1Depth_sound cfg hlm d _ hchk.2 x hr'
      | some r =>
          simp only [hr] at hchk
          by_cases hpos : aaPosB r = true
          · exact aaPosB_pos (fun i => (boxU_spec hx i).1) (evalD2WingAA1_sound cfg b r hlm hr hx) hpos
          · simp only [hpos, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
            rcases box_split_mem (pickSplitDimAA (some r) b)
                (qrMid (b.lo (pickSplitDimAA (some r) b)) (b.hi (pickSplitDimAA (some r) b))) hx with hl | hr'
            · exact checkD2WingBoxAA1Depth_sound cfg hlm d _ hchk.1 x hl
            · exact checkD2WingBoxAA1Depth_sound cfg hlm d _ hchk.2 x hr'

theorem checkD2WingLeafAA1_sound {cfg : OxDebtCfg} {root : CBox6} {lf : LeafD2}
    (hchk : checkD2WingLeafAA1 (packWingAA1Cfg cfg) root lf = true) :
    ∀ x, (tBox (CBox6.mk lf.lo lf.hi)).mem x → 0 < oxD2WingTarget cfg x := by
  unfold checkD2WingLeafAA1 at hchk
  simp only [Bool.and_eq_true] at hchk
  exact checkD2WingBoxAA1Depth_sound cfg hchk.1.1.1 4 ⟨lf.lo, lf.hi⟩ hchk.2

/-- Exact drop-in replacement for `FlatJet56.oxD2Wing_pos_of_flat56`! -/
theorem oxD2Wing_pos_of_aa1 (cfg : OxDebtCfg) (root : CBox6)
    (batches : List (List LeafD2)) (tree : CompactTree)
    (hbatches : ∀ b ∈ batches, checkD2WingBatchAA1 cfg root b = true)
    (htree : checkPlainTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root tree = true) :
    ∀ x, (tBox root).mem x → 0 < oxD2WingTarget cfg x := by
  have hcert : ∀ idx (h : idx < ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray).size),
      ∀ x, (tBox (((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx])).mem x →
        0 < oxD2WingTarget cfg x := by
    intro idx hlt x hx
    have hmem : ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx] ∈
        batches.flatten.map (fun lf => CBox6.mk lf.lo lf.hi) := by simp
    obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
    obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
    have hb_ok := ((Bool.and_eq_true _ _).mp (hbatches b hb_mem)).2
    rw [← hbox_eq] at hx
    exact checkD2WingLeafAA1_sound (List.all_eq_true.mp hb_ok lf hlf_b) x hx
  exact checkPlainTree_sound_gen _ _ hcert tree root htree

end Kepler.Nli.OxCompact.Masters
