/-
Kepler.Nli.Engines.LpCompact.AnalyticLpSoundBase — Mathlib Soundness Base for `AnalyticLpCore`.

Reuses `FlatCoreV2Sound` and `OxCompact.Partial2` directly (zero dependency on `RestCompact`).
Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Engines.LpCompact.AnalyticLpCore
public import Kepler.Nli.Engines.LpCompact.FlatCoreV2Sound
public import Kepler.Nli.Engines.LpCompact.FlatCoreSoundBase

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB tBox qrToQ qrToQ_def)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact.V2Sound
open Filter
open scoped Topology BigOperators

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-! ## 1. `AEncl` Invariant & `SActiveEncl` Bridge -/

structure AEncl (b : CBox6) (f : (Fin 6 → ℝ) → ℝ) (A : AJ) : Prop where
  valid : boxValidB b.lo b.hi = true
  diff2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f x
  v_mem : siMem A.v (f (boxMidV2 b))
  g_mem : ∀ i : Fin 6, siMem (afgGet A.g i) (partial1 i f (boxMidV2 b))
  e_mem : ∀ i j : Fin 6, ∀ ξ, boxMemV2 b ξ → siMem (afhGet A.h i j) (partial2 j i f ξ)

theorem afhGet_comm (h : AFH) (i j : Fin 6) : afhGet h j i = afhGet h i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem AEncl.mid_mem {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (h : AEncl b f A) :
    boxMemV2 b (boxMidV2 b) :=
  sBoxOk_mid_mem (mkSBox56_ok h.valid)

theorem AEncl.toSActiveEncl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (h : AEncl b f A) :
    SActiveEncl (mkSBox56 b) b f (ajToSJet (mkSBox56 b) A) where
  diff2 := h.diff2
  v_mem := h.v_mem
  g_mem := fun i _ => by
    have hg := h.g_mem i
    fin_cases i <;> simpa [ajToSJet, SJet56.getG, SVec6.get, afgGet] using hg
  e_mem := fun i j hi hj ξ hξ => by
    have he := h.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;>
      (simp only [SBoxA.get] at hi hj
       simp only [ajToSJet, SJet56.getE, SHess6.get, afhGet,
         hi, hj, ↓reduceIte, Option.getD_some] at he ⊢; exact he)
  const_ok := fun _ hc => by cases hc
  lin_ok := fun _ _ hc => by cases hc
  hess_rows := fun _ _ _ hc => by
    injection hc with _ _ he; subst he
    exact ⟨fun ha3 => by simp [ha3], fun ha4 => by simp [ha4], fun ha5 => by simp [ha5]⟩

/-! ## 2. Exact `SI` Constants & Kernel Bridges -/

private theorem pS56_eq_pSNat56_L : (pS56 : ℝ) = (pSNat56 : ℝ) := by norm_num [pS56, pSNat56]

theorem lPi2_mem : siMem lPi2 (Real.pi / 2) := by
  obtain ⟨hm1, hm2⟩ := OxCompact.pi_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [lPi2, halfPiLo56, pSNat56]; linarith, by norm_num [lPi2, halfPiHi56, pSNat56]; linarith⟩

theorem lPi4_mem : siMem lPi4 (Real.pi / 4) := by
  obtain ⟨hm1, hm2⟩ := OxCompact.pi_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [lPi4, qtrPiLo56, pSNat56]; linarith, by norm_num [lPi4, qtrPiHi56, pSNat56]; linarith⟩

theorem lSol0_mem : siMem lSol0 sol0 := by
  obtain ⟨hm1, hm2⟩ := OxCompact.sol0_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [lSol0, pSNat56]; linarith, by norm_num [lSol0, pSNat56]; linarith⟩

theorem lRhoSlope_mem : siMem lRhoSlope ((25 / 13 : ℝ) * const1) := by
  have hm1 : (((35095931 : ℚ) / ((199999999 : ℕ) + 1) : ℚ) : ℝ) ≤ const1 := mem_qConst1.1
  have hm2 : const1 ≤ (((175479657 : ℚ) / ((999999999 : ℕ) + 1) : ℚ) : ℝ) := mem_qConst1.2
  push_cast at hm1 hm2
  exact ⟨by norm_num [lRhoSlope, pSNat56]; linarith, by norm_num [lRhoSlope, pSNat56]; linarith⟩

theorem lOne_mem : siMem lOne 1 := by
  simpa [lOne, siOne56, pSNat56] using siMem_one

theorem lTwo_mem : siMem lTwo 2 := by
  simp only [lTwo, siMem]; constructor <;> norm_num [pSNat56]

theorem siMem_addK {I J : SI} {x y : ℝ} (hx : siMem I x) (hy : siMem J y) :
    siMem (siAddK I J) (x + y) := by rw [siAddK_eq]; exact siMem_add hx hy

theorem siMem_subK {I J : SI} {x y : ℝ} (hx : siMem I x) (hy : siMem J y) :
    siMem (siSubK I J) (x - y) := by rw [siSubK_eq]; exact siMem_sub hx hy

theorem siMem_negK {I : SI} {x : ℝ} (hx : siMem I x) :
    siMem (siNegK I) (-x) := by rw [siNegK_eq]; exact siMem_neg hx

theorem siMem_dblK {I : SI} {x : ℝ} (hx : siMem I x) :
    siMem (siDblK I) (x + x) := by rw [siDblK_eq]; exact siMem_dbl hx

theorem siMem_mul56K {I J : SI} {x y : ℝ} (hx : siMem I x) (hy : siMem J y) :
    siMem (siMul56K I J) (x * y) := by rw [siMul56K_eq]; exact siMem_mul56 hx hy

theorem siMem_packQR56K (q : QR) : siMem (siPackQR56K q) (OxCompact.qrToQ q : ℝ) := by
  rw [siPackQR56K_eq]
  have hq : (OxCompact.qrToQ q : ℝ) = (V2Sound.qrToQ q : ℝ) := by
    rw [OxCompact.qrToQ_def]; unfold V2Sound.qrToQ; push_cast; rfl
  rw [hq]; exact siMem_packQR56 q

theorem lInv2_mem : siMem lInv2 (1 / 2 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 1⟩; rwa [show (OxCompact.qrToQ ⟨1, 1⟩ : ℝ) = 1 / 2 by norm_num [qrToQ_def]] at h
theorem lInv3_mem : siMem lInv3 (1 / 6 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 5⟩; rwa [show (OxCompact.qrToQ ⟨1, 5⟩ : ℝ) = 1 / 6 by norm_num [qrToQ_def]] at h
theorem lInv4_mem : siMem lInv4 (1 / 24 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 23⟩; rwa [show (OxCompact.qrToQ ⟨1, 23⟩ : ℝ) = 1 / 24 by norm_num [qrToQ_def]] at h
theorem lInv5_mem : siMem lInv5 (1 / 120 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 119⟩; rwa [show (OxCompact.qrToQ ⟨1, 119⟩ : ℝ) = 1 / 120 by norm_num [qrToQ_def]] at h
theorem lInv6_mem : siMem lInv6 (1 / 720 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 719⟩; rwa [show (OxCompact.qrToQ ⟨1, 719⟩ : ℝ) = 1 / 720 by norm_num [qrToQ_def]] at h
theorem lInv7_mem : siMem lInv7 (1 / 5040 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 5039⟩; rwa [show (OxCompact.qrToQ ⟨1, 5039⟩ : ℝ) = 1 / 5040 by norm_num [qrToQ_def]] at h
theorem lInv8_mem : siMem lInv8 (1 / 40320 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 40319⟩; rwa [show (OxCompact.qrToQ ⟨1, 40319⟩ : ℝ) = 1 / 40320 by norm_num [qrToQ_def]] at h
theorem lInv9_mem : siMem lInv9 (1 / 362880 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 362879⟩; rwa [show (OxCompact.qrToQ ⟨1, 362879⟩ : ℝ) = 1 / 362880 by norm_num [qrToQ_def]] at h
theorem lInv10_mem : siMem lInv10 (1 / 3628800 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 3628799⟩; rwa [show (OxCompact.qrToQ ⟨1, 3628799⟩ : ℝ) = 1 / 3628800 by norm_num [qrToQ_def]] at h
theorem lInv11_mem : siMem lInv11 (1 / 39916800 : ℝ) := by
  have h := siMem_packQR56K ⟨1, 39916799⟩; rwa [show (OxCompact.qrToQ ⟨1, 39916799⟩ : ℝ) = 1 / 39916800 by norm_num [qrToQ_def]] at h

theorem siAtanValue56K_eq_lp (I : SI) : siAtanValue56K I = siAtanValue56 I := by
  have h := sAtanJet56K_eq (mkSBox56 ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩) (.const I)
  exact congrArg (fun o => (o.getD (.const .zero)).val) h

theorem siAtanFirst56K_eq_lp (V : SI) : siAtanFirst56K V = siAtanFirst56 V := by
  cases V <;> simp only [siAtanFirst56K, siAtanFirst56, siAbsK_eq] <;> rfl

theorem siCapTight56K_eq_lp (VB : SI) : siCapTight56K VB = siCapTight56 VB := by
  unfold siCapTight56K siCapTight56
  have hmin : ∀ a b : Nat, natMinK a b = min a b := fun a b => by
    unfold natMinK; rw [bool_casesOn_ble]
    by_cases h : a ≤ b
    · simp [h]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]
  have hadd : ∀ a b : Nat, Nat.add a b = a + b := fun _ _ => rfl
  have hmul : ∀ a b : Nat, Nat.mul a b = a * b := fun _ _ => rfl
  have h2R : siAbs VB + siAbs VB = 2 * siAbs VB := by omega
  cases VB <;>
    simp only [siAbsK_eq, nat_shiftLeft_eq_mul_pow, bool_casesOn_ble,
      hmin, hadd, hmul, h2R] <;> rfl

theorem ziAbsL_eq (a : SI) : ziAbsL a = siAbs a := by
  cases a with
  | zero | pos _ _ | neg _ _ => rfl
  | mix a b => exact bool_casesOn_ble a b a b

theorem ziInfL_eq (v : SI) (r : Nat) : ziInfL v r = siInflate v r := by
  unfold ziInfL; rw [bool_casesOn_beq]
  by_cases hr : r = 0
  · subst hr; cases v <;> simp [siInflate]
  · simp only [hr, ↓reduceIte]
    cases r with
    | zero => contradiction
    | succ r' =>
      cases v with
      | zero | mix _ _ => rfl
      | pos a b => exact bool_casesOn_ble (r' + 1) a _ _
      | neg a b => exact bool_casesOn_ble (r' + 1) b _ _

theorem siMem_ziInfL {I : SI} {c v : ℝ} {r : Nat}
    (hc : siMem I c) (hbd : |v - c| ≤ (r : ℝ) / (pSNat56 : ℝ)) :
    siMem (ziInfL I r) v := by
  rw [ziInfL_eq]; exact siMem_inflate hc hbd

theorem ztMulL_ge (a w : Nat) :
    (a : ℝ) * (w : ℝ) / (pSNat56 : ℝ) ≤ (ztMulL a w : ℝ) := by
  unfold ztMulL; rw [bool_casesOn_beq]
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte]
    have h := nat_div_le_shiftRight56_add_one (a * w)
    rw [Nat.cast_mul] at h; exact h

theorem shiftRight1_add1_ge_lp (q : Nat) : (q : ℝ) / 2 ≤ ((Nat.shiftRight (Nat.add q 1) 1 : Nat) : ℝ) := by
  rw [nat_shiftRight_eq_div_pow]
  have hnat : q ≤ 2 * ((q + 1) / 2) := by omega
  have hR : (q : ℝ) ≤ 2 * (((q + 1) / 2 : Nat) : ℝ) := by exact_mod_cast hnat
  linarith

theorem ztSum6_bound_lp (w : Fin 6 → Nat) (a : Fin 6 → Nat) (y : Fin 6 → ℝ) (v : Fin 6 → ℝ)
    (hy : ∀ k, |y k| ≤ (w k : ℝ) / (pSNat56 : ℝ))
    (hv : ∀ k, |v k| ≤ (a k : ℝ) / (pSNat56 : ℝ)) :
    |∑ k : Fin 6, y k * v k| ≤
      ((((ztMulL (a 0) (w 0) + ztMulL (a 1) (w 1)) + (ztMulL (a 2) (w 2) + ztMulL (a 3) (w 3))) +
        (ztMulL (a 4) (w 4) + ztMulL (a 5) (w 5)) : Nat) : ℝ) / (pSNat56 : ℝ) := by
  have hpS := pSNat56_pos_R
  have h1 : |∑ k : Fin 6, y k * v k| ≤ ∑ k : Fin 6, (ztMulL (a k) (w k) : ℝ) / (pSNat56 : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    have hm := mul_le_mul (hy k) (hv k) (abs_nonneg _) (by positivity)
    have h3 := div_le_div_of_nonneg_right (ztMulL_ge (a k) (w k)) hpS.le
    have hrw : (w k : ℝ) / (pSNat56 : ℝ) * ((a k : ℝ) / (pSNat56 : ℝ)) =
        (a k : ℝ) * (w k : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) := by ring
    linarith
  rw [← Finset.sum_div] at h1
  have hr : (∑ i : Fin 6, (ztMulL (a i) (w i) : ℝ)) =
      ((((ztMulL (a 0) (w 0) + ztMulL (a 1) (w 1)) + (ztMulL (a 2) (w 2) + ztMulL (a 3) (w 3))) +
        (ztMulL (a 4) (w 4) + ztMulL (a 5) (w 5)) : Nat) : ℝ) := by
    rw [Fin.sum_univ_six]; simp only [Nat.cast_add]; ring
  rwa [hr] at h1

theorem aCalcVBPBL_mem {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    siMem (aCalcVBPBL (mkSBox56 b) A).1 (f x) ∧
    (∀ i : Fin 6, siMem (afgGet (aCalcVBPBL (mkSBox56 b) A).2 i) (partial1 i f x)) := by
  set box := mkSBox56 b
  have hb : SBoxOk box b := mkSBox56_ok hA.valid
  have hpS := pSNat56_pos_R
  have hδ : ∀ k : Fin 6, |x k - boxMidV2 b k| ≤ (box.w.get k : ℝ) / (pSNat56 : ℝ) :=
    sBoxOk_delta_bound hb hx
  let r : Fin 6 → Nat := fun i =>
    Nat.add (Nat.add (Nat.add (ztMulL (ziAbsL (afhGet A.h i 0)) (box.w.get 0))
                              (ztMulL (ziAbsL (afhGet A.h i 1)) (box.w.get 1)))
                     (Nat.add (ztMulL (ziAbsL (afhGet A.h i 2)) (box.w.get 2))
                              (ztMulL (ziAbsL (afhGet A.h i 3)) (box.w.get 3))))
            (Nat.add (ztMulL (ziAbsL (afhGet A.h i 4)) (box.w.get 4))
                     (ztMulL (ziAbsL (afhGet A.h i 5)) (box.w.get 5)))
  have hrow_of : ∀ (ξ : Fin 6 → ℝ), boxMemV2 b ξ → ∀ (i : Fin 6),
      |∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i f ξ| ≤ (r i : ℝ) / (pSNat56 : ℝ) := fun ξ hξ i =>
    ztSum6_bound_lp (fun k => box.w.get k) (fun k => ziAbsL (afhGet A.h i k))
      (fun k => x k - boxMidV2 b k) (fun k => partial2 k i f ξ) hδ
      (fun k => by rw [ziAbsL_eq]; exact siMem_abs (hA.e_mem i k ξ hξ))
  constructor
  · obtain ⟨ξ, hξ, hT⟩ := taylorN_exact_point (D := {y | boxMemV2 b y})
      hA.mid_mem (fun y hy t ht => sBoxOk_convex hb hy t ht) hA.diff2 hx
    have hgl := ztSum6_bound_lp (fun k => box.w.get k) (fun k => ziAbsL (afgGet A.g k))
      (fun k => x k - boxMidV2 b k) (fun k => partial1 k f (boxMidV2 b)) hδ
      (fun k => by rw [ziAbsL_eq]; exact siMem_abs (hA.g_mem k))
    have hinner : ∀ i : Fin 6, |∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ| ≤
        ((box.w.get i : ℝ) / (pSNat56 : ℝ)) * ((r i : ℝ) / (pSNat56 : ℝ)) := fun i => by
      rw [show ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ =
          (x i - boxMidV2 b i) * ∑ j : Fin 6, (x j - boxMidV2 b j) * partial2 j i f ξ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      rw [abs_mul]; exact mul_le_mul (hδ i) (hrow_of ξ hξ i) (abs_nonneg _) (by positivity)
    have hsum_le : |∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ| ≤
        (∑ i : Fin 6, (ztMulL (r i) (box.w.get i) : ℝ)) / (pSNat56 : ℝ) := by
      rw [Finset.sum_div]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      have h3 := div_le_div_of_nonneg_right (ztMulL_ge (r i) (box.w.get i)) hpS.le
      have hrw : (box.w.get i : ℝ) / (pSNat56 : ℝ) * ((r i : ℝ) / (pSNat56 : ℝ)) =
          (r i : ℝ) * (box.w.get i : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) := by ring
      exact le_trans (hinner i) (by linarith)
    set glN := Nat.add (Nat.add (Nat.add (ztMulL (ziAbsL A.g.g0) box.w.w0) (ztMulL (ziAbsL A.g.g1) box.w.w1))
      (Nat.add (ztMulL (ziAbsL A.g.g2) box.w.w2) (ztMulL (ziAbsL A.g.g3) box.w.w3)))
      (Nat.add (ztMulL (ziAbsL A.g.g4) box.w.w4) (ztMulL (ziAbsL A.g.g5) box.w.w5))
    set qN := Nat.add (Nat.add (Nat.add (ztMulL (r 0) box.w.w0) (ztMulL (r 1) box.w.w1))
      (Nat.add (ztMulL (r 2) box.w.w2) (ztMulL (r 3) box.w.w3)))
      (Nat.add (ztMulL (r 4) box.w.w4) (ztMulL (r 5) box.w.w5))
    have hq_bd : |(1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ| ≤
        ((Nat.shiftRight (Nat.add qN 1) 1 : Nat) : ℝ) / (pSNat56 : ℝ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hhalf := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hqsr := div_le_div_of_nonneg_right (shiftRight1_add1_ge_lp qN) hpS.le
      have hsum_eq : (∑ i : Fin 6, (ztMulL (r i) (box.w.get i) : ℝ)) = (qN : ℝ) := by
        rw [Fin.sum_univ_six]; simp only [qN, SBoxW.get, Nat.add_eq, Nat.cast_add]; ring
      rw [hsum_eq] at hhalf
      have hsr : ((qN.add 1).shiftRight 1 : Nat) = Nat.shiftRight (Nat.add qN 1) 1 := rfl
      rw [hsr]
      have heq_h : (1 / 2 : ℝ) * ((qN : ℝ) / (pSNat56 : ℝ)) = ((qN : ℝ) / 2) / (pSNat56 : ℝ) := by ring
      linarith
    have hgl' : |∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k f (boxMidV2 b)| ≤ (glN : ℝ) / (pSNat56 : ℝ) := by
      simpa [glN, afgGet, SBoxW.get] using hgl
    have hdiff : f x - f (boxMidV2 b) =
        (∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k f (boxMidV2 b)) +
        (1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ := by linarith
    have htri := abs_add_le
      (∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k f (boxMidV2 b))
      ((1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ)
    have htot : |f x - f (boxMidV2 b)| ≤ ((Nat.add glN (Nat.shiftRight (Nat.add qN 1) 1) : Nat) : ℝ) / (pSNat56 : ℝ) := by
      rw [hdiff, show Nat.add glN (Nat.shiftRight (Nat.add qN 1) 1) = glN + Nat.shiftRight (Nat.add qN 1) 1 from rfl, Nat.cast_add, add_div]; linarith
    have heq : (aCalcVBPBL box A).1 = ziInfL A.v (Nat.add glN (Nat.shiftRight (Nat.add qN 1) 1)) := by
      simp [aCalcVBPBL, glN, qN, r, afhGet, SBoxW.get]
    rw [heq]; exact siMem_ziInfL hA.v_mem htot
  · intro i
    set c := boxMidV2 b; set δ : Fin 6 → ℝ := fun k => x k - c k; set γ : ℝ → (Fin 6 → ℝ) := fun t k => c k + t * δ k
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, boxMemV2 b (γ t) := fun t ht => sBoxOk_convex hb hx t ht
    have hγ_deriv : ∀ t, HasDerivAt γ δ t := fun t => by
      rw [show γ = fun s => c + s • δ by funext s k; simp [γ, Pi.add_apply, Pi.smul_apply]]
      exact ((hasDerivAt_id t).smul_const δ |>.const_add c).congr_deriv (by simp)
    have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => partial1 i f (γ s)) (∑ k : Fin 6, δ k * partial2 k i f (γ t)) t := fun t ht => by
      have h1 := (differentiableAt_partial1 (hA.diff2 (γ t) (hγ_mem t ht)) i).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      rwa [clm_apply_eq_sum_coordN] at h1
    obtain ⟨τ, hτ, hMVT⟩ := exists_deriv_eq_slope (fun s => partial1 i f (γ s)) (by norm_num : (0 : ℝ) < 1)
      (fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hG_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    have hG0 : partial1 i f (γ 0) = partial1 i f c := by simp [γ]
    have hG1 : partial1 i f (γ 1) = partial1 i f x := by rw [show γ 1 = x by funext k; simp [γ, δ]]
    have hdiff : partial1 i f x - partial1 i f c = ∑ k : Fin 6, δ k * partial2 k i f (γ τ) := by
      rw [← hG1, ← hG0, ← (hG_deriv τ (Set.Ioo_subset_Icc_self hτ)).deriv, hMVT]; ring
    have hr := hrow_of (γ τ) (hγ_mem τ (Set.Ioo_subset_Icc_self hτ)) i
    rw [← hdiff] at hr
    unfold aCalcVBPBL; dsimp only
    have hgi := hA.g_mem i
    fin_cases i <;> exact siMem_ziInfL hgi (by simpa [r, afgGet, afhGet, SBoxW.get] using hr)

/-! ## 3. Core `AJ` Combinator Soundness -/

theorem aEncl_of_ev {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hf : AEncl b f A) (hev : ∀ x, boxMemV2 b x → f =ᶠ[𝓝 x] g) : AEncl b g A where
  valid := hf.valid
  diff2 := fun x hx => (hf.diff2 x hx).congr_of_eventuallyEq (hev x hx).symm
  v_mem := by rw [← (hev _ hf.mid_mem).eq_of_nhds]; exact hf.v_mem
  g_mem := fun i => by
    have h : partial1 i g (boxMidV2 b) = partial1 i f (boxMidV2 b) := by
      unfold partial1; rw [(hev _ hf.mid_mem).symm.fderiv_eq]
    rw [h]; exact hf.g_mem i
  e_mem := fun i j ξ hξ => by
    have hp1 : (fun y => partial1 i g y) =ᶠ[𝓝 ξ] (fun y => partial1 i f y) := by
      filter_upwards [(hev ξ hξ).eventually_nhds] with y hy
      unfold partial1; rw [Filter.EventuallyEq.fderiv_eq (Filter.EventuallyEq.symm hy)]
    have h : partial2 j i g ξ = partial2 j i f ξ := by unfold partial2; rw [hp1.fderiv_eq]
    rw [h]; exact hf.e_mem i j ξ hξ

theorem aEncl_const_add {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) {cI : SI} {cR : ℝ} (hc : siMem cI cR) :
    AEncl b (fun x => cR + f x) ⟨siAddK cI A.v, A.g, A.h⟩ where
  valid := hA.valid
  diff2 := fun x hx => contDiffAt_const.add (hA.diff2 x hx)
  v_mem := siMem_addK hc hA.v_mem
  g_mem := fun i => by
    rw [partial1_add contDiffAt_const ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) i]
    have h0 : partial1 i (fun _ : Fin 6 → ℝ => cR) (boxMidV2 b) = 0 := by unfold partial1; simp
    rw [h0, zero_add]; exact hA.g_mem i
  e_mem := fun i j ξ hξ => by
    rw [partial2_add contDiffAt_const (hA.diff2 ξ hξ) j i]
    have h0 : partial2 j i (fun _ : Fin 6 → ℝ => cR) ξ = 0 := by unfold partial2; simp [partial1]
    rw [h0, zero_add]; exact hA.e_mem i j ξ hξ

theorem aNegL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => -f x) (aNegL A) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).neg
  v_mem := siMem_negK hA.v_mem
  g_mem := fun i => by
    have hp : partial1 i (fun x => -f x) (boxMidV2 b) = -partial1 i f (boxMidV2 b) := by
      unfold partial1; change (fderiv ℝ (-f) (boxMidV2 b)) _ = _; rw [fderiv_neg]; rfl
    have hgi := hA.g_mem i
    rw [hp]; fin_cases i <;> exact siMem_negK hgi
  e_mem := fun i j ξ hξ => by
    have hp1 : (fun y => partial1 i (fun x => -f x) y) = fun y => -partial1 i f y := by
      funext y; unfold partial1; change (fderiv ℝ (-f) y) _ = _; rw [fderiv_neg]; rfl
    have hp2 : partial2 j i (fun x => -f x) ξ = -partial2 j i f ξ := by
      unfold partial2; rw [hp1]; change (fderiv ℝ (-fun y => partial1 i f y) ξ) _ = _; rw [fderiv_neg]; rfl
    have heij := hA.e_mem i j ξ hξ
    rw [hp2]; fin_cases i <;> fin_cases j <;> exact siMem_negK heij

theorem aAddL_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B) :
    AEncl b (fun x => f x + g x) (aAddL A B) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).add (hB.diff2 x hx)
  v_mem := siMem_addK hA.v_mem hB.v_mem
  g_mem := fun i => by
    rw [partial1_add ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hB.diff2 _ hA.mid_mem).of_le (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    fin_cases i <;> exact siMem_addK hga hgb
  e_mem := fun i j ξ hξ => by
    rw [partial2_add (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have hea := hA.e_mem i j ξ hξ; have heb := hB.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_addK hea heb

theorem aSubL_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B) :
    AEncl b (fun x => f x - g x) (aSubL A B) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).sub (hB.diff2 x hx)
  v_mem := siMem_subK hA.v_mem hB.v_mem
  g_mem := fun i => by
    rw [partial1_sub ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hB.diff2 _ hA.mid_mem).of_le (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    fin_cases i <;> exact siMem_subK hga hgb
  e_mem := fun i j ξ hξ => by
    rw [partial2_sub (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have hea := hA.e_mem i j ξ hξ; have heb := hB.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_subK hea heb

theorem aMulKL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) {kI : SI} {kR : ℝ} (hk : siMem kI kR) :
    AEncl b (fun x => f x * kR) (aMulKL A kI) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul contDiffAt_const
  v_mem := siMem_mul56K hA.v_mem hk
  g_mem := fun i => by
    rw [partial1_mul ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) contDiffAt_const i]
    have hc : partial1 i (fun _ : Fin 6 → ℝ => kR) (boxMidV2 b) = 0 := by unfold partial1; simp
    rw [hc, mul_zero, zero_add, mul_comm]
    have hga := hA.g_mem i
    fin_cases i <;> exact siMem_mul56K hga hk
  e_mem := fun i j ξ hξ => by
    rw [partial2_mul (hA.diff2 ξ hξ) contDiffAt_const j i]
    have hc1 : ∀ (m : Fin 6) y, partial1 m (fun _ : Fin 6 → ℝ => kR) y = 0 := fun _ _ => by unfold partial1; simp
    have hc2 : partial2 j i (fun _ : Fin 6 → ℝ => kR) ξ = 0 := by unfold partial2; simp [hc1]
    rw [hc1, hc1, hc2, mul_zero, zero_mul, mul_zero, zero_add, add_zero, zero_add, mul_comm]
    have hea := hA.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_mul56K hea hk

theorem aDblL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => f x + f x) (aDblL A) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).add (hA.diff2 x hx)
  v_mem := siMem_dblK hA.v_mem
  g_mem := fun i => by
    rw [partial1_add ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) i]
    have hga := hA.g_mem i
    fin_cases i <;> exact siMem_dblK hga
  e_mem := fun i j ξ hξ => by
    rw [partial2_add (hA.diff2 ξ hξ) (hA.diff2 ξ hξ) j i]
    have hea := hA.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_dblK hea

private theorem meFL_mem {VA VB ae be pai paj pbi pbj : SI}
    {fv gv aev bev paiv pajv pbiv pbjv : ℝ}
    (hVA : siMem VA fv) (hVB : siMem VB gv) (hae : siMem ae aev) (hbe : siMem be bev)
    (hpai : siMem pai paiv) (hpaj : siMem paj pajv) (hpbi : siMem pbi pbiv) (hpbj : siMem pbj pbjv) :
    siMem (meFL VA VB ae be pai paj pbi pbj)
      (fv * bev + pbiv * pajv + paiv * pbjv + aev * gv) := by
  have h := siMem_addK (siMem_addK (siMem_mul56K hbe hVA) (siMem_mul56K hpbi hpaj))
                       (siMem_addK (siMem_mul56K hae hVB) (siMem_mul56K hpai hpbj))
  rw [show bev * fv + pbiv * pajv + (aev * gv + paiv * pbjv) =
      fv * bev + pbiv * pajv + paiv * pbjv + aev * gv by ring] at h
  exact h

theorem aMulWithL_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    {VA VB : SI} {PA PB : AFG}
    (hA : AEncl b f A) (hB : AEncl b g B)
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ i x, boxMemV2 b x → siMem (afgGet PA i) (partial1 i f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hPB : ∀ i x, boxMemV2 b x → siMem (afgGet PB i) (partial1 i g x)) :
    AEncl b (fun x => f x * g x) (aMulWithL A B VA PA VB PB) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)
  v_mem := siMem_mul56K hA.v_mem hB.v_mem
  g_mem := fun i => by
    rw [partial1_mul ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hB.diff2 _ hA.mid_mem).of_le (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    have h := siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
    rw [show partial1 i g (boxMidV2 b) * f (boxMidV2 b) + partial1 i f (boxMidV2 b) * g (boxMidV2 b) =
        f (boxMidV2 b) * partial1 i g (boxMidV2 b) + g (boxMidV2 b) * partial1 i f (boxMidV2 b) by ring] at h
    fin_cases i <;> simpa [aMulWithL, afgGet] using h
  e_mem := fun i j ξ hξ => by
    rw [partial2_mul (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have ht : ∀ (a b' : Fin 6),
        siMem (meFL VA VB (afhGet A.h a b') (afhGet B.h a b') (afgGet PA a) (afgGet PA b') (afgGet PB a) (afgGet PB b'))
          (f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
           (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ)) := fun a b' => by
      have h := siMem_addK (siMem_addK (siMem_mul56K (hB.e_mem a b' ξ hξ) (hVA ξ hξ))
                                       (siMem_mul56K (hPB a ξ hξ) (hPA b' ξ hξ)))
                           (siMem_addK (siMem_mul56K (hA.e_mem a b' ξ hξ) (hVB ξ hξ))
                                       (siMem_mul56K (hPA a ξ hξ) (hPB b' ξ hξ)))
      rw [show partial2 b' a g ξ * f ξ + partial1 a g ξ * partial1 b' f ξ +
          (partial2 b' a f ξ * g ξ + partial1 a f ξ * partial1 b' g ξ) =
          f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
          (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ) by ring] at h
      exact h
    by_cases hji : j.val ≤ i.val
    · have heq : afhGet (aMulWithL A B VA PA VB PB).h i j =
          meFL VA VB (afhGet A.h i j) (afhGet B.h i j) (afgGet PA i) (afgGet PA j) (afgGet PB i) (afgGet PB j) := by
        fin_cases i <;> fin_cases j <;> (dsimp only at hji ⊢; first | (exfalso; omega) | rfl)
      rw [heq]; exact ht i j
    · have heq : afhGet (aMulWithL A B VA PA VB PB).h i j =
          meFL VA VB (afhGet A.h j i) (afhGet B.h j i) (afgGet PA j) (afgGet PA i) (afgGet PB j) (afgGet PB i) := by
        fin_cases i <;> fin_cases j <;> (dsimp only at hji ⊢; first | (exfalso; omega) | rfl)
      rw [heq]
      have h' := ht j i
      rw [partial2_comm (hB.diff2 ξ hξ) i j, partial2_comm (hA.diff2 ξ hξ) i j,
          show f ξ * partial2 j i g ξ + partial1 j g ξ * partial1 i f ξ +
               (g ξ * partial2 j i f ξ + partial1 j f ξ * partial1 i g ξ) =
               f ξ * partial2 j i g ξ + partial1 i g ξ * partial1 j f ξ +
               (g ξ * partial2 j i f ξ + partial1 i f ξ * partial1 j g ξ) by ring] at h'
      exact h'

theorem aMulWithNo3_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    {VA VB : SI} {PA PB : AFG}
    (hA : AEncl b f A) (hB : AEncl b g B)
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ i x, boxMemV2 b x → siMem (afgGet PA i) (partial1 i f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hPB : ∀ i x, boxMemV2 b x → siMem (afgGet PB i) (partial1 i g x))
    (hg3 : ∀ x, boxMemV2 b x → partial1 3 g x = 0)
    (hh3 : ∀ i, ∀ x, boxMemV2 b x → partial2 i 3 g x = 0) :
    AEncl b (fun x => f x * g x) (aMulWithNo3 A B VA PA VB PB) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)
  v_mem := siMem_mul56K hA.v_mem hB.v_mem
  g_mem := fun i => by
    rw [partial1_mul ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hB.diff2 _ hA.mid_mem).of_le (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    fin_cases i
    · simpa [aMulWithNo3, afgGet, mul_comm, add_comm] using siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
    · simpa [aMulWithNo3, afgGet, mul_comm, add_comm] using siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
    · simpa [aMulWithNo3, afgGet, mul_comm, add_comm] using siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
    · change siMem (siMul56K A.g.g3 B.v) (f (boxMidV2 b) * partial1 3 g (boxMidV2 b) + g (boxMidV2 b) * partial1 3 f (boxMidV2 b))
      rw [hg3 _ hA.mid_mem, mul_zero, zero_add, mul_comm]; exact siMem_mul56K hga hB.v_mem
    · simpa [aMulWithNo3, afgGet, mul_comm, add_comm] using siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
    · simpa [aMulWithNo3, afgGet, mul_comm, add_comm] using siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
  e_mem := fun i j ξ hξ => by
    rw [partial2_mul (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have ht : ∀ (a b' : Fin 6),
        siMem (meFL VA VB (afhGet A.h a b') (afhGet B.h a b') (afgGet PA a) (afgGet PA b') (afgGet PB a) (afgGet PB b'))
          (f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
           (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ)) := fun a b' => by
      have h := siMem_addK (siMem_addK (siMem_mul56K (hB.e_mem a b' ξ hξ) (hVA ξ hξ))
                                       (siMem_mul56K (hPB a ξ hξ) (hPA b' ξ hξ)))
                           (siMem_addK (siMem_mul56K (hA.e_mem a b' ξ hξ) (hVB ξ hξ))
                                       (siMem_mul56K (hPA a ξ hξ) (hPB b' ξ hξ)))
      rw [show partial2 b' a g ξ * f ξ + partial1 a g ξ * partial1 b' f ξ +
          (partial2 b' a f ξ * g ξ + partial1 a f ξ * partial1 b' g ξ) =
          f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
          (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ) by ring] at h
      exact h
    have hno3_ij : ∀ (a : Fin 6),
        siMem (siAddK (siMul56K (afhGet A.h 3 a) VB) (siMul56K (afgGet PA 3) (afgGet PB a)))
          (f ξ * partial2 a 3 g ξ + partial1 3 g ξ * partial1 a f ξ +
           (g ξ * partial2 a 3 f ξ + partial1 3 f ξ * partial1 a g ξ)) := fun a => by
      rw [hh3 a ξ hξ, hg3 ξ hξ]
      have h := siMem_addK (siMem_mul56K (hA.e_mem 3 a ξ hξ) (hVB ξ hξ)) (siMem_mul56K (hPA 3 ξ hξ) (hPB a ξ hξ))
      rw [show partial2 a 3 f ξ * g ξ + partial1 3 f ξ * partial1 a g ξ =
          f ξ * 0 + 0 * partial1 a f ξ + (g ξ * partial2 a 3 f ξ + partial1 3 f ξ * partial1 a g ξ) by ring] at h
      exact h
    have hno3_ji : ∀ (a : Fin 6),
        siMem (siAddK (siMul56K (afhGet A.h 3 a) VB) (siMul56K (afgGet PA 3) (afgGet PB a)))
          (f ξ * partial2 3 a g ξ + partial1 a g ξ * partial1 3 f ξ +
           (g ξ * partial2 3 a f ξ + partial1 a f ξ * partial1 3 g ξ)) := fun a => by
      rw [partial2_comm (hB.diff2 ξ hξ) 3 a, partial2_comm (hA.diff2 ξ hξ) 3 a,
          show f ξ * partial2 a 3 g ξ + partial1 a g ξ * partial1 3 f ξ +
               (g ξ * partial2 a 3 f ξ + partial1 a f ξ * partial1 3 g ξ) =
               f ξ * partial2 a 3 g ξ + partial1 3 g ξ * partial1 a f ξ +
               (g ξ * partial2 a 3 f ξ + partial1 3 f ξ * partial1 a g ξ) by ring]
      exact hno3_ij a
    have hno3_33 :
        siMem (siMul56K A.h.h33 VB)
          (f ξ * partial2 3 3 g ξ + partial1 3 g ξ * partial1 3 f ξ +
           (g ξ * partial2 3 3 f ξ + partial1 3 f ξ * partial1 3 g ξ)) := by
      rw [hh3 3 ξ hξ, hg3 ξ hξ]
      have h := siMem_mul56K (hA.e_mem 3 3 ξ hξ) (hVB ξ hξ)
      rw [show partial2 3 3 f ξ * g ξ =
          f ξ * 0 + 0 * partial1 3 f ξ + (g ξ * partial2 3 3 f ξ + partial1 3 f ξ * 0) by ring] at h
      exact h
    have hswap : ∀ (a b' : Fin 6),
        siMem (meFL VA VB (afhGet A.h a b') (afhGet B.h a b') (afgGet PA a) (afgGet PA b') (afgGet PB a) (afgGet PB b'))
          (f ξ * partial2 a b' g ξ + partial1 b' g ξ * partial1 a f ξ +
           (g ξ * partial2 a b' f ξ + partial1 b' f ξ * partial1 a g ξ)) := fun a b' => by
      rw [partial2_comm (hB.diff2 ξ hξ) a b', partial2_comm (hA.diff2 ξ hξ) a b',
          show f ξ * partial2 b' a g ξ + partial1 b' g ξ * partial1 a f ξ +
               (g ξ * partial2 b' a f ξ + partial1 b' f ξ * partial1 a g ξ) =
               f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
               (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ) by ring]
      exact ht a b'
    by_cases h3i : i = 3
    · subst h3i
      by_cases h3j : j = 3
      · subst h3j; exact hno3_33
      · have heq : afhGet (aMulWithNo3 A B VA PA VB PB).h 3 j =
            siAddK (siMul56K (afhGet A.h 3 j) VB) (siMul56K (afgGet PA 3) (afgGet PB j)) := by
          fin_cases j
          · rfl
          · rfl
          · rfl
          · exact absurd rfl h3j
          · rfl
          · rfl
        rw [heq]; exact hno3_ij j
    · by_cases h3j : j = 3
      · subst h3j
        have heq : afhGet (aMulWithNo3 A B VA PA VB PB).h i 3 =
            siAddK (siMul56K (afhGet A.h 3 i) VB) (siMul56K (afgGet PA 3) (afgGet PB i)) := by
          fin_cases i
          · rfl
          · rfl
          · rfl
          · exact absurd rfl h3i
          · rfl
          · rfl
        rw [heq]; exact hno3_ji i
      · by_cases hji : j.val ≤ i.val
        · have heq : afhGet (aMulWithNo3 A B VA PA VB PB).h i j =
              meFL VA VB (afhGet A.h i j) (afhGet B.h i j) (afgGet PA i) (afgGet PA j) (afgGet PB i) (afgGet PB j) := by
            fin_cases i <;> fin_cases j <;>
              first | rfl | exact absurd rfl h3i | exact absurd rfl h3j | (exfalso; simp at hji)
          rw [heq]; exact ht i j
        · have heq : afhGet (aMulWithNo3 A B VA PA VB PB).h i j =
              meFL VA VB (afhGet A.h j i) (afhGet B.h j i) (afgGet PA j) (afgGet PA i) (afgGet PB j) (afgGet PB i) := by
            fin_cases i <;> fin_cases j <;>
              first | rfl | exact absurd rfl h3i | exact absurd rfl h3j | (exfalso; simp at hji)
          rw [heq]; exact hswap j i

theorem aUnaryL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {u : ℝ → ℝ} {A : AJ}
    {PA : AFG} {uV uFv uFb uSb : SI}
    (hA : AEncl b f A)
    (hPA : ∀ i x, boxMemV2 b x → siMem (afgGet PA i) (partial1 i f x))
    (hu : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 u (f x))
    (huV : siMem uV (u (f (boxMidV2 b))))
    (huFv : siMem uFv (deriv u (f (boxMidV2 b))))
    (huFb : ∀ x, boxMemV2 b x → siMem uFb (deriv u (f x)))
    (huSb : ∀ x, boxMemV2 b x → siMem uSb (deriv (deriv u) (f x))) :
    AEncl b (fun x => u (f x)) (aUnaryL A PA uV uFv uFb uSb) where
  valid := hA.valid
  diff2 := fun x hx => (hu x hx).comp x (hA.diff2 x hx)
  v_mem := huV
  g_mem := fun i => by
    have hm := hA.mid_mem
    change siMem _ (partial1 i (u ∘ f) (boxMidV2 b))
    rw [partial1_comp ((hu _ hm).of_le (by norm_num)) ((hA.diff2 _ hm).of_le (by norm_num)) i]
    rw [mul_comm]
    have hga := hA.g_mem i
    fin_cases i <;> exact siMem_mul56K hga huFv
  e_mem := fun i j ξ hξ => by
    change siMem _ (partial2 j i (u ∘ f) ξ)
    rw [partial2_comp (hu ξ hξ) (hA.diff2 ξ hξ) j i]
    have ht : ∀ (a b' : Fin 6),
        siMem (siAddK (siMul56K (siMul56K (afgGet PA a) uSb) (afgGet PA b')) (siMul56K (afhGet A.h a b') uFb))
          (deriv (deriv u) (f ξ) * partial1 b' f ξ * partial1 a f ξ + deriv u (f ξ) * partial2 b' a f ξ) := fun a b' => by
      have h := siMem_addK (siMem_mul56K (siMem_mul56K (hPA a ξ hξ) (huSb ξ hξ)) (hPA b' ξ hξ))
                           (siMem_mul56K (hA.e_mem a b' ξ hξ) (huFb ξ hξ))
      rw [show partial1 a f ξ * deriv (deriv u) (f ξ) * partial1 b' f ξ + partial2 b' a f ξ * deriv u (f ξ) =
          deriv (deriv u) (f ξ) * partial1 b' f ξ * partial1 a f ξ + deriv u (f ξ) * partial2 b' a f ξ by ring] at h
      exact h
    by_cases hji : j.val ≤ i.val
    · have heq : afhGet (aUnaryL A PA uV uFv uFb uSb).h i j =
          siAddK (siMul56K (siMul56K (afgGet PA j) uSb) (afgGet PA i)) (siMul56K (afhGet A.h j i) uFb) := by
        fin_cases i <;> fin_cases j <;> (dsimp only at hji ⊢; first | (exfalso; omega) | rfl)
      have h' := ht j i
      rw [partial2_comm (hA.diff2 ξ hξ) i j,
          show deriv (deriv u) (f ξ) * partial1 i f ξ * partial1 j f ξ + deriv u (f ξ) * partial2 j i f ξ =
               deriv (deriv u) (f ξ) * partial1 j f ξ * partial1 i f ξ + deriv u (f ξ) * partial2 j i f ξ by ring] at h'
      rw [heq]; exact h'
    · have heq : afhGet (aUnaryL A PA uV uFv uFb uSb).h i j =
          siAddK (siMul56K (siMul56K (afgGet PA i) uSb) (afgGet PA j)) (siMul56K (afhGet A.h i j) uFb) := by
        fin_cases i <;> fin_cases j <;> (dsimp only at hji ⊢; first | (exfalso; omega) | rfl)
      rw [heq]; exact ht i j

theorem aInvPosL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A R : AJ}
    (hA : AEncl b f A) (hok : aInvPosL (mkSBox56 b) A = some R) :
    (∀ x, boxMemV2 b x → 0 < f x) ∧ AEncl b (fun x => (f x)⁻¹) R := by
  unfold aInvPosL at hok; dsimp only at hok
  set VB := (aCalcVBPBL (mkSBox56 b) A).1
  set PA := (aCalcVBPBL (mkSBox56 b) A).2
  cases hiv : siInvPos56K A.v with
  | none => rw [hiv] at hok; cases hok
  | some iv =>
    rw [hiv] at hok
    cases hib : siInvPos56K VB with
    | none => rw [hib] at hok; cases hok
    | some ib =>
      rw [hib] at hok; injection hok with hR; subst hR
      rw [siInvPos56K_eq] at hiv hib
      have hpos : ∀ x, boxMemV2 b x → 0 < f x := fun x hx =>
        (siMem_invPos56 hib (aCalcVBPBL_mem hA hx).1).1
      refine ⟨hpos, ?_⟩
      have hd1 : ∀ y : ℝ, y ≠ 0 → deriv Inv.inv y = -(y⁻¹ * y⁻¹) := fun y hy => by
        rw [(hasDerivAt_inv hy).deriv]; ring
      have hd2 : ∀ y : ℝ, y ≠ 0 → deriv (deriv Inv.inv) y = (y⁻¹ * y⁻¹) * y⁻¹ + (y⁻¹ * y⁻¹) * y⁻¹ := fun y hy => by
        have hev : deriv Inv.inv =ᶠ[𝓝 y] fun z => -(z ^ 2)⁻¹ := by
          filter_upwards [isOpen_ne.mem_nhds hy] with z hz
          rw [hd1 z hz]; field_simp [hz]
        rw [hev.deriv_eq]
        have h := ((hasDerivAt_pow 2 y).inv (pow_ne_zero 2 hy)).neg
        have heq_fn : (fun z : ℝ => -(z ^ 2)⁻¹) = -((fun z : ℝ => z ^ 2)⁻¹) := rfl
        rw [heq_fn, h.deriv]; field_simp [hy]; ring
      have hm := hA.mid_mem
      have hmpos : f (boxMidV2 b) ≠ 0 := ne_of_gt (hpos _ hm)
      refine aUnaryL_encl hA (fun i x hx => (aCalcVBPBL_mem hA hx).2 i)
        (fun x hx => contDiffAt_inv ℝ (ne_of_gt (hpos x hx)))
        (siMem_invPos56 hiv hA.v_mem).2
        (by rw [hd1 _ hmpos]; exact siMem_negK (siMem_mul56K (siMem_invPos56 hiv hA.v_mem).2 (siMem_invPos56 hiv hA.v_mem).2))
        (fun x hx => by
          have hb := (siMem_invPos56 hib (aCalcVBPBL_mem hA hx).1).2
          rw [hd1 _ (ne_of_gt (hpos x hx))]; exact siMem_negK (siMem_mul56K hb hb))
        (fun x hx => by
          have hb := (siMem_invPos56 hib (aCalcVBPBL_mem hA hx).1).2
          rw [hd2 _ (ne_of_gt (hpos x hx))]
          exact siMem_dblK (siMem_mul56K (siMem_mul56K hb hb) hb))

theorem aSqrtL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {p0 p1 p2 p3 : QR} {A R : AJ}
    (hA : AEncl b f A) (hok : aSqrtL (mkSBox56 b) p0 p1 p2 p3 A = some R) :
    (∀ x, boxMemV2 b x → 0 < f x) ∧ AEncl b (fun x => Real.sqrt (f x)) R := by
  unfold aSqrtL at hok; dsimp only at hok
  set VB := (aCalcVBPBL (mkSBox56 b) A).1
  set PA := (aCalcVBPBL (mkSBox56 b) A).2
  cases huV : siSqrtBr56K A.v p0 p1 with
  | none => simp only [huV] at hok; cases hok
  | some uV =>
    simp only [huV] at hok
    cases huB : siSqrtBr56K VB p2 p3 with
    | none => simp only [huB] at hok; cases hok
    | some uB =>
      simp only [huB] at hok
      cases hfv : siInvPos56K (siDblK uV) with
      | none => simp only [hfv] at hok; cases hok
      | some fv =>
        simp only [hfv] at hok
        cases hfb : siInvPos56K (siDblK uB) with
        | none => simp only [hfb] at hok; cases hok
        | some fb =>
          simp only [hfb] at hok
          cases hi2 : siInvPos56K (siDblK VB) with
          | none => simp only [hi2] at hok; cases hok
          | some i2 =>
            simp only [hi2] at hok; injection hok with hR; subst hR
            rw [siSqrtBr56K_eq] at huV huB
            rw [siInvPos56K_eq] at hfv hfb hi2
            have hpos : ∀ x, boxMemV2 b x → 0 < f x := fun x hx => by
              have h2 := (siMem_invPos56 hi2 (siMem_dblK (aCalcVBPBL_mem hA hx).1)).1
              linarith
            refine ⟨hpos, ?_⟩
            have hsd1 : ∀ y : ℝ, 0 < y → deriv Real.sqrt y = (Real.sqrt y + Real.sqrt y)⁻¹ := fun y hy => by
              rw [(Real.hasDerivAt_sqrt (ne_of_gt hy)).deriv]; ring
            have hsd2 : ∀ y : ℝ, 0 < y → deriv (deriv Real.sqrt) y = -((Real.sqrt y + Real.sqrt y)⁻¹ * (y + y)⁻¹) := fun y hy => by
              have hev : deriv Real.sqrt =ᶠ[𝓝 y] fun z => (Real.sqrt z + Real.sqrt z)⁻¹ := by
                filter_upwards [Ioi_mem_nhds hy] with z hz; exact hsd1 z hz
              rw [hev.deriv_eq]
              have hs := Real.hasDerivAt_sqrt (ne_of_gt hy)
              have hne : Real.sqrt y + Real.sqrt y ≠ 0 := by linarith [Real.sqrt_pos.mpr hy]
              have h := (hs.add hs).inv hne
              have heq_fn : (fun z : ℝ => (Real.sqrt z + Real.sqrt z)⁻¹) = (Real.sqrt + Real.sqrt)⁻¹ := rfl
              rw [heq_fn, h.deriv]
              have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (le_of_lt hy)
              dsimp only [Pi.add_apply]
              field_simp [hne, ne_of_gt hy, ne_of_gt (Real.sqrt_pos.mpr hy)]
              nlinarith
            have hm := hA.mid_mem
            have hsV := (siMem_sqrtBr56 huV hA.v_mem).2
            refine aUnaryL_encl hA (fun i x hx => (aCalcVBPBL_mem hA hx).2 i)
              (fun x hx => Real.contDiffAt_sqrt (ne_of_gt (hpos x hx)))
              hsV
              (by rw [hsd1 _ (hpos _ hm)]; exact (siMem_invPos56 hfv (siMem_dblK hsV)).2)
              (fun x hx => by
                have hsB := (siMem_sqrtBr56 huB (aCalcVBPBL_mem hA hx).1).2
                rw [hsd1 _ (hpos x hx)]; exact (siMem_invPos56 hfb (siMem_dblK hsB)).2)
              (fun x hx => by
                have hsB := (siMem_sqrtBr56 huB (aCalcVBPBL_mem hA hx).1).2
                rw [hsd2 _ (hpos x hx)]
                exact siMem_negK (siMem_mul56K (siMem_invPos56 hfb (siMem_dblK hsB)).2
                  (siMem_invPos56 hi2 (siMem_dblK (aCalcVBPBL_mem hA hx).1)).2))

theorem aAtanL_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => Real.arctan (f x)) (aAtanL (mkSBox56 b) A) := by
  unfold aAtanL; dsimp only
  have h1 : ∀ y : ℝ, deriv Real.arctan y = (1 + y ^ 2)⁻¹ := fun y => by
    rw [(Real.hasDerivAt_arctan y).deriv, one_div]
  have h2 : ∀ y : ℝ, deriv (deriv Real.arctan) y = -(2 * y) / (1 + y ^ 2) ^ 2 := fun y => by
    rw [show deriv Real.arctan = fun z => (1 + z ^ 2)⁻¹ from funext h1]
    have hpos : 1 + y ^ 2 ≠ 0 := by positivity
    have hd := ((hasDerivAt_pow 2 y).const_add 1).inv hpos
    have heq_fn : (fun z : ℝ => (1 + z ^ 2)⁻¹) = (fun z : ℝ => 1 + z ^ 2)⁻¹ := rfl
    rw [heq_fn, hd.deriv]; ring
  have hcap : ∀ {VB : SI} {v : ℝ}, siMem VB v → siMem (siCapTight56 VB) (-(2 * v) / (1 + v ^ 2) ^ 2) := by
    intro VB v hv
    have h := siMem_capTight56 hv
    convert h using 1; ring
  refine aUnaryL_encl hA (fun i x hx => (aCalcVBPBL_mem hA hx).2 i)
    (fun x _ => (Real.contDiff_arctan (n := (2 : WithTop ℕ∞))).contDiffAt)
    (by rw [siAtanValue56K_eq_lp]; exact siMem_atanValue56 hA.v_mem)
    (by rw [siAtanFirst56K_eq_lp, h1]; exact siMem_atanFirst56 hA.v_mem)
    (fun x hx => by rw [siAtanFirst56K_eq_lp, h1]; exact siMem_atanFirst56 (aCalcVBPBL_mem hA hx).1)
    (fun x hx => by rw [siCapTight56K_eq_lp, h2]; exact hcap (aCalcVBPBL_mem hA hx).1)

private theorem afhGet_aMulByLin1 (A : AJ) (VA : SI) (PA : AFG) (k i j : Fin 6) (bv bg bVB : SI) :
    afhGet (aMulByLin1 A VA PA k.val bv bg bVB).h i j =
      let t := siMul56K (afhGet A.h i j) bVB
      if i = k ∧ j = k then siAddK t (siDblK (siMul56K bg (afgGet PA k)))
      else if i = k then siAddK t (siMul56K bg (afgGet PA j))
      else if j = k then siAddK t (siMul56K bg (afgGet PA i))
      else t := by
  have hpk : (match k.val with
      | 0 => PA.g0 | 1 => PA.g1 | 2 => PA.g2 | 3 => PA.g3 | 4 => PA.g4 | _ => PA.g5) = afgGet PA k := by
    fin_cases k <;> rfl
  have hmod : ∀ m : Fin 6, (⟨m.val % 6, Nat.mod_lt m.val (by decide)⟩ : Fin 6) = m :=
    fun m => Fin.ext (Nat.mod_eq_of_lt m.isLt)
  have hcore : ∀ (a b : Fin 6),
      (let pAk := match k.val with | 0 => PA.g0 | 1 => PA.g1 | 2 => PA.g2 | 3 => PA.g3 | 4 => PA.g4 | _ => PA.g5
       let t := siMul56K (afhGet A.h a b) bVB
       if (a.val == k.val && b.val == k.val) = true then siAddK t (siDblK (siMul56K bg pAk))
       else if (a.val == k.val) = true then siAddK t (siMul56K bg (afgGet PA ⟨b.val % 6, Nat.mod_lt b.val (by decide)⟩))
       else if (b.val == k.val) = true then siAddK t (siMul56K bg (afgGet PA ⟨a.val % 6, Nat.mod_lt a.val (by decide)⟩))
       else t) =
      (let t := siMul56K (afhGet A.h a b) bVB
       if a = k ∧ b = k then siAddK t (siDblK (siMul56K bg (afgGet PA k)))
       else if a = k then siAddK t (siMul56K bg (afgGet PA b))
       else if b = k then siAddK t (siMul56K bg (afgGet PA a))
       else t) := by
    intro a b; dsimp only; rw [hpk, hmod a, hmod b]
    by_cases ha : a = k <;> by_cases hb : b = k <;> simp [ha, hb, Fin.val_ne_of_ne]
  have hsym : ∀ (a b : Fin 6),
      (let t := siMul56K (afhGet A.h b a) bVB
       if b = k ∧ a = k then siAddK t (siDblK (siMul56K bg (afgGet PA k)))
       else if b = k then siAddK t (siMul56K bg (afgGet PA a))
       else if a = k then siAddK t (siMul56K bg (afgGet PA b))
       else t) =
      (let t := siMul56K (afhGet A.h a b) bVB
       if a = k ∧ b = k then siAddK t (siDblK (siMul56K bg (afgGet PA k)))
       else if a = k then siAddK t (siMul56K bg (afgGet PA b))
       else if b = k then siAddK t (siMul56K bg (afgGet PA a))
       else t) := by
    intro a b; dsimp only; rw [afhGet_comm A.h b a]
    by_cases ha : a = k <;> by_cases hb : b = k <;> simp [ha, hb]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact hcore ⟨0, by decide⟩ ⟨0, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => exact hcore ⟨1, by decide⟩ ⟨0, by decide⟩
  | ⟨0, _⟩, ⟨1, _⟩ => exact (hcore ⟨1, by decide⟩ ⟨0, by decide⟩).trans (hsym ⟨0, by decide⟩ ⟨1, by decide⟩)
  | ⟨1, _⟩, ⟨1, _⟩ => exact hcore ⟨1, by decide⟩ ⟨1, by decide⟩
  | ⟨2, _⟩, ⟨0, _⟩ => exact hcore ⟨2, by decide⟩ ⟨0, by decide⟩
  | ⟨0, _⟩, ⟨2, _⟩ => exact (hcore ⟨2, by decide⟩ ⟨0, by decide⟩).trans (hsym ⟨0, by decide⟩ ⟨2, by decide⟩)
  | ⟨2, _⟩, ⟨1, _⟩ => exact hcore ⟨2, by decide⟩ ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨2, _⟩ => exact (hcore ⟨2, by decide⟩ ⟨1, by decide⟩).trans (hsym ⟨1, by decide⟩ ⟨2, by decide⟩)
  | ⟨2, _⟩, ⟨2, _⟩ => exact hcore ⟨2, by decide⟩ ⟨2, by decide⟩
  | ⟨3, _⟩, ⟨0, _⟩ => exact hcore ⟨3, by decide⟩ ⟨0, by decide⟩
  | ⟨0, _⟩, ⟨3, _⟩ => exact (hcore ⟨3, by decide⟩ ⟨0, by decide⟩).trans (hsym ⟨0, by decide⟩ ⟨3, by decide⟩)
  | ⟨3, _⟩, ⟨1, _⟩ => exact hcore ⟨3, by decide⟩ ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨3, _⟩ => exact (hcore ⟨3, by decide⟩ ⟨1, by decide⟩).trans (hsym ⟨1, by decide⟩ ⟨3, by decide⟩)
  | ⟨3, _⟩, ⟨2, _⟩ => exact hcore ⟨3, by decide⟩ ⟨2, by decide⟩
  | ⟨2, _⟩, ⟨3, _⟩ => exact (hcore ⟨3, by decide⟩ ⟨2, by decide⟩).trans (hsym ⟨2, by decide⟩ ⟨3, by decide⟩)
  | ⟨3, _⟩, ⟨3, _⟩ => exact hcore ⟨3, by decide⟩ ⟨3, by decide⟩
  | ⟨4, _⟩, ⟨0, _⟩ => exact hcore ⟨4, by decide⟩ ⟨0, by decide⟩
  | ⟨0, _⟩, ⟨4, _⟩ => exact (hcore ⟨4, by decide⟩ ⟨0, by decide⟩).trans (hsym ⟨0, by decide⟩ ⟨4, by decide⟩)
  | ⟨4, _⟩, ⟨1, _⟩ => exact hcore ⟨4, by decide⟩ ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨4, _⟩ => exact (hcore ⟨4, by decide⟩ ⟨1, by decide⟩).trans (hsym ⟨1, by decide⟩ ⟨4, by decide⟩)
  | ⟨4, _⟩, ⟨2, _⟩ => exact hcore ⟨4, by decide⟩ ⟨2, by decide⟩
  | ⟨2, _⟩, ⟨4, _⟩ => exact (hcore ⟨4, by decide⟩ ⟨2, by decide⟩).trans (hsym ⟨2, by decide⟩ ⟨4, by decide⟩)
  | ⟨4, _⟩, ⟨3, _⟩ => exact hcore ⟨4, by decide⟩ ⟨3, by decide⟩
  | ⟨3, _⟩, ⟨4, _⟩ => exact (hcore ⟨4, by decide⟩ ⟨3, by decide⟩).trans (hsym ⟨3, by decide⟩ ⟨4, by decide⟩)
  | ⟨4, _⟩, ⟨4, _⟩ => exact hcore ⟨4, by decide⟩ ⟨4, by decide⟩
  | ⟨5, _⟩, ⟨0, _⟩ => exact hcore ⟨5, by decide⟩ ⟨0, by decide⟩
  | ⟨0, _⟩, ⟨5, _⟩ => exact (hcore ⟨5, by decide⟩ ⟨0, by decide⟩).trans (hsym ⟨0, by decide⟩ ⟨5, by decide⟩)
  | ⟨5, _⟩, ⟨1, _⟩ => exact hcore ⟨5, by decide⟩ ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨5, _⟩ => exact (hcore ⟨5, by decide⟩ ⟨1, by decide⟩).trans (hsym ⟨1, by decide⟩ ⟨5, by decide⟩)
  | ⟨5, _⟩, ⟨2, _⟩ => exact hcore ⟨5, by decide⟩ ⟨2, by decide⟩
  | ⟨2, _⟩, ⟨5, _⟩ => exact (hcore ⟨5, by decide⟩ ⟨2, by decide⟩).trans (hsym ⟨2, by decide⟩ ⟨5, by decide⟩)
  | ⟨5, _⟩, ⟨3, _⟩ => exact hcore ⟨5, by decide⟩ ⟨3, by decide⟩
  | ⟨3, _⟩, ⟨5, _⟩ => exact (hcore ⟨5, by decide⟩ ⟨3, by decide⟩).trans (hsym ⟨3, by decide⟩ ⟨5, by decide⟩)
  | ⟨5, _⟩, ⟨4, _⟩ => exact hcore ⟨5, by decide⟩ ⟨4, by decide⟩
  | ⟨4, _⟩, ⟨5, _⟩ => exact (hcore ⟨5, by decide⟩ ⟨4, by decide⟩).trans (hsym ⟨4, by decide⟩ ⟨5, by decide⟩)
  | ⟨5, _⟩, ⟨5, _⟩ => exact hcore ⟨5, by decide⟩ ⟨5, by decide⟩

theorem aMulByLin1_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    {VA : SI} {PA : AFG} (k : Fin 6) {c0 c1 : ℝ} {bv bg bVB : SI}
    (hA : AEncl b f A)
    (hPA : ∀ i x, boxMemV2 b x → siMem (afgGet PA i) (partial1 i f x))
    (hbv : siMem bv (c0 + c1 * boxMidV2 b k))
    (hbg : siMem bg c1)
    (hbVB : ∀ x, boxMemV2 b x → siMem bVB (c0 + c1 * x k)) :
    AEncl b (fun x => f x * (c0 + c1 * x k)) (aMulByLin1 A VA PA k.val bv bg bVB) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul (contDiffAt_const.add (contDiffAt_const.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).contDiff.contDiffAt)))
  v_mem := siMem_mul56K hA.v_mem hbv
  g_mem := fun i => by
    have hm := hA.mid_mem
    have hlin : ContDiffAt ℝ 2 (fun x : Fin 6 → ℝ => c0 + c1 * x k) (boxMidV2 b) :=
      contDiffAt_const.add (contDiffAt_const.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).contDiff.contDiffAt))
    rw [partial1_mul ((hA.diff2 _ hm).of_le (by norm_num)) (hlin.of_le (by norm_num)) i]
    have hpl : partial1 i (fun x : Fin 6 → ℝ => c0 + c1 * x k) (boxMidV2 b) = if i = k then c1 else 0 := by
      have hf : HasFDerivAt (fun x : Fin 6 → ℝ => c0 + c1 * x k) (c1 • ContinuousLinearMap.proj k) (boxMidV2 b) :=
        ((hasFDerivAt_const c0 _).add ((hasFDerivAt_proj_lp k _).const_mul c1)).congr_fderiv (by ext v; simp)
      unfold partial1; rw [hf.fderiv]; by_cases hik : i = k <;> simp [coord, hik]
    rw [hpl]
    by_cases hik : i = k
    · subst hik; have hga := hA.g_mem i
      have h := siMem_addK (siMem_mul56K hbg hA.v_mem) (siMem_mul56K hga hbv)
      have heq : f (boxMidV2 b) * c1 + (c0 + c1 * boxMidV2 b i) * partial1 i f (boxMidV2 b) =
          c1 * f (boxMidV2 b) + partial1 i f (boxMidV2 b) * (c0 + c1 * boxMidV2 b i) := by ring
      rw [ite_eq_left rfl, heq]
      fin_cases i <;> simpa [aMulByLin1, afgGet] using h
    · have hga := hA.g_mem i
      have h := siMem_mul56K hga hbv
      rw [ite_eq_right hik, mul_zero, zero_add, mul_comm]
      have hgf : afgGet (aMulByLin1 A VA PA k.val bv bg bVB).g i = siMul56K (afgGet A.g i) bv := by
        have hne : (i.val == k.val) = false := by simp [Fin.val_ne_of_ne hik]
        fin_cases i <;> simp [aMulByLin1, afgGet, hne]
      rw [hgf]; exact h
  e_mem := fun i j ξ hξ => by
    have hlin : ContDiffAt ℝ 2 (fun x : Fin 6 → ℝ => c0 + c1 * x k) ξ :=
      contDiffAt_const.add (contDiffAt_const.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).contDiff.contDiffAt))
    rw [partial2_mul (hA.diff2 ξ hξ) hlin j i]
    have hpl : ∀ m y, partial1 m (fun x : Fin 6 → ℝ => c0 + c1 * x k) y = if m = k then c1 else 0 := fun m y => by
      have hf : HasFDerivAt (fun x : Fin 6 → ℝ => c0 + c1 * x k) (c1 • ContinuousLinearMap.proj k) y :=
        ((hasFDerivAt_const c0 _).add ((hasFDerivAt_proj_lp k _).const_mul c1)).congr_fderiv (by ext v; simp)
      unfold partial1; rw [hf.fderiv]; by_cases hmk : m = k <;> simp [coord, hmk]
    have hpl2 : partial2 j i (fun x : Fin 6 → ℝ => c0 + c1 * x k) ξ = 0 := by
      unfold partial2; rw [show (fun y => partial1 i (fun x : Fin 6 → ℝ => c0 + c1 * x k) y) =
        fun _ => if i = k then c1 else 0 from funext (hpl i)]; simp
    rw [hpl, hpl, hpl2, mul_zero, zero_add]
    have hbt := hbVB ξ hξ
    have he := hA.e_mem i j ξ hξ
    rw [afhGet_aMulByLin1 A VA PA k i j bv bg bVB]; dsimp only
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi; subst hj
      simp only [and_self, ↓reduceIte]
      have h := siMem_addK (siMem_mul56K he hbt) (siMem_dblK (siMem_mul56K hbg (hPA j ξ hξ)))
      convert h using 1; ring
    · subst hi
      simp only [hj, and_false, ↓reduceIte, mul_zero]
      have h := siMem_addK (siMem_mul56K he hbt) (siMem_mul56K hbg (hPA j ξ hξ))
      convert h using 1; ring
    · subst hj
      simp only [hi, false_and, ↓reduceIte, zero_mul, zero_add]
      have h := siMem_addK (siMem_mul56K he hbt) (siMem_mul56K hbg (hPA i ξ hξ))
      convert h using 1; ring
    · simp only [hi, hj, and_false, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
      convert siMem_mul56K he hbt using 1; ring
  where
    hasFDerivAt_proj_lp (m : Fin 6) (y : Fin 6 → ℝ) :
        HasFDerivAt (fun x : Fin 6 → ℝ => x m) (ContinuousLinearMap.proj m) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) m).hasFDerivAt

/-! ## 4. Coordinate Permutation Soundness (`permCos` & `permCyc`) -/

private theorem partial1_comp_equiv (p : Fin 6 ≃ Fin 6) {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f (fun k => x (p k))) (i : Fin 6) :
    partial1 i (fun y => f (fun k => y (p k))) x = partial1 (p.symm i) f (fun k => x (p k)) := by
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (p k)
  have hL : HasFDerivAt (fun y : Fin 6 → ℝ => fun k => y (p k)) L x := L.hasFDerivAt
  unfold partial1
  change (fderiv ℝ (f ∘ fun y : Fin 6 → ℝ => fun k => y (p k)) x) _ = _
  rw [(hf.hasFDerivAt.comp x hL).fderiv, ContinuousLinearMap.comp_apply]
  congr 1; funext k; simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, coord, Pi.single_apply, Equiv.eq_symm_apply]

private theorem partial2_comp_equiv (p : Fin 6 ≃ Fin 6) {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : ContDiffAt ℝ 2 f (fun k => x (p k))) (i j : Fin 6) :
    partial2 j i (fun y => f (fun k => y (p k))) x =
      partial2 (p.symm j) (p.symm i) f (fun k => x (p k)) := by
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (p k)
  have hcdL : ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => fun k => y (p k)) x := L.contDiff.contDiffAt
  have hev : (fun y => partial1 i (fun z => f (fun k => z (p k))) y) =ᶠ[𝓝 x]
      (fun y => partial1 (p.symm i) f (fun k => y (p k))) := by
    have hd : ∀ᶠ z in 𝓝 (fun k => x (p k)), DifferentiableAt ℝ f z :=
      (hf.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
    filter_upwards [hcdL.continuousAt.eventually hd] with y hy
    exact partial1_comp_equiv p hy i
  unfold partial2; rw [hev.fderiv_eq]
  have hp := partial1_comp_equiv p (differentiableAt_partial1 hf (p.symm i)) j
  exact hp

theorem aEncl_comp_equiv (p : Fin 6 ≃ Fin 6) {b bp : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A Ap : AJ}
    (hvalid : boxValidB b.lo b.hi = true)
    (hbp_lo : ∀ k, bp.lo k = b.lo (p k)) (hbp_hi : ∀ k, bp.hi k = b.hi (p k))
    (hA : AEncl bp f A)
    (hv : Ap.v = A.v)
    (hg : ∀ i, afgGet Ap.g i = afgGet A.g (p.symm i))
    (hh : ∀ i j, afhGet Ap.h i j = afhGet A.h (p.symm i) (p.symm j)) :
    AEncl b (fun x => f (fun k => x (p k))) Ap := by
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (p k)
  have hmem_p : ∀ x, boxMemV2 b x → boxMemV2 bp (fun k => x (p k)) := fun x hx k => by
    simp only [boxMemV2, hbp_lo, hbp_hi] at hx ⊢; exact hx (p k)
  have hmid_p : (fun k => boxMidV2 b (p k)) = boxMidV2 bp := by
    funext k; simp only [boxMidV2, qrMid, hbp_lo, hbp_hi]
  refine ⟨hvalid, fun x hx => (hA.diff2 _ (hmem_p x hx)).comp x L.contDiff.contDiffAt, ?_, ?_, ?_⟩
  · rw [hv, hmid_p]; exact hA.v_mem
  · intro i
    rw [hg i, partial1_comp_equiv p (by rw [hmid_p]; exact (hA.diff2 _ hA.mid_mem).differentiableAt (by norm_num)) i, hmid_p]
    exact hA.g_mem (p.symm i)
  · intro i j ξ hξ
    rw [hh i j, partial2_comp_equiv p (hA.diff2 _ (hmem_p ξ hξ)) i j]
    exact hA.e_mem (p.symm i) (p.symm j) _ (hmem_p ξ hξ)

end Kepler.Nli.Engines.LpCompact
