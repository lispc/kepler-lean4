/-
Kepler.Nli.Engines.RestCompact.Analytic56SoundBase — Soundness Base for `Analytic56Core`.

Proves:
1. `AEncl` flat jet enclosure invariant + `AEncl.toSActiveEncl` bridge to `SActiveEncl`.
2. Exact zero-skipping `ziAbsA` / `ziInfA` / `ztMulA` / `aCalcVBPB_mem` bounds.
3. Combinators: `aNeg_encl`, `aAdd_encl`, `aSub_encl`, `aMulK_encl`, `aDbl_encl`,
   `aMulWith_encl`, `aUnary_encl`, `aInvPos_encl`, `aSqrt_encl`, `aAtan_encl`.
4. Analytic `dx0A_encl .. dx5A_encl` and `deltaA_encl` (matching `dXPartY` and `deltaXY`).
5. Branch-free `invUps3_encl`, `mulAJ3_*_encl`, `mulAJ2_*_encl`, `mulAJ1_*_encl`, `mulByYk_encl`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Engines.RestCompact.Analytic56Core
public import Kepler.Nli.Engines.LpCompact.FlatCoreV2Sound
public import Kepler.Nli.Engines.RestCompact.Flat56SoundBase
public import Kepler.Nli.Engines.OxCompact.Y4MonoBase

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB tBox gchi0R gchi1R deltaXY dXPartY
  dXPartY_eq_dX4_0 dXPartY_eq_dX4_1 dXPartY_eq_dX4_2
  dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound
open Flat56SoundAux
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
  g_mem : ∀ i : Fin 6, siMem (fgGet A.g i) (partial1 i f (boxMidV2 b))
  e_mem : ∀ i j : Fin 6, ∀ ξ, boxMemV2 b ξ → siMem (fhGet A.h i j) (partial2 j i f ξ)

theorem fhGet_comm (h : FH) (i j : Fin 6) : fhGet h j i = fhGet h i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem AEncl.mid_mem {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (h : AEncl b f A) :
    boxMemV2 b (boxMidV2 b) :=
  sBoxOk_mid_mem (mkSBox56_ok h.valid)

theorem AEncl.toSActiveEncl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (h : AEncl b f A) :
    SActiveEncl (mkSBox56 b) b f (ajToSJet (mkSBox56 b) A) where
  diff2 := h.diff2
  v_mem := h.v_mem
  g_mem := fun i _ => by
    have hg := h.g_mem i
    fin_cases i <;> simpa [ajToSJet, SJet56.getG, SVec6.get, fgGet] using hg
  e_mem := fun i j hi hj ξ hξ => by
    have he := h.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;>
      (simp only [SBoxA.get] at hi hj
       simp only [ajToSJet, SJet56.getE, SHess6.get, fhGet,
         hi, hj, ↓reduceIte, Option.getD_some] at he ⊢ <;> exact he)
  const_ok := fun _ hc => by cases hc
  lin_ok := fun _ _ hc => by cases hc
  hess_rows := fun _ _ _ hc => by
    injection hc with _ _ he; subst he
    exact ⟨fun ha3 => by simp [ha3], fun ha4 => by simp [ha4], fun ha5 => by simp [ha5]⟩

/-! ## 2. Exact `SI` Kernel Bridges & Zero-Skipping `aCalcVBPB_mem` -/

theorem qrToQ_eq_ox (q : QR) : V2Sound.qrToQ q = OxCompact.qrToQ q := rfl

theorem boxMemV2_iff_tBox (b : CBox6) (x : Fin 6 → ℝ) :
    boxMemV2 b x ↔ (tBox b).mem x := Iff.rfl

private theorem pS56_eq_pSNat56_A : (pS56 : ℝ) = (pSNat56 : ℝ) := by norm_num [pS56, pSNat56]

theorem aPi2_mem : siMem aPi2 (Real.pi / 2) := by
  have h := fPi2_mem; unfold fqiMem at h; rw [pS56_eq_pSNat56_A] at h
  simpa [aPi2, fPi2, siMem] using h

theorem aPi4_mem : siMem aPi4 (Real.pi / 4) := by
  have h := fPi4_mem; unfold fqiMem at h; rw [pS56_eq_pSNat56_A] at h
  simpa [aPi4, fPi4, siMem] using h

theorem a8Mm1_mem : siMem a8Mm1 (8 * mm1) := by
  have h := f8Mm1_mem; unfold fqiMem at h; rw [pS56_eq_pSNat56_A] at h
  simpa [a8Mm1, siMem] using h

theorem a4Mm1Pi_mem : siMem a4Mm1Pi (4 * mm1 / Real.pi) := by
  have h := f4Mm1Pi_mem; unfold fqiMem at h; rw [pS56_eq_pSNat56_A] at h
  simpa [a4Mm1Pi, siMem] using h

theorem aGchi0_mem : siMem aGchi0 gchi0R := by
  have h := fGchi0_mem; unfold fqiMem at h; rw [pS56_eq_pSNat56_A] at h
  simpa [aGchi0, siMem] using h

theorem aGchi1_mem : siMem aGchi1 gchi1R := by
  have h := fGchi1_mem; unfold fqiMem at h; rw [pS56_eq_pSNat56_A] at h
  simpa [aGchi1, siMem] using h

theorem aOne_mem : siMem aOne 1 := by
  simpa [aOne, siOne56, pSNat56] using siMem_one

theorem aCTwo_mem : siMem aCTwo 2 := by
  simp only [aCTwo, siMem]; constructor <;> norm_num [pSNat56]

theorem aC63_25_mem : siMem aC63_25 (63 / 25 : ℝ) := by
  have h := siMem_packQR56 ⟨63, 24⟩; rw [← siPackQR56K_eq] at h
  rwa [show (V2Sound.qrToQ ⟨63, 24⟩ : ℝ) = 63 / 25 by norm_num [V2Sound.qrToQ]] at h

theorem aCHalf_mem : siMem aCHalf (1 / 2 : ℝ) := by
  have h := siMem_packQR56 ⟨1, 1⟩; rw [← siPackQR56K_eq] at h
  rwa [show (V2Sound.qrToQ ⟨1, 1⟩ : ℝ) = 1 / 2 by norm_num [V2Sound.qrToQ]] at h

theorem aC63_50_mem : siMem aC63_50 (63 / 50 : ℝ) := by
  have h := siMem_packQR56 ⟨63, 49⟩; rw [← siPackQR56K_eq] at h
  rwa [show (V2Sound.qrToQ ⟨63, 49⟩ : ℝ) = 63 / 50 by norm_num [V2Sound.qrToQ]] at h

theorem aCBump_mem : siMem aCBump (125000 / 106929 : ℝ) := by
  have h := siMem_packQR56 ⟨125000, 106928⟩; rw [← siPackQR56K_eq] at h
  rwa [show (V2Sound.qrToQ ⟨125000, 106928⟩ : ℝ) = 125000 / 106929 by norm_num [V2Sound.qrToQ]] at h

theorem aC2hP_mem : siMem aC2hP (6627 / 2500 : ℝ) := by
  have h := siMem_packQR56 ⟨6627, 2499⟩; rw [← siPackQR56K_eq] at h
  rwa [show (V2Sound.qrToQ ⟨6627, 2499⟩ : ℝ) = 6627 / 2500 by norm_num [V2Sound.qrToQ]] at h

theorem aC2hMHi_mem : siMem aC2hMHi (15397 / 6250 : ℝ) := by
  have h := siMem_packQR56 ⟨15397, 6249⟩; rw [← siPackQR56K_eq] at h
  rwa [show (V2Sound.qrToQ ⟨15397, 6249⟩ : ℝ) = 15397 / 6250 by norm_num [V2Sound.qrToQ]] at h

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
  rw [siPackQR56K_eq]; exact siMem_packQR56 q

theorem siAtanValue56K_eq_pub (I : SI) : siAtanValue56K I = siAtanValue56 I := by
  have h := sAtanJet56K_eq (mkSBox56 ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩) (.const I)
  exact congrArg (fun o => (o.getD (.const .zero)).val) h

private theorem natCeilDivK_eq_pub (a b : Nat) : natCeilDivK a b = natCeilDiv a b := rfl

theorem siAtanFirst56K_eq_pub (V : SI) : siAtanFirst56K V = siAtanFirst56 V := by
  cases V <;> simp only [siAtanFirst56K, siAtanFirst56, siAbsK_eq, natCeilDivK_eq_pub] <;> rfl

theorem siCapTight56K_eq_pub (VB : SI) : siCapTight56K VB = siCapTight56 VB := by
  unfold siCapTight56K siCapTight56
  have hmin : ∀ a b : Nat, natMinK a b = min a b := fun a b => by
    unfold natMinK; rw [bool_casesOn_ble]
    by_cases h : a ≤ b
    · simp [h, Nat.min_eq_left h]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]
  have hadd : ∀ a b : Nat, Nat.add a b = a + b := fun _ _ => rfl
  have hmul : ∀ a b : Nat, Nat.mul a b = a * b := fun _ _ => rfl
  have h2R : siAbs VB + siAbs VB = 2 * siAbs VB := by omega
  cases VB <;>
    simp only [siAbsK_eq, nat_shiftLeft_eq_mul_pow, bool_casesOn_ble,
      hmin, natCeilDivK_eq_pub, hadd, hmul, h2R]

theorem ziAbsA_eq (a : SI) : ziAbsA a = siAbs a := by
  cases a with
  | zero | pos _ _ | neg _ _ => rfl
  | mix a b => exact bool_casesOn_ble a b a b

theorem ziInfA_eq (v : SI) (r : Nat) : ziInfA v r = siInflate v r := by
  unfold ziInfA; rw [bool_casesOn_beq]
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

theorem siMem_ziInfA {I : SI} {c v : ℝ} {r : Nat}
    (hc : siMem I c) (hbd : |v - c| ≤ (r : ℝ) / (pSNat56 : ℝ)) :
    siMem (ziInfA I r) v := by
  rw [ziInfA_eq]; exact siMem_inflate hc hbd

theorem ztMulA_ge (a w : Nat) :
    (a : ℝ) * (w : ℝ) / (pSNat56 : ℝ) ≤ (ztMulA a w : ℝ) := by
  unfold ztMulA; rw [bool_casesOn_beq]
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte]
    have h := nat_div_le_shiftRight56_add_one (a * w)
    rw [Nat.cast_mul] at h; exact h

theorem shiftRight1_add1_ge (q : Nat) : (q : ℝ) / 2 ≤ ((Nat.shiftRight (Nat.add q 1) 1 : Nat) : ℝ) := by
  rw [nat_shiftRight_eq_div_pow]
  have hnat : q ≤ 2 * ((q + 1) / 2) := by omega
  have hR : (q : ℝ) ≤ 2 * (((q + 1) / 2 : Nat) : ℝ) := by exact_mod_cast hnat
  linarith

theorem ztSum6_bound (w : Fin 6 → Nat) (a : Fin 6 → Nat) (y : Fin 6 → ℝ) (v : Fin 6 → ℝ)
    (hy : ∀ k, |y k| ≤ (w k : ℝ) / (pSNat56 : ℝ))
    (hv : ∀ k, |v k| ≤ (a k : ℝ) / (pSNat56 : ℝ)) :
    |∑ k : Fin 6, y k * v k| ≤
      ((((ztMulA (a 0) (w 0) + ztMulA (a 1) (w 1)) + (ztMulA (a 2) (w 2) + ztMulA (a 3) (w 3))) +
        (ztMulA (a 4) (w 4) + ztMulA (a 5) (w 5)) : Nat) : ℝ) / (pSNat56 : ℝ) := by
  have hpS := pSNat56_pos_R
  have h1 : |∑ k : Fin 6, y k * v k| ≤ ∑ k : Fin 6, (ztMulA (a k) (w k) : ℝ) / (pSNat56 : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    have hm := mul_le_mul (hy k) (hv k) (abs_nonneg _) (by positivity)
    have h3 := div_le_div_of_nonneg_right (ztMulA_ge (a k) (w k)) hpS.le
    have hrw : (w k : ℝ) / (pSNat56 : ℝ) * ((a k : ℝ) / (pSNat56 : ℝ)) =
        (a k : ℝ) * (w k : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) := by ring
    linarith
  rw [← Finset.sum_div] at h1
  have hr : (∑ i : Fin 6, (ztMulA (a i) (w i) : ℝ)) =
      ((((ztMulA (a 0) (w 0) + ztMulA (a 1) (w 1)) + (ztMulA (a 2) (w 2) + ztMulA (a 3) (w 3))) +
        (ztMulA (a 4) (w 4) + ztMulA (a 5) (w 5)) : Nat) : ℝ) := by
    rw [Fin.sum_univ_six]; simp only [Nat.cast_add]; ring
  rwa [hr] at h1

theorem aCalcVBPB_mem {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    siMem (aCalcVBPB (mkSBox56 b) A).1 (f x) ∧
    (∀ i : Fin 6, siMem (fgGet (aCalcVBPB (mkSBox56 b) A).2 i) (partial1 i f x)) := by
  set box := mkSBox56 b
  have hb : SBoxOk box b := mkSBox56_ok hA.valid
  have hpS := pSNat56_pos_R
  have hδ : ∀ k : Fin 6, |x k - boxMidV2 b k| ≤ (box.w.get k : ℝ) / (pSNat56 : ℝ) :=
    sBoxOk_delta_bound hb hx
  let r : Fin 6 → Nat := fun i =>
    Nat.add (Nat.add (Nat.add (ztMulA (ziAbsA (fhGet A.h i 0)) (box.w.get 0))
                              (ztMulA (ziAbsA (fhGet A.h i 1)) (box.w.get 1)))
                     (Nat.add (ztMulA (ziAbsA (fhGet A.h i 2)) (box.w.get 2))
                              (ztMulA (ziAbsA (fhGet A.h i 3)) (box.w.get 3))))
            (Nat.add (ztMulA (ziAbsA (fhGet A.h i 4)) (box.w.get 4))
                     (ztMulA (ziAbsA (fhGet A.h i 5)) (box.w.get 5)))
  have hrow_of : ∀ (ξ : Fin 6 → ℝ), boxMemV2 b ξ → ∀ (i : Fin 6),
      |∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i f ξ| ≤ (r i : ℝ) / (pSNat56 : ℝ) := fun ξ hξ i =>
    ztSum6_bound (fun k => box.w.get k) (fun k => ziAbsA (fhGet A.h i k))
      (fun k => x k - boxMidV2 b k) (fun k => partial2 k i f ξ) hδ
      (fun k => by rw [ziAbsA_eq]; exact siMem_abs (hA.e_mem i k ξ hξ))
  constructor
  · obtain ⟨ξ, hξ, hT⟩ := taylorN_exact_point (D := {y | boxMemV2 b y})
      hA.mid_mem (fun y hy t ht => sBoxOk_convex hb hy t ht) hA.diff2 hx
    have hgl := ztSum6_bound (fun k => box.w.get k) (fun k => ziAbsA (fgGet A.g k))
      (fun k => x k - boxMidV2 b k) (fun k => partial1 k f (boxMidV2 b)) hδ
      (fun k => by rw [ziAbsA_eq]; exact siMem_abs (hA.g_mem k))
    have hinner : ∀ i : Fin 6, |∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ| ≤
        ((box.w.get i : ℝ) / (pSNat56 : ℝ)) * ((r i : ℝ) / (pSNat56 : ℝ)) := fun i => by
      rw [show ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ =
          (x i - boxMidV2 b i) * ∑ j : Fin 6, (x j - boxMidV2 b j) * partial2 j i f ξ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      rw [abs_mul]; exact mul_le_mul (hδ i) (hrow_of ξ hξ i) (abs_nonneg _) (by positivity)
    have hsum_le : |∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ| ≤
        (∑ i : Fin 6, (ztMulA (r i) (box.w.get i) : ℝ)) / (pSNat56 : ℝ) := by
      rw [Finset.sum_div]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      have h3 := div_le_div_of_nonneg_right (ztMulA_ge (r i) (box.w.get i)) hpS.le
      have hrw : (box.w.get i : ℝ) / (pSNat56 : ℝ) * ((r i : ℝ) / (pSNat56 : ℝ)) =
          (r i : ℝ) * (box.w.get i : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) := by ring
      exact le_trans (hinner i) (by linarith)
    set glN := Nat.add (Nat.add (Nat.add (ztMulA (ziAbsA A.g.g0) box.w.w0) (ztMulA (ziAbsA A.g.g1) box.w.w1))
      (Nat.add (ztMulA (ziAbsA A.g.g2) box.w.w2) (ztMulA (ziAbsA A.g.g3) box.w.w3)))
      (Nat.add (ztMulA (ziAbsA A.g.g4) box.w.w4) (ztMulA (ziAbsA A.g.g5) box.w.w5))
    set qN := Nat.add (Nat.add (Nat.add (ztMulA (r 0) box.w.w0) (ztMulA (r 1) box.w.w1))
      (Nat.add (ztMulA (r 2) box.w.w2) (ztMulA (r 3) box.w.w3)))
      (Nat.add (ztMulA (r 4) box.w.w4) (ztMulA (r 5) box.w.w5))
    have hq_bd : |(1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ| ≤
        ((Nat.shiftRight (Nat.add qN 1) 1 : Nat) : ℝ) / (pSNat56 : ℝ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hhalf := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hqsr := div_le_div_of_nonneg_right (shiftRight1_add1_ge qN) hpS.le
      have hsum_eq : (∑ i : Fin 6, (ztMulA (r i) (box.w.get i) : ℝ)) = (qN : ℝ) := by
        rw [Fin.sum_univ_six]; simp only [qN, SBoxW.get, Nat.add_eq, Nat.cast_add]; ring
      rw [hsum_eq] at hhalf
      have hsr : ((qN.add 1).shiftRight 1 : Nat) = Nat.shiftRight (Nat.add qN 1) 1 := rfl
      rw [hsr]
      have heq_h : (1 / 2 : ℝ) * ((qN : ℝ) / (pSNat56 : ℝ)) = ((qN : ℝ) / 2) / (pSNat56 : ℝ) := by ring
      linarith
    have hgl' : |∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k f (boxMidV2 b)| ≤ (glN : ℝ) / (pSNat56 : ℝ) := by
      simpa [glN, fgGet, SBoxW.get] using hgl
    have hdiff : f x - f (boxMidV2 b) =
        (∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k f (boxMidV2 b)) +
        (1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ := by linarith
    have htri := abs_add_le
      (∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k f (boxMidV2 b))
      ((1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ)
    have htot : |f x - f (boxMidV2 b)| ≤ ((Nat.add glN (Nat.shiftRight (Nat.add qN 1) 1) : Nat) : ℝ) / (pSNat56 : ℝ) := by
      rw [hdiff, show Nat.add glN (Nat.shiftRight (Nat.add qN 1) 1) = glN + Nat.shiftRight (Nat.add qN 1) 1 from rfl, Nat.cast_add, add_div]; linarith
    have heq : (aCalcVBPB box A).1 = ziInfA A.v (Nat.add glN (Nat.shiftRight (Nat.add qN 1) 1)) := by
      simp [aCalcVBPB, glN, qN, r, fhGet, SBoxW.get]
    rw [heq]; exact siMem_ziInfA hA.v_mem htot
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
    unfold aCalcVBPB; dsimp only
    have hgi := hA.g_mem i
    fin_cases i <;> exact siMem_ziInfA hgi (by simpa [r, fgGet, fhGet, SBoxW.get] using hr)

/-! ## 3. Core `AJ` Combinator Soundness -/

theorem aNeg_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => -f x) (aNeg A) where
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

theorem aAdd_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B) :
    AEncl b (fun x => f x + g x) (aAdd A B) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).add (hB.diff2 x hx)
  v_mem := siMem_addK hA.v_mem hB.v_mem
  g_mem := fun i => by
    have hm := hA.mid_mem
    rw [partial1_add ((hA.diff2 _ hm).of_le (by norm_num)) ((hB.diff2 _ hm).of_le (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    fin_cases i <;> exact siMem_addK hga hgb
  e_mem := fun i j ξ hξ => by
    rw [partial2_add (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have hea := hA.e_mem i j ξ hξ; have heb := hB.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_addK hea heb

theorem aSub_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B) :
    AEncl b (fun x => f x - g x) (aSub A B) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).sub (hB.diff2 x hx)
  v_mem := siMem_subK hA.v_mem hB.v_mem
  g_mem := fun i => by
    have hm := hA.mid_mem
    rw [partial1_sub ((hA.diff2 _ hm).of_le (by norm_num)) ((hB.diff2 _ hm).of_le (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    fin_cases i <;> exact siMem_subK hga hgb
  e_mem := fun i j ξ hξ => by
    rw [partial2_sub (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have hea := hA.e_mem i j ξ hξ; have heb := hB.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_subK hea heb

theorem aMulK_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) {kI : SI} {kR : ℝ} (hk : siMem kI kR) :
    AEncl b (fun x => f x * kR) (aMulK A kI) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul contDiffAt_const
  v_mem := siMem_mul56K hA.v_mem hk
  g_mem := fun i => by
    have hm := hA.mid_mem
    rw [partial1_mul ((hA.diff2 _ hm).of_le (by norm_num)) contDiffAt_const i]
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

theorem aDbl_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => f x + f x) (aDbl A) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).add (hA.diff2 x hx)
  v_mem := siMem_dblK hA.v_mem
  g_mem := fun i => by
    have hm := hA.mid_mem
    rw [partial1_add ((hA.diff2 _ hm).of_le (by norm_num)) ((hA.diff2 _ hm).of_le (by norm_num)) i]
    have hga := hA.g_mem i
    fin_cases i <;> exact siMem_dblK hga
  e_mem := fun i j ξ hξ => by
    rw [partial2_add (hA.diff2 ξ hξ) (hA.diff2 ξ hξ) j i]
    have hea := hA.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_dblK hea

theorem aMulWith_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B)
    {VA VB : SI} {PA PB : FG}
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (hPB : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PB i) (partial1 i g x)) :
    AEncl b (fun x => f x * g x) (aMulWith A B VA PA VB PB) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)
  v_mem := siMem_mul56K hA.v_mem hB.v_mem
  g_mem := fun i => by
    have hm := hA.mid_mem
    rw [partial1_mul ((hA.diff2 _ hm).of_le (by norm_num)) ((hB.diff2 _ hm).of_le (by norm_num)) i,
        mul_comm (f (boxMidV2 b)), mul_comm (g (boxMidV2 b))]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    fin_cases i <;>
      exact siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
  e_mem := fun i j ξ hξ => by
    rw [partial2_mul (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have go : ∀ (i' j' : Fin 6),
        siMem (meFA VA VB (fhGet A.h i' j') (fhGet B.h i' j')
          (fgGet PA i') (fgGet PA j') (fgGet PB i') (fgGet PB j'))
          ((partial2 j' i' g ξ * f ξ + partial1 i' g ξ * partial1 j' f ξ) +
           (partial2 j' i' f ξ * g ξ + partial1 i' f ξ * partial1 j' g ξ)) := fun i' j' => by
      unfold meFA
      exact siMem_addK
        (siMem_addK (siMem_mul56K (hB.e_mem i' j' ξ hξ) (hVA ξ hξ))
                    (siMem_mul56K (hPB ξ hξ i') (hPA ξ hξ j')))
        (siMem_addK (siMem_mul56K (hA.e_mem i' j' ξ hξ) (hVB ξ hξ))
                    (siMem_mul56K (hPA ξ hξ i') (hPB ξ hξ j')))
    by_cases hle : j.val ≤ i.val
    · have h1 := go i j
      have heq : fhGet (aMulWith A B VA PA VB PB).h i j =
          meFA VA VB (fhGet A.h i j) (fhGet B.h i j) (fgGet PA i) (fgGet PA j) (fgGet PB i) (fgGet PB j) := by
        fin_cases i <;> fin_cases j <;> simp_all [fhGet, fgGet, aMulWith]
      rw [heq]; convert h1 using 1; ring
    · have h1 := go j i
      have heq : fhGet (aMulWith A B VA PA VB PB).h i j =
          meFA VA VB (fhGet A.h j i) (fhGet B.h j i) (fgGet PA j) (fgGet PA i) (fgGet PB j) (fgGet PB i) := by
        fin_cases i <;> fin_cases j <;> simp_all [fhGet, fgGet, aMulWith]
      rw [heq, partial2_comm (hA.diff2 ξ hξ) j i, partial2_comm (hB.diff2 ξ hξ) j i]
      convert h1 using 1; ring

theorem aUnary_encl {b : CBox6} (u : ℝ → ℝ) {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) {PA : FG} {uV uFv uFb uSb : SI}
    (hPA : ∀ x, boxMemV2 b x → ∀ i : Fin 6, siMem (fgGet PA i) (partial1 i f x))
    (huC2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 u (f x))
    (huV : siMem uV (u (f (boxMidV2 b))))
    (huFv : siMem uFv (deriv u (f (boxMidV2 b))))
    (huFb : ∀ x, boxMemV2 b x → siMem uFb (deriv u (f x)))
    (huSb : ∀ x, boxMemV2 b x → siMem uSb (deriv (deriv u) (f x))) :
    AEncl b (fun x => u (f x)) (aUnary A PA uV uFv uFb uSb) where
  valid := hA.valid
  diff2 := fun x hx => (huC2 x hx).comp x (hA.diff2 x hx)
  v_mem := huV
  g_mem := fun i => by
    have hm := hA.mid_mem
    change siMem _ (partial1 i (u ∘ f) (boxMidV2 b))
    rw [partial1_comp ((huC2 _ hm).of_le (by norm_num)) ((hA.diff2 _ hm).of_le (by norm_num)) i, mul_comm]
    have hga := hA.g_mem i
    fin_cases i <;> exact siMem_mul56K hga huFv
  e_mem := fun i j ξ hξ => by
    change siMem _ (partial2 j i (u ∘ f) ξ)
    rw [partial2_comp (huC2 ξ hξ) (hA.diff2 ξ hξ) j i]
    have go : ∀ (i' j' : Fin 6),
        siMem (siAddK (siMul56K (siMul56K (fgGet PA j') uSb) (fgGet PA i'))
                      (siMul56K (fhGet A.h i' j') uFb))
          (deriv (deriv u) (f ξ) * partial1 j' f ξ * partial1 i' f ξ +
           deriv u (f ξ) * partial2 j' i' f ξ) := fun i' j' => by
      have h1 := siMem_mul56K (siMem_mul56K (hPA ξ hξ j') (huSb ξ hξ)) (hPA ξ hξ i')
      have h2 := siMem_mul56K (hA.e_mem i' j' ξ hξ) (huFb ξ hξ) ; convert siMem_addK h1 h2 using 1; ring
    by_cases hle : j.val ≤ i.val
    · have h1 := go i j
      have heq : fhGet (aUnary A PA uV uFv uFb uSb).h i j =
          siAddK (siMul56K (siMul56K (fgGet PA j) uSb) (fgGet PA i)) (siMul56K (fhGet A.h i j) uFb) := by
        fin_cases i <;> fin_cases j <;> simp_all [fhGet, fgGet, aUnary]
      rw [heq]; exact h1
    · have h1 := go j i
      have heq : fhGet (aUnary A PA uV uFv uFb uSb).h i j =
          siAddK (siMul56K (siMul56K (fgGet PA i) uSb) (fgGet PA j)) (siMul56K (fhGet A.h j i) uFb) := by
        fin_cases i <;> fin_cases j <;> simp_all [fhGet, fgGet, aUnary]
      rw [heq, partial2_comm (hA.diff2 ξ hξ) j i]
      convert h1 using 1; ring

private theorem deriv_inv_a {t : ℝ} (ht : t ≠ 0) :
    deriv (fun s : ℝ => s⁻¹) t = -(t⁻¹ * t⁻¹) := by
  rw [(hasDerivAt_inv ht).deriv]; field_simp [ht]

private theorem deriv2_inv_a {t : ℝ} (ht : t ≠ 0) :
    deriv (deriv (fun s : ℝ => s⁻¹)) t = (t⁻¹ * t⁻¹ * t⁻¹) + (t⁻¹ * t⁻¹ * t⁻¹) := by
  have hev : deriv (fun s : ℝ => s⁻¹) =ᶠ[𝓝 t] fun s : ℝ => -(s ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs; exact (hasDerivAt_inv hs).deriv
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun s : ℝ => -(s ^ 2)⁻¹) _ t := (h1.inv (pow_ne_zero 2 ht)).neg
  rw [h2.deriv]; field_simp [ht]; ring

private theorem deriv_sqrt_a {t : ℝ} (ht : 0 < t) :
    deriv Real.sqrt t = (2 * Real.sqrt t)⁻¹ := by
  simpa [one_div] using (Real.hasDerivAt_sqrt (ne_of_gt ht)).deriv

private theorem deriv2_sqrt_a {t : ℝ} (ht : 0 < t) :
    deriv (deriv Real.sqrt) t = -((2 * Real.sqrt t)⁻¹ * (2 * t)⁻¹) := by
  have hev : deriv Real.sqrt =ᶠ[𝓝 t] fun s : ℝ => (2 * Real.sqrt s)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; exact deriv_sqrt_a hs
  rw [hev.deriv_eq]
  have hsq : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have h1 := (Real.hasDerivAt_sqrt (ne_of_gt ht)).const_mul 2
  have h2 : HasDerivAt (fun s : ℝ => (2 * Real.sqrt s)⁻¹) _ t := h1.inv (mul_ne_zero two_ne_zero hsq)
  rw [h2.deriv]
  have hsq2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  field_simp [ne_of_gt ht, hsq]; nlinarith

private theorem deriv2_arctan_a (t : ℝ) :
    deriv (deriv Real.arctan) t = (-2 * t) / (1 + t ^ 2) ^ 2 := by
  have hev : deriv Real.arctan =ᶠ[𝓝 t] fun s : ℝ => (1 + s ^ 2)⁻¹ :=
    Filter.Eventually.of_forall fun s => by simp [one_div, (Real.hasDerivAt_arctan s).deriv]
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s ^ 2) (0 + 2 * t ^ (2 - 1)) t :=
    (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
  have h2 : HasDerivAt (fun s : ℝ => (1 + s ^ 2)⁻¹) _ t := h1.inv (by positivity : (1 + t ^ 2) ≠ 0)
  rw [h2.deriv]; ring

theorem aInvPos_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A R : AJ}
    (hA : AEncl b f A) (hR : aInvPos (mkSBox56 b) A = some R) :
    (∀ x, boxMemV2 b x → 0 < f x) ∧ AEncl b (fun x => (f x)⁻¹) R := by
  unfold aInvPos at hR; dsimp only at hR
  set VB := (aCalcVBPB (mkSBox56 b) A).1
  set PA := (aCalcVBPB (mkSBox56 b) A).2
  cases hV : siInvPos56K A.v with
  | none => simp [VB, PA, hV] at hR
  | some iv =>
    cases hB : siInvPos56K VB with
    | none => simp [VB, PA, hV, hB] at hR
    | some ib =>
      simp only [VB, PA, hV, hB, Option.some.injEq] at hR; subst hR
      rw [siInvPos56K_eq] at hV hB
      have hvb_pa := fun (x : Fin 6 → ℝ) (hx : boxMemV2 b x) => aCalcVBPB_mem hA hx
      obtain ⟨hposM, hiv⟩ := siMem_invPos56 hV hA.v_mem
      have hposAll : ∀ x, boxMemV2 b x → 0 < f x := fun x hx => (siMem_invPos56 hB (hvb_pa x hx).1).1
      refine ⟨hposAll, aUnary_encl (fun s => s⁻¹) hA (fun x hx => (hvb_pa x hx).2)
        (fun x hx => contDiffAt_inv ℝ (ne_of_gt (hposAll x hx))) hiv ?_ ?_ ?_⟩
      · rw [deriv_inv_a (ne_of_gt hposM)]; exact siMem_negK (siMem_mul56K hiv hiv)
      · intro x hx
        obtain ⟨hp, hm⟩ := siMem_invPos56 hB (hvb_pa x hx).1
        rw [deriv_inv_a (ne_of_gt hp)]; exact siMem_negK (siMem_mul56K hm hm)
      · intro x hx
        obtain ⟨hp, hm⟩ := siMem_invPos56 hB (hvb_pa x hx).1
        rw [deriv2_inv_a (ne_of_gt hp)]; exact siMem_dblK (siMem_mul56K (siMem_mul56K hm hm) hm)

theorem aSqrt_encl {b : CBox6} {p0 p1 p2 p3 : QR} {f : (Fin 6 → ℝ) → ℝ} {A R : AJ}
    (hA : AEncl b f A) (hR : aSqrt (mkSBox56 b) p0 p1 p2 p3 A = some R) :
    (∀ x, boxMemV2 b x → 0 < f x) ∧ AEncl b (fun x => Real.sqrt (f x)) R := by
  unfold aSqrt at hR; dsimp only at hR
  set VB := (aCalcVBPB (mkSBox56 b) A).1
  set PA := (aCalcVBPB (mkSBox56 b) A).2
  cases hV : siSqrtBr56K A.v p0 p1 with
  | none => simp [VB, PA, hV] at hR
  | some uV =>
    cases hB : siSqrtBr56K VB p2 p3 with
    | none => simp [VB, PA, hV, hB] at hR
    | some uB =>
      cases hFv : siInvPos56K (siDblK uV) with
      | none => simp [VB, PA, hV, hB, hFv] at hR
      | some uFv =>
        cases hFb : siInvPos56K (siDblK uB) with
        | none => simp [VB, PA, hV, hB, hFv, hFb] at hR
        | some uFb =>
          cases hI2 : siInvPos56K (siDblK VB) with
          | none => simp [VB, PA, hV, hB, hFv, hFb, hI2] at hR
          | some i2VB =>
            simp only [VB, PA, hV, hB, hFv, hFb, hI2, Option.some.injEq] at hR; subst hR
            rw [siSqrtBr56K_eq] at hV hB
            rw [siInvPos56K_eq, siDblK_eq] at hFv hFb hI2
            have hvb_pa := fun (x : Fin 6 → ℝ) (hx : boxMemV2 b x) => aCalcVBPB_mem hA hx
            obtain ⟨hposM, huV⟩ := siMem_sqrtBr56 hV hA.v_mem
            have hposAll : ∀ x, boxMemV2 b x → 0 < f x := fun x hx => (siMem_sqrtBr56 hB (hvb_pa x hx).1).1
            refine ⟨hposAll, aUnary_encl Real.sqrt hA (fun x hx => (hvb_pa x hx).2)
              (fun x hx => Real.contDiffAt_sqrt (ne_of_gt (hposAll x hx))) huV ?_ ?_ ?_⟩
            · rw [deriv_sqrt_a hposM, two_mul]; exact (siMem_invPos56 hFv (siMem_dbl huV)).2
            · intro x hx
              obtain ⟨hpx, huBx⟩ := siMem_sqrtBr56 hB (hvb_pa x hx).1
              rw [deriv_sqrt_a hpx, two_mul]; exact (siMem_invPos56 hFb (siMem_dbl huBx)).2
            · intro x hx
              obtain ⟨hpx, huBx⟩ := siMem_sqrtBr56 hB (hvb_pa x hx).1
              rw [deriv2_sqrt_a hpx, two_mul, two_mul]
              exact siMem_negK (siMem_mul56K (siMem_invPos56 hFb (siMem_dbl huBx)).2
                (siMem_invPos56 hI2 (siMem_dbl (hvb_pa x hx).1)).2)

theorem aAtan_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => Real.arctan (f x)) (aAtan (mkSBox56 b) A) := by
  unfold aAtan; dsimp only
  have hvb_pa := fun (x : Fin 6 → ℝ) (hx : boxMemV2 b x) => aCalcVBPB_mem hA hx
  refine aUnary_encl Real.arctan hA (fun x hx => (hvb_pa x hx).2)
    (fun _ _ => Real.contDiff_arctan.contDiffAt)
    (by rw [siAtanValue56K_eq_pub]; exact siMem_atanValue56 hA.v_mem)
    (by rw [siAtanFirst56K_eq_pub, (Real.hasDerivAt_arctan _).deriv, one_div]; exact siMem_atanFirst56 hA.v_mem)
    (fun x hx => by rw [siAtanFirst56K_eq_pub, (Real.hasDerivAt_arctan _).deriv, one_div]; exact siMem_atanFirst56 (hvb_pa x hx).1)
    (fun x hx => by rw [siCapTight56K_eq_pub, deriv2_arctan_a]; exact siMem_capTight56 (hvb_pa x hx).1)

/-! ## 4. Analytic `dx_0..dx_5` and `Delta` Soundness -/

theorem partial1_eq_of_hd {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (i : Fin 6) {v : ℝ}
    (hd : HasDerivAt (fun t => f (Function.update x i t)) v (x i)) :
    partial1 i f x = v := by
  have h1 : HasDerivAt (fun s => Function.update x i s) (coord i) (x i) := by
    have hupd : (fun s => Function.update x i s) = (fun s => x + (s - x i) • coord i) := by
      funext s k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord]
      by_cases h : k = i <;> simp [Function.update, Pi.single, h]
    rw [hupd]
    exact (((hasDerivAt_id (x i)).sub_const (x i)).smul_const (coord i) |>.const_add x).congr_deriv (by simp)
  have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact (hf.differentiableAt one_ne_zero).hasFDerivAt
  exact (hfd.comp_hasDerivAt (x i) h1).unique hd

theorem contDiff_coord6 (k : Fin 6) : ContDiff ℝ 2 (fun x : Fin 6 → ℝ => x k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).contDiff

theorem contDiff_sq6 (k : Fin 6) : ContDiff ℝ 2 (fun x : Fin 6 → ℝ => x k * x k) :=
  (contDiff_coord6 k).mul (contDiff_coord6 k)

theorem contDiff_dXPartY (m : Nat) : ContDiff ℝ 2 (dXPartY m) := by
  have h := contDiff_sq6
  match m with
  | 0 => change ContDiff ℝ 2 (fun x => g4dDX1 _ _ _ _ _ _); unfold g4dDX1; fun_prop
  | 1 => change ContDiff ℝ 2 (fun x => g4dDX2 _ _ _ _ _ _); unfold g4dDX2; fun_prop
  | 2 => change ContDiff ℝ 2 (fun x => g4dDX3 _ _ _ _ _ _); unfold g4dDX3; fun_prop
  | 3 => change ContDiff ℝ 2 (fun x => deltaX4 _ _ _ _ _ _); unfold deltaX4; fun_prop
  | 4 => change ContDiff ℝ 2 (fun x => deltaX5 _ _ _ _ _ _); unfold deltaX5; fun_prop
  | _ + 5 => change ContDiff ℝ 2 (fun x => g4dDX6 _ _ _ _ _ _); unfold g4dDX6; fun_prop

theorem contDiff_deltaXY : ContDiff ℝ 2 deltaXY := by
  unfold deltaXY deltaX; fun_prop

theorem hd_upd_sq (x : Fin 6 → ℝ) (i k : Fin 6) :
    HasDerivAt (fun t => Function.update x i t k * Function.update x i t k)
      (if k = i then 2 * x i else 0) (x i) := by
  by_cases h : k = i
  · subst h; simp only [Function.update_self, ↓reduceIte]
    exact ((hasDerivAt_id (x k)).mul (hasDerivAt_id (x k))).congr_deriv (by simp; ring)
  · simp only [Function.update_of_ne h, h, ↓reduceIte]
    exact hasDerivAt_const (x i) (x k * x k)

theorem hd_upd_y (x : Fin 6 → ℝ) (i k : Fin 6) :
    HasDerivAt (fun t => Function.update x i t k) (if k = i then 1 else 0) (x i) := by
  by_cases h : k = i
  · subst h; simp only [Function.update_self, ↓reduceIte]; exact hasDerivAt_id (x k)
  · simp only [Function.update_of_ne h, h, ↓reduceIte]; exact hasDerivAt_const (x i) (x k)

private theorem val3_a : (3 : Fin 6).val = 3 := rfl
private theorem val4_a : (4 : Fin 6).val = 4 := rfl
private theorem val5_a : (5 : Fin 6).val = 5 := rfl
private theorem fin6_a (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp

theorem partial1_2y_lin (i : Fin 6) (c0 c1 c2 c3 c4 c5 : ℝ) (x : Fin 6 → ℝ) (j : Fin 6) :
    partial1 j (fun y => (y i + y i) * (c0*(y 0*y 0) + c1*(y 1*y 1) + c2*(y 2*y 2) + c3*(y 3*y 3) + c4*(y 4*y 4) + c5*(y 5*y 5))) x =
      (if j = i then (c0*(x 0*x 0) + c1*(x 1*x 1) + c2*(x 2*x 2) + c3*(x 3*x 3) + c4*(x 4*x 4) + c5*(x 5*x 5)) +
                     (c0*(x 0*x 0) + c1*(x 1*x 1) + c2*(x 2*x 2) + c3*(x 3*x 3) + c4*(x 4*x 4) + c5*(x 5*x 5)) else 0) +
      ((x i * x j) + (x i * x j) + ((x i * x j) + (x i * x j))) *
        (match j.val with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ => c5) := by
  have hC1 : ContDiffAt ℝ 1 (fun y : Fin 6 → ℝ => (y i + y i) * (c0*(y 0*y 0) + c1*(y 1*y 1) + c2*(y 2*y 2) + c3*(y 3*y 3) + c4*(y 4*y 4) + c5*(y 5*y 5))) x := by
    have := contDiff_coord6; have := contDiff_sq6; fun_prop
  apply partial1_eq_of_hd hC1 j
  have hL := ((((((hd_upd_sq x j 0).const_mul c0).add ((hd_upd_sq x j 1).const_mul c1)).add
    ((hd_upd_sq x j 2).const_mul c2)).add ((hd_upd_sq x j 3).const_mul c3)).add
    ((hd_upd_sq x j 4).const_mul c4)).add ((hd_upd_sq x j 5).const_mul c5)
  have hY := (hd_upd_y x j i).add (hd_upd_y x j i)
  refine (hY.mul hL).congr_deriv ?_
  by_cases hji : j = i
  · subst hji; rcases fin6_a j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> ring
  · have hne : i ≠ j := Ne.symm hji
    rcases fin6_a j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [hji, hne]; try (ring))

private theorem mkDxV_mem {x1 x2 x3 x4 x5 x6 S : SI} {r1 r2 r3 r4 r5 r6 rS : ℝ}
    (h1 : siMem x1 r1) (h2 : siMem x2 r2) (h3 : siMem x3 r3)
    (h4 : siMem x4 r4) (h5 : siMem x5 r5) (h6 : siMem x6 r6) (hS : siMem S rS) :
    siMem (mkDxV x1 x2 x3 x4 x5 x6 S)
      ((r5 - r3) * (r2 - r6) + r1 * (rS - (r1 + r1) - ((r4 + r4) + r4))) := by
  unfold mkDxV
  exact siMem_addK (siMem_mul56K (siMem_subK h5 h3) (siMem_subK h2 h6))
    (siMem_mul56K h1 (siMem_subK (siMem_subK hS (siMem_dblK h1)) (siMem_addK (siMem_dblK h4) h4)))

theorem dXPartY_0_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i (dXPartY 0) x = (x i + x i) * (match i.val with
  | 0 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (-2 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 1 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x 4*x 4) + (-1 : ℝ)*(x 5*x 5)
  | 2 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (-1 : ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 3 => (-2 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (-2 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 4 => (0 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (-1 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 5 => (0 : ℝ)*(x 0*x 0) + (-1 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | _ => 0) := by
  have hfun : dXPartY 0 = fun y => ((y 5*y 5 - y 4*y 4) * (y 2*y 2 - y 1*y 1) + (y 3*y 3) * ((y 0*y 0 + y 1*y 1 + y 2*y 2 + y 3*y 3 + y 4*y 4 + y 5*y 5) - 2*(y 3*y 3) - 3*(y 0*y 0))) := by
    funext y; rw [← dXPartY_eq_dX4_0]; unfold deltaX4; ring
  rw [hfun]
  apply partial1_eq_of_hd (by rw [← hfun]; exact (contDiff_dXPartY 0).contDiffAt.of_le (by norm_num)) i
  have hS := (((((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).add (hd_upd_sq x i 2)).add (hd_upd_sq x i 3)).add (hd_upd_sq x i 4)).add (hd_upd_sq x i 5)
  have hd := (((hd_upd_sq x i 5).sub (hd_upd_sq x i 4)).mul ((hd_upd_sq x i 2).sub (hd_upd_sq x i 1))).add ((hd_upd_sq x i 3).mul ((hS.sub ((hd_upd_sq x i 3).const_mul 2)).sub ((hd_upd_sq x i 0).const_mul 3)))
  refine hd.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> ring

theorem mkDx0A_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hS : siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2 + boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b (dXPartY 0) (mkDx0A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) := by
  refine ⟨hv, fun x _ => (contDiff_dXPartY 0).contDiffAt, ?_, ?_, ?_⟩
  · unfold mkDx0A; dsimp only
    have hv' := mkDxV_mem (hx 3) (hx 2) (hx 4) (hx 0) (hx 5) (hx 1) hS
    rw [← dXPartY_eq_dX4_0]; unfold deltaX4; convert hv' using 1; ring
  · intro i; rw [dXPartY_0_p1]; unfold mkDx0A; dsimp only
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := siMem_negK (siMem_dblK (hx 3)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 0) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 3)) ((hx 4))) ((hx 5)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 1) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 3)) ((hx 5))) ((hx 4)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 2) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hx 1)) ((hx 2))) ((hx 4))) ((hx 5))) (siMem_addK (siMem_dblK (hx 0)) (siMem_dblK (hx 3))) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 3) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 1)) ((hx 3))) ((hx 2)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 4) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 2)) ((hx 3))) ((hx 1)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 5) hd) using 1; ring
  · intro i j ξ hξ; unfold partial2
    have hp1 : (fun y => partial1 i (dXPartY 0) y) = _ := funext fun y => dXPartY_0_p1 y i
    rw [hp1]; change siMem _ (partial1 j _ ξ)
    unfold mkDx0A; dsimp only
    have hD0 := siMem_negK (siMem_dblK (hX ξ hξ 3))
    have hD1 := siMem_subK (siMem_addK ((hX ξ hξ 3)) ((hX ξ hξ 4))) ((hX ξ hξ 5))
    have hD2 := siMem_subK (siMem_addK ((hX ξ hξ 3)) ((hX ξ hξ 5))) ((hX ξ hξ 4))
    have hD3 := siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 2))) ((hX ξ hξ 4))) ((hX ξ hξ 5))) (siMem_addK (siMem_dblK (hX ξ hξ 0)) (siMem_dblK (hX ξ hξ 3)))
    have hD4 := siMem_subK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 3))) ((hX ξ hξ 2))
    have hD5 := siMem_subK (siMem_addK ((hX ξ hξ 2)) ((hX ξ hξ 3))) ((hX ξ hξ 1))
    have hy30 := hY ξ hξ 3 0 (by decide)
    have hy31 := hY ξ hξ 3 1 (by decide)
    have hy32 := hY ξ hξ 3 2 (by decide)
    have hy41 := hY ξ hξ 4 1 (by decide)
    have hy42 := hY ξ hξ 4 2 (by decide)
    have hy43 := hY ξ hξ 4 3 (by decide)
    have hy51 := hY ξ hξ 5 1 (by decide)
    have hy52 := hY ξ hξ 5 2 (by decide)
    have hy53 := hY ξ hξ 5 3 (by decide)
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases fin6_a j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD0) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK (siMem_dblK hy30)) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD1) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy31) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy41) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy51) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD2) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy32) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy42) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy52) using 1; ring
    · rw [partial1_2y_lin 3 (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK (siMem_dblK hy30)) using 1; ring
    · rw [partial1_2y_lin 3 (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy31) using 1; ring
    · rw [partial1_2y_lin 3 (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy32) using 1; ring
    · rw [partial1_2y_lin 3 (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_subK (siMem_dblK hD3) (siMem_dblK (siMem_dblK (siMem_dblK (hX ξ hξ 3))))) using 1; ring
    · rw [partial1_2y_lin 3 (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy43) using 1; ring
    · rw [partial1_2y_lin 3 (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy53) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy41) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy42) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy43) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD4) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy51) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy52) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy53) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD5) using 1; ring

theorem dXPartY_1_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i (dXPartY 1) x = (x i + x i) * (match i.val with
  | 0 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x 4*x 4) + (-1 : ℝ)*(x 5*x 5)
  | 1 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (-2 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 2 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (-1 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 3 => (1 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (-1 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 4 => (1 : ℝ)*(x 0*x 0) + (-2 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (-2 : ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 5 => (-1 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | _ => 0) := by
  have hfun : dXPartY 1 = fun y => ((y 3*y 3 - y 5*y 5) * (y 0*y 0 - y 2*y 2) + (y 4*y 4) * ((y 0*y 0 + y 1*y 1 + y 2*y 2 + y 3*y 3 + y 4*y 4 + y 5*y 5) - 2*(y 4*y 4) - 3*(y 1*y 1))) := by
    funext y; rw [← dXPartY_eq_dX4_1]; unfold deltaX4; ring
  rw [hfun]
  apply partial1_eq_of_hd (by rw [← hfun]; exact (contDiff_dXPartY 1).contDiffAt.of_le (by norm_num)) i
  have hS := (((((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).add (hd_upd_sq x i 2)).add (hd_upd_sq x i 3)).add (hd_upd_sq x i 4)).add (hd_upd_sq x i 5)
  have hd := (((hd_upd_sq x i 3).sub (hd_upd_sq x i 5)).mul ((hd_upd_sq x i 0).sub (hd_upd_sq x i 2))).add ((hd_upd_sq x i 4).mul ((hS.sub ((hd_upd_sq x i 4).const_mul 2)).sub ((hd_upd_sq x i 1).const_mul 3)))
  refine hd.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> ring

theorem mkDx1A_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hS : siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2 + boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b (dXPartY 1) (mkDx1A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) := by
  refine ⟨hv, fun x _ => (contDiff_dXPartY 1).contDiffAt, ?_, ?_, ?_⟩
  · unfold mkDx1A; dsimp only
    have hv' := mkDxV_mem (hx 4) (hx 0) (hx 5) (hx 1) (hx 3) (hx 2) hS
    rw [← dXPartY_eq_dX4_1]; unfold deltaX4; convert hv' using 1; ring
  · intro i; rw [dXPartY_1_p1]; unfold mkDx1A; dsimp only
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := siMem_subK (siMem_addK ((hx 3)) ((hx 4))) ((hx 5)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 0) hd) using 1; ring
    · have hd := siMem_negK (siMem_dblK (hx 4)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 1) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 4)) ((hx 5))) ((hx 3)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 2) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 0)) ((hx 4))) ((hx 2)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 3) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hx 0)) ((hx 2))) ((hx 3))) ((hx 5))) (siMem_addK (siMem_dblK (hx 1)) (siMem_dblK (hx 4))) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 4) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 2)) ((hx 4))) ((hx 0)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 5) hd) using 1; ring
  · intro i j ξ hξ; unfold partial2
    have hp1 : (fun y => partial1 i (dXPartY 1) y) = _ := funext fun y => dXPartY_1_p1 y i
    rw [hp1]; change siMem _ (partial1 j _ ξ)
    unfold mkDx1A; dsimp only
    have hD0 := siMem_subK (siMem_addK ((hX ξ hξ 3)) ((hX ξ hξ 4))) ((hX ξ hξ 5))
    have hD1 := siMem_negK (siMem_dblK (hX ξ hξ 4))
    have hD2 := siMem_subK (siMem_addK ((hX ξ hξ 4)) ((hX ξ hξ 5))) ((hX ξ hξ 3))
    have hD3 := siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 4))) ((hX ξ hξ 2))
    have hD4 := siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 2))) ((hX ξ hξ 3))) ((hX ξ hξ 5))) (siMem_addK (siMem_dblK (hX ξ hξ 1)) (siMem_dblK (hX ξ hξ 4)))
    have hD5 := siMem_subK (siMem_addK ((hX ξ hξ 2)) ((hX ξ hξ 4))) ((hX ξ hξ 0))
    have hy30 := hY ξ hξ 3 0 (by decide)
    have hy32 := hY ξ hξ 3 2 (by decide)
    have hy40 := hY ξ hξ 4 0 (by decide)
    have hy41 := hY ξ hξ 4 1 (by decide)
    have hy42 := hY ξ hξ 4 2 (by decide)
    have hy43 := hY ξ hξ 4 3 (by decide)
    have hy50 := hY ξ hξ 5 0 (by decide)
    have hy52 := hY ξ hξ 5 2 (by decide)
    have hy54 := hY ξ hξ 5 4 (by decide)
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases fin6_a j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD0) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy30) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy40) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy50) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD1) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK (siMem_dblK hy41)) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD2) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy32) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy42) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy52) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy30) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy32) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD3) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy43) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 4 (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy40) using 1; ring
    · rw [partial1_2y_lin 4 (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK (siMem_dblK hy41)) using 1; ring
    · rw [partial1_2y_lin 4 (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy42) using 1; ring
    · rw [partial1_2y_lin 4 (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy43) using 1; ring
    · rw [partial1_2y_lin 4 (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_subK (siMem_dblK hD4) (siMem_dblK (siMem_dblK (siMem_dblK (hX ξ hξ 4))))) using 1; ring
    · rw [partial1_2y_lin 4 (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy54) using 1; ring
    · rw [partial1_2y_lin 5 (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy50) using 1; ring
    · rw [partial1_2y_lin 5 (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy52) using 1; ring
    · rw [partial1_2y_lin 5 (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy54) using 1; ring
    · rw [partial1_2y_lin 5 (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD5) using 1; ring

theorem dXPartY_2_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i (dXPartY 2) x = (x i + x i) * (match i.val with
  | 0 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (-1 : ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 1 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (-1 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 2 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (-2 : ℝ)*(x 5*x 5)
  | 3 => (1 : ℝ)*(x 0*x 0) + (-1 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 4 => (-1 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 5 => (1 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (-2 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x 4*x 4) + (-2 : ℝ)*(x 5*x 5)
  | _ => 0) := by
  have hfun : dXPartY 2 = fun y => ((y 3*y 3 - y 4*y 4) * (y 0*y 0 - y 1*y 1) + (y 5*y 5) * ((y 0*y 0 + y 1*y 1 + y 2*y 2 + y 3*y 3 + y 4*y 4 + y 5*y 5) - 2*(y 5*y 5) - 3*(y 2*y 2))) := by
    funext y; rw [← dXPartY_eq_dX4_2]; unfold deltaX4; ring
  rw [hfun]
  apply partial1_eq_of_hd (by rw [← hfun]; exact (contDiff_dXPartY 2).contDiffAt.of_le (by norm_num)) i
  have hS := (((((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).add (hd_upd_sq x i 2)).add (hd_upd_sq x i 3)).add (hd_upd_sq x i 4)).add (hd_upd_sq x i 5)
  have hd := (((hd_upd_sq x i 3).sub (hd_upd_sq x i 4)).mul ((hd_upd_sq x i 0).sub (hd_upd_sq x i 1))).add ((hd_upd_sq x i 5).mul ((hS.sub ((hd_upd_sq x i 5).const_mul 2)).sub ((hd_upd_sq x i 2).const_mul 3)))
  refine hd.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> ring

theorem mkDx2A_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hS : siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2 + boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b (dXPartY 2) (mkDx2A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) := by
  refine ⟨hv, fun x _ => (contDiff_dXPartY 2).contDiffAt, ?_, ?_, ?_⟩
  · unfold mkDx2A; dsimp only
    have hv' := mkDxV_mem (hx 5) (hx 0) (hx 4) (hx 2) (hx 3) (hx 1) hS
    rw [← dXPartY_eq_dX4_2]; unfold deltaX4; convert hv' using 1; ring
  · intro i; rw [dXPartY_2_p1]; unfold mkDx2A; dsimp only
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := siMem_subK (siMem_addK ((hx 3)) ((hx 5))) ((hx 4)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 0) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 4)) ((hx 5))) ((hx 3)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 1) hd) using 1; ring
    · have hd := siMem_negK (siMem_dblK (hx 5)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 2) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 0)) ((hx 5))) ((hx 1)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 3) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 1)) ((hx 5))) ((hx 0)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 4) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hx 0)) ((hx 1))) ((hx 3))) ((hx 4))) (siMem_addK (siMem_dblK (hx 2)) (siMem_dblK (hx 5))) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 5) hd) using 1; ring
  · intro i j ξ hξ; unfold partial2
    have hp1 : (fun y => partial1 i (dXPartY 2) y) = _ := funext fun y => dXPartY_2_p1 y i
    rw [hp1]; change siMem _ (partial1 j _ ξ)
    unfold mkDx2A; dsimp only
    have hD0 := siMem_subK (siMem_addK ((hX ξ hξ 3)) ((hX ξ hξ 5))) ((hX ξ hξ 4))
    have hD1 := siMem_subK (siMem_addK ((hX ξ hξ 4)) ((hX ξ hξ 5))) ((hX ξ hξ 3))
    have hD2 := siMem_negK (siMem_dblK (hX ξ hξ 5))
    have hD3 := siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 5))) ((hX ξ hξ 1))
    have hD4 := siMem_subK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 5))) ((hX ξ hξ 0))
    have hD5 := siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 1))) ((hX ξ hξ 3))) ((hX ξ hξ 4))) (siMem_addK (siMem_dblK (hX ξ hξ 2)) (siMem_dblK (hX ξ hξ 5)))
    have hy30 := hY ξ hξ 3 0 (by decide)
    have hy31 := hY ξ hξ 3 1 (by decide)
    have hy40 := hY ξ hξ 4 0 (by decide)
    have hy41 := hY ξ hξ 4 1 (by decide)
    have hy50 := hY ξ hξ 5 0 (by decide)
    have hy51 := hY ξ hξ 5 1 (by decide)
    have hy52 := hY ξ hξ 5 2 (by decide)
    have hy53 := hY ξ hξ 5 3 (by decide)
    have hy54 := hY ξ hξ 5 4 (by decide)
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases fin6_a j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD0) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy30) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy40) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy50) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD1) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy31) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy41) using 1; ring
    · rw [partial1_2y_lin 1 (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy51) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD2) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-2 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK (siMem_dblK hy52)) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy30) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy31) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD3) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy53) using 1; ring
    · rw [partial1_2y_lin 4 (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy40) using 1; ring
    · rw [partial1_2y_lin 4 (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy41) using 1; ring
    · rw [partial1_2y_lin 4 (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 4 (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 4 (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD4) using 1; ring
    · rw [partial1_2y_lin 4 (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy54) using 1; ring
    · rw [partial1_2y_lin 5 (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy50) using 1; ring
    · rw [partial1_2y_lin 5 (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy51) using 1; ring
    · rw [partial1_2y_lin 5 (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK (siMem_dblK hy52)) using 1; ring
    · rw [partial1_2y_lin 5 (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy53) using 1; ring
    · rw [partial1_2y_lin 5 (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy54) using 1; ring
    · rw [partial1_2y_lin 5 (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_subK (siMem_dblK hD5) (siMem_dblK (siMem_dblK (siMem_dblK (hX ξ hξ 5))))) using 1; ring

theorem dXPartY_3_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i (dXPartY 3) x = (x i + x i) * (match i.val with
  | 0 => (-2 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (-2 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 1 => (1 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (-1 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 2 => (1 : ℝ)*(x 0*x 0) + (-1 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 3 => (-2 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 4 => (1 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (-1 : ℝ)*(x 5*x 5)
  | 5 => (1 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (-1 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | _ => 0) := by
  have hfun : dXPartY 3 = fun y => ((y 4*y 4 - y 2*y 2) * (y 1*y 1 - y 5*y 5) + (y 0*y 0) * ((y 0*y 0 + y 1*y 1 + y 2*y 2 + y 3*y 3 + y 4*y 4 + y 5*y 5) - 2*(y 0*y 0) - 3*(y 3*y 3))) := by
    funext y; rw [← dXPartY_eq_dX4_3]; unfold deltaX4; ring
  rw [hfun]
  apply partial1_eq_of_hd (by rw [← hfun]; exact (contDiff_dXPartY 3).contDiffAt.of_le (by norm_num)) i
  have hS := (((((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).add (hd_upd_sq x i 2)).add (hd_upd_sq x i 3)).add (hd_upd_sq x i 4)).add (hd_upd_sq x i 5)
  have hd := (((hd_upd_sq x i 4).sub (hd_upd_sq x i 2)).mul ((hd_upd_sq x i 1).sub (hd_upd_sq x i 5))).add ((hd_upd_sq x i 0).mul ((hS.sub ((hd_upd_sq x i 0).const_mul 2)).sub ((hd_upd_sq x i 3).const_mul 3)))
  refine hd.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> ring

theorem mkDx3A_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hS : siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2 + boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b (dXPartY 3) (mkDx3A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) := by
  refine ⟨hv, fun x _ => (contDiff_dXPartY 3).contDiffAt, ?_, ?_, ?_⟩
  · unfold mkDx3A; dsimp only
    have hv' := mkDxV_mem (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5) hS
    rw [← dXPartY_eq_dX4_3]; unfold deltaX4; convert hv' using 1; ring
  · intro i; rw [dXPartY_3_p1]; unfold mkDx3A; dsimp only
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hx 1)) ((hx 2))) ((hx 4))) ((hx 5))) (siMem_addK (siMem_dblK (hx 0)) (siMem_dblK (hx 3))) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 0) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 0)) ((hx 4))) ((hx 2)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 1) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 0)) ((hx 5))) ((hx 1)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 2) hd) using 1; ring
    · have hd := siMem_negK (siMem_dblK (hx 0)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 3) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 0)) ((hx 1))) ((hx 5)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 4) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 0)) ((hx 2))) ((hx 4)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 5) hd) using 1; ring
  · intro i j ξ hξ; unfold partial2
    have hp1 : (fun y => partial1 i (dXPartY 3) y) = _ := funext fun y => dXPartY_3_p1 y i
    rw [hp1]; change siMem _ (partial1 j _ ξ)
    unfold mkDx3A; dsimp only
    have hD0 := siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 2))) ((hX ξ hξ 4))) ((hX ξ hξ 5))) (siMem_addK (siMem_dblK (hX ξ hξ 0)) (siMem_dblK (hX ξ hξ 3)))
    have hD1 := siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 4))) ((hX ξ hξ 2))
    have hD2 := siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 5))) ((hX ξ hξ 1))
    have hD3 := siMem_negK (siMem_dblK (hX ξ hξ 0))
    have hD4 := siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 1))) ((hX ξ hξ 5))
    have hD5 := siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 2))) ((hX ξ hξ 4))
    have hy10 := hY ξ hξ 1 0 (by decide)
    have hy20 := hY ξ hξ 2 0 (by decide)
    have hy21 := hY ξ hξ 2 1 (by decide)
    have hy30 := hY ξ hξ 3 0 (by decide)
    have hy40 := hY ξ hξ 4 0 (by decide)
    have hy41 := hY ξ hξ 4 1 (by decide)
    have hy50 := hY ξ hξ 5 0 (by decide)
    have hy52 := hY ξ hξ 5 2 (by decide)
    have hy54 := hY ξ hξ 5 4 (by decide)
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases fin6_a j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]
    · rw [partial1_2y_lin 0 (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_subK (siMem_dblK hD0) (siMem_dblK (siMem_dblK (siMem_dblK (hX ξ hξ 0))))) using 1; ring
    · rw [partial1_2y_lin 0 (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy10) using 1; ring
    · rw [partial1_2y_lin 0 (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy20) using 1; ring
    · rw [partial1_2y_lin 0 (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK (siMem_dblK hy30)) using 1; ring
    · rw [partial1_2y_lin 0 (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy40) using 1; ring
    · rw [partial1_2y_lin 0 (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy50) using 1; ring
    · rw [partial1_2y_lin 1 (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy10) using 1; ring
    · rw [partial1_2y_lin 1 (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD1) using 1; ring
    · rw [partial1_2y_lin 1 (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy21) using 1; ring
    · rw [partial1_2y_lin 1 (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 1 (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy41) using 1; ring
    · rw [partial1_2y_lin 1 (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy20) using 1; ring
    · rw [partial1_2y_lin 2 (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy21) using 1; ring
    · rw [partial1_2y_lin 2 (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD2) using 1; ring
    · rw [partial1_2y_lin 2 (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy52) using 1; ring
    · rw [partial1_2y_lin 3 (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK (siMem_dblK hy30)) using 1; ring
    · rw [partial1_2y_lin 3 (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 3 (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 3 (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD3) using 1; ring
    · rw [partial1_2y_lin 3 (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 3 (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 4 (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy40) using 1; ring
    · rw [partial1_2y_lin 4 (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy41) using 1; ring
    · rw [partial1_2y_lin 4 (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 4 (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 4 (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD4) using 1; ring
    · rw [partial1_2y_lin 4 (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy54) using 1; ring
    · rw [partial1_2y_lin 5 (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy50) using 1; ring
    · rw [partial1_2y_lin 5 (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy52) using 1; ring
    · rw [partial1_2y_lin 5 (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy54) using 1; ring
    · rw [partial1_2y_lin 5 (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD5) using 1; ring

theorem dXPartY_4_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i (dXPartY 4) x = (x i + x i) * (match i.val with
  | 0 => (0 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (-1 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 1 => (1 : ℝ)*(x 0*x 0) + (-2 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (-2 : ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 2 => (-1 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (1 : ℝ)*(x 5*x 5)
  | 3 => (1 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (-1 : ℝ)*(x 5*x 5)
  | 4 => (0 : ℝ)*(x 0*x 0) + (-2 : ℝ)*(x 1*x 1) + (0 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 5 => (0 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (-1 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | _ => 0) := by
  have hfun : dXPartY 4 = fun y => ((y 5*y 5 - y 0*y 0) * (y 2*y 2 - y 3*y 3) + (y 1*y 1) * ((y 0*y 0 + y 1*y 1 + y 2*y 2 + y 3*y 3 + y 4*y 4 + y 5*y 5) - 2*(y 1*y 1) - 3*(y 4*y 4))) := by
    funext y; rw [← dXPartY_eq_dX4_4]; unfold deltaX4; ring
  rw [hfun]
  apply partial1_eq_of_hd (by rw [← hfun]; exact (contDiff_dXPartY 4).contDiffAt.of_le (by norm_num)) i
  have hS := (((((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).add (hd_upd_sq x i 2)).add (hd_upd_sq x i 3)).add (hd_upd_sq x i 4)).add (hd_upd_sq x i 5)
  have hd := (((hd_upd_sq x i 5).sub (hd_upd_sq x i 0)).mul ((hd_upd_sq x i 2).sub (hd_upd_sq x i 3))).add ((hd_upd_sq x i 1).mul ((hS.sub ((hd_upd_sq x i 1).const_mul 2)).sub ((hd_upd_sq x i 4).const_mul 3)))
  refine hd.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> ring

theorem mkDx4A_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hS : siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2 + boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b (dXPartY 4) (mkDx4A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) := by
  refine ⟨hv, fun x _ => (contDiff_dXPartY 4).contDiffAt, ?_, ?_, ?_⟩
  · unfold mkDx4A; dsimp only
    have hv' := mkDxV_mem (hx 1) (hx 2) (hx 0) (hx 4) (hx 5) (hx 3) hS
    rw [← dXPartY_eq_dX4_4]; unfold deltaX4; convert hv' using 1; ring
  · intro i; rw [dXPartY_4_p1]; unfold mkDx4A; dsimp only
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := siMem_subK (siMem_addK ((hx 1)) ((hx 3))) ((hx 2)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 0) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hx 0)) ((hx 2))) ((hx 3))) ((hx 5))) (siMem_addK (siMem_dblK (hx 1)) (siMem_dblK (hx 4))) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 1) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 1)) ((hx 5))) ((hx 0)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 2) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 0)) ((hx 1))) ((hx 5)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 3) hd) using 1; ring
    · have hd := siMem_negK (siMem_dblK (hx 1)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 4) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 1)) ((hx 2))) ((hx 3)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 5) hd) using 1; ring
  · intro i j ξ hξ; unfold partial2
    have hp1 : (fun y => partial1 i (dXPartY 4) y) = _ := funext fun y => dXPartY_4_p1 y i
    rw [hp1]; change siMem _ (partial1 j _ ξ)
    unfold mkDx4A; dsimp only
    have hD0 := siMem_subK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 3))) ((hX ξ hξ 2))
    have hD1 := siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 2))) ((hX ξ hξ 3))) ((hX ξ hξ 5))) (siMem_addK (siMem_dblK (hX ξ hξ 1)) (siMem_dblK (hX ξ hξ 4)))
    have hD2 := siMem_subK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 5))) ((hX ξ hξ 0))
    have hD3 := siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 1))) ((hX ξ hξ 5))
    have hD4 := siMem_negK (siMem_dblK (hX ξ hξ 1))
    have hD5 := siMem_subK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 2))) ((hX ξ hξ 3))
    have hy10 := hY ξ hξ 1 0 (by decide)
    have hy20 := hY ξ hξ 2 0 (by decide)
    have hy21 := hY ξ hξ 2 1 (by decide)
    have hy30 := hY ξ hξ 3 0 (by decide)
    have hy31 := hY ξ hξ 3 1 (by decide)
    have hy41 := hY ξ hξ 4 1 (by decide)
    have hy51 := hY ξ hξ 5 1 (by decide)
    have hy52 := hY ξ hξ 5 2 (by decide)
    have hy53 := hY ξ hξ 5 3 (by decide)
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases fin6_a j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]
    · rw [partial1_2y_lin 0 (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD0) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy10) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy20) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy30) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (1 : ℝ) (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 1 (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy10) using 1; ring
    · rw [partial1_2y_lin 1 (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_subK (siMem_dblK hD1) (siMem_dblK (siMem_dblK (siMem_dblK (hX ξ hξ 1))))) using 1; ring
    · rw [partial1_2y_lin 1 (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy21) using 1; ring
    · rw [partial1_2y_lin 1 (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy31) using 1; ring
    · rw [partial1_2y_lin 1 (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK (siMem_dblK hy41)) using 1; ring
    · rw [partial1_2y_lin 1 (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy51) using 1; ring
    · rw [partial1_2y_lin 2 (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy20) using 1; ring
    · rw [partial1_2y_lin 2 (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy21) using 1; ring
    · rw [partial1_2y_lin 2 (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD2) using 1; ring
    · rw [partial1_2y_lin 2 (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (-1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy52) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy30) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy31) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD3) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (-1 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy53) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK (siMem_dblK hy41)) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD4) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy51) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy52) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy53) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD5) using 1; ring

theorem dXPartY_5_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i (dXPartY 5) x = (x i + x i) * (match i.val with
  | 0 => (0 : ℝ)*(x 0*x 0) + (-1 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 1 => (-1 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 2 => (1 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (-2 : ℝ)*(x 2*x 2) + (1 : ℝ)*(x 3*x 3) + (1 : ℝ)*(x 4*x 4) + (-2 : ℝ)*(x 5*x 5)
  | 3 => (1 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (-1 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 4 => (0 : ℝ)*(x 0*x 0) + (1 : ℝ)*(x 1*x 1) + (1 : ℝ)*(x 2*x 2) + (-1 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | 5 => (0 : ℝ)*(x 0*x 0) + (0 : ℝ)*(x 1*x 1) + (-2 : ℝ)*(x 2*x 2) + (0 : ℝ)*(x 3*x 3) + (0 : ℝ)*(x 4*x 4) + (0 : ℝ)*(x 5*x 5)
  | _ => 0) := by
  have hfun : dXPartY 5 = fun y => ((y 3*y 3 - y 1*y 1) * (y 0*y 0 - y 4*y 4) + (y 2*y 2) * ((y 0*y 0 + y 1*y 1 + y 2*y 2 + y 3*y 3 + y 4*y 4 + y 5*y 5) - 2*(y 2*y 2) - 3*(y 5*y 5))) := by
    funext y; rw [← dXPartY_eq_dX4_5]; unfold deltaX4; ring
  rw [hfun]
  apply partial1_eq_of_hd (by rw [← hfun]; exact (contDiff_dXPartY 5).contDiffAt.of_le (by norm_num)) i
  have hS := (((((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).add (hd_upd_sq x i 2)).add (hd_upd_sq x i 3)).add (hd_upd_sq x i 4)).add (hd_upd_sq x i 5)
  have hd := (((hd_upd_sq x i 3).sub (hd_upd_sq x i 1)).mul ((hd_upd_sq x i 0).sub (hd_upd_sq x i 4))).add ((hd_upd_sq x i 2).mul ((hS.sub ((hd_upd_sq x i 2).const_mul 2)).sub ((hd_upd_sq x i 5).const_mul 3)))
  refine hd.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> ring

theorem mkDx5A_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hS : siMem S (boxMidV2 b 0 * boxMidV2 b 0 + boxMidV2 b 1 * boxMidV2 b 1 + boxMidV2 b 2 * boxMidV2 b 2 + boxMidV2 b 3 * boxMidV2 b 3 + boxMidV2 b 4 * boxMidV2 b 4 + boxMidV2 b 5 * boxMidV2 b 5))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b (dXPartY 5) (mkDx5A y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 S y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) := by
  refine ⟨hv, fun x _ => (contDiff_dXPartY 5).contDiffAt, ?_, ?_, ?_⟩
  · unfold mkDx5A; dsimp only
    have hv' := mkDxV_mem (hx 2) (hx 0) (hx 1) (hx 5) (hx 3) (hx 4) hS
    rw [← dXPartY_eq_dX4_5]; unfold deltaX4; convert hv' using 1; ring
  · intro i; rw [dXPartY_5_p1]; unfold mkDx5A; dsimp only
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := siMem_subK (siMem_addK ((hx 2)) ((hx 3))) ((hx 1)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 0) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 2)) ((hx 4))) ((hx 0)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 1) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hx 0)) ((hx 1))) ((hx 3))) ((hx 4))) (siMem_addK (siMem_dblK (hx 2)) (siMem_dblK (hx 5))) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 2) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 0)) ((hx 2))) ((hx 4)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 3) hd) using 1; ring
    · have hd := siMem_subK (siMem_addK ((hx 1)) ((hx 2))) ((hx 3)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 4) hd) using 1; ring
    · have hd := siMem_negK (siMem_dblK (hx 2)) ; simp only [fgGet, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert siMem_dblK (siMem_mul56K (hy 5) hd) using 1; ring
  · intro i j ξ hξ; unfold partial2
    have hp1 : (fun y => partial1 i (dXPartY 5) y) = _ := funext fun y => dXPartY_5_p1 y i
    rw [hp1]; change siMem _ (partial1 j _ ξ)
    unfold mkDx5A; dsimp only
    have hD0 := siMem_subK (siMem_addK ((hX ξ hξ 2)) ((hX ξ hξ 3))) ((hX ξ hξ 1))
    have hD1 := siMem_subK (siMem_addK ((hX ξ hξ 2)) ((hX ξ hξ 4))) ((hX ξ hξ 0))
    have hD2 := siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 1))) ((hX ξ hξ 3))) ((hX ξ hξ 4))) (siMem_addK (siMem_dblK (hX ξ hξ 2)) (siMem_dblK (hX ξ hξ 5)))
    have hD3 := siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 2))) ((hX ξ hξ 4))
    have hD4 := siMem_subK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 2))) ((hX ξ hξ 3))
    have hD5 := siMem_negK (siMem_dblK (hX ξ hξ 2))
    have hy10 := hY ξ hξ 1 0 (by decide)
    have hy20 := hY ξ hξ 2 0 (by decide)
    have hy21 := hY ξ hξ 2 1 (by decide)
    have hy30 := hY ξ hξ 3 0 (by decide)
    have hy32 := hY ξ hξ 3 2 (by decide)
    have hy41 := hY ξ hξ 4 1 (by decide)
    have hy42 := hY ξ hξ 4 2 (by decide)
    have hy43 := hY ξ hξ 4 3 (by decide)
    have hy52 := hY ξ hξ 5 2 (by decide)
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases fin6_a j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]
    · rw [partial1_2y_lin 0 (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD0) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy10) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy20) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy30) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 0 (0 : ℝ) (-1 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 1 (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy10) using 1; ring
    · rw [partial1_2y_lin 1 (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD1) using 1; ring
    · rw [partial1_2y_lin 1 (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy21) using 1; ring
    · rw [partial1_2y_lin 1 (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 1 (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy41) using 1; ring
    · rw [partial1_2y_lin 1 (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 2 (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy20) using 1; ring
    · rw [partial1_2y_lin 2 (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy21) using 1; ring
    · rw [partial1_2y_lin 2 (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_subK (siMem_dblK hD2) (siMem_dblK (siMem_dblK (siMem_dblK (hX ξ hξ 2))))) using 1; ring
    · rw [partial1_2y_lin 2 (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy32) using 1; ring
    · rw [partial1_2y_lin 2 (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy42) using 1; ring
    · rw [partial1_2y_lin 2 (1 : ℝ) (1 : ℝ) (-2 : ℝ) (1 : ℝ) (1 : ℝ) (-2 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK (siMem_dblK hy52)) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy30) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy32) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD3) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy43) using 1; ring
    · rw [partial1_2y_lin 3 (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (-1 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy41) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (hy42) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK hy43) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD4) using 1; ring
    · rw [partial1_2y_lin 4 (0 : ℝ) (1 : ℝ) (1 : ℝ) (-1 : ℝ) (0 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 0] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 1] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 2] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_negK (siMem_dblK hy52)) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 3] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 4] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_zero) using 1; ring
    · rw [partial1_2y_lin 5 (0 : ℝ) (0 : ℝ) (-2 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) ξ 5] ; simp only [fhGet, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a, ↓reduceIte, Fin.isValue, Fin.reduceEq]; convert (siMem_dblK hD5) using 1; ring

theorem deltaXY_p1 (x : Fin 6 → ℝ) (i : Fin 6) :
    partial1 i deltaXY x = (x i + x i) * dXPartY i.val x := by
  apply partial1_eq_of_hd (contDiff_deltaXY.contDiffAt.of_le (by norm_num)) i
  have ha1 := ((hd_upd_sq x i 1).add (hd_upd_sq x i 2)).sub (hd_upd_sq x i 3)
  have ha2 := ((hd_upd_sq x i 0).add (hd_upd_sq x i 2)).sub (hd_upd_sq x i 4)
  have ha3 := ((hd_upd_sq x i 0).add (hd_upd_sq x i 1)).sub (hd_upd_sq x i 5)
  have ht0 := ((hd_upd_sq x i 0).const_mul 4).mul ((hd_upd_sq x i 1).mul (hd_upd_sq x i 2))
  have ht1 := (hd_upd_sq x i 0).mul (ha1.mul ha1)
  have ht2 := (hd_upd_sq x i 1).mul (ha2.mul ha2)
  have ht3 := (hd_upd_sq x i 2).mul (ha3.mul ha3)
  have ht4 := (ha1.mul ha2).mul ha3
  have hfull := (((ht0.sub ht1).sub ht2).sub ht3).add ht4
  have heq : (fun t => deltaXY (Function.update x i t)) =
      fun t => 4 * (Function.update x i t 0 * Function.update x i t 0) * ((Function.update x i t 1 * Function.update x i t 1) * (Function.update x i t 2 * Function.update x i t 2))
        - (Function.update x i t 0 * Function.update x i t 0) * (((Function.update x i t 1 * Function.update x i t 1) + (Function.update x i t 2 * Function.update x i t 2) - (Function.update x i t 3 * Function.update x i t 3)) * ((Function.update x i t 1 * Function.update x i t 1) + (Function.update x i t 2 * Function.update x i t 2) - (Function.update x i t 3 * Function.update x i t 3)))
        - (Function.update x i t 1 * Function.update x i t 1) * (((Function.update x i t 0 * Function.update x i t 0) + (Function.update x i t 2 * Function.update x i t 2) - (Function.update x i t 4 * Function.update x i t 4)) * ((Function.update x i t 0 * Function.update x i t 0) + (Function.update x i t 2 * Function.update x i t 2) - (Function.update x i t 4 * Function.update x i t 4)))
        - (Function.update x i t 2 * Function.update x i t 2) * (((Function.update x i t 0 * Function.update x i t 0) + (Function.update x i t 1 * Function.update x i t 1) - (Function.update x i t 5 * Function.update x i t 5)) * ((Function.update x i t 0 * Function.update x i t 0) + (Function.update x i t 1 * Function.update x i t 1) - (Function.update x i t 5 * Function.update x i t 5)))
        + (((Function.update x i t 1 * Function.update x i t 1) + (Function.update x i t 2 * Function.update x i t 2) - (Function.update x i t 3 * Function.update x i t 3)) * ((Function.update x i t 0 * Function.update x i t 0) + (Function.update x i t 2 * Function.update x i t 2) - (Function.update x i t 4 * Function.update x i t 4))) * ((Function.update x i t 0 * Function.update x i t 0) + (Function.update x i t 1 * Function.update x i t 1) - (Function.update x i t 5 * Function.update x i t 5)) :=
    funext fun t => by unfold deltaXY deltaX; ring
  rw [heq]; refine hfull.congr_deriv ?_
  rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dXPartY, g4dDX1, g4dDX2, g4dDX3, deltaX4, deltaX5, g4dDX6] <;> ring

theorem mkDeltaA_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5 : SI}
    {dx0v dx1v dx2v dx3v dx4v dx5v : SI}
    {y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54 : SI}
    (hy : ∀ i : Fin 6, siMem (match i.val with | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | _ => y5) (boxMidV2 b i))
    (hx : ∀ i : Fin 6, siMem (match i.val with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5) (boxMidV2 b i * boxMidV2 b i))
    (hX : ∀ ξ, boxMemV2 b ξ → ∀ i : Fin 6, siMem (match i.val with | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | _ => X5) (ξ i * ξ i))
    (hdx : ∀ i : Fin 6, siMem (match i.val with | 0 => dx0v | 1 => dx1v | 2 => dx2v | 3 => dx3v | 4 => dx4v | _ => dx5v) (dXPartY i.val (boxMidV2 b)))
    (hY : ∀ ξ, boxMemV2 b ξ → ∀ i j : Fin 6, j.val < i.val → siMem (match i.val, j.val with
      | 1, 0 => y10 | 2, 0 => y20 | 2, 1 => y21 | 3, 0 => y30 | 3, 1 => y31 | 3, 2 => y32
      | 4, 0 => y40 | 4, 1 => y41 | 4, 2 => y42 | 4, 3 => y43
      | 5, 0 => y50 | 5, 1 => y51 | 5, 2 => y52 | 5, 3 => y53 | _, _ => y54) ((ξ i * ξ j + ξ i * ξ j) + (ξ i * ξ j + ξ i * ξ j))) :
    AEncl b deltaXY (mkDeltaA y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 X0 X1 X2 X3 X4 X5
      dx0v dx1v dx2v dx3v dx4v dx5v y10 y20 y21 y30 y31 y32 y40 y41 y42 y43 y50 y51 y52 y53 y54) := by
  refine ⟨hv, fun x _ => contDiff_deltaXY.contDiffAt, ?_, ?_, ?_⟩
  · unfold mkDeltaA; dsimp only
    have ha1 := siMem_subK (siMem_addK (hx 1) (hx 2)) (hx 3)
    have ha2 := siMem_subK (siMem_addK (hx 0) (hx 2)) (hx 4)
    have ha3 := siMem_subK (siMem_addK (hx 0) (hx 1)) (hx 5)
    have hv' := siMem_addK (siMem_subK (siMem_subK (siMem_subK
      (siMem_dblK (siMem_dblK (siMem_mul56K (hx 0) (siMem_mul56K (hx 1) (hx 2)))))
      (siMem_mul56K (hx 0) (siMem_mul56K ha1 ha1)))
      (siMem_mul56K (hx 1) (siMem_mul56K ha2 ha2)))
      (siMem_mul56K (hx 2) (siMem_mul56K ha3 ha3)))
      (siMem_mul56K (siMem_mul56K ha1 ha2) ha3)
    convert hv' using 1; unfold deltaXY deltaX; ring
  · intro i; rw [deltaXY_p1]; unfold mkDeltaA; dsimp only
    have hyi := hy i; have hdxi := hdx i; rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a] at hyi hdxi ⊢; simp only [fgGet]; convert siMem_dblK (siMem_mul56K hyi hdxi) using 1; ring)
  · intro i j ξ hξ
    have hp2 : partial2 j i deltaXY ξ =
        (if j = i then dXPartY i.val ξ + dXPartY i.val ξ else 0) + (ξ i + ξ i) * partial1 j (dXPartY i.val) ξ := by
      unfold partial2; have hp1 : (fun y => partial1 i deltaXY y) = fun y => (y i + y i) * dXPartY i.val y :=
        funext fun y => deltaXY_p1 y i
      rw [hp1]
      change partial1 j (fun y => (y i + y i) * dXPartY i.val y) ξ = _
      rw [partial1_mul (by have := contDiff_coord6 i; fun_prop) ((contDiff_dXPartY i.val).contDiffAt.of_le (by norm_num)) j]
      have hy1 : partial1 j (fun y : Fin 6 → ℝ => y i + y i) ξ = if j = i then 2 else 0 := by
        apply partial1_eq_of_hd (by have := contDiff_coord6 i; fun_prop) j
        by_cases h : j = i
        · subst h; simp only [↓reduceIte]; exact ((hd_upd_y ξ j j).add (hd_upd_y ξ j j)).congr_deriv (by simp; norm_num)
        · simp only [h, ↓reduceIte]; exact ((hd_upd_y ξ j i).add (hd_upd_y ξ j i)).congr_deriv (by simp [Ne.symm h])
      rw [hy1]; split_ifs <;> ring
    rw [hp2]; unfold mkDeltaA; dsimp only
    have hSX := siMem_addK (siMem_addK (siMem_addK (hX ξ hξ 0) (hX ξ hξ 1)) (hX ξ hξ 2))
      (siMem_addK (siMem_addK (hX ξ hξ 3) (hX ξ hξ 4)) (hX ξ hξ 5))
    rcases fin6_a i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases fin6_a j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]
    · rw [dXPartY_0_p1]; have hd := siMem_subK (siMem_dblK (mkDxV_mem (hX ξ hξ 3) (hX ξ hξ 2) (hX ξ hξ 4) (hX ξ hξ 0) (hX ξ hξ 5) (hX ξ hξ 1) hSX)) (siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hX ξ hξ 0) (hX ξ hξ 3))))) ; simp only [fhGet, Fin.isValue, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; rw [← dXPartY_eq_dX4_0]; unfold deltaX4; convert hd using 1; ring
    · rw [dXPartY_0_p1]; have hd := siMem_mul56K (hY ξ hξ 1 0 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 3)) ((hX ξ hξ 4))) ((hX ξ hξ 5))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_0_p1]; have hd := siMem_mul56K (hY ξ hξ 2 0 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 3)) ((hX ξ hξ 5))) ((hX ξ hξ 4))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_0_p1]; have hd := siMem_mul56K (hY ξ hξ 3 0 (by decide)) (siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 2))) ((hX ξ hξ 4))) ((hX ξ hξ 5))) (siMem_addK (siMem_dblK (hX ξ hξ 0)) (siMem_dblK (hX ξ hξ 3)))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_0_p1]; have hd := siMem_mul56K (hY ξ hξ 4 0 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 3))) ((hX ξ hξ 2))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_0_p1]; have hd := siMem_mul56K (hY ξ hξ 5 0 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 2)) ((hX ξ hξ 3))) ((hX ξ hξ 1))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_1_p1]; have hd := siMem_mul56K (hY ξ hξ 1 0 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 3)) ((hX ξ hξ 4))) ((hX ξ hξ 5))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_1_p1]; have hd := siMem_subK (siMem_dblK (mkDxV_mem (hX ξ hξ 4) (hX ξ hξ 0) (hX ξ hξ 5) (hX ξ hξ 1) (hX ξ hξ 3) (hX ξ hξ 2) hSX)) (siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hX ξ hξ 1) (hX ξ hξ 4))))) ; simp only [fhGet, Fin.isValue, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; rw [← dXPartY_eq_dX4_1]; unfold deltaX4; convert hd using 1; ring
    · rw [dXPartY_1_p1]; have hd := siMem_mul56K (hY ξ hξ 2 1 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 4)) ((hX ξ hξ 5))) ((hX ξ hξ 3))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_1_p1]; have hd := siMem_mul56K (hY ξ hξ 3 1 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 4))) ((hX ξ hξ 2))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_1_p1]; have hd := siMem_mul56K (hY ξ hξ 4 1 (by decide)) (siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 2))) ((hX ξ hξ 3))) ((hX ξ hξ 5))) (siMem_addK (siMem_dblK (hX ξ hξ 1)) (siMem_dblK (hX ξ hξ 4)))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_1_p1]; have hd := siMem_mul56K (hY ξ hξ 5 1 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 2)) ((hX ξ hξ 4))) ((hX ξ hξ 0))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_2_p1]; have hd := siMem_mul56K (hY ξ hξ 2 0 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 3)) ((hX ξ hξ 5))) ((hX ξ hξ 4))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_2_p1]; have hd := siMem_mul56K (hY ξ hξ 2 1 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 4)) ((hX ξ hξ 5))) ((hX ξ hξ 3))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_2_p1]; have hd := siMem_subK (siMem_dblK (mkDxV_mem (hX ξ hξ 5) (hX ξ hξ 0) (hX ξ hξ 4) (hX ξ hξ 2) (hX ξ hξ 3) (hX ξ hξ 1) hSX)) (siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hX ξ hξ 2) (hX ξ hξ 5))))) ; simp only [fhGet, Fin.isValue, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; rw [← dXPartY_eq_dX4_2]; unfold deltaX4; convert hd using 1; ring
    · rw [dXPartY_2_p1]; have hd := siMem_mul56K (hY ξ hξ 3 2 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 5))) ((hX ξ hξ 1))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_2_p1]; have hd := siMem_mul56K (hY ξ hξ 4 2 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 5))) ((hX ξ hξ 0))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_2_p1]; have hd := siMem_mul56K (hY ξ hξ 5 2 (by decide)) (siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 1))) ((hX ξ hξ 3))) ((hX ξ hξ 4))) (siMem_addK (siMem_dblK (hX ξ hξ 2)) (siMem_dblK (hX ξ hξ 5)))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_3_p1]; have hd := siMem_mul56K (hY ξ hξ 3 0 (by decide)) (siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 2))) ((hX ξ hξ 4))) ((hX ξ hξ 5))) (siMem_addK (siMem_dblK (hX ξ hξ 0)) (siMem_dblK (hX ξ hξ 3)))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_3_p1]; have hd := siMem_mul56K (hY ξ hξ 3 1 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 4))) ((hX ξ hξ 2))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_3_p1]; have hd := siMem_mul56K (hY ξ hξ 3 2 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 5))) ((hX ξ hξ 1))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_3_p1]; have hd := siMem_subK (siMem_dblK (mkDxV_mem (hX ξ hξ 0) (hX ξ hξ 1) (hX ξ hξ 2) (hX ξ hξ 3) (hX ξ hξ 4) (hX ξ hξ 5) hSX)) (siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hX ξ hξ 3) (hX ξ hξ 0))))) ; simp only [fhGet, Fin.isValue, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; rw [← dXPartY_eq_dX4_3]; unfold deltaX4; convert hd using 1; ring
    · rw [dXPartY_3_p1]; have hd := siMem_mul56K (hY ξ hξ 4 3 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 1))) ((hX ξ hξ 5))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_3_p1]; have hd := siMem_mul56K (hY ξ hξ 5 3 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 2))) ((hX ξ hξ 4))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_4_p1]; have hd := siMem_mul56K (hY ξ hξ 4 0 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 3))) ((hX ξ hξ 2))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_4_p1]; have hd := siMem_mul56K (hY ξ hξ 4 1 (by decide)) (siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 2))) ((hX ξ hξ 3))) ((hX ξ hξ 5))) (siMem_addK (siMem_dblK (hX ξ hξ 1)) (siMem_dblK (hX ξ hξ 4)))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_4_p1]; have hd := siMem_mul56K (hY ξ hξ 4 2 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 5))) ((hX ξ hξ 0))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_4_p1]; have hd := siMem_mul56K (hY ξ hξ 4 3 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 1))) ((hX ξ hξ 5))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_4_p1]; have hd := siMem_subK (siMem_dblK (mkDxV_mem (hX ξ hξ 1) (hX ξ hξ 2) (hX ξ hξ 0) (hX ξ hξ 4) (hX ξ hξ 5) (hX ξ hξ 3) hSX)) (siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hX ξ hξ 4) (hX ξ hξ 1))))) ; simp only [fhGet, Fin.isValue, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; rw [← dXPartY_eq_dX4_4]; unfold deltaX4; convert hd using 1; ring
    · rw [dXPartY_4_p1]; have hd := siMem_mul56K (hY ξ hξ 5 4 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 2))) ((hX ξ hξ 3))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_5_p1]; have hd := siMem_mul56K (hY ξ hξ 5 0 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 2)) ((hX ξ hξ 3))) ((hX ξ hξ 1))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_5_p1]; have hd := siMem_mul56K (hY ξ hξ 5 1 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 2)) ((hX ξ hξ 4))) ((hX ξ hξ 0))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_5_p1]; have hd := siMem_mul56K (hY ξ hξ 5 2 (by decide)) (siMem_subK (siMem_addK (siMem_addK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 1))) ((hX ξ hξ 3))) ((hX ξ hξ 4))) (siMem_addK (siMem_dblK (hX ξ hξ 2)) (siMem_dblK (hX ξ hξ 5)))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_5_p1]; have hd := siMem_mul56K (hY ξ hξ 5 3 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 0)) ((hX ξ hξ 2))) ((hX ξ hξ 4))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_5_p1]; have hd := siMem_mul56K (hY ξ hξ 5 4 (by decide)) (siMem_subK (siMem_addK ((hX ξ hξ 1)) ((hX ξ hξ 2))) ((hX ξ hξ 3))) ; simp only [fhGet, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; convert hd using 1; ring
    · rw [dXPartY_5_p1]; have hd := siMem_subK (siMem_dblK (mkDxV_mem (hX ξ hξ 2) (hX ξ hξ 0) (hX ξ hξ 1) (hX ξ hξ 5) (hX ξ hξ 3) (hX ξ hξ 4) hSX)) (siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hX ξ hξ 5) (hX ξ hξ 2))))) ; simp only [fhGet, Fin.isValue, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, val3_a, val4_a, val5_a]; rw [← dXPartY_eq_dX4_5]; unfold deltaX4; convert hd using 1; ring

/-! ## 5. `invUps3_encl` and Branch-Free `mulAJ3` / `mulAJ2` / `mulAJ1` / `mulByYk` -/

noncomputable def ups3Fun (i0 i1 i2 : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  upsX (x i0 * x i0) (x i1 * x i1) (x i2 * x i2)

theorem contDiff_ups3Fun (i0 i1 i2 : Fin 6) : ContDiff ℝ 2 (ups3Fun i0 i1 i2) := by
  have := contDiff_sq6; unfold ups3Fun upsX; fun_prop

theorem ups3Fun_p1 (i0 i1 i2 : Fin 6) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (x : Fin 6 → ℝ) (k : Fin 6) :
    partial1 k (ups3Fun i0 i1 i2) x =
      if k = i0 then 2 * x i0 * (2 * (x i1*x i1 + x i2*x i2 - x i0*x i0))
      else if k = i1 then 2 * x i1 * (2 * (x i0*x i0 + x i2*x i2 - x i1*x i1))
      else if k = i2 then 2 * x i2 * (2 * (x i0*x i0 + x i1*x i1 - x i2*x i2))
      else 0 := by
  apply partial1_eq_of_hd ((contDiff_ups3Fun i0 i1 i2).contDiffAt.of_le (by norm_num)) k
  have h0 := hd_upd_sq x k i0; have h1 := hd_upd_sq x k i1; have h2 := hd_upd_sq x k i2
  have hd := (((h0.mul h1).const_mul 4).sub (((h0.add h1).sub h2).mul ((h0.add h1).sub h2)))
  have heq : (fun t => ups3Fun i0 i1 i2 (Function.update x k t)) =
      fun t => 4 * ((Function.update x k t i0 * Function.update x k t i0) * (Function.update x k t i1 * Function.update x k t i1))
        - ((Function.update x k t i0 * Function.update x k t i0) + (Function.update x k t i1 * Function.update x k t i1) - (Function.update x k t i2 * Function.update x k t i2))
          * ((Function.update x k t i0 * Function.update x k t i0) + (Function.update x k t i1 * Function.update x k t i1) - (Function.update x k t i2 * Function.update x k t i2)) :=
    funext fun t => by unfold ups3Fun upsX; ring
  rw [heq]; refine hd.congr_deriv ?_
  by_cases hk0 : k = i0
  · subst hk0; simp [h01, h02, h01.symm, h02.symm]; ring
  · by_cases hk1 : k = i1
    · subst hk1; simp [hk0, h12, h12.symm, h01, h01.symm]; ring
    · by_cases hk2 : k = i2
      · subst hk2; simp [hk0, hk1, h02, h02.symm, h12, h12.symm]; ring
      · simp [hk0, hk1, hk2, Ne.symm hk0, Ne.symm hk1, Ne.symm hk2]

theorem ups3Fun_p2 (i0 i1 i2 : Fin 6) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (x : Fin 6 → ℝ) (i j : Fin 6) :
    partial2 j i (ups3Fun i0 i1 i2) x =
      if i = i0 then
        if j = i0 then 4 * (x i1*x i1 + x i2*x i2 - 3*(x i0*x i0))
        else if j = i1 then 8 * x i0 * x i1
        else if j = i2 then 8 * x i0 * x i2 else 0
      else if i = i1 then
        if j = i0 then 8 * x i0 * x i1
        else if j = i1 then 4 * (x i0*x i0 + x i2*x i2 - 3*(x i1*x i1))
        else if j = i2 then 8 * x i1 * x i2 else 0
      else if i = i2 then
        if j = i0 then 8 * x i0 * x i2
        else if j = i1 then 8 * x i1 * x i2
        else if j = i2 then 4 * (x i0*x i0 + x i1*x i1 - 3*(x i2*x i2)) else 0
      else 0 := by
  unfold partial2
  have hp1 : (fun y => partial1 i (ups3Fun i0 i1 i2) y) = _ := funext fun y => ups3Fun_p1 i0 i1 i2 h01 h02 h12 y i
  rw [hp1]
  have go_diag : ∀ (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      partial1 j (fun y : Fin 6 → ℝ => 2 * y a * (2 * (y b*y b + y c*y c - y a*y a))) x =
        if j = a then 4 * (x b*x b + x c*x c - 3*(x a*x a))
        else if j = b then 8 * x a * x b
        else if j = c then 8 * x a * x c else 0 := by
    intro a b c hab hac hbc
    apply partial1_eq_of_hd (by have := contDiff_coord6; have := contDiff_sq6; fun_prop) j
    have ha := (hd_upd_y x j a).const_mul 2
    have hb := hd_upd_sq x j b; have hc := hd_upd_sq x j c; have ha2 := hd_upd_sq x j a
    refine (ha.mul (((hb.add hc).sub ha2).const_mul 2)).congr_deriv ?_
    by_cases hja : j = a
    · subst hja; simp [hab, hac, hab.symm, hac.symm]; ring
    · by_cases hjb : j = b
      · subst hjb; simp [hja, hbc, hbc.symm, hab, hab.symm]; ring
      · by_cases hjc : j = c
        · subst hjc; simp [hja, hjb, hac, hac.symm, hbc, hbc.symm]; ring
        · simp [hja, hjb, hjc, Ne.symm hja, Ne.symm hjb, Ne.symm hjc]
  by_cases hi0 : i = i0
  · subst i; simp only [↓reduceIte]; exact go_diag i0 i1 i2 h01 h02 h12
  · by_cases hi1 : i = i1
    · subst i; simp only [hi0, ↓reduceIte]
      change partial1 j _ x = _; rw [go_diag i1 i0 i2 h01.symm h12 h02]
      by_cases hj0 : j = i0 <;> by_cases hj1 : j = i1 <;> by_cases hj2 : j = i2 <;>
        simp_all [mul_comm, mul_left_comm, add_comm]
    · by_cases hi2 : i = i2
      · subst i; simp only [hi0, hi1, ↓reduceIte]
        change partial1 j _ x = _; rw [go_diag i2 i0 i1 h02.symm h12.symm h01]
        by_cases hj0 : j = i0 <;> by_cases hj1 : j = i1 <;> by_cases hj2 : j = i2 <;>
          simp_all [mul_comm, mul_left_comm, add_comm]
      · simp only [hi0, hi1, hi2, ↓reduceIte]; simp [partial1]

private theorem ztSum3_bound (wa wb wc : Nat) (aa ab ac : Nat) (da db dc ha hb hc : ℝ)
    (hda : |da| ≤ (wa : ℝ) / (pSNat56 : ℝ)) (hdb : |db| ≤ (wb : ℝ) / (pSNat56 : ℝ)) (hdc : |dc| ≤ (wc : ℝ) / (pSNat56 : ℝ))
    (hha : |ha| ≤ (aa : ℝ) / (pSNat56 : ℝ)) (hhb : |hb| ≤ (ab : ℝ) / (pSNat56 : ℝ)) (hhc : |hc| ≤ (ac : ℝ) / (pSNat56 : ℝ)) :
    |da * ha + db * hb + dc * hc| ≤
      ((Nat.add (Nat.add (ztMulA aa wa) (ztMulA ab wb)) (ztMulA ac wc) : Nat) : ℝ) / (pSNat56 : ℝ) := by
  have hpS := pSNat56_pos_R
  have one : ∀ (w a : Nat) (d h : ℝ), |d| ≤ (w : ℝ) / (pSNat56 : ℝ) → |h| ≤ (a : ℝ) / (pSNat56 : ℝ) →
      |d * h| ≤ (ztMulA a w : ℝ) / (pSNat56 : ℝ) := fun w a d h hd hh => by
    rw [abs_mul]
    have hm := mul_le_mul hd hh (abs_nonneg _) (by positivity)
    have h3 := div_le_div_of_nonneg_right (ztMulA_ge a w) hpS.le
    have hrw : (w : ℝ) / (pSNat56 : ℝ) * ((a : ℝ) / (pSNat56 : ℝ)) =
        (a : ℝ) * (w : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) := by ring
    linarith
  have h1 := one wa aa da ha hda hha
  have h2 := one wb ab db hb hdb hhb
  have h3 := one wc ac dc hc hdc hhc
  have ht1 := abs_add_le (da * ha + db * hb) (dc * hc)
  have ht2 := abs_add_le (da * ha) (db * hb)
  simp only [Nat.add_eq, Nat.cast_add, add_div]; linarith

/-- Enclosure invariant for a 3-variable jet `J3` depending only on `(i0, i1, i2)`. -/
structure J3Encl (b : CBox6) (i0 i1 i2 : Fin 6) (f : (Fin 6 → ℝ) → ℝ) (J : J3) : Prop where
  diff2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f x
  dep3 : ∀ x, boxMemV2 b x → ∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → partial1 k f x = 0
  dep3_2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ i0 ∧ i ≠ i1 ∧ i ≠ i2) ∨ (j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2) → partial2 j i f x = 0
  v_mem : siMem J.v (f (boxMidV2 b))
  ga_mem : siMem J.ga (partial1 i0 f (boxMidV2 b))
  gb_mem : siMem J.gb (partial1 i1 f (boxMidV2 b))
  gc_mem : siMem J.gc (partial1 i2 f (boxMidV2 b))
  haa_mem : ∀ ξ, boxMemV2 b ξ → siMem J.haa (partial2 i0 i0 f ξ)
  hba_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hba (partial2 i0 i1 f ξ)
  hbb_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hbb (partial2 i1 i1 f ξ)
  hca_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hca (partial2 i0 i2 f ξ)
  hcb_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hcb (partial2 i1 i2 f ξ)
  hcc_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hcc (partial2 i2 i2 f ξ)

theorem invUps3_encl {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (i0 i1 i2 : Fin 6) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    {j : J3} {ivb p0 p1 p2 : SI}
    (hres : invUps3 ((mkSBox56 b).w.get i0) ((mkSBox56 b).w.get i1) ((mkSBox56 b).w.get i2)
      ((mkSBox56 b).c.get i0) ((mkSBox56 b).c.get i1) ((mkSBox56 b).c.get i2)
      (ziInfA ((mkSBox56 b).c.get i0) ((mkSBox56 b).w.get i0))
      (ziInfA ((mkSBox56 b).c.get i1) ((mkSBox56 b).w.get i1))
      (ziInfA ((mkSBox56 b).c.get i2) ((mkSBox56 b).w.get i2))
      (siMul56K ((mkSBox56 b).c.get i0) ((mkSBox56 b).c.get i0))
      (siMul56K ((mkSBox56 b).c.get i1) ((mkSBox56 b).c.get i1))
      (siMul56K ((mkSBox56 b).c.get i2) ((mkSBox56 b).c.get i2))
      (siMul56K (ziInfA ((mkSBox56 b).c.get i0) ((mkSBox56 b).w.get i0)) (ziInfA ((mkSBox56 b).c.get i0) ((mkSBox56 b).w.get i0)))
      (siMul56K (ziInfA ((mkSBox56 b).c.get i1) ((mkSBox56 b).w.get i1)) (ziInfA ((mkSBox56 b).c.get i1) ((mkSBox56 b).w.get i1)))
      (siMul56K (ziInfA ((mkSBox56 b).c.get i2) ((mkSBox56 b).w.get i2)) (ziInfA ((mkSBox56 b).c.get i2) ((mkSBox56 b).w.get i2)))
      = some (j, ivb, p0, p1, p2)) :
    (∀ x, boxMemV2 b x → 0 < ups3Fun i0 i1 i2 x) ∧
    J3Encl b i0 i1 i2 (fun x => (ups3Fun i0 i1 i2 x)⁻¹) j ∧
    (∀ x, boxMemV2 b x → siMem ivb ((ups3Fun i0 i1 i2 x)⁻¹)) ∧
    (∀ x, boxMemV2 b x → siMem p0 (partial1 i0 (fun y => (ups3Fun i0 i1 i2 y)⁻¹) x)) ∧
    (∀ x, boxMemV2 b x → siMem p1 (partial1 i1 (fun y => (ups3Fun i0 i1 i2 y)⁻¹) x)) ∧
    (∀ x, boxMemV2 b x → siMem p2 (partial1 i2 (fun y => (ups3Fun i0 i1 i2 y)⁻¹) x)) := by
  set box := mkSBox56 b
  have hb : SBoxOk box b := mkSBox56_ok hv
  have hm := sBoxOk_mid_mem hb
  have hδ : ∀ x, boxMemV2 b x → ∀ k : Fin 6, |x k - boxMidV2 b k| ≤ (box.w.get k : ℝ) / (pSNat56 : ℝ) :=
    fun x hx => sBoxOk_delta_bound hb hx
  have hY : ∀ x, boxMemV2 b x → ∀ k : Fin 6, siMem (ziInfA (box.c.get k) (box.w.get k)) (x k) :=
    fun x hx k => siMem_ziInfA (hb.c_mem k) (hδ x hx k)
  have hX : ∀ x, boxMemV2 b x → ∀ k : Fin 6, siMem (siMul56K (ziInfA (box.c.get k) (box.w.get k)) (ziInfA (box.c.get k) (box.w.get k))) (x k * x k) :=
    fun x hx k => siMem_mul56K (hY x hx k) (hY x hx k)
  have h3_bounds : ∀ {g : (Fin 6 → ℝ) → ℝ} {Gv Ga Gb Gc Haa Hab Hac Hbb Hbc Hcc : SI},
      (∀ x, boxMemV2 b x → ContDiffAt ℝ 2 g x) →
      (∀ x, boxMemV2 b x → ∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → partial1 k g x = 0) →
      (∀ x, boxMemV2 b x → ∀ i j, (i ≠ i0 ∧ i ≠ i1 ∧ i ≠ i2) ∨ (j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2) → partial2 j i g x = 0) →
      siMem Gv (g (boxMidV2 b)) →
      siMem Ga (partial1 i0 g (boxMidV2 b)) → siMem Gb (partial1 i1 g (boxMidV2 b)) → siMem Gc (partial1 i2 g (boxMidV2 b)) →
      (∀ ξ, boxMemV2 b ξ → siMem Haa (partial2 i0 i0 g ξ)) → (∀ ξ, boxMemV2 b ξ → siMem Hab (partial2 i0 i1 g ξ)) →
      (∀ ξ, boxMemV2 b ξ → siMem Hac (partial2 i0 i2 g ξ)) → (∀ ξ, boxMemV2 b ξ → siMem Hbb (partial2 i1 i1 g ξ)) →
      (∀ ξ, boxMemV2 b ξ → siMem Hbc (partial2 i1 i2 g ξ)) → (∀ ξ, boxMemV2 b ξ → siMem Hcc (partial2 i2 i2 g ξ)) →
      let wa := box.w.get i0; let wb := box.w.get i1; let wc := box.w.get i2
      let ra := Nat.add (Nat.add (ztMulA (ziAbsA Haa) wa) (ztMulA (ziAbsA Hab) wb)) (ztMulA (ziAbsA Hac) wc)
      let rb := Nat.add (Nat.add (ztMulA (ziAbsA Hab) wa) (ztMulA (ziAbsA Hbb) wb)) (ztMulA (ziAbsA Hbc) wc)
      let rc := Nat.add (Nat.add (ztMulA (ziAbsA Hac) wa) (ztMulA (ziAbsA Hbc) wb)) (ztMulA (ziAbsA Hcc) wc)
      let gl := Nat.add (Nat.add (ztMulA (ziAbsA Ga) wa) (ztMulA (ziAbsA Gb) wb)) (ztMulA (ziAbsA Gc) wc)
      let q := Nat.add (Nat.add (ztMulA ra wa) (ztMulA rb wb)) (ztMulA rc wc)
      (∀ x, boxMemV2 b x → siMem (ziInfA Gv (Nat.add gl (Nat.shiftRight (Nat.add q 1) 1))) (g x)) ∧
      (∀ x, boxMemV2 b x → siMem (ziInfA Ga ra) (partial1 i0 g x)) ∧
      (∀ x, boxMemV2 b x → siMem (ziInfA Gb rb) (partial1 i1 g x)) ∧
      (∀ x, boxMemV2 b x → siMem (ziInfA Gc rc) (partial1 i2 g x)) := by
    intro g Gv Ga Gb Gc Haa Hab Hac Hbb Hbc Hcc hd2 hdep1 hdep2 hGv hGa hGb hGc hHaa hHab hHac hHbb hHbc hHcc
    dsimp only
    have hpS := pSNat56_pos_R
    have hsum3 : ∀ (x : Fin 6 → ℝ) (F : Fin 6 → ℝ),
        (∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → F k = 0) →
        ∑ k : Fin 6, (x k - boxMidV2 b k) * F k =
          (x i0 - boxMidV2 b i0) * F i0 + (x i1 - boxMidV2 b i1) * F i1 + (x i2 - boxMidV2 b i2) * F i2 := by
      intro x F hF
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i2⟩⟩)]
      have hrest : ∑ k ∈ ((Finset.univ.erase i0).erase i1).erase i2, (x k - boxMidV2 b k) * F k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have h2' := (Finset.mem_erase.mp hk).1
          have h1' := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have h0' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
          rw [hF k h0' h1' h2', mul_zero]
      rw [hrest, add_zero, add_assoc]
    have hrow : ∀ x ξ, boxMemV2 b x → boxMemV2 b ξ →
        |∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i0 g ξ| ≤
          ((Nat.add (Nat.add (ztMulA (ziAbsA Haa) (box.w.get i0)) (ztMulA (ziAbsA Hab) (box.w.get i1))) (ztMulA (ziAbsA Hac) (box.w.get i2))) : ℝ) / (pSNat56 : ℝ) ∧
        |∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i1 g ξ| ≤
          ((Nat.add (Nat.add (ztMulA (ziAbsA Hab) (box.w.get i0)) (ztMulA (ziAbsA Hbb) (box.w.get i1))) (ztMulA (ziAbsA Hbc) (box.w.get i2))) : ℝ) / (pSNat56 : ℝ) ∧
        |∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i2 g ξ| ≤
          ((Nat.add (Nat.add (ztMulA (ziAbsA Hac) (box.w.get i0)) (ztMulA (ziAbsA Hbc) (box.w.get i1))) (ztMulA (ziAbsA Hcc) (box.w.get i2))) : ℝ) / (pSNat56 : ℝ) := by
      intro x ξ hx hξ
      refine ⟨?_, ?_, ?_⟩
      · rw [hsum3 x _ fun k h0 h1 h2 => hdep2 ξ hξ i0 k (Or.inr ⟨h0, h1, h2⟩)]
        rw [partial2_comm (hd2 ξ hξ) i1 i0, partial2_comm (hd2 ξ hξ) i2 i0]
        exact ztSum3_bound _ _ _ _ _ _ _ _ _ _ _ _ (hδ x hx i0) (hδ x hx i1) (hδ x hx i2)
          (by rw [ziAbsA_eq]; exact siMem_abs (hHaa ξ hξ)) (by rw [ziAbsA_eq]; exact siMem_abs (hHab ξ hξ)) (by rw [ziAbsA_eq]; exact siMem_abs (hHac ξ hξ))
      · rw [hsum3 x _ fun k h0 h1 h2 => hdep2 ξ hξ i1 k (Or.inr ⟨h0, h1, h2⟩)]
        rw [partial2_comm (hd2 ξ hξ) i2 i1]
        exact ztSum3_bound _ _ _ _ _ _ _ _ _ _ _ _ (hδ x hx i0) (hδ x hx i1) (hδ x hx i2)
          (by rw [ziAbsA_eq]; exact siMem_abs (hHab ξ hξ)) (by rw [ziAbsA_eq]; exact siMem_abs (hHbb ξ hξ)) (by rw [ziAbsA_eq]; exact siMem_abs (hHbc ξ hξ))
      · rw [hsum3 x _ fun k h0 h1 h2 => hdep2 ξ hξ i2 k (Or.inr ⟨h0, h1, h2⟩)]
        exact ztSum3_bound _ _ _ _ _ _ _ _ _ _ _ _ (hδ x hx i0) (hδ x hx i1) (hδ x hx i2)
          (by rw [ziAbsA_eq]; exact siMem_abs (hHac ξ hξ)) (by rw [ziAbsA_eq]; exact siMem_abs (hHbc ξ hξ)) (by rw [ziAbsA_eq]; exact siMem_abs (hHcc ξ hξ))
    have hmvt : ∀ (x : Fin 6 → ℝ) (hx : boxMemV2 b x) (i : Fin 6),
        ∃ ξ, boxMemV2 b ξ ∧ partial1 i g x - partial1 i g (boxMidV2 b) = ∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i g ξ := by
      intro x hx i
      set c := boxMidV2 b; set δ : Fin 6 → ℝ := fun k => x k - c k; set γ : ℝ → (Fin 6 → ℝ) := fun t k => c k + t * δ k
      have hγm : ∀ t ∈ Set.Icc (0 : ℝ) 1, boxMemV2 b (γ t) := fun t ht => sBoxOk_convex hb hx t ht
      have hγd : ∀ t, HasDerivAt γ δ t := fun t => by
        rw [show γ = fun s => c + s • δ by funext s k; simp [γ, Pi.add_apply, Pi.smul_apply]]
        exact ((hasDerivAt_id t).smul_const δ |>.const_add c).congr_deriv (by simp)
      have hGd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => partial1 i g (γ s)) (∑ k : Fin 6, δ k * partial2 k i g (γ t)) t := fun t ht => by
        have h1 := (differentiableAt_partial1 (hd2 (γ t) (hγm t ht)) i).hasFDerivAt.comp_hasDerivAt t (hγd t)
        rwa [clm_apply_eq_sum_coordN] at h1
      obtain ⟨τ, hτ, hMVT⟩ := exists_deriv_eq_slope (fun s => partial1 i g (γ s)) (by norm_num : (0 : ℝ) < 1)
        (fun t ht => (hGd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hGd t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      refine ⟨γ τ, hγm τ (Set.Ioo_subset_Icc_self hτ), ?_⟩
      have h0 : partial1 i g (γ 0) = partial1 i g c := by simp [γ]
      have h1 : partial1 i g (γ 1) = partial1 i g x := by rw [show γ 1 = x by funext k; simp [γ, δ]]
      rw [← h1, ← h0, ← (hGd τ (Set.Ioo_subset_Icc_self hτ)).deriv, hMVT]; ring
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨ξ, hξ, hT⟩ := taylorN_exact_point (D := {y | boxMemV2 b y}) hm (fun y hy t ht => sBoxOk_convex hb hy t ht) hd2 hx
      have hgl : |∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k g (boxMidV2 b)| ≤
          ((Nat.add (Nat.add (ztMulA (ziAbsA Ga) (box.w.get i0)) (ztMulA (ziAbsA Gb) (box.w.get i1))) (ztMulA (ziAbsA Gc) (box.w.get i2))) : ℝ) / (pSNat56 : ℝ) := by
        rw [hsum3 x _ fun k h0 h1 h2 => hdep1 _ hm k h0 h1 h2]
        exact ztSum3_bound _ _ _ _ _ _ _ _ _ _ _ _ (hδ x hx i0) (hδ x hx i1) (hδ x hx i2)
          (by rw [ziAbsA_eq]; exact siMem_abs hGa) (by rw [ziAbsA_eq]; exact siMem_abs hGb) (by rw [ziAbsA_eq]; exact siMem_abs hGc)
      obtain ⟨hr0, hr1, hr2⟩ := hrow x ξ hx hξ
      set ra := Nat.add (Nat.add (ztMulA (ziAbsA Haa) (box.w.get i0)) (ztMulA (ziAbsA Hab) (box.w.get i1))) (ztMulA (ziAbsA Hac) (box.w.get i2))
      set rb := Nat.add (Nat.add (ztMulA (ziAbsA Hab) (box.w.get i0)) (ztMulA (ziAbsA Hbb) (box.w.get i1))) (ztMulA (ziAbsA Hbc) (box.w.get i2))
      set rc := Nat.add (Nat.add (ztMulA (ziAbsA Hac) (box.w.get i0)) (ztMulA (ziAbsA Hbc) (box.w.get i1))) (ztMulA (ziAbsA Hcc) (box.w.get i2))
      set mN := Nat.add (Nat.add (ztMulA ra (box.w.get i0)) (ztMulA rb (box.w.get i1))) (ztMulA rc (box.w.get i2))
      have hq : |(1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i g ξ| ≤
          ((Nat.shiftRight (Nat.add mN 1) 1) : ℝ) / (pSNat56 : ℝ) := by
        have hsum_i : ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i g ξ =
            (x i0 - boxMidV2 b i0) * ∑ j : Fin 6, (x j - boxMidV2 b j) * partial2 j i0 g ξ +
            (x i1 - boxMidV2 b i1) * ∑ j : Fin 6, (x j - boxMidV2 b j) * partial2 j i1 g ξ +
            (x i2 - boxMidV2 b i2) * ∑ j : Fin 6, (x j - boxMidV2 b j) * partial2 j i2 g ξ := by
          rw [← hsum3 x (fun i => ∑ j : Fin 6, (x j - boxMidV2 b j) * partial2 j i g ξ) fun i h0 h1 h2 =>
            Finset.sum_eq_zero fun j _ => by rw [hdep2 ξ hξ i j (Or.inl ⟨h0, h1, h2⟩), mul_zero]]
          refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_i]
        have h3 := ztSum3_bound (box.w.get i0) (box.w.get i1) (box.w.get i2) ra rb rc _ _ _ _ _ _ (hδ x hx i0) (hδ x hx i1) (hδ x hx i2) hr0 hr1 hr2
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hhalf := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hsr := div_le_div_of_nonneg_right (shiftRight1_add1_ge mN) hpS.le
        have h12 : (1 / 2 : ℝ) * ((mN : ℝ) / (pSNat56 : ℝ)) = ((mN : ℝ) / 2) / (pSNat56 : ℝ) := by ring
        linarith
      apply siMem_ziInfA hGv
      have hdiff : g x - g (boxMidV2 b) = (∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k g (boxMidV2 b)) +
          (1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i g ξ := by linarith
      rw [hdiff, Nat.add_eq, Nat.cast_add, add_div]
      linarith [abs_add_le (∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k g (boxMidV2 b))
        ((1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i g ξ)]
    · obtain ⟨ξ, hξ, hd⟩ := hmvt x hx i0; exact siMem_ziInfA hGa (hd ▸ (hrow x ξ hx hξ).1)
    · obtain ⟨ξ, hξ, hd⟩ := hmvt x hx i1; exact siMem_ziInfA hGb (hd ▸ (hrow x ξ hx hξ).2.1)
    · obtain ⟨ξ, hξ, hd⟩ := hmvt x hx i2; exact siMem_ziInfA hGc (hd ▸ (hrow x ξ hx hξ).2.2)
  have hup_d2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 (ups3Fun i0 i1 i2) x := fun x _ => (contDiff_ups3Fun i0 i1 i2).contDiffAt
  have hup_dep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → partial1 k (ups3Fun i0 i1 i2) x = 0 := fun x _ k h0 h1 h2 => by
    rw [ups3Fun_p1 i0 i1 i2 h01 h02 h12]; simp [h0, h1, h2]
  have hup_dep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ i0 ∧ i ≠ i1 ∧ i ≠ i2) ∨ (j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2) → partial2 j i (ups3Fun i0 i1 i2) x = 0 := fun x _ i j h => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]
    rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · simp [h0, h1, h2]
    · split_ifs <;> simp_all
  have hxa := siMem_mul56K (hb.c_mem i0) (hb.c_mem i0)
  have hxb := siMem_mul56K (hb.c_mem i1) (hb.c_mem i1)
  have hxc := siMem_mul56K (hb.c_mem i2) (hb.c_mem i2)
  let ya := box.c.get i0; let yb := box.c.get i1; let yc := box.c.get i2
  let Ya := ziInfA ya (box.w.get i0); let Yb := ziInfA yb (box.w.get i1); let Yc := ziInfA yc (box.w.get i2)
  let xa := siMul56K ya ya; let xb := siMul56K yb yb; let xc := siMul56K yc yc
  let Xa := siMul56K Ya Ya; let Xb := siMul56K Yb Yb; let Xc := siMul56K Yc Yc
  have hup_v : siMem (siSubK (siDblK (siDblK (siMul56K xa xb))) (siMul56K (siSubK (siAddK xa xb) xc) (siSubK (siAddK xa xb) xc))) (ups3Fun i0 i1 i2 (boxMidV2 b)) := by
    convert siMem_subK (siMem_dblK (siMem_dblK (siMem_mul56K hxa hxb)))
      (siMem_mul56K (siMem_subK (siMem_addK hxa hxb) hxc) (siMem_subK (siMem_addK hxa hxb) hxc)) using 1
    unfold ups3Fun upsX; ring
  have hup_ga : siMem (siDblK (siDblK (siMul56K ya (siSubK (siAddK xb xc) xa)))) (partial1 i0 (ups3Fun i0 i1 i2) (boxMidV2 b)) := by
    rw [ups3Fun_p1 i0 i1 i2 h01 h02 h12]; simp only [↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_mul56K (hb.c_mem i0) (siMem_subK (siMem_addK hxb hxc) hxa))) using 1; ring
  have hup_gb : siMem (siDblK (siDblK (siMul56K yb (siSubK (siAddK xa xc) xb)))) (partial1 i1 (ups3Fun i0 i1 i2) (boxMidV2 b)) := by
    rw [ups3Fun_p1 i0 i1 i2 h01 h02 h12]; simp only [h01.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_mul56K (hb.c_mem i1) (siMem_subK (siMem_addK hxa hxc) hxb))) using 1; ring
  have hup_gc : siMem (siDblK (siDblK (siMul56K yc (siSubK (siAddK xa xb) xc)))) (partial1 i2 (ups3Fun i0 i1 i2) (boxMidV2 b)) := by
    rw [ups3Fun_p1 i0 i1 i2 h01 h02 h12]; simp only [h02.symm, h12.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_mul56K (hb.c_mem i2) (siMem_subK (siMem_addK hxa hxb) hxc))) using 1; ring
  have hup_haa : ∀ ξ, boxMemV2 b ξ → siMem (siDblK (siDblK (siSubK (siAddK Xb Xc) (siAddK (siDblK Xa) Xa)))) (partial2 i0 i0 (ups3Fun i0 i1 i2) ξ) := fun ξ hξ => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]; simp only [↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_subK (siMem_addK (hX ξ hξ i1) (hX ξ hξ i2)) (siMem_addK (siMem_dblK (hX ξ hξ i0)) (hX ξ hξ i0)))) using 1; ring
  have hup_hbb : ∀ ξ, boxMemV2 b ξ → siMem (siDblK (siDblK (siSubK (siAddK Xa Xc) (siAddK (siDblK Xb) Xb)))) (partial2 i1 i1 (ups3Fun i0 i1 i2) ξ) := fun ξ hξ => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]; simp only [h01.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_subK (siMem_addK (hX ξ hξ i0) (hX ξ hξ i2)) (siMem_addK (siMem_dblK (hX ξ hξ i1)) (hX ξ hξ i1)))) using 1; ring
  have hup_hcc : ∀ ξ, boxMemV2 b ξ → siMem (siDblK (siDblK (siSubK (siAddK Xa Xb) (siAddK (siDblK Xc) Xc)))) (partial2 i2 i2 (ups3Fun i0 i1 i2) ξ) := fun ξ hξ => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]; simp only [h02.symm, h12.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_subK (siMem_addK (hX ξ hξ i0) (hX ξ hξ i1)) (siMem_addK (siMem_dblK (hX ξ hξ i2)) (hX ξ hξ i2)))) using 1; ring
  have hup_hab : ∀ ξ, boxMemV2 b ξ → siMem (siDblK (siDblK (siDblK (siMul56K Ya Yb)))) (partial2 i0 i1 (ups3Fun i0 i1 i2) ξ) := fun ξ hξ => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]; simp only [h01.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ i0) (hY ξ hξ i1)))) using 1; ring
  have hup_hac : ∀ ξ, boxMemV2 b ξ → siMem (siDblK (siDblK (siDblK (siMul56K Ya Yc)))) (partial2 i0 i2 (ups3Fun i0 i1 i2) ξ) := fun ξ hξ => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]; simp only [h02.symm, h12.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ i0) (hY ξ hξ i2)))) using 1; ring
  have hup_hbc : ∀ ξ, boxMemV2 b ξ → siMem (siDblK (siDblK (siDblK (siMul56K Yb Yc)))) (partial2 i1 i2 (ups3Fun i0 i1 i2) ξ) := fun ξ hξ => by
    rw [ups3Fun_p2 i0 i1 i2 h01 h02 h12]; simp only [h02.symm, h12.symm, h01.symm, ↓reduceIte]
    convert siMem_dblK (siMem_dblK (siMem_dblK (siMem_mul56K (hY ξ hξ i1) (hY ξ hξ i2)))) using 1; ring
  obtain ⟨hvb, hpa, hpb, hpc⟩ := h3_bounds hup_d2 hup_dep1 hup_dep2 hup_v hup_ga hup_gb hup_gc
    hup_haa hup_hab hup_hac hup_hbb hup_hbc hup_hcc
  have hopt_some : ∀ {α β : Type} {o : Option α} {f : α → Option β} {y : β},
      Option.rec none f o = some y → ∃ x, o = some x ∧ f x = some y := fun {α β o f y} h => by
    cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩
  unfold invUps3 at hres
  obtain ⟨iv, hV_eq, hres2⟩ := hopt_some hres
  obtain ⟨ib, hB_eq, hres3⟩ := hopt_some hres2
  have htuple := Option.some.inj hres3
  have hjeq := congrArg Prod.fst htuple
  have hveq := congrArg (fun t => t.2.1) htuple
  have h0eq := congrArg (fun t => t.2.2.1) htuple
  have h1eq := congrArg (fun t => t.2.2.2.1) htuple
  have h2eq := congrArg (fun t => t.2.2.2.2) htuple
  subst hjeq; subst hveq; subst h0eq; subst h1eq; subst h2eq
  rw [siInvPos56K_eq] at hV_eq hB_eq
  obtain ⟨hposM, hiv⟩ := siMem_invPos56 hV_eq hup_v
  have hposAll : ∀ x, boxMemV2 b x → 0 < ups3Fun i0 i1 i2 x := fun x hx => (siMem_invPos56 hB_eq (hvb x hx)).1
  have hinv_d2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 (fun y => (ups3Fun i0 i1 i2 y)⁻¹) x := fun x hx =>
    (contDiffAt_inv ℝ (ne_of_gt (hposAll x hx))).comp x (hup_d2 x hx)
  have hp1_eq : ∀ x, boxMemV2 b x → ∀ k,
      partial1 k (fun y => (ups3Fun i0 i1 i2 y)⁻¹) x =
        partial1 k (ups3Fun i0 i1 i2) x * -((ups3Fun i0 i1 i2 x)⁻¹ * (ups3Fun i0 i1 i2 x)⁻¹) := fun x hx k => by
    change partial1 k ((fun s : ℝ => s⁻¹) ∘ ups3Fun i0 i1 i2) x = _
    rw [partial1_comp (contDiffAt_inv (n := 1) ℝ (ne_of_gt (hposAll x hx)))
      ((hup_d2 x hx).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)) k, deriv_inv_a (ne_of_gt (hposAll x hx)), mul_comm]
  have hp2_eq : ∀ ξ, boxMemV2 b ξ → ∀ i j',
      partial2 j' i (fun y => (ups3Fun i0 i1 i2 y)⁻¹) ξ =
        (partial1 j' (ups3Fun i0 i1 i2) ξ * (((ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹) +
          ((ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹))) * partial1 i (ups3Fun i0 i1 i2) ξ +
        partial2 j' i (ups3Fun i0 i1 i2) ξ * -((ups3Fun i0 i1 i2 ξ)⁻¹ * (ups3Fun i0 i1 i2 ξ)⁻¹) := fun ξ hξ i j' => by
    change partial2 j' i ((fun s : ℝ => s⁻¹) ∘ ups3Fun i0 i1 i2) ξ = _
    rw [partial2_comp (contDiffAt_inv (n := 2) ℝ (ne_of_gt (hposAll ξ hξ))) (hup_d2 ξ hξ) j' i,
        deriv_inv_a (ne_of_gt (hposAll ξ hξ)), deriv2_inv_a (ne_of_gt (hposAll ξ hξ))]; ring
  have hJ : J3Encl b i0 i1 i2 (fun x => (ups3Fun i0 i1 i2 x)⁻¹)
      (let ga := siDblK (siDblK (siMul56K ya (siSubK (siAddK xb xc) xa)))
       let gb := siDblK (siDblK (siMul56K yb (siSubK (siAddK xa xc) xb)))
       let gc := siDblK (siDblK (siMul56K yc (siSubK (siAddK xa xb) xc)))
       let haa := siDblK (siDblK (siSubK (siAddK Xb Xc) (siAddK (siDblK Xa) Xa)))
       let hbb := siDblK (siDblK (siSubK (siAddK Xa Xc) (siAddK (siDblK Xb) Xb)))
       let hcc := siDblK (siDblK (siSubK (siAddK Xa Xb) (siAddK (siDblK Xc) Xc)))
       let hab := siDblK (siDblK (siDblK (siMul56K Ya Yb)))
       let hac := siDblK (siDblK (siDblK (siMul56K Ya Yc)))
       let hbc := siDblK (siDblK (siDblK (siMul56K Yb Yc)))
       let ra := Nat.add (Nat.add (ztMulA (ziAbsA haa) (box.w.get i0)) (ztMulA (ziAbsA hab) (box.w.get i1))) (ztMulA (ziAbsA hac) (box.w.get i2))
       let rb := Nat.add (Nat.add (ztMulA (ziAbsA hab) (box.w.get i0)) (ztMulA (ziAbsA hbb) (box.w.get i1))) (ztMulA (ziAbsA hbc) (box.w.get i2))
       let rc := Nat.add (Nat.add (ztMulA (ziAbsA hac) (box.w.get i0)) (ztMulA (ziAbsA hbc) (box.w.get i1))) (ztMulA (ziAbsA hcc) (box.w.get i2))
       let pa := ziInfA ga ra; let pb := ziInfA gb rb; let pc := ziInfA gc rc
       let ib2 := siMul56K ib ib; let uFv := siNegK (siMul56K iv iv)
       let uFb := siNegK ib2; let uSb := siDblK (siMul56K ib2 ib)
       let sa := siMul56K pa uSb; let sb := siMul56K pb uSb; let sc := siMul56K pc uSb
       ⟨iv, siMul56K ga uFv, siMul56K gb uFv, siMul56K gc uFv,
        siAddK (siMul56K sa pa) (siMul56K haa uFb), siAddK (siMul56K sa pb) (siMul56K hab uFb),
        siAddK (siMul56K sb pb) (siMul56K hbb uFb), siAddK (siMul56K sa pc) (siMul56K hac uFb),
        siAddK (siMul56K sb pc) (siMul56K hbc uFb), siAddK (siMul56K sc pc) (siMul56K hcc uFb)⟩) := {
    diff2 := hinv_d2
    dep3 := fun x hx k h0 h1 h2 => by rw [hp1_eq x hx k, hup_dep1 x hx k h0 h1 h2, zero_mul]
    dep3_2 := fun x hx i j' h => by
      rw [hp2_eq x hx i j']
      rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · rw [hup_dep1 x hx i h0 h1 h2, hup_dep2 x hx i j' (Or.inl ⟨h0, h1, h2⟩)]; ring
      · rw [hup_dep1 x hx j' h0 h1 h2, hup_dep2 x hx i j' (Or.inr ⟨h0, h1, h2⟩)]; ring
    v_mem := hiv
    ga_mem := by rw [hp1_eq _ hm]; exact siMem_mul56K hup_ga (siMem_negK (siMem_mul56K hiv hiv))
    gb_mem := by rw [hp1_eq _ hm]; exact siMem_mul56K hup_gb (siMem_negK (siMem_mul56K hiv hiv))
    gc_mem := by rw [hp1_eq _ hm]; exact siMem_mul56K hup_gc (siMem_negK (siMem_mul56K hiv hiv))
    haa_mem := fun ξ hξ => by
      obtain ⟨_, hbm⟩ := siMem_invPos56 hB_eq (hvb ξ hξ)
      rw [hp2_eq ξ hξ]; exact siMem_addK (siMem_mul56K (siMem_mul56K (hpa ξ hξ) (siMem_dblK (siMem_mul56K (siMem_mul56K hbm hbm) hbm))) (hpa ξ hξ)) (siMem_mul56K (hup_haa ξ hξ) (siMem_negK (siMem_mul56K hbm hbm)))
    hba_mem := fun ξ hξ => by
      obtain ⟨_, hbm⟩ := siMem_invPos56 hB_eq (hvb ξ hξ)
      rw [hp2_eq ξ hξ]; exact siMem_addK (siMem_mul56K (siMem_mul56K (hpa ξ hξ) (siMem_dblK (siMem_mul56K (siMem_mul56K hbm hbm) hbm))) (hpb ξ hξ)) (siMem_mul56K (hup_hab ξ hξ) (siMem_negK (siMem_mul56K hbm hbm)))
    hbb_mem := fun ξ hξ => by
      obtain ⟨_, hbm⟩ := siMem_invPos56 hB_eq (hvb ξ hξ)
      rw [hp2_eq ξ hξ]; exact siMem_addK (siMem_mul56K (siMem_mul56K (hpb ξ hξ) (siMem_dblK (siMem_mul56K (siMem_mul56K hbm hbm) hbm))) (hpb ξ hξ)) (siMem_mul56K (hup_hbb ξ hξ) (siMem_negK (siMem_mul56K hbm hbm)))
    hca_mem := fun ξ hξ => by
      obtain ⟨_, hbm⟩ := siMem_invPos56 hB_eq (hvb ξ hξ)
      rw [hp2_eq ξ hξ]; exact siMem_addK (siMem_mul56K (siMem_mul56K (hpa ξ hξ) (siMem_dblK (siMem_mul56K (siMem_mul56K hbm hbm) hbm))) (hpc ξ hξ)) (siMem_mul56K (hup_hac ξ hξ) (siMem_negK (siMem_mul56K hbm hbm)))
    hcb_mem := fun ξ hξ => by
      obtain ⟨_, hbm⟩ := siMem_invPos56 hB_eq (hvb ξ hξ)
      rw [hp2_eq ξ hξ]; exact siMem_addK (siMem_mul56K (siMem_mul56K (hpb ξ hξ) (siMem_dblK (siMem_mul56K (siMem_mul56K hbm hbm) hbm))) (hpc ξ hξ)) (siMem_mul56K (hup_hbc ξ hξ) (siMem_negK (siMem_mul56K hbm hbm)))
    hcc_mem := fun ξ hξ => by
      obtain ⟨_, hbm⟩ := siMem_invPos56 hB_eq (hvb ξ hξ)
      rw [hp2_eq ξ hξ]; exact siMem_addK (siMem_mul56K (siMem_mul56K (hpc ξ hξ) (siMem_dblK (siMem_mul56K (siMem_mul56K hbm hbm) hbm))) (hpc ξ hξ)) (siMem_mul56K (hup_hcc ξ hξ) (siMem_negK (siMem_mul56K hbm hbm)))
  }
  exact ⟨hposAll, hJ, h3_bounds hJ.diff2 hJ.dep3 hJ.dep3_2 hJ.v_mem hJ.ga_mem hJ.gb_mem hJ.gc_mem
    hJ.haa_mem hJ.hba_mem hJ.hca_mem hJ.hbb_mem hJ.hcb_mem hJ.hcc_mem⟩

end Kepler.Nli.Engines.RestCompact
