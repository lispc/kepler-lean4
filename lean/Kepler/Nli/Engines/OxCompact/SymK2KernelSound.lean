/-
Kepler.Nli.Engines.OxCompact.SymK2KernelSound — Soundness Bridge for `SymK2Kernel`.

Connects pure-`Nat` `2^-96` `SI96` / `SJet96` / `Tree8` / `sRuleMatan96K` / `sSlackOk96`
to `PJet96.JetEncl96` (`OxCompact.PJet96Sound`) without touching `PJet2Sound.lean`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.OxCompact.SymK2KernelSI96Sound

@[expose] public section

namespace Kepler.Nli.Engines.OxCompact.SymK2K

open OxI
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.OxCompact.SymK2
open Kepler.Nli.Engines.OxCompact.PJet96

set_option autoImplicit false
set_option maxRecDepth 300000

/-! ## 2. `SBox96`, `SJet96`, `JetEncl96` Combinators, & `sSlackOk96` Soundness -/

def sbRad (sb : SBox96) (i : Fin 6) : Nat :=
  match i.val with | 0 => sb.w0 | 1 => sb.w1 | 2 => sb.w2 | 3 => sb.w3 | 4 => sb.w4 | _ => sb.w5

def sbCenter (sb : SBox96) (i : Fin 6) : SI96 :=
  match i.val with | 0 => sb.c0 | 1 => sb.c1 | 2 => sb.c2 | 3 => sb.c3 | 4 => sb.c4 | _ => sb.c5

theorem mkSBox96_rad_ge {b : CBox6} (hv : boxValidB b.lo b.hi = true) (i : Fin 6) :
    ((qrVal (b.hi i) : ℝ) - (qrVal (b.lo i) : ℝ)) / 2 ≤ (sbRad (mkSBox96 b) i : ℝ) / pS := by
  have hpS := pS96_pos_R
  have hrad_def : ∀ lo hi : OxI.QR, qrVal lo ≤ qrVal hi →
      ((qrVal hi : ℝ) - (qrVal lo : ℝ)) / 2 ≤
      (let d1 := Nat.succ lo.d; let d2 := Nat.succ hi.d
       let num : Int := (hi.n * (d1 : Int) - lo.n * (d2 : Int)) * (pS96 : Int)
       let den : Nat := Nat.mul 2 (Nat.mul d1 d2)
       (match num with | .ofNat k => ceilDivNat k den | .negSucc _ => 0 : Nat) : ℝ) / pS := by
    intro lo hi hloh
    have hd1 : (0 : ℝ) < Nat.succ lo.d := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hd2 : (0 : ℝ) < Nat.succ hi.d := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hden_pos : 0 < Nat.mul 2 (Nat.mul (Nat.succ lo.d) (Nat.succ hi.d)) :=
      show 0 < 2 * (lo.d.succ * hi.d.succ) by positivity
    have hlohQ : (lo.n : ℚ) / ((lo.d : ℚ) + 1) ≤ (hi.n : ℚ) / ((hi.d : ℚ) + 1) := by
      simpa [qrVal] using hloh
    have hnum_nn : 0 ≤ (hi.n * ((Nat.succ lo.d : Nat) : Int) - lo.n * ((Nat.succ hi.d : Nat) : Int)) * (pS96 : Int) := by
      have hp : (0 : Int) ≤ pS96 := by decide
      have h1 : lo.n * ((hi.d : Int) + 1) ≤ hi.n * ((lo.d : Int) + 1) := by
        have := (div_le_div_iff₀ (show (0 : ℚ) < (lo.d : ℚ) + 1 by positivity) (show (0 : ℚ) < (hi.d : ℚ) + 1 by positivity)).mp hlohQ
        exact_mod_cast this
      have h1' : lo.n * ((Nat.succ hi.d : Nat) : Int) ≤ hi.n * ((Nat.succ lo.d : Nat) : Int) := by
        simpa [Nat.cast_succ] using h1
      exact mul_nonneg (by omega) hp
    cases hnum : (hi.n * ((Nat.succ lo.d : Nat) : Int) - lo.n * ((Nat.succ hi.d : Nat) : Int)) * (pS96 : Int) with
    | negSucc m => rw [hnum] at hnum_nn; exact absurd hnum_nn (by omega)
    | ofNat k =>
      dsimp only
      have hkR : (k : ℝ) = ((hi.n : ℝ) * (lo.d + 1 : ℝ) - (lo.n : ℝ) * (hi.d + 1 : ℝ)) * pS := by
        have hI : (k : Int) = (hi.n * ((Nat.succ lo.d : Nat) : Int) - lo.n * ((Nat.succ hi.d : Nat) : Int)) * (pS96 : Int) :=
          hnum.symm
        have hR : ((k : Int) : ℝ) = (((hi.n * ((Nat.succ lo.d : Nat) : Int) - lo.n * ((Nat.succ hi.d : Nat) : Int)) * (pS96 : Int) : Int) : ℝ) := by
          exact_mod_cast hI
        push_cast [pS96_eq] at hR; linarith
      have hc := div_le_div_of_nonneg_right (div_le_ceilDivNat k (Nat.mul 2 (Nat.mul (Nat.succ lo.d) (Nat.succ hi.d))) hden_pos) hpS.le
      rw [hkR] at hc
      have hmul_nat : ∀ u v : Nat, u.mul v = u * v := fun _ _ => rfl
      have hdenR : ((Nat.mul 2 (Nat.mul (Nat.succ lo.d) (Nat.succ hi.d)) : Nat) : ℝ) =
          2 * ((lo.d : ℝ) + 1) * ((hi.d : ℝ) + 1) := by
        simp only [hmul_nat]; push_cast; ring
      rw [hdenR] at hc
      rw [hnum, qrVal_toR, qrVal_toR]
      have heq : (((hi.n : ℝ) * ((lo.d : ℝ) + 1) - (lo.n : ℝ) * ((hi.d : ℝ) + 1)) * pS) /
          (2 * ((lo.d : ℝ) + 1) * ((hi.d : ℝ) + 1)) / pS =
          ((hi.n : ℝ) / ((hi.d : ℝ) + 1) - (lo.n : ℝ) / ((lo.d : ℝ) + 1)) / 2 := by
        field_simp [hpS.ne', hd1.ne', hd2.ne']
      linarith
  have hloh : qrVal (b.lo i) ≤ qrVal (b.hi i) := (qrVal_le _ _).mp (List.all_eq_true.mp hv i (List.mem_finRange i))
  fin_cases i <;> exact hrad_def _ _ hloh

theorem mkSBox96_center_mem (b : CBox6) (i : Fin 6) :
    si96Mem (sbCenter (mkSBox96 b) i) (qrVal (qrMid (b.lo i) (b.hi i)) : ℝ) := by
  fin_cases i <;> exact si96Mem_ofQR _

theorem mkSBox96_inBox {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {x : Fin 6 → ℝ} (hx : b.mem x) :
    ∀ i : Fin 6, |x i - (qrVal (qrMid (b.lo i) (b.hi i)) : ℝ)| ≤ (sbRad (mkSBox96 b) i : ℝ) / pS := by
  intro i
  have hmid : (qrVal (qrMid (b.lo i) (b.hi i)) : ℝ) = ((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2 := by
    exact_mod_cast qrMid_val (b.lo i) (b.hi i)
  have hxi := hx i
  have habs : |x i - ((qrVal (b.lo i) : ℝ) + (qrVal (b.hi i) : ℝ)) / 2| ≤ ((qrVal (b.hi i) : ℝ) - (qrVal (b.lo i) : ℝ)) / 2 := by
    rw [abs_le]; constructor <;> linarith [hxi.1, hxi.2]
  rw [hmid]
  exact le_trans habs (mkSBox96_rad_ge hv i)

theorem shess_sym (h : SHess96) (i j : Fin 6) : h.get i j = h.get j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem toPJet_v (j : SJet96) : j.toPJet.v = (sjetVal96 j).toPQI := by
  cases j <;> rfl

theorem toPJet_eL_zero (i j : Fin 6) : (SJet96.zero).toPJet.eL i j = ⟨⟨0⟩, ⟨0⟩⟩ := by
  unfold PJet.eL SJet96.toPJet; split_ifs <;> rfl

theorem toPJet_eL_const (v : SI96) (i j : Fin 6) : (SJet96.const v).toPJet.eL i j = ⟨⟨0⟩, ⟨0⟩⟩ := by
  unfold PJet.eL SJet96.toPJet; split_ifs <;> rfl

theorem toPJet_eL_full (v : SI96) (g : SGrad96) (h : SHess96) (i j : Fin 6) :
    (SJet96.full v g h).toPJet.eL i j = (h.get i j).toPQI := by
  unfold PJet.eL SJet96.toPJet; split_ifs
  · rfl
  · exact congrArg SI96.toPQI (shess_sym h j i)

theorem toPJet_g_const (v : SI96) (i : Fin 6) :
    (SJet96.const v).toPJet.g i = ⟨⟨0⟩, ⟨0⟩⟩ := rfl

theorem pqiMem_zero0 : pqiMem ⟨⟨0⟩, ⟨0⟩⟩ 0 := by
  rw [show (⟨⟨0⟩, ⟨0⟩⟩ : OxI.PQI) = SI96.zero.toPQI from rfl]
  exact si96Mem_zero

theorem sjet_zero_pjConstB : pjConstB SJet96.zero.toPJet = true := by decide
theorem sjet_const_pjConstB (v : SI96) : pjConstB (SJet96.const v).toPJet = true := by
  unfold pjConstB SJet96.toPJet
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

def sHessRowNat (sb : SBox96) (h : SHess96) (i : Fin 6) : Nat :=
  Nat.add ((h.get i 0).mulUpNat sb.w0)
    (Nat.add ((h.get i 1).mulUpNat sb.w1)
      (Nat.add ((h.get i 2).mulUpNat sb.w2)
        (Nat.add ((h.get i 3).mulUpNat sb.w3)
          (Nat.add ((h.get i 4).mulUpNat sb.w4) ((h.get i 5).mulUpNat sb.w5)))))

theorem sPB96_row_bound (sb : SBox96) (h : SHess96)
    {c wR : Fin 6 → ℝ} (hsb : ∀ k : Fin 6, wR k ≤ (sbRad sb k : ℝ) / pS)
    {x : Fin 6 → ℝ} (hx : InBox c wR x)
    {hR : Fin 6 → Fin 6 → ℝ} (hh : ∀ i j : Fin 6, si96Mem (h.get i j) (hR i j))
    (i : Fin 6) :
    |∑ j : Fin 6, hR i j * (x j - c j)| ≤ (sHessRowNat sb h i : ℝ) / pS := by
  have hadd : ∀ u v : Nat, u.add v = u + v := fun _ _ => rfl
  have hrad : sbRad sb 0 = sb.w0 ∧ sbRad sb 1 = sb.w1 ∧ sbRad sb 2 = sb.w2 ∧
      sbRad sb 3 = sb.w3 ∧ sbRad sb 4 = sb.w4 ∧ sbRad sb 5 = sb.w5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hterm : ∀ j : Fin 6, |hR i j * (x j - c j)| ≤ ((h.get i j).mulUpNat (sbRad sb j) : ℝ) / pS := by
    intro j
    rw [mul_comm]
    exact si96MulUpNat_bound (le_trans (hx j) (hsb j)) (hh i j)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Fin.sum_univ_six]
  have hle : |hR i 0 * (x 0 - c 0)| + |hR i 1 * (x 1 - c 1)| + |hR i 2 * (x 2 - c 2)| +
      |hR i 3 * (x 3 - c 3)| + |hR i 4 * (x 4 - c 4)| + |hR i 5 * (x 5 - c 5)| ≤
      ((h.get i 0).mulUpNat (sbRad sb 0) : ℝ) / pS + ((h.get i 1).mulUpNat (sbRad sb 1) : ℝ) / pS +
      ((h.get i 2).mulUpNat (sbRad sb 2) : ℝ) / pS + ((h.get i 3).mulUpNat (sbRad sb 3) : ℝ) / pS +
      ((h.get i 4).mulUpNat (sbRad sb 4) : ℝ) / pS + ((h.get i 5).mulUpNat (sbRad sb 5) : ℝ) / pS := by
    linarith [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5]
  refine le_trans hle (le_of_eq ?_)
  unfold sHessRowNat
  rw [hrad.1, hrad.2.1, hrad.2.2.1, hrad.2.2.2.1, hrad.2.2.2.2.1, hrad.2.2.2.2.2]
  simp only [hadd]; push_cast; simp only [add_div]; ring

theorem sPB96_mem {sb : SBox96} {c wR : Fin 6 → ℝ}
    (hsb : ∀ k : Fin 6, wR k ≤ (sbRad sb k : ℝ) / pS)
    {f : (Fin 6 → ℝ) → ℝ} {J : SJet96} (hE : JetEncl96 c wR f J.toPJet)
    {x : Fin 6 → ℝ} (hx : InBox c wR x) (i : Fin 6) :
    si96Mem ((sPB96 sb J).get i) (hE.g x i) := by
  have hw0 : ∀ k, 0 ≤ wR k := fun k => le_trans (abs_nonneg _) (hx k)
  cases J with
  | zero =>
    have hg := (const_of_pjConstB hE sjet_zero_pjConstB).1 x hx i
    rw [hg]; fin_cases i <;> exact si96Mem_zero
  | const v =>
    have hg := (const_of_pjConstB hE (sjet_const_pjConstB v)).1 x hx i
    rw [hg]; fin_cases i <;> exact si96Mem_zero
  | full v g h =>
    let φ : ℝ → ℝ := fun s => hE.g (fun k => c k + s * (x k - c k)) i
    let φ' : ℝ → ℝ := fun s => ∑ j : Fin 6, hE.h (fun k => c k + s * (x k - c k)) i j * (x j - c j)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht =>
      hE.hd2 c x (fun k => by simp; exact hw0 k) hx t ht i
    have hcont : ContinuousOn φ (Set.Icc 0 1) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ_mem, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' (by norm_num : (0 : ℝ) < 1)
      hcont (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    have hφ0 : φ 0 = hE.g c i := by simp [φ]
    have hφ1 : φ 1 = hE.g x i := by simp [φ]
    rw [hφ1, hφ0, sub_zero, div_one] at hslope
    have hξ_box : InBox c wR (fun k => c k + ξ * (x k - c k)) := fun k => by
      have hk := hx k
      have h0 : 0 ≤ ξ := le_of_lt hξ_mem.1
      have h1 : ξ ≤ 1 := le_of_lt hξ_mem.2
      simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg h0]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) h1) hk
    have hh_mem : ∀ a b : Fin 6, si96Mem (h.get a b) (hE.h (fun k => c k + ξ * (x k - c k)) a b) := fun a b => by
      have hh := hE.hh _ hξ_box a b
      rw [toPJet_eL_full] at hh; exact hh
    have hbd := sPB96_row_bound sb h hsb hx hh_mem i
    change |φ' ξ| ≤ (sHessRowNat sb h i : ℝ) / pS at hbd
    rw [hslope] at hbd
    have hdiff : si96Mem (.mix (sHessRowNat sb h i) (sHessRowNat sb h i)) (hE.g x i - hE.g c i) :=
      si96Mem_iff_mix.mpr (abs_le.mp hbd)
    have hgc : si96Mem (g.get i) (hE.g c i) := hE.hgc i
    have hadd := si96Mem_add hgc hdiff
    rw [show hE.g c i + (hE.g x i - hE.g c i) = hE.g x i by ring] at hadd
    fin_cases i <;> exact hadd

theorem sInfl96_bound {sb : SBox96} {c wR : Fin 6 → ℝ}
    (hsb : ∀ k : Fin 6, wR k ≤ (sbRad sb k : ℝ) / pS)
    {f : (Fin 6 → ℝ) → ℝ} {J : SJet96} (hE : JetEncl96 c wR f J.toPJet)
    {x : Fin 6 → ℝ} (hx : InBox c wR x) :
    |f x - f c| ≤ (sInfl96 sb J : ℝ) / pS := by
  have hpS := pS96_pos_R
  have hadd : ∀ u v : Nat, u.add v = u + v := fun _ _ => rfl
  cases J with
  | zero =>
    have hf := (const_of_pjConstB hE sjet_zero_pjConstB).2 x hx
    simp [sInfl96, hf]
  | const v =>
    have hf := (const_of_pjConstB hE (sjet_const_pjConstB v)).2 x hx
    simp [sInfl96, hf]
  | full v g h =>
    obtain ⟨ξ, hξ, htay⟩ := taylor2_exact hE hx
    have hsub : f x - f c = (∑ i : Fin 6, (x i - c i) * hE.g c i) +
        (1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - c i) * (x j - c j) * hE.h ξ i j := by
      linarith
    have hlin_t : ∀ i : Fin 6, |(x i - c i) * hE.g c i| ≤ ((g.get i).mulUpNat (sbRad sb i) : ℝ) / pS := fun i =>
      si96MulUpNat_bound (le_trans (hx i) (hsb i)) (hE.hgc i)
    have hlin : |∑ i : Fin 6, (x i - c i) * hE.g c i| ≤
        (Nat.add (g.g0.mulUpNat sb.w0) (Nat.add (g.g1.mulUpNat sb.w1)
          (Nat.add (g.g2.mulUpNat sb.w2) (Nat.add (g.g3.mulUpNat sb.w3)
            (Nat.add (g.g4.mulUpNat sb.w4) (g.g5.mulUpNat sb.w5))))) : ℝ) / pS := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Fin.sum_univ_six]
      have hsum_eq : (Nat.add (g.g0.mulUpNat sb.w0) (Nat.add (g.g1.mulUpNat sb.w1)
            (Nat.add (g.g2.mulUpNat sb.w2) (Nat.add (g.g3.mulUpNat sb.w3)
              (Nat.add (g.g4.mulUpNat sb.w4) (g.g5.mulUpNat sb.w5))))) : ℝ) / pS =
          ((g.get 0).mulUpNat (sbRad sb 0) : ℝ) / pS + ((g.get 1).mulUpNat (sbRad sb 1) : ℝ) / pS +
          ((g.get 2).mulUpNat (sbRad sb 2) : ℝ) / pS + ((g.get 3).mulUpNat (sbRad sb 3) : ℝ) / pS +
          ((g.get 4).mulUpNat (sbRad sb 4) : ℝ) / pS + ((g.get 5).mulUpNat (sbRad sb 5) : ℝ) / pS := by
        have hrad : sbRad sb 0 = sb.w0 ∧ sbRad sb 1 = sb.w1 ∧ sbRad sb 2 = sb.w2 ∧
            sbRad sb 3 = sb.w3 ∧ sbRad sb 4 = sb.w4 ∧ sbRad sb 5 = sb.w5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hgg : g.get 0 = g.g0 ∧ g.get 1 = g.g1 ∧ g.get 2 = g.g2 ∧
            g.get 3 = g.g3 ∧ g.get 4 = g.g4 ∧ g.get 5 = g.g5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [hrad.1, hrad.2.1, hrad.2.2.1, hrad.2.2.2.1, hrad.2.2.2.2.1, hrad.2.2.2.2.2,
            hgg.1, hgg.2.1, hgg.2.2.1, hgg.2.2.2.1, hgg.2.2.2.2.1, hgg.2.2.2.2.2]
        simp only [hadd]; push_cast; simp only [add_div]; ring
      rw [hsum_eq]
      linarith [hlin_t 0, hlin_t 1, hlin_t 2, hlin_t 3, hlin_t 4, hlin_t 5]
    have hh_mem : ∀ a b : Fin 6, si96Mem (h.get a b) (hE.h ξ a b) := fun a b => by
      have hh := hE.hh ξ hξ a b
      rw [toPJet_eL_full] at hh; exact hh
    have hquad_i : ∀ i : Fin 6,
        |∑ j : Fin 6, (x i - c i) * (x j - c j) * hE.h ξ i j| ≤
          (ceil96 (Nat.mul (sbRad sb i) (sHessRowNat sb h i)) : ℝ) / pS := by
      intro i
      have hrew : (∑ j : Fin 6, (x i - c i) * (x j - c j) * hE.h ξ i j) =
          (x i - c i) * ∑ j : Fin 6, hE.h ξ i j * (x j - c j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, abs_mul]
      exact le_ceil96_mul (abs_nonneg _) (abs_nonneg _) (le_trans (hx i) (hsb i)) (sPB96_row_bound sb h hsb hx hh_mem i)
    let q : Nat :=
      Nat.add (ceil96 (Nat.mul sb.w0 (sHessRowNat sb h 0)))
        (Nat.add (ceil96 (Nat.mul sb.w1 (sHessRowNat sb h 1)))
          (Nat.add (ceil96 (Nat.mul sb.w2 (sHessRowNat sb h 2)))
            (Nat.add (ceil96 (Nat.mul sb.w3 (sHessRowNat sb h 3)))
              (Nat.add (ceil96 (Nat.mul sb.w4 (sHessRowNat sb h 4)))
                (ceil96 (Nat.mul sb.w5 (sHessRowNat sb h 5)))))))
    have hquad_sum : |∑ i : Fin 6, ∑ j : Fin 6, (x i - c i) * (x j - c j) * hE.h ξ i j| ≤ (q : ℝ) / pS := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Fin.sum_univ_six]
      have hsum_eq : (q : ℝ) / pS =
          (ceil96 (Nat.mul (sbRad sb 0) (sHessRowNat sb h 0)) : ℝ) / pS +
          (ceil96 (Nat.mul (sbRad sb 1) (sHessRowNat sb h 1)) : ℝ) / pS +
          (ceil96 (Nat.mul (sbRad sb 2) (sHessRowNat sb h 2)) : ℝ) / pS +
          (ceil96 (Nat.mul (sbRad sb 3) (sHessRowNat sb h 3)) : ℝ) / pS +
          (ceil96 (Nat.mul (sbRad sb 4) (sHessRowNat sb h 4)) : ℝ) / pS +
          (ceil96 (Nat.mul (sbRad sb 5) (sHessRowNat sb h 5)) : ℝ) / pS := by
        have hrad : sbRad sb 0 = sb.w0 ∧ sbRad sb 1 = sb.w1 ∧ sbRad sb 2 = sb.w2 ∧
            sbRad sb 3 = sb.w3 ∧ sbRad sb 4 = sb.w4 ∧ sbRad sb 5 = sb.w5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        dsimp only [q]
        rw [hrad.1, hrad.2.1, hrad.2.2.1, hrad.2.2.2.1, hrad.2.2.2.2.1, hrad.2.2.2.2.2]
        simp only [hadd]; push_cast; simp only [add_div]; ring
      rw [hsum_eq]
      linarith [hquad_i 0, hquad_i 1, hquad_i 2, hquad_i 3, hquad_i 4, hquad_i 5]
    have hhalf_q : (1 / 2 : ℝ) * ((q : ℝ) / pS) ≤ (Nat.shiftRight (Nat.succ q) 1 : ℝ) / pS := by
      have hq : q ≤ 2 * (Nat.shiftRight (Nat.succ q) 1) := by
        change q ≤ 2 * (q.succ >>> 1)
        rw [Nat.shiftRight_eq_div_pow]; change q ≤ 2 * ((q + 1) / 2); omega
      have hqR : (q : ℝ) ≤ 2 * (Nat.shiftRight (Nat.succ q) 1 : ℝ) := by exact_mod_cast hq
      have h2 : (1 / 2 : ℝ) * (q : ℝ) ≤ (Nat.shiftRight (Nat.succ q) 1 : ℝ) := by linarith
      rw [show (1 / 2 : ℝ) * ((q : ℝ) / pS) = ((1 / 2 : ℝ) * (q : ℝ)) / pS by ring]
      exact div_le_div_of_nonneg_right h2 hpS.le
    have hquad : |(1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - c i) * (x j - c j) * hE.h ξ i j| ≤
        (Nat.shiftRight (Nat.succ q) 1 : ℝ) / pS := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact le_trans (mul_le_mul_of_nonneg_left hquad_sum (by norm_num)) hhalf_q
    have htot : |f x - f c| ≤
        (Nat.add (g.g0.mulUpNat sb.w0) (Nat.add (g.g1.mulUpNat sb.w1)
          (Nat.add (g.g2.mulUpNat sb.w2) (Nat.add (g.g3.mulUpNat sb.w3)
            (Nat.add (g.g4.mulUpNat sb.w4) (g.g5.mulUpNat sb.w5))))) : ℝ) / pS +
        (Nat.shiftRight (Nat.succ q) 1 : ℝ) / pS := by
      rw [hsub]; exact le_trans (abs_add_le _ _) (add_le_add hlin hquad)
    refine le_trans htot (le_of_eq ?_)
    have hq_def : sInfl96 sb (.full v g h) =
        Nat.add (Nat.add (g.g0.mulUpNat sb.w0) (Nat.add (g.g1.mulUpNat sb.w1)
          (Nat.add (g.g2.mulUpNat sb.w2) (Nat.add (g.g3.mulUpNat sb.w3)
            (Nat.add (g.g4.mulUpNat sb.w4) (g.g5.mulUpNat sb.w5)))))) (Nat.shiftRight (Nat.succ q) 1) := rfl
    rw [hq_def]; simp only [hadd]; push_cast; simp only [add_div]

theorem sVB96_mem {sb : SBox96} {c wR : Fin 6 → ℝ}
    (hsb : ∀ k : Fin 6, wR k ≤ (sbRad sb k : ℝ) / pS)
    {f : (Fin 6 → ℝ) → ℝ} {J : SJet96} (hE : JetEncl96 c wR f J.toPJet)
    {x : Fin 6 → ℝ} (hx : InBox c wR x) :
    si96Mem (sVB96 sb J) (f x) := by
  have hbd := sInfl96_bound hsb hE hx
  have hval : si96Mem (sjetVal96 J) (f c) := by
    change pqiMem (sjetVal96 J).toPQI (f c); rw [← toPJet_v]; exact hE.hval
  unfold sVB96; dsimp only
  cases hr : Nat.beq (sInfl96 sb J) 0
  · dsimp only
    have hdiff : si96Mem (.mix (sInfl96 sb J) (sInfl96 sb J)) (f x - f c) :=
      si96Mem_iff_mix.mpr (abs_le.mp hbd)
    have hadd := si96Mem_add hval hdiff
    rwa [show f c + (f x - f c) = f x by ring] at hadd
  · have hr0 : sInfl96 sb J = 0 := Nat.eq_of_beq_eq_true hr
    rw [hr0] at hbd; simp only [Nat.cast_zero, zero_div] at hbd
    have hfc : f x = f c := by
      have : |f x - f c| = 0 := le_antisymm hbd (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp this)
    rw [hfc]; exact hval

theorem sSlackOk96_pos {sb : SBox96} {c wR : Fin 6 → ℝ}
    (hsb : ∀ k : Fin 6, wR k ≤ (sbRad sb k : ℝ) / pS)
    {f : (Fin 6 → ℝ) → ℝ} {J : SJet96} (hE : JetEncl96 c wR f J.toPJet)
    (hok : sSlackOk96 sb J = true) {x : Fin 6 → ℝ} (hx : InBox c wR x) :
    0 < f x := by
  have hval : si96Mem (sjetVal96 J) (f c) := by
    change pqiMem (sjetVal96 J).toPQI (f c); rw [← toPJet_v]; exact hE.hval
  have hlt := si96GtB_lt hok hval
  have hbd := (abs_le.mp (sInfl96_bound hsb hE hx)).1
  linarith

/-! ## 3. `SJet96` Operations Soundness -/

theorem zh96_get_zero (i j : Fin 6) :
    (⟨⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩,
      ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩⟩ : SHess96).get i j = .zero := by
  fin_cases i <;> fin_cases j <;> rfl

theorem sCoord96_encl {sb : SBox96} {c wR : Fin 6 → ℝ}
    (hc : ∀ i : Fin 6, si96Mem (sbCenter sb i) (c i))
    {dim : Nat} {R : SJet96} (hR : sCoord96 sb dim = some R) :
    ∃ a : Fin 6, a.val = dim ∧ Nonempty (JetEncl96 c wR (fun x => x a) R.toPJet) := by
  have h1 : si96Mem (.pos pS96 pS96) (1 : ℝ) := by
    rw [si96Mem_iff_pos, pS96_eq, div_self pS96_pos_R.ne']; exact ⟨le_rfl, le_rfl⟩
  have hzh : ∀ i j : Fin 6,
      si96Mem ((⟨⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩,
        ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩⟩ : SHess96).get i j) 0 := fun i j => by
    rw [zh96_get_zero]; exact si96Mem_zero
  have mkCoord : ∀ (a : Fin 6), a.val = dim → ∀ (v : SI96) (g : SGrad96) (h : SHess96),
      si96Mem v (c a) →
      (∀ i : Fin 6, si96Mem (g.get i) (if i = a then (1 : ℝ) else 0)) →
      (∀ i j : Fin 6, si96Mem (h.get i j) 0) →
      ∃ a' : Fin 6, a'.val = dim ∧ Nonempty (JetEncl96 c wR (fun x => x a') (SJet96.full v g h).toPJet) := by
    intro a ha v g h hv hg hh
    refine ⟨a, ha, ⟨{
      g := fun _ i => if i = a then 1 else 0
      h := fun _ _ _ => 0
      hval := by rw [toPJet_v]; exact hv
      hgc := fun i => by change si96Mem (g.get i) _; exact hg i
      hh := fun _ _ i j => by rw [toPJet_eL_full]; change si96Mem _ _; exact hh i j
      hsym := fun _ _ _ _ => rfl
      hd1 := fun p q _ _ t _ => by
        have hsum : (∑ i : Fin 6, (if i = a then (1 : ℝ) else 0) * (q i - p i)) = q a - p a := by simp
        rw [hsum]; simpa using ((hasDerivAt_id t).mul_const (q a - p a)).const_add (p a)
      hd2 := fun _ _ _ _ t _ i => by simpa using hasDerivAt_const t (if i = a then (1 : ℝ) else 0) }⟩⟩
  match hdim : dim with
  | 0 =>
    dsimp only [sCoord96] at hR; cases Option.some.inj hR
    exact mkCoord 0 rfl _ _ _ (hc 0) (fun i => by fin_cases i <;> first | exact h1 | exact si96Mem_zero) hzh
  | 1 =>
    dsimp only [sCoord96] at hR; cases Option.some.inj hR
    exact mkCoord 1 rfl _ _ _ (hc 1) (fun i => by fin_cases i <;> first | exact h1 | exact si96Mem_zero) hzh
  | 2 =>
    dsimp only [sCoord96] at hR; cases Option.some.inj hR
    exact mkCoord 2 rfl _ _ _ (hc 2) (fun i => by fin_cases i <;> first | exact h1 | exact si96Mem_zero) hzh
  | 3 =>
    dsimp only [sCoord96] at hR; cases Option.some.inj hR
    exact mkCoord 3 rfl _ _ _ (hc 3) (fun i => by fin_cases i <;> first | exact h1 | exact si96Mem_zero) hzh
  | 4 =>
    dsimp only [sCoord96] at hR; cases Option.some.inj hR
    exact mkCoord 4 rfl _ _ _ (hc 4) (fun i => by fin_cases i <;> first | exact h1 | exact si96Mem_zero) hzh
  | 5 =>
    dsimp only [sCoord96] at hR; cases Option.some.inj hR
    exact mkCoord 5 rfl _ _ _ (hc 5) (fun i => by fin_cases i <;> first | exact h1 | exact si96Mem_zero) hzh
  | _ + 6 => dsimp only [sCoord96] at hR; cases hR

noncomputable def sjetConst_encl {c wR : Fin 6 → ℝ} {I : SI96} {v : ℝ} (hv : si96Mem I v) :
    JetEncl96 c wR (fun _ => v) (SJet96.const I).toPJet :=
  jetEncl_const hv (fun _ => si96Mem_zero) (fun i j => by rw [toPJet_eL_const]; exact si96Mem_zero)

noncomputable def sjetNeg96_encl {c wR : Fin 6 → ℝ} {f : (Fin 6 → ℝ) → ℝ} {A : SJet96}
    (hA : JetEncl96 c wR f A.toPJet) :
    JetEncl96 c wR (fun x => -(f x)) (sjetNeg96 A).toPJet :=
  { g := fun x i => -(hA.g x i)
    h := fun x i j => -(hA.h x i j)
    hval := by
      cases A with
      | zero =>
        have hv : f c = 0 := pqiMem_eq_zero_of_pqiZeroB rfl hA.hval
        dsimp only [sjetNeg96]; rw [hv, neg_zero]; simpa [hv] using hA.hval
      | const v =>
        dsimp only [sjetNeg96]; change si96Mem _ _; exact si96Mem_negate hA.hval
      | full v g h =>
        dsimp only [sjetNeg96]; change si96Mem _ _; exact si96Mem_negate hA.hval
    hgc := fun i => by
      cases A with
      | zero =>
        have hg := pqiMem_eq_zero_of_pqiZeroB rfl (hA.hgc i)
        dsimp only [sjetNeg96]; rw [hg, neg_zero]; simpa [hg] using hA.hgc i
      | const v =>
        have hg := pqiMem_eq_zero_of_pqiZeroB rfl (hA.hgc i)
        dsimp only [sjetNeg96]; rw [hg, neg_zero, toPJet_g_const]; exact pqiMem_zero0
      | full v g h =>
        have h' := si96Mem_negate (hA.hgc i)
        dsimp only [sjetNeg96]; change si96Mem _ _
        fin_cases i <;> exact h'
    hh := fun x hx i j => by
      cases A with
      | zero =>
        have he0 : pqiMem ⟨⟨0⟩, ⟨0⟩⟩ (hA.h x i j) := by
          have := hA.hh x hx i j; rwa [toPJet_eL_zero] at this
        have he := pqiMem_eq_zero_of_pqiZeroB rfl he0
        dsimp only [sjetNeg96]; rw [he, neg_zero]; rw [toPJet_eL_zero]; exact he0 |> fun h => by rwa [he] at h
      | const v =>
        have he0 : pqiMem ⟨⟨0⟩, ⟨0⟩⟩ (hA.h x i j) := by
          have := hA.hh x hx i j; rwa [toPJet_eL_const] at this
        have he := pqiMem_eq_zero_of_pqiZeroB rfl he0
        dsimp only [sjetNeg96]; rw [he, neg_zero, toPJet_eL_const]; exact pqiMem_zero0
      | full v g h =>
        have he := hA.hh x hx i j
        rw [toPJet_eL_full] at he
        have h' := si96Mem_negate he
        dsimp only [sjetNeg96]; rw [toPJet_eL_full]; change si96Mem _ _
        fin_cases i <;> fin_cases j <;> exact h'
    hsym := fun x hx i j => by rw [hA.hsym x hx i j]
    hd1 := fun a b ha hb t ht => by
      have h := (hA.hd1 a b ha hb t ht).neg
      exact h.congr_deriv (by rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring)
    hd2 := fun a b ha hb t ht i => by
      have h := (hA.hd2 a b ha hb t ht i).neg
      exact h.congr_deriv (by rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring) }

noncomputable def sjetAdd96_encl {c wR : Fin 6 → ℝ} {fA fB : (Fin 6 → ℝ) → ℝ} {A B : SJet96}
    (hA : JetEncl96 c wR fA A.toPJet) (hB : JetEncl96 c wR fB B.toPJet) :
    JetEncl96 c wR (fun x => fA x + fB x) (sjetAdd96 A B).toPJet :=
  { g := fun x i => hA.g x i + hB.g x i
    h := fun x i j => hA.h x i j + hB.h x i j
    hval := by
      have ha : si96Mem (sjetVal96 A) (fA c) := by change pqiMem _ _; rw [← toPJet_v]; exact hA.hval
      have hb : si96Mem (sjetVal96 B) (fB c) := by change pqiMem _ _; rw [← toPJet_v]; exact hB.hval
      cases A with
      | zero =>
        have ha0 : fA c = 0 := pqiMem_eq_zero_of_pqiZeroB rfl ha
        rw [ha0, zero_add]
        cases B <;> (simp only [sjetAdd96, sjetVal96] at *; rw [toPJet_v]; exact hb)
      | const _ =>
        cases B with
        | zero =>
          have hb0 : fB c = 0 := pqiMem_eq_zero_of_pqiZeroB rfl hb
          rw [hb0, add_zero]
          simp only [sjetAdd96, sjetVal96] at *; rw [toPJet_v]; exact ha
        | const _ => simp only [sjetAdd96, sjetVal96] at *; rw [toPJet_v]; exact si96Mem_add ha hb
        | full _ _ _ => simp only [sjetAdd96, sjetVal96] at *; rw [toPJet_v]; exact si96Mem_add ha hb
      | full _ _ _ =>
        cases B with
        | zero =>
          have hb0 : fB c = 0 := pqiMem_eq_zero_of_pqiZeroB rfl hb
          rw [hb0, add_zero]
          simp only [sjetAdd96, sjetVal96] at *; rw [toPJet_v]; exact ha
        | const _ => simp only [sjetAdd96, sjetVal96] at *; rw [toPJet_v]; exact si96Mem_add ha hb
        | full _ _ _ => simp only [sjetAdd96, sjetVal96] at *; rw [toPJet_v]; exact si96Mem_add ha hb
    hgc := fun i => by
      cases A <;> cases B <;> simp only [sjetAdd96]
      · have ha : hA.g c i = 0 := pqiMem_eq_zero_of_pqiZeroB rfl (hA.hgc i)
        rw [ha, zero_add]; exact hB.hgc i
      · have ha : hA.g c i = 0 := pqiMem_eq_zero_of_pqiZeroB rfl (hA.hgc i)
        rw [ha, zero_add]; exact hB.hgc i
      · have ha : hA.g c i = 0 := pqiMem_eq_zero_of_pqiZeroB rfl (hA.hgc i)
        rw [ha, zero_add]; exact hB.hgc i
      · have hb : hB.g c i = 0 := pqiMem_eq_zero_of_pqiZeroB rfl (hB.hgc i)
        rw [hb, add_zero]; exact hA.hgc i
      · have ha : hA.g c i = 0 := pqiMem_eq_zero_of_pqiZeroB rfl (hA.hgc i)
        rw [ha, zero_add]; exact hB.hgc i
      · have ha : hA.g c i = 0 := pqiMem_eq_zero_of_pqiZeroB rfl (hA.hgc i)
        rw [ha, zero_add]; exact hB.hgc i
      · have hb : hB.g c i = 0 := pqiMem_eq_zero_of_pqiZeroB rfl (hB.hgc i)
        rw [hb, add_zero]; exact hA.hgc i
      · have hb : hB.g c i = 0 := pqiMem_eq_zero_of_pqiZeroB rfl (hB.hgc i)
        rw [hb, add_zero]; exact hA.hgc i
      · have h' := si96Mem_add (hA.hgc i) (hB.hgc i)
        change si96Mem _ _
        fin_cases i <;> exact h'
    hh := fun x hx i j => by
      have ha0 : ∀ (hE : JetEncl96 c wR fA SJet96.zero.toPJet), hE.h x i j = 0 := fun hE =>
        pqiMem_eq_zero_of_pqiZeroB rfl (by have := hE.hh x hx i j; rwa [toPJet_eL_zero] at this)
      have hac : ∀ (v : SI96) (hE : JetEncl96 c wR fA (SJet96.const v).toPJet), hE.h x i j = 0 := fun v hE =>
        pqiMem_eq_zero_of_pqiZeroB rfl (by have := hE.hh x hx i j; rwa [toPJet_eL_const] at this)
      have hb0 : ∀ (hE : JetEncl96 c wR fB SJet96.zero.toPJet), hE.h x i j = 0 := fun hE =>
        pqiMem_eq_zero_of_pqiZeroB rfl (by have := hE.hh x hx i j; rwa [toPJet_eL_zero] at this)
      have hbc : ∀ (v : SI96) (hE : JetEncl96 c wR fB (SJet96.const v).toPJet), hE.h x i j = 0 := fun v hE =>
        pqiMem_eq_zero_of_pqiZeroB rfl (by have := hE.hh x hx i j; rwa [toPJet_eL_const] at this)
      cases A <;> cases B <;> simp only [sjetAdd96]
      · rw [ha0 hA, zero_add]; exact hB.hh x hx i j
      · rw [ha0 hA, zero_add]; exact hB.hh x hx i j
      · rw [ha0 hA, zero_add]; exact hB.hh x hx i j
      · rw [hb0 hB, add_zero]; exact hA.hh x hx i j
      · rw [hac _ hA, zero_add]; exact hB.hh x hx i j
      · rw [hac _ hA, zero_add]; exact hB.hh x hx i j
      · rw [hb0 hB, add_zero]; exact hA.hh x hx i j
      · rw [hbc _ hB, add_zero]; exact hA.hh x hx i j
      · have hae := hA.hh x hx i j; have hbe := hB.hh x hx i j
        rw [toPJet_eL_full] at hae hbe
        have h' := si96Mem_add hae hbe
        rw [toPJet_eL_full]; change si96Mem _ _
        fin_cases i <;> fin_cases j <;> exact h'
    hsym := fun x hx i j => by rw [hA.hsym x hx i j, hB.hsym x hx i j]
    hd1 := fun a b ha hb t ht => by
      have h := (hA.hd1 a b ha hb t ht).add (hB.hd1 a b ha hb t ht)
      exact h.congr_deriv (by simp only [← Finset.sum_add_distrib, add_mul])
    hd2 := fun a b ha hb t ht i => by
      have h := (hA.hd2 a b ha hb t ht i).add (hB.hd2 a b ha hb t ht i)
      exact h.congr_deriv (by simp only [← Finset.sum_add_distrib, add_mul]) }

noncomputable def sjetSub96_encl {c wR : Fin 6 → ℝ} {fA fB : (Fin 6 → ℝ) → ℝ} {A B : SJet96}
    (hA : JetEncl96 c wR fA A.toPJet) (hB : JetEncl96 c wR fB B.toPJet) :
    JetEncl96 c wR (fun x => fA x - fB x) (sjetSub96 A B).toPJet := by
  have h := sjetAdd96_encl hA (sjetNeg96_encl hB)
  unfold sjetSub96; simpa only [sub_eq_add_neg] using h

noncomputable def sMulK96_encl {c wR : Fin 6 → ℝ} {fA fB : (Fin 6 → ℝ) → ℝ}
    {A : SJet96} {cv : SI96}
    (hA : JetEncl96 c wR fA A.toPJet) (hB : JetEncl96 c wR fB (SJet96.const cv).toPJet) :
    JetEncl96 c wR (fun x => fA x * fB x) (sMulK96 A cv).toPJet :=
  { g := fun x i => fB c * hA.g x i
    h := fun x i j => fB c * hA.h x i j
    hval := by
      let hcv : si96Mem cv (fB c) := hB.hval
      cases A with
      | zero =>
        have ha0 : fA c = 0 := pqiMem_eq_zero_of_pqiZeroB rfl hA.hval
        rw [ha0, zero_mul]; dsimp only [sMulK96]; simpa [ha0] using hA.hval
      | const v => dsimp only [sMulK96]; rw [toPJet_v]; change si96Mem _ _; exact si96Mem_mul hA.hval hcv
      | full v g h => dsimp only [sMulK96]; rw [toPJet_v]; change si96Mem _ _; exact si96Mem_mul hA.hval hcv
    hgc := fun i => by
      let hcv : si96Mem cv (fB c) := hB.hval
      cases A with
      | zero =>
        have hg0 := pqiMem_eq_zero_of_pqiZeroB rfl (hA.hgc i)
        rw [hg0, mul_zero]; dsimp only [sMulK96]; simpa [hg0] using hA.hgc i
      | const v =>
        have hg0 := pqiMem_eq_zero_of_pqiZeroB rfl (hA.hgc i)
        rw [hg0, mul_zero]; dsimp only [sMulK96]; rw [toPJet_g_const]; exact pqiMem_zero0
      | full v g h =>
        have h' := si96Mem_mul hcv (hA.hgc i)
        dsimp only [sMulK96]; change si96Mem _ _
        fin_cases i <;> exact h'
    hh := fun x hx i j => by
      let hcv : si96Mem cv (fB c) := hB.hval
      cases A with
      | zero =>
        have he0 := pqiMem_eq_zero_of_pqiZeroB rfl (by have := hA.hh x hx i j; rwa [toPJet_eL_zero] at this)
        rw [he0, mul_zero]; dsimp only [sMulK96]; simpa [he0] using hA.hh x hx i j
      | const v =>
        have he0 := pqiMem_eq_zero_of_pqiZeroB rfl (by have := hA.hh x hx i j; rwa [toPJet_eL_const] at this)
        rw [he0, mul_zero]; dsimp only [sMulK96]; rw [toPJet_eL_const]; exact pqiMem_zero0
      | full v g h =>
        have hae := hA.hh x hx i j; rw [toPJet_eL_full] at hae
        dsimp only [sMulK96]; rw [toPJet_eL_full]; change si96Mem _ _
        have h' := si96Mem_mul hcv hae
        fin_cases i <;> fin_cases j <;> exact h'
    hsym := fun x hx i j => by rw [hA.hsym x hx i j]
    hd1 := fun a b ha hb t ht => by
      have hconst := const_of_pjConstB hB (sjet_const_pjConstB cv)
      have hseg := inBox_seg2 ha hb ht
      have h := (hA.hd1 a b ha hb t ht).mul (hB.hd1 a b ha hb t ht)
      refine h.congr_deriv ?_
      have hzB : (∑ i : Fin 6, hB.g (fun k => a k + t * (b k - a k)) i * (b i - a i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hconst.1 _ hseg i, zero_mul]
      rw [hzB, mul_zero, add_zero, hconst.2 _ hseg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    hd2 := fun a b ha hb t ht i => by
      have h := (hA.hd2 a b ha hb t ht i).const_mul (fB c)
      exact h.congr_deriv (by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring) }

theorem sMulHess96_get (va vb : SI96) (pa pb : SGrad96) (ah bh : SHess96)
    (i j : Fin 6) :
    let term (eA eB gAi gAj gBi gBj : SI96) : SI96 :=
      SI96.add (SI96.add (va.mul eB) (gBi.mul gAj)) (SI96.add (vb.mul eA) (gAi.mul gBj))
    let a := ah.r012; let b := ah.r345
    let c := bh.r012; let d := bh.r345
    let r012 : SRow012 :=
      ⟨term a.h00 c.h00 pa.g0 pa.g0 pb.g0 pb.g0, term a.h01 c.h01 pa.g0 pa.g1 pb.g0 pb.g1,
       term a.h02 c.h02 pa.g0 pa.g2 pb.g0 pb.g2, term a.h03 c.h03 pa.g0 pa.g3 pb.g0 pb.g3,
       term a.h04 c.h04 pa.g0 pa.g4 pb.g0 pb.g4, term a.h05 c.h05 pa.g0 pa.g5 pb.g0 pb.g5,
       term a.h11 c.h11 pa.g1 pa.g1 pb.g1 pb.g1, term a.h12 c.h12 pa.g1 pa.g2 pb.g1 pb.g2,
       term a.h13 c.h13 pa.g1 pa.g3 pb.g1 pb.g3, term a.h14 c.h14 pa.g1 pa.g4 pb.g1 pb.g4,
       term a.h15 c.h15 pa.g1 pa.g5 pb.g1 pb.g5, term a.h22 c.h22 pa.g2 pa.g2 pb.g2 pb.g2,
       term a.h23 c.h23 pa.g2 pa.g3 pb.g2 pb.g3, term a.h24 c.h24 pa.g2 pa.g4 pb.g2 pb.g4,
       term a.h25 c.h25 pa.g2 pa.g5 pb.g2 pb.g5⟩
    let r345 : SRow345 :=
      ⟨term b.h33 d.h33 pa.g3 pa.g3 pb.g3 pb.g3, term b.h34 d.h34 pa.g3 pa.g4 pb.g3 pb.g4,
       term b.h35 d.h35 pa.g3 pa.g5 pb.g3 pb.g5, term b.h44 d.h44 pa.g4 pa.g4 pb.g4 pb.g4,
       term b.h45 d.h45 pa.g4 pa.g5 pb.g4 pb.g5, term b.h55 d.h55 pa.g5 pa.g5 pb.g5 pb.g5⟩
    (⟨r012, r345⟩ : SHess96).get i j =
      if i.val ≤ j.val then term (ah.get i j) (bh.get i j) (pa.get i) (pa.get j) (pb.get i) (pb.get j)
      else term (ah.get j i) (bh.get j i) (pa.get j) (pa.get i) (pb.get j) (pb.get i) := by
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def sMulJet96_encl {sb : SBox96} {c wR : Fin 6 → ℝ}
    (hsb : ∀ k : Fin 6, wR k ≤ (sbRad sb k : ℝ) / pS)
    {fA fB : (Fin 6 → ℝ) → ℝ} {A B : SJet96}
    (hA : JetEncl96 c wR fA A.toPJet) (hB : JetEncl96 c wR fB B.toPJet) :
    JetEncl96 c wR (fun x => fA x * fB x) (sMulJet96 sb A B).toPJet := by
  have zero_left : ∀ {f0 : (Fin 6 → ℝ) → ℝ}, JetEncl96 c wR f0 SJet96.zero.toPJet →
      JetEncl96 c wR (fun x => f0 x * fB x) SJet96.zero.toPJet := fun {f0} h0 => by
    have hc0 := const_of_pjConstB h0 sjet_zero_pjConstB
    have hfv : f0 c = 0 := pqiMem_eq_zero_of_pqiZeroB rfl h0.hval
    have hfz : ∀ x, InBox c wR x → f0 x = 0 := fun x hx => by rw [hc0.2 x hx, hfv]
    refine
      { g := fun x i => f0 x * hB.g x i + fB x * h0.g x i
        h := fun x i j => f0 x * hB.h x i j + hB.g x i * h0.g x j + (fB x * h0.h x i j + h0.g x i * hB.g x j)
        hval := by rw [hfv, zero_mul]; simpa [hfv] using h0.hval
        hgc := fun i => by
          have hg0 := pqiMem_eq_zero_of_pqiZeroB rfl (h0.hgc i)
          rw [hfv, hg0, zero_mul, mul_zero, add_zero]; exact si96Mem_zero
        hh := fun x hx i j => by
          have hfx0 := hfz x hx
          have hg0i := hc0.1 x hx i
          have hg0j := hc0.1 x hx j
          have he0 := pqiMem_eq_zero_of_pqiZeroB rfl (by have := h0.hh x hx i j; rwa [toPJet_eL_zero] at this)
          rw [hfx0, hg0i, hg0j, he0]
          simp only [zero_mul, mul_zero, add_zero]
          rw [toPJet_eL_zero]; exact pqiMem_zero0
        hsym := fun x hx i j => by rw [h0.hsym x hx i j, hB.hsym x hx i j]; ring
        hd1 := fun a b ha hb t ht => by
          have h := (h0.hd1 a b ha hb t ht).mul (hB.hd1 a b ha hb t ht)
          refine h.congr_deriv ?_
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        hd2 := fun a b ha hb t ht i => by
          have h1 := (h0.hd1 a b ha hb t ht).mul (hB.hd2 a b ha hb t ht i)
          have h2 := (hB.hd1 a b ha hb t ht).mul (h0.hd2 a b ha hb t ht i)
          refine (h1.add h2).congr_deriv ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring }
  have zero_right : ∀ {f0 : (Fin 6 → ℝ) → ℝ}, JetEncl96 c wR f0 SJet96.zero.toPJet →
      JetEncl96 c wR (fun x => fA x * f0 x) SJet96.zero.toPJet := fun {f0} h0 => by
    have hc0 := const_of_pjConstB h0 sjet_zero_pjConstB
    have hfv : f0 c = 0 := pqiMem_eq_zero_of_pqiZeroB rfl h0.hval
    have hfz : ∀ x, InBox c wR x → f0 x = 0 := fun x hx => by rw [hc0.2 x hx, hfv]
    refine
      { g := fun x i => fA x * h0.g x i + f0 x * hA.g x i
        h := fun x i j => fA x * h0.h x i j + h0.g x i * hA.g x j + (f0 x * hA.h x i j + hA.g x i * h0.g x j)
        hval := by rw [hfv, mul_zero]; simpa [hfv] using h0.hval
        hgc := fun i => by
          have hg0 := pqiMem_eq_zero_of_pqiZeroB rfl (h0.hgc i)
          rw [hfv, hg0, mul_zero, zero_mul, add_zero]; exact si96Mem_zero
        hh := fun x hx i j => by
          have hfx0 := hfz x hx
          have hg0i := hc0.1 x hx i
          have hg0j := hc0.1 x hx j
          have he0 := pqiMem_eq_zero_of_pqiZeroB rfl (by have := h0.hh x hx i j; rwa [toPJet_eL_zero] at this)
          rw [hfx0, hg0i, hg0j, he0]
          simp only [zero_mul, mul_zero, add_zero]
          rw [toPJet_eL_zero]; exact pqiMem_zero0
        hsym := fun x hx i j => by rw [hA.hsym x hx i j, h0.hsym x hx i j]; ring
        hd1 := fun a b ha hb t ht => by
          have h := (hA.hd1 a b ha hb t ht).mul (h0.hd1 a b ha hb t ht)
          refine h.congr_deriv ?_
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        hd2 := fun a b ha hb t ht i => by
          have h1 := (hA.hd1 a b ha hb t ht).mul (h0.hd2 a b ha hb t ht i)
          have h2 := (h0.hd1 a b ha hb t ht).mul (hA.hd2 a b ha hb t ht i)
          refine (h1.add h2).congr_deriv ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring }
  cases A with
  | zero => exact zero_left hA
  | const cv =>
    cases B with
    | zero => exact zero_right hB
    | const bw =>
      let h' := sMulK96_encl hB hA
      exact
        { g := h'.g
          h := h'.h
          hval := si96Mem_mul hA.hval hB.hval
          hgc := h'.hgc
          hh := h'.hh
          hsym := h'.hsym
          hd1 := fun a b ha hb t ht => by
            have hd := (hA.hd1 a b ha hb t ht).mul (hB.hd1 a b ha hb t ht)
            have hconstA := const_of_pjConstB hA (sjet_const_pjConstB cv)
            have hconstB := const_of_pjConstB hB (sjet_const_pjConstB bw)
            have hzA : (∑ i : Fin 6, hA.g (fun k => a k + t * (b k - a k)) i * (b i - a i)) = 0 :=
              Finset.sum_eq_zero fun i _ => by rw [hconstA.1 _ (inBox_seg2 ha hb ht) i, zero_mul]
            have hzB : (∑ i : Fin 6, hB.g (fun k => a k + t * (b k - a k)) i * (b i - a i)) = 0 :=
              Finset.sum_eq_zero fun i _ => by rw [hconstB.1 _ (inBox_seg2 ha hb ht) i, zero_mul]
            refine hd.congr_deriv ?_
            rw [hzA, hzB, zero_mul, mul_zero, add_zero]
            have hg' : ∀ x i, h'.g x i = fA c * hB.g x i := fun _ _ => rfl
            exact (Finset.sum_eq_zero fun i _ => by rw [hg', hconstB.1 _ (inBox_seg2 ha hb ht) i, mul_zero, zero_mul]).symm
          hd2 := h'.hd2 }
    | full bv bg bh =>
      let h' := sMulK96_encl hB hA
      exact
        { g := h'.g
          h := h'.h
          hval := by
            have hv' : si96Mem (bv.mul cv) (fA c * fB c) := by
              rw [mul_comm]; exact si96Mem_mul hB.hval hA.hval
            dsimp only [sMulJet96, sMulK96]; rw [toPJet_v]; exact hv'
          hgc := h'.hgc
          hh := h'.hh
          hsym := h'.hsym
          hd1 := fun a b ha hb t ht => by
            have hseg := inBox_seg2 ha hb ht
            have hconstA := const_of_pjConstB hA (sjet_const_pjConstB cv)
            have hd := (hA.hd1 a b ha hb t ht).mul (hB.hd1 a b ha hb t ht)
            have hzA : (∑ i : Fin 6, hA.g (fun k => a k + t * (b k - a k)) i * (b i - a i)) = 0 :=
              Finset.sum_eq_zero fun i _ => by rw [hconstA.1 _ hseg i, zero_mul]
            refine hd.congr_deriv ?_
            rw [hzA, zero_mul, zero_add, hconstA.2 _ hseg, Finset.mul_sum]
            have hg' : ∀ x i, h'.g x i = fA c * hB.g x i := fun _ _ => rfl
            refine Finset.sum_congr rfl fun i _ => by rw [hg']; ring
          hd2 := h'.hd2 }
  | full av ag ah =>
    cases B with
    | zero => exact zero_right hB
    | const cv => exact sMulK96_encl hA hB
    | full bv bg bh =>
      refine
        { g := fun x i => fA x * hB.g x i + fB x * hA.g x i
          h := fun x i j => fA x * hB.h x i j + hB.g x i * hA.g x j + (fB x * hA.h x i j + hA.g x i * hB.g x j)
          hval := si96Mem_mul hA.hval hB.hval
          hgc := fun i => by
            have h1 := si96Mem_mul hA.hval (hB.hgc i)
            have h2 := si96Mem_mul hB.hval (hA.hgc i)
            have h' := si96Mem_add h1 h2
            fin_cases i <;> exact h'
          hh := fun x hx i j => by
            have hVA := sVB96_mem hsb hA hx
            have hVB := sVB96_mem hsb hB hx
            have hPAi := sPB96_mem hsb hA hx i
            have hPAj := sPB96_mem hsb hA hx j
            have hPBi := sPB96_mem hsb hB hx i
            have hPBj := sPB96_mem hsb hB hx j
            have hAe := hA.hh x hx i j; rw [toPJet_eL_full] at hAe
            have hBe := hB.hh x hx i j; rw [toPJet_eL_full] at hBe
            have hterm : ∀ u v : Fin 6,
                si96Mem (SI96.add (SI96.add ((sVB96 sb (.full av ag ah)).mul (bh.get u v))
                    (((sPB96 sb (.full bv bg bh)).get u).mul ((sPB96 sb (.full av ag ah)).get v)))
                  (SI96.add ((sVB96 sb (.full bv bg bh)).mul (ah.get u v))
                    (((sPB96 sb (.full av ag ah)).get u).mul ((sPB96 sb (.full bv bg bh)).get v))))
                  (fA x * hB.h x u v + hB.g x u * hA.g x v + (fB x * hA.h x u v + hA.g x u * hB.g x v)) := fun u v => by
              have hAu := hA.hh x hx u v; rw [toPJet_eL_full] at hAu
              have hBu := hB.hh x hx u v; rw [toPJet_eL_full] at hBu
              exact si96Mem_add
                (si96Mem_add (si96Mem_mul hVA hBu) (si96Mem_mul (sPB96_mem hsb hB hx u) (sPB96_mem hsb hA hx v)))
                (si96Mem_add (si96Mem_mul hVB hAu) (si96Mem_mul (sPB96_mem hsb hA hx u) (sPB96_mem hsb hB hx v)))
            have hsym_eq : fA x * hB.h x i j + hB.g x i * hA.g x j + (fB x * hA.h x i j + hA.g x i * hB.g x j) =
                fA x * hB.h x j i + hB.g x j * hA.g x i + (fB x * hA.h x j i + hA.g x j * hB.g x i) := by
              rw [hA.hsym x hx i j, hB.hsym x hx i j]; ring
            dsimp only [sMulJet96]; rw [toPJet_eL_full, sMulHess96_get]
            split_ifs
            · exact hterm i j
            · rw [hsym_eq]; exact hterm j i
          hsym := fun x hx i j => by rw [hA.hsym x hx i j, hB.hsym x hx i j]; ring
          hd1 := fun a b ha hb t ht => by
            have h := (hA.hd1 a b ha hb t ht).mul (hB.hd1 a b ha hb t ht)
            refine h.congr_deriv ?_
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          hd2 := fun a b ha hb t ht i => by
            have h1 := (hA.hd1 a b ha hb t ht).mul (hB.hd2 a b ha hb t ht i)
            have h2 := (hB.hd1 a b ha hb t ht).mul (hA.hd2 a b ha hb t ht i)
            refine (h1.add h2).congr_deriv ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
                ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring }

theorem sUnaryHess96_get (fpb fppb : SI96) (pa : SGrad96) (h : SHess96)
    (i j : Fin 6) :
    let term (eA gAi gAj : SI96) : SI96 :=
      SI96.add (SI96.mul (SI96.mul fppb gAj) gAi) (SI96.mul fpb eA)
    let a := h.r012; let b := h.r345
    let r012 : SRow012 :=
      ⟨term a.h00 pa.g0 pa.g0, term a.h01 pa.g0 pa.g1, term a.h02 pa.g0 pa.g2,
       term a.h03 pa.g0 pa.g3, term a.h04 pa.g0 pa.g4, term a.h05 pa.g0 pa.g5,
       term a.h11 pa.g1 pa.g1, term a.h12 pa.g1 pa.g2, term a.h13 pa.g1 pa.g3,
       term a.h14 pa.g1 pa.g4, term a.h15 pa.g1 pa.g5,
       term a.h22 pa.g2 pa.g2, term a.h23 pa.g2 pa.g3, term a.h24 pa.g2 pa.g4,
       term a.h25 pa.g2 pa.g5⟩
    let r345 : SRow345 :=
      ⟨term b.h33 pa.g3 pa.g3, term b.h34 pa.g3 pa.g4, term b.h35 pa.g3 pa.g5,
       term b.h44 pa.g4 pa.g4, term b.h45 pa.g4 pa.g5,
       term b.h55 pa.g5 pa.g5⟩
    (⟨r012, r345⟩ : SHess96).get i j =
      if i.val ≤ j.val then term (h.get i j) (pa.get i) (pa.get j)
      else term (h.get j i) (pa.get j) (pa.get i) := by
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def sUnaryJet96_encl {sb : SBox96} {c wR : Fin 6 → ℝ}
    (hsb : ∀ k : Fin 6, wR k ≤ (sbRad sb k : ℝ) / pS)
    {f : (Fin 6 → ℝ) → ℝ} {A : SJet96} (hA : JetEncl96 c wR f A.toPJet)
    (ψ ψ' ψ'' : ℝ → ℝ) (fv fpv fpb fppb : SI96)
    (hdψ : ∀ x, InBox c wR x → HasDerivAt ψ (ψ' (f x)) (f x))
    (hdψ' : ∀ x, InBox c wR x → HasDerivAt ψ' (ψ'' (f x)) (f x))
    (hfv : si96Mem fv (ψ (f c))) (hfpv : si96Mem fpv (ψ' (f c)))
    (hfpb : ∀ x, InBox c wR x → si96Mem fpb (ψ' (f x)))
    (hfppb : ∀ x, InBox c wR x → si96Mem fppb (ψ'' (f x))) :
    JetEncl96 c wR (fun x => ψ (f x)) (sUnaryJet96 sb A fv fpv fpb fppb).toPJet := by
  refine jetEncl_comp_unary hA ψ ψ' ψ'' hdψ hdψ' ?_ ?_ ?_
  · cases A <;> exact hfv
  · intro i
    cases A with
    | zero =>
      have hg0 := pqiMem_eq_zero_of_pqiZeroB rfl (hA.hgc i)
      rw [hg0, mul_zero]; exact si96Mem_zero
    | const v =>
      have hg0 := pqiMem_eq_zero_of_pqiZeroB rfl (hA.hgc i)
      rw [hg0, mul_zero]; exact si96Mem_zero
    | full v g h =>
      have h' := si96Mem_mul hfpv (hA.hgc i)
      change si96Mem _ _
      fin_cases i <;> exact h'
  · intro x hx i j
    cases A with
    | zero =>
      have hc0 := const_of_pjConstB hA sjet_zero_pjConstB
      have he0' : pqiMem ⟨⟨0⟩, ⟨0⟩⟩ (hA.h x i j) := by
        have := hA.hh x hx i j; rwa [toPJet_eL_zero] at this
      have he0 := pqiMem_eq_zero_of_pqiZeroB rfl he0'
      rw [hc0.1 x hx i, hc0.1 x hx j, he0, mul_zero, mul_zero, add_zero]
      dsimp only [sUnaryJet96]; rw [toPJet_eL_const]; exact pqiMem_zero0
    | const v =>
      have hcc := const_of_pjConstB hA (sjet_const_pjConstB v)
      have he0' : pqiMem ⟨⟨0⟩, ⟨0⟩⟩ (hA.h x i j) := by
        have := hA.hh x hx i j; rwa [toPJet_eL_const] at this
      have he0 := pqiMem_eq_zero_of_pqiZeroB rfl he0'
      rw [hcc.1 x hx i, hcc.1 x hx j, he0, mul_zero, mul_zero, add_zero]
      dsimp only [sUnaryJet96]; rw [toPJet_eL_const]; exact pqiMem_zero0
    | full v g h =>
      have hterm : ∀ u v' : Fin 6,
          si96Mem (SI96.add (SI96.mul (SI96.mul fppb ((sPB96 sb (.full v g h)).get v'))
              ((sPB96 sb (.full v g h)).get u)) (SI96.mul fpb (h.get u v')))
            (ψ'' (f x) * hA.g x v' * hA.g x u + ψ' (f x) * hA.h x u v') := fun u v' => by
        have hAu := hA.hh x hx u v'; rw [toPJet_eL_full] at hAu
        have h1 := si96Mem_mul (si96Mem_mul (hfppb x hx) (sPB96_mem hsb hA hx v')) (sPB96_mem hsb hA hx u)
        have h2 := si96Mem_mul (hfpb x hx) hAu
        exact si96Mem_add h1 h2
      have hsym_eq : ψ'' (f x) * hA.g x j * hA.g x i + ψ' (f x) * hA.h x i j =
          ψ'' (f x) * hA.g x i * hA.g x j + ψ' (f x) * hA.h x j i := by
        rw [hA.hsym x hx i j]; ring
      dsimp only [sUnaryJet96]; rw [toPJet_eL_full]; change si96Mem _ _; rw [sUnaryHess96_get]
      split_ifs
      · exact hterm i j
      · rw [hsym_eq]; exact hterm j i

noncomputable def sInvJet96_encl {sb : SBox96} {c wR : Fin 6 → ℝ}
    (hsb : ∀ k : Fin 6, wR k ≤ (sbRad sb k : ℝ) / pS)
    {f : (Fin 6 → ℝ) → ℝ} {A R : SJet96}
    (hA : JetEncl96 c wR f A.toPJet) (hR : sInvJet96 sb A = some R) :
    JetEncl96 c wR (fun x => (f x)⁻¹) R.toPJet := by
  unfold sInvJet96 at hR
  cases h1 : SI96.inv (sjetVal96 A) with
  | none => simp [h1] at hR
  | some invC =>
    rw [h1] at hR; dsimp only at hR
    cases h2 : SI96.inv (sVB96 sb A) with
    | none => simp [h2] at hR
    | some invB =>
      rw [h2] at hR; injection hR with hReq; subst hReq
      have hc_val : si96Mem (sjetVal96 A) (f c) := by
        change pqiMem (sjetVal96 A).toPQI (f c); rw [← toPJet_v]; exact hA.hval
      have hfc := si96Mem_inv h1 hc_val
      have hfc1 : si96Mem (invC.mul invC).negate (-((f c) ^ 2)⁻¹) := by
        rw [show -((f c) ^ 2)⁻¹ = -((f c)⁻¹ * (f c)⁻¹) by ring]
        exact si96Mem_negate (si96Mem_mul hfc.2 hfc.2)
      refine sUnaryJet96_encl hsb hA (fun y => y⁻¹) (fun y => -(y ^ 2)⁻¹) (fun y => 2 * (y ^ 3)⁻¹)
        invC (invC.mul invC).negate (invB.mul invB).negate (((invB.mul invB).mul invB).mulPosNat 2)
        ?_ ?_ hfc.2 hfc1 ?_ ?_
      · intro x hx
        exact hasDerivAt_inv (si96Mem_inv h2 (sVB96_mem hsb hA hx)).1
      · intro x hx
        have hne := (si96Mem_inv h2 (sVB96_mem hsb hA hx)).1
        have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * f x) (f x) := by
          simpa [pow_one] using hasDerivAt_pow 2 (f x)
        exact (hp.inv (pow_ne_zero 2 hne)).neg.congr_deriv (by field_simp [hne])
      · intro x hx
        have hfx := (si96Mem_inv h2 (sVB96_mem hsb hA hx)).2
        rw [show -((f x) ^ 2)⁻¹ = -((f x)⁻¹ * (f x)⁻¹) by ring]
        exact si96Mem_negate (si96Mem_mul hfx hfx)
      · intro x hx
        have hfx := (si96Mem_inv h2 (sVB96_mem hsb hA hx)).2
        rw [show 2 * ((f x) ^ 3)⁻¹ = (2 : Nat) * (((f x)⁻¹ * (f x)⁻¹) * (f x)⁻¹) by push_cast; ring]
        exact si96Mem_mulPosNat 2 (si96Mem_mul (si96Mem_mul hfx hfx) hfx)

/-! ## 4. `Tree8` & `StackK96` Cache Soundness -/

def Tree8WF {α : Type} : Nat → Tree8 α → Prop
  | 0, t => t = .empty ∨ ∃ v, t = .leaf v
  | d + 1, t => t = .empty ∨ ∃ c0 c1 c2 c3 c4 c5 c6 c7,
      t = .node c0 c1 c2 c3 c4 c5 c6 c7 ∧
      Tree8WF d c0 ∧ Tree8WF d c1 ∧ Tree8WF d c2 ∧ Tree8WF d c3 ∧
      Tree8WF d c4 ∧ Tree8WF d c5 ∧ Tree8WF d c6 ∧ Tree8WF d c7

private theorem and7_lt (n : Nat) : n &&& 7 < 8 := by
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt n (by decide)

private theorem and7_eq_mod (n : Nat) : n &&& 7 = n % 8 := by
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem sr_add3 (n s : Nat) : n >>> (s + 3) = (n >>> s) / 8 := by
  rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow]

private theorem sr_lt_div8 {n s d : Nat} (h : n >>> s < 2 ^ (3 * (d + 1))) :
    n >>> (s + 3) < 2 ^ (3 * d) := by
  rw [sr_add3]
  have hpow : 2 ^ (3 * (d + 1)) = 8 * 2 ^ (3 * d) := by rw [Nat.mul_add, Nat.pow_add]; ring
  rw [hpow] at h
  exact Nat.div_lt_of_lt_mul h

private def get8 {α : Type} (c0 c1 c2 c3 c4 c5 c6 c7 : α) (k : Nat) : α :=
  match k with
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7

private def set8 {α : Type} (c0 c1 c2 c3 c4 c5 c6 c7 : α) (k : Nat) (v : α) :
    α × α × α × α × α × α × α × α :=
  match k with
  | 0 => (v, c1, c2, c3, c4, c5, c6, c7)
  | 1 => (c0, v, c2, c3, c4, c5, c6, c7)
  | 2 => (c0, c1, v, c3, c4, c5, c6, c7)
  | 3 => (c0, c1, c2, v, c4, c5, c6, c7)
  | 4 => (c0, c1, c2, c3, v, c5, c6, c7)
  | 5 => (c0, c1, c2, c3, c4, v, c6, c7)
  | 6 => (c0, c1, c2, c3, c4, c5, v, c7)
  | _ => (c0, c1, c2, c3, c4, c5, c6, v)

private theorem get8_set8_eq {α : Type} (c0 c1 c2 c3 c4 c5 c6 c7 : α) {k : Nat} (hk : k < 8) (v : α) :
    let p := set8 c0 c1 c2 c3 c4 c5 c6 c7 k v
    get8 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 k = v := by
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega

private theorem get8_set8_ne {α : Type} (c0 c1 c2 c3 c4 c5 c6 c7 : α) {k m : Nat}
    (hk : k < 8) (hm : m < 8) (hne : k ≠ m) (v : α) :
    let p := set8 c0 c1 c2 c3 c4 c5 c6 c7 k v
    get8 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 m =
      get8 c0 c1 c2 c3 c4 c5 c6 c7 m := by
  match k, m with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 | 7, 7 => exact absurd rfl hne
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6 | 3, 7
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 7
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 | 5, 7
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 7
  | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 => rfl
  | _ + 8, _ => omega
  | _, _ + 8 => omega

theorem Tree8WF_set {α : Type} (t : Tree8 α) (d shift i : Nat) (v : α) (hwf : Tree8WF d t) :
    Tree8WF d (t.set i d shift v) := by
  induction d generalizing t shift with
  | zero => exact Or.inr ⟨v, rfl⟩
  | succ d ih =>
    rcases hwf with rfl | ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl, h0, h1, h2, h3, h4, h5, h6, h7⟩
    · have he : Tree8WF d (.empty : Tree8 α) := by cases d <;> exact Or.inl rfl
      unfold Tree8.set; dsimp only
      rcases (i >>> shift) &&& 7 with _ | _ | _ | _ | _ | _ | _ | k
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, ih _ _ he, he, he, he, he, he, he, he⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, he, ih _ _ he, he, he, he, he, he, he⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, he, he, ih _ _ he, he, he, he, he, he⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, he, he, he, ih _ _ he, he, he, he, he⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, he, he, he, he, ih _ _ he, he, he, he⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, he, he, he, he, he, ih _ _ he, he, he⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, he, he, he, he, he, he, ih _ _ he, he⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, he, he, he, he, he, he, he, ih _ _ he⟩
    · unfold Tree8.set; dsimp only
      rcases (i >>> shift) &&& 7 with _ | _ | _ | _ | _ | _ | _ | k
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, ih _ _ h0, h1, h2, h3, h4, h5, h6, h7⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, h0, ih _ _ h1, h2, h3, h4, h5, h6, h7⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, h0, h1, ih _ _ h2, h3, h4, h5, h6, h7⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, h0, h1, h2, ih _ _ h3, h4, h5, h6, h7⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, h0, h1, h2, h3, ih _ _ h4, h5, h6, h7⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, h0, h1, h2, h3, h4, ih _ _ h5, h6, h7⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, h0, h1, h2, h3, h4, h5, ih _ _ h6, h7⟩
      · exact Or.inr ⟨_, _, _, _, _, _, _, _, rfl, h0, h1, h2, h3, h4, h5, h6, ih _ _ h7⟩

private theorem tree8_node_get {α : Type} (c0 c1 c2 c3 c4 c5 c6 c7 : Tree8 α) (j shift : Nat) :
    (Tree8.node c0 c1 c2 c3 c4 c5 c6 c7).get j shift =
      (get8 c0 c1 c2 c3 c4 c5 c6 c7 ((j >>> shift) &&& 7)).get j (shift + 3) := by
  rcases h : (j >>> shift) &&& 7 with _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [Tree8.get, get8, h]

private theorem tree8_node_set {α : Type} (c0 c1 c2 c3 c4 c5 c6 c7 : Tree8 α) (d shift i : Nat) (v : α) :
    (Tree8.node c0 c1 c2 c3 c4 c5 c6 c7).set i (d + 1) shift v =
      let k := (i >>> shift) &&& 7
      let p := set8 c0 c1 c2 c3 c4 c5 c6 c7 k ((get8 c0 c1 c2 c3 c4 c5 c6 c7 k).set i d (shift + 3) v)
      Tree8.node p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by
  dsimp only
  rcases h : (i >>> shift) &&& 7 with _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [Tree8.set, get8, set8, h]

private theorem tree8_empty_set {α : Type} (d shift i : Nat) (v : α) :
    (Tree8.empty : Tree8 α).set i (d + 1) shift v =
      (Tree8.node .empty .empty .empty .empty .empty .empty .empty .empty).set i (d + 1) shift v := by
  unfold Tree8.set; rfl

theorem Tree8.get_set {α : Type} (t : Tree8 α) (d shift i j : Nat) (v : α)
    (hwf : Tree8WF d t) (hi : i >>> shift < 2 ^ (3 * d)) (hj : j >>> shift < 2 ^ (3 * d)) :
    (t.set i d shift v).get j shift = if i >>> shift = j >>> shift then some v else t.get j shift := by
  induction d generalizing t shift with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero] at hi hj
    have hi0 : i >>> shift = 0 := Nat.lt_one_iff.mp hi
    have hj0 : j >>> shift = 0 := Nat.lt_one_iff.mp hj
    rw [hi0, hj0]; simp [Tree8.set, Tree8.get]
  | succ d ih =>
    have hi' := sr_lt_div8 hi
    have hj' := sr_lt_div8 hj
    have hki : (i >>> shift) &&& 7 < 8 := and7_lt _
    have hkj : (j >>> shift) &&& 7 < 8 := and7_lt _
    rcases hwf with rfl | ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl, h0, h1, h2, h3, h4, h5, h6, h7⟩
    · have he : Tree8WF d (.empty : Tree8 α) := by cases d <;> exact Or.inl rfl
      rw [tree8_empty_set, tree8_node_set, tree8_node_get]
      by_cases hdig : (i >>> shift) &&& 7 = (j >>> shift) &&& 7
      · rw [← hdig, get8_set8_eq _ _ _ _ _ _ _ _ hki]
        have hget_e : (get8 (.empty : Tree8 α) .empty .empty .empty .empty .empty .empty .empty ((i >>> shift) &&& 7)) = .empty := by
          match (i >>> shift) &&& 7 with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
        rw [hget_e, ih .empty (shift + 3) he hi' hj']
        by_cases hsr : i >>> (shift + 3) = j >>> (shift + 3)
        · have heq : i >>> shift = j >>> shift := by
            rw [and7_eq_mod, and7_eq_mod] at hdig
            rw [sr_add3, sr_add3] at hsr
            omega
          simp [hsr, heq]
        · have hne : i >>> shift ≠ j >>> shift := fun hc => hsr (by rw [sr_add3, sr_add3, hc])
          simp [hsr, hne, Tree8.get]
      · rw [get8_set8_ne _ _ _ _ _ _ _ _ hki hkj hdig]
        have hget_e1 : (get8 (.empty : Tree8 α) .empty .empty .empty .empty .empty .empty .empty ((j >>> shift) &&& 7)) = .empty := by
          match (j >>> shift) &&& 7 with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
        have hne : i >>> shift ≠ j >>> shift := fun hc => hdig (by rw [hc])
        rw [hget_e1]; simp [hne, Tree8.get]
    · rw [tree8_node_set, tree8_node_get, tree8_node_get]
      have hwf_get : ∀ m, Tree8WF d (get8 c0 c1 c2 c3 c4 c5 c6 c7 m) := fun m => by
        match m with
        | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
        | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | _ + 7 => exact h7
      by_cases hdig : (i >>> shift) &&& 7 = (j >>> shift) &&& 7
      · rw [← hdig, get8_set8_eq _ _ _ _ _ _ _ _ hki, ih _ (shift + 3) (hwf_get _) hi' hj']
        by_cases hsr : i >>> (shift + 3) = j >>> (shift + 3)
        · have heq : i >>> shift = j >>> shift := by
            rw [and7_eq_mod, and7_eq_mod] at hdig
            rw [sr_add3, sr_add3] at hsr
            omega
          simp [hsr, heq]
        · have hne : i >>> shift ≠ j >>> shift := fun hc => hsr (by rw [sr_add3, sr_add3, hc])
          simp [hsr, hne]
      · rw [get8_set8_ne _ _ _ _ _ _ _ _ hki hkj hdig]
        have hne : i >>> shift ≠ j >>> shift := fun hc => hdig (by rw [hc])
        simp [hne]

def StackK96WF (st : StackK96) : Prop :=
  Tree8WF 4 st.cache ∧ st.len ≤ 4096 ∧
  st.top = (if st.len = 0 then none else st.cache.get (st.len - 1) 0)

theorem stackK96WF_empty : StackK96WF StackK96.empty :=
  ⟨Or.inl rfl, by decide, rfl⟩

theorem stackK96WF_push {st : StackK96} (hwf : StackK96WF st) (hlen : st.len < 4096) (j : SJet96) :
    StackK96WF (st.push j) ∧ (st.push j).len = st.len + 1 ∧
    (∀ k < st.len + 1, (st.push j).get k = if k = st.len then some j else st.get k) := by
  have hi : st.len >>> 0 < 2 ^ (3 * 4) := by simpa using hlen
  refine ⟨⟨Tree8WF_set st.cache 4 0 st.len j hwf.1, hlen, ?_⟩, rfl, fun k hk => ?_⟩
  · unfold StackK96.push; simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hg := Tree8.get_set st.cache 4 0 st.len st.len j hwf.1 hi hi
    simpa using hg.symm
  · unfold StackK96.get StackK96.push; dsimp only
    have hk' : k >>> 0 < 2 ^ (3 * 4) := by simpa using lt_of_lt_of_le hk hlen
    have hg := Tree8.get_set st.cache 4 0 st.len k j hwf.1 hi hk'
    simpa [eq_comm] using hg

/-! ## 5. Pure-`Nat` DAG Soundness (`sFuseNodesMatan96K_sound`) -/

def StackEnclK96 (c wR : Fin 6 → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ)) (st : StackK96) : Prop :=
  StackK96WF st ∧ fs.length = st.len ∧
  ∀ (k : Nat) (f : (Fin 6 → ℝ) → ℝ) (J : SJet96),
    k < st.len → OxI.idxGetG fs k = some f → st.get k = some J →
    Nonempty (JetEncl96 c wR f J.toPJet)

theorem stackEnclK96_empty (c wR : Fin 6 → ℝ) : StackEnclK96 c wR [] StackK96.empty :=
  ⟨stackK96WF_empty, rfl, fun _ _ _ hk _ _ => by cases hk⟩

theorem stackEnclK96_push {c wR : Fin 6 → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)} {st : StackK96}
    (hS : StackEnclK96 c wR fs st) (hlen : st.len < 4096)
    {fn : (Fin 6 → ℝ) → ℝ} {J : SJet96} (hE : JetEncl96 c wR fn J.toPJet) :
    StackEnclK96 c wR (fn :: fs) (st.push J) := by
  obtain ⟨hwf, hlenEq, hget⟩ := stackK96WF_push hS.1 hlen J
  refine ⟨hwf, by simp [hlenEq, hS.2.1], fun k f J' hk hf hst => ?_⟩
  rw [hlenEq] at hk
  rw [hget k hk] at hst
  by_cases heq : k = st.len
  · subst heq
    have htopF : OxI.idxGetG (fn :: fs) st.len = some fn := by
      unfold OxI.idxGetG
      rw [show (fn :: fs).length - 1 - st.len = 0 by simp [hS.2.1]]; rfl
    rw [htopF] at hf; simp only [Option.some.injEq] at hf
    simp only [↓reduceIte, Option.some.injEq] at hst
    subst hf; cases hst; exact ⟨hE⟩
  · have hk_lt : k < st.len := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) heq
    simp only [heq, ↓reduceIte] at hst
    have hf_prev : OxI.idxGetG fs k = some f := by
      unfold OxI.idxGetG at hf ⊢
      have hidx : (fn :: fs).length - 1 - k = fs.length - 1 - k + 1 := by
        simp [hS.2.1]; omega
      rw [hidx] at hf; exact hf
    exact hS.2.2 k f J' hk_lt hf_prev hst

theorem si96Mem_pSqrt2K : si96Mem pSqrt2K (Real.sqrt 2) := by
  have hpS := pS96_pos_R
  unfold pSqrt2K; rw [si96Mem_iff_pos]
  have hloR : ((112045541949572279837463876454 : ℝ) / pS) ^ 2 ≤ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hpS)]; norm_num [pS]
  have hhiR : 2 ≤ ((112045541949572279837463876455 : ℝ) / pS) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hpS)]; norm_num [pS]
  exact ⟨Real.le_sqrt_of_sq_le hloR,
    Real.sqrt_le_iff.mpr ⟨div_nonneg (by positivity) hpS.le, hhiR⟩⟩

noncomputable def wtLit7KR (a : Nat) : Option ℝ :=
  if a = 6 then some (Real.sqrt 2) else oxLit7R a

theorem wtLit7K_encl {c wR : Fin 6 → ℝ} {nd : OxI.NNode 6} {R : SJet96}
    (hR : wtLit7K nd = some R) :
    ∃ r : ℝ, wtLit7KR nd.a = some r ∧ Nonempty (JetEncl96 c wR (fun _ => r) R.toPJet) := by
  unfold wtLit7K at hR; unfold wtLit7KR
  match h : nd.a with
  | 0 => simp [h] at hR; subst hR; exact ⟨Real.pi / 2, rfl, ⟨sjetConst_encl pqiMem_pPi2⟩⟩
  | 1 => simp [h] at hR; subst hR; exact ⟨Real.pi / 4, rfl, ⟨sjetConst_encl pqiMem_pPi4⟩⟩
  | 2 => simp [h] at hR; subst hR; exact ⟨8 * Kepler.Text.mm1, rfl, ⟨sjetConst_encl pqiMem_p8Mm1⟩⟩
  | 3 => simp [h] at hR; subst hR; exact ⟨4 * Kepler.Text.mm1 / Real.pi, rfl, ⟨sjetConst_encl pqiMem_p4Mm1Pi⟩⟩
  | 4 => simp [h] at hR; subst hR; exact ⟨gchi0R, rfl, ⟨sjetConst_encl pqiMem_pGchi0⟩⟩
  | 5 => simp [h] at hR; subst hR; exact ⟨gchi1R, rfl, ⟨sjetConst_encl pqiMem_pGchi1⟩⟩
  | 6 => simp [h] at hR; subst hR; exact ⟨Real.sqrt 2, rfl, ⟨sjetConst_encl si96Mem_pSqrt2K⟩⟩
  | _ + 7 => simp [h] at hR

theorem sRuleMatan96K_sound {sb : SBox96} {c wR : Fin 6 → ℝ}
    (hsb : ∀ k : Fin 6, wR k ≤ (sbRad sb k : ℝ) / pS)
    (hc : ∀ i : Fin 6, si96Mem (sbCenter sb i) (c i))
    {evalF : List ((Fin 6 → ℝ) → ℝ) → OxI.NNode 6 → Option ((Fin 6 → ℝ) → ℝ)}
    (heval_base : ∀ pre nd, nd.op ≠ 12 → evalF pre nd = evalNodeFunI wtLit7KR pre nd)
    (h12_sound : ∀ {pre : List ((Fin 6 → ℝ) → ℝ)} {st : StackK96} {nd : OxI.NNode 6}
        {fa : (Fin 6 → ℝ) → ℝ} {A R : SJet96},
      nd.op = 12 → st.get nd.a = some A → OxI.idxGetG pre nd.a = some fa →
      JetEncl96 c wR fa A.toPJet → sMatanJet96 sb A = some R →
      ∃ fn, evalF pre nd = some fn ∧ Nonempty (JetEncl96 c wR fn R.toPJet))
    {preF : List ((Fin 6 → ℝ) → ℝ)} {st : StackK96}
    (hS : StackEnclK96 c wR preF st)
    {nd : OxI.NNode 6} (hkids : sKidsOK st.len nd = true)
    (hvoc : nd.op ≤ 5 ∨ nd.op = 7 ∨ nd.op = 12)
    {R : SJet96} (hrule : sRuleMatan96K sb st nd = some R) :
    ∃ fn, evalF preF nd = some fn ∧ Nonempty (JetEncl96 c wR fn R.toPJet) := by
  have hlen4096 : st.len < 4096 := by
    unfold sKidsOK at hkids
    rw [Bool.and_eq_true] at hkids
    exact Nat.ble_eq.mp hkids.1
  have hkids' : (match nd.op with
      | 0 => true | 1 => Nat.ble (Nat.succ nd.a) 6
      | 2 | 3 | 4 => Nat.ble (Nat.succ nd.a) st.len && Nat.ble (Nat.succ nd.b) st.len
      | 5 | 12 => Nat.ble (Nat.succ nd.a) st.len
      | 7 => true | _ => false) = true := by
    unfold sKidsOK at hkids; rw [Bool.and_eq_true] at hkids; exact hkids.2
  have idx_some : ∀ k, k < st.len → ∃ f, OxI.idxGetG preF k = some f := fun k hk => by
    have nthOptG_eq : ∀ {α : Type} (l : List α) (i : Nat) (hi : i < l.length), OxI.nthOptG l i = some l[i] := by
      intro α l; induction l with
      | nil => intro i hi; simp at hi
      | cons hd tl ih =>
        intro i hi
        cases i with
        | zero => rfl
        | succ i' => exact ih i' (by simpa using hi)
    have hkF : k < preF.length := by rw [hS.2.1]; exact hk
    have hidx : preF.length - 1 - k < preF.length := by omega
    exact ⟨preF[preF.length - 1 - k], by unfold OxI.idxGetG; exact nthOptG_eq preF _ hidx⟩
  by_cases h12 : nd.op = 12
  · unfold sRuleMatan96K at hrule
    rw [h12] at hrule hkids'
    have hka : nd.a < st.len := Nat.ble_eq.mp hkids'
    cases hA : st.get nd.a with
    | none => simp [hA] at hrule
    | some A =>
      rw [hA] at hrule
      obtain ⟨fa, hfa⟩ := idx_some nd.a hka
      obtain ⟨hEA⟩ := hS.2.2 nd.a fa A hka hfa hA
      exact h12_sound h12 hA hfa hEA hrule
  · rw [heval_base preF nd h12]
    unfold sRuleMatan96K at hrule
    rcases hvoc with hle5 | h7 | h12'
    · match hop : nd.op with
      | 0 =>
        rw [hop] at hrule
        injection hrule with hReq; subst hReq
        unfold evalNodeFunI; rw [hop]
        exact ⟨_, rfl, ⟨sjetConst_encl (si96Mem_ofQR nd.p0)⟩⟩
      | 1 =>
        rw [hop] at hrule hkids'
        obtain ⟨a, ha, ⟨hEa⟩⟩ := sCoord96_encl hc hrule
        have hlt : nd.a < 6 := by rw [← ha]; exact a.isLt
        have ha_eq : (⟨nd.a, hlt⟩ : Fin 6) = a := Fin.ext ha.symm
        unfold evalNodeFunI; rw [hop]; simp only [hlt, ↓reduceDIte]
        exact ⟨fun x => x ⟨nd.a, hlt⟩, rfl, ⟨ha_eq ▸ hEa⟩⟩
      | 2 =>
        rw [hop] at hrule hkids'
        have hkids'' : (Nat.ble (Nat.succ nd.a) st.len && Nat.ble (Nat.succ nd.b) st.len) = true := hkids'
        rw [Bool.and_eq_true] at hkids''
        have hka : nd.a < st.len := Nat.ble_eq.mp hkids''.1
        have hkb : nd.b < st.len := Nat.ble_eq.mp hkids''.2
        cases hA : st.get nd.a with
        | none => simp [hA] at hrule
        | some A =>
          cases hB : st.get nd.b with
          | none => simp [hA, hB] at hrule
          | some B =>
            simp only [hA, hB, Option.some.injEq] at hrule; subst hrule
            obtain ⟨fa, hfa⟩ := idx_some nd.a hka
            obtain ⟨fb, hfb⟩ := idx_some nd.b hkb
            obtain ⟨hEA⟩ := hS.2.2 nd.a fa A hka hfa hA
            obtain ⟨hEB⟩ := hS.2.2 nd.b fb B hkb hfb hB
            unfold evalNodeFunI; rw [hop]; simp only [hfa, hfb]
            exact ⟨_, rfl, ⟨sjetAdd96_encl hEA hEB⟩⟩
      | 3 =>
        rw [hop] at hrule hkids'
        have hkids'' : (Nat.ble (Nat.succ nd.a) st.len && Nat.ble (Nat.succ nd.b) st.len) = true := hkids'
        rw [Bool.and_eq_true] at hkids''
        have hka : nd.a < st.len := Nat.ble_eq.mp hkids''.1
        have hkb : nd.b < st.len := Nat.ble_eq.mp hkids''.2
        cases hA : st.get nd.a with
        | none => simp [hA] at hrule
        | some A =>
          cases hB : st.get nd.b with
          | none => simp [hA, hB] at hrule
          | some B =>
            simp only [hA, hB, Option.some.injEq] at hrule; subst hrule
            obtain ⟨fa, hfa⟩ := idx_some nd.a hka
            obtain ⟨fb, hfb⟩ := idx_some nd.b hkb
            obtain ⟨hEA⟩ := hS.2.2 nd.a fa A hka hfa hA
            obtain ⟨hEB⟩ := hS.2.2 nd.b fb B hkb hfb hB
            unfold evalNodeFunI; rw [hop]; simp only [hfa, hfb]
            exact ⟨_, rfl, ⟨sjetSub96_encl hEA hEB⟩⟩
      | 4 =>
        rw [hop] at hrule hkids'
        have hkids'' : (Nat.ble (Nat.succ nd.a) st.len && Nat.ble (Nat.succ nd.b) st.len) = true := hkids'
        rw [Bool.and_eq_true] at hkids''
        have hka : nd.a < st.len := Nat.ble_eq.mp hkids''.1
        have hkb : nd.b < st.len := Nat.ble_eq.mp hkids''.2
        cases hA : st.get nd.a with
        | none => simp [hA] at hrule
        | some A =>
          cases hB : st.get nd.b with
          | none => simp [hA, hB] at hrule
          | some B =>
            simp only [hA, hB, Option.some.injEq] at hrule; subst hrule
            obtain ⟨fa, hfa⟩ := idx_some nd.a hka
            obtain ⟨fb, hfb⟩ := idx_some nd.b hkb
            obtain ⟨hEA⟩ := hS.2.2 nd.a fa A hka hfa hA
            obtain ⟨hEB⟩ := hS.2.2 nd.b fb B hkb hfb hB
            unfold evalNodeFunI; rw [hop]; simp only [hfa, hfb]
            exact ⟨_, rfl, ⟨sMulJet96_encl hsb hEA hEB⟩⟩
      | 5 =>
        rw [hop] at hrule hkids'
        have hka : nd.a < st.len := Nat.ble_eq.mp hkids'
        cases hA : st.get nd.a with
        | none => simp [hA] at hrule
        | some A =>
          rw [hA] at hrule
          obtain ⟨fa, hfa⟩ := idx_some nd.a hka
          obtain ⟨hEA⟩ := hS.2.2 nd.a fa A hka hfa hA
          unfold evalNodeFunI; rw [hop]; simp only [hfa]
          exact ⟨_, rfl, ⟨sInvJet96_encl hsb hEA hrule⟩⟩
      | _ + 6 => omega
    · rw [h7] at hrule
      obtain ⟨r, hr, hEr⟩ := wtLit7K_encl hrule
      unfold evalNodeFunI; rw [h7]; simp only [hr]
      exact ⟨_, rfl, hEr⟩
    · exact absurd h12' h12

theorem sFuseNodesMatan96K_sound {sb : SBox96} {c wR : Fin 6 → ℝ}
    (hsb : ∀ k : Fin 6, wR k ≤ (sbRad sb k : ℝ) / pS)
    (hc : ∀ i : Fin 6, si96Mem (sbCenter sb i) (c i))
    {evalF : List ((Fin 6 → ℝ) → ℝ) → OxI.NNode 6 → Option ((Fin 6 → ℝ) → ℝ)}
    (heval_base : ∀ pre nd, nd.op ≠ 12 → evalF pre nd = evalNodeFunI wtLit7KR pre nd)
    (h12_sound : ∀ {pre : List ((Fin 6 → ℝ) → ℝ)} {st : StackK96} {nd : OxI.NNode 6}
        {fa : (Fin 6 → ℝ) → ℝ} {A R : SJet96},
      nd.op = 12 → st.get nd.a = some A → OxI.idxGetG pre nd.a = some fa →
      JetEncl96 c wR fa A.toPJet → sMatanJet96 sb A = some R →
      ∃ fn, evalF pre nd = some fn ∧ Nonempty (JetEncl96 c wR fn R.toPJet))
    (nodes : List (OxI.NNode 6)) (hvoc : ∀ nd ∈ nodes, nd.op ≤ 5 ∨ nd.op = 7 ∨ nd.op = 12) :
    ∀ {preF : List ((Fin 6 → ℝ) → ℝ)} {st : StackK96} {outSt : StackK96} {outF : List ((Fin 6 → ℝ) → ℝ)},
      StackEnclK96 c wR preF st →
      sFuseNodesMatan96K sb nodes st = some outSt →
      FoldI evalF nodes preF = some outF →
      StackEnclK96 c wR outF outSt := by
  induction nodes with
  | nil =>
    intro preF st outSt outF hS hfuse hfold
    simp only [sFuseNodesMatan96K, Option.some.injEq] at hfuse
    simp only [FoldI, Option.some.injEq] at hfold
    subst hfuse; subst hfold; exact hS
  | cons nd rest ih =>
    intro preF st outSt outF hS hfuse hfold
    unfold sFuseNodesMatan96K at hfuse
    cases hkids : sKidsOK st.len nd with
    | false => simp [hkids] at hfuse
    | true =>
      rw [hkids] at hfuse; dsimp only at hfuse
      have hlen4096 : st.len < 4096 := by
        unfold sKidsOK at hkids; rw [Bool.and_eq_true] at hkids; exact Nat.ble_eq.mp hkids.1
      cases hrule : sRuleMatan96K sb st nd with
      | none => simp [hrule] at hfuse
      | some R =>
        rw [hrule] at hfuse; dsimp only at hfuse
        obtain ⟨fn, hfn, ⟨hE⟩⟩ := sRuleMatan96K_sound hsb hc heval_base h12_sound hS hkids
          (hvoc nd (List.mem_cons_self ..)) hrule
        unfold FoldI at hfold
        rw [hfn] at hfold; dsimp only at hfold
        exact ih (fun x hx => hvoc x (List.mem_cons_of_mem _ hx))
          (stackEnclK96_push hS hlen4096 hE) hfuse hfold

theorem sEvalRootMatan96K_sound {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {evalF : List ((Fin 6 → ℝ) → ℝ) → OxI.NNode 6 → Option ((Fin 6 → ℝ) → ℝ)}
    (heval_base : ∀ pre nd, nd.op ≠ 12 → evalF pre nd = evalNodeFunI wtLit7KR pre nd)
    (h12_sound : ∀ {pre : List ((Fin 6 → ℝ) → ℝ)} {st : StackK96} {nd : OxI.NNode 6}
        {fa : (Fin 6 → ℝ) → ℝ} {A R : SJet96},
      nd.op = 12 → st.get nd.a = some A → OxI.idxGetG pre nd.a = some fa →
      JetEncl96 (fun i => (qrVal (qrMid (b.lo i) (b.hi i)) : ℝ))
        (fun i => ((qrVal (b.hi i) : ℝ) - (qrVal (b.lo i) : ℝ)) / 2) fa A.toPJet →
      sMatanJet96 (mkSBox96 b) A = some R →
      ∃ fn, evalF pre nd = some fn ∧
        Nonempty (JetEncl96 (fun i => (qrVal (qrMid (b.lo i) (b.hi i)) : ℝ))
          (fun i => ((qrVal (b.hi i) : ℝ) - (qrVal (b.lo i) : ℝ)) / 2) fn R.toPJet))
    {nodes : List (OxI.NNode 6)} (hvoc : ∀ nd ∈ nodes, nd.op ≤ 5 ∨ nd.op = 7 ∨ nd.op = 12)
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hfold : FoldI evalF nodes [] = some (ff :: fs))
    {root : SJet96} (heval : sEvalRootMatan96K b nodes = some root) :
    Nonempty (JetEncl96 (fun i => (qrVal (qrMid (b.lo i) (b.hi i)) : ℝ))
      (fun i => ((qrVal (b.hi i) : ℝ) - (qrVal (b.lo i) : ℝ)) / 2) ff root.toPJet) := by
  unfold sEvalRootMatan96K at heval; dsimp only at heval
  cases hfuse : sFuseNodesMatan96K (mkSBox96 b) nodes StackK96.empty with
  | none => simp [hfuse] at heval
  | some outSt =>
    rw [hfuse] at heval; dsimp only at heval
    have hS := sFuseNodesMatan96K_sound (mkSBox96_rad_ge hv) (mkSBox96_center_mem b)
      heval_base h12_sound nodes hvoc (stackEnclK96_empty _ _) hfuse hfold
    have htop := hS.1.2.2
    have hlen : (ff :: fs).length = outSt.len := hS.2.1
    have hpos : outSt.len ≠ 0 := by simp at hlen; omega
    rw [htop] at heval; simp only [hpos, ↓reduceIte] at heval
    have hk : outSt.len - 1 < outSt.len := by omega
    have hidxF : OxI.idxGetG (ff :: fs) (outSt.len - 1) = some ff := by
      unfold OxI.idxGetG; rw [show (ff :: fs).length - 1 - (outSt.len - 1) = 0 by rw [hlen]; omega]; rfl
    exact hS.2.2 (outSt.len - 1) ff root hk hidxF heval

end Kepler.Nli.Engines.OxCompact.SymK2K