/-
Kepler.Nli.T11Direct.K2Flat56Sound — Self-Contained Zero-`Taylor*` Soundness Bridge for `LpCompact.FlatCore`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.K2Flat56Arith
public import Kepler.Nli.Engines.LpCompact.FlatCoreV2Sound

@[expose] public section

namespace Kepler.Nli.T11Direct.K2Flat56Sound

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB)
open Kepler.Nli.Engines.LpCompact
open Filter
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 400000

/-! ## 2. Box Geometry & `ActiveEncl` -/

noncomputable def boxMidR (b : CBox6) : Fin 6 → ℝ :=
  fun i => (qrToQ (qrMid (b.lo i) (b.hi i)) : ℝ)

private theorem boxMidR_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true) : boxMem6 b (boxMidR b) := fun i => by
  have hle := qrToQ_le_R (List.all_eq_true.mp hv i (List.mem_finRange i))
  have hmid : boxMidR b i = ((qrToQ (b.lo i) : ℝ) + (qrToQ (b.hi i) : ℝ)) / 2 := by
    unfold boxMidR; rw [qrMid_toQ]; push_cast; ring
  change (qrToQ (b.lo i) : ℝ) ≤ boxMidR b i ∧ boxMidR b i ≤ (qrToQ (b.hi i) : ℝ)
  rw [hmid]; exact ⟨by linarith, by linarith⟩

private theorem boxMem6_convex (b : CBox6) (x : Fin 6 → ℝ) (hx : boxMem6 b x)
    (hv : boxValidB b.lo b.hi = true) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    boxMem6 b (fun i => boxMidR b i + t * (x i - boxMidR b i)) := fun i => by
  have hcm := boxMidR_mem hv i; have hxm := hx i; have ht0 := ht.1; have ht1 := ht.2
  exact ⟨by nlinarith, by nlinarith⟩

private theorem flatBox_getW_eq (b : CBox6) (i : Fin 6) :
    (mkFlatBox56 b).getW i = fPackQRUp56 (qrRad (b.lo i) (b.hi i)) := by fin_cases i <;> rfl

private theorem flatBox_getA_eq (b : CBox6) (i : Fin 6) :
    (mkFlatBox56 b).getA i = decide (0 < (mkFlatBox56 b).getW i) := by fin_cases i <;> rfl

private theorem flatBox_delta_bound {b : CBox6} {x : Fin 6 → ℝ} (hx : boxMem6 b x) (i : Fin 6) :
    |x i - boxMidR b i| ≤ ((mkFlatBox56 b).getW i : ℝ) / (pS56 : ℝ) := by
  have hmid : boxMidR b i = ((qrToQ (b.lo i) : ℝ) + (qrToQ (b.hi i) : ℝ)) / 2 := by
    unfold boxMidR; rw [qrMid_toQ]; push_cast; ring
  have hrad : (qrToQ (qrRad (b.lo i) (b.hi i)) : ℝ) = ((qrToQ (b.hi i) : ℝ) - (qrToQ (b.lo i) : ℝ)) / 2 := by
    rw [qrRad_toQ]; push_cast; ring
  have hxi := hx i
  rw [flatBox_getW_eq]
  exact le_trans (by rw [hmid, hrad, abs_le]; exact ⟨by linarith, by linarith⟩) (fPackQRUp56_ge _)

private theorem flatBox_inactive_delta_zero {b : CBox6} {x : Fin 6 → ℝ} (hx : boxMem6 b x)
    {i : Fin 6} (hi : (mkFlatBox56 b).getA i = false) : x i - boxMidR b i = 0 := by
  rw [flatBox_getA_eq, decide_eq_false_iff_not, not_lt] at hi
  have h0 : ((mkFlatBox56 b).getW i : ℝ) / (pS56 : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hi) f56_pS_pos_R.le
  exact abs_eq_zero.mp (le_antisymm (le_trans (flatBox_delta_bound hx i) h0) (abs_nonneg _))

/-- Active-coordinate-skipping second-order Taylor enclosure for `FlatJet6`. -/
structure ActiveEncl (b : CBox6) (f : (Fin 6 → ℝ) → ℝ) (X : FlatJet6) : Prop where
  diff2 : ∀ x, boxMem6 b x → ContDiffAt ℝ 2 f x
  v_mem : fqiMem X.v (f (boxMidR b))
  g_mem : ∀ i : Fin 6, (mkFlatBox56 b).getA i = true → fqiMem (X.getG i) (partial1 i f (boxMidR b))
  e_mem : ∀ i j : Fin 6, (mkFlatBox56 b).getA i = true → (mkFlatBox56 b).getA j = true →
    ∀ ξ, boxMem6 b ξ → fqiMem (X.getE i j) (partial2 j i f ξ)
  const_ok : X.isConst = true → ∃ k : ℝ, ∀ x, f x = k

/-! ## 3. Box-Inflation Bound (`fVB56_mem`) -/

private theorem int_nonneg_of_abs_le_div {x : ℝ} {n : Int} (h : |x| ≤ (n : ℝ) / pS56) : 0 ≤ n := by
  have h1 := mul_nonneg (le_trans (abs_nonneg _) h) f56_pS_pos_R.le
  rw [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at h1; exact_mod_cast h1

private theorem fVB56_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6} (h : ActiveEncl b f X) {x : Fin 6 → ℝ} (hx : boxMem6 b x) :
    fqiMem (fVB56 (mkFlatBox56 b) X) (f x) := by
  set box := mkFlatBox56 b; unfold fVB56
  cases hc : X.isConst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ξ, hξ, hTay⟩ := taylorN_exact_point (D := {x | boxMem6 b x}) (boxMidR_mem hv)
      (fun y hy t ht => boxMem6_convex b y hy hv t ht) h.diff2 hx
    set δ : Fin 6 → ℝ := fun i => x i - boxMidR b i
    have hsum2_eq : fSum256 box X = ∑ i : Fin 6, if box.getA i then fMulUp (box.getW i) (fIabs (X.getG i)) else 0 := by
      unfold fSum256; simp [hc, Fin.sum_univ_six, FlatBox56.getA, FlatBox56.getW, FlatJet6.getG]
      convert rfl <;> exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    have herr_eq : fErr56 box X = ∑ i : Fin 6, if box.getA i then
        fMulUp (box.getW i) (∑ j : Fin 6, if box.getA j then fMulUp (box.getW j) (fIabs (X.getE i j)) else 0) else 0 := by
      unfold fErr56 fRowSum56
      simp [hc, Fin.sum_univ_six, FlatBox56.getA, FlatBox56.getW, FlatJet6.getE]
    have hterm_bd : ∀ (i : Fin 6) (hi : box.getA i = true) (v : ℝ) (M : Int),
        |v| ≤ (M : ℝ) / pS56 → |δ i * v| ≤ (fMulUp (box.getW i) M : ℝ) / pS56 := fun i hi v M hvM => by
      have hw : 0 < box.getW i := by rw [flatBox_getA_eq, decide_eq_true_eq] at hi; exact hi
      rw [abs_mul]
      exact le_trans (mul_le_mul (flatBox_delta_bound hx i) hvM (abs_nonneg _)
        (div_nonneg (by exact_mod_cast hw.le) f56_pS_pos_R.le)) (fMulUp_ge hw.le (int_nonneg_of_abs_le_div hvM))
    have hlin_bd : |∑ i : Fin 6, δ i * partial1 i f (boxMidR b)| ≤ (fSum256 box X : ℝ) / pS56 := by
      rw [hsum2_eq, Int.cast_sum, Finset.sum_div]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      cases hi : box.getA i
      · simp [δ, flatBox_inactive_delta_zero hx hi]
      · simp only [↓reduceIte]; exact hterm_bd i hi _ _ (fqiMem_iabs (h.g_mem i hi))
    have hquad_bd : |∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * partial2 j i f ξ| ≤ (fErr56 box X : ℝ) / pS56 := by
      rw [herr_eq, Int.cast_sum, Finset.sum_div]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      cases hi : box.getA i
      · simp [δ, flatBox_inactive_delta_zero hx hi]
      · simp only [↓reduceIte]
        rw [show ∑ j : Fin 6, δ i * δ j * partial2 j i f ξ = δ i * ∑ j : Fin 6, δ j * partial2 j i f ξ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
        refine hterm_bd i hi _ _ ?_
        rw [Int.cast_sum, Finset.sum_div]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
        cases hj : box.getA j
        · simp [δ, flatBox_inactive_delta_zero hx hj]
        · simp only [↓reduceIte]; exact hterm_bd j hj _ _ (fqiMem_iabs (h.e_mem i j hi hj ξ hξ))
    have hhalf := div_le_div_of_nonneg_right (by simpa using f56_div_le_fCeilDiv (fErr56 box X) 2 (by decide)) f56_pS_pos_R.le
    obtain ⟨hl1, hr1⟩ := abs_le.mp hlin_bd; obtain ⟨hl2, hr2⟩ := abs_le.mp hquad_bd
    have hvc := h.v_mem
    unfold fqiMem; rw [show fInfl56 box X = fSum256 box X + fCeilDiv (fErr56 box X) 2 by unfold fInfl56; simp [hc]]
    push_cast; rw [sub_div, add_div, add_div, add_div]
    change f x = f (boxMidR b) + (∑ i, δ i * partial1 i f (boxMidR b)) + (1 / 2 : ℝ) * ∑ i, ∑ j, δ i * δ j * partial2 j i f ξ at hTay
    have hrw2 : ((fErr56 box X : ℝ) / 2) / pS56 = (1 / 2 : ℝ) * ((fErr56 box X : ℝ) / pS56) := by ring
    exact ⟨by linarith [hvc.1], by linarith [hvc.2]⟩
  · simp only [↓reduceIte]; obtain ⟨k, hk⟩ := h.const_ok hc
    have hvc := h.v_mem; rw [hk (boxMidR b)] at hvc; rw [hk x]; exact hvc

/-! ## 4. Flat Jet Root Soundness (`k2EvalRootFlat56_sound` & `k2SlackOk56_pos`) -/

private noncomputable def k2EvalLit7V2 (nd : OxI.NNode 6) : Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.a with
  | 0 => some (fun _ => Real.pi / 2) | 1 => some (fun _ => Real.pi / 4) | 2 => some (fun _ => Real.pi)
  | 3 => some (fun _ => sol0) | 4 => some (fun _ => const1) | 5 => some (fun _ => (25 / 13 : ℝ) * const1)
  | 6 => some (fun _ => Real.sqrt 8) | _ => none

private theorem nthOptF_eq_nthOptG {α : Type} : ∀ (l : List α) (k : Nat), nthOptF l k = OxI.nthOptG l k
  | [], _ => rfl | _ :: _, 0 => rfl | _ :: xs, k + 1 => nthOptF_eq_nthOptG xs k

private theorem foldF_evalFlatFunI_eq_foldV2 :
    ∀ (nodes : List (OxI.NNode 6)) (acc : List ((Fin 6 → ℝ) → ℝ)),
      FoldF evalFlatFunI nodes acc = V2Sound.foldV2 k2EvalLit7V2 nodes acc
  | [], _ => rfl
  | nd :: rest, acc => by
      have hidx : ∀ i, idxGetF acc i = OxI.idxGetG acc i := fun i => nthOptF_eq_nthOptG acc (acc.length - 1 - i)
      have hstep : evalFlatFunI acc nd = V2Sound.evalV2Fun k2EvalLit7V2 acc nd := by
        rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
        match op with
        | 0 | 1 | 7 | 8 | 9 | 10 | _ + 12 => rfl
        | 2 | 3 | 4 => simp only [evalFlatFunI, V2Sound.evalV2Fun, hidx]; cases OxI.idxGetG acc a <;> cases OxI.idxGetG acc nb <;> rfl
        | 5 | 6 | 11 => simp only [evalFlatFunI, V2Sound.evalV2Fun, hidx]; cases OxI.idxGetG acc a <;> rfl
      simp only [FoldF, V2Sound.foldV2, hstep]
      cases V2Sound.evalV2Fun k2EvalLit7V2 acc nd with
      | none => rfl | some f => exact foldF_evalFlatFunI_eq_foldV2 rest (f :: acc)

private theorem k2_pS56_eq_pSNat56_R : (pS56 : ℝ) = (pSNat56 : ℝ) := by norm_num [pS56, pSNat56]

private theorem k2_fqiMem_of_siMem {I : SI} {v : ℝ} (h : V2Sound.siMem I v) : fqiMem (siToFQI I) v := by
  unfold fqiMem; rw [k2_pS56_eq_pSNat56_R]; exact V2Sound.siMem_iff_fqi.mp h

private theorem k2_siMem_pos_of_fqiMem {lo hi : Nat} {v : ℝ} (h : fqiMem ⟨lo, hi⟩ v) : V2Sound.siMem (.pos lo hi) v := by
  unfold fqiMem at h; rw [k2_pS56_eq_pSNat56_R] at h; simpa [V2Sound.siMem] using h

private theorem k2_lpLit7S56_sound {box : SBox56} {b : CBox6}
    (nd : OxI.NNode 6) (R : SJet56) (fr : (Fin 6 → ℝ) → ℝ)
    (hR : lpLit7S56 nd = some R) (hF : k2EvalLit7V2 nd = some fr) : V2Sound.SActiveEncl box b fr R := by
  rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
  unfold lpLit7S56 at hR; unfold k2EvalLit7V2 at hF; dsimp only at hR hF
  match a with
  | 0 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fPi2_mem)
  | 1 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fPi4_mem)
  | 2 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fPi_mem)
  | 3 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fSol0_mem)
  | 4 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fConst1_mem)
  | 5 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fRhoSlope_mem)
  | 6 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fSqrt8_mem)
  | _ + 7 => cases hR

private theorem k2_sActiveEncl_to_activeEncl {b : CBox6} {ff : (Fin 6 → ℝ) → ℝ} {X : SJet56}
    (h : V2Sound.SActiveEncl (flatBox56ToSBox (mkFlatBox56 b)) b ff X) : ActiveEncl b ff (sJetToFlatJet6 X) where
  diff2 := h.diff2
  v_mem := by rw [V2Sound.sJetToFlatJet6_v]; exact k2_fqiMem_of_siMem h.v_mem
  g_mem := fun i hi => by
    rw [V2Sound.sJetToFlatJet6_getG]; exact k2_fqiMem_of_siMem (h.g_mem i (by fin_cases i <;> exact hi))
  e_mem := fun i j hi hj ξ hξ => by
    rw [V2Sound.sJetToFlatJet6_getE]
    exact k2_fqiMem_of_siMem (h.e_mem i j (by fin_cases i <;> exact hi) (by fin_cases j <;> exact hj) ξ hξ)
  const_ok := fun hc => by rw [V2Sound.sJetToFlatJet6_isConst] at hc; cases hc

/-- **Master `Flat56` Root Evaluator Soundness**: if `pEvalRootFlat56` returns `some root`
on a valid box, then `ActiveEncl b ff root` holds for the exact real function `ff`! -/
theorem k2EvalRootFlat56_sound {b : CBox6} {nodes : List (OxI.NNode 6)} {root : FlatJet6}
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hv : boxValidB b.lo b.hi = true)
    (hfoldF : FoldF evalFlatFunI nodes [] = some (ff :: fs))
    (heval : pEvalRootFlat56 (mkFlatBox56 b) nodes = some root) :
    ActiveEncl b ff root := by
  unfold pEvalRootFlat56 at heval
  cases hs : sEvalRoot56 false lpLit7S56 (flatBox56ToSBox (mkFlatBox56 b)) nodes with
  | none => rw [hs] at heval; cases heval
  | some sroot =>
    rw [hs] at heval; injection heval with hr; subst hr
    rw [foldF_evalFlatFunI_eq_foldV2] at hfoldF
    exact k2_sActiveEncl_to_activeEncl
      (V2Sound.sEvalRoot56_sound (V2Sound.flatBox56ToSBox_ok hv) k2_lpLit7S56_sound hfoldF hs)

/-- Soundness of Evaluator 1: `pSlackOk56` (3-line corollary of `fVB56_mem`). -/
theorem k2SlackOk56_pos {b : CBox6} {root : FlatJet6} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : boxValidB b.lo b.hi = true) (h : ActiveEncl b ff root)
    (hok : pSlackOk56 (mkFlatBox56 b) root = true) : ∀ x, boxMem6 b x → 0 < ff x := fun x hx => by
  simp only [pSlackOk56, decide_eq_true_eq] at hok
  have hvb := (fVB56_mem hv h hx).1; unfold fVB56 at hvb
  cases hc : root.isConst
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hvb
    linarith [div_pos (show (0 : ℝ) < ((root.v.lo - fInfl56 (mkFlatBox56 b) root : Int) : ℝ) by
      exact_mod_cast Int.sub_pos.mpr hok) f56_pS_pos_R]
  · simp only [hc, ↓reduceIte] at hvb
    rw [show fInfl56 (mkFlatBox56 b) root = 0 by unfold fInfl56; simp [hc]] at hok
    linarith [div_pos (show (0 : ℝ) < (root.v.lo : ℝ) by exact_mod_cast hok) f56_pS_pos_R]

end Kepler.Nli.T11Direct.K2Flat56Sound
