/-
Kepler.Nli.Engines.RestCompact.Flat56Sound — Mathlib-side Soundness for `RestCompact.Flat56Core`.

Re-exports `Flat56SoundBase` (2^-56 arithmetic, Ox tag-7 constants, and flat jet step lemmas)
and proves `pRuleOxFlat56_sound`, `pFuseNodesOxFlat56_sound`, `pEvalOxRootFlat56_sound`,
`checkRestTreeFlat56_sound_goal`, and `checkRestTreeFlat56_sound`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.RestCompact.Flat56Core
public import Kepler.Nli.Engines.RestCompact.CoreSound
public import Kepler.Nli.Engines.LpCompact.FlatCoreSound
public import Kepler.Nli.Engines.RestCompact.Flat56SoundBase

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI (idxGetG nthOptG)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB boxSplitLeft boxSplitRight
  tBox qrToQ qrToQ_def qrVal qrVal_le qrVal_lt gchi0R gchi1R
  qrMid_toQ qrRad_toQ FoldI evalOxFun evalOxFunI cOxIdx1 cOxIdx2 cOxIdx3
  atanPolyQ atanCoefQ atanPolyQ_cast atanPoly10_le_arctan arctan_le_atanPoly9
  pi_bounds_real mm1_bounds_real mm2_bounds_real)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Flat56SoundAux
open Filter
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 300000

/-- Tag-7 real-number literal table matching `evalOxFun` / `oxLit7S56`. -/
noncomputable def oxEvalLit7V2 (nd : OxI.NNode 6) : Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.a with
  | 0 => some (fun _ => Real.pi / 2)
  | 1 => some (fun _ => Real.pi / 4)
  | 2 => some (fun _ => 8 * mm1)
  | 3 => some (fun _ => 4 * mm1 / Real.pi)
  | 4 => some (fun _ => gchi0R)
  | 5 => some (fun _ => gchi1R)
  | _ => none

private theorem foldI_evalOxFunI_eq_foldV2 :
    ∀ (nodes : List (OxI.NNode 6)) (acc : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI nodes acc = V2Sound.foldV2 oxEvalLit7V2 nodes acc
  | [], _ => rfl
  | nd :: rest, acc => by
      have hstep : evalOxFunI acc nd = V2Sound.evalV2Fun oxEvalLit7V2 acc nd := by
        rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
        match op with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 11 | 8 | 9 | 10 | _ + 12 => rfl
      simp only [FoldI, V2Sound.foldV2, hstep]
      cases V2Sound.evalV2Fun oxEvalLit7V2 acc nd with
      | none => rfl
      | some f => exact foldI_evalOxFunI_eq_foldV2 rest (f :: acc)

private theorem ox_pS56_eq_pSNat56_R : (pS56 : ℝ) = (pSNat56 : ℝ) := by norm_num [pS56, pSNat56]

private theorem ox_fqiMem_of_siMem {I : SI} {v : ℝ} (h : V2Sound.siMem I v) :
    LpCompact.fqiMem (siToFQI I) v := by
  have h1 := V2Sound.siMem_iff_fqi.mp h
  unfold LpCompact.fqiMem; rw [ox_pS56_eq_pSNat56_R]; exact h1

private theorem ox_siMem_pos_of_fqiMem {lo hi : Nat} {v : ℝ} (h : fqiMem ⟨lo, hi⟩ v) :
    V2Sound.siMem (.pos lo hi) v := by
  unfold fqiMem at h; rw [ox_pS56_eq_pSNat56_R] at h
  simpa [V2Sound.siMem] using h

private theorem oxLit7S56_sound {box : SBox56} {b : CBox6}
    (nd : OxI.NNode 6) (R : SJet56) (fr : (Fin 6 → ℝ) → ℝ)
    (hR : oxLit7S56 nd = some R) (hF : oxEvalLit7V2 nd = some fr) :
    V2Sound.SActiveEncl box b fr R := by
  rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
  unfold oxLit7S56 at hR; unfold oxEvalLit7V2 at hF; dsimp only at hR hF
  match a with
  | 0 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (ox_siMem_pos_of_fqiMem fPi2_mem)
  | 1 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (ox_siMem_pos_of_fqiMem fPi4_mem)
  | 2 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (ox_siMem_pos_of_fqiMem f8Mm1_mem)
  | 3 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (ox_siMem_pos_of_fqiMem f4Mm1Pi_mem)
  | 4 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (ox_siMem_pos_of_fqiMem fGchi0_mem)
  | 5 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (ox_siMem_pos_of_fqiMem fGchi1_mem)
  | _ + 6 => cases hR

private theorem ox_sActiveEncl_to_activeEncl {b : CBox6} {ff : (Fin 6 → ℝ) → ℝ} {X : SJet56}
    (h : V2Sound.SActiveEncl (flatBox56ToSBox (mkFlatBox56 b)) b ff X) :
    ActiveEncl b ff (sJetToFlatJet6 X) where
  diff2 := fun x hx => h.diff2 x hx
  v_mem := by rw [V2Sound.sJetToFlatJet6_v]; exact ox_fqiMem_of_siMem h.v_mem
  g_mem := fun i hi => by
    have hi' : (flatBox56ToSBox (mkFlatBox56 b)).a.get i = true := by fin_cases i <;> exact hi
    rw [V2Sound.sJetToFlatJet6_getG]; exact ox_fqiMem_of_siMem (h.g_mem i hi')
  e_mem := fun i j hi hj ξ hξ => by
    have hi' : (flatBox56ToSBox (mkFlatBox56 b)).a.get i = true := by fin_cases i <;> exact hi
    have hj' : (flatBox56ToSBox (mkFlatBox56 b)).a.get j = true := by fin_cases j <;> exact hj
    rw [V2Sound.sJetToFlatJet6_getE]; exact ox_fqiMem_of_siMem (h.e_mem i j hi' hj' ξ hξ)
  const_ok := fun hc => by rw [V2Sound.sJetToFlatJet6_isConst] at hc; cases hc

theorem pEvalOxRootFlat56_ne_nil {box : FlatBox56} {nodes : List (OxI.NNode 6)} {root : FlatJet6}
    (hr : pEvalOxRootFlat56 box nodes = some root) : nodes ≠ [] := by
  unfold pEvalOxRootFlat56 at hr
  cases h : sEvalRoot56 true oxLit7S56 (flatBox56ToSBox box) nodes with
  | none => rw [h] at hr; cases hr
  | some sroot => exact V2Sound.sEvalRoot56_ne_nil h

/-- **Master `RestCompact` `Flat56` Root Evaluator Soundness**:
if `pEvalOxRootFlat56 (mkFlatBox56 b) nodes = some root` on a valid box `b`, then BOTH
`RActiveEncl b ff root` AND unconditional `InvPosCond nodes (ff :: fs) x` hold on `tBox b`! -/
theorem pEvalOxRootFlat56_sound {b : CBox6} {nodes : List (OxI.NNode 6)} {root : FlatJet6}
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hv : boxValidB b.lo b.hi = true)
    (hfoldF : FoldI evalOxFunI nodes [] = some (ff :: fs))
    (heval : pEvalOxRootFlat56 (mkFlatBox56 b) nodes = some root) :
    ActiveEncl b ff root ∧ (∀ x, (tBox b).mem x → InvPosCond nodes (ff :: fs) x) := by
  unfold pEvalOxRootFlat56 at heval
  cases hs : sEvalRoot56 true oxLit7S56 (flatBox56ToSBox (mkFlatBox56 b)) nodes with
  | none => rw [hs] at heval; cases heval
  | some sroot =>
    rw [hs] at heval; injection heval with hr; subst hr
    rw [foldI_evalOxFunI_eq_foldV2] at hfoldF
    obtain ⟨hAE, hinv⟩ := V2Sound.sEvalRoot56_invPos_sound (V2Sound.flatBox56ToSBox_ok hv) oxLit7S56_sound hfoldF hs
    exact ⟨ox_sActiveEncl_to_activeEncl hAE, fun x hx m hm hop f hf => hinv m hm hop f hf x hx⟩

/-! ## 5. Master Soundness of `checkRestTreeFlat56` (`checkRestTreeFlat56_sound`) -/

private theorem qrEqB_toR {a b : OxI.QR} (h : qrEqB a b = true) :
    (qrToQ a : ℝ) = (qrToQ b : ℝ) := by
  unfold qrEqB at h; rw [Bool.and_eq_true] at h
  have h1 : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
    exact_mod_cast (qrVal_le _ _).mp (h.1)
  have h2 : (qrToQ b : ℝ) ≤ (qrToQ a : ℝ) := by
    exact_mod_cast (qrVal_le _ _).mp (h.2)
  linarith

private theorem boxPermSymB_mem {p : Fin 6 → Fin 6} {b : CBox6}
    (hsym : boxPermSymB p b = true) {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    (tBox b).mem (permAct p x) := by
  intro i
  have hi := List.all_eq_true.mp hsym i (List.mem_finRange i)
  rw [Bool.and_eq_true] at hi
  have hlo := qrEqB_toR hi.1
  have hhi := qrEqB_toR hi.2
  have h1 : (qrToQ (b.lo (p i)) : ℝ) ≤ x (p i) := (hx (p i)).1
  have h2 : x (p i) ≤ (qrToQ (b.hi (p i)) : ℝ) := (hx (p i)).2
  exact ⟨by change (qrToQ (b.lo i) : ℝ) ≤ x (p i); linarith,
         by change x (p i) ≤ (qrToQ (b.hi i) : ℝ); linarith⟩

private theorem boxValidB_le {b : CBox6} (hv : boxValidB b.lo b.hi = true) (i : Fin 6) :
    (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ) := by
  exact_mod_cast (qrVal_le _ _).mp (List.all_eq_true.mp hv i (List.mem_finRange i))

private theorem qrMidRed_toR (a b : OxI.QR) :
    (qrToQ (qrMidRed a b) : ℝ) = ((qrToQ a : ℝ) + (qrToQ b : ℝ)) / 2 := by
  unfold qrMidRed
  dsimp only
  have hd : 0 < 2 * (a.d + 1) * (b.d + 1) := by positivity
  have hmk := QNorm.mkRed_toR (a.n * ((b.d + 1 : Nat) : Int) + b.n * ((a.d + 1 : Nat) : Int))
    (2 * (a.d + 1) * (b.d + 1)) hd
  unfold QNorm.toR at hmk
  have hlhs : (qrToQ ⟨(QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).n,
      (QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).d⟩ : ℝ) =
      (((QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).n : ℝ) /
       (((QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).d + 1 : Nat) : ℝ)) := by
    simp only [qrToQ_def]; push_cast; rfl
  rw [hlhs, hmk]
  simp only [qrToQ_def]
  have ha : ((a.d + 1 : Nat) : ℝ) ≠ 0 := by positivity
  have hb : ((b.d + 1 : Nat) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [ha, hb]

private theorem qrMidRed_bounds {a b : OxI.QR} (hle : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ)) :
    (qrToQ a : ℝ) ≤ (qrToQ (qrMidRed a b) : ℝ) ∧ (qrToQ (qrMidRed a b) : ℝ) ≤ (qrToQ b : ℝ) := by
  rw [qrMidRed_toR]; exact ⟨by linarith, by linarith⟩

private theorem restBoxDom_mono {b1 b2 : CBox6} (hdom : RestBoxDom b1)
    (hle : ∀ i : Fin 6, (qrToQ (b1.lo i) : ℝ) ≤ (qrToQ (b2.lo i) : ℝ)) :
    RestBoxDom b2 :=
  ⟨le_trans hdom.1 (hle 0), fun i => le_trans (hdom.2 i) (hle i)⟩

private theorem boxSplitLeft_lo_ge {cur : CBox6} (dim : Fin 6) (cut : OxI.QR) (i : Fin 6) :
    (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitLeft cur dim cut).lo i) : ℝ) := by
  simp [boxSplitLeft]

private theorem boxSplitRight_lo_ge {cur : CBox6} {dim : Fin 6} {cut : OxI.QR}
    (hc : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ)) (i : Fin 6) :
    (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitRight cur dim cut).lo i) : ℝ) := by
  unfold boxSplitRight; dsimp only
  by_cases h : i = dim
  · subst h; simp only [↓reduceIte]; exact hc
  · simp only [h, ↓reduceIte]; exact le_rfl

private theorem boxSplitV4_sub {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true)
    (hsym : boxV4SymB cur = true) (b1 b2 b4 b5 : Bool) :
    (∀ x, (tBox (boxSplitV4 cur b1 b2 b4 b5)).mem x → (tBox cur).mem x) ∧
    (∀ i, (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitV4 cur b1 b2 b4 b5).lo i) : ℝ)) := by
  simp only [boxV4SymB, Bool.and_eq_true] at hsym
  have eq_lo : ∀ j ∈ ([1, 2, 4, 5] : List (Fin 6)), (qrToQ (cur.lo j) : ℝ) = (qrToQ (cur.lo 1) : ℝ) := by
    intro j hj
    have h1 := qrEqB_toR (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.1 1 (List.mem_finRange 1))).1
    have h2 := qrEqB_toR (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.2 1 (List.mem_finRange 1))).1
    have h3 := qrEqB_toR (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.2 1 (List.mem_finRange 1))).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · exact h1
    · exact h2
    · exact h3
  have eq_hi : ∀ j ∈ ([1, 2, 4, 5] : List (Fin 6)), (qrToQ (cur.hi j) : ℝ) = (qrToQ (cur.hi 1) : ℝ) := by
    intro j hj
    have h1 := qrEqB_toR (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.1 1 (List.mem_finRange 1))).2
    have h2 := qrEqB_toR (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.2 1 (List.mem_finRange 1))).2
    have h3 := qrEqB_toR (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.2 1 (List.mem_finRange 1))).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · exact h1
    · exact h2
    · exact h3
  have hm := qrMidRed_bounds (boxValidB_le hv 1)
  have hlo : ∀ i, (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitV4 cur b1 b2 b4 b5).lo i) : ℝ) := by
    intro i; fin_cases i
    · exact le_rfl
    · cases b1 <;> [exact le_rfl; exact hm.1]
    · cases b2 <;> [exact le_rfl; exact by change (qrToQ (cur.lo 2) : ℝ) ≤ (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ); linarith [eq_lo 2 (by simp), hm.1]]
    · exact le_rfl
    · cases b4 <;> [exact le_rfl; exact by change (qrToQ (cur.lo 4) : ℝ) ≤ (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ); linarith [eq_lo 4 (by simp), hm.1]]
    · cases b5 <;> [exact le_rfl; exact by change (qrToQ (cur.lo 5) : ℝ) ≤ (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ); linarith [eq_lo 5 (by simp), hm.1]]
  have hhi : ∀ i, (qrToQ ((boxSplitV4 cur b1 b2 b4 b5).hi i) : ℝ) ≤ (qrToQ (cur.hi i) : ℝ) := by
    intro i; fin_cases i
    · exact le_rfl
    · cases b1 <;> [exact hm.2; exact le_rfl]
    · cases b2 <;> [(change (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ) ≤ (qrToQ (cur.hi 2) : ℝ); linarith [eq_hi 2 (by simp), hm.2]); exact le_rfl]
    · exact le_rfl
    · cases b4 <;> [(change (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ) ≤ (qrToQ (cur.hi 4) : ℝ); linarith [eq_hi 4 (by simp), hm.2]); exact le_rfl]
    · cases b5 <;> [(change (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ) ≤ (qrToQ (cur.hi 5) : ℝ); linarith [eq_hi 5 (by simp), hm.2]); exact le_rfl]
  exact ⟨fun x hx i => ⟨le_trans (hlo i) (hx i).1, le_trans (hx i).2 (hhi i)⟩, hlo⟩

private theorem boxSplitPair_sub {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true)
    (mode : Z2SplitMode) (hsym : boxPermSymB mode.perm cur = true) (hiA hiB : Bool) :
    (∀ x, (tBox (boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB)).mem x → (tBox cur).mem x) ∧
    (∀ i, (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB).lo i) : ℝ)) := by
  have hperm_pair : mode.perm mode.pair.1 = mode.pair.2 := by cases mode <;> rfl
  have hpair_ne : mode.pair.1 ≠ mode.pair.2 := by cases mode <;> decide
  have hi_eq := List.all_eq_true.mp hsym mode.pair.1 (List.mem_finRange _)
  rw [Bool.and_eq_true, hperm_pair] at hi_eq
  have eq_lo : (qrToQ (cur.lo mode.pair.2) : ℝ) = (qrToQ (cur.lo mode.pair.1) : ℝ) := qrEqB_toR hi_eq.1
  have eq_hi : (qrToQ (cur.hi mode.pair.2) : ℝ) = (qrToQ (cur.hi mode.pair.1) : ℝ) := qrEqB_toR hi_eq.2
  have hm := qrMidRed_bounds (boxValidB_le hv mode.pair.1)
  have hlo : ∀ i, (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB).lo i) : ℝ) := by
    intro i; unfold boxSplitPair; dsimp only
    by_cases h1 : i = mode.pair.1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte, halfLo]
      cases hiA <;> [exact le_rfl; exact hm.1]
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : i = mode.pair.2
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfLo]
        cases hiB <;> simp only [↓reduceIte, Bool.false_eq_true]
        · exact le_rfl
        · linarith [eq_lo, hm.1]
      · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
  have hhi : ∀ i, (qrToQ ((boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB).hi i) : ℝ) ≤ (qrToQ (cur.hi i) : ℝ) := by
    intro i; unfold boxSplitPair; dsimp only
    by_cases h1 : i = mode.pair.1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte, halfHi]
      cases hiA <;> [exact hm.2; exact le_rfl]
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : i = mode.pair.2
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfHi]
        cases hiB <;> simp only [↓reduceIte, Bool.false_eq_true]
        · linarith [eq_hi, hm.2]
        · exact le_rfl
      · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
  exact ⟨fun x hx i => ⟨le_trans (hlo i) (hx i).1, le_trans (hx i).2 (hhi i)⟩, hlo⟩


private theorem boxPinFace_mem_r {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem
      (Function.update x d (if toHi then (qrToQ (b.hi d) : ℝ) else (qrToQ (b.lo d) : ℝ))) := by
  intro i; unfold boxPinFace tBox
  by_cases h : i = d
  · subst h; cases toHi <;> (simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]; exact ⟨le_rfl, le_rfl⟩)
  · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hx i

private theorem boxPinFace_sub_r {b : CBox6} (hv : boxValidB b.lo b.hi = true) (d : Fin 6) (toHi : Bool) :
    (∀ x, (tBox (boxPinFace b d toHi)).mem x → (tBox b).mem x) ∧
    (∀ i, (qrToQ (b.lo i) : ℝ) ≤ (qrToQ ((boxPinFace b d toHi).lo i) : ℝ)) := by
  have hle := boxValidB_le hv d
  have hlo : ∀ i, (qrToQ (b.lo i) : ℝ) ≤ (qrToQ ((boxPinFace b d toHi).lo i) : ℝ) := by
    intro i; unfold boxPinFace; dsimp only
    by_cases h : i = d
    · subst h; simp only [↓reduceIte]; cases toHi <;> [exact le_rfl; exact hle]
    · simp only [h, ↓reduceIte]; exact le_rfl
  refine ⟨fun x hx i => ?_, hlo⟩
  have hxi := hx i; dsimp only [boxPinFace, tBox] at hxi; dsimp only [tBox]
  by_cases h : i = d
  · subst h; cases toHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxi
    · exact ⟨hxi.1, le_trans hxi.2 hle⟩
    · exact ⟨le_trans hle hxi.1, hxi.2⟩
  · simp only [h, ↓reduceIte] at hxi; exact hxi


private theorem checkRestLeafFlat56_sound
    (mkNodes : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (root cur : CBox6) (leaf : RestTree)
    (Active : (Fin 6 → ℝ) → Prop)
    (heval : ∀ tags sqrts, mkNodes tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalOxFunI (mkNodes tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → Active x → InvPosCond (mkNodes tags sqrts) (ff :: fs) x → ff x = F x))
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (hchk : checkRestLeafFlat56 mkNodes cur leaf = true) :
    ∀ x, (tBox cur).mem x → Active x → 0 < F x := by
  intro x hx hact
  cases leaf with
  | k2t tags sqrts =>
    unfold checkRestLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 true oxLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        rw [foldI_evalOxFunI_eq_foldV2] at hfold
        obtain ⟨hAE, hinv⟩ := V2Sound.sEvalRoot56_invPos_sound (V2Sound.mkSBox56_ok hv) oxLit7S56_sound hfold hr
        have hpos := V2Sound.sSlackOk56_pos (V2Sound.mkSBox56_ok hv) hAE hchk x hx
        rw [← hff x (hsub x hx) hact (fun m hm hop f hf => hinv m hm hop f hf x hx)]; exact hpos
  | quad tags sqrts =>
    unfold checkRestLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 true oxLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        rw [foldI_evalOxFunI_eq_foldV2] at hfold
        obtain ⟨hAE, hinv⟩ := V2Sound.sEvalRoot56_invPos_sound (V2Sound.mkSBox56_ok hv) oxLit7S56_sound hfold hr
        have hpos := sCheckQuadCert56_pos hv hAE hchk x hx
        rw [← hff x (hsub x hx) hact (fun m hm hop f hf => hinv m hm hop f hf x hx)]; exact hpos
  | dualChol tags sqrts lam =>
    unfold checkRestLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 true oxLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        rw [foldI_evalOxFunI_eq_foldV2] at hfold
        obtain ⟨hAE, hinv⟩ := V2Sound.sEvalRoot56_invPos_sound (V2Sound.mkSBox56_ok hv) oxLit7S56_sound hfold hr
        have hpos := sCheckDualChol56_pos hv hAE lam hchk x hx
        rw [← hff x (hsub x hx) hact (fun m hm hop f hf => hinv m hm hop f hf x hx)]; exact hpos
  | _ => simp [checkRestLeafFlat56] at hchk

/-- **Generalized Master `RestTree` Soundness Theorem** for ANY box-restricted super-goal `Goal`
that is closed under `symGrp` on `root` (e.g. `V4`/`Z2` Downward-Fermat disjunctions where only a
subset of orbit-representative derivative DAGs appear in `mkDags`). -/
theorem checkRestTreeFlat56_sound_goal_ex
    (allowMC : Bool)
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (Goal : (Fin 6 → ℝ) → Prop)
    (hlen : mkDags.length = Fs.length)
    (hGoal : ∀ x, (tBox root).mem x → RestTreeGoal Fs cgs ords x → Goal x)
    (hsymInv : SymInvariantOn symGrp (tBox root).mem Goal)
    (hdomInv : SymInvariant symGrp RestCornerDom)
    (hmono : allowMC = true → ∀ F x y, Fs = [F] → cgs = [] → ords = [] →
      (tBox root).mem x → (tBox root).mem y → F y ≤ F x → Goal y → Goal x)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalOxFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
            InvPosCond (mk tags sqrts) (ff :: fs) x → ff x = F x))) :
    ∀ (tree : RestTree), (allowMC = true ∨ restTreeNoMonoConcave tree = true) →
      ∀ (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      (cgs ≠ [] → RestBoxDom cur) →
      checkRestTreeFlat56 mkDags cgs ords symGrp cur tree = true →
      ∀ x, (tBox cur).mem x → (cgs ≠ [] → RestCornerDom x) →
        Goal x := by
  have hlookup : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)),
      mkDags[idx]? = some mk → ∃ F, Fs[idx]? = some F ∧ F ∈ Fs := by
    intro idx mk hmk
    have hlt : idx < mkDags.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmk; cases hmk
    have hltF : idx < Fs.length := by omega
    refine ⟨Fs[idx], List.getElem?_eq_getElem hltF, List.getElem_mem hltF⟩
  have hact_or : ∀ x, RestTreeActive cgs ords x ∨ RestTreeGoal Fs cgs ords x := by
    intro x
    by_cases hcg : ∃ cg ∈ cgs, cornerGuardProp cg x
    · exact Or.inr (Or.inr (Or.inl hcg))
    · by_cases hord : ∃ p ∈ ords, x p.1 < x p.2
      · exact Or.inr (Or.inr (Or.inr hord))
      · left; exact ⟨fun cg hc h => hcg ⟨cg, hc, h⟩, fun p hp h => hord ⟨p, hp, h⟩⟩
  intro tree
  induction tree with
  | k2t tags sqrts =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    rcases hact_or x with hact | hgoal
    · unfold checkRestTreeFlat56 at hchk
      cases hmk : mkDags[0]? with
      | none => rw [hmk] at hchk; cases hchk
      | some mk =>
        rw [hmk] at hchk
        obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
        obtain ⟨hvoc, hev⟩ := hspec 0 mk F hmk hF
        exact Or.inl ⟨F, hFmem, checkRestLeafFlat56_sound mk F root cur _ (RestTreeActive cgs ords) hev hsub hchk x hx hact⟩
    · exact hgoal
  | quad tags sqrts =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    rcases hact_or x with hact | hgoal
    · unfold checkRestTreeFlat56 at hchk
      cases hmk : mkDags[0]? with
      | none => rw [hmk] at hchk; cases hchk
      | some mk =>
        rw [hmk] at hchk
        obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
        obtain ⟨hvoc, hev⟩ := hspec 0 mk F hmk hF
        exact Or.inl ⟨F, hFmem, checkRestLeafFlat56_sound mk F root cur _ (RestTreeActive cgs ords) hev hsub hchk x hx hact⟩
    · exact hgoal
  | dualChol tags sqrts lam =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    rcases hact_or x with hact | hgoal
    · unfold checkRestTreeFlat56 at hchk
      cases hmk : mkDags[0]? with
      | none => rw [hmk] at hchk; cases hchk
      | some mk =>
        rw [hmk] at hchk
        obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
        obtain ⟨hvoc, hev⟩ := hspec 0 mk F hmk hF
        exact Or.inl ⟨F, hFmem, checkRestLeafFlat56_sound mk F root cur _ (RestTreeActive cgs ords) hev hsub hchk x hx hact⟩
    · exact hgoal
  | disj dagIdx leaf _ =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    rcases hact_or x with hact | hgoal
    · unfold checkRestTreeFlat56 at hchk
      cases hmk : mkDags[dagIdx]? with
      | none => rw [hmk] at hchk; cases hchk
      | some mk =>
        rw [hmk] at hchk
        obtain ⟨F, hF, hFmem⟩ := hlookup dagIdx mk hmk
        obtain ⟨hvoc, hev⟩ := hspec dagIdx mk F hmk hF
        exact Or.inl ⟨F, hFmem, checkRestLeafFlat56_sound mk F root cur leaf (RestTreeActive cgs ords) hev hsub hchk x hx hact⟩
    · exact hgoal
  | corner cg =>
    intro _ cur hsub hbdom hchk x hx hdom
    refine hGoal x (hsub x hx) ?_
    unfold checkRestTreeFlat56 at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hmem, _⟩, hcg_ok⟩ := hchk
    obtain ⟨cg', hcg'_mem, hcg'_eq⟩ := List.any_eq_true.mp hmem
    have hcg_eq : cg' = cg := by simpa using hcg'_eq
    subst hcg_eq
    have hcgs_ne : cgs ≠ [] := by intro h; rw [h] at hcg'_mem; cases hcg'_mem
    exact Or.inr (Or.inl ⟨cg', hcg'_mem, checkCornerGuardB_sound cg' cur x (hdom hcgs_ne) (hbdom hcgs_ne) hx hcg_ok⟩)
  | ord a b =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    unfold checkRestTreeFlat56 at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hmem, hord_ok⟩ := hchk
    obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hmem
    rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b := by simpa using hp_eq.2
    have hlt := checkOrdGuardB_sound a b cur x hx hord_ok
    rw [← ha, ← hb] at hlt
    exact Or.inr (Or.inr ⟨p, hp_mem, hlt⟩)
  | bisect dim cut l r ihl ihr =>
    intro hmc cur hsub hbdom hchk x hx hdom
    have hmcL : allowMC = true ∨ restTreeNoMonoConcave l = true :=
      hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1)
    have hmcR : allowMC = true ∨ restTreeNoMonoConcave r = true :=
      hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.2)
    unfold checkRestTreeFlat56 at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo_c, hc_hi⟩, hchkL⟩, hchkR⟩ := hchk
    have hlo_cR : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp (hlo_c)
    have hc_hiR : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp (hc_hi)
    by_cases hle : x dim ≤ (qrToQ cut : ℝ)
    · have hsubL : ∀ y, (tBox (boxSplitLeft cur dim cut)).mem y → (tBox root).mem y := by
        intro y hy; apply hsub; intro i; have hyi := hy i
        dsimp only [boxSplitLeft, tBox] at hyi; dsimp only [tBox]
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨hyi.1, le_trans hyi.2 hc_hiR⟩
        · simp only [h, ↓reduceIte] at hyi; exact hyi
      have hxL : (tBox (boxSplitLeft cur dim cut)).mem x := by
        intro i; unfold boxSplitLeft tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihl hmcL (boxSplitLeft cur dim cut) hsubL (fun hne => restBoxDom_mono (hbdom hne) (boxSplitLeft_lo_ge dim cut)) hchkL x hxL hdom
    · have hge : (qrToQ cut : ℝ) ≤ x dim := le_of_lt (lt_of_not_ge hle)
      have hsubR : ∀ y, (tBox (boxSplitRight cur dim cut)).mem y → (tBox root).mem y := by
        intro y hy; apply hsub; intro i; have hyi := hy i
        dsimp only [boxSplitRight, tBox] at hyi; dsimp only [tBox]
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨le_trans hlo_cR hyi.1, hyi.2⟩
        · simp only [h, ↓reduceIte] at hyi; exact hyi
      have hxR : (tBox (boxSplitRight cur dim cut)).mem x := by
        intro i; unfold boxSplitRight tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨hge, (hx i).2⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihr hmcR (boxSplitRight cur dim cut) hsubR (fun hne => restBoxDom_mono (hbdom hne) (boxSplitRight_lo_ge hlo_cR)) hchkR x hxR hdom
  | v4Split t0 t1 t2 t3 t4 t5 t6 ih0 ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro hmc cur hsub hbdom hchk x hx hdom
    have hmc0 : allowMC = true ∨ restTreeNoMonoConcave t0 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1)
    have hmc1 : allowMC = true ∨ restTreeNoMonoConcave t1 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.1.1.1.1.2)
    have hmc2 : allowMC = true ∨ restTreeNoMonoConcave t2 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.1.1.1.2)
    have hmc3 : allowMC = true ∨ restTreeNoMonoConcave t3 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.1.1.2)
    have hmc4 : allowMC = true ∨ restTreeNoMonoConcave t4 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.1.2)
    have hmc5 : allowMC = true ∨ restTreeNoMonoConcave t5 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.2)
    have hmc6 : allowMC = true ∨ restTreeNoMonoConcave t6 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.2)
    unfold checkRestTreeFlat56 at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsym_eq, hv⟩, hvsym⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩ := hchk
    have hsg : symGrp = .v4 := by simpa using hsym_eq
    subst hsg
    rcases hsymInv with ⟨hp1, hp2, hp3⟩
    rcases hdomInv with ⟨hd1, hd2, hd3⟩
    have hvsym' := hvsym; simp only [boxV4SymB, Bool.and_eq_true] at hvsym'
    set mR : ℝ := (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ)
    -- Helper to discharge any of the 7 canonical sub-boxes for a point `y ∈ cur`
    have runSub : ∀ (b1 b2 b4 b5 : Bool) (t : RestTree)
        (ih : ∀ cur', (∀ z, (tBox cur').mem z → (tBox root).mem z) → (cgs ≠ [] → RestBoxDom cur') →
          checkRestTreeFlat56 mkDags cgs ords .v4 cur' t = true → ∀ z, (tBox cur').mem z → (cgs ≠ [] → RestCornerDom z) →
          Goal z)
        (hc : checkRestTreeFlat56 mkDags cgs ords .v4 (boxSplitV4 cur b1 b2 b4 b5) t = true)
        (y : Fin 6 → ℝ) (hy_cur : (tBox cur).mem y) (hy_dom : cgs ≠ [] → RestCornerDom y)
        (hy1 : if b1 then mR ≤ y 1 else y 1 ≤ mR)
        (hy2 : if b2 then mR ≤ y 2 else y 2 ≤ mR)
        (hy4 : if b4 then mR ≤ y 4 else y 4 ≤ mR)
        (hy5 : if b5 then mR ≤ y 5 else y 5 ≤ mR),
        Goal y := by
      intro b1 b2 b4 b5 t ih hc y hy_cur hy_dom hy1 hy2 hy4 hy5
      obtain ⟨hsub', hlo'⟩ := boxSplitV4_sub hv hvsym b1 b2 b4 b5
      have hy_sub : (tBox (boxSplitV4 cur b1 b2 b4 b5)).mem y := by
        intro i; fin_cases i
        · exact hy_cur 0
        · cases b1 <;> [exact ⟨(hy_cur 1).1, hy1⟩; exact ⟨hy1, (hy_cur 1).2⟩]
        · cases b2 <;> [exact ⟨(hy_cur 2).1, hy2⟩; exact ⟨hy2, (hy_cur 2).2⟩]
        · exact hy_cur 3
        · cases b4 <;> [exact ⟨(hy_cur 4).1, hy4⟩; exact ⟨hy4, (hy_cur 4).2⟩]
        · cases b5 <;> [exact ⟨(hy_cur 5).1, hy5⟩; exact ⟨hy5, (hy_cur 5).2⟩]
      exact ih (boxSplitV4 cur b1 b2 b4 b5) (fun z hz => hsub z (hsub' z hz))
        (fun hne => restBoxDom_mono (hbdom hne) hlo') hc y hy_sub hy_dom
    have hcur1 : (tBox cur).mem (permAct cOxIdx1 x) := boxPermSymB_mem hvsym'.1.1 hx
    have hcur2 : (tBox cur).mem (permAct cOxIdx2 x) := boxPermSymB_mem hvsym'.1.2 hx
    have hcur3 : (tBox cur).mem (permAct cOxIdx3 x) := boxPermSymB_mem hvsym'.2 hx
    have hdom1 : cgs ≠ [] → RestCornerDom (permAct cOxIdx1 x) := fun hne => by
      have hinv1 : permAct cOxIdx1 (permAct cOxIdx1 x) = x := by funext i; fin_cases i <;> rfl
      exact hd1 (permAct cOxIdx1 x) (by rw [hinv1]; exact hdom hne)
    have hdom2 : cgs ≠ [] → RestCornerDom (permAct cOxIdx2 x) := fun hne => by
      have hinv2 : permAct cOxIdx2 (permAct cOxIdx2 x) = x := by funext i; fin_cases i <;> rfl
      exact hd2 (permAct cOxIdx2 x) (by rw [hinv2]; exact hdom hne)
    have hdom3 : cgs ≠ [] → RestCornerDom (permAct cOxIdx3 x) := fun hne => by
      have hinv3 : permAct cOxIdx3 (permAct cOxIdx3 x) = x := by funext i; fin_cases i <;> rfl
      exact hd3 (permAct cOxIdx3 x) (by rw [hinv3]; exact hdom hne)
    -- 16 cases on `(x 1 ≤ mR, x 2 ≤ mR, x 4 ≤ mR, x 5 ≤ mR)` -> 7 canonical orbits!
    by_cases h1 : x 1 ≤ mR <;> by_cases h2 : x 2 ≤ mR <;> by_cases h4 : x 4 ≤ mR <;> by_cases h5 : x 5 ≤ mR
    · -- 0000 -> 0000 (id)
      exact runSub false false false false t0 (ih0 hmc0) hc0 x hx hdom h1 h2 h4 h5
    · -- 0001 -> 0001 (id)
      exact runSub false false false true t1 (ih1 hmc1) hc1 x hx hdom h1 h2 h4 (le_of_not_ge h5)
    · -- 0010 -> 0001 (p1: 1<->2, 4<->5)
      exact hp1 x (hsub x hx) (hsub _ hcur1) (runSub false false false true t1 (ih1 hmc1) hc1 (permAct cOxIdx1 x) hcur1 hdom1 h2 h1 h5 (le_of_not_ge h4))
    · -- 0011 -> 0011 (id)
      exact runSub false false true true t2 (ih2 hmc2) hc2 x hx hdom h1 h2 (le_of_not_ge h4) (le_of_not_ge h5)
    · -- 0100 -> 0001 (p2: 1<->4, 2<->5)
      exact hp2 x (hsub x hx) (hsub _ hcur2) (runSub false false false true t1 (ih1 hmc1) hc1 (permAct cOxIdx2 x) hcur2 hdom2 h4 h5 h1 (le_of_not_ge h2))
    · -- 0101 -> 0101 (id)
      exact runSub false true false true t3 (ih3 hmc3) hc3 x hx hdom h1 (le_of_not_ge h2) h4 (le_of_not_ge h5)
    · -- 0110 -> 0110 (id)
      exact runSub false true true false t4 (ih4 hmc4) hc4 x hx hdom h1 (le_of_not_ge h2) (le_of_not_ge h4) h5
    · -- 0111 -> 0111 (id)
      exact runSub false true true true t5 (ih5 hmc5) hc5 x hx hdom h1 (le_of_not_ge h2) (le_of_not_ge h4) (le_of_not_ge h5)
    · -- 1000 -> 0001 (p3: 1<->5, 2<->4)
      exact hp3 x (hsub x hx) (hsub _ hcur3) (runSub false false false true t1 (ih1 hmc1) hc1 (permAct cOxIdx3 x) hcur3 hdom3 h5 h4 h2 (le_of_not_ge h1))
    · -- 1001 -> 0110 (p1: 1<->2, 4<->5)
      exact hp1 x (hsub x hx) (hsub _ hcur1) (runSub false true true false t4 (ih4 hmc4) hc4 (permAct cOxIdx1 x) hcur1 hdom1 h2 (le_of_not_ge h1) (le_of_not_ge h5) h4)
    · -- 1010 -> 0101 (p1: 1<->2, 4<->5)
      exact hp1 x (hsub x hx) (hsub _ hcur1) (runSub false true false true t3 (ih3 hmc3) hc3 (permAct cOxIdx1 x) hcur1 hdom1 h2 (le_of_not_ge h1) h5 (le_of_not_ge h4))
    · -- 1011 -> 0111 (p1: 1<->2, 4<->5)
      exact hp1 x (hsub x hx) (hsub _ hcur1) (runSub false true true true t5 (ih5 hmc5) hc5 (permAct cOxIdx1 x) hcur1 hdom1 h2 (le_of_not_ge h1) (le_of_not_ge h5) (le_of_not_ge h4))
    · -- 1100 -> 0011 (p2: 1<->4, 2<->5)
      exact hp2 x (hsub x hx) (hsub _ hcur2) (runSub false false true true t2 (ih2 hmc2) hc2 (permAct cOxIdx2 x) hcur2 hdom2 h4 h5 (le_of_not_ge h1) (le_of_not_ge h2))
    · -- 1101 -> 0111 (p2: 1<->4, 2<->5)
      exact hp2 x (hsub x hx) (hsub _ hcur2) (runSub false true true true t5 (ih5 hmc5) hc5 (permAct cOxIdx2 x) hcur2 hdom2 h4 (le_of_not_ge h5) (le_of_not_ge h1) (le_of_not_ge h2))
    · -- 1110 -> 0111 (p3: 1<->5, 2<->4)
      exact hp3 x (hsub x hx) (hsub _ hcur3) (runSub false true true true t5 (ih5 hmc5) hc5 (permAct cOxIdx3 x) hcur3 hdom3 h5 (le_of_not_ge h4) (le_of_not_ge h2) (le_of_not_ge h1))
    · -- 1111 -> 1111 (id)
      exact runSub true true true true t6 (ih6 hmc6) hc6 x hx hdom (le_of_not_ge h1) (le_of_not_ge h2) (le_of_not_ge h4) (le_of_not_ge h5)
  | z2Split mode t00 t01 t11 ih00 ih01 ih11 =>
    intro hmc cur hsub hbdom hchk x hx hdom
    have hmc00 : allowMC = true ∨ restTreeNoMonoConcave t00 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.1)
    have hmc01 : allowMC = true ∨ restTreeNoMonoConcave t01 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.2)
    have hmc11 : allowMC = true ∨ restTreeNoMonoConcave t11 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.2)
    unfold checkRestTreeFlat56 at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨hallow, hv⟩, hpsym⟩, hc00⟩, hc01⟩, hc11⟩ := hchk
    have hp_goal : ∀ y, (tBox root).mem y → (tBox root).mem (permAct mode.perm y) →
        Goal (permAct mode.perm y) → Goal y := by
      cases symGrp <;> cases mode <;> simp [Z2SplitMode.allowedIn] at hallow <;>
        simp [SymInvariantOn, Z2SplitMode.perm] at hsymInv ⊢ <;>
        first | exact hsymInv | exact hsymInv.1 | exact hsymInv.2.1 | exact hsymInv.2.2
    have hp_dom : ∀ y, RestCornerDom (permAct mode.perm y) → RestCornerDom y := by
      cases symGrp <;> cases mode <;> simp [Z2SplitMode.allowedIn] at hallow <;>
        simp [SymInvariant, Z2SplitMode.perm] at hdomInv ⊢ <;>
        first | exact hdomInv | exact hdomInv.1 | exact hdomInv.2.1 | exact hdomInv.2.2
    have hperm_invol : ∀ y, permAct mode.perm (permAct mode.perm y) = y := by
      intro y; funext i; cases mode <;> (fin_cases i <;> rfl)
    have hperm_a : mode.perm mode.pair.1 = mode.pair.2 := by cases mode <;> rfl
    have hperm_b : mode.perm mode.pair.2 = mode.pair.1 := by cases mode <;> rfl
    have hne_ab : mode.pair.1 ≠ mode.pair.2 := by cases mode <;> decide
    set ia := mode.pair.1; set ib := mode.pair.2
    set mR : ℝ := (qrToQ (qrMidRed (cur.lo ia) (cur.hi ia)) : ℝ)
    have runPair : ∀ (hiA hiB : Bool) (t : RestTree)
        (ih : ∀ cur', (∀ z, (tBox cur').mem z → (tBox root).mem z) → (cgs ≠ [] → RestBoxDom cur') →
          checkRestTreeFlat56 mkDags cgs ords symGrp cur' t = true → ∀ z, (tBox cur').mem z → (cgs ≠ [] → RestCornerDom z) →
          Goal z)
        (hc : checkRestTreeFlat56 mkDags cgs ords symGrp (boxSplitPair cur ia ib hiA hiB) t = true)
        (y : Fin 6 → ℝ) (hy_cur : (tBox cur).mem y) (hy_dom : cgs ≠ [] → RestCornerDom y)
        (hya : if hiA then mR ≤ y ia else y ia ≤ mR)
        (hyb : if hiB then mR ≤ y ib else y ib ≤ mR),
        Goal y := by
      intro hiA hiB t ih hc y hy_cur hy_dom hya hyb
      obtain ⟨hsub', hlo'⟩ := boxSplitPair_sub hv mode hpsym hiA hiB
      have hy_sub : (tBox (boxSplitPair cur ia ib hiA hiB)).mem y := by
        intro i; unfold boxSplitPair tBox; dsimp only
        by_cases h1 : i = ia
        · subst h1; simp only [beq_self_eq_true, ↓reduceIte, halfLo, halfHi]
          cases hiA <;> [exact ⟨(hy_cur ia).1, hya⟩; exact ⟨hya, (hy_cur ia).2⟩]
        · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : i = ib
          · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfLo, halfHi]
            cases hiB <;> [exact ⟨(hy_cur ib).1, hyb⟩; exact ⟨hyb, (hy_cur ib).2⟩]
          · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact hy_cur i
      exact ih (boxSplitPair cur ia ib hiA hiB) (fun z hz => hsub z (hsub' z hz))
        (fun hne => restBoxDom_mono (hbdom hne) hlo') hc y hy_sub hy_dom
    by_cases ha : x ia ≤ mR <;> by_cases hb : x ib ≤ mR
    · exact runPair false false t00 (ih00 hmc00) hc00 x hx hdom ha hb
    · exact runPair false true t01 (ih01 hmc01) hc01 x hx hdom ha (le_of_not_ge hb)
    · have hcur_p : (tBox cur).mem (permAct mode.perm x) := boxPermSymB_mem hpsym hx
      have hdom_p : cgs ≠ [] → RestCornerDom (permAct mode.perm x) := fun hne =>
        hp_dom (permAct mode.perm x) (by rw [hperm_invol]; exact hdom hne)
      have hpa : permAct mode.perm x ia = x ib := by unfold permAct; rw [hperm_a]
      have hpb : permAct mode.perm x ib = x ia := by unfold permAct; rw [hperm_b]
      exact hp_goal x (hsub x hx) (hsub _ hcur_p) (runPair false true t01 (ih01 hmc01) hc01 (permAct mode.perm x) hcur_p hdom_p
        (by rw [hpa]; exact hb) (by rw [hpb]; exact le_of_not_ge ha))
    · exact runPair true true t11 (ih11 hmc11) hc11 x hx hdom (le_of_not_ge ha) (le_of_not_ge hb)
  | monoPin dim toHi tags sqrts child ih =>
    intro hmc cur hsub hbdom hchk x hx hdom
    have hall : allowMC = true := hmc.resolve_right (by simp [restTreeNoMonoConcave])
    unfold checkRestTreeFlat56 at hchk
    cases mkDags with
    | nil => cases hchk
    | cons mk rest =>
      cases rest with
      | cons _ _ => cases hchk
      | nil =>
        cases cgs with
        | cons _ _ => cases hchk
        | nil =>
          cases ords with
          | cons _ _ => cases hchk
          | nil =>
            dsimp only at hchk
            split at hchk
            · rename_i hmstep
              cases Fs with
              | nil => simp at hlen
              | cons F restF =>
                cases restF with
                | cons _ _ => simp at hlen
                | nil =>
                  obtain ⟨hvoc, hev⟩ := hspec 0 mk F rfl rfl
                  unfold checkRestMonoStepFlat56 at hmstep
                  cases hv : boxValidB cur.lo cur.hi with
                  | false => rw [hv] at hmstep; cases hmstep
                  | true =>
                    rw [hv] at hmstep; dsimp only at hmstep
                    cases hr : sEvalRoot56 true oxLit7S56 (mkSBox56 cur) (mk tags sqrts) with
                    | none => rw [hr] at hmstep; cases hmstep
                    | some r =>
                      rw [hr] at hmstep
                      have hne : mk tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
                      obtain ⟨ff, fs, hfold, hff⟩ := hev tags sqrts hne
                      rw [foldI_evalOxFunI_eq_foldV2] at hfold
                      obtain ⟨hAE, hinv⟩ := V2Sound.sEvalRoot56_invPos_sound (V2Sound.mkSBox56_ok hv) oxLit7S56_sound hfold hr
                      have hle := sCheckMonoDir56_sound hv hAE dim toHi hmstep x hx
                      set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ))
                      have hx' : (tBox (boxPinFace cur dim toHi)).mem x' := boxPinFace_mem_r hx dim toHi
                      obtain ⟨hsubP, hloP⟩ := boxPinFace_sub_r hv dim toHi
                      have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
                        fun y hy => hsub y (hsubP y hy)
                      have hgoal' := ih (Or.inl hall) (boxPinFace cur dim toHi) hsub' (fun hne => absurd rfl hne) hchk x' hx' (fun hne => absurd rfl hne)
                      have hact0 : ∀ z, RestTreeActive [] [] z := fun _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
                      have h1 := hff x' (hsub' x' hx') (hact0 x') (fun m hm hop f hf => hinv m hm hop f hf x' (hsubP x' hx'))
                      have h2 := hff x (hsub x hx) (hact0 x) (fun m hm hop f hf => hinv m hm hop f hf x hx)
                      exact hmono hall F x x' rfl rfl rfl (hsub x hx) (hsub' x' hx') (by linarith) hgoal'
            · cases hchk
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    intro hmc cur hsub hbdom hchk x hx hdom
    have hall : allowMC = true := hmc.resolve_right (by simp [restTreeNoMonoConcave])
    unfold checkRestTreeFlat56 at hchk
    cases mkDags with
    | nil => cases hchk
    | cons mk rest =>
      cases rest with
      | cons _ _ => cases hchk
      | nil =>
        cases cgs with
        | cons _ _ => cases hchk
        | nil =>
          cases ords with
          | cons _ _ => cases hchk
          | nil =>
            dsimp only at hchk
            split at hchk
            · rename_i hcstep
              rw [Bool.and_eq_true] at hchk
              obtain ⟨hchkLo, hchkHi⟩ := hchk
              cases Fs with
              | nil => simp at hlen
              | cons F restF =>
                cases restF with
                | cons _ _ => simp at hlen
                | nil =>
                  obtain ⟨hvoc, hev⟩ := hspec 0 mk F rfl rfl
                  unfold checkRestConcaveStepFlat56 at hcstep
                  split at hcstep
                  · rename_i hv
                    cases hr : pEvalOxRootFlat56 (mkFlatBox56 cur) (mk tags sqrts) with
                    | none => simp [hr] at hcstep
                    | some r =>
                      simp only [hr] at hcstep
                      have hne : mk tags sqrts ≠ [] := pEvalOxRootFlat56_ne_nil hr
                      obtain ⟨ff, fs, hfold, hff⟩ := hev tags sqrts hne
                      obtain ⟨hAE, hinv⟩ := pEvalOxRootFlat56_sound hv hfold hr
                      have hmin := pCheckConcave56_sound hv hAE dim hcstep x hx
                      set xLo := Function.update x dim (qrToQ (cur.lo dim) : ℝ)
                      set xHi := Function.update x dim (qrToQ (cur.hi dim) : ℝ)
                      have hxLo : (tBox (boxPinFace cur dim false)).mem xLo := boxPinFace_mem_r hx dim false
                      have hxHi : (tBox (boxPinFace cur dim true)).mem xHi := boxPinFace_mem_r hx dim true
                      obtain ⟨hsubLoP, _⟩ := boxPinFace_sub_r hv dim false
                      obtain ⟨hsubHiP, _⟩ := boxPinFace_sub_r hv dim true
                      have hgLo := ihLo (Or.inl hall) (boxPinFace cur dim false) (fun y hy => hsub y (hsubLoP y hy))
                        (fun hne => absurd rfl hne) hchkLo xLo hxLo (fun hne => absurd rfl hne)
                      have hgHi := ihHi (Or.inl hall) (boxPinFace cur dim true) (fun y hy => hsub y (hsubHiP y hy))
                        (fun hne => absurd rfl hne) hchkHi xHi hxHi (fun hne => absurd rfl hne)
                      have hact0 : ∀ z, RestTreeActive [] [] z := fun _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
                      have h1 := hff xLo (hsub xLo (hsubLoP xLo hxLo)) (hact0 xLo) (hinv xLo (hsubLoP xLo hxLo))
                      have h2 := hff xHi (hsub xHi (hsubHiP xHi hxHi)) (hact0 xHi) (hinv xHi (hsubHiP xHi hxHi))
                      have h3 := hff x (hsub x hx) (hact0 x) (hinv x hx)
                      rcases le_total (ff xLo) (ff xHi) with hle | hle
                      · exact hmono hall F x xLo rfl rfl rfl (hsub x hx) (hsub xLo (hsubLoP xLo hxLo))
                          (by rw [← h1, ← h3]; exact le_trans (by rwa [min_eq_left hle] at hmin) le_rfl) hgLo
                      · exact hmono hall F x xHi rfl rfl rfl (hsub x hx) (hsub xHi (hsubHiP xHi hxHi))
                          (by rw [← h2, ← h3]; exact le_trans (by rwa [min_eq_right hle] at hmin) le_rfl) hgHi
                  · cases hcstep
            · cases hchk

/-- Backward-compatible `checkRestTreeFlat56_sound_goal` wrapper (`allowMC = true`). -/
theorem checkRestTreeFlat56_sound_goal
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (Goal : (Fin 6 → ℝ) → Prop)
    (hlen : mkDags.length = Fs.length)
    (hGoal : ∀ x, (tBox root).mem x → RestTreeGoal Fs cgs ords x → Goal x)
    (hsymInv : SymInvariantOn symGrp (tBox root).mem Goal)
    (hdomInv : SymInvariant symGrp RestCornerDom)
    (hmono : ∀ F x y, Fs = [F] → cgs = [] → ords = [] →
      (tBox root).mem x → (tBox root).mem y → F y ≤ F x → Goal y → Goal x)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalOxFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
            InvPosCond (mk tags sqrts) (ff :: fs) x → ff x = F x))) :
    ∀ (tree : RestTree) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      (cgs ≠ [] → RestBoxDom cur) →
      checkRestTreeFlat56 mkDags cgs ords symGrp cur tree = true →
      ∀ x, (tBox cur).mem x → (cgs ≠ [] → RestCornerDom x) →
        Goal x :=
  fun tree => checkRestTreeFlat56_sound_goal_ex true mkDags Fs cgs ords symGrp root Goal hlen
    hGoal hsymInv hdomInv (fun _ => hmono) hspec tree (Or.inl rfl)

/-- No-`monoPin`/no-`concaveSplit` variant of `checkRestTreeFlat56_sound_goal`. -/
theorem checkRestTreeFlat56_sound_goal_noMC
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (Goal : (Fin 6 → ℝ) → Prop)
    (hlen : mkDags.length = Fs.length)
    (hGoal : ∀ x, (tBox root).mem x → RestTreeGoal Fs cgs ords x → Goal x)
    (hsymInv : SymInvariantOn symGrp (tBox root).mem Goal)
    (hdomInv : SymInvariant symGrp RestCornerDom)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalOxFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
            InvPosCond (mk tags sqrts) (ff :: fs) x → ff x = F x)))
    (tree : RestTree) (hnoMC : restTreeNoMonoConcave tree = true) (cur : CBox6) :
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      (cgs ≠ [] → RestBoxDom cur) →
      checkRestTreeFlat56 mkDags cgs ords symGrp cur tree = true →
      ∀ x, (tBox cur).mem x → (cgs ≠ [] → RestCornerDom x) →
        Goal x :=
  checkRestTreeFlat56_sound_goal_ex false mkDags Fs cgs ords symGrp root Goal hlen
    hGoal hsymInv hdomInv (fun h => by cases h) hspec tree (Or.inr hnoMC) cur

/-- **Master `RestTree` Soundness Theorem** (all 11 constructors, arbitrary `V4`/`Z2` symmetries,
corner guards, order guards, `k2t`/`quad`/`dualChol`/`disj`/`monoPin`/`concaveSplit`!). -/
theorem checkRestTreeFlat56_sound
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (hlen : mkDags.length = Fs.length)
    (hsymInv : SymInvariant symGrp (RestTreeGoal Fs cgs ords))
    (hdomInv : SymInvariant symGrp RestCornerDom)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalOxFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
            InvPosCond (mk tags sqrts) (ff :: fs) x → ff x = F x))) :
    ∀ (tree : RestTree) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      (cgs ≠ [] → RestBoxDom cur) →
      checkRestTreeFlat56 mkDags cgs ords symGrp cur tree = true →
      ∀ x, (tBox cur).mem x → (cgs ≠ [] → RestCornerDom x) →
        RestTreeGoal Fs cgs ords x := by
  refine checkRestTreeFlat56_sound_goal mkDags Fs cgs ords symGrp root (RestTreeGoal Fs cgs ords)
    hlen (fun _ _ h => h) hsymInv.toOn hdomInv ?_ hspec
  intro F x y hFs hcgs hords _ _ hle hy
  subst hFs; subst hcgs; subst hords
  rcases hy with ⟨F', hF', hpos⟩ | ⟨_, hcg, _⟩ | ⟨_, hp, _⟩
  · simp only [List.mem_singleton] at hF'; subst hF'
    exact Or.inl ⟨F', List.mem_singleton.mpr rfl, lt_of_lt_of_le hpos hle⟩
  · cases hcg
  · cases hp


end Kepler.Nli.Engines.RestCompact
