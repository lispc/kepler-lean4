/-
Kepler.Nli.Engines.LpCompact.FlatCoreSound — Mathlib-side Soundness for `LpCompact.FlatCore`.

Re-exports `Kepler.Nli.Engines.LpCompact.FlatCoreSoundBase` (`fqiMem`, `fPi2_mem..fSqrt8_mem`)
and `Kepler.Nli.Engines.LpCompact.FlatCoreNatLeafSound` (direct pure-`Nat` `SI` leaf soundness
for `sCheckQuadCert56`, `sCheckDualChol56`, `sCheckMonoDir56`), and proves
`lpLit7S56_sound`, `checkLpTreeFlat56_sound`, and `checkLpTreeFlat56_single_sound`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCoreSoundBase
public import Kepler.Nli.Engines.LpCompact.FlatCoreNatLeafSound

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI (idxGetG nthOptG)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB boxSplitLeft boxSplitRight
  tBox qrToQ qrToQ_def qrVal qrVal_le qrVal_lt qrMid_toQ qrRad_toQ FoldI
  atanPolyQ atanCoefQ atanPolyQ_cast atanPoly10_le_arctan arctan_le_atanPoly9
  pqiMem pqiMem_pPi2 pqiMem_pPi4 pi_bounds_real sol0_bounds_real)
open FlatCoreSoundAux

set_option autoImplicit false

/-- Tag-7 real-number literal table matching `evalLpFun` / `lpLit7S56`. -/
noncomputable def lpEvalLit7V2 (nd : OxI.NNode 6) : Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.a with
  | 0 => some (fun _ => Real.pi / 2)
  | 1 => some (fun _ => Real.pi / 4)
  | 2 => some (fun _ => Real.pi)
  | 3 => some (fun _ => sol0)
  | 4 => some (fun _ => const1)
  | 5 => some (fun _ => (25 / 13 : ℝ) * const1)
  | 6 => some (fun _ => Real.sqrt 8)
  | _ => none

theorem foldI_evalLpFunI_eq_foldV2 :
    ∀ (nodes : List (OxI.NNode 6)) (acc : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI nodes acc = V2Sound.foldV2 lpEvalLit7V2 nodes acc
  | [], _ => rfl
  | nd :: rest, acc => by
      have hstep : evalLpFunI acc nd = V2Sound.evalV2Fun lpEvalLit7V2 acc nd := by
        rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
        match op with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 11 | 8 | 9 | 10 | _ + 12 => rfl
      simp only [FoldI, V2Sound.foldV2, hstep]
      cases V2Sound.evalV2Fun lpEvalLit7V2 acc nd with
      | none => rfl
      | some f => exact foldI_evalLpFunI_eq_foldV2 rest (f :: acc)

private theorem pS56_eq_pSNat56_R : (pS56 : ℝ) = (pSNat56 : ℝ) := by norm_num [pS56, pSNat56]

private theorem siMem_pos_of_fqiMem {lo hi : Nat} {v : ℝ} (h : fqiMem ⟨lo, hi⟩ v) :
    V2Sound.siMem (.pos lo hi) v := by
  unfold fqiMem at h; rw [pS56_eq_pSNat56_R] at h
  simpa [V2Sound.siMem] using h

theorem lpLit7S56_sound {box : SBox56} {b : CBox6}
    (nd : OxI.NNode 6) (R : SJet56) (fr : (Fin 6 → ℝ) → ℝ)
    (hR : lpLit7S56 nd = some R) (hF : lpEvalLit7V2 nd = some fr) :
    V2Sound.SActiveEncl box b fr R := by
  rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
  unfold lpLit7S56 at hR; unfold lpEvalLit7V2 at hF; dsimp only at hR hF
  match a with
  | 0 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fPi2_mem)
  | 1 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fPi4_mem)
  | 2 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fPi_mem)
  | 3 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fSol0_mem)
  | 4 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fConst1_mem)
  | 5 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fRhoSlope_mem)
  | 6 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (siMem_pos_of_fqiMem fSqrt8_mem)
  | _ + 7 => cases hR


theorem sCheckMonoDir56_sound {b : CBox6} {root : SJet56} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : boxValidB b.lo b.hi = true) (h : V2Sound.SActiveEncl (mkSBox56 b) b ff root)
    (dim : Fin 6) (toHi : Bool)
    (hok : sCheckMonoDir56 (mkSBox56 b) root dim toHi = true) :
    ∀ x, (tBox b).mem x →
      ff (Function.update x dim (if toHi then (qrToQ (b.hi dim) : ℝ) else (qrToQ (b.lo dim) : ℝ))) ≤ ff x := by
  intro x hx
  have hle := sCheckMonoDir56_sound_v2 hv h dim toHi hok x hx
  rwa [show V2Sound.qrToQ = qrToQ from funext fun q => by rw [qrToQ_def]; rfl] at hle

/-! ## 7. Master Recursive `checkLpTreeFlat56_sound` & `checkLpTreeFlat56_single_sound` -/

private theorem checkLpLeafFlat56_sound
    (mkNodes : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (root cur : CBox6) (leaf : LpTreeL2Plus)
    (heval : ∀ tags sqrts, mkNodes tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkNodes tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = F x))
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (hchk : checkLpLeafFlat56 mkNodes cur leaf = true) :
    ∀ x, (tBox cur).mem x → 0 < F x := by
  intro x hx
  cases leaf with
  | k2t tags sqrts =>
    unfold checkLpLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        rw [foldI_evalLpFunI_eq_foldV2] at hfold
        have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
        rw [← hff x (hsub x hx)]; exact V2Sound.sSlackOk56_pos (V2Sound.mkSBox56_ok hv) hAE hchk x hx
  | quad tags sqrts =>
    unfold checkLpLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        rw [foldI_evalLpFunI_eq_foldV2] at hfold
        have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
        rw [← hff x (hsub x hx)]; exact sCheckQuadCert56_pos hv hAE hchk x hx
  | dualChol tags sqrts lam =>
    unfold checkLpLeafFlat56 at hchk
    cases hv : boxValidB cur.lo cur.hi with
    | false => rw [hv] at hchk; cases hchk
    | true =>
      rw [hv] at hchk; dsimp only at hchk
      cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mkNodes tags sqrts) with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        have hne : mkNodes tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        rw [foldI_evalLpFunI_eq_foldV2] at hfold
        have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
        rw [← hff x (hsub x hx)]; exact sCheckDualChol56_pos hv hAE lam hchk x hx
  | disj _ _ | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ | guardPrune =>
    simp [checkLpLeafFlat56] at hchk

private theorem f56_boxPinFace_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem
      (Function.update x d (if toHi then (qrToQ (b.hi d) : ℝ) else (qrToQ (b.lo d) : ℝ))) := by
  intro i; unfold boxPinFace tBox
  by_cases h : i = d
  · subst h; cases toHi <;> (simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]; exact ⟨le_rfl, le_rfl⟩)
  · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hx i

private theorem f56_boxPinFace_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true) (d : Fin 6) (toHi : Bool) :
    ∀ x, (tBox (boxPinFace b d toHi)).mem x → (tBox b).mem x := by
  intro x hx i
  have hxi := hx i
  dsimp only [boxPinFace, tBox] at hxi; dsimp only [tBox]
  by_cases h : i = d
  · subst h
    have hle := boxValid_le hv i
    cases toHi
    · simp only [Bool.false_eq_true, ↓reduceIte] at hxi; exact ⟨hxi.1, le_trans hxi.2 hle⟩
    · simp only [↓reduceIte] at hxi; exact ⟨le_trans hle hxi.1, hxi.2⟩
  · simp only [h, ↓reduceIte] at hxi; exact hxi

private theorem f56_symPairs_update_lo {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : v ≤ x d) :
    ∀ p ∈ symPairs.filter (fun p => p.2 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp
  simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1
  rw [Function.update_of_ne hp.2]
  by_cases h1 : p.1 = d
  · subst h1; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h1]; exact hbase

private theorem f56_symPairs_update_hi {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : x d ≤ v) :
    ∀ p ∈ symPairs.filter (fun p => p.1 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp
  simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1
  rw [Function.update_of_ne hp.2]
  by_cases h2 : p.2 = d
  · subst h2; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h2]; exact hbase

/-- **Master Multi-DAG `Flat56` Cover Tree Soundness** (EXACT 1-word drop-in swap for
`checkLpTreeL2Plus_sound`!). -/
theorem checkLpTreeFlat56_sound
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (guard : Option LpGuard)
    (root : CBox6)
    (hlen : mkDags.length = Fs.length)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → ff x = F x))) :
    ∀ (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkLpTreeFlat56 mkDags guard symPairs cur tree = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
        ∃ F ∈ Fs, 0 < F x := by
  have hlookup : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)),
      mkDags[idx]? = some mk → ∃ F, Fs[idx]? = some F ∧ F ∈ Fs := by
    intro idx mk hmk
    have hlt : idx < mkDags.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmk; cases hmk
    have hltF : idx < Fs.length := by omega
    refine ⟨Fs[idx], List.getElem?_eq_getElem hltF, List.getElem_mem hltF⟩
  intro tree
  induction tree with
  | k2t tags sqrts =>
    intro symPairs cur hsub hchk x hx _ _
    unfold checkLpTreeFlat56 at hchk
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      obtain ⟨_, hev⟩ := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, checkLpLeafFlat56_sound mk F root cur _ hev hsub hchk x hx⟩
  | quad tags sqrts =>
    intro symPairs cur hsub hchk x hx _ _
    unfold checkLpTreeFlat56 at hchk
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      obtain ⟨_, hev⟩ := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, checkLpLeafFlat56_sound mk F root cur _ hev hsub hchk x hx⟩
  | dualChol tags sqrts lam =>
    intro symPairs cur hsub hchk x hx _ _
    unfold checkLpTreeFlat56 at hchk
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      obtain ⟨_, hev⟩ := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, checkLpLeafFlat56_sound mk F root cur _ hev hsub hchk x hx⟩
  | disj dagIdx leaf _ =>
    intro symPairs cur hsub hchk x hx _ _
    unfold checkLpTreeFlat56 at hchk
    cases hmk : mkDags[dagIdx]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup dagIdx mk hmk
      obtain ⟨_, hev⟩ := hspec dagIdx mk F hmk hF
      exact ⟨F, hFmem, checkLpLeafFlat56_sound mk F root cur leaf hev hsub hchk x hx⟩
  | bisect dim cut l r ihl ihr =>
    intro symPairs cur hsub hchk x hx hsym hact
    unfold checkLpTreeFlat56 at hchk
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
      exact ihl symPairs (boxSplitLeft cur dim cut) hsubL hchkL x hxL hsym hact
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
      exact ihr symPairs (boxSplitRight cur dim cut) hsubR hchkR x hxR hsym hact
  | monoPin dim toHi tags sqrts child ih =>
    intro symPairs cur hsub hchk x hx hsym hact
    unfold checkLpTreeFlat56 at hchk
    cases mkDags with
    | nil => cases hchk
    | cons mk rest =>
      cases rest with
      | cons _ _ => cases hchk
      | nil =>
        dsimp only at hchk
        split at hchk
        · rename_i hstep
          rw [Bool.and_eq_true] at hstep
          obtain ⟨hgsafe, hmstep⟩ := hstep
          cases Fs with
          | nil => simp at hlen
          | cons F restF =>
            cases restF with
            | cons _ _ => simp at hlen
            | nil =>
              obtain ⟨_, hev⟩ := hspec 0 mk F rfl rfl
              unfold checkMonoStepFlat56 at hmstep
              cases hv : boxValidB cur.lo cur.hi with
              | false => simp [hv] at hmstep
              | true =>
                simp only [hv, ↓reduceIte] at hmstep
                cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mk tags sqrts) with
                | none => rw [hr] at hmstep; cases hmstep
                | some r =>
                  rw [hr] at hmstep
                  have hne : mk tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
                  obtain ⟨ff, fs, hfold, hff⟩ := hev tags sqrts hne
                  rw [foldI_evalLpFunI_eq_foldV2] at hfold
                  have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
                  have hle := sCheckMonoDir56_sound hv hAE dim toHi hmstep x hx
                  set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ))
                  have hx' : (tBox (boxPinFace cur dim toHi)).mem x' := f56_boxPinFace_mem hx dim toHi
                  have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
                    fun y hy => hsub y (f56_boxPinFace_sub hv dim toHi y hy)
                  set nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
                  have hsym' : ∀ p ∈ nsp, x' p.1 ≤ x' p.2 := by
                    cases toHi
                    · simp only [nsp, Bool.false_eq_true, ↓reduceIte] at x' ⊢; exact f56_symPairs_update_lo hsym dim (hx dim).1
                    · simp only [nsp, ↓reduceIte] at x' ⊢; exact f56_symPairs_update_hi hsym dim (hx dim).2
                  have hact' : guardActive guard x' := guardMonoSafeB_sound guard cur dim toHi x hx hact hgsafe
                  obtain ⟨F', hF'mem, hF'pos⟩ := ih nsp (boxPinFace cur dim toHi) hsub' hchk x' hx' hsym' hact'
                  simp only [List.mem_singleton] at hF'mem; subst hF'mem
                  have h1 := hff x' (hsub' x' hx'); have h2 := hff x (hsub x hx)
                  exact ⟨F', List.mem_singleton.mpr rfl, by linarith⟩
        · cases hchk
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    intro symPairs cur hsub hchk x hx hsym hact
    unfold checkLpTreeFlat56 at hchk
    cases mkDags with
    | nil => cases hchk
    | cons mk rest =>
      cases rest with
      | cons _ _ => cases hchk
      | nil =>
        dsimp only at hchk
        split at hchk
        · rename_i hstep
          rw [Bool.and_eq_true] at hstep hchk
          obtain ⟨hgsafe, hcstep⟩ := hstep
          obtain ⟨hchkLo, hchkHi⟩ := hchk
          cases Fs with
          | nil => simp at hlen
          | cons F restF =>
            cases restF with
            | cons _ _ => simp at hlen
            | nil =>
              obtain ⟨_, hev⟩ := hspec 0 mk F rfl rfl
              unfold checkConcaveStepFlat56 at hcstep
              cases hv : boxValidB cur.lo cur.hi with
              | false => simp [hv] at hcstep
              | true =>
                simp only [hv, ↓reduceIte] at hcstep
                cases hr : sEvalRoot56 false lpLit7S56 (mkSBox56 cur) (mk tags sqrts) with
                | none => rw [hr] at hcstep; cases hcstep
                | some r =>
                  rw [hr] at hcstep
                  have hne : mk tags sqrts ≠ [] := V2Sound.sEvalRoot56_ne_nil hr
                  obtain ⟨ff, fs, hfold, hff⟩ := hev tags sqrts hne
                  rw [foldI_evalLpFunI_eq_foldV2] at hfold
                  have hAE := V2Sound.sEvalRoot56_sound (V2Sound.mkSBox56_ok hv) lpLit7S56_sound hfold hr
                  have hmin := V2Sound.sCheckConcave56_sound hAE dim hcstep x hx
                  rw [show V2Sound.qrToQ = qrToQ from funext fun q => by rw [qrToQ_def]; rfl] at hmin
                  set xLo := Function.update x dim (qrToQ (cur.lo dim) : ℝ)
                  set xHi := Function.update x dim (qrToQ (cur.hi dim) : ℝ)
                  have hxLo : (tBox (boxPinFace cur dim false)).mem xLo := f56_boxPinFace_mem hx dim false
                  have hxHi : (tBox (boxPinFace cur dim true)).mem xHi := f56_boxPinFace_mem hx dim true
                  have hsubLo : ∀ y, (tBox (boxPinFace cur dim false)).mem y → (tBox root).mem y :=
                    fun y hy => hsub y (f56_boxPinFace_sub hv dim false y hy)
                  have hsubHi : ∀ y, (tBox (boxPinFace cur dim true)).mem y → (tBox root).mem y :=
                    fun y hy => hsub y (f56_boxPinFace_sub hv dim true y hy)
                  have hactLo : guardActive guard xLo := guardConcSafeB_sound guard cur dim false x hx hact hgsafe
                  have hactHi : guardActive guard xHi := guardConcSafeB_sound guard cur dim true x hx hact hgsafe
                  obtain ⟨FLo, hFLoMem, hFLoPos⟩ := ihLo (symPairs.filter (fun p => p.2 != dim))
                    (boxPinFace cur dim false) hsubLo hchkLo xLo hxLo (f56_symPairs_update_lo hsym dim (hx dim).1) hactLo
                  obtain ⟨FHi, hFHiMem, hFHiPos⟩ := ihHi (symPairs.filter (fun p => p.1 != dim))
                    (boxPinFace cur dim true) hsubHi hchkHi xHi hxHi (f56_symPairs_update_hi hsym dim (hx dim).2) hactHi
                  simp only [List.mem_singleton] at hFLoMem hFHiMem
                  subst hFLoMem; subst hFHiMem
                  have h1 := hff xLo (hsubLo xLo hxLo); have h2 := hff xHi (hsubHi xHi hxHi); have h3 := hff x (hsub x hx)
                  have hltmin : 0 < min (ff xLo) (ff xHi) := lt_min (by linarith) (by linarith)
                  exact ⟨FHi, List.mem_singleton.mpr rfl, by linarith⟩
        · cases hchk
  | symPrune a b =>
    intro symPairs cur _ hchk x hx hsym _
    unfold checkLpTreeFlat56 at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hmem, hlt⟩ := hchk
    unfold memSymPair at hmem
    obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hmem
    rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b := by simpa using hp_eq.2
    have hxy : x a ≤ x b := by rw [← ha, ← hb]; exact hsym p hp_mem
    have hltR : (qrToQ (cur.hi b) : ℝ) < (qrToQ (cur.lo a) : ℝ) := by
      exact_mod_cast (qrVal_lt _ _).mp (hlt)
    have hxa : (qrToQ (cur.lo a) : ℝ) ≤ x a := (hx a).1
    have hxb : x b ≤ (qrToQ (cur.hi b) : ℝ) := (hx b).2
    linarith
  | guardPrune =>
    intro symPairs cur _ hchk x hx _ hact
    unfold checkLpTreeFlat56 at hchk
    cases guard with
    | none => cases hchk
    | some g =>
      rw [Bool.and_eq_true] at hchk
      have hpos := guardPrunedB_sound g cur x hx hchk.2
      simp only [guardActive] at hact
      linarith

/-- Single-DAG convenience corollary of `checkLpTreeFlat56_sound` (EXACT 1-word drop-in swap
for `checkLpTreeL2Plus_single_sound`!). -/
theorem checkLpTreeFlat56_single_sound
    (mkNodes : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (guard : Option LpGuard) (root : CBox6)
    (hvocab : ∀ tags sqrts nd, nd ∈ mkNodes tags sqrts → nd.op ≤ 7 ∨ nd.op = 11)
    (heval : ∀ tags sqrts, mkNodes tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkNodes tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = F x))
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mkNodes] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x → 0 < F x := by
  intro x hx hsym hact
  have hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (G : (Fin 6 → ℝ) → ℝ),
      [mkNodes][idx]? = some mk → [F][idx]? = some G →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ y, (tBox root).mem y → ff y = G y)) := by
    intro idx mk G h1 h2
    cases idx with
    | zero => simp at h1 h2; subst h1; subst h2; exact ⟨hvocab, heval⟩
    | succ k => simp at h1
  obtain ⟨G, hGmem, hGpos⟩ :=
    checkLpTreeFlat56_sound [mkNodes] [F] guard root rfl hspec tree symPairs root (fun _ h => h) hchk x hx hsym hact
  simp only [List.mem_singleton] at hGmem; subst hGmem; exact hGpos

end Kepler.Nli.Engines.LpCompact
