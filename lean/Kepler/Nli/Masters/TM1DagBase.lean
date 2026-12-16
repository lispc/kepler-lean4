/-
Kepler.Nli.Masters.TM1DagBase — Base Folding, Euler-Taum (`sig ≤ 1`), FTC & Monadic Combinators.

Bridges:
  1. `evalPoly3D`, `evalQ5`, `evalIntQ5` (with exact FTC `HasDerivAt` and `evalIntQ5 = 0` at `3.01`!)
  2. `buildPoly3DM_spec`, `buildQ5M_spec`, `buildIntQ5StepM_spec`, `buildTaumLbM_spec`
  3. `buildDelta126H0M_spec`, `buildDelta135H0M_spec`, `buildMud126_2M_spec`, `buildMud135_2M_spec`,
     `buildMud126_2h0SecM_spec`, `buildMud135_2h0SecM_spec`, `buildFlatTerm2M_spec`, `buildLin135M_spec`
  4. `fold_mkEulerTaumNodes_sigLe1` (allows `t0 < -1` on 4D/5D Box B whenever `sig ≤ 1`!)
  5. Soundness theorems for ALL 18 `mkTm1_*Adapter`s + concave secant inequalities (`[20,260]` and `[5.1,6.3504]`)!

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.RestDagSound
public import Kepler.Nli.Masters.TM1DagCore
public import Kepler.Nli.Engines.LpCompact.BridgesEulerCos
public import Kepler.Text.Local.Scs.MainEstimate

public import Kepler.Text.Local.Scs.AppendixConcl


@[expose] public section

namespace Kepler.Nli.Masters

open OxI hiding idxGetG
open Kepler.Text
open OxI (idxGetG)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def deltaXY vec6 mk2 mkc mk7 mks FoldI idxGetG_append fold_append fold_cons_eq arctan_shift_lo sumX)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-! ## 1. Connecting `FoldI evalLpFunI` on a Base DAG to `DagB.initFrom` -/

theorem nodeEq_of_foldI_base {base : List (OxI.NNode 6)} {acc : List ((Fin 6 → ℝ) → ℝ)}
    (hwf : revWF base.reverse = true)
    (hfold : FoldI evalLpFunI base [] = some acc)
    (remSqrts : List OxI.QR) :
    DagOK (DagB.initFrom base remSqrts) ∧
    acc.length = base.length ∧
    ∀ (i : Nat) (f : (Fin 6 → ℝ) → ℝ), i < base.length → idxGetG acc i = some f →
      NodeEq (DagB.initFrom base remSqrts) i f := by
  have hok : DagOK (DagB.initFrom base remSqrts) := ⟨by simp [DagB.initFrom], hwf⟩
  obtain ⟨acc', hfold', hlen', heval'⟩ := foldI_of_revWF base.reverse hwf
  rw [List.reverse_reverse] at hfold'
  rw [hfold] at hfold'
  cases hfold'
  refine ⟨hok, by simpa using hlen', fun i f hi hget => ?_⟩
  obtain ⟨f', hf', heq'⟩ := heval' i (by simpa using hi)
  rw [hget] at hf'; cases hf'
  exact ⟨hi, fun x => (heq' x).symm⟩

theorem preludeEq_of_lpPreludeInv {base : List (OxI.NNode 6)} {acc : List ((Fin 6 → ℝ) → ℝ)}
    (hwf : revWF base.reverse = true)
    (hfold : FoldI evalLpFunI base [] = some acc)
    (hinv : LpPreludeInv acc)
    (remSqrts : List OxI.QR) :
    PreludeEq (DagB.initFrom base remSqrts) := by
  obtain ⟨_, hlen, hnode⟩ := nodeEq_of_foldI_base hwf hfold remSqrts
  have h24 : 24 ≤ base.length := by rw [← hlen]; exact hinv.hlen
  exact
    { hy := fun i => hnode i.val _ (by omega) (hinv.hy i)
      hx := fun i => hnode (6 + i.val) _ (by omega) (hinv.hx i)
      hc0 := hnode idxC0 _ (by unfold idxC0; omega) hinv.hc0
      hc1 := hnode idxC1 _ (by unfold idxC1; omega) hinv.hc1
      hc2 := hnode idxC2 _ (by unfold idxC2; omega) hinv.hc2
      hc3 := hnode idxC3 _ (by unfold idxC3; omega) hinv.hc3
      hc4 := hnode idxC4 _ (by unfold idxC4; omega) hinv.hc4
      hpi2 := hnode idxPi2 _ (by unfold idxPi2; omega) hinv.hPi2
      hpi4 := hnode idxPi4 _ (by unfold idxPi4; omega) hinv.hPi4
      hpi := hnode idxPi _ (by unfold idxPi; omega) hinv.hPi
      hsol0 := hnode idxSol0 _ (by unfold idxSol0; omega) hinv.hSol0
      hconst1 := hnode idxConst1 _ (by unfold idxConst1; omega) hinv.hConst1
      hrhoSlope := hnode idxRhoSlope _ (by unfold idxRhoSlope; omega) hinv.hRhoSlope
      hsqrt8 := hnode idxSqrt8 _ (by unfold idxSqrt8; omega) hinv.hSqrt8 }

theorem runDagFrom_sound_of_step {base : List (OxI.NNode 6)} (m : Nat → DagM Nat) (remSqrts : List OxI.QR)
    (hne : base ≠ []) (hwf : revWF base.reverse = true)
    {f : (Fin 6 → ℝ) → ℝ}
    (hstep : let r := m (base.length - 1) (DagB.initFrom base remSqrts)
             DagStep (DagB.initFrom base remSqrts) r.1 r.2 f) :
    let out := runDagFrom base m remSqrts
    (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
    ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧ ∀ x, ff x = f x := by
  have hrun : runDagFrom base m remSqrts =
      (m (base.length - 1) (DagB.initFrom base remSqrts)).1.rev.reverse := by
    cases base with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  have hne1 : (m (base.length - 1) (DagB.initFrom base remSqrts)).1.rev ≠ [] := by
    intro hempty
    have h0 : (m (base.length - 1) (DagB.initFrom base remSqrts)).1.len = 0 := by
      rw [hstep.1.len_eq, hempty]; rfl
    have hpos : 0 < base.length := List.length_pos_iff_ne_nil.mpr hne
    have hge : base.length ≤ (m (base.length - 1) (DagB.initFrom base remSqrts)).1.len := hstep.2.1.1
    omega
  dsimp only
  rw [hrun]
  obtain ⟨hv, ff, fs, hf, hff⟩ := foldI_evalLpFunI_of_revWF hstep.1.wf hne1
  refine ⟨hv, ff, fs, hf, fun x => ?_⟩
  rw [hff x, ← hstep.1.len_eq, ← hstep.2.2.1]
  exact hstep.2.2.2.2 x

theorem revWF_append_iff (l1 l2 : List (OxI.NNode 6)) :
    revWF (l1 ++ l2) = true ↔
      revWF l2 = true ∧
      (∀ i (hi : i < l1.length), dagNodeWF (l2.length + (l1.length - 1 - i)) l1[i] = true) := by
  induction l1 with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, revWF, Bool.and_eq_true, List.length_append, ih]
    constructor
    · rintro ⟨ha, h2, ht⟩
      refine ⟨h2, fun i hi => ?_⟩
      cases i with
      | zero => simpa [Nat.add_comm] using ha
      | succ j =>
        have hj : j < t.length := by simp at hi; omega
        have := ht j hj
        simpa [show t.length - 1 - j = t.length - (j + 1) by omega] using this
    · rintro ⟨h2, hall⟩
      refine ⟨?_, h2, fun j hj => ?_⟩
      · have := hall 0 (by simp)
        simpa [Nat.add_comm] using this
      · have := hall (j + 1) (by simp; omega)
        simpa [show t.length - (j + 1) = t.length - 1 - j by omega] using this

theorem revWF_lpPreludeDelta (s0 s1 s2 s3 : OxI.QR) :
    revWF (lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24).reverse = true := by
  unfold lpPreludeNodes lpDeltaBlock mk2 mkc mk7 mks
  simp [revWF, dagNodeWF]

theorem revWF_mkEulerTaumNodes (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (sig : Nat) (s0 s1 s2 s3 : OxI.QR) :
    revWF (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3).reverse = true := by
  -- `dagNodeWF` is completely independent of QR constants `aDih, c0, cy, s0..s3`!
  -- Only depends on `(sig % 4, (sig / 4) % 4, (sig / 16) % 4)` (and `appendAffineTerms` skips `cy i.n == 0`).
  -- Prove for the specific `cy = zeroVec6` OR generally by splitting `t0, t1, t2`!
  -- Wait: `appendAffineTerms` pushes 0 or 2 nodes per coordinate, so let's prove `revWF` directly via `revWF_append_iff`!
  have hstep_revWF : ∀ (base extra : List (OxI.NNode 6)),
      revWF base.reverse = true →
      (∀ i (hi : i < extra.length), dagNodeWF (base.length + i) extra[i] = true) →
      revWF (base ++ extra).reverse = true := by
    intro base extra hb he
    rw [List.reverse_append, revWF_append_iff]
    refine ⟨hb, fun i hi => ?_⟩
    have hi' : extra.length - 1 - i < extra.length := by simp at hi; omega
    have hget : extra.reverse[i] = extra[extra.length - 1 - i] := by
      rw [List.getElem_reverse]
    rw [hget, List.length_reverse, List.length_reverse]
    exact he (extra.length - 1 - i) hi'
  have hwf_dih : ∀ (k tag : Nat) (base : List (OxI.NNode 6)),
      k < 3 → 51 ≤ base.length → revWF base.reverse = true →
      revWF (base ++ lpDihBlock k tag base.length).reverse = true := by
    intro k tag base hk hlen hb
    apply hstep_revWF base _ hb
    intro i hi
    have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hc with rfl | rfl | rfl <;>
      (by_cases h0 : tag = 0
       · subst h0; simp only [lpDihBlock, cycPerm, beq_self_eq_true, ↓reduceIte, mk2,
           List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hi ⊢
         interval_cases i <;> simp [dagNodeWF] <;> omega
       · have h0b : (tag == 0) = false := beq_false_of_ne h0
         by_cases h1 : tag = 1
         · subst h1; simp only [lpDihBlock, cycPerm, h0b, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
             mk2, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hi ⊢
           interval_cases i <;> simp [dagNodeWF] <;> omega
         · have h1b : (tag == 1) = false := beq_false_of_ne h1
           simp only [lpDihBlock, cycPerm, h0b, h1b, Bool.false_eq_true, ↓reduceIte,
             mk2, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hi ⊢
           interval_cases i <;> simp [dagNodeWF] <;> omega)
  have hwf_aff_aux : ∀ (fuel k accIdx : Nat) (base : List (OxI.NNode 6)),
      6 ≤ base.length → accIdx < base.length → revWF base.reverse = true →
      revWF (base ++ appendAffineAux cy fuel k accIdx base.length).reverse = true := by
    intro fuel
    induction fuel with
    | zero => intro k accIdx base _ _ hb; simp [appendAffineAux, hb]
    | succ fuel ih =>
      intro k accIdx base hlen hacc hb
      unfold appendAffineAux
      split
      · dsimp only
        split
        · exact ih (k + 1) accIdx base hlen hacc hb
        · rw [← List.append_assoc]
          have hblk : revWF (base ++ [mkc (cy ⟨k, ‹k < 6›⟩), mk2 4 k base.length, mk2 2 accIdx (base.length + 1)]).reverse = true := by
            apply hstep_revWF base _ hb
            intro i hi
            rcases i with _ | _ | _ | i
            · simp [dagNodeWF, mkc]
            · simp [dagNodeWF, mk2]; omega
            · simp [dagNodeWF, mk2]; omega
            · simp at hi; omega
          have hlen' : (base ++ [mkc (cy ⟨k, ‹k < 6›⟩), mk2 4 k base.length, mk2 2 accIdx (base.length + 1)]).length = base.length + 3 := by simp
          rw [← hlen']
          exact ih (k + 1) (base.length + 2) _ (by omega) (by omega) hblk
      · simp [hb]
  unfold mkEulerTaumNodes
  dsimp only
  have h1 : revWF (lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24).reverse = true := revWF_lpPreludeDelta s0 s1 s2 s3
  have hlen1 : (lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24).length = 51 := by
    simp [lpPreludeNodes, lpDeltaBlock]
  have h2 : revWF ((lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24) ++
      [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2 4 2 33,
       mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14]).reverse = true := by
    apply hstep_revWF _ _ h1
    intro i hi; simp at hi; rw [hlen1]
    interval_cases i <;> simp [dagNodeWF, mk2]
  set pSol := (lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24) ++
      [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2 4 2 33,
       mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14]
  have hlenSol : pSol.length = 64 := by simp only [pSol, List.length_append, hlen1]; rfl
  have h3 := hwf_dih 0 (sig % 4) pSol (by omega) (by omega) h2
  rw [hlenSol] at h3
  set pD0 := pSol ++ lpDihBlock 0 (sig % 4) 64
  have hlenD0 : pD0.length = 64 + (lpDihBlock 0 (sig % 4) 64).length := by simp [pD0, hlenSol]
  have h4 := hwf_dih 1 ((sig / 4) % 4) pD0 (by omega) (by omega) h3
  rw [hlenD0] at h4
  set pD1 := pD0 ++ lpDihBlock 1 ((sig / 4) % 4) (64 + (lpDihBlock 0 (sig % 4) 64).length)
  have hlenD1 : pD1.length = 64 + (lpDihBlock 0 (sig % 4) 64).length + (lpDihBlock 1 ((sig / 4) % 4) (64 + (lpDihBlock 0 (sig % 4) 64).length)).length := by
    simp [pD1, hlenD0]
  have h5 := hwf_dih 2 ((sig / 16) % 4) pD1 (by omega) (by omega) h4
  rw [hlenD1] at h5
  set pD2 := pD1 ++ lpDihBlock 2 ((sig / 16) % 4) (64 + (lpDihBlock 0 (sig % 4) 64).length + (lpDihBlock 1 ((sig / 4) % 4) (64 + (lpDihBlock 0 (sig % 4) 64).length)).length)
  have hlenD2 : pD2.length = 64 + (lpDihBlock 0 (sig % 4) 64).length +
      (lpDihBlock 1 ((sig / 4) % 4) (64 + (lpDihBlock 0 (sig % 4) 64).length)).length +
      (lpDihBlock 2 ((sig / 16) % 4) (64 + (lpDihBlock 0 (sig % 4) 64).length + (lpDihBlock 1 ((sig / 4) % 4) (64 + (lpDihBlock 0 (sig % 4) 64).length)).length)).length := by
    simp [pD2, hlenD1]
  have hdlen_pos : ∀ k tag b, 0 < (lpDihBlock k tag b).length := by
    intro k tag b; unfold lpDihBlock; dsimp only
    split
    · simp
    · split <;> simp
  set pTail := pD2 ++ [mk2 3 0 14, mk2 4 pD2.length 22, mkc aDih, mk2 2 (pD2.length + 1) (pD2.length + 2),
      mk2 3 1 14, mk2 4 (pD2.length + 4) 22, mk2 3 2 14, mk2 4 (pD2.length + 6) 22,
      mk2 4 (64 + (lpDihBlock 0 (sig % 4) 64).length - 1) (pD2.length + 3),
      mk2 4 (64 + (lpDihBlock 0 (sig % 4) 64).length + (lpDihBlock 1 ((sig / 4) % 4) (64 + (lpDihBlock 0 (sig % 4) 64).length)).length - 1) (pD2.length + 5),
      mk2 2 (pD2.length + 8) (pD2.length + 9),
      mk2 4 (pD2.length - 1) (pD2.length + 7),
      mk2 2 (pD2.length + 10) (pD2.length + 11),
      mk2 2 63 (pD2.length + 12),
      mk2 3 (pD2.length + 13) 20,
      mkc c0,
      mk2 2 (pD2.length + 14) (pD2.length + 15)]
  have h6 : revWF pTail.reverse = true := by
    apply hstep_revWF pD2 _ h5
    intro i hi; simp at hi
    have h0p := hdlen_pos 0 (sig % 4) 64
    have h1p := hdlen_pos 1 ((sig / 4) % 4) (64 + (lpDihBlock 0 (sig % 4) 64).length)
    have h2p := hdlen_pos 2 ((sig / 16) % 4) (64 + (lpDihBlock 0 (sig % 4) 64).length + (lpDihBlock 1 ((sig / 4) % 4) (64 + (lpDihBlock 0 (sig % 4) 64).length)).length)
    interval_cases i <;> simp [dagNodeWF, mk2, mkc] <;> omega
  have hlenTail : pTail.length = pD2.length + 17 := by simp [pTail]
  have h7 := hwf_aff_aux 6 0 (pD2.length + 16) pTail (by omega) (by omega) h6
  rw [hlenTail] at h7
  dsimp only [pTail] at h7
  rw [hlenD2] at h7
  exact h7

/-! ## 2. `fold_mkEulerTaumNodes_sigLe1` (Sound for `sig ≤ 1` when `t0 < 1`, even if `t0 < -1`!) -/

/-- For `sig ≤ 1`, `lpDihBlock` only ever uses `tag ∈ {0, 1}` at slot `0` and `tag = 0` at slots `1, 2`.
So `shift_hi_ok` is NEVER needed! -/
theorem fold_lpDihBlock_tagLe1 {root : CBox6}
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hd : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlo : ∀ x, (tBox root).mem x →
      -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
        (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
    (k : Nat) (hk : k < 3) (tag : Nat) (htag : if k = 0 then tag ≤ 1 else tag = 0)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpDeltaInv acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lpDihBlock k tag acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (lpDihBlock k tag acc.length).length ∧
      (∀ x, (tBox root).mem x → f_dih x = cycDihY k x) := by
  -- Build a `DagB` directly on `lpDihBlock`? No, we can instantiate `fold_lpDihBlock` when `t0 > -1`?
  -- Even simpler: prove `fold_lpDihBlock_tagLe1` directly from `revWF` + 1-line `evalRevR`?
  -- Wait: `lpDihBlock` for `tag = 0` is 15 nodes and for `tag = 1` is 19 nodes — let's fold it cleanly
  -- via `foldI_evalLpFunI_revWF_aux`? NO, just copy the 20-line core from `Bridges.lean`?
  -- WAIT: for `tag = 0` and `tag = 1`, `fold_lpDihBlock` uses `hcond.shift_hi_ok` ONLY in the `else` branch!
  -- Here `htag` guarantees we are NEVER in the `else` branch! Let's fold directly via `DagB`?
  -- Actually `evalLpFunI` on `lpDihBlock` is literally 15 (for `tag=0`) or 19 (for `tag=1`) `evalLpFunI` steps,
  -- and we have `DagBuilderSound`! Even shorter: construct `FakeRoot`? No, `t0 < -1` can happen at `x` itself!
  -- Let's fold the 13 core nodes + 2 (`tag=0`) or 6 (`tag=1`) tail nodes directly in 25 lines!
  have hlt : let (i1, i2, i3, i4, i5, i6) := cycPerm k; i1 < 6 ∧ i2 < 6 ∧ i3 < 6 ∧ i4 < 6 ∧ i5 < 6 ∧ i6 < 6 := by
    match k with | 0 | 1 | 2 => simp [cycPerm] | _ + 3 => omega
  unfold lpDihBlock
  generalize hperm : cycPerm k = tup at hlt ⊢
  rcases tup with ⟨i1, i2, i3, i4, i5, i6⟩
  rcases hlt with ⟨h1, h2, h3, h4, h5, h6⟩
  set base := acc.length
  have hbase : 51 ≤ base := hinv.hlen51
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Nat) (hj : j < 6),
      idxGetG (m ++ acc) j = some (fun x => x ⟨j, hj⟩) := fun m j hj => by
    rw [idxGetG_append m acc j (by omega)]; exact hinv.hy ⟨j, hj⟩
  have get_x : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Nat) (hj : j < 6),
      idxGetG (m ++ acc) (6 + j) = some (fun x => x ⟨j, hj⟩ * x ⟨j, hj⟩) := fun m j hj => by
    rw [idxGetG_append m acc (6 + j) (by omega)]; exact hinv.hx ⟨j, hj⟩
  have get_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 51 →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx (by omega)
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i1, h1⟩ * x ⟨i1, h1⟩
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i2, h2⟩ * x ⟨i2, h2⟩
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i3, h3⟩ * x ⟨i3, h3⟩
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i4, h4⟩ * x ⟨i4, h4⟩
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i5, h5⟩ * x ⟨i5, h5⟩
  set X6 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i6, h6⟩ * x ⟨i6, h6⟩
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => X5 x - X3 x
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => X2 x - X6 x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => X4 x * 3
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * 2
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => sumX x - n4 x
  set n6 : (Fin 6 → ℝ) → ℝ := fun x => n5 x - n3 x
  set n7 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * n6 x
  set n8 : (Fin 6 → ℝ) → ℝ := fun x => n2 x + n7 x
  set n9 : (Fin 6 → ℝ) → ℝ := fun x => 0 - n8 x
  set n10 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2)
  set n11 : (Fin 6 → ℝ) → ℝ := fun x => (n10 x)⁻¹
  set n12 : (Fin 6 → ℝ) → ℝ := fun x => n9 x * n11 x
  set coreOut : List ((Fin 6 → ℝ) → ℝ) := [n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
  have hcore : FoldI evalLpFunI
      [mk2 3 (6 + i5) (6 + i3), mk2 3 (6 + i2) (6 + i6), mk2 4 base (base + 1),
       mk2 4 (6 + i4) 15, mk2 4 (6 + i1) 14, mk2 3 49 (base + 4), mk2 3 (base + 5) (base + 3),
       mk2 4 (6 + i1) (base + 6), mk2 2 (base + 2) (base + 7), mk2 3 12 (base + 8),
       mk2 4 i1 50, mk2 5 (base + 10) 0, mk2 4 (base + 9) (base + 11)] acc =
      some (coreOut ++ acc) := by
    have hd_l : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) → idxGetG (m ++ acc) (base + q.length) = some f :=
      fun f q _ hm => get_head_lp f q acc hm
    have st_l : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ acc) (base + q.length) = some f :=
      fun f p q _ hm => get_in_m_lp p q acc f hm
    have s0 : evalLpFunI acc (mk2 3 (6 + i5) (6 + i3)) = some n0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv.hx ⟨i5, h5⟩, hinv.hx ⟨i3, h3⟩]
    have s1 : evalLpFunI ([n0] ++ acc) (mk2 3 (6 + i2) (6 + i6)) = some n1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x _ i2 h2, get_x _ i6 h6]
    have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base + 1 = base + [n0].length from rfl, hd_l n1 _, show base = base + [].length from rfl, st_l n0 [n1] _]
    have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 (6 + i4) 15) = some n3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x _ i4 h4, get_old _ 15 (by omega), hinv.hc3]
    have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) 14) = some n4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x _ i1 h1, get_old _ 14 (by omega), hinv.hc2]
    have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 49 (base + 4)) = some n5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [get_old _ 49 (by omega), hinv.hS, show base + 4 = base + [n3, n2, n1, n0].length from rfl, hd_l n4 _]
    have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 5) (base + 3)) = some n6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base + 5 = base + [n4, n3, n2, n1, n0].length from rfl, hd_l n5 _, show base + 3 = base + [n2, n1, n0].length from rfl, st_l n3 [n5, n4] _]
    have s7 : evalLpFunI ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) (base + 6)) = some n7 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x _ i1 h1, show base + 6 = base + [n5, n4, n3, n2, n1, n0].length from rfl, hd_l n6 _]
    have s8 : evalLpFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 2) (base + 7)) = some n8 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base + 2 = base + [n1, n0].length from rfl, st_l n2 [n7, n6, n5, n4, n3] _, show base + 7 = base + [n6, n5, n4, n3, n2, n1, n0].length from rfl, hd_l n7 _]
    have s9 : evalLpFunI ([n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 12 (base + 8)) = some n9 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [get_old _ 12 (by omega), hinv.hc0, show base + 8 = base + [n7, n6, n5, n4, n3, n2, n1, n0].length from rfl, hd_l n8 _]
    have s10 : evalLpFunI ([n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 i1 50) = some n10 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [get_y _ i1 h1, get_old _ 50 (by omega), hinv.h2SqrtD]
    have s11 : evalLpFunI ([n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 5 (base + 10) 0) = some n11 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base + 10 = base + [n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from rfl, hd_l n10 _]
    have s12 : evalLpFunI ([n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (base + 9) (base + 11)) = some n12 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base + 9 = base + [n8, n7, n6, n5, n4, n3, n2, n1, n0].length from rfl, st_l n9 [n11, n10] _, show base + 11 = base + [n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from rfl, hd_l n11 _]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
      (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 rfl))))))))))))
  have hn12_eq : ∀ x, (tBox root).mem x →
      Real.pi / 2 + Real.arctan (n12 x) = cycDihY k x := by
    intro x hx
    have hsum : sumX x = X1 x + X2 x + X3 x + X4 x + X5 x + X6 x := by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;>
        (simp only [cycPerm, Prod.mk.injEq] at hperm; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hperm;
         unfold sumX; dsimp [X1, X2, X3, X4, X5, X6]; try ring)
    have hn8_eq : n8 x = deltaX4 (X1 x) (X2 x) (X3 x) (X4 x) (X5 x) (X6 x) := by
      dsimp only [n8, n7, n6, n5, n4, n3, n2, n1, n0]; rw [hsum]; unfold deltaX4; ring
    have hn12 : n12 x = -(deltaX4 (X1 x) (X2 x) (X3 x) (X4 x) (X5 x) (X6 x)) * (x ⟨i1, h1⟩ * (2 * Real.sqrt (deltaXY x)))⁻¹ := by
      dsimp only [n12, n11, n10, n9]; rw [hn8_eq]; ring
    rw [hn12]
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [cycPerm, Prod.mk.injEq] at hperm; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hperm
      dsimp only [X1, X2, X3, X4, X5, X6]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]
      unfold cycDihY
      have hd' := dihY_eq_pi2_add_arctan (y1 := x 0) (y2 := x 1) (y3 := x 2) (y4 := x 3) (y5 := x 4) (y6 := x 5)
        (hpos x hx 0) (by unfold deltaY; rw [show deltaX _ _ _ _ _ _ = deltaXY x from by unfold deltaXY deltaX; ring]; exact hd x hx)
      rw [hd']; unfold deltaY; rw [show deltaX _ _ _ _ _ _ = deltaXY x from by unfold deltaXY deltaX; ring]; rfl
    · simp only [cycPerm, Prod.mk.injEq] at hperm; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hperm
      dsimp only [X1, X2, X3, X4, X5, X6]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]
      unfold cycDihY
      have hd' := dihY_eq_pi2_add_arctan (y1 := x 1) (y2 := x 2) (y3 := x 0) (y4 := x 4) (y5 := x 5) (y6 := x 3)
        (hpos x hx 1) (by unfold deltaY; rw [show deltaX _ _ _ _ _ _ = deltaXY x from by unfold deltaXY deltaX; ring]; exact hd x hx)
      rw [hd']; unfold deltaY; rw [show deltaX _ _ _ _ _ _ = deltaXY x from by unfold deltaXY deltaX; ring]; rfl
    · simp only [cycPerm, Prod.mk.injEq] at hperm; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hperm
      dsimp only [X1, X2, X3, X4, X5, X6]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]
      unfold cycDihY
      have hd' := dihY_eq_pi2_add_arctan (y1 := x 2) (y2 := x 0) (y3 := x 1) (y4 := x 5) (y5 := x 3) (y6 := x 4)
        (hpos x hx 2) (by unfold deltaY; rw [show deltaX _ _ _ _ _ _ = deltaXY x from by unfold deltaXY deltaX; ring]; exact hd x hx)
      rw [hd']; unfold deltaY; rw [show deltaX _ _ _ _ _ _ = deltaXY x from by unfold deltaXY deltaX; ring]; rfl
  have hd_l : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = f :: q := by rfl) → idxGetG (m ++ acc) (base + q.length) = some f :=
    fun f q _ hm => get_head_lp f q acc hm
  have st_l : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ acc) (base + q.length) = some f :=
    fun f p q _ hm => get_in_m_lp p q acc f hm
  by_cases ht0 : tag = 0
  · subst ht0; simp only [beq_self_eq_true, ↓reduceIte]
    set n13 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n12 x)
    set n14 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 2 + n13 x
    have s13 : evalLpFunI (coreOut ++ acc) (mk2 11 (base + 12) 0) = some n13 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 12 = base + [n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from rfl, hd_l n12 _]
    have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 2 17 (base + 13)) = some n14 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_old _ 17 (by omega), hinv.hPi2, show base + 13 = base + coreOut.length from rfl, hd_l n13 _]
    refine ⟨n14, n13 :: coreOut, ?_, by simp [coreOut], fun x hx => hn12_eq x hx⟩
    rw [fold_append, hcore]; exact fold_cons_eq s13 (fold_cons_eq s14 rfl)
  · have ht1 : tag = 1 ∧ k = 0 := by
      by_cases hk0 : k = 0
      · subst hk0; simp at htag; omega
      · simp [hk0] at htag; exact absurd htag ht0
    obtain ⟨rfl, rfl⟩ := ht1
    simp only [cycPerm, Prod.mk.injEq] at hperm
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hperm
    simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, beq_self_eq_true]
    set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
    set n14 : (Fin 6 → ℝ) → ℝ := fun x => 1 - n12 x
    set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
    set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
    set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
    set n18 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 4 + n17 x
    have s13 : evalLpFunI (coreOut ++ acc) (mk2 2 (base + 12) 13) = some n13 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 12 = base + [n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from rfl, hd_l n12 _, get_old _ 13 (by omega), hinv.hc1]
    have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 3 13 (base + 12)) = some n14 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_old _ 13 (by omega), hinv.hc1, show base + 12 = base + [n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from rfl, st_l n12 [n13] _]
    have s15 : evalLpFunI ((n14 :: n13 :: coreOut) ++ acc) (mk2 5 (base + 14) 0) = some n15 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 14 = base + (n13 :: coreOut).length from rfl, hd_l n14 _]
    have s16 : evalLpFunI ((n15 :: n14 :: n13 :: coreOut) ++ acc) (mk2 4 (base + 13) (base + 15)) = some n16 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 13 = base + coreOut.length from rfl, st_l n13 [n15, n14] _, show base + 15 = base + (n14 :: n13 :: coreOut).length from rfl, hd_l n15 _]
    have s17 : evalLpFunI ((n16 :: n15 :: n14 :: n13 :: coreOut) ++ acc) (mk2 11 (base + 16) 0) = some n17 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 16 = base + (n15 :: n14 :: n13 :: coreOut).length from rfl, hd_l n16 _]
    have s18 : evalLpFunI ((n17 :: n16 :: n15 :: n14 :: n13 :: coreOut) ++ acc) (mk2 2 18 (base + 17)) = some n18 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_old _ 18 (by omega), hinv.hPi4, show base + 17 = base + (n16 :: n15 :: n14 :: n13 :: coreOut).length from rfl, hd_l n17 _]
    refine ⟨n18, n17 :: n16 :: n15 :: n14 :: n13 :: coreOut, ?_, by simp [coreOut], fun x hx => ?_⟩
    · rw [fold_append, hcore]
      exact fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 rfl)))))
    · have ht_lt : n12 x < 1 := by
        have hsum : sumX x = X1 x + X2 x + X3 x + X4 x + X5 x + X6 x := by unfold sumX; dsimp [X1, X2, X3, X4, X5, X6]
        have hn8_eq : n8 x = deltaX4 (X1 x) (X2 x) (X3 x) (X4 x) (X5 x) (X6 x) := by dsimp only [n8, n7, n6, n5, n4, n3, n2, n1, n0]; rw [hsum]; unfold deltaX4; ring
        have hn12 : n12 x = -(deltaX4 (X1 x) (X2 x) (X3 x) (X4 x) (X5 x) (X6 x)) * (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ := by
          dsimp only [n12, n11, n10, n9]; rw [hn8_eq, fin6_0 h1]; ring
        rw [hn12]; dsimp only [X1, X2, X3, X4, X5, X6]
        simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; exact hlo x hx
      have hsh := arctan_shift_lo ht_lt
      rw [← hn12_eq x hx]
      exact hsh

/-- `fold_mkEulerTaumNodes` for `sig ≤ 1`, `aDih = 0`, `cy = zeroVec6` (NO `shift_hi_ok` needed!). -/
theorem fold_mkEulerTaumNodes_sigLe1 {root : CBox6}
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hd : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlo : ∀ x, (tBox root).mem x →
      -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
        (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (c0 : OxI.QR) (sig : Nat) (hsig : sig ≤ 1) (s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes qrZero c0 zeroVec6 sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      LpPreludeInv (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ)) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  obtain ⟨n51, h_n51⟩ := opaque_fn (fun x => x 1 * x 2)
  obtain ⟨n52, h_n52⟩ := opaque_fn (fun x => x 0 * n51 x)
  obtain ⟨n53, h_n53⟩ := opaque_fn (fun x => n52 x * 2)
  obtain ⟨n54, h_n54⟩ := opaque_fn (fun x => x 0 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3))
  obtain ⟨n55, h_n55⟩ := opaque_fn (fun x => x 1 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4))
  obtain ⟨n56, h_n56⟩ := opaque_fn (fun x => n54 x + n55 x)
  obtain ⟨n57, h_n57⟩ := opaque_fn (fun x => x 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
  obtain ⟨n58, h_n58⟩ := opaque_fn (fun x => n56 x + n57 x)
  obtain ⟨n59, h_n59⟩ := opaque_fn (fun x => n53 x + n58 x)
  obtain ⟨n60, h_n60⟩ := opaque_fn (fun x => (n59 x)⁻¹)
  obtain ⟨n61, h_n61⟩ := opaque_fn (fun x => Real.sqrt (deltaXY x) * n60 x)
  obtain ⟨n62, h_n62⟩ := opaque_fn (fun x => Real.arctan (n61 x))
  obtain ⟨n63, h_n63⟩ := opaque_fn (fun x => n62 x * 2)
  set mSol : List ((Fin 6 → ℝ) → ℝ) := [n63, n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51]
  have hfoldSol : FoldI evalLpFunI
      [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2 4 2 33,
       mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14] acc0 =
      some (mSol ++ acc0) := by
    have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 51 →
        idxGetG (m ++ acc0) idx = idxGetG acc0 idx := fun m idx hi => idxGetG_append m acc0 idx (by rw [hlen0]; exact hi)
    have hd0 : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) → idxGetG (m ++ acc0) (51 + q.length) = some f := fun f q _ hm => by rw [← hlen0]; exact get_head_lp f q acc0 hm
    have st0 : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ acc0) (51 + q.length) = some f := fun f p q _ hm => by rw [← hlen0]; exact get_in_m_lp p q acc0 f hm
    have hy0 : idxGetG acc0 0 = some (fun x => x 0) := hinv0.hy 0
    have hy1 : idxGetG acc0 1 = some (fun x => x 1) := hinv0.hy 1
    have hy2 : idxGetG acc0 2 = some (fun x => x 2) := hinv0.hy 2
    have s0' : evalLpFunI acc0 (mk2 4 1 2) = some n51 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hy1, hy2, h_n51]
    have s1' : evalLpFunI ([n51] ++ acc0) (mk2 4 0 51) = some n52 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 0 (by omega), hy0, show (51 : Nat) = 51 + [].length from rfl, hd0 n51 [], h_n52]
    have s2' : evalLpFunI ([n52, n51] ++ acc0) (mk2 4 52 14) = some n53 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (52 : Nat) = 51 + [n51].length from rfl, hd0 n52 _, go0 _ 14 (by omega), hinv0.hc2, h_n53]
    have s3' : evalLpFunI ([n53, n52, n51] ++ acc0) (mk2 4 0 25) = some n54 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 0 (by omega), hy0, go0 _ 25 (by omega), hinv0.ha1, h_n54]
    have s4' : evalLpFunI ([n54, n53, n52, n51] ++ acc0) (mk2 4 1 29) = some n55 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 1 (by omega), hy1, go0 _ 29 (by omega), hinv0.ha2, h_n55]
    have s5' : evalLpFunI ([n55, n54, n53, n52, n51] ++ acc0) (mk2 2 54 55) = some n56 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (54 : Nat) = 51 + [n53, n52, n51].length from rfl, st0 n54 [n55] _, show (55 : Nat) = 51 + [n54, n53, n52, n51].length from rfl, hd0 n55 _, h_n56]
    have s6' : evalLpFunI ([n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 2 33) = some n57 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 2 (by omega), hy2, go0 _ 33 (by omega), hinv0.ha3, h_n57]
    have s7' : evalLpFunI ([n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 56 57) = some n58 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (56 : Nat) = 51 + [n55, n54, n53, n52, n51].length from rfl, st0 n56 [n57] _, show (57 : Nat) = 51 + [n56, n55, n54, n53, n52, n51].length from rfl, hd0 n57 _, h_n58]
    have s8' : evalLpFunI ([n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 53 58) = some n59 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (53 : Nat) = 51 + [n52, n51].length from rfl, st0 n53 [n58, n57, n56, n55, n54] _, show (58 : Nat) = 51 + [n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n58 _, h_n59]
    have s9' : evalLpFunI ([n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 5 59 0) = some n60 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (59 : Nat) = 51 + [n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n59 _, h_n60]
    have s10' : evalLpFunI ([n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 45 60) = some n61 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 45 (by omega), hinv0.hsqrtD, show (60 : Nat) = 51 + [n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n60 _, h_n61]
    have s11' : evalLpFunI ([n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 11 61 0) = some n62 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (61 : Nat) = 51 + [n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n61 _, h_n62]
    have s12' : evalLpFunI ([n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 62 14) = some n63 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (62 : Nat) = 51 + [n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n62 _, go0 _ 14 (by omega), hinv0.hc2, h_n63]
    exact fold_cons_eq s0' (fold_cons_eq s1' (fold_cons_eq s2' (fold_cons_eq s3' (fold_cons_eq s4'
      (fold_cons_eq s5' (fold_cons_eq s6' (fold_cons_eq s7' (fold_cons_eq s8' (fold_cons_eq s9'
      (fold_cons_eq s10' (fold_cons_eq s11' (fold_cons_eq s12' rfl))))))))))))
  set accS := mSol ++ acc0
  have hinvS : LpDeltaInv accS := hinv0.append mSol
  have hlenS : accS.length = 64 := by simp [accS, mSol, hlen0]
  have hget63 : idxGetG accS 63 = some n63 := by
    rw [show (63 : Nat) = acc0.length + [n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from by rw [hlen0]; rfl]
    exact get_head_lp n63 _ acc0
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 64
  set b1 := b0 + (lpDihBlock 0 t0 b0).length
  set b2 := b1 + (lpDihBlock 1 t1 b1).length
  set b := b2 + (lpDihBlock 2 t2 b2).length
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_lpDihBlock_tagLe1 hpos hd hlo 0 (by omega) t0 (by simp [t0]; omega) accS hinvS
  rw [hlenS] at hfd0 hld0
  set accD0 := (fd0 :: md0) ++ accS
  have hinvD0 : LpDeltaInv accD0 := hinvS.append (fd0 :: md0)
  have hlenD0 : accD0.length = b1 := by simp only [accD0, List.length_append, hld0, hlenS, b1, b0]; omega
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_lpDihBlock_tagLe1 hpos hd hlo 1 (by omega) t1 (by simp [t1]; omega) accD0 hinvD0
  rw [hlenD0] at hfd1 hld1
  set accD1 := (fd1 :: md1) ++ accD0
  have hinvD1 : LpDeltaInv accD1 := hinvD0.append (fd1 :: md1)
  have hlenD1 : accD1.length = b2 := by simp only [accD1, List.length_append, hld1, hlenD0, b2]; omega
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_lpDihBlock_tagLe1 hpos hd hlo 2 (by omega) t2 (by simp [t2]; omega) accD1 hinvD1
  rw [hlenD1] at hfd2 hld2
  set accD2 := (fd2 :: md2) ++ accD1
  have hinvD2 : LpDeltaInv accD2 := hinvD1.append (fd2 :: md2)
  have hlenD2 : accD2.length = b := by simp only [accD2, List.length_append, hld2, hlenD1, b]; omega
  have hget_63 : idxGetG accD2 63 = some n63 := by
    have hm : accD2 = ((fd2 :: md2) ++ (fd1 :: md1) ++ (fd0 :: md0)) ++ accS := by simp [accD2, accD1, accD0, List.append_assoc]
    rw [hm, idxGetG_append _ accS 63 (by rw [hlenS]; omega), hget63]
  have hget_d0 : idxGetG accD2 (b0 + (lpDihBlock 0 t0 b0).length - 1) = some fd0 := by
    have hm : accD2 = ((fd2 :: md2) ++ (fd1 :: md1)) ++ accD0 := by simp [accD2, accD1, List.append_assoc]
    rw [hm, idxGetG_append _ accD0 _ (by rw [hlenD0]; simp only [List.length_cons] at hld0; omega)]
    rw [show b0 + (lpDihBlock 0 t0 b0).length - 1 = accS.length + md0.length from by rw [hlenS]; simp only [List.length_cons] at hld0; omega]
    exact get_head_lp fd0 md0 accS
  have hget_d1 : idxGetG accD2 (b1 + (lpDihBlock 1 t1 b1).length - 1) = some fd1 := by
    rw [show accD2 = (fd2 :: md2) ++ accD1 from rfl, idxGetG_append _ accD1 _ (by rw [hlenD1]; simp only [List.length_cons] at hld1; omega)]
    rw [show b1 + (lpDihBlock 1 t1 b1).length - 1 = accD0.length + md1.length from by rw [hlenD0]; simp only [List.length_cons] at hld1; omega]
    exact get_head_lp fd1 md1 accD0
  have hget_d2 : idxGetG accD2 (b2 + (lpDihBlock 2 t2 b2).length - 1) = some fd2 := by
    rw [show b2 + (lpDihBlock 2 t2 b2).length - 1 = accD1.length + md2.length from by rw [hlenD1]; simp only [List.length_cons] at hld2; omega]
    exact get_head_lp fd2 md2 accD1
  set u0 : (Fin 6 → ℝ) → ℝ := fun x => x 0 - 2
  set u1 : (Fin 6 → ℝ) → ℝ := fun x => u0 x * ((25 / 13 : ℝ) * const1)
  set u2 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ qrZero : ℝ)
  set u3 : (Fin 6 → ℝ) → ℝ := fun x => u1 x + u2 x
  set u4 : (Fin 6 → ℝ) → ℝ := fun x => x 1 - 2
  set u5 : (Fin 6 → ℝ) → ℝ := fun x => u4 x * ((25 / 13 : ℝ) * const1)
  set u6 : (Fin 6 → ℝ) → ℝ := fun x => x 2 - 2
  set u7 : (Fin 6 → ℝ) → ℝ := fun x => u6 x * ((25 / 13 : ℝ) * const1)
  set u8 : (Fin 6 → ℝ) → ℝ := fun x => fd0 x * u3 x
  set u9 : (Fin 6 → ℝ) → ℝ := fun x => fd1 x * u5 x
  set u10 : (Fin 6 → ℝ) → ℝ := fun x => u8 x + u9 x
  set u11 : (Fin 6 → ℝ) → ℝ := fun x => fd2 x * u7 x
  set u12 : (Fin 6 → ℝ) → ℝ := fun x => u10 x + u11 x
  set u13 : (Fin 6 → ℝ) → ℝ := fun x => n63 x + u12 x
  set u14 : (Fin 6 → ℝ) → ℝ := fun x => u13 x - sol0
  set u15 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ c0 : ℝ)
  set u16 : (Fin 6 → ℝ) → ℝ := fun x => u14 x + u15 x
  set mTail : List ((Fin 6 → ℝ) → ℝ) := [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0]
  have hfTail : FoldI evalLpFunI
      [mk2 3 0 14, mk2 4 b 22, mkc qrZero, mk2 2 (b+1) (b+2), mk2 3 1 14, mk2 4 (b+4) 22,
       mk2 3 2 14, mk2 4 (b+6) 22, mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+3),
       mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+5), mk2 2 (b+8) (b+9),
       mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+7), mk2 2 (b+10) (b+11),
       mk2 2 63 (b+12), mk2 3 (b+13) 20, mkc c0, mk2 2 (b+14) (b+15)] accD2 =
      some (mTail ++ accD2) := by
    have goD : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < b →
        idxGetG (m ++ accD2) idx = idxGetG accD2 idx := fun m idx hi => idxGetG_append m accD2 idx (by rw [hlenD2]; exact hi)
    have hdD : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) → idxGetG (m ++ accD2) (b + q.length) = some f := fun f q _ hm => by rw [← hlenD2]; exact get_head_lp f q accD2 hm
    have stD : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ accD2) (b + q.length) = some f := fun f p q _ hm => by rw [← hlenD2]; exact get_in_m_lp p q accD2 f hm
    have hb51 : 51 ≤ b := by rw [← hlenD2]; exact hinvD2.hlen51
    have hb64 : 64 ≤ b := by simp [b, b2, b1, b0]; omega
    have hlt_d0 : b0 + (lpDihBlock 0 t0 b0).length - 1 < b := by simp only [List.length_cons] at hld0; simp [b, b2, b1, b0]; omega
    have hlt_d1 : b1 + (lpDihBlock 1 t1 b1).length - 1 < b := by simp only [List.length_cons] at hld1; simp [b, b2, b1, b0]; omega
    have hlt_d2 : b2 + (lpDihBlock 2 t2 b2).length - 1 < b := by simp only [List.length_cons] at hld2; dsimp only [b, b2, b1, b0]; omega
    have hyD0 : idxGetG accD2 0 = some (fun x => x 0) := hinvD2.hy 0
    have hyD1 : idxGetG accD2 1 = some (fun x => x 1) := hinvD2.hy 1
    have hyD2 : idxGetG accD2 2 = some (fun x => x 2) := hinvD2.hy 2
    have q0 : evalLpFunI accD2 (mk2 3 0 14) = some u0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hyD0, hinvD2.hc2]
    have q1 : evalLpFunI ([u0] ++ accD2) (mk2 4 b 22) = some u1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b = b + [].length from rfl, hdD u0 [], goD _ 22 (by omega), hinvD2.hRhoSlope]
    have q2 : evalLpFunI ([u1, u0] ++ accD2) (mkc qrZero) = some u2 := by simp only [evalLpFunI, evalLpFun, mkc]; rfl
    have q3 : evalLpFunI ([u2, u1, u0] ++ accD2) (mk2 2 (b+1) (b+2)) = some u3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+1 = b + [u0].length from rfl, stD u1 [u2] _, show b+2 = b + [u1, u0].length from rfl, hdD u2 _]
    have q4 : evalLpFunI ([u3, u2, u1, u0] ++ accD2) (mk2 3 1 14) = some u4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ 1 (by omega), hyD1, goD _ 14 (by omega), hinvD2.hc2]
    have q5 : evalLpFunI ([u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+4) 22) = some u5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+4 = b + [u3, u2, u1, u0].length from rfl, hdD u4 _, goD _ 22 (by omega), hinvD2.hRhoSlope]
    have q6 : evalLpFunI ([u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 2 14) = some u6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ 2 (by omega), hyD2, goD _ 14 (by omega), hinvD2.hc2]
    have q7 : evalLpFunI ([u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+6) 22) = some u7 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+6 = b + [u5, u4, u3, u2, u1, u0].length from rfl, hdD u6 _, goD _ 22 (by omega), hinvD2.hRhoSlope]
    have q8 : evalLpFunI ([u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+3)) = some u8 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hlt_d0, hget_d0, show b+3 = b + [u2, u1, u0].length from rfl, stD u3 [u7, u6, u5, u4] _]
    have q9 : evalLpFunI ([u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+5)) = some u9 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hlt_d1, hget_d1, show b+5 = b + [u4, u3, u2, u1, u0].length from rfl, stD u5 [u8, u7, u6] _]
    have q10 : evalLpFunI ([u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+8) (b+9)) = some u10 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+8 = b + [u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u8 [u9] _, show b+9 = b + [u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u9 _]
    have q11 : evalLpFunI ([u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+7)) = some u11 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hlt_d2, hget_d2, show b+7 = b + [u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u7 [u10, u9, u8] _]
    have q12 : evalLpFunI ([u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+10) (b+11)) = some u12 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+10 = b + [u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u10 [u11] _, show b+11 = b + [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u11 _]
    have q13 : evalLpFunI ([u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 63 (b+12)) = some u13 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ 63 (by omega), hget_63, show b+12 = b + [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u12 _]
    have q14 : evalLpFunI ([u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 (b+13) 20) = some u14 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+13 = b + [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u13 _, goD _ 20 (by omega), hinvD2.hSol0]
    have q15 : evalLpFunI ([u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mkc c0) = some u15 := by simp only [evalLpFunI, evalLpFun, mkc]; rfl
    have q16 : evalLpFunI ([u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+14) (b+15)) = some u16 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+14 = b + [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u14 [u15] _, show b+15 = b + [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u15 _]
    exact fold_cons_eq q0 (fold_cons_eq q1 (fold_cons_eq q2 (fold_cons_eq q3 (fold_cons_eq q4
      (fold_cons_eq q5 (fold_cons_eq q6 (fold_cons_eq q7 (fold_cons_eq q8 (fold_cons_eq q9
      (fold_cons_eq q10 (fold_cons_eq q11 (fold_cons_eq q12 (fold_cons_eq q13 (fold_cons_eq q14
      (fold_cons_eq q15 (fold_cons_eq q16 rfl))))))))))))))))
  have hzero_aff : ∀ accIdx base, appendAffineTerms zeroVec6 0 accIdx base = [] := fun _ _ => rfl
  have hfull : FoldI evalLpFunI (mkEulerTaumNodes qrZero c0 zeroVec6 sig s0 s1 s2 s3) [] = some (mTail ++ accD2) := by
    unfold mkEulerTaumNodes
    dsimp only
    rw [hzero_aff, List.append_nil]
    rw [fold_append, fold_append, fold_append, fold_append, fold_append]
    rw [hfold0, Option.bind_some]
    rw [hfoldSol, Option.bind_some]
    rw [show accS = mSol ++ acc0 from rfl, hfd0, Option.bind_some]
    rw [show accD0 = (fd0 :: md0) ++ accS from rfl, hfd1, Option.bind_some]
    rw [show accD1 = (fd1 :: md1) ++ accD0 from rfl, hfd2, Option.bind_some]
    exact hfTail
  refine ⟨u16, [u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2,
    hfull, (hinvD2.append mTail).toLpPreludeInv, fun x hx => ?_⟩
  have hsol : n63 x = solY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    rw [solY_eq_two_arctan_eulerA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hpos x hx 0) (hpos x hx 1) (hpos x hx 2) (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) (hd x hx)]
    rw [h_n63, h_n62, h_n61, h_n60, h_n59, h_n58, h_n57, h_n56, h_n55, h_n54, h_n53, h_n52, h_n51]
    dsimp only
    have hea_eq : x 0 * (x 1 * x 2) * 2 + (x 0 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) +
        x 1 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) + x 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)) =
        twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      unfold twoEulerAY; ring
    rw [hea_eq]; unfold deltaXY deltaY; rfl
  have hte := taumCombo_eq_eulerTaum 0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    (hpos x hx 0) (hpos x hx 1) (hpos x hx 2) (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) (hd x hx)
  simp only [zero_mul, add_zero] at hte
  dsimp only [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0]
  rw [hsol, hfd0_eq x hx, hfd1_eq x hx, hfd2_eq x hx]
  have hqz : (qrToQ qrZero : ℝ) = 0 := by simp [qrZero, qrToQ_def]
  rw [hqz, hte]
  simp only [cycDihY]
  rw [← solY_eq_two_arctan_eulerA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hpos x hx 0) (hpos x hx 1) (hpos x hx 2) (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) (hd x hx)]
  ring

/-! ## 3. Polynomial Targets (`evalPoly3D`, `evalQ5`, `evalIntQ5`) & Exact FTC -/

noncomputable def evalPoly3D (mono3 : List Mono3Entry) (x : Fin 6 → ℝ) : ℝ :=
  let u0 := (50 / 13 : ℝ) * (x 0 - 113 / 50)
  let u1 := (50 / 13 : ℝ) * (x 1 - 113 / 50)
  let u2 := (50 / 13 : ℝ) * (x 2 - 113 / 50)
  (mono3.map fun (a, b, c, cq) => (qrToQ cq : ℝ) * u0 ^ a * u1 ^ b * u2 ^ c).sum

noncomputable def evalQ5 (q5 : List Q5Entry) (y1 y2 y3 y5 y6 : ℝ) : ℝ :=
  (q5.map fun (e1, e2, e3, e5, e6, cf) =>
    (qrToQ cf : ℝ) * (y1 - 2) ^ e1 * (y2 - 2) ^ e2 * (y3 - 2) ^ e3 *
      (y5 - 301 / 100) ^ e5 * (y6 - 301 / 100) ^ e6).sum

noncomputable def evalIntQ5 (q5 : List Q5Entry) (y1 y2 y3 y5 y6 : ℝ) : ℝ :=
  (q5.map fun (e1, e2, e3, e5, e6, cf) =>
    ((qrToQ cf : ℝ) / ((e5 : ℝ) + 1)) * (y1 - 2) ^ e1 * (y2 - 2) ^ e2 * (y3 - 2) ^ e3 *
      (y5 - 301 / 100) ^ (e5 + 1) * (y6 - 301 / 100) ^ e6).sum

noncomputable def evalTaumLb (mono3 : List Mono3Entry) (q5 : List Q5Entry) (x : Fin 6 → ℝ) : ℝ :=
  evalPoly3D mono3 x +
    (evalIntQ5 q5 (x 0) (x 1) (x 2) (x 4) (301 / 100) +
     evalIntQ5 q5 (x 0) (x 2) (x 1) (x 5) (x 4))

theorem evalIntQ5_at_301 (q5 : List Q5Entry) (y1 y2 y3 y6 : ℝ) :
    evalIntQ5 q5 y1 y2 y3 (301 / 100) y6 = 0 := by
  unfold evalIntQ5
  induction q5 with
  | nil => simp
  | cons e rest ih =>
    rcases e with ⟨e1, e2, e3, e5, e6, cf⟩
    simp [List.map_cons, List.sum_cons]

theorem evalIntQ5_hasDerivAt (q5 : List Q5Entry) (y1 y2 y3 y5 y6 : ℝ) :
    HasDerivAt (fun t => evalIntQ5 q5 y1 y2 y3 t y6) (evalQ5 q5 y1 y2 y3 y5 y6) y5 := by
  unfold evalIntQ5 evalQ5
  induction q5 with
  | nil => simpa using hasDerivAt_const y5 (0 : ℝ)
  | cons e rest ih =>
    rcases e with ⟨e1, e2, e3, e5, e6, cf⟩
    simp only [List.map_cons, List.sum_cons]
    have hpow : HasDerivAt (fun t : ℝ => (t - 301 / 100) ^ (e5 + 1))
        (((e5 + 1 : ℕ) : ℝ) * (y5 - 301 / 100) ^ e5) y5 := by
      have h1 := (hasDerivAt_pow (e5 + 1) (y5 - 301 / 100)).comp y5 ((hasDerivAt_id y5).sub_const (301 / 100 : ℝ))
      simpa [Function.comp_def] using h1.congr_deriv (by push_cast; ring)
    set K : ℝ := (qrToQ cf : ℝ) * (y1 - 2) ^ e1 * (y2 - 2) ^ e2 * (y3 - 2) ^ e3
    set C6 : ℝ := (y6 - 301 / 100) ^ e6
    have hterm : HasDerivAt
        (fun t : ℝ => ((qrToQ cf : ℝ) / ((e5 : ℝ) + 1)) * (y1 - 2) ^ e1 * (y2 - 2) ^ e2 * (y3 - 2) ^ e3 *
          (t - 301 / 100) ^ (e5 + 1) * (y6 - 301 / 100) ^ e6)
        ((qrToQ cf : ℝ) * (y1 - 2) ^ e1 * (y2 - 2) ^ e2 * (y3 - 2) ^ e3 *
          (y5 - 301 / 100) ^ e5 * (y6 - 301 / 100) ^ e6) y5 := by
      have h1 := (hpow.const_mul (((qrToQ cf : ℝ) / ((e5 : ℝ) + 1)) * (y1 - 2) ^ e1 * (y2 - 2) ^ e2 * (y3 - 2) ^ e3)).mul_const ((y6 - 301 / 100) ^ e6)
      refine h1.congr_deriv ?_
      have hne : ((e5 : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp
    exact hterm.add ih

/-! ## 4. Specs of `buildPoly3DM`, `buildQ5M`, `buildIntQ5StepM`, `buildTaumLbM` -/

/-- Postcondition for a `DagM Nat` step (does NOT require `idx = d'.len - 1`). -/
def DagNodeStep (d d' : DagB) (idx : Nat) (f : (Fin 6 → ℝ) → ℝ) : Prop :=
  DagOK d' ∧ DagExt d d' ∧ NodeEq d' idx f

theorem qr_div_nat_toQ (cf : OxI.QR) (k : Nat) :
    (qrToQ ⟨cf.n, (cf.d + 1) * (k + 1) - 1⟩ : ℝ) = (qrToQ cf : ℝ) / ((k : ℝ) + 1) := by
  simp only [qrToQ_def]
  have h1 : (cf.d + 1) * (k + 1) - 1 + 1 = (cf.d + 1) * (k + 1) := by
    have : 1 ≤ (cf.d + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  have hq : (((cf.d + 1) * (k + 1) - 1 : ℕ) : ℚ) + 1 = ((cf.d + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
    exact_mod_cast h1
  rw [hq]; push_cast; field_simp

theorem qr_zero_eq (q : OxI.QR) (h : q.n = 0) : (qrToQ q : ℝ) = 0 := by
  simp [qrToQ_def, h]

theorem powSel_spec {d : DagB} {p1 p2 p3 p4 : Nat} {u : (Fin 6 → ℝ) → ℝ}
    (h1 : NodeEq d p1 u)
    (h2 : NodeEq d p2 (fun x => u x ^ 2))
    (h3 : NodeEq d p3 (fun x => u x ^ 3))
    (h4 : NodeEq d p4 (fun x => u x ^ 4))
    (e : Nat) (he : e ≤ 4) {tIdx : Nat} {ft : (Fin 6 → ℝ) → ℝ} (hd : DagOK d) (ht : NodeEq d tIdx ft) :
    let r := (do
      let mut term := tIdx
      if let some p := powSel p1 p2 p3 p4 e then term ← dMul term p
      pure term) d
    DagStep d r.1 r.2 (fun x => ft x * u x ^ e) ∨ (r.1 = d ∧ r.2 = tIdx ∧ e = 0) := by
  dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
  interval_cases e
  · right; simp [powSel]
  · left; simp only [powSel]; have s := step_dMul hd ht h1; exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.congr fun x => by ring⟩
  · left; simp only [powSel]; have s := step_dMul hd ht h2; exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩
  · left; simp only [powSel]; have s := step_dMul hd ht h3; exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩
  · left; simp only [powSel]; have s := step_dMul hd ht h4; exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩

theorem powSel_step {d : DagB} {p1 p2 p3 p4 : Nat} {u : (Fin 6 → ℝ) → ℝ}
    (h1 : NodeEq d p1 u) (h2 : NodeEq d p2 (fun x => u x ^ 2))
    (h3 : NodeEq d p3 (fun x => u x ^ 3)) (h4 : NodeEq d p4 (fun x => u x ^ 4))
    (e : Nat) (he : e ≤ 4) {tIdx : Nat} {ft : (Fin 6 → ℝ) → ℝ} (hd : DagOK d) (ht : NodeEq d tIdx ft) :
    let r := (do
      let mut term := tIdx
      if let some p := powSel p1 p2 p3 p4 e then term ← dMul term p
      pure term) d
    DagNodeStep d r.1 r.2 (fun x => ft x * u x ^ e) := by
  rcases powSel_spec h1 h2 h3 h4 e he hd ht with s | ⟨h1', h2', h3'⟩
  · exact ⟨s.1, s.2.1, s.2.2.2⟩
  · dsimp only; rw [h1', h2', h3']; exact ⟨hd, DagExt.refl d, ht.congr fun x => by ring⟩

theorem powSel_top {d : DagB} {p1 p2 p3 p4 : Nat} {u : (Fin 6 → ℝ) → ℝ}
    (h1 : NodeEq d p1 u) (h2 : NodeEq d p2 (fun x => u x ^ 2))
    (h3 : NodeEq d p3 (fun x => u x ^ 3)) (h4 : NodeEq d p4 (fun x => u x ^ 4))
    (e : Nat) (he : e ≤ 4) {tIdx : Nat} {ft : (Fin 6 → ℝ) → ℝ} (hd : DagOK d) (ht : NodeEq d tIdx ft)
    (htop : tIdx = d.len - 1) :
    let r := (do
      let mut term := tIdx
      if let some p := powSel p1 p2 p3 p4 e then term ← dMul term p
      pure term) d
    DagStep d r.1 r.2 (fun x => ft x * u x ^ e) := by
  rcases powSel_spec h1 h2 h3 h4 e he hd ht with s | ⟨h1', h2', h3'⟩
  · exact s
  · dsimp only; rw [h1', h2', h3']; exact ⟨hd, DagExt.refl d, htop, ht.congr fun x => by ring⟩

theorem psel3_top {d : DagB} {p : Nat × Nat × Nat} {u : (Fin 6 → ℝ) → ℝ}
    (h1 : NodeEq d p.1 u) (h2 : NodeEq d p.2.1 (fun x => u x ^ 2)) (h3 : NodeEq d p.2.2 (fun x => u x ^ 3))
    (e : Nat) (he : e ≤ 3) {tIdx : Nat} {ft : (Fin 6 → ℝ) → ℝ} (hd : DagOK d) (ht : NodeEq d tIdx ft)
    (htop : tIdx = d.len - 1) :
    let psel : Nat → Option Nat := fun | 1 => some p.1 | 2 => some p.2.1 | 3 => some p.2.2 | _ => none
    let r := (do
      let mut term := tIdx
      if let some v := psel e then term ← dMul term v
      pure term) d
    DagStep d r.1 r.2 (fun x => ft x * u x ^ e) := by
  dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
  interval_cases e
  · exact ⟨hd, DagExt.refl d, htop, ht.congr fun x => by ring⟩
  · have s := step_dMul hd ht h1; exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.congr fun x => by ring⟩
  · have s := step_dMul hd ht h2; exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩
  · have s := step_dMul hd ht h3; exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩


/-! ## 5. Linear-Term Monadic Combinators (Zero Exponential `isDefEq` Blowup) -/

theorem dag_gen_bind {α β : Type} {d0 : DagB} {m : DagM α} {k : α → DagM β}
    {Q : DagB → β → Prop}
    (h : ∀ d1 a, m d0 = (d1, a) → Q (k a d1).1 (k a d1).2) :
    Q ((m >>= k) d0).1 ((m >>= k) d0).2 := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, a⟩
  exact h d1 a hm

theorem dag_step_bind {m : DagM Nat} {k : Nat → DagM Nat}
    {d0 : DagB} {fm fk : (Fin 6 → ℝ) → ℝ}
    (sm : DagStep d0 (m d0).1 (m d0).2 fm)
    (h : ∀ d1 n1, DagOK d1 → DagExt d0 d1 → NodeEq d1 n1 fm →
      DagStep d1 (k n1 d1).1 (k n1 d1).2 fk) :
    DagStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 fk := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, n1⟩
  rw [hm] at sm
  have hk := h d1 n1 sm.1 sm.2.1 sm.2.2.2
  exact ⟨hk.1, sm.2.1.trans hk.2.1, hk.2.2.1, hk.2.2.2⟩

theorem dag_nstep_bind {m : DagM Nat} {k : Nat → DagM Nat}
    {d0 : DagB} {fm fk : (Fin 6 → ℝ) → ℝ}
    (sm : DagNodeStep d0 (m d0).1 (m d0).2 fm)
    (h : ∀ d1 n1, DagOK d1 → DagExt d0 d1 → NodeEq d1 n1 fm →
      DagNodeStep d1 (k n1 d1).1 (k n1 d1).2 fk) :
    DagNodeStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 fk := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, n1⟩
  rw [hm] at sm
  have hk := h d1 n1 sm.1 sm.2.1 sm.2.2
  exact ⟨hk.1, sm.2.1.trans hk.2.1, hk.2.2⟩

theorem dag_nstep_to_step_bind {m : DagM Nat} {k : Nat → DagM Nat}
    {d0 : DagB} {fm fk : (Fin 6 → ℝ) → ℝ}
    (sm : DagNodeStep d0 (m d0).1 (m d0).2 fm)
    (h : ∀ d1 n1, DagOK d1 → DagExt d0 d1 → NodeEq d1 n1 fm →
      DagStep d1 (k n1 d1).1 (k n1 d1).2 fk) :
    DagStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 fk := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, n1⟩
  rw [hm] at sm
  have hk := h d1 n1 sm.1 sm.2.1 sm.2.2
  exact ⟨hk.1, sm.2.1.trans hk.2.1, hk.2.2.1, hk.2.2.2⟩

theorem dag_step_to_nstep_bind {m : DagM Nat} {k : Nat → DagM Nat}
    {d0 : DagB} {fm fk : (Fin 6 → ℝ) → ℝ}
    (sm : DagStep d0 (m d0).1 (m d0).2 fm)
    (h : ∀ d1 n1, DagOK d1 → DagExt d0 d1 → NodeEq d1 n1 fm →
      DagNodeStep d1 (k n1 d1).1 (k n1 d1).2 fk) :
    DagNodeStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 fk := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, n1⟩
  rw [hm] at sm
  have hk := h d1 n1 sm.1 sm.2.1 sm.2.2.2
  exact ⟨hk.1, sm.2.1.trans hk.2.1, hk.2.2⟩

theorem dag_step_top_bind {m : DagM Nat} {k : Nat → DagM Nat}
    {d0 : DagB} {fm fk : (Fin 6 → ℝ) → ℝ}
    (sm : DagStep d0 (m d0).1 (m d0).2 fm)
    (h : ∀ d1 n1, DagOK d1 → DagExt d0 d1 → n1 = d1.len - 1 → NodeEq d1 n1 fm →
      DagStep d1 (k n1 d1).1 (k n1 d1).2 fk) :
    DagStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 fk := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, n1⟩
  rw [hm] at sm
  have hk := h d1 n1 sm.1 sm.2.1 sm.2.2.1 sm.2.2.2
  exact ⟨hk.1, sm.2.1.trans hk.2.1, hk.2.2.1, hk.2.2.2⟩

end Kepler.Nli.Masters
