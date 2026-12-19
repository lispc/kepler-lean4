/-
Kepler.Nli.T11Direct.K2Align — Unified `Flat56` Soundness & Alignment Bridge for `T11Direct`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.K2Core
public import Kepler.Nli.Certs.T11Direct.PadeMatan
public import Kepler.Nli.Certs.T11Direct.K2Flat56Sound

@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.T11Direct.K2Align

open Kepler.Text
open Kepler.Nli.T11Direct.K2Core
open Kepler.Nli.T11Direct.PadeMatan
open Kepler.Nli.T11Direct.K2Flat56Sound
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 boxValidB mk2 mkc mks mk7)
open Kepler.Nli.Engines.LpCompact (mkFlatBox56
  pEvalRootFlat56 pSlackOk56 FlatJet6 Tree4 SJet56 SBox56 sFuseNodes56 sRule56
  sEvalRoot56 lpLit7S56 flatBox56ToSBox)

/-! ## 1. Real interpretation of `CQR`, `valLit`, `evalPt`, `FoldC` -/

noncomputable def cqrToR (x : CQR) : ℝ := (x.n : ℝ) / ((x.d : ℝ) + 1)

theorem cqr_lt_iff {a b : CQR} (h : a.lt b = true) : cqrToR a < cqrToR b := by
  simp only [CQR.lt, decide_eq_true_eq] at h
  unfold cqrToR; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast h

private theorem qrToQ_cqrToOxQR (x : CQR) : (qrToQ (cqrToOxQR x) : ℝ) = cqrToR x := by
  unfold qrToQ cqrToOxQR cqrToR; push_cast; rfl

noncomputable def valLit : Nat → ℝ
  | 0 => Real.pi / 2 | 1 => sol0 | 2 => const1 * (25 / 13 : ℝ) | 3 => (1 + const1) * Real.pi | 4 => Real.pi / 4 | _ => 0

/-- Pointwise real evaluation step directly on `CNode`. -/
noncomputable def evalPt {d : Nat} (x : Fin d → ℝ) (prev : List ℝ) (nd : CNode) : Option ℝ :=
  match nd.op with
  | 0 => some (cqrToR nd.p0)
  | 1 => if h : nd.a < d then some (x ⟨nd.a, h⟩) else none
  | 2 => match idxGetC prev nd.a, idxGetC prev nd.b with | some A, some B => some (A + B) | _, _ => none
  | 3 => match idxGetC prev nd.a, idxGetC prev nd.b with | some A, some B => some (A - B) | _, _ => none
  | 4 => match idxGetC prev nd.a, idxGetC prev nd.b with | some A, some B => some (A * B) | _, _ => none
  | 5 => match idxGetC prev nd.a with | some A => some A⁻¹ | none => none
  | 6 => match idxGetC prev nd.a with | some A => some (Real.sqrt A) | none => none
  | 7 => if nd.a < 5 then some (valLit nd.a) else none
  | 11 => match idxGetC prev nd.a with | some A => some (Real.arctan A) | none => none
  | _ => none

/-- Polymorphic option fold over `List α`. -/
def FoldC {α β : Type} (step : List β → α → Option β) : List α → List β → Option (List β)
  | [], acc => some acc
  | nd :: rest, acc => match step acc nd with | none => none | some v => FoldC step rest (v :: acc)

/-! ## 2. Polymorphic `{d : Nat}` `Flat56` leaf soundness (`coreLeaf_pos`) -/

private def pad6d {d : Nat} (x : Fin d → ℝ) : Fin 6 → ℝ := fun i => if h : i.val < d then x ⟨i.val, h⟩ else 0

private theorem mem_finToBox6 {d : Nat} {lo hi : Fin d → CQR} {x : Fin d → ℝ}
    (hx : ∀ i : Fin d, cqrToR (lo i) ≤ x i ∧ x i ≤ cqrToR (hi i)) : boxMem6 (finToBox6 lo hi) (pad6d x) := fun i => by
  have hpad : ∀ k : Nat, (qrToQ (if h : k < d then cqrToOxQR (lo ⟨k, h⟩) else OxI.dZero) : ℝ) ≤
      (if h : k < d then x ⟨k, h⟩ else 0) ∧
      (if h : k < d then x ⟨k, h⟩ else 0) ≤
      (qrToQ (if h : k < d then cqrToOxQR (hi ⟨k, h⟩) else OxI.dZero) : ℝ) := fun k => by
    split_ifs with h
    · rw [qrToQ_cqrToOxQR, qrToQ_cqrToOxQR]; exact hx ⟨k, h⟩
    · norm_num [qrToQ, OxI.dZero]
  fin_cases i <;> exact hpad _

private theorem nthOptF_some_of_lt {α : Type} : ∀ (l : List α) (k : Nat), k < l.length → ∃ v, nthOptF l k = some v
  | [], _, hk => by simp at hk
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, k + 1, hk => nthOptF_some_of_lt xs k (by simp at hk; omega)

private theorem idxGetF_some_of_lt {α : Type} (l : List α) {i : Nat} (hi : i < l.length) : ∃ v, idxGetF l i = some v :=
  nthOptF_some_of_lt l (l.length - 1 - i) (by omega)

private theorem idxGetF_cons_lt {α : Type} (v : α) (l : List α) {k : Nat} (hk : k < l.length) :
    idxGetF (v :: l) k = idxGetF l k := by
  unfold idxGetF; rw [show (v :: l).length - 1 - k = (l.length - 1 - k) + 1 by simp; omega]; rfl

private theorem idxGetF_cons_self {α : Type} (v : α) (l : List α) : idxGetF (v :: l) l.length = some v := by
  unfold idxGetF; simp [nthOptF]

private theorem foldF_append {α β : Type} (step : List β → α → Option β)
    (l₁ l₂ : List α) (acc mid out : List β) (h1 : FoldF step l₁ acc = some mid) (h2 : FoldF step l₂ mid = some out) :
    FoldF step (l₁ ++ l₂) acc = some out := by
  induction l₁ generalizing acc with
  | nil => simp only [List.nil_append, FoldF, Option.some.injEq] at h1 ⊢; subst h1; exact h2
  | cons a rest ih =>
    simp only [List.cons_append, FoldF] at h1 ⊢
    cases h : step acc a with | none => simp [h] at h1 | some v => simp only [h] at h1; exact ih (v :: acc) h1

private theorem pFuse_evalPt_align {d : Nat} (hd : d ≤ 6) (sbox : SBox56) (x : Fin d → ℝ) :
    ∀ (nodes : List CNode) (len : Nat) (pre : Tree4 SJet56) (last : Option SJet56)
      (acc : List ((Fin 6 → ℝ) → ℝ)) (prev : List ℝ) (out : SJet56) (outP : List ℝ),
      len = acc.length → acc.length = prev.length + 2 →
      idxGetF acc 0 = some (fun _ => Real.pi) → idxGetF acc 1 = some (fun _ => sol0) →
      (∀ k < prev.length, idxGetC prev k = (idxGetF acc (k + 2)).map (fun f => f (pad6d x))) →
      sFuseNodes56 false lpLit7S56 sbox (nodes.map (cNodeToOx6D d)) len pre last = some out →
      FoldC (evalPt x) nodes prev = some outP →
      ∃ outF, FoldF evalFlatFunI (nodes.map (cNodeToOx6D d)) acc = some outF ∧
        outF.length = outP.length + 2 ∧
        (∀ k < outP.length, idxGetC outP k = (idxGetF outF (k + 2)).map (fun f => f (pad6d x)))
  | [], _, _, _, acc, prev, _, outP, _, hl2, _, _, hinv, _, hpt => by
      simp only [FoldC, Option.some.injEq] at hpt; subst hpt; exact ⟨acc, rfl, hl2, hinv⟩
  | nd :: rest, len, pre, _, acc, prev, out, outP, hlen, hl2, h0, h1, hinv, hfuse, hpt => by
      simp only [List.map_cons, sFuseNodes56] at hfuse; split at hfuse
      · rename_i hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; have hkids := hok.2
        cases hR : sRule56 false lpLit7S56 sbox pre (cNodeToOx6D d nd) with
        | none => simp [hR] at hfuse
        | some R =>
          simp only [hR] at hfuse; simp only [FoldC] at hpt
          cases hv : evalPt x prev nd with
          | none => simp [hv] at hpt
          | some v =>
            simp only [hv] at hpt
            have hlookup : ∀ k, k < prev.length → ∃ fk, idxGetF acc (k + 2) = some fk ∧ idxGetC prev k = some (fk (pad6d x)) := fun k hk => by
              obtain ⟨fk, hfk⟩ := idxGetF_some_of_lt acc (i := k + 2) (by omega)
              have hp := hinv k hk; rw [hfk] at hp; exact ⟨fk, hfk, hp⟩
            have hstep : ∃ fr, evalFlatFunI acc (cNodeToOx6D d nd) = some fr ∧ fr (pad6d x) = v := by
              rcases nd with ⟨op, a, b, p0, p1, p2, p3⟩
              match op with
              | 0 => simp only [evalPt, Option.some.injEq] at hv; subst hv; exact ⟨fun _ => (qrToQ (cqrToOxQR p0) : ℝ), rfl, qrToQ_cqrToOxQR p0⟩
              | 1 =>
                unfold cNodeToOx6D at hR ⊢; dsimp only at hR ⊢
                by_cases ha : a < d
                · simp only [ha, ↓reduceIte] at hR ⊢; simp only [evalPt, ha, ↓reduceDIte, Option.some.injEq] at hv; subst hv
                  have ha6 : a < 6 := by omega
                  exact ⟨fun z => z ⟨a, ha6⟩, by simp [evalFlatFunI, mk2, ha6], by simp [pad6d, ha]⟩
                · simp only [ha, ↓reduceIte] at hR; simp [sRule56, mk7, lpLit7S56] at hR
              | 2 =>
                have hk : a < prev.length ∧ b < prev.length := by simp [cNodeToOx6D, OxI.pKidsOK, mk2, hlen, hl2] at hkids; omega
                obtain ⟨fa, hfa, haP⟩ := hlookup a hk.1; obtain ⟨fb, hfb, hbP⟩ := hlookup b hk.2
                simp only [evalPt, haP, hbP, Option.some.injEq] at hv; subst hv
                exact ⟨fun z => fa z + fb z, by simp [cNodeToOx6D, evalFlatFunI, mk2, hfa, hfb], rfl⟩
              | 3 =>
                have hk : a < prev.length ∧ b < prev.length := by simp [cNodeToOx6D, OxI.pKidsOK, mk2, hlen, hl2] at hkids; omega
                obtain ⟨fa, hfa, haP⟩ := hlookup a hk.1; obtain ⟨fb, hfb, hbP⟩ := hlookup b hk.2
                simp only [evalPt, haP, hbP, Option.some.injEq] at hv; subst hv
                exact ⟨fun z => fa z - fb z, by simp [cNodeToOx6D, evalFlatFunI, mk2, hfa, hfb], rfl⟩
              | 4 =>
                have hk : a < prev.length ∧ b < prev.length := by simp [cNodeToOx6D, OxI.pKidsOK, mk2, hlen, hl2] at hkids; omega
                obtain ⟨fa, hfa, haP⟩ := hlookup a hk.1; obtain ⟨fb, hfb, hbP⟩ := hlookup b hk.2
                simp only [evalPt, haP, hbP, Option.some.injEq] at hv; subst hv
                exact ⟨fun z => fa z * fb z, by simp [cNodeToOx6D, evalFlatFunI, mk2, hfa, hfb], rfl⟩
              | 5 =>
                have hk : a < prev.length := by simp [cNodeToOx6D, OxI.pKidsOK, mk2, hlen, hl2] at hkids; omega
                obtain ⟨fa, hfa, haP⟩ := hlookup a hk
                simp only [evalPt, haP, Option.some.injEq] at hv; subst hv
                exact ⟨fun z => (fa z)⁻¹, by simp [cNodeToOx6D, evalFlatFunI, mk2, hfa], rfl⟩
              | 6 =>
                have hk : a < prev.length := by simp [cNodeToOx6D, OxI.pKidsOK, mks, hlen, hl2] at hkids; omega
                obtain ⟨fa, hfa, haP⟩ := hlookup a hk
                simp only [evalPt, haP, Option.some.injEq] at hv; subst hv
                exact ⟨fun z => Real.sqrt (fa z), by simp [cNodeToOx6D, evalFlatFunI, mks, hfa], rfl⟩
              | 7 =>
                match a with
                | 0 => simp only [evalPt, show (0 : Nat) < 5 by decide, ↓reduceIte, valLit, Option.some.injEq] at hv; subst hv; exact ⟨fun _ => Real.pi / 2, rfl, rfl⟩
                | 1 => simp only [evalPt, show (1 : Nat) < 5 by decide, ↓reduceIte, valLit, Option.some.injEq] at hv; subst hv; exact ⟨fun _ => sol0, rfl, rfl⟩
                | 2 => simp only [evalPt, show (2 : Nat) < 5 by decide, ↓reduceIte, valLit, Option.some.injEq] at hv; subst hv; exact ⟨fun _ => (25 / 13 : ℝ) * const1, rfl, by ring⟩
                | 3 => simp only [evalPt, show (3 : Nat) < 5 by decide, ↓reduceIte, valLit, Option.some.injEq] at hv; subst hv
                       exact ⟨fun _ => Real.pi + sol0, by simp [cNodeToOx6D, evalFlatFunI, mk2, h0, h1], one_add_const1_mul_pi.symm⟩
                | 4 => simp only [evalPt, show (4 : Nat) < 5 by decide, ↓reduceIte, valLit, Option.some.injEq] at hv; subst hv; exact ⟨fun _ => Real.pi / 4, rfl, rfl⟩
                | _ + 5 => simp [cNodeToOx6D, sRule56, mk7, lpLit7S56] at hR
              | 11 =>
                have hk : a < prev.length := by simp [cNodeToOx6D, OxI.pKidsOK, mk2, hlen, hl2] at hkids; omega
                obtain ⟨fa, hfa, haP⟩ := hlookup a hk
                simp only [evalPt, haP, Option.some.injEq] at hv; subst hv
                exact ⟨fun z => Real.arctan (fa z), by simp [cNodeToOx6D, evalFlatFunI, mk2, hfa], rfl⟩
              | 8 | 9 | 10 | _ + 12 => simp [cNodeToOx6D, sRule56, mk7, lpLit7S56] at hR
            obtain ⟨fr, hfr, hfrv⟩ := hstep
            have hinv' : ∀ k < (v :: prev).length, idxGetC (v :: prev) k = (idxGetF (fr :: acc) (k + 2)).map (fun f => f (pad6d x)) := fun k hk => by
              simp only [List.length_cons] at hk
              by_cases hkeq : k = prev.length
              · subst hkeq; rw [show prev.length + 2 = acc.length from hl2.symm, idxGetF_cons_self, Option.map_some, hfrv]
                unfold idxGetC; simp [nthOptC]
              · have hklt : k < prev.length := by omega
                rw [idxGetF_cons_lt _ _ (by omega), show idxGetC (v :: prev) k = idxGetC prev k by
                  unfold idxGetC; rw [show (v :: prev).length - 1 - k = (prev.length - 1 - k) + 1 by simp; omega]; rfl]
                exact hinv k hklt
            obtain ⟨outF, houtF, hlenF, hinvF⟩ :=
              pFuse_evalPt_align hd sbox x rest (len + 1) _ (some R) (fr :: acc) (v :: prev) out outP
                (by simp [hlen]) (by simp [hl2]) (by rw [idxGetF_cons_lt _ _ (by omega)]; exact h0)
                (by rw [idxGetF_cons_lt _ _ (by omega)]; exact h1) hinv' hfuse hpt
            exact ⟨outF, by simp only [List.map_cons, FoldF, hfr]; exact houtF, hlenF, hinvF⟩
      · cases hfuse

/-- Polymorphic `{d : Nat}` pointwise leaf positivity from `cCheckFlat56`. -/
theorem coreLeaf_pos {d : Nat} (lo hi : Fin d → CQR) (nodes : List CNode)
    (hchk : cCheckFlat56 lo hi nodes = true) (x : Fin d → ℝ)
    (hx : ∀ i : Fin d, cqrToR (lo i) ≤ x i ∧ x i ≤ cqrToR (hi i))
    {v : ℝ} {vs : List ℝ} (hpt : FoldC (evalPt x) nodes [] = some (v :: vs)) : 0 < v := by
  unfold cCheckFlat56 at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hd, hv⟩, hbody⟩ := hchk
  set b := finToBox6 lo hi; set fb := mkFlatBox56 b
  cases heval : pEvalRootFlat56 fb (cNodesToOx6 d nodes) with
  | none => simp [heval] at hbody
  | some root =>
    simp only [heval] at hbody
    have hwalk : ∃ sroot, sFuseNodes56 false lpLit7S56 (flatBox56ToSBox fb) (cNodesToOx6 d nodes) 0 .empty none = some sroot := by
      unfold pEvalRootFlat56 at heval; rw [Kepler.Nli.Engines.LpCompact.sEvalRoot56_eq] at heval
      unfold Kepler.Nli.Engines.LpCompact.sEvalRoot56Spec at heval
      cases hw : sFuseNodes56 false lpLit7S56 (flatBox56ToSBox fb) (cNodesToOx6 d nodes) 0 .empty none with
      | none => simp [hw] at heval | some sr => exact ⟨sr, rfl⟩
    obtain ⟨sroot, hwalk⟩ := hwalk
    have hpre2 : ∃ pre2 last2, sFuseNodes56 false lpLit7S56 (flatBox56ToSBox fb) (nodes.map (cNodeToOx6D d)) 2 pre2 last2 = some sroot := by
      unfold cNodesToOx6 at hwalk
      simp only [List.cons_append, List.nil_append, sFuseNodes56, OxI.pKidsOK, mk7, sRule56, lpLit7S56] at hwalk
      exact ⟨_, _, hwalk⟩
    obtain ⟨pre2, last2, hfuseRest⟩ := hpre2
    let acc2 : List ((Fin 6 → ℝ) → ℝ) := [fun _ => sol0, fun _ => Real.pi]
    obtain ⟨outF, houtF, hlenF, hinvF⟩ :=
      pFuse_evalPt_align hd (flatBox56ToSBox fb) x nodes 2 pre2 last2 acc2 [] sroot (v :: vs)
        rfl rfl rfl rfl (fun k hk => by simp at hk) hfuseRest hpt
    cases outF with
    | nil => simp at hlenF
    | cons ff fs =>
      have hff_eq : ff (pad6d x) = v := by
        have hk := hinvF vs.length (by simp)
        rw [show idxGetC (v :: vs) vs.length = some v by unfold idxGetC; simp [nthOptC],
            show vs.length + 2 = fs.length by simp at hlenF; omega, idxGetF_cons_self, Option.map_some] at hk
        exact (Option.some.inj hk).symm
      have hfoldAll : FoldF evalFlatFunI (cNodesToOx6 d nodes) [] = some (ff :: fs) :=
        foldF_append evalFlatFunI [mk7 2, mk7 3] (nodes.map (cNodeToOx6D d)) [] acc2 (ff :: fs) rfl houtF
      have hpos := k2SlackOk56_pos hv (k2EvalRootFlat56_sound hv hfoldAll heval) hbody (pad6d x) (mem_finToBox6 hx)
      rwa [hff_eq] at hpos

/-! ## 3. Universal `checkTree_sound` for top-down guillotine cover trees -/

def symHolds {d : Nat} (sm : SymMode) (x : Fin d → ℝ) : Prop :=
  match sm with
  | .none => True
  | .ord12 => ∀ (h0 : 0 < d) (h1 : 1 < d), x ⟨0, h0⟩ ≤ x ⟨1, h1⟩
  | .ord23 => ∀ (h1 : 1 < d) (h2 : 2 < d), x ⟨1, h1⟩ ≤ x ⟨2, h2⟩
  | .ord123 =>
      (∀ (h0 : 0 < d) (h1 : 1 < d), x ⟨0, h0⟩ ≤ x ⟨1, h1⟩) ∧
      (∀ (h1 : 1 < d) (h2 : 2 < d), x ⟨1, h1⟩ ≤ x ⟨2, h2⟩)

theorem checkTree_sound {d : Nat} (mkDag : Nat → SqHint → List CNode) (sm : SymMode)
    (lo hi : Fin d → CQR) (t : CTree d) (hchk : checkTree mkDag sm lo hi t = true)
    (x : Fin d → ℝ) (hx : ∀ i : Fin d, cqrToR (lo i) ≤ x i ∧ x i ≤ cqrToR (hi i)) (hsym : symHolds sm x) :
    ∃ tag sq, ∀ v vs, FoldC (evalPt x) (mkDag tag sq) [] = some (v :: vs) → 0 < v := by
  induction t generalizing lo hi with
  | sym i j =>
    dsimp only [checkTree] at hchk; rw [Bool.and_eq_true] at hchk
    have hlt := cqr_lt_iff hchk.2; have hi_le := (hx i).1; have hj_le := (hx j).2
    have hij : x i ≤ x j := by
      cases sm with
      | none => simp [symAllowed] at hchk
      | ord12 =>
        simp only [symAllowed, Bool.and_eq_true, beq_iff_eq] at hchk
        have h0d : 0 < d := by omega
        have h1d : 1 < d := by omega
        rw [Fin.ext hchk.1.1 (a := i) (b := ⟨0, h0d⟩), Fin.ext hchk.1.2 (a := j) (b := ⟨1, h1d⟩)]; exact hsym h0d h1d
      | ord23 =>
        simp only [symAllowed, Bool.and_eq_true, beq_iff_eq] at hchk
        have h1d : 1 < d := by omega
        have h2d : 2 < d := by omega
        rw [Fin.ext hchk.1.1 (a := i) (b := ⟨1, h1d⟩), Fin.ext hchk.1.2 (a := j) (b := ⟨2, h2d⟩)]; exact hsym h1d h2d
      | ord123 =>
        simp only [symAllowed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk.1 with ⟨hi0, hj1⟩ | ⟨hi1, hj2⟩
        · have h0d : 0 < d := by omega
          have h1d : 1 < d := by omega
          rw [Fin.ext hi0 (a := i) (b := ⟨0, h0d⟩), Fin.ext hj1 (a := j) (b := ⟨1, h1d⟩)]; exact hsym.1 h0d h1d
        · have h1d : 1 < d := by omega
          have h2d : 2 < d := by omega
          rw [Fin.ext hi1 (a := i) (b := ⟨1, h1d⟩), Fin.ext hj2 (a := j) (b := ⟨2, h2d⟩)]; exact hsym.2 h1d h2d
    linarith
  | leaf tag _ _ sq => exact ⟨tag, sq, fun v vs hpt => coreLeaf_pos lo hi (mkDag tag sq) hchk x hx hpt⟩
  | split axis mid l r ihl ihr =>
    dsimp only [checkTree] at hchk; rw [Bool.and_eq_true] at hchk
    rcases le_total (x axis) (cqrToR mid) with hle | hge
    · refine ihl lo (updFin hi axis mid) hchk.1 fun i => ?_
      unfold updFin; by_cases h : i = axis
      · subst h; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
      · simp only [h, ↓reduceIte]; exact hx i
    · refine ihr (updFin lo axis mid) hi hchk.2 fun i => ?_
      unfold updFin; by_cases h : i = axis
      · subst h; simp only [↓reduceIte]; exact ⟨hge, (hx i).2⟩
      · simp only [h, ↓reduceIte]; exact hx i

/-! ## 5. Composable relative-offset `FoldC` alignment lemmas -/

theorem FoldC_append {α β : Type} (step : List β → α → Option β)
    (l₁ l₂ : List α) (acc mid : List β) (h1 : FoldC step l₁ acc = some mid) :
    FoldC step (l₁ ++ l₂) acc = FoldC step l₂ mid := by
  induction l₁ generalizing acc with
  | nil => simp only [FoldC, Option.some.injEq] at h1; subst h1; rfl
  | cons a as ih =>
    simp only [List.cons_append, FoldC] at h1 ⊢
    cases hs : step acc a with | none => simp [hs] at h1 | some v => simp only [hs] at h1; exact ih (v :: acc) h1

theorem FoldC_append_of {α β : Type} (step : List β → α → Option β)
    {l₁ l₁' l₂ : List α} {acc mid : List β} (heq : l₁ = l₁') (h1 : FoldC step l₁' acc = some mid) :
    FoldC step (l₁ ++ l₂) acc = FoldC step l₂ mid := by subst heq; exact FoldC_append step l₁ l₂ acc mid h1

theorem idxGetC_cons_self {β : Type} (v : β) (l : List β) : idxGetC (v :: l) l.length = some v := by
  unfold idxGetC; simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, nthOptC]

theorem idxGetC_cons_self' {β : Type} (v : β) (l : List β) {k : Nat} (hk : k ≤ l.length ∧ l.length ≤ k) :
    idxGetC (v :: l) k = some v := by
  obtain rfl : k = l.length := by omega
  exact idxGetC_cons_self v l

theorem idxGetC_cons_lt {β : Type} (v : β) (l : List β) {k : Nat} (hk : k < l.length) :
    idxGetC (v :: l) k = idxGetC l k := by
  unfold idxGetC; rw [show (v :: l).length - 1 - k = (l.length - 1 - k) + 1 by simp; omega]; rfl

private theorem nthOptC_append_left {β : Type} : ∀ (r s : List β) (k : Nat), k < r.length →
    nthOptC (r ++ s) k = nthOptC r k
  | [], _, _, hk => by simp at hk
  | _ :: _, _, 0, _ => rfl
  | _ :: rs, s, k + 1, hk => nthOptC_append_left rs s k (by simp at hk; omega)

private theorem idxGetC_append_lt {β : Type} (r prev : List β) {k : Nat} (hk : k < prev.length) :
    idxGetC (r ++ prev) k = idxGetC prev k := by
  induction r with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append, idxGetC_cons_lt _ _ (by simp; omega), ih]

private theorem idxGetC_append_rel {β : Type} (r prev : List β) {j : Nat} (hj : j < r.length) :
    idxGetC (r ++ prev) (prev.length + j) = idxGetC r j := by
  unfold idxGetC
  rw [show (r ++ prev).length - 1 - (prev.length + j) = r.length - 1 - j by simp; omega]
  exact nthOptC_append_left r prev (r.length - 1 - j) (by omega)

private theorem idxGetC_append_ge_of {β : Type} (r prev : List β) {k n : Nat}
    (hn : prev.length = n) (hge : n ≤ k) (hlt : k - n < r.length) :
    idxGetC (r ++ prev) k = idxGetC r (k - n) := by
  subst hn
  have heq : k = prev.length + (k - prev.length) := by omega
  conv_lhs => rw [heq]
  exact idxGetC_append_rel r prev hlt

private theorem idxGetC_append_lt_of {β : Type} (r prev : List β) {k n : Nat}
    (hn : prev.length = n) (hk : k < n) :
    idxGetC (r ++ prev) k = idxGetC prev k := by
  subst hn; exact idxGetC_append_lt r prev hk

private theorem FoldC_step_cst {d : Nat} {x : Fin d → ℝ} {c : CQR} {rest : List CNode}
    {r prev : List ℝ} :
    FoldC (evalPt x) (nCst c :: rest) (r ++ prev) =
      FoldC (evalPt x) rest ((cqrToR c :: r) ++ prev) := rfl

private theorem FoldC_step_lit {d : Nat} {x : Fin d → ℝ} {k : Nat} {rest : List CNode}
    {r prev : List ℝ} (hk : k < 5) :
    FoldC (evalPt x) (nLit k :: rest) (r ++ prev) =
      FoldC (evalPt x) rest ((valLit k :: r) ++ prev) := by
  simp only [FoldC, evalPt, nLit, hk, ↓reduceIte, List.cons_append]

private theorem FoldC_step_add {d : Nat} {x : Fin d → ℝ} {a b : Nat} {rest : List CNode}
    {r prev : List ℝ} {va vb : ℝ}
    (ha : idxGetC (r ++ prev) a = some va) (hb : idxGetC (r ++ prev) b = some vb) :
    FoldC (evalPt x) (nAdd a b :: rest) (r ++ prev) =
      FoldC (evalPt x) rest (((va + vb) :: r) ++ prev) := by
  simp only [FoldC, evalPt, nAdd, ha, hb, List.cons_append]

private theorem FoldC_step_sub {d : Nat} {x : Fin d → ℝ} {a b : Nat} {rest : List CNode}
    {r prev : List ℝ} {va vb : ℝ}
    (ha : idxGetC (r ++ prev) a = some va) (hb : idxGetC (r ++ prev) b = some vb) :
    FoldC (evalPt x) (nSub a b :: rest) (r ++ prev) =
      FoldC (evalPt x) rest (((va - vb) :: r) ++ prev) := by
  simp only [FoldC, evalPt, nSub, ha, hb, List.cons_append]

private theorem FoldC_step_mul {d : Nat} {x : Fin d → ℝ} {a b : Nat} {rest : List CNode}
    {r prev : List ℝ} {va vb : ℝ}
    (ha : idxGetC (r ++ prev) a = some va) (hb : idxGetC (r ++ prev) b = some vb) :
    FoldC (evalPt x) (nMul a b :: rest) (r ++ prev) =
      FoldC (evalPt x) rest (((va * vb) :: r) ++ prev) := by
  simp only [FoldC, evalPt, nMul, ha, hb, List.cons_append]

private theorem FoldC_step_inv {d : Nat} {x : Fin d → ℝ} {a : Nat} {rest : List CNode}
    {r prev : List ℝ} {va : ℝ} (ha : idxGetC (r ++ prev) a = some va) :
    FoldC (evalPt x) (nInv a :: rest) (r ++ prev) =
      FoldC (evalPt x) rest ((va⁻¹ :: r) ++ prev) := by
  simp only [FoldC, evalPt, nInv, ha, List.cons_append]

private theorem FoldC_step_atan {d : Nat} {x : Fin d → ℝ} {a : Nat} {rest : List CNode}
    {r prev : List ℝ} {va : ℝ} (ha : idxGetC (r ++ prev) a = some va) :
    FoldC (evalPt x) (nAtan a :: rest) (r ++ prev) =
      FoldC (evalPt x) rest ((Real.arctan va :: r) ++ prev) := by
  simp only [FoldC, evalPt, nAtan, ha, List.cons_append]

private theorem FoldC_step_nil {d : Nat} {x : Fin d → ℝ} {r prev : List ℝ} :
    FoldC (evalPt x) [] (r ++ prev) = some (r ++ prev) := rfl

private theorem FoldC_exists_of_append {d : Nat} {x : Fin d → ℝ} {nodes : List CNode}
    {prev r : List ℝ} {m : Nat} {k : Nat} {v : ℝ}
    (hf : FoldC (evalPt x) nodes ([] ++ prev) = some (r ++ prev))
    (hr : r.length = m)
    (hget : idxGetC (r ++ prev) k = some v) :
    ∃ out : List ℝ, FoldC (evalPt x) nodes prev = some out ∧
      out.length = prev.length + m ∧ idxGetC out k = some v ∧
      (∀ i < prev.length, idxGetC out i = idxGetC prev i) :=
  ⟨r ++ prev, hf, by simp [hr, Nat.add_comm], hget, fun _ hi => idxGetC_append_lt r prev hi⟩

private theorem idxGetC_rel_rfl {β : Type} {r prev : List β} {j : Nat} {v : β}
    (hj : j < r.length) (hv : idxGetC r j = some v) :
    idxGetC (r ++ prev) (prev.length + j) = some v := by
  rw [idxGetC_append_rel r prev hj]; exact hv

private theorem idxGetC_ge_rfl {β : Type} {r prev : List β} {k n : Nat} {v : β}
    (hn : prev.length = n) (hge : n ≤ k) (hlt : k - n < r.length) (hv : idxGetC r (k - n) = some v) :
    idxGetC (r ++ prev) k = some v := by
  rw [idxGetC_append_ge_of r prev hn hge hlt]; exact hv

private theorem idxGetC_lt_rfl {β : Type} {r prev : List β} {k n : Nat} {v : β}
    (hn : prev.length = n) (hk : k < n) (hv : idxGetC prev k = some v) :
    idxGetC (r ++ prev) k = some v := by
  rw [idxGetC_append_lt_of r prev hn hk]; exact hv

private def ExtN (n : Nat) (a b : List ℝ) : Prop :=
  ∀ i < n, idxGetC b i = idxGetC a i

private theorem ExtN.get {n : Nat} {a b : List ℝ} (he : ExtN n a b) {i : Nat} {v : ℝ}
    (hi : i < n) (h : idxGetC a i = some v) : idxGetC b i = some v := by
  rw [he i hi]; exact h

private theorem ExtN.trans {m n : Nat} {a b c : List ℝ}
    (h1 : ExtN m a b) (h2 : ExtN n b c) (hmn : m ≤ n := by omega) : ExtN m a c :=
  fun i hi => by rw [h2 i (Nat.lt_of_lt_of_le hi hmn), h1 i hi]

private theorem fc_step {d : Nat} {x : Fin d → ℝ} {nd : CNode} {rest : List CNode}
    {acc : List ℝ} {n : Nat} {v : ℝ} {P : List ℝ → Prop}
    (hL : acc.length = n) (hv : evalPt x acc nd = some v)
    (k : ∀ (acc' : List ℝ) (w : ℝ), w = v → acc'.length = n + 1 →
      ExtN n acc acc' → idxGetC acc' n = some w →
      ∃ out, FoldC (evalPt x) rest acc' = some out ∧ P out) :
    ∃ out, FoldC (evalPt x) (nd :: rest) acc = some out ∧ P out := by
  simp only [FoldC, hv]
  exact k (v :: acc) v rfl (by simp [hL])
    (fun i hi => idxGetC_cons_lt _ _ (by omega))
    (by rw [← hL]; exact idxGetC_cons_self _ _)

private theorem fc_cst {d : Nat} {x : Fin d → ℝ} {c : CQR} {rest : List CNode}
    {acc : List ℝ} {n : Nat} {P : List ℝ → Prop} (hL : acc.length = n)
    (k : ∀ (acc' : List ℝ) (w : ℝ), w = cqrToR c → acc'.length = n + 1 →
      ExtN n acc acc' → idxGetC acc' n = some w →
      ∃ out, FoldC (evalPt x) rest acc' = some out ∧ P out) :
    ∃ out, FoldC (evalPt x) (nCst c :: rest) acc = some out ∧ P out :=
  fc_step hL rfl k

private theorem fc_add {d : Nat} {x : Fin d → ℝ} {a b : Nat} {rest : List CNode}
    {acc : List ℝ} {n : Nat} {va vb : ℝ} {P : List ℝ → Prop} (hL : acc.length = n)
    (ha : idxGetC acc a = some va) (hb : idxGetC acc b = some vb)
    (k : ∀ (acc' : List ℝ) (w : ℝ), w = va + vb → acc'.length = n + 1 →
      ExtN n acc acc' → idxGetC acc' n = some w →
      ∃ out, FoldC (evalPt x) rest acc' = some out ∧ P out) :
    ∃ out, FoldC (evalPt x) (nAdd a b :: rest) acc = some out ∧ P out :=
  fc_step hL (by simp only [evalPt, nAdd, ha, hb]) k

private theorem fc_sub {d : Nat} {x : Fin d → ℝ} {a b : Nat} {rest : List CNode}
    {acc : List ℝ} {n : Nat} {va vb : ℝ} {P : List ℝ → Prop} (hL : acc.length = n)
    (ha : idxGetC acc a = some va) (hb : idxGetC acc b = some vb)
    (k : ∀ (acc' : List ℝ) (w : ℝ), w = va - vb → acc'.length = n + 1 →
      ExtN n acc acc' → idxGetC acc' n = some w →
      ∃ out, FoldC (evalPt x) rest acc' = some out ∧ P out) :
    ∃ out, FoldC (evalPt x) (nSub a b :: rest) acc = some out ∧ P out :=
  fc_step hL (by simp only [evalPt, nSub, ha, hb]) k

private theorem fc_mul {d : Nat} {x : Fin d → ℝ} {a b : Nat} {rest : List CNode}
    {acc : List ℝ} {n : Nat} {va vb : ℝ} {P : List ℝ → Prop} (hL : acc.length = n)
    (ha : idxGetC acc a = some va) (hb : idxGetC acc b = some vb)
    (k : ∀ (acc' : List ℝ) (w : ℝ), w = va * vb → acc'.length = n + 1 →
      ExtN n acc acc' → idxGetC acc' n = some w →
      ∃ out, FoldC (evalPt x) rest acc' = some out ∧ P out) :
    ∃ out, FoldC (evalPt x) (nMul a b :: rest) acc = some out ∧ P out :=
  fc_step hL (by simp only [evalPt, nMul, ha, hb]) k

private theorem fc_inv {d : Nat} {x : Fin d → ℝ} {a : Nat} {rest : List CNode}
    {acc : List ℝ} {n : Nat} {va : ℝ} {P : List ℝ → Prop} (hL : acc.length = n)
    (ha : idxGetC acc a = some va)
    (k : ∀ (acc' : List ℝ) (w : ℝ), w = va⁻¹ → acc'.length = n + 1 →
      ExtN n acc acc' → idxGetC acc' n = some w →
      ∃ out, FoldC (evalPt x) rest acc' = some out ∧ P out) :
    ∃ out, FoldC (evalPt x) (nInv a :: rest) acc = some out ∧ P out :=
  fc_step hL (by simp only [evalPt, nInv, ha]) k

local macro "fc_get_rel" : tactic => `(tactic| first
  | exact idxGetC_rel_rfl (by simp only [List.length_cons, List.length_nil]; omega) rfl
  | (rw [idxGetC_append_lt _ _ (by assumption)]; assumption))

local macro "fc_step_rel" : tactic => `(tactic| repeat first
  | rw [FoldC_step_cst]
  | rw [FoldC_step_lit (by omega)]
  | (rw [FoldC_step_add]; (on_goal 2 => fc_get_rel); (on_goal 2 => fc_get_rel))
  | (rw [FoldC_step_sub]; (on_goal 2 => fc_get_rel); (on_goal 2 => fc_get_rel))
  | (rw [FoldC_step_mul]; (on_goal 2 => fc_get_rel); (on_goal 2 => fc_get_rel))
  | (rw [FoldC_step_inv]; (on_goal 2 => fc_get_rel))
  | (rw [FoldC_step_atan]; (on_goal 2 => fc_get_rel)))

local macro "fc_get_ge" hL:ident : tactic => `(tactic| first
  | exact idxGetC_ge_rfl $hL (by omega) (by simp only [List.length_cons, List.length_nil]; omega) rfl
  | (rw [idxGetC_append_lt_of _ _ $hL (by omega)]; assumption))

local macro "fc_step_ge" hL:ident : tactic => `(tactic| repeat first
  | rw [FoldC_step_cst]
  | rw [FoldC_step_lit (by omega)]
  | (rw [FoldC_step_add]; (on_goal 2 => fc_get_ge $hL); (on_goal 2 => fc_get_ge $hL))
  | (rw [FoldC_step_sub]; (on_goal 2 => fc_get_ge $hL); (on_goal 2 => fc_get_ge $hL))
  | (rw [FoldC_step_mul]; (on_goal 2 => fc_get_ge $hL); (on_goal 2 => fc_get_ge $hL))
  | (rw [FoldC_step_inv]; (on_goal 2 => fc_get_ge $hL))
  | (rw [FoldC_step_atan]; (on_goal 2 => fc_get_ge $hL)))

/-- Real evaluation of an `Aff3` linear form. -/
noncomputable def evalAff3 (a : Aff3) (y1 y2 y3 : ℝ) : ℝ :=
  cqrToR a.c0 + cqrToR a.c1 * y1 + cqrToR a.c2 * y2 + cqrToR a.c3 * y3

theorem FoldC_pushAff3 {d : Nat} (x : Fin d → ℝ) (prev : List ℝ) (v0 v1 v2 : Nat) (y1 y2 y3 : ℝ) (c0 c1 c2 c3 : CQR)
    (hv0 : v0 < prev.length) (hv1 : v1 < prev.length) (hv2 : v2 < prev.length)
    (h0 : idxGetC prev v0 = some y1) (h1 : idxGetC prev v1 = some y2) (h2 : idxGetC prev v2 = some y3) :
    ∃ out : List ℝ, FoldC (evalPt x) (pushAff3 prev.length v0 v1 v2 c0 c1 c2 c3) prev = some out ∧
      out.length = prev.length + 10 ∧
      idxGetC out (prev.length + 9) = some (cqrToR c0 + cqrToR c1 * y1 + cqrToR c2 * y2 + cqrToR c3 * y3) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  change ∃ out, FoldC (evalPt x) (pushAff3 prev.length v0 v1 v2 c0 c1 c2 c3) ([] ++ prev) = some out ∧ _
  unfold pushAff3; fc_step_rel
  refine ⟨_, FoldC_step_nil, ?_, ?_, fun k hk => idxGetC_append_lt _ prev hk⟩
  · simp
  · exact idxGetC_rel_rfl (by simp only [List.length_cons, List.length_nil]; omega) rfl

theorem FoldC_pushDelta {d : Nat} (x : Fin d → ℝ) (prev : List ℝ) (i1 i2 i3 i4 i5 i6 : Nat) (x1 x2 x3 x4 x5 x6 : ℝ)
    (hi1 : i1 < prev.length) (hi2 : i2 < prev.length) (hi3 : i3 < prev.length)
    (hi4 : i4 < prev.length) (hi5 : i5 < prev.length) (hi6 : i6 < prev.length)
    (h1 : idxGetC prev i1 = some x1) (h2 : idxGetC prev i2 = some x2) (h3 : idxGetC prev i3 = some x3)
    (h4 : idxGetC prev i4 = some x4) (h5 : idxGetC prev i5 = some x5) (h6 : idxGetC prev i6 = some x6) :
    ∃ out : List ℝ, FoldC (evalPt x) (pushDelta prev.length i1 i2 i3 i4 i5 i6) prev = some out ∧
      out.length = prev.length + 35 ∧ idxGetC out (prev.length + 34) = some (deltaX x1 x2 x3 x4 x5 x6) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  change ∃ out, FoldC (evalPt x) (pushDelta prev.length i1 i2 i3 i4 i5 i6) ([] ++ prev) = some out ∧ _
  unfold pushDelta; fc_step_rel
  refine ⟨_, FoldC_step_nil, ?_, ?_, fun k hk => idxGetC_append_lt _ prev hk⟩
  · simp
  · rw [idxGetC_rel_rfl (by simp only [List.length_cons, List.length_nil]; omega) rfl]; congr 1; unfold deltaX; ring

theorem FoldC_pushD4 {d : Nat} (x : Fin d → ℝ) (prev : List ℝ) (i1 i2 i3 i4 i5 i6 : Nat) (a1 a2 a3 a4 a5 a6 : ℝ)
    (hi1 : i1 < prev.length) (hi2 : i2 < prev.length) (hi3 : i3 < prev.length)
    (hi4 : i4 < prev.length) (hi5 : i5 < prev.length) (hi6 : i6 < prev.length)
    (h1 : idxGetC prev i1 = some a1) (h2 : idxGetC prev i2 = some a2) (h3 : idxGetC prev i3 = some a3)
    (h4 : idxGetC prev i4 = some a4) (h5 : idxGetC prev i5 = some a5) (h6 : idxGetC prev i6 = some a6) :
    ∃ out : List ℝ, FoldC (evalPt x) (pushD4 prev.length i1 i2 i3 i4 i5 i6) prev = some out ∧
      out.length = prev.length + 16 ∧ idxGetC out (prev.length + 15) = some (deltaX4 a1 a2 a3 a4 a5 a6) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  have h2R : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo]
  change ∃ out, FoldC (evalPt x) (pushD4 prev.length i1 i2 i3 i4 i5 i6) ([] ++ prev) = some out ∧ _
  unfold pushD4; fc_step_rel
  refine ⟨_, FoldC_step_nil, ?_, ?_, fun k hk => idxGetC_append_lt _ prev hk⟩
  · simp
  · rw [idxGetC_rel_rfl (by simp only [List.length_cons, List.length_nil]; omega) rfl, h2R]; congr 1; unfold deltaX4; ring

theorem FoldC_pushRho {d : Nat} (x : Fin d → ℝ) (prev : List ℝ) (iy : Nat) (y : ℝ)
    (hiy : iy < prev.length) (hy : idxGetC prev iy = some y) :
    ∃ out : List ℝ, FoldC (evalPt x) (pushRho prev.length iy) prev = some out ∧
      out.length = prev.length + 6 ∧ idxGetC out (prev.length + 5) = some (rhoICD_t11 y) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  have h1R : cqrToR cOne = (1 : ℝ) := by norm_num [cqrToR, cOne]
  have h2R : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo]
  change ∃ out, FoldC (evalPt x) (pushRho prev.length iy) ([] ++ prev) = some out ∧ _
  unfold pushRho; fc_step_rel
  refine ⟨_, FoldC_step_nil, ?_, ?_, fun k hk => idxGetC_append_lt _ prev hk⟩
  · simp
  · rw [idxGetC_rel_rfl (by simp only [List.length_cons, List.length_nil]; omega) rfl, h1R, h2R]; congr 1
    rw [show valLit 2 = const1 * (25 / 13) from rfl, rhoICD_eq_cLy]

/-- Side condition for Möbius `π/4` shift soundness (`True` for `.plain`). -/
def dihModeOK (m : DihMode) (d4 denom : ℝ) : Prop :=
  match m with | .plain => True | .mobiusPos => 0 < -d4 + denom | .mobiusNeg => 0 < denom + d4

theorem FoldC_pushDih {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (id4 iy isD : Nat) (d4 y sD : ℝ) (mode : DihMode)
    (hid4 : id4 < prev.length) (hiy : iy < prev.length) (hisD : isD < prev.length)
    (hd4 : idxGetC prev id4 = some d4) (hy : idxGetC prev iy = some y) (hsD : idxGetC prev isD = some sD)
    (hden : 0 < 2 * y * sD) (hm : dihModeOK mode d4 (2 * y * sD)) :
    ∃ out : List ℝ, FoldC (evalPt x) (pushDih prev.length id4 iy isD mode) prev = some out ∧
      out.length = prev.length + pushDihLen mode ∧
      idxGetC out (prev.length + pushDihLen mode - 1) = some (Real.pi / 2 + Real.arctan (-d4 / (2 * y * sD))) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, cZero]
  have h2R : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo]
  cases mode with
  | plain =>
    change ∃ out, FoldC (evalPt x) (pushDih prev.length id4 iy isD .plain) ([] ++ prev) = some out ∧ _
    unfold pushDih; fc_step_rel
    refine ⟨_, FoldC_step_nil, ?_, ?_, fun k hk => idxGetC_append_lt _ prev hk⟩
    · simp [pushDihLen]
    · rw [show prev.length + pushDihLen .plain - 1 = prev.length + 9 by dsimp [pushDihLen],
          idxGetC_rel_rfl (by simp only [List.length_cons, List.length_nil]; omega) rfl, h0R, h2R]; congr 1
      rw [show valLit 0 = Real.pi / 2 from rfl]; simp only [zero_sub, div_eq_mul_inv, mul_assoc]
  | mobiusPos =>
    change ∃ out, FoldC (evalPt x) (pushDih prev.length id4 iy isD .mobiusPos) ([] ++ prev) = some out ∧ _
    unfold pushDih; fc_step_rel
    refine ⟨_, FoldC_step_nil, ?_, ?_, fun k hk => idxGetC_append_lt _ prev hk⟩
    · simp [pushDihLen]
    · rw [show prev.length + pushDihLen .mobiusPos - 1 = prev.length + 13 by dsimp [pushDihLen],
          idxGetC_rel_rfl (by simp only [List.length_cons, List.length_nil]; omega) rfl, h0R, h2R]; congr 1
      rw [show valLit 0 = Real.pi / 2 from rfl, show valLit 4 = Real.pi / 4 from rfl]
      rw [arctan_mobiusPos (a := -d4) (b := 2 * y * sD) hden hm,
          show (0 - d4 - 2 * (y * sD)) * (0 - d4 + 2 * (y * sD))⁻¹ = (-d4 - 2 * y * sD) / (-d4 + 2 * y * sD) by rw [div_eq_mul_inv]; ring]
      ring
  | mobiusNeg =>
    change ∃ out, FoldC (evalPt x) (pushDih prev.length id4 iy isD .mobiusNeg) ([] ++ prev) = some out ∧ _
    unfold pushDih; fc_step_rel
    refine ⟨_, FoldC_step_nil, ?_, ?_, fun k hk => idxGetC_append_lt _ prev hk⟩
    · simp [pushDihLen]
    · rw [show prev.length + pushDihLen .mobiusNeg - 1 = prev.length + 13 by dsimp [pushDihLen],
          idxGetC_rel_rfl (by simp only [List.length_cons, List.length_nil]; omega) rfl, h0R, h2R]; congr 1
      rw [show valLit 0 = Real.pi / 2 from rfl, show valLit 4 = Real.pi / 4 from rfl]
      rw [arctan_mobiusNeg (a := -d4) (b := 2 * y * sD) hden (by linarith [show 0 < 2 * y * sD + d4 from hm]),
          show (0 - d4 + 2 * (y * sD)) * (2 * (y * sD) + d4)⁻¹ = (-d4 + 2 * y * sD) / (2 * y * sD - -d4) by rw [div_eq_mul_inv]; ring]
      ring

/-- Shared helper pushing 3 `deltaX4` blocks + 3 `rho` blocks (`66` nodes total). -/
private theorem FoldC_push3D4_3Rho {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (iy1 iy2 iy3 ix1 ix2 ix3 ix4 ix5 ix6 : Nat) (y1 y2 y3 x1 x2 x3 x4 x5 x6 : ℝ)
    (hiy1 : iy1 < prev.length) (hiy2 : iy2 < prev.length) (hiy3 : iy3 < prev.length)
    (hix1 : ix1 < prev.length) (hix2 : ix2 < prev.length) (hix3 : ix3 < prev.length)
    (hix4 : ix4 < prev.length) (hix5 : ix5 < prev.length) (hix6 : ix6 < prev.length)
    (hy1g : idxGetC prev iy1 = some y1) (hy2g : idxGetC prev iy2 = some y2) (hy3g : idxGetC prev iy3 = some y3)
    (hx1g : idxGetC prev ix1 = some x1) (hx2g : idxGetC prev ix2 = some x2) (hx3g : idxGetC prev ix3 = some x3)
    (hx4g : idxGetC prev ix4 = some x4) (hx5g : idxGetC prev ix5 = some x5) (hx6g : idxGetC prev ix6 = some x6) :
    ∃ out : List ℝ,
      FoldC (evalPt x)
        (pushD4 prev.length ix1 ix2 ix3 ix4 ix5 ix6 ++
         pushD4 (prev.length + 16) ix2 ix3 ix1 ix5 ix6 ix4 ++
         pushD4 (prev.length + 16 + 16) ix3 ix1 ix2 ix6 ix4 ix5 ++
         pushRho (prev.length + 16 + 16 + 16) iy1 ++
         pushRho (prev.length + 16 + 16 + 16 + 6) iy2 ++
         pushRho (prev.length + 16 + 16 + 16 + 6 + 6) iy3) prev = some out ∧
      out.length = prev.length + 66 ∧
      idxGetC out (prev.length + 15) = some (deltaX4 x1 x2 x3 x4 x5 x6) ∧
      idxGetC out (prev.length + 31) = some (deltaX4 x2 x3 x1 x5 x6 x4) ∧
      idxGetC out (prev.length + 47) = some (deltaX4 x3 x1 x2 x6 x4 x5) ∧
      idxGetC out (prev.length + 53) = some (rhoICD_t11 y1) ∧
      idxGetC out (prev.length + 59) = some (rhoICD_t11 y2) ∧
      idxGetC out (prev.length + 65) = some (rhoICD_t11 y3) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  obtain ⟨a1, hf1, hl1, gd1, fr1⟩ := FoldC_pushD4 x prev ix1 ix2 ix3 ix4 ix5 ix6 _ _ _ _ _ _
    hix1 hix2 hix3 hix4 hix5 hix6 hx1g hx2g hx3g hx4g hx5g hx6g
  obtain ⟨a2, hf2, hl2, gd2, fr2⟩ := FoldC_pushD4 x a1 ix2 ix3 ix1 ix5 ix6 ix4 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [fr1 _ hix2]; exact hx2g) (by rw [fr1 _ hix3]; exact hx3g) (by rw [fr1 _ hix1]; exact hx1g)
    (by rw [fr1 _ hix5]; exact hx5g) (by rw [fr1 _ hix6]; exact hx6g) (by rw [fr1 _ hix4]; exact hx4g)
  obtain ⟨a3, hf3, hl3, gd3, fr3⟩ := FoldC_pushD4 x a2 ix3 ix1 ix2 ix6 ix4 ix5 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [fr2 _ (by omega), fr1 _ hix3]; exact hx3g) (by rw [fr2 _ (by omega), fr1 _ hix1]; exact hx1g)
    (by rw [fr2 _ (by omega), fr1 _ hix2]; exact hx2g) (by rw [fr2 _ (by omega), fr1 _ hix6]; exact hx6g)
    (by rw [fr2 _ (by omega), fr1 _ hix4]; exact hx4g) (by rw [fr2 _ (by omega), fr1 _ hix5]; exact hx5g)
  obtain ⟨a4, hf4, hl4, gr1, fr4⟩ := FoldC_pushRho x a3 iy1 y1 (by omega) (by rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy1]; exact hy1g)
  obtain ⟨a5, hf5, hl5, gr2, fr5⟩ := FoldC_pushRho x a4 iy2 y2 (by omega) (by rw [fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy2]; exact hy2g)
  obtain ⟨a6, hf6, hl6, gr3, fr6⟩ := FoldC_pushRho x a5 iy3 y3 (by omega) (by rw [fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy3]; exact hy3g)
  refine ⟨a6, ?_, by omega,
    by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact gd1,
    by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega)]; simpa [hl1] using gd2,
    by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; simpa [hl2, hl1] using gd3,
    by rw [fr6 _ (by omega), fr5 _ (by omega)]; simpa [hl3, hl2, hl1] using gr1,
    by rw [fr6 _ (by omega)]; simpa [hl4, hl3, hl2, hl1] using gr2,
    by simpa [hl5, hl4, hl3, hl2, hl1] using gr3,
    fun k hk => by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hk]⟩
  simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf1,
      FoldC_append_of _ (congrArg (fun o => pushD4 o ix2 ix3 ix1 ix5 ix6 ix4) (by omega)) hf2,
      FoldC_append_of _ (congrArg (fun o => pushD4 o ix3 ix1 ix2 ix6 ix4 ix5) (by omega)) hf3,
      FoldC_append_of _ (congrArg (fun o => pushRho o iy1) (by omega)) hf4,
      FoldC_append_of _ (congrArg (fun o => pushRho o iy2) (by omega)) hf5]
  rw [show prev.length + 16 + 16 + 16 + 6 + 6 = a5.length by omega]; exact hf6

/-- Composed `FoldC` alignment for `pushTaumFromSD` (works for BOTH 3D and 4D!). -/
theorem FoldC_pushTaumFromSD {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (iy1 iy2 iy3 ix1 ix2 ix3 ix4 ix5 ix6 isD : Nat) (y1 y2 y3 y4 y5 y6 : ℝ) (m1 m2 m3 : DihMode)
    (hiy1 : iy1 < prev.length) (hiy2 : iy2 < prev.length) (hiy3 : iy3 < prev.length)
    (hix1 : ix1 < prev.length) (hix2 : ix2 < prev.length) (hix3 : ix3 < prev.length)
    (hix4 : ix4 < prev.length) (hix5 : ix5 < prev.length) (hix6 : ix6 < prev.length) (hisD : isD < prev.length)
    (hy1g : idxGetC prev iy1 = some y1) (hy2g : idxGetC prev iy2 = some y2) (hy3g : idxGetC prev iy3 = some y3)
    (hx1g : idxGetC prev ix1 = some (y1 * y1)) (hx2g : idxGetC prev ix2 = some (y2 * y2))
    (hx3g : idxGetC prev ix3 = some (y3 * y3)) (hx4g : idxGetC prev ix4 = some (y4 * y4))
    (hx5g : idxGetC prev ix5 = some (y5 * y5)) (hx6g : idxGetC prev ix6 = some (y6 * y6))
    (hsDg : idxGetC prev isD = some (Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))))
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
    (hm1 : dihModeOK m1 (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))))
    (hm2 : dihModeOK m2 (deltaX4 (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))))
    (hm3 : dihModeOK m3 (deltaX4 (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5))
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)))) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushTaumFromSD prev.length iy1 iy2 iy3 ix1 ix2 ix3 ix4 ix5 ix6 isD m1 m2 m3) prev = some out ∧
      out.length = prev.length + pushTaumLen m1 m2 m3 ∧
      idxGetC out (prev.length + pushTaumLen m1 m2 m3 - 1) = some (taum y1 y2 y3 y4 y5 y6) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  set D := deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6); set sD := Real.sqrt D
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD
  obtain ⟨a6, hf6, hl6, gd1, gd2, gd3, gr1, gr2, gr3, fr6⟩ := FoldC_push3D4_3Rho x prev iy1 iy2 iy3 ix1 ix2 ix3 ix4 ix5 ix6
    y1 y2 y3 _ _ _ _ _ _ hiy1 hiy2 hiy3 hix1 hix2 hix3 hix4 hix5 hix6 hy1g hy2g hy3g hx1g hx2g hx3g hx4g hx5g hx6g
  obtain ⟨a7, hf7, hl7, gh1, fr7⟩ := FoldC_pushDih x a6 (prev.length + 15) iy1 isD _ y1 sD m1 (by omega) (by omega) (by omega)
    gd1 (by rw [fr6 _ hiy1]; exact hy1g) (by rw [fr6 _ hisD]; exact hsDg) (by positivity) hm1
  obtain ⟨a8, hf8, hl8, gh2, fr8⟩ := FoldC_pushDih x a7 (prev.length + 31) iy2 isD _ y2 sD m2 (by omega) (by omega) (by omega)
    (by rw [fr7 _ (by omega)]; exact gd2) (by rw [fr7 _ (by omega), fr6 _ hiy2]; exact hy2g) (by rw [fr7 _ (by omega), fr6 _ hisD]; exact hsDg) (by positivity) hm2
  obtain ⟨a9, hf9, hl9, gh3, fr9⟩ := FoldC_pushDih x a8 (prev.length + 47) iy3 isD _ y3 sD m3 (by omega) (by omega) (by omega)
    (by rw [fr8 _ (by omega), fr7 _ (by omega)]; exact gd3) (by rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ hiy3]; exact hy3g)
    (by rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ hisD]; exact hsDg) (by positivity) hm3
  have hL9 : a9.length = prev.length + 66 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 := by omega
  have hPos1 : 0 < pushDihLen m1 := by cases m1 <;> decide
  have hPos2 : 0 < pushDihLen m2 := by cases m2 <;> decide
  have hPos3 : 0 < pushDihLen m3 := by cases m3 <;> decide
  have eR1 : idxGetC a9 (prev.length + 16 + 16 + 16 + 5) = some (rhoICD_t11 y1) := by
    rw [show prev.length + 16 + 16 + 16 + 5 = prev.length + 53 by omega, fr9 _ (by omega), fr8 _ (by omega), fr7 _ (by omega)]; exact gr1
  have eR2 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 5) = some (rhoICD_t11 y2) := by
    rw [show prev.length + 16 + 16 + 16 + 6 + 5 = prev.length + 59 by omega, fr9 _ (by omega), fr8 _ (by omega), fr7 _ (by omega)]; exact gr2
  have eR3 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 6 + 5) = some (rhoICD_t11 y3) := by
    rw [show prev.length + 16 + 16 + 16 + 6 + 6 + 5 = prev.length + 65 by omega, fr9 _ (by omega), fr8 _ (by omega), fr7 _ (by omega)]; exact gr3
  have eH1 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) / (2 * y1 * sD))) := by
    rw [fr9 _ (by omega), fr8 _ (by omega), show prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 - 1 = a6.length + pushDihLen m1 - 1 by omega]; exact gh1
  have eH2 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4) / (2 * y2 * sD))) := by
    rw [fr9 _ (by omega), show prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 - 1 = a7.length + pushDihLen m2 - 1 by omega]; exact gh2
  have eH3 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5) / (2 * y3 * sD))) := by
    rw [show prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 - 1 = a8.length + pushDihLen m3 - 1 by omega]; exact gh3
  unfold pushTaumFromSD pushTaumLen; dsimp only; simp only [Nat.add_zero]
  rw [List.append_assoc, List.append_assoc, List.append_assoc, FoldC_append _ _ _ _ _ hf6,
      FoldC_append_of _ (congrArg (fun o => pushDih o (prev.length + 15) iy1 isD m1) (by omega)) hf7,
      FoldC_append_of _ (by rw [show prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 = a7.length by omega,
        show prev.length + 16 + 15 = prev.length + 31 by omega]) hf8,
      FoldC_append_of _ (by rw [show prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 = a8.length by omega,
        show prev.length + 16 + 16 + 15 = prev.length + 47 by omega]) hf9]
  simp (discharger := first | omega | (simp only [List.length_cons, hL9]; omega)) only
    [FoldC, evalPt, nMul, nAdd, nLit, nSub, idxGetC_cons_lt, idxGetC_cons_self',
     show (3 : Nat) < 5 by omega, ↓reduceIte, valLit, eR1, eH1, eR2, eH2, eR3, eH3]
  refine ⟨_, rfl, by simp only [List.length_cons, hL9]; omega, ?_, fun k hk => by
    simp (discharger := first | omega | (simp only [List.length_cons, hL9]; omega)) only [idxGetC_cons_lt]
    rw [fr9 _ (by omega), fr8 _ (by omega), fr7 _ (by omega), fr6 _ hk]⟩
  rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons, hL9]; omega)]; congr 1
  rw [← taumX4Atn_eq_taum hy1 hy2 hy3 hD]; unfold taumX4Atn; dsimp only
  have hsp : ∀ y : ℝ, 0 < y → Real.sqrt (4 * (y * y) * D) = 2 * y * sD := fun y hy => by
    rw [show (4 : ℝ) * (y * y) = (2 * y) * (2 * y) by ring, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by linarith)]
  rw [hsp y1 hy1, hsp y2 hy2, hsp y3 hy3, rhoICD_eq_cLy, rhoICD_eq_cLy, rhoICD_eq_cLy]

/-! ## 6. Top-level DAG alignment theorems for all 3 families -/

/-- Family 1: `mkTaum3DDag` evaluates to `taum y1 y2 y3 y4 y5 y6 + evalAff3 p.lin y1 y2 y3`. -/
theorem eval_mkTaum3DDag (p : Taum3DParams) (sq : SqHint) (y1 y2 y3 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3)
      (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
      (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3)
      (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))
    (hm1 : dihModeOK p.m1
      (deltaX4 (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))))
    (hm2 : dihModeOK p.m2
      (deltaX4 (y2*y2) (y3*y3) (y1*y1) (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3)
        (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))))
    (hm3 : dihModeOK p.m3
      (deltaX4 (y3*y3) (y1*y1) (y2*y2) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3)
        (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3) (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3))
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3)))) :
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3] : Fin 3 → ℝ)) (mkTaum3DDag p sq) [] =
        some ((taum y1 y2 y3 (evalAff3 p.y4 y1 y2 y3) (evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3) +
               evalAff3 p.lin y1 y2 y3) :: rs) := by
  let x : Fin 3 → ℝ := ![y1, y2, y3]
  set y4 := evalAff3 p.y4 y1 y2 y3; set y5 := evalAff3 p.y5 y1 y2 y3; set y6 := evalAff3 p.y6 y1 y2 y3
  have hf0 : FoldC (evalPt x) [nVar 0, nVar 1, nVar 2] [] = some [y3, y2, y1] := by simp [FoldC, evalPt, nVar, x]
  obtain ⟨a1, hf1, hl1, gy4, fr1⟩ := FoldC_pushAff3 x [y3, y2, y1] 0 1 2 y1 y2 y3 p.y4.c0 p.y4.c1 p.y4.c2 p.y4.c3 (by simp) (by simp) (by simp) rfl rfl rfl
  obtain ⟨a2, hf2, hl2, gy5, fr2⟩ := FoldC_pushAff3 x a1 0 1 2 y1 y2 y3 p.y5.c0 p.y5.c1 p.y5.c2 p.y5.c3
    (by omega) (by omega) (by omega) (by rw [fr1 _ (by simp)]; rfl) (by rw [fr1 _ (by simp)]; rfl) (by rw [fr1 _ (by simp)]; rfl)
  obtain ⟨a3, hf3, hl3, gy6, fr3⟩ := FoldC_pushAff3 x a2 0 1 2 y1 y2 y3 p.y6.c0 p.y6.c1 p.y6.c2 p.y6.c3
    (by omega) (by omega) (by omega) (by rw [fr2 _ (by omega), fr1 _ (by simp)]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp)]; rfl) (by rw [fr2 _ (by omega), fr1 _ (by simp)]; rfl)
  have hL3 : a3.length = 33 := by simp at hl1; omega
  have g0 : idxGetC a3 0 = some y1 := by rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ (by simp)]; rfl
  have g1 : idxGetC a3 1 = some y2 := by rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ (by simp)]; rfl
  have g2 : idxGetC a3 2 = some y3 := by rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ (by simp)]; rfl
  have g12 : idxGetC a3 12 = some y4 := by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact gy4
  have g22 : idxGetC a3 22 = some y5 := by rw [fr3 _ (by omega)]; simpa [hl1, y5, evalAff3] using gy5
  have g32 : idxGetC a3 32 = some y6 := by simpa [hl2, hl1, y6, evalAff3] using gy6
  have hsq : ∃ a4 : List ℝ, FoldC (evalPt x) [nMul 0 0, nMul 1 1, nMul 2 2, nMul 12 12, nMul 22 22, nMul 32 32] a3 = some a4 ∧
      a4.length = 39 ∧ idxGetC a4 33 = some (y1*y1) ∧ idxGetC a4 34 = some (y2*y2) ∧ idxGetC a4 35 = some (y3*y3) ∧
      idxGetC a4 36 = some (y4*y4) ∧ idxGetC a4 37 = some (y5*y5) ∧ idxGetC a4 38 = some (y6*y6) ∧ (∀ k < 33, idxGetC a4 k = idxGetC a3 k) := by
    simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only
      [FoldC, evalPt, nMul, idxGetC_cons_lt, g0, g1, g2, g12, g22, g32]
    refine ⟨_, rfl, by simp [hL3], ?_, ?_, ?_, ?_, ?_, ?_, fun k hk => by simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt]⟩ <;>
      simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
  obtain ⟨a4, hf4, hL4, gx1, gx2, gx3, gx4, gx5, gx6, fr4⟩ := hsq
  obtain ⟨a5, hf5, hl5, gD, fr5⟩ := FoldC_pushDelta x a4 33 34 35 36 37 38 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gx5 gx6
  have hL5 : a5.length = 74 := by omega
  let a6 := Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) :: a5
  have hf6 : FoldC (evalPt x) [nSqrt 73 sq.s0 sq.s1 sq.s2 sq.s3] a5 = some a6 := by simp [FoldC, evalPt, nSqrt, show idxGetC a5 73 = _ by simpa [hL4] using gD, a6]
  have hL6 : a6.length = 75 := by simp [a6, hL5]
  have fr6 : ∀ k < 74, idxGetC a6 k = idxGetC a5 k := fun k hk => idxGetC_cons_lt _ _ (by omega)
  obtain ⟨a7, hf7, hl7, gTm, fr7⟩ := FoldC_pushTaumFromSD x a6 0 1 2 33 34 35 36 37 38 74 y1 y2 y3 y4 y5 y6 p.m1 p.m2 p.m3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g0)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g1)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g2)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx1) (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx2)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx3) (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx4)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx5) (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx6)
    (idxGetC_cons_self' _ _ (by omega)) hy1 hy2 hy3 hD hm1 hm2 hm3
  obtain ⟨a8, hf8, hl8, gLin, fr8⟩ := FoldC_pushAff3 x a7 0 1 2 y1 y2 y3 p.lin.c0 p.lin.c1 p.lin.c2 p.lin.c3
    (by omega) (by omega) (by omega)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g0)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g1)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g2)
  have hPosTm : 0 < pushTaumLen p.m1 p.m2 p.m3 := by unfold pushTaumLen; omega
  unfold mkTaum3DDag; simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf0, FoldC_append_of _ (by rw [show (3 : Nat) = [y3, y2, y1].length by rfl]) hf1,
      FoldC_append_of _ (by rw [show (13 : Nat) = a1.length by simp at hl1; omega]) hf2,
      FoldC_append_of _ (by rw [show (23 : Nat) = a2.length by simp at hl1; omega]) hf3,
      FoldC_append _ _ _ _ _ hf4, FoldC_append_of _ (by rw [show (39 : Nat) = a4.length by omega]) hf5,
      FoldC_append _ _ _ _ _ hf6, FoldC_append_of _ (by rw [show (75 : Nat) = a6.length by omega]) hf7,
      FoldC_append_of _ (by rw [show (75 + pushTaumLen p.m1 p.m2 p.m3 : Nat) = a7.length by omega]) hf8]
  have gTm8 : idxGetC a8 (75 + pushTaumLen p.m1 p.m2 p.m3 - 1) = some (taum y1 y2 y3 y4 y5 y6) := by
    rw [fr8 _ (by omega), show 75 + pushTaumLen p.m1 p.m2 p.m3 - 1 = a6.length + pushTaumLen p.m1 p.m2 p.m3 - 1 by omega]; exact gTm
  have gLin8 : idxGetC a8 (75 + pushTaumLen p.m1 p.m2 p.m3 + 9) = some (evalAff3 p.lin y1 y2 y3) := by
    rw [show 75 + pushTaumLen p.m1 p.m2 p.m3 + 9 = a7.length + 9 by omega]; exact gLin
  simp only [FoldC, evalPt, nAdd, gTm8, gLin8]; exact ⟨a8, rfl⟩

/-- Family 2a: `mk5405Dag4D` evaluates to `taum y1 y2 y3 y4 (cqrToR y5c) (cqrToR y6c) + cqrToR c4 * y4 - cqrToR th`. -/
theorem eval_mk5405Dag4D (y5c y6c c4 th : CQR) (m1 m2 m3 : DihMode) (sq : SqHint)
    (y1 y2 y3 y4 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))
    (hm1 : dihModeOK m1 (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))))
    (hm2 : dihModeOK m2 (deltaX4 (y2*y2) (y3*y3) (y1*y1) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c) (y4*y4))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))))
    (hm3 : dihModeOK m3 (deltaX4 (y3*y3) (y1*y1) (y2*y2) (cqrToR y6c * cqrToR y6c) (y4*y4) (cqrToR y5c * cqrToR y5c))
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c)))) :
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3, y4] : Fin 4 → ℝ)) (mk5405Dag4D y5c y6c c4 th m1 m2 m3 sq) [] =
        some ((taum y1 y2 y3 y4 (cqrToR y5c) (cqrToR y6c) + cqrToR c4 * y4 - cqrToR th) :: rs) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, y4]; set y5 := cqrToR y5c; set y6 := cqrToR y6c
  let a0 : List ℝ := [y6*y6, y5*y5, y4*y4, y3*y3, y2*y2, y1*y1, y6, y5, y4, y3, y2, y1]
  have hf0 : FoldC (evalPt x) [nVar 0, nVar 1, nVar 2, nVar 3, nCst y5c, nCst y6c,
      nMul 0 0, nMul 1 1, nMul 2 2, nMul 3 3, nMul 4 4, nMul 5 5] [] = some a0 := by
    simp [FoldC, evalPt, nVar, nCst, nMul, idxGetC, nthOptC, x, a0, y5, y6]
  obtain ⟨a1, hf1, hl1, gD, fr1⟩ := FoldC_pushDelta x a0 6 7 8 9 10 11 _ _ _ _ _ _ (by simp [a0]) (by simp [a0]) (by simp [a0]) (by simp [a0]) (by simp [a0]) (by simp [a0]) rfl rfl rfl rfl rfl rfl
  have hL1 : a1.length = 47 := by simp [a0] at hl1; exact hl1
  let a2 := Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) :: a1
  have hf2 : FoldC (evalPt x) [nSqrt 46 sq.s0 sq.s1 sq.s2 sq.s3] a1 = some a2 := by simp [FoldC, evalPt, nSqrt, show idxGetC a1 46 = _ by simpa [a0] using gD, a2]
  have hL2 : a2.length = 48 := by simp [a2, hL1]
  have fr2 : ∀ k < 47, idxGetC a2 k = idxGetC a1 k := fun k hk => idxGetC_cons_lt _ _ (by omega)
  obtain ⟨a3, hf3, hl3, gTm, fr3⟩ := FoldC_pushTaumFromSD x a2 0 1 2 6 7 8 9 10 11 47 y1 y2 y3 y4 y5 y6 m1 m2 m3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl) (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl) (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl) (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl) (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl) (idxGetC_cons_self' _ _ (by omega)) hy1 hy2 hy3 hD hm1 hm2 hm3
  have hPosTm : 0 < pushTaumLen m1 m2 m3 := by unfold pushTaumLen; omega
  have hL3 : a3.length = 48 + pushTaumLen m1 m2 m3 := by omega
  have gy4_3 : idxGetC a3 3 = some y4 := by rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl
  have gTm_3 : idxGetC a3 (48 + pushTaumLen m1 m2 m3 - 1) = some (taum y1 y2 y3 y4 y5 y6) := by simpa [hL2] using gTm
  unfold mk5405Dag4D; simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf0, FoldC_append_of _ (by rw [show (12 : Nat) = a0.length by rfl]) hf1,
      FoldC_append _ _ _ _ _ hf2, FoldC_append_of _ (by rw [show (48 : Nat) = a2.length by omega]) hf3]
  simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only
    [FoldC, evalPt, nCst, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self', gy4_3, gTm_3]
  exact ⟨_, rfl⟩

/-- Shared prefix evaluation for `push2314Prefix4D`. -/
noncomputable def u4_2314 (y1 y2 y3 : ℝ) : ℝ := (3.34 : ℝ) - 0.62 * (y1 - 2) + 0.54 * (y2 + y3 - 4)

theorem eval_push2314Prefix4D (y1 y2 y3 t : ℝ) :
    let y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
    ∃ out : List ℝ, FoldC (evalPt (![y1, y2, y3, t] : Fin 4 → ℝ)) push2314Prefix4D [] = some out ∧
      out.length = 57 ∧ idxGetC out 0 = some y1 ∧ idxGetC out 1 = some y2 ∧ idxGetC out 2 = some y3 ∧
      idxGetC out 17 = some (y1*y1) ∧ idxGetC out 18 = some (y2*y2) ∧ idxGetC out 19 = some (y3*y3) ∧
      idxGetC out 20 = some (y4*y4) ∧ idxGetC out 21 = some (4 : ℝ) ∧
      idxGetC out 56 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, t]; set y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
  have hf0 : FoldC (evalPt x) [nVar 0, nVar 1, nVar 2, nVar 3] [] = some [t, y3, y2, y1] := by simp [FoldC, evalPt, nVar, x]
  obtain ⟨a1, hf1, hl1, gU, fr1⟩ := FoldC_pushAff3 x [t, y3, y2, y1] 0 1 2 y1 y2 y3 ⟨-59, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩ (by simp) (by simp) (by simp) rfl rfl rfl
  have hL1 : a1.length = 14 := by simp at hl1; exact hl1
  have g0 : idxGetC a1 0 = some y1 := by rw [fr1 _ (by simp)]; rfl
  have g1 : idxGetC a1 1 = some y2 := by rw [fr1 _ (by simp)]; rfl
  have g2 : idxGetC a1 2 = some y3 := by rw [fr1 _ (by simp)]; rfl
  have g3 : idxGetC a1 3 = some t := by rw [fr1 _ (by simp)]; rfl
  have g13 : idxGetC a1 13 = some (u4_2314 y1 y2 y3 - 3.01) := by convert gU using 2; unfold u4_2314 cqrToR; norm_num; ring
  have h301 : cqrToR ⟨301, 99⟩ = (3.01 : ℝ) := by norm_num [cqrToR]
  have h4R : cqrToR ⟨4, 0⟩ = (4 : ℝ) := by norm_num [cqrToR]
  have hmid : ∃ a2 : List ℝ, FoldC (evalPt x) [nMul 3 13, nCst ⟨301, 99⟩, nAdd 15 14, nMul 0 0, nMul 1 1, nMul 2 2, nMul 16 16, nCst ⟨4, 0⟩] a1 = some a2 ∧
      a2.length = 22 ∧ idxGetC a2 17 = some (y1*y1) ∧ idxGetC a2 18 = some (y2*y2) ∧ idxGetC a2 19 = some (y3*y3) ∧
      idxGetC a2 20 = some (y4*y4) ∧ idxGetC a2 21 = some (4 : ℝ) ∧ (∀ k < 14, idxGetC a2 k = idxGetC a1 k) := by
    simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only
      [FoldC, evalPt, nMul, nCst, nAdd, idxGetC_cons_lt, idxGetC_cons_self', g0, g1, g2, g3, g13, h301, h4R]
    refine ⟨_, rfl, by simp [hL1], ?_, ?_, ?_, ?_, ?_, fun k hk => by simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt]⟩ <;>
      (simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self', y4])
  obtain ⟨a2, hf2, hL2, gx1, gx2, gx3, gx4, gc4, fr2⟩ := hmid
  obtain ⟨a3, hf3, hl3, gD, fr3⟩ := FoldC_pushDelta x a2 17 18 19 20 21 21 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
  unfold push2314Prefix4D; simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf0, FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 ⟨-59, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩) (show (4 : Nat) = [t, y3, y2, y1].length from rfl)) hf1,
      FoldC_append _ _ _ _ _ hf2, show pushDelta 22 17 18 19 20 21 21 = pushDelta a2.length 17 18 19 20 21 21 by rw [hL2], hf3]
  exact ⟨a3, rfl, by omega, by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g0, by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g1,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g2, by rw [fr3 _ (by omega)]; exact gx1, by rw [fr3 _ (by omega)]; exact gx2,
    by rw [fr3 _ (by omega)]; exact gx3, by rw [fr3 _ (by omega)]; exact gx4, by rw [fr3 _ (by omega)]; exact gc4, by simpa [hL2] using gD⟩

/-- Family 2b: `mk2314Dag4D` (`tag=0`: `80 - delta`, `tag=1`: `taum - taud`). -/
theorem eval_mk2314Dag4D_tag0 (sq : SqHint) (y1 y2 y3 t : ℝ) :
    let y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
    ∃ rs : List ℝ, FoldC (evalPt (![y1, y2, y3, t] : Fin 4 → ℝ)) (mk2314Dag4D 0 sq) [] =
        some ((80 - deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) :: rs) := by
  obtain ⟨a0, hf0, hL0, _, _, _, _, _, _, _, _, gD⟩ := eval_push2314Prefix4D y1 y2 y3 t
  have h80 : cqrToR ⟨80, 0⟩ = (80 : ℝ) := by norm_num [cqrToR]
  simp only [mk2314Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
  simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
    [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h80]
  exact ⟨_, rfl⟩

theorem eval_mk2314Dag4D_tag1 (tag : Nat) (htag : tag ≠ 0) (sq : SqHint) (y1 y2 y3 t : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)
    (hm1 : dihModeOK .mobiusPos
      (deltaX4 (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)))
    (hm2 : dihModeOK .mobiusNeg
      (deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)))
    (hm3 : dihModeOK .mobiusNeg
      (deltaX4 (y3*y3) (y1*y1) (y2*y2) 4 (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4)
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4))) :
    let y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
    ∃ rs : List ℝ, FoldC (evalPt (![y1, y2, y3, t] : Fin 4 → ℝ)) (mk2314Dag4D tag sq) [] =
        some ((taum y1 y2 y3 y4 2 2 -
          (sol0 * (25 / 13 : ℝ) * (y1 - 2.52) +
           Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) * muY_t11 y1 y2 y3)) :: rs) := by
  cases tag with
  | zero => exact absurd rfl htag
  | succ k =>
    let x : Fin 4 → ℝ := ![y1, y2, y3, t]; set y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
    obtain ⟨a0, hf0, hL0, g0, g1, g2, gx1, gx2, gx3, gx4, gc4, gD⟩ := eval_push2314Prefix4D y1 y2 y3 t
    have hc4_eq : (4 : ℝ) = 2 * 2 := by norm_num
    let sDv := Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (2*2) (2*2)); let a1 := sDv :: a0
    have hf1 : FoldC (evalPt x) [nSqrt 56 sq.s0 sq.s1 sq.s2 sq.s3] a0 = some a1 := by
      simp [FoldC, evalPt, nSqrt, gD, a1, sDv, y4, ← hc4_eq]
    have hL1 : a1.length = 58 := by simp [a1, hL0]
    have fr1 : ∀ i < 57, idxGetC a1 i = idxGetC a0 i := fun i hi => idxGetC_cons_lt _ _ (by omega)
    obtain ⟨a2, hf2, hl2, gTm, fr2⟩ := FoldC_pushTaumFromSD x a1 0 1 2 17 18 19 20 21 21 57 y1 y2 y3 y4 2 2 .mobiusPos .mobiusNeg .mobiusNeg
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [fr1 _ (by omega)]; exact g0) (by rw [fr1 _ (by omega)]; exact g1) (by rw [fr1 _ (by omega)]; exact g2)
      (by rw [fr1 _ (by omega)]; exact gx1) (by rw [fr1 _ (by omega)]; exact gx2) (by rw [fr1 _ (by omega)]; exact gx3) (by rw [fr1 _ (by omega)]; exact gx4)
      (by rw [fr1 _ (by omega), ← hc4_eq]; exact gc4) (by rw [fr1 _ (by omega), ← hc4_eq]; exact gc4)
      (idxGetC_cons_self' _ _ (by omega)) hy1 hy2 hy3 (by rwa [← hc4_eq])
      (by simpa [sDv, hc4_eq] using hm1) (by simpa [sDv, hc4_eq] using hm2) (by simpa [sDv, hc4_eq] using hm3)
    have hlenT : pushTaumLen .mobiusPos .mobiusNeg .mobiusNeg = 115 := by decide
    have hL2 : a2.length = 173 := by omega
    have g0_2 : idxGetC a2 0 = some y1 := by rw [fr2 _ (by omega), fr1 _ (by omega)]; exact g0
    have g1_2 : idxGetC a2 1 = some y2 := by rw [fr2 _ (by omega), fr1 _ (by omega)]; exact g1
    have g2_2 : idxGetC a2 2 = some y3 := by rw [fr2 _ (by omega), fr1 _ (by omega)]; exact g2
    have g57_2 : idxGetC a2 57 = some sDv := by rw [fr2 _ (by omega)]; exact idxGetC_cons_self' _ _ (by omega)
    have g172_2 : idxGetC a2 172 = some (taum y1 y2 y3 y4 2 2) := by simpa [hL1, hlenT] using gTm
    have h2513 : cqrToR ⟨25, 12⟩ = (25 / 13 : ℝ) := by norm_num [cqrToR]
    have h252 : cqrToR ⟨252, 99⟩ = (2.52 : ℝ) := by norm_num [cqrToR]
    have hft : ∃ a3 : List ℝ, FoldC (evalPt x) [nLit 1, nCst ⟨25, 12⟩, nMul 173 174, nCst ⟨252, 99⟩, nSub 0 176, nMul 175 177] a2 = some a3 ∧
        a3.length = 179 ∧ idxGetC a3 178 = some (sol0 * (25 / 13 : ℝ) * (y1 - 2.52)) ∧ (∀ i < 173, idxGetC a3 i = idxGetC a2 i) := by
      simp (discharger := first | omega | (simp only [List.length_cons, hL2]; omega)) only
        [FoldC, evalPt, nLit, nCst, nMul, nSub, idxGetC_cons_lt, idxGetC_cons_self', g0_2, h2513, h252, show (1 : Nat) < 5 by omega, ↓reduceIte, valLit]
      exact ⟨_, rfl, by simp [hL2], idxGetC_cons_self' _ _ (by simp only [List.length_cons, hL2]; omega),
        fun i hi => by simp (discharger := first | omega | (simp only [List.length_cons, hL2]; omega)) only [idxGetC_cons_lt]⟩
    obtain ⟨a3, hf3, hL3, gFt, fr3⟩ := hft
    obtain ⟨a4, hf4, hl4, gMu, fr4⟩ := FoldC_pushAff3 x a3 0 1 2 y1 y2 y3 ⟨2388, 9999⟩ ⟨-7, 99⟩ ⟨-1, 99⟩ ⟨-1, 99⟩
      (by omega) (by omega) (by omega) (by rw [fr3 _ (by omega)]; exact g0_2) (by rw [fr3 _ (by omega)]; exact g1_2) (by rw [fr3 _ (by omega)]; exact g2_2)
    have hL4 : a4.length = 189 := by omega
    have gMu4 : idxGetC a4 188 = some (muY_t11 y1 y2 y3) := by
      convert (by simpa [hL3] using gMu) using 2; unfold muY_t11 cqrToR; norm_num; ring
    have g57_4 : idxGetC a4 57 = some sDv := by rw [fr4 _ (by omega), fr3 _ (by omega)]; exact g57_2
    have g178_4 : idxGetC a4 178 = some (sol0 * (25 / 13 : ℝ) * (y1 - 2.52)) := by rw [fr4 _ (by omega)]; exact gFt
    have g172_4 : idxGetC a4 172 = some (taum y1 y2 y3 y4 2 2) := by rw [fr4 _ (by omega), fr3 _ (by omega)]; exact g172_2
    simp only [mk2314Dag4D, hlenT, Nat.reduceAdd, Nat.reduceSub, List.append_assoc]
    rw [FoldC_append _ _ _ _ _ hf0, FoldC_append _ _ _ _ _ hf1,
        FoldC_append_of _ (congrArg (fun o => pushTaumFromSD o 0 1 2 17 18 19 20 21 21 57 .mobiusPos .mobiusNeg .mobiusNeg) (by omega)) hf2,
        FoldC_append _ _ _ _ _ hf3, FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 ⟨2388, 9999⟩ ⟨-7, 99⟩ ⟨-1, 99⟩ ⟨-1, 99⟩) (by omega)) hf4]
    simp (discharger := first | omega | (simp only [List.length_cons, hL4]; omega)) only
      [FoldC, evalPt, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self', g57_4, gMu4, g178_4, g172_4]
    exact ⟨_, congrArg some (congrArg (· :: _) (by simp [sDv, hc4_eq]))⟩

/-- Family 3a: `mkPade1Dag3D` (`tag=0`: `pade1X - rhs`, `tag=1`: `-delta`, `tag=2`: `delta - 80`). -/
theorem eval_mkPade1Dag3D (y4a rhs : Aff3) (tag : Nat) (sq : SqHint) (y1 y2 y3 : ℝ) :
    let y4 := evalAff3 y4a y1 y2 y3
    ∃ rs : List ℝ, FoldC (evalPt (![y1, y2, y3] : Fin 3 → ℝ)) (mkPade1Dag3D y4a rhs tag sq) [] =
        some ((match tag with
          | 0 => pade1X y1 y2 y3 (y4 * y4) - evalAff3 rhs y1 y2 y3
          | 1 => -deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4
          | _ => deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4 - 80) :: rs) := by
  let x : Fin 3 → ℝ := ![y1, y2, y3]; set y4 := evalAff3 y4a y1 y2 y3
  have hf0 : FoldC (evalPt x) [nVar 0, nVar 1, nVar 2] [] = some [y3, y2, y1] := by simp [FoldC, evalPt, nVar, x]
  obtain ⟨a1, hf1, hl1, gy4, fr1⟩ := FoldC_pushAff3 x [y3, y2, y1] 0 1 2 y1 y2 y3 y4a.c0 y4a.c1 y4a.c2 y4a.c3 (by simp) (by simp) (by simp) rfl rfl rfl
  have hL1 : a1.length = 13 := by simp at hl1; exact hl1
  have g0 : idxGetC a1 0 = some y1 := by rw [fr1 _ (by simp)]; rfl
  have g1 : idxGetC a1 1 = some y2 := by rw [fr1 _ (by simp)]; rfl
  have g2 : idxGetC a1 2 = some y3 := by rw [fr1 _ (by simp)]; rfl
  have g12 : idxGetC a1 12 = some y4 := by simpa [y4, evalAff3] using gy4
  have h4R : cqrToR ⟨4, 0⟩ = (4 : ℝ) := by norm_num [cqrToR]
  have hsq : ∃ a2 : List ℝ, FoldC (evalPt x) [nMul 0 0, nMul 1 1, nMul 2 2, nMul 12 12, nCst ⟨4, 0⟩] a1 = some a2 ∧
      a2.length = 18 ∧ idxGetC a2 13 = some (y1*y1) ∧ idxGetC a2 14 = some (y2*y2) ∧ idxGetC a2 15 = some (y3*y3) ∧
      idxGetC a2 16 = some (y4*y4) ∧ idxGetC a2 17 = some (4 : ℝ) ∧ (∀ k < 13, idxGetC a2 k = idxGetC a1 k) := by
    simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only
      [FoldC, evalPt, nMul, nCst, idxGetC_cons_lt, g0, g1, g2, g12, h4R]
    refine ⟨_, rfl, by simp [hL1], ?_, ?_, ?_, ?_, ?_, fun k hk => by simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt]⟩ <;>
      simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
  obtain ⟨a2, hf2, hL2, gx1, gx2, gx3, gx4, gc4, fr2⟩ := hsq
  obtain ⟨a3, hf3, hl3, gD, fr3⟩ := FoldC_pushDelta x a2 13 14 15 16 17 17 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
  have hL3 : a3.length = 53 := by omega
  have hpre_fold : FoldC (evalPt x)
      ([nVar 0, nVar 1, nVar 2] ++ pushAff3 3 0 1 2 y4a.c0 y4a.c1 y4a.c2 y4a.c3 ++
       [nMul 0 0, nMul 1 1, nMul 2 2, nMul 12 12, nCst ⟨4, 0⟩] ++ pushDelta 18 13 14 15 16 17 17) [] = some a3 := by
    simp only [List.append_assoc]
    rw [FoldC_append _ _ _ _ _ hf0, FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 y4a.c0 y4a.c1 y4a.c2 y4a.c3) (show (3 : Nat) = [y3, y2, y1].length from rfl)) hf1,
        FoldC_append _ _ _ _ _ hf2, show pushDelta 18 13 14 15 16 17 17 = pushDelta a2.length 13 14 15 16 17 17 by rw [hL2], hf3]
  have gD52 : idxGetC a3 52 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by simpa [hL2] using gD
  match tag with
  | 1 =>
    simp only [mkPade1Dag3D]; rw [FoldC_append _ _ _ _ _ hpre_fold]
    have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, cZero]
    simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD52, h0R, zero_sub]; exact ⟨_, rfl⟩
  | _ + 2 =>
    simp only [mkPade1Dag3D]; rw [FoldC_append _ _ _ _ _ hpre_fold]
    have h80 : cqrToR ⟨80, 0⟩ = (80 : ℝ) := by norm_num [cqrToR]
    simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD52, h80]; exact ⟨_, rfl⟩
  | 0 =>
    simp only [mkPade1Dag3D]; rw [FoldC_append _ _ _ _ _ hpre_fold]
    obtain ⟨b6, hfb6, hlb6, gd1, gd2, gd3, gr1, gr2, gr3, frb6⟩ := FoldC_push3D4_3Rho x a3 0 1 2 13 14 15 16 17 17
      y1 y2 y3 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g0) (by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g1)
      (by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g2) (by rw [fr3 _ (by omega)]; exact gx1)
      (by rw [fr3 _ (by omega)]; exact gx2) (by rw [fr3 _ (by omega)]; exact gx3) (by rw [fr3 _ (by omega)]; exact gx4)
      (by rw [fr3 _ (by omega)]; exact gc4) (by rw [fr3 _ (by omega)]; exact gc4)
    have hLb6 : b6.length = 119 := by omega
    have m0 : idxGetC b6 0 = some y1 := by rw [frb6 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g0
    have m1 : idxGetC b6 1 = some y2 := by rw [frb6 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g1
    have m2 : idxGetC b6 2 = some y3 := by rw [frb6 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g2
    have m13 : idxGetC b6 13 = some (y1*y1) := by rw [frb6 _ (by omega), fr3 _ (by omega)]; exact gx1
    have m14 : idxGetC b6 14 = some (y2*y2) := by rw [frb6 _ (by omega), fr3 _ (by omega)]; exact gx2
    have m15 : idxGetC b6 15 = some (y3*y3) := by rw [frb6 _ (by omega), fr3 _ (by omega)]; exact gx3
    have m17 : idxGetC b6 17 = some (4 : ℝ) := by rw [frb6 _ (by omega), fr3 _ (by omega)]; exact gc4
    have m52 : idxGetC b6 52 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb6 _ (by omega)]; exact gD52
    have m68 : idxGetC b6 68 = some (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by simpa [hL3] using gd1
    have m84 : idxGetC b6 84 = some (deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 (y4*y4)) := by simpa [hL3] using gd2
    have m100 : idxGetC b6 100 = some (deltaX4 (y3*y3) (y1*y1) (y2*y2) 4 (y4*y4) 4) := by simpa [hL3] using gd3
    have m106 : idxGetC b6 106 = some (rhoICD_t11 y1) := by simpa [hL3] using gr1
    have m112 : idxGetC b6 112 = some (rhoICD_t11 y2) := by simpa [hL3] using gr2
    have m118 : idxGetC b6 118 = some (rhoICD_t11 y3) := by simpa [hL3] using gr3
    have hc2 : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo]
    have hc3 : cqrToR ⟨3, 0⟩ = (3 : ℝ) := by norm_num [cqrToR]
    have hc6 : cqrToR ⟨6, 0⟩ = (6 : ℝ) := by norm_num [cqrToR]
    have hc15 : cqrToR ⟨15, 0⟩ = (15 : ℝ) := by norm_num [cqrToR]
    have hc16 : cqrToR ⟨16, 0⟩ = (16 : ℝ) := by norm_num [cqrToR]
    have hc36 : cqrToR ⟨36, 0⟩ = (36 : ℝ) := by norm_num [cqrToR]
    have hs1 : cqrToR ⟨1, 65535⟩ = (1 / 65536 : ℝ) := by norm_num [cqrToR]
    have hs2 : cqrToR ⟨1, 4095⟩ = (1 / 4096 : ℝ) := by norm_num [cqrToR]
    have hscale : ∀ (s N D : ℝ), s ≠ 0 → (s * N) * (s * D)⁻¹ = N * D⁻¹ := fun s N D hs => by rw [mul_inv_rev]; field_simp [hs]
    have hbody_gen : ∀ (v0 v1 v2 v13 v14 v15 v17 v52 v68 v84 v100 v106 v112 v118 : ℝ),
        idxGetC b6 0 = some v0 → idxGetC b6 1 = some v1 → idxGetC b6 2 = some v2 →
        idxGetC b6 13 = some v13 → idxGetC b6 14 = some v14 → idxGetC b6 15 = some v15 →
        idxGetC b6 17 = some v17 → idxGetC b6 52 = some v52 → idxGetC b6 68 = some v68 →
        idxGetC b6 84 = some v84 → idxGetC b6 100 = some v100 →
        idxGetC b6 106 = some v106 → idxGetC b6 112 = some v112 → idxGetC b6 118 = some v118 →
        ∃ b7 : List ℝ,
          FoldC (evalPt x)
            [ nCst cTwo, nMul 119 0, nMul 106 120, nMul 68 68, nCst ⟨15, 0⟩, nMul 123 122,
              nMul 13 52, nCst ⟨16, 0⟩, nMul 126 125, nAdd 124 127, nCst ⟨36, 0⟩, nMul 129 125,
              nAdd 124 130, nMul 68 131, nCst ⟨1, 65535⟩, nMul 133 132, nInv 134, nMul 133 128,
              nMul 136 135, nMul 121 137,
              nCst ⟨6, 0⟩, nMul 1 84, nMul 139 140, nMul 112 141, nCst ⟨3, 0⟩, nMul 84 84,
              nMul 143 144, nMul 14 52, nMul 17 146, nAdd 145 147, nCst ⟨1, 4095⟩, nMul 149 148,
              nInv 150, nMul 149 142, nMul 152 151,
              nMul 2 100, nMul 139 154, nMul 118 155, nMul 100 100, nMul 143 157, nMul 15 52,
              nMul 17 159, nAdd 158 160, nMul 149 161, nInv 162, nMul 149 156, nMul 164 163,
              nAdd 138 153, nAdd 166 165 ] b6 = some b7 ∧
          b7.length = 168 ∧
          idxGetC b7 167 = some
            (2 * v0 * v106 * ((15 * (v68 * v68) + 16 * (v13 * v52)) * (v68 * (15 * (v68 * v68) + 36 * (v13 * v52)))⁻¹) +
             v112 * (6 * (v1 * v84)) * (3 * (v84 * v84) + v17 * (v14 * v52))⁻¹ +
             v118 * (6 * (v2 * v100)) * (3 * (v100 * v100) + v17 * (v15 * v52))⁻¹) ∧
          (∀ k < 119, idxGetC b7 k = idxGetC b6 k) := by
      intro v0 v1 v2 v13 v14 v15 v17 v52 v68 v84 v100 v106 v112 v118
        q0 q1 q2 q13 q14 q15 q17 q52 q68 q84 q100 q106 q112 q118
      have h1 : ∀ (acc : List ℝ), acc.length = 119 →
          idxGetC acc 0 = some v0 → idxGetC acc 13 = some v13 → idxGetC acc 52 = some v52 →
          idxGetC acc 68 = some v68 → idxGetC acc 106 = some v106 →
          ∃ c1 : List ℝ,
            FoldC (evalPt x)
              [ nCst cTwo, nMul 119 0, nMul 106 120, nMul 68 68, nCst ⟨15, 0⟩, nMul 123 122,
                nMul 13 52, nCst ⟨16, 0⟩, nMul 126 125, nAdd 124 127, nCst ⟨36, 0⟩, nMul 129 125,
                nAdd 124 130, nMul 68 131, nCst ⟨1, 65535⟩, nMul 133 132, nInv 134, nMul 133 128,
                nMul 136 135, nMul 121 137 ] acc = some c1 ∧
            c1.length = 139 ∧
            idxGetC c1 138 = some (v106 * (2 * v0) * ((1/65536 * (15 * (v68 * v68) + 16 * (v13 * v52))) * (1/65536 * (v68 * (15 * (v68 * v68) + 36 * (v13 * v52))))⁻¹)) ∧
            (∀ k < 119, idxGetC c1 k = idxGetC acc k) := by
        intro acc hL a0 a13 a52 a68 a106
        refine fc_cst hL fun c w119 hw119 hL e g119 => ?_
        have e0 := e; have a0 := e.get (by omega) a0; have a13 := e.get (by omega) a13
        have a52 := e.get (by omega) a52; have a68 := e.get (by omega) a68; have a106 := e.get (by omega) a106
        refine fc_mul hL g119 a0 fun c w120 hw120 hL e g120 => ?_
        have e0 := e0.trans e; have a13 := e.get (by omega) a13; have a52 := e.get (by omega) a52
        have a68 := e.get (by omega) a68; have a106 := e.get (by omega) a106
        refine fc_mul hL a106 g120 fun c w121 hw121 hL e g121 => ?_
        have e0 := e0.trans e; have a13 := e.get (by omega) a13; have a52 := e.get (by omega) a52; have a68 := e.get (by omega) a68
        refine fc_mul hL a68 a68 fun c w122 hw122 hL e g122 => ?_
        have e0 := e0.trans e; have a13 := e.get (by omega) a13; have a52 := e.get (by omega) a52; have a68 := e.get (by omega) a68
        have g121 := e.get (by omega) g121
        refine fc_cst hL fun c w123 hw123 hL e g123 => ?_
        have e0 := e0.trans e; have a13 := e.get (by omega) a13; have a52 := e.get (by omega) a52; have a68 := e.get (by omega) a68
        have g121 := e.get (by omega) g121; have g122 := e.get (by omega) g122
        refine fc_mul hL g123 g122 fun c w124 hw124 hL e g124 => ?_
        have e0 := e0.trans e; have a13 := e.get (by omega) a13; have a52 := e.get (by omega) a52; have a68 := e.get (by omega) a68
        have g121 := e.get (by omega) g121
        refine fc_mul hL a13 a52 fun c w125 hw125 hL e g125 => ?_
        have e0 := e0.trans e; have a68 := e.get (by omega) a68; have g121 := e.get (by omega) g121; have g124 := e.get (by omega) g124
        refine fc_cst hL fun c w126 hw126 hL e g126 => ?_
        have e0 := e0.trans e; have a68 := e.get (by omega) a68; have g121 := e.get (by omega) g121
        have g124 := e.get (by omega) g124; have g125 := e.get (by omega) g125
        refine fc_mul hL g126 g125 fun c w127 hw127 hL e g127 => ?_
        have e0 := e0.trans e; have a68 := e.get (by omega) a68; have g121 := e.get (by omega) g121
        have g124 := e.get (by omega) g124; have g125 := e.get (by omega) g125
        refine fc_add hL g124 g127 fun c w128 hw128 hL e g128 => ?_
        have e0 := e0.trans e; have a68 := e.get (by omega) a68; have g121 := e.get (by omega) g121
        have g124 := e.get (by omega) g124; have g125 := e.get (by omega) g125
        refine fc_cst hL fun c w129 hw129 hL e g129 => ?_
        have e0 := e0.trans e; have a68 := e.get (by omega) a68; have g121 := e.get (by omega) g121
        have g124 := e.get (by omega) g124; have g125 := e.get (by omega) g125; have g128 := e.get (by omega) g128
        refine fc_mul hL g129 g125 fun c w130 hw130 hL e g130 => ?_
        have e0 := e0.trans e; have a68 := e.get (by omega) a68; have g121 := e.get (by omega) g121
        have g124 := e.get (by omega) g124; have g128 := e.get (by omega) g128
        refine fc_add hL g124 g130 fun c w131 hw131 hL e g131 => ?_
        have e0 := e0.trans e; have a68 := e.get (by omega) a68; have g121 := e.get (by omega) g121; have g128 := e.get (by omega) g128
        refine fc_mul hL a68 g131 fun c w132 hw132 hL e g132 => ?_
        have e0 := e0.trans e; have g121 := e.get (by omega) g121; have g128 := e.get (by omega) g128
        refine fc_cst hL fun c w133 hw133 hL e g133 => ?_
        have e0 := e0.trans e; have g121 := e.get (by omega) g121; have g128 := e.get (by omega) g128; have g132 := e.get (by omega) g132
        refine fc_mul hL g133 g132 fun c w134 hw134 hL e g134 => ?_
        have e0 := e0.trans e; have g121 := e.get (by omega) g121; have g128 := e.get (by omega) g128; have g133 := e.get (by omega) g133
        refine fc_inv hL g134 fun c w135 hw135 hL e g135 => ?_
        have e0 := e0.trans e; have g121 := e.get (by omega) g121; have g128 := e.get (by omega) g128; have g133 := e.get (by omega) g133
        refine fc_mul hL g133 g128 fun c w136 hw136 hL e g136 => ?_
        have e0 := e0.trans e; have g121 := e.get (by omega) g121; have g135 := e.get (by omega) g135
        refine fc_mul hL g136 g135 fun c w137 hw137 hL e g137 => ?_
        have e0 := e0.trans e; have g121 := e.get (by omega) g121
        refine fc_mul hL g121 g137 fun c w138 hw138 hL e g138 => ?_
        have e0 := e0.trans e
        refine ⟨c, rfl, hL, ?_, fun k hk => e0 k (by omega)⟩
        rw [g138, hw138, hw137, hw136, hw135, hw134, hw133, hw132, hw131, hw130, hw129, hw128, hw127, hw126, hw125, hw124, hw123, hw122, hw121, hw120, hw119, hc2, hc15, hc16, hc36, hs1]
      obtain ⟨c1, hfc1, hLc1, gc138, frc1⟩ := h1 b6 hLb6 q0 q13 q52 q68 q106
      have h2 : ∃ c2 : List ℝ,
          FoldC (evalPt x)
            [ nCst ⟨6, 0⟩, nMul 1 84, nMul 139 140, nMul 112 141, nCst ⟨3, 0⟩, nMul 84 84,
              nMul 143 144, nMul 14 52, nMul 17 146, nAdd 145 147, nCst ⟨1, 4095⟩, nMul 149 148,
              nInv 150, nMul 149 142, nMul 152 151 ] c1 = some c2 ∧
          c2.length = 154 ∧
          idxGetC c2 153 = some ((1/4096*(v112*(6*(v1*v84))))*(1/4096*(3*(v84*v84)+v17*(v14*v52)))⁻¹) ∧
          idxGetC c2 139 = some (6 : ℝ) ∧ idxGetC c2 143 = some (3 : ℝ) ∧ idxGetC c2 149 = some (1 / 4096 : ℝ) ∧
          (∀ k < 139, idxGetC c2 k = idxGetC c1 k) := by
        have k1 : idxGetC c1 1 = some v1 := by rw [frc1 _ (by omega)]; exact q1
        have k14 : idxGetC c1 14 = some v14 := by rw [frc1 _ (by omega)]; exact q14
        have k17 : idxGetC c1 17 = some v17 := by rw [frc1 _ (by omega)]; exact q17
        have k52 : idxGetC c1 52 = some v52 := by rw [frc1 _ (by omega)]; exact q52
        have k84 : idxGetC c1 84 = some v84 := by rw [frc1 _ (by omega)]; exact q84
        have k112 : idxGetC c1 112 = some v112 := by rw [frc1 _ (by omega)]; exact q112
        refine fc_cst hLc1 fun c w139 hw139 hL e g139 => ?_
        have e0 := e; have k1 := e.get (by omega) k1; have k14 := e.get (by omega) k14; have k17 := e.get (by omega) k17
        have k52 := e.get (by omega) k52; have k84 := e.get (by omega) k84; have k112 := e.get (by omega) k112
        refine fc_mul hL k1 k84 fun c w140 hw140 hL e g140 => ?_
        have e0 := e0.trans e; have k14 := e.get (by omega) k14; have k17 := e.get (by omega) k17; have k52 := e.get (by omega) k52
        have k84 := e.get (by omega) k84; have k112 := e.get (by omega) k112; have g139 := e.get (by omega) g139
        refine fc_mul hL g139 g140 fun c w141 hw141 hL e g141 => ?_
        have e0 := e0.trans e; have k14 := e.get (by omega) k14; have k17 := e.get (by omega) k17; have k52 := e.get (by omega) k52
        have k84 := e.get (by omega) k84; have k112 := e.get (by omega) k112; have g139 := e.get (by omega) g139
        refine fc_mul hL k112 g141 fun c w142 hw142 hL e g142 => ?_
        have e0 := e0.trans e; have k14 := e.get (by omega) k14; have k17 := e.get (by omega) k17; have k52 := e.get (by omega) k52
        have k84 := e.get (by omega) k84; have g139 := e.get (by omega) g139
        refine fc_cst hL fun c w143 hw143 hL e g143 => ?_
        have e0 := e0.trans e; have k14 := e.get (by omega) k14; have k17 := e.get (by omega) k17; have k52 := e.get (by omega) k52
        have k84 := e.get (by omega) k84; have g139 := e.get (by omega) g139; have g142 := e.get (by omega) g142
        refine fc_mul hL k84 k84 fun c w144 hw144 hL e g144 => ?_
        have e0 := e0.trans e; have k14 := e.get (by omega) k14; have k17 := e.get (by omega) k17; have k52 := e.get (by omega) k52
        have g139 := e.get (by omega) g139; have g142 := e.get (by omega) g142; have g143 := e.get (by omega) g143
        refine fc_mul hL g143 g144 fun c w145 hw145 hL e g145 => ?_
        have e0 := e0.trans e; have k14 := e.get (by omega) k14; have k17 := e.get (by omega) k17; have k52 := e.get (by omega) k52
        have g139 := e.get (by omega) g139; have g142 := e.get (by omega) g142; have g143 := e.get (by omega) g143
        refine fc_mul hL k14 k52 fun c w146 hw146 hL e g146 => ?_
        have e0 := e0.trans e; have k17 := e.get (by omega) k17; have g139 := e.get (by omega) g139
        have g142 := e.get (by omega) g142; have g143 := e.get (by omega) g143; have g145 := e.get (by omega) g145
        refine fc_mul hL k17 g146 fun c w147 hw147 hL e g147 => ?_
        have e0 := e0.trans e; have g139 := e.get (by omega) g139; have g142 := e.get (by omega) g142
        have g143 := e.get (by omega) g143; have g145 := e.get (by omega) g145
        refine fc_add hL g145 g147 fun c w148 hw148 hL e g148 => ?_
        have e0 := e0.trans e; have g139 := e.get (by omega) g139; have g142 := e.get (by omega) g142; have g143 := e.get (by omega) g143
        refine fc_cst hL fun c w149 hw149 hL e g149 => ?_
        have e0 := e0.trans e; have g139 := e.get (by omega) g139; have g142 := e.get (by omega) g142
        have g143 := e.get (by omega) g143; have g148 := e.get (by omega) g148
        refine fc_mul hL g149 g148 fun c w150 hw150 hL e g150 => ?_
        have e0 := e0.trans e; have g139 := e.get (by omega) g139; have g142 := e.get (by omega) g142
        have g143 := e.get (by omega) g143; have g149 := e.get (by omega) g149
        refine fc_inv hL g150 fun c w151 hw151 hL e g151 => ?_
        have e0 := e0.trans e; have g139 := e.get (by omega) g139; have g142 := e.get (by omega) g142
        have g143 := e.get (by omega) g143; have g149 := e.get (by omega) g149
        refine fc_mul hL g149 g142 fun c w152 hw152 hL e g152 => ?_
        have e0 := e0.trans e; have g139 := e.get (by omega) g139; have g143 := e.get (by omega) g143
        have g149 := e.get (by omega) g149; have g151 := e.get (by omega) g151
        refine fc_mul hL g152 g151 fun c w153 hw153 hL e g153 => ?_
        have e0 := e0.trans e; have g139 := e.get (by omega) g139; have g143 := e.get (by omega) g143; have g149 := e.get (by omega) g149
        refine ⟨c, rfl, hL, ?_, ?_, ?_, ?_, fun k hk => e0 k (by omega)⟩
        · rw [g153, hw153, hw152, hw151, hw150, hw149, hw148, hw147, hw146, hw145, hw144, hw143, hw142, hw141, hw140, hw139, hc3, hc6, hs2]
        · rw [g139, hw139, hc6]
        · rw [g143, hw143, hc3]
        · rw [g149, hw149, hs2]
      obtain ⟨c2, hfc2, hLc2, gc153, gc139, gc143, gc149, frc2⟩ := h2
      let s1 := v106*(2*v0)*((1/65536*(15*(v68*v68)+16*(v13*v52)))*(1/65536*(v68*(15*(v68*v68)+36*(v13*v52))))⁻¹)
      let s2 := (1/4096*(v112*(6*(v1*v84))))*(1/4096*(3*(v84*v84)+v17*(v14*v52)))⁻¹
      have h3 : ∃ c3 : List ℝ,
          FoldC (evalPt x)
            [ nMul 2 100, nMul 139 154, nMul 118 155, nMul 100 100, nMul 143 157, nMul 15 52,
              nMul 17 159, nAdd 158 160, nMul 149 161, nInv 162, nMul 149 156, nMul 164 163,
              nAdd 138 153, nAdd 166 165 ] c2 = some c3 ∧
          c3.length = 168 ∧
          idxGetC c3 167 = some
            (2 * v0 * v106 * ((15 * (v68 * v68) + 16 * (v13 * v52)) * (v68 * (15 * (v68 * v68) + 36 * (v13 * v52)))⁻¹) +
             v112 * (6 * (v1 * v84)) * (3 * (v84 * v84) + v17 * (v14 * v52))⁻¹ +
             v118 * (6 * (v2 * v100)) * (3 * (v100 * v100) + v17 * (v15 * v52))⁻¹) ∧
          (∀ k < 119, idxGetC c3 k = idxGetC b6 k) := by
        have p2 : idxGetC c2 2 = some v2 := by rw [frc2 _ (by omega), frc1 _ (by omega)]; exact q2
        have p15 : idxGetC c2 15 = some v15 := by rw [frc2 _ (by omega), frc1 _ (by omega)]; exact q15
        have p17 : idxGetC c2 17 = some v17 := by rw [frc2 _ (by omega), frc1 _ (by omega)]; exact q17
        have p52 : idxGetC c2 52 = some v52 := by rw [frc2 _ (by omega), frc1 _ (by omega)]; exact q52
        have p100 : idxGetC c2 100 = some v100 := by rw [frc2 _ (by omega), frc1 _ (by omega)]; exact q100
        have p118 : idxGetC c2 118 = some v118 := by rw [frc2 _ (by omega), frc1 _ (by omega)]; exact q118
        have p138 : idxGetC c2 138 = some s1 := by rw [frc2 _ (by omega)]; exact gc138
        refine fc_mul hLc2 p2 p100 fun c w154 hw154 hL e g154 => ?_
        have e0 := e; have p15 := e.get (by omega) p15; have p17 := e.get (by omega) p17; have p52 := e.get (by omega) p52
        have p100 := e.get (by omega) p100; have p118 := e.get (by omega) p118; have p138 := e.get (by omega) p138
        have p139 := e.get (by omega) gc139; have p143 := e.get (by omega) gc143; have p149 := e.get (by omega) gc149; have p153 := e.get (by omega) gc153
        refine fc_mul hL p139 g154 fun c w155 hw155 hL e g155 => ?_
        have e0 := e0.trans e; have p15 := e.get (by omega) p15; have p17 := e.get (by omega) p17; have p52 := e.get (by omega) p52
        have p100 := e.get (by omega) p100; have p118 := e.get (by omega) p118; have p138 := e.get (by omega) p138
        have p143 := e.get (by omega) p143; have p149 := e.get (by omega) p149; have p153 := e.get (by omega) p153
        refine fc_mul hL p118 g155 fun c w156 hw156 hL e g156 => ?_
        have e0 := e0.trans e; have p15 := e.get (by omega) p15; have p17 := e.get (by omega) p17; have p52 := e.get (by omega) p52
        have p100 := e.get (by omega) p100; have p138 := e.get (by omega) p138
        have p143 := e.get (by omega) p143; have p149 := e.get (by omega) p149; have p153 := e.get (by omega) p153
        refine fc_mul hL p100 p100 fun c w157 hw157 hL e g157 => ?_
        have e0 := e0.trans e; have p15 := e.get (by omega) p15; have p17 := e.get (by omega) p17; have p52 := e.get (by omega) p52
        have p138 := e.get (by omega) p138; have p143 := e.get (by omega) p143; have p149 := e.get (by omega) p149
        have p153 := e.get (by omega) p153; have g156 := e.get (by omega) g156
        refine fc_mul hL p143 g157 fun c w158 hw158 hL e g158 => ?_
        have e0 := e0.trans e; have p15 := e.get (by omega) p15; have p17 := e.get (by omega) p17; have p52 := e.get (by omega) p52
        have p138 := e.get (by omega) p138; have p149 := e.get (by omega) p149; have p153 := e.get (by omega) p153; have g156 := e.get (by omega) g156
        refine fc_mul hL p15 p52 fun c w159 hw159 hL e g159 => ?_
        have e0 := e0.trans e; have p17 := e.get (by omega) p17; have p138 := e.get (by omega) p138
        have p149 := e.get (by omega) p149; have p153 := e.get (by omega) p153; have g156 := e.get (by omega) g156; have g158 := e.get (by omega) g158
        refine fc_mul hL p17 g159 fun c w160 hw160 hL e g160 => ?_
        have e0 := e0.trans e; have p138 := e.get (by omega) p138; have p149 := e.get (by omega) p149
        have p153 := e.get (by omega) p153; have g156 := e.get (by omega) g156; have g158 := e.get (by omega) g158
        refine fc_add hL g158 g160 fun c w161 hw161 hL e g161 => ?_
        have e0 := e0.trans e; have p138 := e.get (by omega) p138; have p149 := e.get (by omega) p149
        have p153 := e.get (by omega) p153; have g156 := e.get (by omega) g156
        refine fc_mul hL p149 g161 fun c w162 hw162 hL e g162 => ?_
        have e0 := e0.trans e; have p138 := e.get (by omega) p138; have p149 := e.get (by omega) p149
        have p153 := e.get (by omega) p153; have g156 := e.get (by omega) g156
        refine fc_inv hL g162 fun c w163 hw163 hL e g163 => ?_
        have e0 := e0.trans e; have p138 := e.get (by omega) p138; have p149 := e.get (by omega) p149
        have p153 := e.get (by omega) p153; have g156 := e.get (by omega) g156
        refine fc_mul hL p149 g156 fun c w164 hw164 hL e g164 => ?_
        have e0 := e0.trans e; have p138 := e.get (by omega) p138; have p153 := e.get (by omega) p153; have g163 := e.get (by omega) g163
        refine fc_mul hL g164 g163 fun c w165 hw165 hL e g165 => ?_
        have e0 := e0.trans e; have p138 := e.get (by omega) p138; have p153 := e.get (by omega) p153
        refine fc_add hL p138 p153 fun c w166 hw166 hL e g166 => ?_
        have e0 := e0.trans e; have g165 := e.get (by omega) g165
        refine fc_add hL g166 g165 fun c w167 hw167 hL e g167 => ?_
        have e0 := e0.trans e
        refine ⟨c, rfl, hL, ?_, fun k hk => by rw [e0 k (by omega), frc2 _ (by omega), frc1 _ hk]⟩
        rw [g167, hw167, hw166, hw165, hw164, hw163, hw162, hw161, hw160, hw159, hw158, hw157, hw156, hw155, hw154]
        apply congrArg some
        dsimp only [s1, s2]
        rw [hscale (1 / 65536 : ℝ) _ _ (by norm_num), hscale (1 / 4096 : ℝ) _ _ (by norm_num), hscale (1 / 4096 : ℝ) _ _ (by norm_num)]
        ring
      obtain ⟨c3, hfc3, hLc3, gc167, frc3⟩ := h3
      have hcat : FoldC (evalPt x)
          [ nCst cTwo, nMul 119 0, nMul 106 120, nMul 68 68, nCst ⟨15, 0⟩, nMul 123 122,
            nMul 13 52, nCst ⟨16, 0⟩, nMul 126 125, nAdd 124 127, nCst ⟨36, 0⟩, nMul 129 125,
            nAdd 124 130, nMul 68 131, nCst ⟨1, 65535⟩, nMul 133 132, nInv 134, nMul 133 128,
            nMul 136 135, nMul 121 137,
            nCst ⟨6, 0⟩, nMul 1 84, nMul 139 140, nMul 112 141, nCst ⟨3, 0⟩, nMul 84 84,
            nMul 143 144, nMul 14 52, nMul 17 146, nAdd 145 147, nCst ⟨1, 4095⟩, nMul 149 148,
            nInv 150, nMul 149 142, nMul 152 151,
            nMul 2 100, nMul 139 154, nMul 118 155, nMul 100 100, nMul 143 157, nMul 15 52,
            nMul 17 159, nAdd 158 160, nMul 149 161, nInv 162, nMul 149 156, nMul 164 163,
            nAdd 138 153, nAdd 166 165 ] b6 = some c3 := by
        have h12 := FoldC_append (evalPt x)
          [ nCst cTwo, nMul 119 0, nMul 106 120, nMul 68 68, nCst ⟨15, 0⟩, nMul 123 122,
            nMul 13 52, nCst ⟨16, 0⟩, nMul 126 125, nAdd 124 127, nCst ⟨36, 0⟩, nMul 129 125,
            nAdd 124 130, nMul 68 131, nCst ⟨1, 65535⟩, nMul 133 132, nInv 134, nMul 133 128,
            nMul 136 135, nMul 121 137 ]
          [ nCst ⟨6, 0⟩, nMul 1 84, nMul 139 140, nMul 112 141, nCst ⟨3, 0⟩, nMul 84 84,
            nMul 143 144, nMul 14 52, nMul 17 146, nAdd 145 147, nCst ⟨1, 4095⟩, nMul 149 148,
            nInv 150, nMul 149 142, nMul 152 151 ] b6 c1 hfc1
        have h12' : FoldC (evalPt x)
            [ nCst cTwo, nMul 119 0, nMul 106 120, nMul 68 68, nCst ⟨15, 0⟩, nMul 123 122,
              nMul 13 52, nCst ⟨16, 0⟩, nMul 126 125, nAdd 124 127, nCst ⟨36, 0⟩, nMul 129 125,
              nAdd 124 130, nMul 68 131, nCst ⟨1, 65535⟩, nMul 133 132, nInv 134, nMul 133 128,
              nMul 136 135, nMul 121 137,
              nCst ⟨6, 0⟩, nMul 1 84, nMul 139 140, nMul 112 141, nCst ⟨3, 0⟩, nMul 84 84,
              nMul 143 144, nMul 14 52, nMul 17 146, nAdd 145 147, nCst ⟨1, 4095⟩, nMul 149 148,
              nInv 150, nMul 149 142, nMul 152 151 ] b6 = some c2 := by
          simpa only [List.cons_append, List.nil_append] using h12.trans hfc2
        have h123 := FoldC_append (evalPt x)
          [ nCst cTwo, nMul 119 0, nMul 106 120, nMul 68 68, nCst ⟨15, 0⟩, nMul 123 122,
            nMul 13 52, nCst ⟨16, 0⟩, nMul 126 125, nAdd 124 127, nCst ⟨36, 0⟩, nMul 129 125,
            nAdd 124 130, nMul 68 131, nCst ⟨1, 65535⟩, nMul 133 132, nInv 134, nMul 133 128,
            nMul 136 135, nMul 121 137,
            nCst ⟨6, 0⟩, nMul 1 84, nMul 139 140, nMul 112 141, nCst ⟨3, 0⟩, nMul 84 84,
            nMul 143 144, nMul 14 52, nMul 17 146, nAdd 145 147, nCst ⟨1, 4095⟩, nMul 149 148,
            nInv 150, nMul 149 142, nMul 152 151 ]
          [ nMul 2 100, nMul 139 154, nMul 118 155, nMul 100 100, nMul 143 157, nMul 15 52,
            nMul 17 159, nAdd 158 160, nMul 149 161, nInv 162, nMul 149 156, nMul 164 163,
            nAdd 138 153, nAdd 166 165 ] b6 c2 h12'
        simpa only [List.cons_append, List.nil_append] using h123.trans hfc3
      exact ⟨c3, hcat, hLc3, gc167, frc3⟩
    have hbody := hbody_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ m0 m1 m2 m13 m14 m15 m17 m52 m68 m84 m100 m106 m112 m118
    obtain ⟨b7, hfb7, hLb7, gP1, frb7⟩ := hbody
    obtain ⟨b8, hfb8, hlb8, gRhs, frb8⟩ := FoldC_pushAff3 x b7 0 1 2 y1 y2 y3 rhs.c0 rhs.c1 rhs.c2 rhs.c3
      (by omega) (by omega) (by omega) (by rw [frb7 _ (by omega)]; exact m0) (by rw [frb7 _ (by omega)]; exact m1) (by rw [frb7 _ (by omega)]; exact m2)
    unfold pushPade1MinusRhs; dsimp only
    rw [FoldC_append_of _ (by rw [hL3]) hfb6, List.append_assoc,
        FoldC_append _ _ _ _ _ hfb7, FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 rhs.c0 rhs.c1 rhs.c2 rhs.c3) (by omega)) hfb8]
    have gP1_8 : idxGetC b8 167 = some (pade1X y1 y2 y3 (y4 * y4)) := by
      rw [frb8 _ (by omega)]; convert gP1 using 2; unfold pade1X; ring
    have gRhs_8 : idxGetC b8 177 = some (evalAff3 rhs y1 y2 y3) := by simpa [hLb7, evalAff3] using gRhs
    simp only [FoldC, evalPt, nSub, gP1_8, gRhs_8]; exact ⟨b8, rfl⟩

/-- Shared prefix for `7796879304` 4D sheared pure-poly certificates (`y4 = L4(y1,y2,y3) + s`). -/
noncomputable def l4_7796 (y1 y2 y3 : ℝ) : ℝ := (3.16 : ℝ) - 0.62 * (y1 - 2) + 0.54 * (y2 + y3 - 4)

theorem eval_push7796ShearPrefix4D (y1 y2 y3 s : ℝ) :
    let y4 := l4_7796 y1 y2 y3 + s
    ∃ out : List ℝ, FoldC (evalPt (![y1, y2, y3, s] : Fin 4 → ℝ)) push7796ShearPrefix4D [] = some out ∧
      out.length = 55 ∧ idxGetC out 0 = some y1 ∧ idxGetC out 1 = some y2 ∧ idxGetC out 2 = some y3 ∧
      idxGetC out 14 = some y4 ∧ idxGetC out 15 = some (y1*y1) ∧ idxGetC out 16 = some (y2*y2) ∧
      idxGetC out 17 = some (y3*y3) ∧ idxGetC out 18 = some (y4*y4) ∧ idxGetC out 19 = some (4 : ℝ) ∧
      idxGetC out 54 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, s]; set y4 := l4_7796 y1 y2 y3 + s
  have hf0 : FoldC (evalPt x) [nVar 0, nVar 1, nVar 2, nVar 3] [] = some [s, y3, y2, y1] := by simp [FoldC, evalPt, nVar, x]
  obtain ⟨a1, hf1, hl1, gL4, fr1⟩ := FoldC_pushAff3 x [s, y3, y2, y1] 0 1 2 y1 y2 y3 ⟨224, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩ (by simp) (by simp) (by simp) rfl rfl rfl
  have hL1 : a1.length = 14 := by simp at hl1; exact hl1
  have g0 : idxGetC a1 0 = some y1 := by rw [fr1 _ (by simp)]; rfl
  have g1 : idxGetC a1 1 = some y2 := by rw [fr1 _ (by simp)]; rfl
  have g2 : idxGetC a1 2 = some y3 := by rw [fr1 _ (by simp)]; rfl
  have g3 : idxGetC a1 3 = some s := by rw [fr1 _ (by simp)]; rfl
  have g13 : idxGetC a1 13 = some (l4_7796 y1 y2 y3) := by convert gL4 using 2; unfold l4_7796 cqrToR; norm_num; ring
  have h4R : cqrToR ⟨4, 0⟩ = (4 : ℝ) := by norm_num [cqrToR]
  have hmid : ∃ a2 : List ℝ, FoldC (evalPt x) [nAdd 13 3, nMul 0 0, nMul 1 1, nMul 2 2, nMul 14 14, nCst ⟨4, 0⟩] a1 = some a2 ∧
      a2.length = 20 ∧ idxGetC a2 14 = some y4 ∧ idxGetC a2 15 = some (y1*y1) ∧ idxGetC a2 16 = some (y2*y2) ∧
      idxGetC a2 17 = some (y3*y3) ∧ idxGetC a2 18 = some (y4*y4) ∧ idxGetC a2 19 = some (4 : ℝ) ∧ (∀ k < 14, idxGetC a2 k = idxGetC a1 k) := by
    simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only
      [FoldC, evalPt, nAdd, nMul, nCst, idxGetC_cons_lt, idxGetC_cons_self', g0, g1, g2, g3, g13, h4R]
    refine ⟨_, rfl, by simp [hL1], ?_, ?_, ?_, ?_, ?_, ?_, fun k hk => by simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt]⟩ <;>
      (simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self', y4])
  obtain ⟨a2, hf2, hL2, gy4, gx1, gx2, gx3, gx4, gc4, fr2⟩ := hmid
  obtain ⟨a3, hf3, hl3, gD, fr3⟩ := FoldC_pushDelta x a2 15 16 17 18 19 19 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
  unfold push7796ShearPrefix4D; simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf0, FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 ⟨224, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩) (show (4 : Nat) = [s, y3, y2, y1].length from rfl)) hf1,
      FoldC_append _ _ _ _ _ hf2, show pushDelta 20 15 16 17 18 19 19 = pushDelta a2.length 15 16 17 18 19 19 by rw [hL2], hf3]
  exact ⟨a3, rfl, by omega, by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g0, by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g1,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g2, by rw [fr3 _ (by omega)]; exact gy4,
    by rw [fr3 _ (by omega)]; exact gx1, by rw [fr3 _ (by omega)]; exact gx2, by rw [fr3 _ (by omega)]; exact gx3,
    by rw [fr3 _ (by omega)]; exact gx4, by rw [fr3 _ (by omega)]; exact gc4, by simpa [hL2] using gD⟩

/-- Family 3b: `mk7796Poly1Dag4D` (pure-poly `dt1 - 0.002*(y1-2) > 0.002` + pruners). -/
theorem eval_mk7796Poly1Dag4D (tag : Nat) (sq : SqHint) (y1 y2 y3 s : ℝ) :
    let y4 := l4_7796 y1 y2 y3 + s
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x4 := y4 * y4
    let d := deltaX x1 x2 x3 x4 4 4; let d4_1 := deltaX4 x1 x2 x3 x4 4 4
    let Q1 := 15 * (d4_1 * d4_1) + 36 * (x1 * d)
    let num1 := 75 * (d4_1 * d4_1) ^ 2 + 180 * (x1 * d) * (d4_1 * d4_1) + 576 * (x1 * d) ^ 2
    ∃ rs : List ℝ, FoldC (evalPt (![y1, y2, y3, s] : Fin 4 → ℝ)) (mk7796Poly1Dag4D tag sq) [] =
        some ((match tag with
          | 1 => (3.01 : ℝ) - y4 | 2 => -d | 3 => d - 80
          | _ => rhoICD_t11 y1 * (4 * (y1 * x1)) * num1 - ((0.002 : ℝ) + 0.002 * (y1 - 2)) * ((d4_1 * d4_1) * (Q1 * Q1))) :: rs) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, s]; set y4 := l4_7796 y1 y2 y3 + s
  obtain ⟨a0, hf0, hL0, g0, _, _, gy4, gx1, gx2, gx3, gx4, gc4, gD⟩ := eval_push7796ShearPrefix4D y1 y2 y3 s
  match tag with
  | 1 =>
    simp only [mk7796Poly1Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h301 : cqrToR ⟨301, 99⟩ = (3.01 : ℝ) := by norm_num [cqrToR]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gy4, h301]; exact ⟨_, rfl⟩
  | 2 =>
    simp only [mk7796Poly1Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, cZero]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h0R, zero_sub]; exact ⟨_, rfl⟩
  | 3 =>
    simp only [mk7796Poly1Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h80 : cqrToR ⟨80, 0⟩ = (80 : ℝ) := by norm_num [cqrToR]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h80]; exact ⟨_, rfl⟩
  | 0 | _ + 4 =>
    unfold mk7796Poly1Dag4D; simp only [List.append_assoc]; rw [FoldC_append _ _ _ _ _ hf0]
    obtain ⟨b1, hfb1, hlb1, gd1, frb1⟩ := FoldC_pushD4 x a0 15 16 17 18 19 19 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
    obtain ⟨b2, hfb2, hlb2, gr1, frb2⟩ := FoldC_pushRho x b1 0 y1 (by omega) (by rw [frb1 _ (by omega)]; exact g0)
    have hLb2 : b2.length = 77 := by omega
    have m0 : idxGetC b2 0 = some y1 := by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact g0
    have m15 : idxGetC b2 15 = some (y1*y1) := by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact gx1
    have m19 : idxGetC b2 19 = some (4 : ℝ) := by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact gc4
    have m54 : idxGetC b2 54 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact gD
    have m70 : idxGetC b2 70 = some (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb2 _ (by omega)]; simpa [hL0] using gd1
    have m76 : idxGetC b2 76 = some (rhoICD_t11 y1) := by simpa [hlb1, hL0] using gr1
    have hc2 : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo]
    have hc15 : cqrToR ⟨15, 0⟩ = (15 : ℝ) := by norm_num [cqrToR]
    have hc36 : cqrToR ⟨36, 0⟩ = (36 : ℝ) := by norm_num [cqrToR]
    have hc75 : cqrToR ⟨75, 0⟩ = (75 : ℝ) := by norm_num [cqrToR]
    have hc180 : cqrToR ⟨180, 0⟩ = (180 : ℝ) := by norm_num [cqrToR]
    have hc576 : cqrToR ⟨576, 0⟩ = (576 : ℝ) := by norm_num [cqrToR]
    have hc002 : cqrToR ⟨2, 999⟩ = (0.002 : ℝ) := by norm_num [cqrToR]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 15 16 17 18 19 19) (by omega)) hfb1,
        FoldC_append_of _ (congrArg (fun o => pushRho o 0) (by omega)) hfb2]
    rw [show b2 = [] ++ b2 from rfl]
    fc_step_ge hLb2
    rw [hc2, hc15, hc36, hc75, hc180, hc576, hc002]
    exact ⟨_, congrArg some (congrArg (· :: _) (by ring))⟩

/-- Family 3c: `mk7796Poly2Dag4D` (pure-poly `dt2 + 0.001*(y1-2) + 0.0005*(y2-y3) + 0.001 > 0` + pruners). -/
theorem eval_mk7796Poly2Dag4D (tag : Nat) (sq : SqHint) (y1 y2 y3 s : ℝ) :
    let y4 := l4_7796 y1 y2 y3 + s
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x4 := y4 * y4
    let d := deltaX x1 x2 x3 x4 4 4; let d4_1 := deltaX4 x1 x2 x3 x4 4 4; let d4_2 := deltaX4 x2 x3 x1 4 4 x4
    let D2 := 3 * (d4_2 * d4_2) + 4 * (x2 * d); let c2 := x1 + x2 - 4
    ∃ rs : List ℝ, FoldC (evalPt (![y1, y2, y3, s] : Fin 4 → ℝ)) (mk7796Poly2Dag4D tag sq) [] =
        some ((match tag with
          | 1 => (3.01 : ℝ) - y4 | 2 => -d | 3 => d - 80
          | _ => rhoICD_t11 y2 * (6 * y2) * (c2 * (4 * (x2 * d) - 3 * (d4_2 * d4_2)) - 4 * (x2 * (d4_2 * d4_1))) +
                 ((0.001 : ℝ) + 0.001 * (y1 - 2) + 0.0005 * (y2 - y3)) * (D2 * D2)) :: rs) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, s]; set y4 := l4_7796 y1 y2 y3 + s
  obtain ⟨a0, hf0, hL0, g0, g1, g2, gy4, gx1, gx2, gx3, gx4, gc4, gD⟩ := eval_push7796ShearPrefix4D y1 y2 y3 s
  match tag with
  | 1 =>
    simp only [mk7796Poly2Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h301 : cqrToR ⟨301, 99⟩ = (3.01 : ℝ) := by norm_num [cqrToR]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gy4, h301]; exact ⟨_, rfl⟩
  | 2 =>
    simp only [mk7796Poly2Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, cZero]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h0R, zero_sub]; exact ⟨_, rfl⟩
  | 3 =>
    simp only [mk7796Poly2Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h80 : cqrToR ⟨80, 0⟩ = (80 : ℝ) := by norm_num [cqrToR]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h80]; exact ⟨_, rfl⟩
  | 0 | _ + 4 =>
    unfold mk7796Poly2Dag4D; simp only [List.append_assoc]; rw [FoldC_append _ _ _ _ _ hf0]
    obtain ⟨b1, hfb1, hlb1, gd1, frb1⟩ := FoldC_pushD4 x a0 15 16 17 18 19 19 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
    obtain ⟨b2, hfb2, hlb2, gd2, frb2⟩ := FoldC_pushD4 x b1 16 17 15 19 19 18 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [frb1 _ (by omega)]; exact gx2) (by rw [frb1 _ (by omega)]; exact gx3) (by rw [frb1 _ (by omega)]; exact gx1)
      (by rw [frb1 _ (by omega)]; exact gc4) (by rw [frb1 _ (by omega)]; exact gc4) (by rw [frb1 _ (by omega)]; exact gx4)
    obtain ⟨b3, hfb3, hlb3, gr2, frb3⟩ := FoldC_pushRho x b2 1 y2 (by omega) (by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact g1)
    have hLb3 : b3.length = 93 := by omega
    have m0 : idxGetC b3 0 = some y1 := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact g0
    have m1 : idxGetC b3 1 = some y2 := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact g1
    have m2 : idxGetC b3 2 = some y3 := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact g2
    have m15 : idxGetC b3 15 = some (y1*y1) := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gx1
    have m16 : idxGetC b3 16 = some (y2*y2) := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gx2
    have m19 : idxGetC b3 19 = some (4 : ℝ) := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gc4
    have m54 : idxGetC b3 54 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gD
    have m70 : idxGetC b3 70 = some (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb3 _ (by omega), frb2 _ (by omega)]; simpa [hL0] using gd1
    have m86 : idxGetC b3 86 = some (deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 (y4*y4)) := by rw [frb3 _ (by omega)]; simpa [hlb1, hL0] using gd2
    have m92 : idxGetC b3 92 = some (rhoICD_t11 y2) := by simpa [hlb2, hlb1, hL0] using gr2
    have hc2 : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo]
    have hc3 : cqrToR ⟨3, 0⟩ = (3 : ℝ) := by norm_num [cqrToR]
    have hc6 : cqrToR ⟨6, 0⟩ = (6 : ℝ) := by norm_num [cqrToR]
    have hc001 : cqrToR ⟨1, 999⟩ = (0.001 : ℝ) := by norm_num [cqrToR]
    have hc0005 : cqrToR ⟨5, 9999⟩ = (0.0005 : ℝ) := by norm_num [cqrToR]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 15 16 17 18 19 19) (by omega)) hfb1,
        FoldC_append_of _ (congrArg (fun o => pushD4 o 16 17 15 19 19 18) (by omega)) hfb2,
        FoldC_append_of _ (congrArg (fun o => pushRho o 1) (by omega)) hfb3]
    have htail_gen : ∀ (v0 v1 v2 v15 v16 v19 v54 v70 v86 v92 : ℝ),
        idxGetC b3 0 = some v0 → idxGetC b3 1 = some v1 → idxGetC b3 2 = some v2 →
        idxGetC b3 15 = some v15 → idxGetC b3 16 = some v16 → idxGetC b3 19 = some v19 →
        idxGetC b3 54 = some v54 → idxGetC b3 70 = some v70 → idxGetC b3 86 = some v86 →
        idxGetC b3 92 = some v92 →
        ∃ rs : List ℝ,
          FoldC (evalPt x)
            [ nAdd 15 16, nSub 93 19, nMul 86 86, nCst ⟨3, 0⟩, nMul 96 95, nMul 16 54, nMul 19 98,
              nAdd 97 99, nSub 99 97, nMul 94 101, nMul 86 70, nMul 16 103, nMul 19 104, nSub 102 105,
              nCst ⟨6, 0⟩, nMul 107 1, nMul 92 108, nMul 109 106, nMul 100 100, nCst cTwo, nSub 0 112,
              nCst ⟨1, 999⟩, nMul 114 113, nAdd 114 115, nSub 1 2, nCst ⟨5, 9999⟩, nMul 118 117,
              nAdd 116 119, nMul 120 111, nAdd 110 121 ] b3 =
            some ((v92 * (6 * v1) * ((v15 + v16 - v19) * (v19 * (v16 * v54) - 3 * (v86 * v86)) - v19 * (v16 * (v86 * v70))) +
                   ((0.001 : ℝ) + 0.001 * (v0 - 2) + 0.0005 * (v1 - v2)) * ((3 * (v86 * v86) + v19 * (v16 * v54)) * (3 * (v86 * v86) + v19 * (v16 * v54)))) :: rs) := by
      intro v0 v1 v2 v15 v16 v19 v54 v70 v86 v92 q0 q1 q2 q15 q16 q19 q54 q70 q86 q92
      have h1 : ∃ c1 : List ℝ,
          FoldC (evalPt x)
            [ nAdd 15 16, nSub 93 19, nMul 86 86, nCst ⟨3, 0⟩, nMul 96 95, nMul 16 54, nMul 19 98,
              nAdd 97 99, nSub 99 97, nMul 94 101, nMul 86 70, nMul 16 103, nMul 19 104, nSub 102 105 ] b3 = some c1 ∧
          c1.length = 107 ∧
          idxGetC c1 100 = some (3 * (v86 * v86) + v19 * (v16 * v54)) ∧
          idxGetC c1 106 = some ((v15 + v16 - v19) * (v19 * (v16 * v54) - 3 * (v86 * v86)) - v19 * (v16 * (v86 * v70))) ∧
          (∀ k < 93, idxGetC c1 k = idxGetC b3 k) := by
        refine fc_add hLb3 q15 q16 fun c w93 hw93 hL e g93 => ?_
        have e0 := e; have q15 := e.get (by omega) q15; have q16 := e.get (by omega) q16; have q19 := e.get (by omega) q19
        have q54 := e.get (by omega) q54; have q70 := e.get (by omega) q70; have q86 := e.get (by omega) q86
        refine fc_sub hL g93 q19 fun c w94 hw94 hL e g94 => ?_
        have e0 := e0.trans e; have q16 := e.get (by omega) q16; have q19 := e.get (by omega) q19
        have q54 := e.get (by omega) q54; have q70 := e.get (by omega) q70; have q86 := e.get (by omega) q86
        refine fc_mul hL q86 q86 fun c w95 hw95 hL e g95 => ?_
        have e0 := e0.trans e; have q16 := e.get (by omega) q16; have q19 := e.get (by omega) q19
        have q54 := e.get (by omega) q54; have q70 := e.get (by omega) q70; have q86 := e.get (by omega) q86; have g94 := e.get (by omega) g94
        refine fc_cst hL fun c w96 hw96 hL e g96 => ?_
        have e0 := e0.trans e; have q16 := e.get (by omega) q16; have q19 := e.get (by omega) q19
        have q54 := e.get (by omega) q54; have q70 := e.get (by omega) q70; have q86 := e.get (by omega) q86
        have g94 := e.get (by omega) g94; have g95 := e.get (by omega) g95
        refine fc_mul hL g96 g95 fun c w97 hw97 hL e g97 => ?_
        have e0 := e0.trans e; have q16 := e.get (by omega) q16; have q19 := e.get (by omega) q19
        have q54 := e.get (by omega) q54; have q70 := e.get (by omega) q70; have q86 := e.get (by omega) q86; have g94 := e.get (by omega) g94
        refine fc_mul hL q16 q54 fun c w98 hw98 hL e g98 => ?_
        have e0 := e0.trans e; have q16 := e.get (by omega) q16; have q19 := e.get (by omega) q19
        have q70 := e.get (by omega) q70; have q86 := e.get (by omega) q86; have g94 := e.get (by omega) g94; have g97 := e.get (by omega) g97
        refine fc_mul hL q19 g98 fun c w99 hw99 hL e g99 => ?_
        have e0 := e0.trans e; have q16 := e.get (by omega) q16; have q19 := e.get (by omega) q19
        have q70 := e.get (by omega) q70; have q86 := e.get (by omega) q86; have g94 := e.get (by omega) g94; have g97 := e.get (by omega) g97
        refine fc_add hL g97 g99 fun c w100 hw100 hL e g100 => ?_
        have e0 := e0.trans e; have q16 := e.get (by omega) q16; have q19 := e.get (by omega) q19
        have q70 := e.get (by omega) q70; have q86 := e.get (by omega) q86; have g94 := e.get (by omega) g94
        have g97 := e.get (by omega) g97; have g99 := e.get (by omega) g99
        refine fc_sub hL g99 g97 fun c w101 hw101 hL e g101 => ?_
        have e0 := e0.trans e; have q16 := e.get (by omega) q16; have q19 := e.get (by omega) q19
        have q70 := e.get (by omega) q70; have q86 := e.get (by omega) q86; have g94 := e.get (by omega) g94; have g100 := e.get (by omega) g100
        refine fc_mul hL g94 g101 fun c w102 hw102 hL e g102 => ?_
        have e0 := e0.trans e; have q16 := e.get (by omega) q16; have q19 := e.get (by omega) q19
        have q70 := e.get (by omega) q70; have q86 := e.get (by omega) q86; have g100 := e.get (by omega) g100
        refine fc_mul hL q86 q70 fun c w103 hw103 hL e g103 => ?_
        have e0 := e0.trans e; have q16 := e.get (by omega) q16; have q19 := e.get (by omega) q19
        have g100 := e.get (by omega) g100; have g102 := e.get (by omega) g102
        refine fc_mul hL q16 g103 fun c w104 hw104 hL e g104 => ?_
        have e0 := e0.trans e; have q19 := e.get (by omega) q19
        have g100 := e.get (by omega) g100; have g102 := e.get (by omega) g102
        refine fc_mul hL q19 g104 fun c w105 hw105 hL e g105 => ?_
        have e0 := e0.trans e; have g100 := e.get (by omega) g100; have g102 := e.get (by omega) g102
        refine fc_sub hL g102 g105 fun c w106 hw106 hL e g106 => ?_
        have e0 := e0.trans e; have g100 := e.get (by omega) g100
        refine ⟨c, rfl, hL, ?_, ?_, fun k hk => e0 k (by omega)⟩
        · rw [g100, hw100, hw99, hw98, hw97, hw96, hw95, hc3]
        · rw [g106, hw106, hw105, hw104, hw103, hw102, hw101, hw99, hw98, hw97, hw96, hw95, hw94, hw93, hc3]
      obtain ⟨c1, hfc1, hLc1, gc100, gc106, frc1⟩ := h1
      let d2 := 3 * (v86 * v86) + v19 * (v16 * v54)
      let num2 := (v15 + v16 - v19) * (v19 * (v16 * v54) - 3 * (v86 * v86)) - v19 * (v16 * (v86 * v70))
      have h2 : ∃ rs : List ℝ,
          FoldC (evalPt x)
            [ nCst ⟨6, 0⟩, nMul 107 1, nMul 92 108, nMul 109 106, nMul 100 100, nCst cTwo, nSub 0 112,
              nCst ⟨1, 999⟩, nMul 114 113, nAdd 114 115, nSub 1 2, nCst ⟨5, 9999⟩, nMul 118 117,
              nAdd 116 119, nMul 120 111, nAdd 110 121 ] c1 =
            some ((v92 * (6 * v1) * num2 + ((0.001 : ℝ) + 0.001 * (v0 - 2) + 0.0005 * (v1 - v2)) * (d2 * d2)) :: rs) := by
        suffices ∃ out : List ℝ,
            FoldC (evalPt x)
              [ nCst ⟨6, 0⟩, nMul 107 1, nMul 92 108, nMul 109 106, nMul 100 100, nCst cTwo, nSub 0 112,
                nCst ⟨1, 999⟩, nMul 114 113, nAdd 114 115, nSub 1 2, nCst ⟨5, 9999⟩, nMul 118 117,
                nAdd 116 119, nMul 120 111, nAdd 110 121 ] c1 = some out ∧
            ∃ rs : List ℝ, out = (v92 * (6 * v1) * num2 + ((0.001 : ℝ) + 0.001 * (v0 - 2) + 0.0005 * (v1 - v2)) * (d2 * d2)) :: rs by
          obtain ⟨_, hf, rs, rfl⟩ := this; exact ⟨rs, hf⟩
        have p0 : idxGetC c1 0 = some v0 := by rw [frc1 _ (by omega)]; exact q0
        have p1 : idxGetC c1 1 = some v1 := by rw [frc1 _ (by omega)]; exact q1
        have p2 : idxGetC c1 2 = some v2 := by rw [frc1 _ (by omega)]; exact q2
        have p92 : idxGetC c1 92 = some v92 := by rw [frc1 _ (by omega)]; exact q92
        refine fc_cst hLc1 fun c w107 hw107 hL e g107 => ?_
        have p0 := e.get (by omega) p0; have p1 := e.get (by omega) p1; have p2 := e.get (by omega) p2
        have p92 := e.get (by omega) p92; have p100 := e.get (by omega) gc100; have p106 := e.get (by omega) gc106
        refine fc_mul hL g107 p1 fun c w108 hw108 hL e g108 => ?_
        have p0 := e.get (by omega) p0; have p1 := e.get (by omega) p1; have p2 := e.get (by omega) p2
        have p92 := e.get (by omega) p92; have p100 := e.get (by omega) p100; have p106 := e.get (by omega) p106
        refine fc_mul hL p92 g108 fun c w109 hw109 hL e g109 => ?_
        have p0 := e.get (by omega) p0; have p1 := e.get (by omega) p1; have p2 := e.get (by omega) p2
        have p100 := e.get (by omega) p100; have p106 := e.get (by omega) p106
        refine fc_mul hL g109 p106 fun c w110 hw110 hL e g110 => ?_
        have p0 := e.get (by omega) p0; have p1 := e.get (by omega) p1; have p2 := e.get (by omega) p2; have p100 := e.get (by omega) p100
        refine fc_mul hL p100 p100 fun c w111 hw111 hL e g111 => ?_
        have p0 := e.get (by omega) p0; have p1 := e.get (by omega) p1; have p2 := e.get (by omega) p2; have g110 := e.get (by omega) g110
        refine fc_cst hL fun c w112 hw112 hL e g112 => ?_
        have p0 := e.get (by omega) p0; have p1 := e.get (by omega) p1; have p2 := e.get (by omega) p2
        have g110 := e.get (by omega) g110; have g111 := e.get (by omega) g111
        refine fc_sub hL p0 g112 fun c w113 hw113 hL e g113 => ?_
        have p1 := e.get (by omega) p1; have p2 := e.get (by omega) p2
        have g110 := e.get (by omega) g110; have g111 := e.get (by omega) g111
        refine fc_cst hL fun c w114 hw114 hL e g114 => ?_
        have p1 := e.get (by omega) p1; have p2 := e.get (by omega) p2
        have g110 := e.get (by omega) g110; have g111 := e.get (by omega) g111; have g113 := e.get (by omega) g113
        refine fc_mul hL g114 g113 fun c w115 hw115 hL e g115 => ?_
        have p1 := e.get (by omega) p1; have p2 := e.get (by omega) p2
        have g110 := e.get (by omega) g110; have g111 := e.get (by omega) g111; have g114 := e.get (by omega) g114
        refine fc_add hL g114 g115 fun c w116 hw116 hL e g116 => ?_
        have p1 := e.get (by omega) p1; have p2 := e.get (by omega) p2
        have g110 := e.get (by omega) g110; have g111 := e.get (by omega) g111
        refine fc_sub hL p1 p2 fun c w117 hw117 hL e g117 => ?_
        have g110 := e.get (by omega) g110; have g111 := e.get (by omega) g111; have g116 := e.get (by omega) g116
        refine fc_cst hL fun c w118 hw118 hL e g118 => ?_
        have g110 := e.get (by omega) g110; have g111 := e.get (by omega) g111
        have g116 := e.get (by omega) g116; have g117 := e.get (by omega) g117
        refine fc_mul hL g118 g117 fun c w119 hw119 hL e g119 => ?_
        have g110 := e.get (by omega) g110; have g111 := e.get (by omega) g111; have g116 := e.get (by omega) g116
        refine fc_add hL g116 g119 fun c w120 hw120 hL e g120 => ?_
        have g110 := e.get (by omega) g110; have g111 := e.get (by omega) g111
        refine fc_mul hL g120 g111 fun c w121 hw121 hL e g121 => ?_
        have g110 := e.get (by omega) g110
        refine fc_add hL g110 g121 fun c w122 hw122 hL e g122 => ?_
        have hhead : c = w122 :: c.tail := by
          cases c with
          | nil => simp at hL
          | cons hd tl =>
            have : idxGetC (hd :: tl) 122 = some hd := by
              have hlen : (hd :: tl).length - 1 = 122 := by simp at hL ⊢; omega
              rw [← hlen]; simpa using idxGetC_cons_self hd tl
            rw [this] at g122; cases g122; rfl
        refine ⟨c, rfl, c.tail, hhead.trans (congrArg (· :: c.tail) ?_)⟩
        rw [hw122, hw121, hw120, hw119, hw118, hw117, hw116, hw115, hw114, hw113, hw112, hw111, hw110, hw109, hw108, hw107, hc2, hc6, hc001, hc0005]
      obtain ⟨rs, hfc2⟩ := h2
      have hcat := FoldC_append (evalPt x)
        [ nAdd 15 16, nSub 93 19, nMul 86 86, nCst ⟨3, 0⟩, nMul 96 95, nMul 16 54, nMul 19 98,
          nAdd 97 99, nSub 99 97, nMul 94 101, nMul 86 70, nMul 16 103, nMul 19 104, nSub 102 105 ]
        [ nCst ⟨6, 0⟩, nMul 107 1, nMul 92 108, nMul 109 106, nMul 100 100, nCst cTwo, nSub 0 112,
          nCst ⟨1, 999⟩, nMul 114 113, nAdd 114 115, nSub 1 2, nCst ⟨5, 9999⟩, nMul 118 117,
          nAdd 116 119, nMul 120 111, nAdd 110 121 ] b3 c1 hfc1
      exact ⟨rs, by simpa only [List.cons_append, List.nil_append] using hcat.trans hfc2⟩
    exact htail_gen _ _ _ _ _ _ _ _ _ _ m0 m1 m2 m15 m16 m19 m54 m70 m86 m92

end Kepler.Nli.T11Direct.K2Align
