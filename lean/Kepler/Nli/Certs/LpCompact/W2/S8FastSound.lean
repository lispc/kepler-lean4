/-
Kepler.Nli.LpCompact.W2.S8FastSound — Soundness Bridge for `patchS8Adapter`.

Proves that `patchS8Adapter pinY5 pinY6 mk` preserves node vocabulary (`op ≤ 7 ∨ op = 11`)
and evaluates the exact original target at `subS8 pinY5 pinY6 x` for ANY `lpPreludeNodes`-prefixed
DAG builder `mk`.

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Certs.LpCompact.W2.S8Fast
public import Kepler.Nli.Engines.LpCompact.FlatCoreSound

@[expose] public section

namespace Kepler.Nli.LpCompact.W2

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI mk2 mkc mk7)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false

noncomputable def subS8 (pinY5 pinY6 : Bool) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i =>
    if pinY5 && i.val == 4 then Real.sqrt 8
    else if pinY6 && i.val == 5 then Real.sqrt 8
    else x i

private def RelAcc (sub : (Fin 6 → ℝ) → (Fin 6 → ℝ))
    (acc acc' : List ((Fin 6 → ℝ) → ℝ)) : Prop :=
  acc.length = acc'.length ∧
  ∀ i, match idxGetG acc i, idxGetG acc' i with
       | some f, some g => ∀ x, g x = f (sub x)
       | none, none => True
       | _, _ => False

private theorem idxGetG_cons_cases {α : Type} (a : α) (l : List α) (i : Nat) :
    (l.length ≤ i ∧ idxGetG (a :: l) i = some a) ∨
    (i < l.length ∧ idxGetG (a :: l) i = idxGetG l i) := by
  by_cases hlt : i < l.length
  · right; refine ⟨hlt, ?_⟩
    simp only [idxGetG, List.length_cons]
    have h1 : l.length + 1 - 1 - i = (l.length - 1 - i) + 1 := by omega
    rw [h1]; rfl
  · left; refine ⟨by omega, ?_⟩
    simp only [idxGetG, List.length_cons]
    have h0 : l.length + 1 - 1 - i = 0 := by omega
    rw [h0]; rfl

private theorem relAcc_cons {sub : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    {acc acc' : List ((Fin 6 → ℝ) → ℝ)} {f g : (Fin 6 → ℝ) → ℝ}
    (hrel : RelAcc sub acc acc') (hfg : ∀ x, g x = f (sub x)) :
    RelAcc sub (f :: acc) (g :: acc') := by
  refine ⟨by simp [hrel.1], fun i => ?_⟩
  rcases idxGetG_cons_cases f acc i with ⟨hge, hf⟩ | ⟨hlt, hf⟩
  · have hg : idxGetG (g :: acc') i = some g := by
      rcases idxGetG_cons_cases g acc' i with ⟨_, hgo⟩ | ⟨hlt', _⟩
      · exact hgo
      · have := hrel.1; omega
    rw [hf, hg]; exact hfg
  · have hg : idxGetG (g :: acc') i = idxGetG acc' i := by
      rcases idxGetG_cons_cases g acc' i with ⟨hge', _⟩ | ⟨_, hgo⟩
      · have := hrel.1; omega
      · exact hgo
    rw [hf, hg]; exact hrel.2 i

private theorem fold_tail_sub_gen (pinY5 pinY6 : Bool)
    (ns : List (OxI.NNode 6))
    (hno45 : ∀ nd ∈ ns, ¬ (nd.op = 1 ∧ ((pinY5 = true ∧ nd.a = 4) ∨ (pinY6 = true ∧ nd.a = 5)))) :
    ∀ acc acc' ff fs,
      RelAcc (subS8 pinY5 pinY6) acc acc' →
      FoldI evalLpFunI ns acc = some (ff :: fs) →
      ∃ gg gs, FoldI evalLpFunI ns acc' = some (gg :: gs) ∧
        ∀ x, gg x = ff (subS8 pinY5 pinY6 x) := by
  induction ns with
  | nil =>
      intro acc acc' ff fs hrel hfold
      cases acc with
      | nil => cases hfold
      | cons a rest =>
          simp only [FoldI] at hfold; injection hfold with hEq
          cases acc' with
          | nil => simp [RelAcc] at hrel
          | cons g gs =>
              have hlen : rest.length = gs.length := by have := hrel.1; simp at this; omega
              have htop := hrel.2 rest.length
              have ha : idxGetG (a :: rest) rest.length = some a := by simp [idxGetG, nthOptG]
              have hg : idxGetG (g :: gs) rest.length = some g := by rw [hlen]; simp [idxGetG, nthOptG]
              rw [ha, hg] at htop
              have hff : a = ff := by injection hEq
              exact ⟨g, gs, rfl, fun x => by rw [← hff]; exact htop x⟩
  | cons nd rest ih =>
      intro acc acc' ff fs hrel hfold
      simp only [FoldI] at hfold
      cases hnd : evalLpFunI acc nd with
      | none => simp [hnd] at hfold
      | some f =>
          simp only [hnd] at hfold
          have hno := hno45 nd (by simp)
          have hno_rest : ∀ m ∈ rest, ¬ (m.op = 1 ∧ ((pinY5 = true ∧ m.a = 4) ∨ (pinY6 = true ∧ m.a = 5))) :=
            fun m hm => hno45 m (by simp [hm])
          have hev : ∃ g, evalLpFunI acc' nd = some g ∧ ∀ x, g x = f (subS8 pinY5 pinY6 x) := by
            rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
            match op with
            | 0 =>
                simp only [evalLpFunI, evalLpFun] at hnd ⊢
                cases hnd; exact ⟨_, rfl, fun _ => rfl⟩
            | 1 =>
                simp only [evalLpFunI, evalLpFun] at hnd ⊢
                split_ifs at hnd ⊢ with ha
                · cases hnd
                  have hne4 : ¬ (pinY5 = true ∧ a = 4) := fun h => hno ⟨rfl, Or.inl h⟩
                  have hne5 : ¬ (pinY6 = true ∧ a = 5) := fun h => hno ⟨rfl, Or.inr h⟩
                  exact ⟨_, rfl, fun x => by simp [subS8, hne4, hne5]⟩
            | 2 =>
                simp only [evalLpFunI, evalLpFun] at hnd ⊢
                have r1 := hrel.2 a; have r2 := hrel.2 nb
                cases ha : idxGetG acc a with
                | none => simp [ha] at hnd
                | some A =>
                    cases ha' : idxGetG acc' a with
                    | none => rw [ha, ha'] at r1; exact False.elim r1
                    | some A' =>
                        rw [ha, ha'] at r1; dsimp only at r1
                        cases hb : idxGetG acc nb with
                        | none => simp [ha, hb] at hnd
                        | some B =>
                            cases hb' : idxGetG acc' nb with
                            | none => rw [hb, hb'] at r2; exact False.elim r2
                            | some B' =>
                                rw [hb, hb'] at r2; dsimp only at r2
                                simp [ha, hb] at hnd; cases hnd
                                exact ⟨_, rfl, fun x => by simp [r1 x, r2 x]⟩
            | 3 =>
                simp only [evalLpFunI, evalLpFun] at hnd ⊢
                have r1 := hrel.2 a; have r2 := hrel.2 nb
                cases ha : idxGetG acc a with
                | none => simp [ha] at hnd
                | some A =>
                    cases ha' : idxGetG acc' a with
                    | none => rw [ha, ha'] at r1; exact False.elim r1
                    | some A' =>
                        rw [ha, ha'] at r1; dsimp only at r1
                        cases hb : idxGetG acc nb with
                        | none => simp [ha, hb] at hnd
                        | some B =>
                            cases hb' : idxGetG acc' nb with
                            | none => rw [hb, hb'] at r2; exact False.elim r2
                            | some B' =>
                                rw [hb, hb'] at r2; dsimp only at r2
                                simp [ha, hb] at hnd; cases hnd
                                exact ⟨_, rfl, fun x => by simp [r1 x, r2 x]⟩
            | 4 =>
                simp only [evalLpFunI, evalLpFun] at hnd ⊢
                have r1 := hrel.2 a; have r2 := hrel.2 nb
                cases ha : idxGetG acc a with
                | none => simp [ha] at hnd
                | some A =>
                    cases ha' : idxGetG acc' a with
                    | none => rw [ha, ha'] at r1; exact False.elim r1
                    | some A' =>
                        rw [ha, ha'] at r1; dsimp only at r1
                        cases hb : idxGetG acc nb with
                        | none => simp [ha, hb] at hnd
                        | some B =>
                            cases hb' : idxGetG acc' nb with
                            | none => rw [hb, hb'] at r2; exact False.elim r2
                            | some B' =>
                                rw [hb, hb'] at r2; dsimp only at r2
                                simp [ha, hb] at hnd; cases hnd
                                exact ⟨_, rfl, fun x => by simp [r1 x, r2 x]⟩
            | 5 =>
                simp only [evalLpFunI, evalLpFun] at hnd ⊢
                have r1 := hrel.2 a
                cases ha : idxGetG acc a <;> cases ha' : idxGetG acc' a <;> rw [ha, ha'] at r1 <;> simp at r1 <;> simp [ha] at hnd
                cases hnd; exact ⟨_, rfl, fun x => by simp [r1 x]⟩
            | 6 =>
                simp only [evalLpFunI, evalLpFun] at hnd ⊢
                have r1 := hrel.2 a
                cases ha : idxGetG acc a <;> cases ha' : idxGetG acc' a <;> rw [ha, ha'] at r1 <;> simp at r1 <;> simp [ha] at hnd
                cases hnd; exact ⟨_, rfl, fun x => by simp [r1 x]⟩
            | 7 =>
                simp only [evalLpFunI, evalLpFun] at hnd ⊢
                match a with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 => cases hnd; exact ⟨_, rfl, fun _ => rfl⟩
                | _ + 7 => cases hnd
            | 11 =>
                simp only [evalLpFunI, evalLpFun] at hnd ⊢
                have r1 := hrel.2 a
                cases ha : idxGetG acc a <;> cases ha' : idxGetG acc' a <;> rw [ha, ha'] at r1 <;> simp at r1 <;> simp [ha] at hnd
                cases hnd; exact ⟨_, rfl, fun x => by simp [r1 x]⟩
            | 8 | 9 | 10 | _ + 12 => simp [evalLpFunI, evalLpFun] at hnd
          obtain ⟨g, hg, hfg⟩ := hev
          simp only [FoldI, hg]
          exact ih hno_rest (f :: acc) (g :: acc') ff fs (relAcc_cons hrel hfg) hfold

private theorem fold_append_eq {β : Type} (step : List β → OxI.NNode 6 → Option β) :
    ∀ (l1 l2 : List (OxI.NNode 6)) (acc : List β) (res : List β),
      FoldI step (l1 ++ l2) acc = some res →
      ∃ mid, FoldI step l1 acc = some mid ∧ FoldI step l2 mid = some res
  | [], l2, acc, res, h => ⟨acc, rfl, h⟩
  | nd :: rest, l2, acc, res, h => by
      simp only [List.cons_append, FoldI] at h
      cases hnd : step acc nd with
      | none => simp [hnd] at h
      | some v =>
          simp only [hnd] at h
          obtain ⟨mid, h1, h2⟩ := fold_append_eq step rest l2 (v :: acc) res h
          exact ⟨mid, by simp [FoldI, hnd, h1], h2⟩

private theorem fold_append_intro {β : Type} (step : List β → OxI.NNode 6 → Option β) :
    ∀ (l1 l2 : List (OxI.NNode 6)) (acc mid res : List β),
      FoldI step l1 acc = some mid → FoldI step l2 mid = some res →
      FoldI step (l1 ++ l2) acc = some res
  | [], _, _, _, _, rfl, h2 => h2
  | nd :: rest, l2, acc, mid, res, h1, h2 => by
      simp only [FoldI] at h1
      cases hnd : step acc nd with
      | none => simp [hnd] at h1
      | some v =>
          simp only [hnd] at h1
          simp only [List.cons_append, FoldI, hnd]
          exact fold_append_intro step rest l2 (v :: acc) mid res h1 h2

private theorem patchS8_prelude12_rel (pinY5 pinY6 : Bool) :
    let pre12 : List (OxI.NNode 6) :=
      [mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0,
       mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5]
    let pre12' : List (OxI.NNode 6) :=
      [mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0,
       if pinY5 then mk7 6 else mk2 1 4 0,
       if pinY6 then mk7 6 else mk2 1 5 0,
       mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3,
       if pinY5 then mkc ⟨8, 0⟩ else mk2 4 4 4,
       if pinY6 then mkc ⟨8, 0⟩ else mk2 4 5 5]
    ∀ acc, FoldI evalLpFunI pre12 [] = some acc →
      ∃ acc', FoldI evalLpFunI pre12' [] = some acc' ∧ RelAcc (subS8 pinY5 pinY6) acc acc' := by
  intro pre12 pre12' acc hfold
  cases pinY5 <;> cases pinY6 <;>
  · dsimp only [pre12, pre12', Bool.false_eq_true, ↓reduceIte, FoldI, evalLpFunI, evalLpFun,
      mk2, mkc, mk7, idxGetG, nthOptG, List.length_cons, List.length_nil] at hfold ⊢
    cases hfold
    refine ⟨_, rfl, rfl, fun i => ?_⟩
    by_cases hi : i < 12
    · interval_cases i <;>
        simp [idxGetG, nthOptG, subS8, qrToQ_def, Real.mul_self_sqrt (show (0 : ℝ) ≤ 8 by norm_num)]
    · have h0 : 12 - 1 - i = 0 := by omega
      simp [idxGetG, h0, nthOptG, subS8, qrToQ_def, Real.mul_self_sqrt (show (0 : ℝ) ≤ 8 by norm_num)]

theorem patchS8Adapter_sound_gen (pinY5 pinY6 : Bool)
    (mk : Nat → List QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (P : (Fin 6 → ℝ) → Prop)
    (hvoc : ∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11)
    (heval : ∀ tags sqrts, mk tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, P x → ff x = F x)
    (hpre : ∀ tags sqrts, mk tags sqrts ≠ [] →
      ∃ rest, mk tags sqrts = lpPreludeNodes ++ rest ∧
        ∀ nd ∈ rest, nd.op ≠ 1) :
    (∀ tags sqrts nd, nd ∈ patchS8Adapter pinY5 pinY6 mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, patchS8Adapter pinY5 pinY6 mk tags sqrts ≠ [] →
      ∃ gg gs, FoldI evalLpFunI (patchS8Adapter pinY5 pinY6 mk tags sqrts) [] = some (gg :: gs) ∧
        ∀ x, P (subS8 pinY5 pinY6 x) → gg x = F (subS8 pinY5 pinY6 x)) := by
  have hsplit : ∀ rest,
      let pre12 := [mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0,
                    mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5]
      let tail12 := [mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
                     mk7 0, mk7 1, mk7 2, mk7 3, mk7 4, mk7 5, mk7 6]
      lpPreludeNodes ++ rest = pre12 ++ (tail12 ++ rest) := fun _ => rfl
  refine ⟨fun tags sqrts nd hnd => ?_, fun tags sqrts hne => ?_⟩
  · by_cases hne0 : mk tags sqrts = []
    · simp [patchS8Adapter, patchS8Nodes, hne0] at hnd
    · obtain ⟨rest, hmk, _⟩ := hpre tags sqrts hne0
      simp only [patchS8Adapter, hmk, lpPreludeNodes, List.cons_append, List.nil_append, patchS8Nodes,
        List.mem_cons] at hnd
      rcases hnd with rfl|rfl|rfl|rfl|h|h|rfl|rfl|rfl|rfl|h|h|hr
      · simp [mk2]
      · simp [mk2]
      · simp [mk2]
      · simp [mk2]
      · split_ifs at h <;> subst h <;> simp [mk7, mk2]
      · split_ifs at h <;> subst h <;> simp [mk7, mk2]
      · simp [mk2]
      · simp [mk2]
      · simp [mk2]
      · simp [mk2]
      · split_ifs at h <;> subst h <;> simp [mkc, mk2]
      · split_ifs at h <;> subst h <;> simp [mkc, mk2]
      · apply hvoc tags sqrts nd
        rw [hmk]; unfold lpPreludeNodes; simp [hr]
  · have hne0 : mk tags sqrts ≠ [] := fun h0 => by simp [patchS8Adapter, patchS8Nodes, h0] at hne
    obtain ⟨ff, fs, hf, hfeq⟩ := heval tags sqrts hne0
    obtain ⟨rest, hmk, hno1⟩ := hpre tags sqrts hne0
    rw [hmk, hsplit] at hf
    obtain ⟨mid, h1, h2⟩ := fold_append_eq evalLpFunI _ _ [] (ff :: fs) hf
    obtain ⟨mid', h1', hrel⟩ := patchS8_prelude12_rel pinY5 pinY6 mid h1
    have hno45 : ∀ nd ∈ [mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
                          mk7 0, mk7 1, mk7 2, mk7 3, mk7 4, mk7 5, mk7 6] ++ rest,
        ¬ (nd.op = 1 ∧ ((pinY5 = true ∧ nd.a = 4) ∨ (pinY6 = true ∧ nd.a = 5))) := by
      intro nd hnd
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) | hr
      · simp [mkc]
      · simp [mkc]
      · simp [mkc]
      · simp [mkc]
      · simp [mkc]
      · simp [mk7]
      · simp [mk7]
      · simp [mk7]
      · simp [mk7]
      · simp [mk7]
      · simp [mk7]
      · simp [mk7]
      · exact fun h => hno1 nd hr h.1
    obtain ⟨gg, gs, h2', hgg⟩ := fold_tail_sub_gen pinY5 pinY6 _ hno45 mid mid' ff fs hrel h2
    refine ⟨gg, gs, ?_, fun x hx => ?_⟩
    · simp only [patchS8Adapter, hmk, lpPreludeNodes, List.cons_append, List.nil_append, patchS8Nodes]
      exact fold_append_intro evalLpFunI _ _ [] _ _ h1' h2'
    · rw [hgg x, hfeq (subS8 pinY5 pinY6 x) hx]

end Kepler.Nli.LpCompact.W2
