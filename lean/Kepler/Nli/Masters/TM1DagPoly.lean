/-
Kepler.Nli.Masters.TM1DagPoly — Soundness of `buildPoly3DM`, `buildQ5M`, `buildIntQ5StepM`, `buildTaumLbM`.

Uses `dag_bind_nstep` / `dag_bind_step` / `forIn_cons_yield` / `powSel_k` / `psel3_k` so NO `do`
block is ever duplicated in tactics, guaranteeing <10s compilation with zero `whnf` blowup.

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.TM1DagBase

@[expose] public section

namespace Kepler.Nli.Masters

open OxI hiding idxGetG
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ deltaXY vec6 mk2 mkc)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

private theorem rw_pair {α : Type} {p : DagB × α} {d : DagB} {a : α} {P : DagB × α → Prop}
    (hp : P p) (heq : p = (d, a)) : P (d, a) := heq ▸ hp

private theorem bind_eval {α β : Type} {m : DagM α} {k : α → DagM β} {d0 : DagB} {P : DagB → β → Prop}
    (h : ∀ d1 a1, m d0 = (d1, a1) → P (k a1 d1).1 (k a1 d1).2) :
    P ((m >>= k) d0).1 ((m >>= k) d0).2 := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, a1⟩
  exact h d1 a1 hm

private theorem dag_bind_nstep {α : Type} {m : DagM α} {k : α → DagM Nat}
    {d0 : DagB} {f : (Fin 6 → ℝ) → ℝ}
    (h : ∀ d1 a1, m d0 = (d1, a1) → DagExt d0 d1 ∧ DagNodeStep d1 (k a1 d1).1 (k a1 d1).2 f) :
    DagNodeStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 f := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, a1⟩
  obtain ⟨he, hs⟩ := h d1 a1 hm
  exact ⟨hs.1, he.trans hs.2.1, hs.2.2⟩

private theorem dag_bind_step {α : Type} {m : DagM α} {k : α → DagM Nat}
    {d0 : DagB} {f : (Fin 6 → ℝ) → ℝ}
    (h : ∀ d1 a1, m d0 = (d1, a1) → DagExt d0 d1 ∧ DagStep d1 (k a1 d1).1 (k a1 d1).2 f) :
    DagStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 f := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, a1⟩
  obtain ⟨he, hs⟩ := h d1 a1 hm
  exact ⟨hs.1, he.trans hs.2.1, hs.2.2.1, hs.2.2.2⟩

private theorem forIn_cons_yield {α β : Type} {a : α} {rest : List α} {acc : β}
    {body : α → β → DagM (ForInStep β)} {dC : DagB}
    (P : DagB → β → Prop) {Q : DagB → β → Prop}
    (h1 : ∃ b1, (body a acc dC).2 = ForInStep.yield b1 ∧ P (body a acc dC).1 b1)
    (h2 : ∀ d1 b1, P d1 b1 → Q (forIn rest b1 body d1).1 (forIn rest b1 body d1).2) :
    Q (forIn (a :: rest) acc body dC).1 (forIn (a :: rest) acc body dC).2 := by
  simp only [List.forIn_cons, Bind.bind]
  rcases hb : body a acc dC with ⟨d1, s⟩
  rw [hb] at h1
  rcases h1 with ⟨b1, rfl, hp1⟩
  exact h2 d1 b1 hp1

private theorem mkU4_spec {d0 dEnd : DagB} {p : Nat × Nat × Nat × Nat} (yi : Fin 6) (cMid cInvR : Nat)
    (hok : DagOK d0) (hp0 : PreludeEq d0)
    (hm : NodeEq d0 cMid (fun _ => (113 / 50 : ℝ)))
    (hi : NodeEq d0 cInvR (fun _ => (50 / 13 : ℝ)))
    (heq : (do
      let d' ← dSub yi.val cMid
      let u ← dMul cInvR d'
      let u2 ← dMul u u
      let u3 ← dMul u2 u
      let u4 ← dMul u2 u2
      pure (u, u2, u3, u4)) d0 = (dEnd, p)) :
    DagOK dEnd ∧ DagExt d0 dEnd ∧
    NodeEq dEnd p.1 (fun x => (50 / 13 : ℝ) * (x yi - 113 / 50)) ∧
    NodeEq dEnd p.2.1 (fun x => ((50 / 13 : ℝ) * (x yi - 113 / 50)) ^ 2) ∧
    NodeEq dEnd p.2.2.1 (fun x => ((50 / 13 : ℝ) * (x yi - 113 / 50)) ^ 3) ∧
    NodeEq dEnd p.2.2.2 (fun x => ((50 / 13 : ℝ) * (x yi - 113 / 50)) ^ 4) := by
  dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure] at heq
  have s1 := step_dSub hok (hp0.hy yi) hm
  rcases h1 : dSub yi.val cMid d0 with ⟨d1, n1⟩; rw [h1] at s1 heq; dsimp only at heq
  have s2 := step_dMul s1.1 (hi.ext s1.2.1) s1.2.2.2
  rcases h2 : dMul cInvR n1 d1 with ⟨d2, n2⟩; rw [h2] at s2 heq; dsimp only at heq
  have s3 := step_dMul s2.1 s2.2.2.2 s2.2.2.2
  rcases h3 : dMul n2 n2 d2 with ⟨d3, n3⟩; rw [h3] at s3 heq; dsimp only at heq
  have s4 := step_dMul s3.1 s3.2.2.2 (s2.2.2.2.ext s3.2.1)
  rcases h4 : dMul n3 n2 d3 with ⟨d4, n4⟩; rw [h4] at s4 heq; dsimp only at heq
  have s5 := step_dMul s4.1 (s3.2.2.2.ext s4.2.1) (s3.2.2.2.ext s4.2.1)
  rcases h5 : dMul n3 n3 d4 with ⟨d5, n5⟩; rw [h5] at s5 heq; dsimp only at heq
  cases heq
  exact ⟨s5.1, s1.2.1.trans (s2.2.1.trans (s3.2.1.trans (s4.2.1.trans s5.2.1))),
    s2.2.2.2.ext (s3.2.1.trans (s4.2.1.trans s5.2.1)),
    (s3.2.2.2.ext (s4.2.1.trans s5.2.1)).congr (fun _ => by ring),
    (s4.2.2.2.ext s5.2.1).congr (fun _ => by ring),
    s5.2.2.2.congr (fun _ => by ring)⟩

private theorem mkP3_spec {d0 dEnd : DagB} {p : Nat × Nat × Nat} (yi : Fin 6) (cLo : Nat) (cVal : ℝ)
    (hok : DagOK d0) (hp0 : PreludeEq d0) (hc : NodeEq d0 cLo (fun _ => cVal))
    (heq : (do let u ← dSub yi.val cLo; let u2 ← dMul u u; let u3 ← dMul u2 u; pure (u, u2, u3)) d0 = (dEnd, p)) :
    DagOK dEnd ∧ DagExt d0 dEnd ∧
    NodeEq dEnd p.1 (fun x => x yi - cVal) ∧
    NodeEq dEnd p.2.1 (fun x => (x yi - cVal) ^ 2) ∧
    NodeEq dEnd p.2.2 (fun x => (x yi - cVal) ^ 3) := by
  dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure] at heq
  have s1 := step_dSub hok (hp0.hy yi) hc
  rcases h1 : dSub yi.val cLo d0 with ⟨d1, n1⟩; rw [h1] at s1 heq; dsimp only at heq
  have s2 := step_dMul s1.1 s1.2.2.2 s1.2.2.2
  rcases h2 : dMul n1 n1 d1 with ⟨d2, n2⟩; rw [h2] at s2 heq; dsimp only at heq
  have s3 := step_dMul s2.1 s2.2.2.2 (s1.2.2.2.ext s2.2.1)
  rcases h3 : dMul n2 n1 d2 with ⟨d3, n3⟩; rw [h3] at s3 heq; dsimp only at heq
  cases heq
  exact ⟨s3.1, s1.2.1.trans (s2.2.1.trans s3.2.1),
    s1.2.2.2.ext (s2.2.1.trans s3.2.1),
    (s2.2.2.2.ext s3.2.1).congr (fun _ => by ring),
    s3.2.2.2.congr (fun _ => by ring)⟩

private theorem powSel_k {β : Type} {d : DagB} {p1 p2 p3 p4 : Nat} {u : (Fin 6 → ℝ) → ℝ}
    (h1 : NodeEq d p1 u) (h2 : NodeEq d p2 (fun x => u x ^ 2))
    (h3 : NodeEq d p3 (fun x => u x ^ 3)) (h4 : NodeEq d p4 (fun x => u x ^ 4))
    (e : Nat) (he : e ≤ 4) {tIdx : Nat} {ft : (Fin 6 → ℝ) → ℝ}
    (hd : DagOK d) (ht : NodeEq d tIdx ft) (htop : tIdx = d.len - 1)
    (cont : Nat → DagM β) (P : DagB → β → Prop)
    (hk : ∀ d' t', DagOK d' → DagExt d d' → t' = d'.len - 1 →
      NodeEq d' t' (fun x => ft x * u x ^ e) → P (cont t' d').1 (cont t' d').2) :
    P ((match powSel p1 p2 p3 p4 e with
      | some p => do let term ← dMul tIdx p; cont term
      | _ => cont tIdx) d).1
      ((match powSel p1 p2 p3 p4 e with
      | some p => do let term ← dMul tIdx p; cont term
      | _ => cont tIdx) d).2 := by
  dsimp only [Bind.bind, Monad.toBind]
  interval_cases e
  · have hps : powSel p1 p2 p3 p4 0 = none := rfl
    rw [hps]; dsimp only
    exact hk d tIdx hd (DagExt.refl d) htop (ht.congr fun x => by ring)
  · have hps : powSel p1 p2 p3 p4 1 = some p1 := rfl
    rw [hps]; dsimp only
    have s := step_dMul hd ht h1
    rcases hm : dMul tIdx p1 d with ⟨d', t'⟩; rw [hm] at s
    exact hk d' t' s.1 s.2.1 s.2.2.1 (s.2.2.2.congr fun x => by ring)
  · have hps : powSel p1 p2 p3 p4 2 = some p2 := rfl
    rw [hps]; dsimp only
    have s := step_dMul hd ht h2
    rcases hm : dMul tIdx p2 d with ⟨d', t'⟩; rw [hm] at s
    exact hk d' t' s.1 s.2.1 s.2.2.1 s.2.2.2
  · have hps : powSel p1 p2 p3 p4 3 = some p3 := rfl
    rw [hps]; dsimp only
    have s := step_dMul hd ht h3
    rcases hm : dMul tIdx p3 d with ⟨d', t'⟩; rw [hm] at s
    exact hk d' t' s.1 s.2.1 s.2.2.1 s.2.2.2
  · have hps : powSel p1 p2 p3 p4 4 = some p4 := rfl
    rw [hps]; dsimp only
    have s := step_dMul hd ht h4
    rcases hm : dMul tIdx p4 d with ⟨d', t'⟩; rw [hm] at s
    exact hk d' t' s.1 s.2.1 s.2.2.1 s.2.2.2

private theorem psel3_k {β : Type} {d : DagB} {p : Nat × Nat × Nat} {u : (Fin 6 → ℝ) → ℝ}
    (h1 : NodeEq d p.1 u) (h2 : NodeEq d p.2.1 (fun x => u x ^ 2)) (h3 : NodeEq d p.2.2 (fun x => u x ^ 3))
    (e : Nat) (he : e ≤ 3) {tIdx : Nat} {ft : (Fin 6 → ℝ) → ℝ}
    (hd : DagOK d) (ht : NodeEq d tIdx ft) (htop : tIdx = d.len - 1)
    (cont : Nat → DagM β) (P : DagB → β → Prop)
    (hk : ∀ d' t', DagOK d' → DagExt d d' → t' = d'.len - 1 →
      NodeEq d' t' (fun x => ft x * u x ^ e) → P (cont t' d').1 (cont t' d').2) :
    P ((match (match e with | 1 => some p.1 | 2 => some p.2.1 | 3 => some p.2.2 | _ => none) with
      | some v => do let term ← dMul tIdx v; cont term
      | _ => cont tIdx) d).1
      ((match (match e with | 1 => some p.1 | 2 => some p.2.1 | 3 => some p.2.2 | _ => none) with
      | some v => do let term ← dMul tIdx v; cont term
      | _ => cont tIdx) d).2 := by
  dsimp only [Bind.bind, Monad.toBind]
  interval_cases e
  · change P (cont tIdx d).1 (cont tIdx d).2
    exact hk d tIdx hd (DagExt.refl d) htop (ht.congr fun x => by ring)
  · change P (cont (dMul tIdx p.1 d).2 (dMul tIdx p.1 d).1).1 (cont (dMul tIdx p.1 d).2 (dMul tIdx p.1 d).1).2
    have s := step_dMul hd ht h1
    rcases hm : dMul tIdx p.1 d with ⟨d', t'⟩; rw [hm] at s
    exact hk d' t' s.1 s.2.1 s.2.2.1 (s.2.2.2.congr fun x => by ring)
  · change P (cont (dMul tIdx p.2.1 d).2 (dMul tIdx p.2.1 d).1).1 (cont (dMul tIdx p.2.1 d).2 (dMul tIdx p.2.1 d).1).2
    have s := step_dMul hd ht h2
    rcases hm : dMul tIdx p.2.1 d with ⟨d', t'⟩; rw [hm] at s
    exact hk d' t' s.1 s.2.1 s.2.2.1 s.2.2.2
  · change P (cont (dMul tIdx p.2.2 d).2 (dMul tIdx p.2.2 d).1).1 (cont (dMul tIdx p.2.2 d).2 (dMul tIdx p.2.2 d).1).2
    have s := step_dMul hd ht h3
    rcases hm : dMul tIdx p.2.2 d with ⟨d', t'⟩; rw [hm] at s
    exact hk d' t' s.1 s.2.1 s.2.2.1 s.2.2.2

theorem buildPoly3DM_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d)
    (mono3 : List Mono3Entry) (hdeg : ∀ e ∈ mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4) :
    let r := buildPoly3DM mono3 d
    DagNodeStep d r.1 r.2 (evalPoly3D mono3) := by
  unfold buildPoly3DM
  refine dag_step_to_nstep_bind (step_dRat hd (mkQR 113 50)) fun d1 cMid hd1 he1 hcMid => ?_
  have hMid1 : NodeEq d1 cMid (fun _ => (113 / 50 : ℝ)) :=
    hcMid.congr fun _ => qrToQ_mkQR 113 50 (by omega)
  refine dag_step_to_nstep_bind (step_dRat hd1 (mkQR 50 13)) fun d2 cInvR hd2 he2 hcInvR => ?_
  have hInv2 : NodeEq d2 cInvR (fun _ => (50 / 13 : ℝ)) :=
    hcInvR.congr fun _ => qrToQ_mkQR 50 13 (by omega)
  have hMid2 := hMid1.ext he2
  have hp2 := hp.ext (he1.trans he2)
  refine dag_bind_nstep fun d3 p0 h3 => ?_
  have sp0 := mkU4_spec 0 cMid cInvR hd2 hp2 hMid2 hInv2 h3
  refine ⟨sp0.2.1, ?_⟩
  have hp3 := hp2.ext sp0.2.1
  refine dag_bind_nstep fun d4 p1 h4 => ?_
  have sp1 := mkU4_spec 1 cMid cInvR sp0.1 hp3 (hMid2.ext sp0.2.1) (hInv2.ext sp0.2.1) h4
  refine ⟨sp1.2.1, ?_⟩
  have hp4 := hp3.ext sp1.2.1
  refine dag_bind_nstep fun d5 p2 h5 => ?_
  have sp2 := mkU4_spec 2 cMid cInvR sp1.1 hp4 (hMid2.ext (sp0.2.1.trans sp1.2.1)) (hInv2.ext (sp0.2.1.trans sp1.2.1)) h5
  refine ⟨sp2.2.1, ?_⟩
  have hp5 := hp4.ext sp2.2.1
  let uF (i : Fin 6) (x : Fin 6 → ℝ) : ℝ := (50 / 13 : ℝ) * (x i - 113 / 50)
  have hloop : ∀ (l : List Mono3Entry) (dC : DagB) (acc : Option Nat) (fAcc : (Fin 6 → ℝ) → ℝ),
      DagOK dC →
      (∀ idx, acc = some idx → NodeEq dC idx fAcc) →
      (acc = none → ∀ x, fAcc x = 0) →
      (∀ e ∈ l, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4) →
      NodeEq dC p0.1 (uF 0) → NodeEq dC p0.2.1 (fun x => uF 0 x ^ 2) → NodeEq dC p0.2.2.1 (fun x => uF 0 x ^ 3) → NodeEq dC p0.2.2.2 (fun x => uF 0 x ^ 4) →
      NodeEq dC p1.1 (uF 1) → NodeEq dC p1.2.1 (fun x => uF 1 x ^ 2) → NodeEq dC p1.2.2.1 (fun x => uF 1 x ^ 3) → NodeEq dC p1.2.2.2 (fun x => uF 1 x ^ 4) →
      NodeEq dC p2.1 (uF 2) → NodeEq dC p2.2.1 (fun x => uF 2 x ^ 2) → NodeEq dC p2.2.2.1 (fun x => uF 2 x ^ 3) → NodeEq dC p2.2.2.2 (fun x => uF 2 x ^ 4) →
      let r := (forIn (m := DagM) l acc fun ((a, b, c, cq) : Mono3Entry) acc => do
        if cq.n != 0 then
          let mut term ← dRat cq
          if let some pa := powSel p0.1 p0.2.1 p0.2.2.1 p0.2.2.2 a then term ← dMul term pa
          if let some pb := powSel p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 b then term ← dMul term pb
          if let some pc := powSel p2.1 p2.2.1 p2.2.2.1 p2.2.2.2 c then term ← dMul term pc
          match acc with
          | none => pure (ForInStep.yield (some term))
          | some prev => do let s ← dAdd prev term; pure (ForInStep.yield (some s))
        else pure (ForInStep.yield acc)) dC
      DagOK r.1 ∧ DagExt dC r.1 ∧
      (∀ idx, r.2 = some idx → NodeEq r.1 idx (fun x => fAcc x + evalPoly3D l x)) ∧
      (r.2 = none → ∀ x, fAcc x + evalPoly3D l x = 0) := by
    intro l
    induction l with
    | nil =>
      intro dC acc fAcc hok hsome hnone _ _ _ _ _ _ _ _ _ _ _ _ _
      exact ⟨hok, DagExt.refl dC, fun idx hi => (hsome idx hi).congr fun x => by simp [evalPoly3D],
        fun hn x => by simp [evalPoly3D, hnone hn x]⟩
    | cons e rest ih =>
      intro dC acc fAcc hok hsome hnone hdl a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
      rcases e with ⟨a, b, c, cq⟩
      have hde := hdl (a, b, c, cq) (by simp)
      have hrest : ∀ e' ∈ rest, e'.1 ≤ 4 ∧ e'.2.1 ≤ 4 ∧ e'.2.2.1 ≤ 4 :=
        fun e' he' => hdl e' (List.mem_cons_of_mem _ he')
      let fStep (x : Fin 6 → ℝ) : ℝ :=
        fAcc x + (qrToQ cq : ℝ) * ((50/13 : ℝ)*(x 0 - 113/50))^a * ((50/13 : ℝ)*(x 1 - 113/50))^b * ((50/13 : ℝ)*(x 2 - 113/50))^c
      refine forIn_cons_yield
        (P := fun d1 b1' => DagOK d1 ∧ DagExt dC d1 ∧ (∀ idx, b1' = some idx → NodeEq d1 idx fStep) ∧ (b1' = none → ∀ x, fStep x = 0))
        (Q := fun r1 r2 => DagOK r1 ∧ DagExt dC r1 ∧
          (∀ idx, r2 = some idx → NodeEq r1 idx (fun x => fAcc x + evalPoly3D ((a, b, c, cq) :: rest) x)) ∧
          (r2 = none → ∀ x, fAcc x + evalPoly3D ((a, b, c, cq) :: rest) x = 0))
        ?_ fun d1 b1' ⟨hok', hext', hs', hn'⟩ => ?_
      · by_cases hnz : (cq.n != 0) = true
        · simp only [hnz, ↓reduceIte]
          let Qstep (dR : DagB) (rR : ForInStep (Option Nat)) : Prop :=
            ∃ b1', rR = ForInStep.yield b1' ∧ DagOK dR ∧ DagExt dC dR ∧
              (∀ idx, b1' = some idx → NodeEq dR idx fStep) ∧ (b1' = none → ∀ x, fStep x = 0)
          refine bind_eval (P := Qstep) fun dA t0 hA => ?_
          have s0 := step_dRat hok cq; rw [hA] at s0
          refine powSel_k (a1.ext s0.2.1) (a2.ext s0.2.1) (a3.ext s0.2.1) (a4.ext s0.2.1) a hde.1 s0.1 s0.2.2.2 s0.2.2.1 _ Qstep
            fun dB t1 hdB heB ht1B hn1 => ?_
          have ea := s0.2.1.trans heB
          refine powSel_k (b1.ext ea) (b2.ext ea) (b3.ext ea) (b4.ext ea) b hde.2.1 hdB hn1 ht1B _ Qstep
            fun dE t2 hdE heE ht2E hn2 => ?_
          have eb := ea.trans heE
          refine powSel_k (c1.ext eb) (c2.ext eb) (c3.ext eb) (c4.ext eb) c hde.2.2 hdE hn2 ht2E _ Qstep
            fun dF t3 hdF heF ht3F hn3 => ?_
          have ec := eb.trans heF
          cases acc with
          | none =>
            exact ⟨some t3, rfl, hdF, ec, fun j hj => by cases hj; exact hn3.congr fun x => by dsimp only [fStep]; rw [hnone rfl x]; ring, fun h => by cases h⟩
          | some prev =>
            refine bind_eval (P := Qstep) fun dG sIdx hG => ?_
            have sadd := step_dAdd hdF ((hsome prev rfl).ext ec) hn3; rw [hG] at sadd
            exact ⟨some sIdx, rfl, sadd.1, ec.trans sadd.2.1, fun j hj => by cases hj; exact sadd.2.2.2, fun h => by cases h⟩
        · simp only [Bool.not_eq_true] at hnz
          have hq0 : (qrToQ cq : ℝ) = 0 := qr_zero_eq cq (by simpa using hnz)
          simp only [hnz, Bool.false_eq_true, ↓reduceIte]
          exact ⟨acc, rfl, hok, DagExt.refl _, fun j hj => (hsome j hj).congr fun x => by dsimp only [fStep]; rw [hq0]; ring,
            fun hn x => by dsimp only [fStep]; rw [hnone hn x, hq0]; ring⟩
      · have hfin := ih d1 b1' fStep hok' hs' hn' hrest
          (a1.ext hext') (a2.ext hext') (a3.ext hext') (a4.ext hext')
          (b1.ext hext') (b2.ext hext') (b3.ext hext') (b4.ext hext')
          (c1.ext hext') (c2.ext hext') (c3.ext hext') (c4.ext hext')
        refine ⟨hfin.1, hext'.trans hfin.2.1, fun idx hi => (hfin.2.2.1 idx hi).congr fun x => ?_, fun hn x => ?_⟩
        · dsimp only [fStep]; unfold evalPoly3D; simp only [List.map_cons, List.sum_cons]; ring
        · have := hfin.2.2.2 hn x; dsimp only [fStep] at this; unfold evalPoly3D at this ⊢; simp only [List.map_cons, List.sum_cons]; linarith
  refine dag_bind_nstep fun d6 res h6 => ?_
  have hl := rw_pair (P := fun r => DagOK r.1 ∧ DagExt d5 r.1 ∧
      (∀ idx, r.2 = some idx → NodeEq r.1 idx (fun x => 0 + evalPoly3D mono3 x)) ∧
      (r.2 = none → ∀ x, 0 + evalPoly3D mono3 x = 0))
    (hloop mono3 d5 none (fun _ => 0) sp2.1 (fun _ h => by cases h) (fun _ _ => rfl) hdeg
      (sp0.2.2.1.ext (sp1.2.1.trans sp2.2.1)) (sp0.2.2.2.1.ext (sp1.2.1.trans sp2.2.1))
      (sp0.2.2.2.2.1.ext (sp1.2.1.trans sp2.2.1)) (sp0.2.2.2.2.2.ext (sp1.2.1.trans sp2.2.1))
      (sp1.2.2.1.ext sp2.2.1) (sp1.2.2.2.1.ext sp2.2.1) (sp1.2.2.2.2.1.ext sp2.2.1) (sp1.2.2.2.2.2.ext sp2.2.1)
      sp2.2.2.1 sp2.2.2.2.1 sp2.2.2.2.2.1 sp2.2.2.2.2.2) h6
  refine ⟨hl.2.1, ?_⟩
  cases res with
  | none =>
    refine ⟨hl.1, DagExt.refl _, (hp5.hc0.ext hl.2.1).congr fun x => ?_⟩
    have := hl.2.2.2 rfl x; linarith
  | some idx =>
    exact ⟨hl.1, DagExt.refl _, (hl.2.2.1 idx rfl).congr fun x => by ring⟩

theorem buildQ5M_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d)
    (q5 : List Q5Entry) (i1 i2 i3 i5 i6 : Fin 6)
    (hdeg : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3)
    (hnz_any : ∃ e ∈ q5, e.2.2.2.2.2.n ≠ 0) :
    let r := buildQ5M q5 i1.val i2.val i3.val i5.val i6.val d
    DagStep d r.1 r.2 (fun x => evalQ5 q5 (x i1) (x i2) (x i3) (x i5) (x i6)) := by
  unfold buildQ5M
  refine dag_step_bind (step_dRat hd (mkQR 301 100)) fun d1 c301 hd1 he1 hc301 => ?_
  have h301 : NodeEq d1 c301 (fun _ => (301 / 100 : ℝ)) :=
    hc301.congr fun _ => qrToQ_mkQR 301 100 (by omega)
  have hp1 := hp.ext he1
  refine dag_bind_step fun d2 p0 h2 => ?_
  have sp0 := mkP3_spec i1 idxC2 2 hd1 hp1 hp1.hc2 h2; refine ⟨sp0.2.1, ?_⟩
  have hp2 := hp1.ext sp0.2.1
  refine dag_bind_step fun d3 p1 h3 => ?_
  have sp1 := mkP3_spec i2 idxC2 2 sp0.1 hp2 hp2.hc2 h3; refine ⟨sp1.2.1, ?_⟩
  have e01 := sp0.2.1.trans sp1.2.1; have hp3 := hp1.ext e01
  refine dag_bind_step fun d4 p2 h4 => ?_
  have sp2 := mkP3_spec i3 idxC2 2 sp1.1 hp3 hp3.hc2 h4; refine ⟨sp2.2.1, ?_⟩
  have e02 := e01.trans sp2.2.1; have hp4 := hp1.ext e02
  refine dag_bind_step fun d5 p3 h5 => ?_
  have sp3 := mkP3_spec i5 c301 (301 / 100) sp2.1 hp4 (h301.ext e02) h5; refine ⟨sp3.2.1, ?_⟩
  have e03 := e02.trans sp3.2.1; have hp5 := hp1.ext e03
  refine dag_bind_step fun d6 p4 h6 => ?_
  have sp4 := mkP3_spec i6 c301 (301 / 100) sp3.1 hp5 (h301.ext e03) h6; refine ⟨sp4.2.1, ?_⟩
  have hloop : ∀ (l : List Q5Entry) (dC : DagB) (acc : Option Nat) (fAcc : (Fin 6 → ℝ) → ℝ),
      DagOK dC →
      (∀ idx, acc = some idx → idx = dC.len - 1 ∧ NodeEq dC idx fAcc) →
      (acc = none → ∀ x, fAcc x = 0) →
      (∀ e ∈ l, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) →
      (acc.isSome ∨ ∃ e ∈ l, e.2.2.2.2.2.n ≠ 0) →
      NodeEq dC p0.1 (fun x => x i1 - 2) → NodeEq dC p0.2.1 (fun x => (x i1 - 2) ^ 2) → NodeEq dC p0.2.2 (fun x => (x i1 - 2) ^ 3) →
      NodeEq dC p1.1 (fun x => x i2 - 2) → NodeEq dC p1.2.1 (fun x => (x i2 - 2) ^ 2) → NodeEq dC p1.2.2 (fun x => (x i2 - 2) ^ 3) →
      NodeEq dC p2.1 (fun x => x i3 - 2) → NodeEq dC p2.2.1 (fun x => (x i3 - 2) ^ 2) → NodeEq dC p2.2.2 (fun x => (x i3 - 2) ^ 3) →
      NodeEq dC p3.1 (fun x => x i5 - 301 / 100) → NodeEq dC p3.2.1 (fun x => (x i5 - 301 / 100) ^ 2) → NodeEq dC p3.2.2 (fun x => (x i5 - 301 / 100) ^ 3) →
      NodeEq dC p4.1 (fun x => x i6 - 301 / 100) → NodeEq dC p4.2.1 (fun x => (x i6 - 301 / 100) ^ 2) → NodeEq dC p4.2.2 (fun x => (x i6 - 301 / 100) ^ 3) →
      let psel (p : Nat × Nat × Nat) : Nat → Option Nat := fun | 1 => some p.1 | 2 => some p.2.1 | 3 => some p.2.2 | _ => none
      let r := (forIn (m := DagM) l acc fun ((e1, e2, e3, e5, e6, cf) : Q5Entry) acc => do
        if cf.n != 0 then
          let mut term ← dRat cf
          if let some v := psel p0 e1 then term ← dMul term v
          if let some v := psel p1 e2 then term ← dMul term v
          if let some v := psel p2 e3 then term ← dMul term v
          if let some v := psel p3 e5 then term ← dMul term v
          if let some v := psel p4 e6 then term ← dMul term v
          match acc with
          | none => pure (ForInStep.yield (some term))
          | some prev => do let s ← dAdd prev term; pure (ForInStep.yield (some s))
        else pure (ForInStep.yield acc)) dC
      ∃ idx, r.2 = some idx ∧ DagStep dC r.1 idx (fun x => fAcc x + evalQ5 l (x i1) (x i2) (x i3) (x i5) (x i6)) := by
    intro l
    induction l with
    | nil =>
      intro dC acc fAcc hok hsome _ _ hnon _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rcases hnon with ha | ⟨_, hm, _⟩
      · cases acc with
        | none => simp at ha
        | some idx =>
          obtain ⟨htop, hne⟩ := hsome idx rfl
          exact ⟨idx, rfl, hok, DagExt.refl dC, htop, hne.congr fun x => by simp [evalQ5]⟩
      · simp at hm
    | cons e rest ih =>
      intro dC acc fAcc hok hsome hnone hdl hnon a1 a2 a3 b1 b2 b3 c1 c2 c3 d1' d2' d3' f1 f2 f3
      rcases e with ⟨e1, e2, e3, e5, e6, cf⟩
      have hde := hdl (e1, e2, e3, e5, e6, cf) (by simp)
      have hrest : ∀ e' ∈ rest, e'.1 ≤ 3 ∧ e'.2.1 ≤ 3 ∧ e'.2.2.1 ≤ 3 ∧ e'.2.2.2.1 ≤ 3 ∧ e'.2.2.2.2.1 ≤ 3 :=
        fun e' he' => hdl e' (List.mem_cons_of_mem _ he')
      let fStep (x : Fin 6 → ℝ) : ℝ :=
        fAcc x + (qrToQ cf : ℝ) * (x i1 - 2)^e1 * (x i2 - 2)^e2 * (x i3 - 2)^e3 * (x i5 - 301/100)^e5 * (x i6 - 301/100)^e6
      refine forIn_cons_yield
        (P := fun d1 b1' => DagOK d1 ∧ DagExt dC d1 ∧
          (∀ idx, b1' = some idx → idx = d1.len - 1 ∧ NodeEq d1 idx fStep) ∧
          (b1' = none → ∀ x, fStep x = 0) ∧
          (b1'.isSome ∨ ∃ e' ∈ rest, e'.2.2.2.2.2.n ≠ 0))
        (Q := fun r1 r2 => ∃ idx, r2 = some idx ∧
          DagStep dC r1 idx (fun x => fAcc x + evalQ5 ((e1, e2, e3, e5, e6, cf) :: rest) (x i1) (x i2) (x i3) (x i5) (x i6)))
        ?_ fun d1 b1' ⟨hok', hext', hs', hn', hnon'⟩ => ?_
      · by_cases hnz : (cf.n != 0) = true
        · simp only [hnz, ↓reduceIte]
          let Qstep (dR : DagB) (rR : ForInStep (Option Nat)) : Prop :=
            ∃ b1', rR = ForInStep.yield b1' ∧ DagOK dR ∧ DagExt dC dR ∧
              (∀ idx, b1' = some idx → idx = dR.len - 1 ∧ NodeEq dR idx fStep) ∧
              (b1' = none → ∀ x, fStep x = 0) ∧
              (b1'.isSome ∨ ∃ e' ∈ rest, e'.2.2.2.2.2.n ≠ 0)
          refine bind_eval (P := Qstep) fun dA t0 hA => ?_
          have s0 := step_dRat hok cf; rw [hA] at s0
          refine psel3_k (a1.ext s0.2.1) (a2.ext s0.2.1) (a3.ext s0.2.1) e1 hde.1 s0.1 s0.2.2.2 s0.2.2.1 _ Qstep
            fun dB t1 hdB heB ht1B hn1 => ?_
          have ea := s0.2.1.trans heB
          refine psel3_k (b1.ext ea) (b2.ext ea) (b3.ext ea) e2 hde.2.1 hdB hn1 ht1B _ Qstep
            fun dE t2 hdE heE ht2E hn2 => ?_
          have eb := ea.trans heE
          refine psel3_k (c1.ext eb) (c2.ext eb) (c3.ext eb) e3 hde.2.2.1 hdE hn2 ht2E _ Qstep
            fun dF t3 hdF heF ht3F hn3 => ?_
          have ec := eb.trans heF
          refine psel3_k (d1'.ext ec) (d2'.ext ec) (d3'.ext ec) e5 hde.2.2.2.1 hdF hn3 ht3F _ Qstep
            fun dG t4 hdG heG ht4G hn4 => ?_
          have ed := ec.trans heG
          refine psel3_k (f1.ext ed) (f2.ext ed) (f3.ext ed) e6 hde.2.2.2.2 hdG hn4 ht4G _ Qstep
            fun dH t5 hdH heH ht5H hn5 => ?_
          have ef := ed.trans heH
          cases acc with
          | none =>
            exact ⟨some t5, rfl, hdH, ef, (fun j hj => by cases hj; exact ⟨ht5H, hn5.congr fun x => by dsimp only [fStep]; rw [hnone rfl x]; ring⟩),
              (fun h => by cases h), Or.inl rfl⟩
          | some prev =>
            refine bind_eval (P := Qstep) fun dI sIdx hI => ?_
            have sadd := step_dAdd hdH ((hsome prev rfl).2.ext ef) hn5; rw [hI] at sadd
            exact ⟨some sIdx, rfl, sadd.1, ef.trans sadd.2.1, (fun j hj => by cases hj; exact ⟨sadd.2.2.1, sadd.2.2.2⟩),
              (fun h => by cases h), Or.inl rfl⟩
        · simp only [Bool.not_eq_true] at hnz
          have hq0 : cf.n = 0 := by simpa using hnz
          have hqr0 : (qrToQ cf : ℝ) = 0 := qr_zero_eq cf hq0
          simp only [hnz, Bool.false_eq_true, ↓reduceIte]
          have hnon'' : acc.isSome ∨ ∃ e' ∈ rest, e'.2.2.2.2.2.n ≠ 0 := by
            rcases hnon with h | ⟨e', he', hne'⟩
            · exact Or.inl h
            · simp only [List.mem_cons] at he'
              rcases he' with rfl | hr
              · exact absurd hq0 hne'
              · exact Or.inr ⟨e', hr, hne'⟩
          exact ⟨acc, rfl, hok, DagExt.refl _, fun j hj => ⟨(hsome j hj).1, (hsome j hj).2.congr fun x => by dsimp only [fStep]; rw [hqr0]; ring⟩,
            fun hn x => by dsimp only [fStep]; rw [hnone hn x, hqr0]; ring, hnon''⟩
      · obtain ⟨idx, hidx, hst⟩ := ih d1 b1' fStep hok' hs' hn' hrest hnon'
          (a1.ext hext') (a2.ext hext') (a3.ext hext')
          (b1.ext hext') (b2.ext hext') (b3.ext hext')
          (c1.ext hext') (c2.ext hext') (c3.ext hext')
          (d1'.ext hext') (d2'.ext hext') (d3'.ext hext')
          (f1.ext hext') (f2.ext hext') (f3.ext hext')
        exact ⟨idx, hidx, hst.1, hext'.trans hst.2.1, hst.2.2.1,
          hst.2.2.2.congr fun x => by dsimp only [fStep]; unfold evalQ5; simp only [List.map_cons, List.sum_cons]; ring⟩
  refine dag_bind_step fun d7 res h7 => ?_
  obtain ⟨idx, hidx, hst⟩ := rw_pair (P := fun r => ∃ idx, r.2 = some idx ∧
      DagStep d6 r.1 idx (fun x => 0 + evalQ5 q5 (x i1) (x i2) (x i3) (x i5) (x i6)))
    (hloop q5 d6 none (fun _ => 0) sp4.1 (fun _ h => by cases h) (fun _ _ => rfl) hdeg (Or.inr hnz_any)
      (sp0.2.2.1.ext (sp1.2.1.trans (sp2.2.1.trans (sp3.2.1.trans sp4.2.1))))
      (sp0.2.2.2.1.ext (sp1.2.1.trans (sp2.2.1.trans (sp3.2.1.trans sp4.2.1))))
      (sp0.2.2.2.2.ext (sp1.2.1.trans (sp2.2.1.trans (sp3.2.1.trans sp4.2.1))))
      (sp1.2.2.1.ext (sp2.2.1.trans (sp3.2.1.trans sp4.2.1)))
      (sp1.2.2.2.1.ext (sp2.2.1.trans (sp3.2.1.trans sp4.2.1)))
      (sp1.2.2.2.2.ext (sp2.2.1.trans (sp3.2.1.trans sp4.2.1)))
      (sp2.2.2.1.ext (sp3.2.1.trans sp4.2.1))
      (sp2.2.2.2.1.ext (sp3.2.1.trans sp4.2.1))
      (sp2.2.2.2.2.ext (sp3.2.1.trans sp4.2.1))
      (sp3.2.2.1.ext sp4.2.1) (sp3.2.2.2.1.ext sp4.2.1) (sp3.2.2.2.2.ext sp4.2.1)
      sp4.2.2.1 sp4.2.2.2.1 sp4.2.2.2.2) h7
  subst hidx
  exact ⟨hst.2.1, hst.1, DagExt.refl _, hst.2.2.1, hst.2.2.2.congr fun x => by ring⟩

theorem buildIntQ5StepM_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d)
    (q5 : List Q5Entry) (i1 i2 i3 i5Hi : Fin 6) (i6Fix : Option (Fin 6))
    (hdeg : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) :
    let r := buildIntQ5StepM q5 i1.val i2.val i3.val i5Hi.val (i6Fix.map Fin.val) d
    DagNodeStep d r.1 r.2 (fun x =>
      evalIntQ5 q5 (x i1) (x i2) (x i3) (x i5Hi) (match i6Fix with | none => 301 / 100 | some j => x j)) := by
  unfold buildIntQ5StepM
  refine dag_step_to_nstep_bind (step_dRat hd (mkQR 301 100)) fun d1 c301 hd1 he1 hc301 => ?_
  have h301 : NodeEq d1 c301 (fun _ => (301 / 100 : ℝ)) :=
    hc301.congr fun _ => qrToQ_mkQR 301 100 (by omega)
  have hp1 := hp.ext he1
  refine dag_bind_nstep fun d2 p0 h2 => ?_
  have sp0 := mkP3_spec i1 idxC2 2 hd1 hp1 hp1.hc2 h2; refine ⟨sp0.2.1, ?_⟩
  have hp2 := hp1.ext sp0.2.1
  refine dag_bind_nstep fun d3 p1 h3 => ?_
  have sp1 := mkP3_spec i2 idxC2 2 sp0.1 hp2 hp2.hc2 h3; refine ⟨sp1.2.1, ?_⟩
  have e01 := sp0.2.1.trans sp1.2.1; have hp3 := hp1.ext e01
  refine dag_bind_nstep fun d4 p2 h4 => ?_
  have sp2 := mkP3_spec i3 idxC2 2 sp1.1 hp3 hp3.hc2 h4; refine ⟨sp2.2.1, ?_⟩
  have e02 := e01.trans sp2.2.1
  refine dag_step_to_nstep_bind (step_dSub sp2.1 ((hp1.hy i5Hi).ext e02) (h301.ext e02)) fun d5 tNode hd5 he5 htNode => ?_
  have eT := e02.trans he5
  let y6Val (x : Fin 6 → ℝ) : ℝ := match i6Fix with | none => 301 / 100 | some j => x j
  have hmain : ∀ (d6 : DagB) (p4Opt : Option (Nat × Nat × Nat)),
      DagOK d6 → DagExt d5 d6 →
      (∀ p, p4Opt = some p → NodeEq d6 p.1 (fun x => y6Val x - 301 / 100) ∧
        NodeEq d6 p.2.1 (fun x => (y6Val x - 301 / 100) ^ 2) ∧
        NodeEq d6 p.2.2 (fun x => (y6Val x - 301 / 100) ^ 3)) →
      (p4Opt = none → i6Fix = none) →
      let psel (p : Nat × Nat × Nat) : Nat → Option Nat := fun | 1 => some p.1 | 2 => some p.2.1 | 3 => some p.2.2 | _ => none
      let r := ((do
        let mut acc : Option Nat := none
        for e5 in [3, 2, 1, 0] do
          let mut bucket : Option Nat := none
          for (e1, e2, e3, me5, e6, cf) in q5 do
            if cf.n != 0 && me5 == e5 && ((i6Fix.map Fin.val).isSome || e6 == 0) then
              let cfDiv : OxI.QR := ⟨cf.n, (cf.d + 1) * (e5 + 1) - 1⟩
              let mut term ← dRat cfDiv
              if let some v := psel p0 e1 then term ← dMul term v
              if let some v := psel p1 e2 then term ← dMul term v
              if let some v := psel p2 e3 then term ← dMul term v
              if let some p4 := p4Opt then
                if let some v := psel p4 e6 then term ← dMul term v
              bucket ← match bucket with
                | none => pure (some term)
                | some prev => do let s ← dAdd prev term; pure (some s)
          acc ← match acc, bucket with
            | none, b => pure b
            | some a, none => do let s ← dMul a tNode; pure (some s)
            | some a, some b => do let atN ← dMul a tNode; let s ← dAdd b atN; pure (some s)
        match acc with
        | some a => dMul tNode a
        | none => pure idxC0) : DagM Nat) d6
      DagNodeStep d6 r.1 r.2 (fun x => evalIntQ5 q5 (x i1) (x i2) (x i3) (x i5Hi) (y6Val x)) := by
    intro d6 p4Opt hd6 he6 hp4_6 hp4_none
    let bucketVal (k : Nat) (x : Fin 6 → ℝ) : ℝ :=
      (q5.map fun (e1, e2, e3, me5, e6, cf) =>
        if me5 = k then
          ((qrToQ cf : ℝ) / ((k : ℝ) + 1)) * (x i1 - 2) ^ e1 * (x i2 - 2) ^ e2 * (x i3 - 2) ^ e3 *
            (y6Val x - 301 / 100) ^ e6
        else 0).sum
    have hinner : ∀ (k : Nat) (l : List Q5Entry) (dB : DagB) (bkt : Option Nat) (fB : (Fin 6 → ℝ) → ℝ),
        DagOK dB →
        (∀ idx, bkt = some idx → NodeEq dB idx fB) →
        (bkt = none → ∀ x, fB x = 0) →
        (∀ e ∈ l, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) →
        NodeEq dB p0.1 (fun x => x i1 - 2) → NodeEq dB p0.2.1 (fun x => (x i1 - 2) ^ 2) → NodeEq dB p0.2.2 (fun x => (x i1 - 2) ^ 3) →
        NodeEq dB p1.1 (fun x => x i2 - 2) → NodeEq dB p1.2.1 (fun x => (x i2 - 2) ^ 2) → NodeEq dB p1.2.2 (fun x => (x i2 - 2) ^ 3) →
        NodeEq dB p2.1 (fun x => x i3 - 2) → NodeEq dB p2.2.1 (fun x => (x i3 - 2) ^ 2) → NodeEq dB p2.2.2 (fun x => (x i3 - 2) ^ 3) →
        (∀ p, p4Opt = some p → NodeEq dB p.1 (fun x => y6Val x - 301/100) ∧
          NodeEq dB p.2.1 (fun x => (y6Val x - 301/100)^2) ∧ NodeEq dB p.2.2 (fun x => (y6Val x - 301/100)^3)) →
        let psel (p : Nat × Nat × Nat) : Nat → Option Nat := fun | 1 => some p.1 | 2 => some p.2.1 | 3 => some p.2.2 | _ => none
        let r := (forIn (m := DagM) l bkt fun ((e1, e2, e3, me5, e6, cf) : Q5Entry) bucket => do
          if cf.n != 0 && me5 == k && ((i6Fix.map Fin.val).isSome || e6 == 0) then
            let cfDiv : OxI.QR := ⟨cf.n, (cf.d + 1) * (k + 1) - 1⟩
            let mut term ← dRat cfDiv
            if let some v := psel p0 e1 then term ← dMul term v
            if let some v := psel p1 e2 then term ← dMul term v
            if let some v := psel p2 e3 then term ← dMul term v
            if let some p4 := p4Opt then
              if let some v := psel p4 e6 then term ← dMul term v
            match bucket with
            | none => pure (ForInStep.yield (some term))
            | some prev => do let s ← dAdd prev term; pure (ForInStep.yield (some s))
          else pure (ForInStep.yield bucket)) dB
        DagOK r.1 ∧ DagExt dB r.1 ∧
        (∀ idx, r.2 = some idx → NodeEq r.1 idx (fun x => fB x + (l.map fun (e1, e2, e3, me5, e6, cf) =>
          if me5 = k then ((qrToQ cf : ℝ) / ((k : ℝ) + 1)) * (x i1 - 2)^e1 * (x i2 - 2)^e2 * (x i3 - 2)^e3 * (y6Val x - 301/100)^e6 else 0).sum)) ∧
        (r.2 = none → ∀ x, fB x + (l.map fun (e1, e2, e3, me5, e6, cf) =>
          if me5 = k then ((qrToQ cf : ℝ) / ((k : ℝ) + 1)) * (x i1 - 2)^e1 * (x i2 - 2)^e2 * (x i3 - 2)^e3 * (y6Val x - 301/100)^e6 else 0).sum = 0) := by
      intro k l
      induction l with
      | nil =>
        intro dB bkt fB hokB hsB hnB _ _ _ _ _ _ _ _ _ _ _
        exact ⟨hokB, DagExt.refl _, fun idx hi => (hsB idx hi).congr fun x => by simp, fun hn x => by simp [hnB hn x]⟩
      | cons e rest ih =>
        intro dB bkt fB hokB hsB hnB hdl a1' a2' a3' b1' b2' b3' c1' c2' c3' hp4'
        rcases e with ⟨e1, e2, e3, me5, e6, cf⟩
        have hde := hdl (e1, e2, e3, me5, e6, cf) (by simp)
        have hrest : ∀ e' ∈ rest, e'.1 ≤ 3 ∧ e'.2.1 ≤ 3 ∧ e'.2.2.1 ≤ 3 ∧ e'.2.2.2.1 ≤ 3 ∧ e'.2.2.2.2.1 ≤ 3 :=
          fun e' he' => hdl e' (List.mem_cons_of_mem _ he')
        let fStep (x : Fin 6 → ℝ) : ℝ :=
          fB x + (if me5 = k then ((qrToQ cf : ℝ) / ((k : ℝ) + 1)) * (x i1 - 2)^e1 * (x i2 - 2)^e2 * (x i3 - 2)^e3 * (y6Val x - 301/100)^e6 else 0)
        refine forIn_cons_yield
          (P := fun d1 b1' => DagOK d1 ∧ DagExt dB d1 ∧ (∀ idx, b1' = some idx → NodeEq d1 idx fStep) ∧ (b1' = none → ∀ x, fStep x = 0))
          (Q := fun r1 r2 => DagOK r1 ∧ DagExt dB r1 ∧
            (∀ idx, r2 = some idx → NodeEq r1 idx (fun x => fB x + (((e1, e2, e3, me5, e6, cf) :: rest).map fun (e1, e2, e3, me5, e6, cf) =>
              if me5 = k then ((qrToQ cf : ℝ) / ((k : ℝ) + 1)) * (x i1 - 2)^e1 * (x i2 - 2)^e2 * (x i3 - 2)^e3 * (y6Val x - 301/100)^e6 else 0).sum)) ∧
            (r2 = none → ∀ x, fB x + (((e1, e2, e3, me5, e6, cf) :: rest).map fun (e1, e2, e3, me5, e6, cf) =>
              if me5 = k then ((qrToQ cf : ℝ) / ((k : ℝ) + 1)) * (x i1 - 2)^e1 * (x i2 - 2)^e2 * (x i3 - 2)^e3 * (y6Val x - 301/100)^e6 else 0).sum = 0))
          ?_ fun d1 bkt1 ⟨hok', hext', hs', hn'⟩ => ?_
        · by_cases hcond : (cf.n != 0 && me5 == k && ((i6Fix.map Fin.val).isSome || e6 == 0)) = true
          · simp only [hcond, ↓reduceIte]
            have hme : me5 = k := by simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.2
            let Qstep (dR : DagB) (rR : ForInStep (Option Nat)) : Prop :=
              ∃ b1', rR = ForInStep.yield b1' ∧ DagOK dR ∧ DagExt dB dR ∧
                (∀ idx, b1' = some idx → NodeEq dR idx fStep) ∧ (b1' = none → ∀ x, fStep x = 0)
            refine bind_eval (P := Qstep) fun dA t0 hA => ?_
            have s0 := step_dRat hokB ⟨cf.n, (cf.d + 1) * (k + 1) - 1⟩; rw [hA] at s0
            refine psel3_k (a1'.ext s0.2.1) (a2'.ext s0.2.1) (a3'.ext s0.2.1) e1 hde.1 s0.1 s0.2.2.2 s0.2.2.1 _ Qstep
              fun dE t1 hdE heE ht1E hn1 => ?_
            have ea := s0.2.1.trans heE
            refine psel3_k (b1'.ext ea) (b2'.ext ea) (b3'.ext ea) e2 hde.2.1 hdE hn1 ht1E _ Qstep
              fun dF t2 hdF heF ht2F hn2 => ?_
            have eb := ea.trans heF
            refine psel3_k (c1'.ext eb) (c2'.ext eb) (c3'.ext eb) e3 hde.2.2.1 hdF hn2 ht2F _ Qstep
              fun dG t3 hdG heG ht3G hn3 => ?_
            have ec := eb.trans heG
            have hfin4 : ∀ (dH : DagB) (t4 : Nat), DagOK dH → DagExt dB dH →
                NodeEq dH t4 (fun x => ((qrToQ cf : ℝ) / ((k : ℝ) + 1)) * (x i1 - 2)^e1 * (x i2 - 2)^e2 * (x i3 - 2)^e3 * (y6Val x - 301/100)^e6) →
                Qstep (((match (generalizing := false) bkt with
                  | none => pure (ForInStep.yield (some t4))
                  | some prev => do let s ← dAdd prev t4; pure (ForInStep.yield (some s))) : DagM (ForInStep (Option Nat))) dH).1
                  (((match (generalizing := false) bkt with
                  | none => pure (ForInStep.yield (some t4))
                  | some prev => do let s ← dAdd prev t4; pure (ForInStep.yield (some s))) : DagM (ForInStep (Option Nat))) dH).2 := by
              intro dH t4 hdH heH hn4
              cases bkt with
              | none =>
                exact ⟨some t4, rfl, hdH, heH,
                  (fun j hj => by cases hj; exact hn4.congr fun x => by dsimp only [fStep]; rw [hnB rfl x, if_pos hme]; ring),
                  (fun h => by cases h)⟩
              | some prev =>
                refine bind_eval (P := Qstep) fun dI sIdx hI => ?_
                have sadd := step_dAdd hdH ((hsB prev rfl).ext heH) hn4; rw [hI] at sadd
                exact ⟨some sIdx, rfl, sadd.1, heH.trans sadd.2.1,
                  (fun j hj => by cases hj; exact sadd.2.2.2.congr fun x => by dsimp only [fStep]; rw [if_pos hme]),
                  (fun h => by cases h)⟩
            cases h4 : p4Opt with
            | none =>
              have hi6 : i6Fix = none := hp4_none h4
              have he6 : e6 = 0 := by simp [hi6] at hcond; exact hcond.2
              exact hfin4 dG t3 hdG ec (hn3.congr fun x => by rw [qr_div_nat_toQ, he6]; ring)
            | some p4 =>
              obtain ⟨p4a, p4b, p4c⟩ := hp4' p4 h4
              refine psel3_k (p4a.ext ec) (p4b.ext ec) (p4c.ext ec) e6 hde.2.2.2.2 hdG hn3 ht3G _ Qstep
                fun dH t4 hdH heH _ hn4 =>
                  hfin4 dH t4 hdH (ec.trans heH) (hn4.congr fun x => by rw [qr_div_nat_toQ])
          · simp only [Bool.not_eq_true] at hcond
            simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            have hterm0 : ∀ x, (if me5 = k then ((qrToQ cf : ℝ) / ((k : ℝ) + 1)) * (x i1 - 2)^e1 * (x i2 - 2)^e2 * (x i3 - 2)^e3 * (y6Val x - 301/100)^e6 else 0) = 0 := by
              intro x
              by_cases hme : me5 = k
              · simp only [hme, ↓reduceIte]
                by_cases hcf : cf.n = 0
                · rw [qr_zero_eq cf hcf]; ring
                · have hcf_b : (cf.n != 0) = true := by simp [hcf]
                  have hme_b : (me5 == k) = true := by simp [hme]
                  simp [hcf_b, hme_b] at hcond
                  have hi6 : i6Fix = none := by cases i6Fix <;> simp at hcond ⊢
                  have he6 : e6 ≠ 0 := hcond.2
                  have hy6 : y6Val x - 301 / 100 = 0 := by simp [y6Val, hi6]
                  rw [hy6, zero_pow he6]; ring
              · simp [hme]
            exact ⟨bkt, rfl, hokB, DagExt.refl _,
              fun j hj => (hsB j hj).congr fun x => by dsimp only [fStep]; rw [hterm0 x]; ring,
              fun hn x => by dsimp only [fStep]; rw [hnB hn x, hterm0 x]; ring⟩
        · have hfin := ih d1 bkt1 fStep hok' hs' hn' hrest
            (a1'.ext hext') (a2'.ext hext') (a3'.ext hext')
            (b1'.ext hext') (b2'.ext hext') (b3'.ext hext')
            (c1'.ext hext') (c2'.ext hext') (c3'.ext hext')
            (fun p hp' => let ⟨x1, x2, x3⟩ := hp4' p hp'; ⟨x1.ext hext', x2.ext hext', x3.ext hext'⟩)
          refine ⟨hfin.1, hext'.trans hfin.2.1, fun idx hi => (hfin.2.2.1 idx hi).congr fun x => ?_, fun hn x => ?_⟩
          · dsimp only [fStep]; simp only [List.map_cons, List.sum_cons]; ring
          · have := hfin.2.2.2 hn x; dsimp only [fStep] at this; simp only [List.map_cons, List.sum_cons]; linarith
    have hhorner_list : ∀ (ks : List Nat) (dC : DagB) (acc : Option Nat) (fAcc : (Fin 6 → ℝ) → ℝ),
        DagOK dC →
        (∀ idx, acc = some idx → NodeEq dC idx fAcc) →
        (acc = none → ∀ x, fAcc x = 0) →
        NodeEq dC tNode (fun x => x i5Hi - 301 / 100) →
        NodeEq dC p0.1 (fun x => x i1 - 2) → NodeEq dC p0.2.1 (fun x => (x i1 - 2) ^ 2) → NodeEq dC p0.2.2 (fun x => (x i1 - 2) ^ 3) →
        NodeEq dC p1.1 (fun x => x i2 - 2) → NodeEq dC p1.2.1 (fun x => (x i2 - 2) ^ 2) → NodeEq dC p1.2.2 (fun x => (x i2 - 2) ^ 3) →
        NodeEq dC p2.1 (fun x => x i3 - 2) → NodeEq dC p2.2.1 (fun x => (x i3 - 2) ^ 2) → NodeEq dC p2.2.2 (fun x => (x i3 - 2) ^ 3) →
        (∀ p, p4Opt = some p → NodeEq dC p.1 (fun x => y6Val x - 301/100) ∧
          NodeEq dC p.2.1 (fun x => (y6Val x - 301/100)^2) ∧ NodeEq dC p.2.2 (fun x => (y6Val x - 301/100)^3)) →
        let psel (p : Nat × Nat × Nat) : Nat → Option Nat := fun | 1 => some p.1 | 2 => some p.2.1 | 3 => some p.2.2 | _ => none
        let r := (forIn (m := DagM) ks acc fun (e5 : Nat) acc => do
          let mut bucket : Option Nat := none
          for (e1, e2, e3, me5, e6, cf) in q5 do
            if cf.n != 0 && me5 == e5 && ((i6Fix.map Fin.val).isSome || e6 == 0) then
              let cfDiv : OxI.QR := ⟨cf.n, (cf.d + 1) * (e5 + 1) - 1⟩
              let mut term ← dRat cfDiv
              if let some v := psel p0 e1 then term ← dMul term v
              if let some v := psel p1 e2 then term ← dMul term v
              if let some v := psel p2 e3 then term ← dMul term v
              if let some p4 := p4Opt then
                if let some v := psel p4 e6 then term ← dMul term v
              bucket ← match bucket with
                | none => pure (some term)
                | some prev => do let s ← dAdd prev term; pure (some s)
          let acc' ← match acc, bucket with
            | none, b => pure b
            | some a, none => do let s ← dMul a tNode; pure (some s)
            | some a, some b => do let atN ← dMul a tNode; let s ← dAdd b atN; pure (some s)
          pure (ForInStep.yield acc')) dC
        DagOK r.1 ∧ DagExt dC r.1 ∧
        (∀ idx, r.2 = some idx → NodeEq r.1 idx (ks.foldl (fun f k x => bucketVal k x + f x * (x i5Hi - 301 / 100)) fAcc)) ∧
        (r.2 = none → ∀ x, ks.foldl (fun f k x => bucketVal k x + f x * (x i5Hi - 301 / 100)) fAcc x = 0) := by
      intro ks
      induction ks with
      | nil =>
        intro dC acc fAcc hok hs hn _ _ _ _ _ _ _ _ _ _ _
        exact ⟨hok, DagExt.refl _, hs, hn⟩
      | cons k rest ih =>
        intro dC acc fAcc hok hs hn ht a1 a2 a3 b1 b2 b3 c1 c2 c3 hp4
        let fNext (x : Fin 6 → ℝ) : ℝ := bucketVal k x + fAcc x * (x i5Hi - 301 / 100)
        refine forIn_cons_yield
          (P := fun dK accK => DagOK dK ∧ DagExt dC dK ∧ (∀ idx, accK = some idx → NodeEq dK idx fNext) ∧ (accK = none → ∀ x, fNext x = 0))
          (Q := fun r1 r2 => DagOK r1 ∧ DagExt dC r1 ∧
            (∀ idx, r2 = some idx → NodeEq r1 idx ((k :: rest).foldl (fun f k x => bucketVal k x + f x * (x i5Hi - 301 / 100)) fAcc)) ∧
            (r2 = none → ∀ x, (k :: rest).foldl (fun f k x => bucketVal k x + f x * (x i5Hi - 301 / 100)) fAcc x = 0))
          ?_ fun dK accK ⟨hokK, hextK, hsK, hnK⟩ => ?_
        · let Qh (dR : DagB) (rR : ForInStep (Option Nat)) : Prop :=
            ∃ accK, rR = ForInStep.yield accK ∧ DagOK dR ∧ DagExt dC dR ∧
              (∀ idx, accK = some idx → NodeEq dR idx fNext) ∧ (accK = none → ∀ x, fNext x = 0)
          refine bind_eval (P := Qh) fun dB bkt hB => ?_
          have sb := rw_pair (P := fun r => DagOK r.1 ∧ DagExt dC r.1 ∧
              (∀ idx, r.2 = some idx → NodeEq r.1 idx (fun x => 0 + bucketVal k x)) ∧
              (r.2 = none → ∀ x, 0 + bucketVal k x = 0))
            (hinner k q5 dC none (fun _ => 0) hok (fun _ h => by cases h) (fun _ _ => rfl) hdeg
              a1 a2 a3 b1 b2 b3 c1 c2 c3 hp4) hB
          cases acc with
          | none =>
            cases bkt with
            | none => exact ⟨none, rfl, sb.1, sb.2.1, (fun _ h => by cases h), (fun _ x => by dsimp only [fNext]; have := sb.2.2.2 rfl x; rw [hn rfl x]; linarith)⟩
            | some b => exact ⟨some b, rfl, sb.1, sb.2.1, (fun idx hi => by cases hi; exact (sb.2.2.1 b rfl).congr fun x => by dsimp only [fNext]; rw [hn rfl x]; ring), (fun h => by cases h)⟩
          | some a =>
            cases bkt with
            | none =>
              refine bind_eval (P := Qh) fun dM sM hM => ?_
              have sm := step_dMul sb.1 ((hs a rfl).ext sb.2.1) (ht.ext sb.2.1); rw [hM] at sm
              exact ⟨some sM, rfl, sm.1, sb.2.1.trans sm.2.1,
                fun idx hi => by cases hi; exact sm.2.2.2.congr fun x => by dsimp only [fNext]; have := sb.2.2.2 rfl x; linarith,
                fun h => by cases h⟩
            | some b =>
              refine bind_eval (P := Qh) fun dM atN hM => ?_
              have sm := step_dMul sb.1 ((hs a rfl).ext sb.2.1) (ht.ext sb.2.1); rw [hM] at sm
              refine bind_eval (P := Qh) fun dA sA hA => ?_
              have sa := step_dAdd sm.1 ((sb.2.2.1 b rfl).ext sm.2.1) sm.2.2.2; rw [hA] at sa
              exact ⟨some sA, rfl, sa.1, sb.2.1.trans (sm.2.1.trans sa.2.1),
                fun idx hi => by cases hi; exact sa.2.2.2.congr fun x => by dsimp only [fNext]; ring,
                fun h => by cases h⟩
        · have hfin := ih dK accK fNext hokK hsK hnK (ht.ext hextK)
            (a1.ext hextK) (a2.ext hextK) (a3.ext hextK)
            (b1.ext hextK) (b2.ext hextK) (b3.ext hextK)
            (c1.ext hextK) (c2.ext hextK) (c3.ext hextK)
            (fun p hp' => let ⟨x1, x2, x3⟩ := hp4 p hp'; ⟨x1.ext hextK, x2.ext hextK, x3.ext hextK⟩)
          exact ⟨hfin.1, hextK.trans hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
    have hhorner_eq : ∀ x, (x i5Hi - 301 / 100) *
        ([3, 2, 1, 0].foldl (fun f k x => bucketVal k x + f x * (x i5Hi - 301 / 100)) (fun _ => 0) x) =
        evalIntQ5 q5 (x i1) (x i2) (x i3) (x i5Hi) (y6Val x) := by
      intro x
      dsimp only [List.foldl_cons, List.foldl_nil]
      unfold bucketVal evalIntQ5
      have hsum : ∀ (l : List Q5Entry), (∀ e ∈ l, e.2.2.2.1 ≤ 3) →
          let t := x i5Hi - 301 / 100
          let f (k : Nat) (e : Q5Entry) : ℝ :=
            let (e1, e2, e3, me5, e6, cf) := e
            if me5 = k then ((qrToQ cf : ℝ) / ((k : ℝ) + 1)) * (x i1 - 2)^e1 * (x i2 - 2)^e2 * (x i3 - 2)^e3 * (y6Val x - 301/100)^e6 else 0
          t * ((l.map (f 0)).sum + ((l.map (f 1)).sum + ((l.map (f 2)).sum + ((l.map (f 3)).sum + 0 * t) * t) * t) * t) =
          (l.map fun (e1, e2, e3, e5, e6, cf) =>
            ((qrToQ cf : ℝ) / ((e5 : ℝ) + 1)) * (x i1 - 2)^e1 * (x i2 - 2)^e2 * (x i3 - 2)^e3 * t^(e5 + 1) * (y6Val x - 301/100)^e6).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons e rest ih =>
          intro hdl'
          rcases e with ⟨e1, e2, e3, me5, e6, cf⟩
          have hme5 : me5 ≤ 3 := hdl' (e1, e2, e3, me5, e6, cf) (by simp)
          have ihr := ih (fun e' he' => hdl' e' (by simp [he']))
          simp only [List.map_cons, List.sum_cons]
          interval_cases me5 <;> (norm_num at ihr ⊢; linear_combination ihr)
      exact hsum q5 (fun e he => (hdeg e he).2.2.2.1)
    refine dag_bind_nstep fun d10 a0 h10 => ?_
    have h4 := rw_pair (P := fun r => DagOK r.1 ∧ DagExt d6 r.1 ∧
        (∀ idx, r.2 = some idx → NodeEq r.1 idx ([3, 2, 1, 0].foldl (fun f k x => bucketVal k x + f x * (x i5Hi - 301 / 100)) (fun _ => 0))) ∧
        (r.2 = none → ∀ x, [3, 2, 1, 0].foldl (fun f k x => bucketVal k x + f x * (x i5Hi - 301 / 100)) (fun _ => 0) x = 0))
      (hhorner_list [3, 2, 1, 0] d6 none (fun _ => 0) hd6 (fun _ h => by cases h) (fun _ _ => rfl)
        (htNode.ext he6)
        (sp0.2.2.1.ext (sp1.2.1.trans (sp2.2.1.trans (he5.trans he6))))
        (sp0.2.2.2.1.ext (sp1.2.1.trans (sp2.2.1.trans (he5.trans he6))))
        (sp0.2.2.2.2.ext (sp1.2.1.trans (sp2.2.1.trans (he5.trans he6))))
        (sp1.2.2.1.ext (sp2.2.1.trans (he5.trans he6)))
        (sp1.2.2.2.1.ext (sp2.2.1.trans (he5.trans he6)))
        (sp1.2.2.2.2.ext (sp2.2.1.trans (he5.trans he6)))
        (sp2.2.2.1.ext (he5.trans he6))
        (sp2.2.2.2.1.ext (he5.trans he6))
        (sp2.2.2.2.2.ext (he5.trans he6))
        hp4_6) h10
    refine ⟨h4.2.1, ?_⟩
    cases a0 with
    | none =>
      refine ⟨h4.1, DagExt.refl _, (hp1.hc0.ext (eT.trans (he6.trans h4.2.1))).congr fun x => ?_⟩
      have := h4.2.2.2 rfl x; rw [← hhorner_eq x, this]; ring
    | some a =>
      have sm := step_dMul h4.1 (htNode.ext (he6.trans h4.2.1)) (h4.2.2.1 a rfl)
      exact ⟨sm.1, sm.2.1, sm.2.2.2.congr fun x => hhorner_eq x⟩
  cases i6Fix with
  | none =>
    simp only [Option.map_none]
    exact hmain d5 none hd5 (DagExt.refl d5) (fun _ h => by cases h) (fun _ => rfl)
  | some j6 =>
    simp only [Option.map_some]
    refine dag_bind_nstep fun d6 p4 h6 => ?_
    have s6 := mkP3_spec j6 c301 (301 / 100) hd5 (hp1.ext eT) (h301.ext eT) h6
    refine ⟨s6.2.1, ?_⟩
    exact hmain d6 (some p4) s6.1 s6.2.1
      (fun p hp' => by cases hp'; exact ⟨s6.2.2.1, s6.2.2.2.1, s6.2.2.2.2⟩) (fun h => by cases h)

theorem buildTaumLbM_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d)
    (mono3 : List Mono3Entry) (q5 : List Q5Entry)
    (hdeg3 : ∀ e ∈ mono3, e.1 ≤ 4 ∧ e.2.1 ≤ 4 ∧ e.2.2.1 ≤ 4)
    (hdeg5 : ∀ e ∈ q5, e.1 ≤ 3 ∧ e.2.1 ≤ 3 ∧ e.2.2.1 ≤ 3 ∧ e.2.2.2.1 ≤ 3 ∧ e.2.2.2.2.1 ≤ 3) :
    let r := buildTaumLbM mono3 q5 d
    DagStep d r.1 r.2 (evalTaumLb mono3 q5) := by
  unfold buildTaumLbM
  refine dag_nstep_to_step_bind (buildPoly3DM_spec hd hp mono3 hdeg3) fun d1 p3 hd1 he1 hp3 => ?_
  refine dag_nstep_to_step_bind (buildIntQ5StepM_spec hd1 (hp.ext he1) q5 0 1 2 4 none hdeg5) fun d2 i1 hd2 he2 hi1 => ?_
  refine dag_nstep_to_step_bind (buildIntQ5StepM_spec hd2 (hp.ext (he1.trans he2)) q5 0 2 1 5 (some 4) hdeg5) fun d3 i2 hd3 he3 hi2 => ?_
  refine dag_step_bind (step_dAdd hd3 (hi1.ext he3) hi2) fun d4 s hd4 he4 hs => ?_
  have s5 := step_dAdd hd4 (hp3.ext (he2.trans (he3.trans he4))) hs
  exact ⟨s5.1, s5.2.1, s5.2.2.1, s5.2.2.2.congr fun x => by unfold evalTaumLb; ring⟩

end Kepler.Nli.Masters
