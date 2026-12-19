/-
Kepler.Nli.Masters.RestDagFastSound — Soundness Bridges for `RestDagFast` (`RM3b`, `RM5`).

Proves exact `FoldI evalLpFunI` soundness for:
- `mkRad2Gt2FastAdapter` (identical target `rhoSub8DeltaY`)
- `mkSchlafliFastAdapter` (identical target `schlafliTarget axis lmMask`)

Leaves `RestDagCore.lean`, `RestDagSound.lean`, and all `RM2_*` files 100% untouched.
Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.RestDagFast
public import Kepler.Nli.Masters.RestDagSoundExt

@[expose] public section

namespace Kepler.Nli.Masters

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI
  dihYPerm deltaXY gchi0R gchi1R dXPartY dXPartY_eq_dX4_0 dXPartY_eq_dX4_1
  dXPartY_eq_dX4_2 dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5 vec6)
open Kepler.Nli.Engines.LpCompact (evalLpFunI)

set_option autoImplicit false
set_option maxRecDepth 300000

private theorem fdag_step_step {m : DagM Nat} {k : Nat → DagM Nat}
    {d0 : DagB} {fm f : (Fin 6 → ℝ) → ℝ}
    (sm : DagStep d0 (m d0).1 (m d0).2 fm)
    (h : ∀ d1 n1, DagOK d1 → DagExt d0 d1 → NodeEq d1 n1 fm →
      DagStep d1 (k n1 d1).1 (k n1 d1).2 f) :
    DagStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 f := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, n1⟩
  rw [hm] at sm
  have hs := h d1 n1 sm.1 sm.2.1 sm.2.2.2
  exact ⟨hs.1, sm.2.1.trans hs.2.1, hs.2.2.1, hs.2.2.2⟩

private theorem dletS {α : Type} {m : DagM Nat} {k : Nat → DagM α} {d0 : DagB}
    {fm : (Fin 6 → ℝ) → ℝ} {Q : DagB → α → Prop}
    (sm : DagStep d0 (m d0).1 (m d0).2 fm)
    (h : ∀ d1 n1, DagOK d1 → DagExt d0 d1 → NodeEq d1 n1 fm →
      DagExt d1 (k n1 d1).1 ∧ Q (k n1 d1).1 (k n1 d1).2) :
    DagExt d0 ((m >>= k) d0).1 ∧ Q ((m >>= k) d0).1 ((m >>= k) d0).2 := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, n1⟩
  rw [hm] at sm
  obtain ⟨he, hq⟩ := h d1 n1 sm.1 sm.2.1 sm.2.2.2
  exact ⟨sm.2.1.trans he, hq⟩

private theorem fdag_ex_bind {α : Type} {m : DagM α} {k : α → DagM Nat}
    {d0 : DagB} {P : ((Fin 6 → ℝ) → ℝ) → Prop}
    (h : ∀ d1 a, m d0 = (d1, a) →
      DagExt d0 d1 ∧ ∃ f, DagStep d1 (k a d1).1 (k a d1).2 f ∧ P f) :
    ∃ f, DagStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 f ∧ P f := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, a⟩
  obtain ⟨he, f, hs, hp⟩ := h d1 a hm
  exact ⟨f, ⟨hs.1, he.trans hs.2.1, hs.2.2.1, hs.2.2.2⟩, hp⟩

private theorem fdag_ex_step {m : DagM Nat} {k : Nat → DagM Nat}
    {d0 : DagB} {fm : (Fin 6 → ℝ) → ℝ} {P : ((Fin 6 → ℝ) → ℝ) → Prop}
    (sm : DagStep d0 (m d0).1 (m d0).2 fm)
    (h : ∀ d1 n1, DagOK d1 → DagExt d0 d1 → NodeEq d1 n1 fm →
      ∃ f, DagStep d1 (k n1 d1).1 (k n1 d1).2 f ∧ P f) :
    ∃ f, DagStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 f ∧ P f := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, n1⟩
  rw [hm] at sm
  obtain ⟨f, hs, hp⟩ := h d1 n1 sm.1 sm.2.1 sm.2.2.2
  exact ⟨f, ⟨hs.1, sm.2.1.trans hs.2.1, hs.2.2.1, hs.2.2.2⟩, hp⟩

private theorem fdag_ex_step_top {m : DagM Nat} {k : Nat → DagM Nat}
    {d0 : DagB} {fm : (Fin 6 → ℝ) → ℝ} {P : ((Fin 6 → ℝ) → ℝ) → Prop}
    (sm : DagStep d0 (m d0).1 (m d0).2 fm)
    (h : ∀ d1 n1, DagOK d1 → DagExt d0 d1 → n1 = d1.len - 1 → NodeEq d1 n1 fm →
      ∃ f, DagStep d1 (k n1 d1).1 (k n1 d1).2 f ∧ P f) :
    ∃ f, DagStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 f ∧ P f := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, n1⟩
  rw [hm] at sm
  obtain ⟨f, hs, hp⟩ := h d1 n1 sm.1 sm.2.1 sm.2.2.1 sm.2.2.2
  exact ⟨f, ⟨hs.1, sm.2.1.trans hs.2.1, hs.2.2.1, hs.2.2.2⟩, hp⟩

/-- Soundness predicate for the 15 cached pairwise products `P.p_{ij} = fs i * fs j`. -/
structure PairProdsEq (d : DagB) (P : PairProds) (fs : Fin 6 → (Fin 6 → ℝ) → ℝ) : Prop where
  hp01 : NodeEq d P.p01 (fun x => fs 0 x * fs 1 x)
  hp02 : NodeEq d P.p02 (fun x => fs 0 x * fs 2 x)
  hp03 : NodeEq d P.p03 (fun x => fs 0 x * fs 3 x)
  hp04 : NodeEq d P.p04 (fun x => fs 0 x * fs 4 x)
  hp05 : NodeEq d P.p05 (fun x => fs 0 x * fs 5 x)
  hp12 : NodeEq d P.p12 (fun x => fs 1 x * fs 2 x)
  hp13 : NodeEq d P.p13 (fun x => fs 1 x * fs 3 x)
  hp14 : NodeEq d P.p14 (fun x => fs 1 x * fs 4 x)
  hp15 : NodeEq d P.p15 (fun x => fs 1 x * fs 5 x)
  hp23 : NodeEq d P.p23 (fun x => fs 2 x * fs 3 x)
  hp24 : NodeEq d P.p24 (fun x => fs 2 x * fs 4 x)
  hp25 : NodeEq d P.p25 (fun x => fs 2 x * fs 5 x)
  hp34 : NodeEq d P.p34 (fun x => fs 3 x * fs 4 x)
  hp35 : NodeEq d P.p35 (fun x => fs 3 x * fs 5 x)
  hp45 : NodeEq d P.p45 (fun x => fs 4 x * fs 5 x)

theorem PairProdsEq.ext {d d' : DagB} (he : DagExt d d') {P : PairProds}
    {fs : Fin 6 → (Fin 6 → ℝ) → ℝ} (h : PairProdsEq d P fs) : PairProdsEq d' P fs :=
  ⟨h.hp01.ext he, h.hp02.ext he, h.hp03.ext he, h.hp04.ext he, h.hp05.ext he,
   h.hp12.ext he, h.hp13.ext he, h.hp14.ext he, h.hp15.ext he,
   h.hp23.ext he, h.hp24.ext he, h.hp25.ext he,
   h.hp34.ext he, h.hp35.ext he, h.hp45.ext he⟩

theorem PairProdsEq.get_lt {d : DagB} {P : PairProds} {fs : Fin 6 → (Fin 6 → ℝ) → ℝ}
    (h : PairProdsEq d P fs) (ia ib : Fin 6) (hlt : ia.val < ib.val) :
    NodeEq d (P.get ia.val ib.val) (fun x => fs ia x * fs ib x) := by
  fin_cases ia <;> fin_cases ib <;> simp_all [PairProds.get]
  · exact h.hp01
  · exact h.hp02
  · exact h.hp03
  · exact h.hp04
  · exact h.hp05
  · exact h.hp12
  · exact h.hp13
  · exact h.hp14
  · exact h.hp15
  · exact h.hp23
  · exact h.hp24
  · exact h.hp25
  · exact h.hp34
  · exact h.hp35
  · exact h.hp45

def DeltaDxsFastPost (fs : Fin 6 → (Fin 6 → ℝ) → ℝ)
    (d : DagB) (out : Nat × (Fin 6 → Nat) × (Fin 6 → Nat) × PairProds) : Prop :=
  DagOK d ∧
  NodeEq d out.1 (fun x => deltaX (fs 0 x) (fs 1 x) (fs 2 x) (fs 3 x) (fs 4 x) (fs 5 x)) ∧
  (∀ k : Fin 6, NodeEq d (out.2.1 k) (fun x =>
    let p := restDihPerm k.val
    deltaX4 (fs (p 0) x) (fs (p 1) x) (fs (p 2) x) (fs (p 3) x) (fs (p 4) x) (fs (p 5) x))) ∧
  (∀ j : Fin 6, NodeEq d (out.2.2.1 j) (fun x =>
    let k : Fin 6 := ⟨(j.val + 3) % 6, by omega⟩
    let p := restDihPerm k.val
    deltaX4 (fs (p 0) x) (fs (p 1) x) (fs (p 2) x) (fs (p 3) x) (fs (p 4) x) (fs (p 5) x))) ∧
  PairProdsEq d out.2.2.2 fs

theorem buildDeltaAndDxsFast_spec {d : DagB} (hd : DagOK d)
    {xs : Fin 6 → Nat} {fs : Fin 6 → (Fin 6 → ℝ) → ℝ}
    (hxs : ∀ i : Fin 6, NodeEq d (xs i) (fs i)) :
    let r := buildDeltaAndDxsFast xs d
    DagExt d r.1 ∧ DeltaDxsFastPost fs r.1 r.2 := by
  dsimp only
  unfold buildDeltaAndDxsFast
  have h0 := hxs 0; have h1 := hxs 1; have h2 := hxs 2
  have h3 := hxs 3; have h4 := hxs 4; have h5 := hxs 5
  refine dletS (Q := DeltaDxsFastPost fs) (step_dMul hd h0 h1) fun d p01 ok e hp01 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  refine dletS (step_dMul ok h0 h2) fun d p02 ok e hp02 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hp01 := hp01.ext e
  refine dletS (step_dMul ok h0 h3) fun d p03 ok e hp03 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hp01 := hp01.ext e; have hp02 := hp02.ext e
  refine dletS (step_dMul ok h0 h4) fun d p04 ok e hp04 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hp01 := hp01.ext e; have hp02 := hp02.ext e; have hp03 := hp03.ext e
  refine dletS (step_dMul ok h0 h5) fun d p05 ok e hp05 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hp01 := hp01.ext e; have hp02 := hp02.ext e; have hp03 := hp03.ext e; have hp04 := hp04.ext e
  refine dletS (step_dMul ok h1 h2) fun d p12 ok e hp12 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hp01 := hp01.ext e; have hp02 := hp02.ext e; have hp03 := hp03.ext e; have hp04 := hp04.ext e; have hp05 := hp05.ext e
  refine dletS (step_dMul ok h1 h3) fun d p13 ok e hp13 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hp01 := hp01.ext e; have hp02 := hp02.ext e; have hp03 := hp03.ext e; have hp04 := hp04.ext e; have hp05 := hp05.ext e; have hp12 := hp12.ext e
  refine dletS (step_dMul ok h1 h4) fun d p14 ok e hp14 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hp01 := hp01.ext e; have hp02 := hp02.ext e; have hp03 := hp03.ext e; have hp04 := hp04.ext e; have hp05 := hp05.ext e; have hp12 := hp12.ext e; have hp13 := hp13.ext e
  refine dletS (step_dMul ok h1 h5) fun d p15 ok e hp15 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hp01 := hp01.ext e; have hp02 := hp02.ext e; have hp03 := hp03.ext e; have hp04 := hp04.ext e; have hp05 := hp05.ext e; have hp12 := hp12.ext e; have hp13 := hp13.ext e; have hp14 := hp14.ext e
  refine dletS (step_dMul ok h2 h3) fun d p23 ok e hp23 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hp01 := hp01.ext e; have hp02 := hp02.ext e; have hp03 := hp03.ext e; have hp04 := hp04.ext e; have hp05 := hp05.ext e; have hp12 := hp12.ext e; have hp13 := hp13.ext e; have hp14 := hp14.ext e; have hp15 := hp15.ext e
  refine dletS (step_dMul ok h2 h4) fun d p24 ok e hp24 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hp01 := hp01.ext e; have hp02 := hp02.ext e; have hp03 := hp03.ext e; have hp04 := hp04.ext e; have hp05 := hp05.ext e; have hp12 := hp12.ext e; have hp13 := hp13.ext e; have hp14 := hp14.ext e; have hp15 := hp15.ext e; have hp23 := hp23.ext e
  refine dletS (step_dMul ok h2 h5) fun d p25 ok e hp25 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hp01 := hp01.ext e; have hp02 := hp02.ext e; have hp03 := hp03.ext e; have hp04 := hp04.ext e; have hp05 := hp05.ext e; have hp12 := hp12.ext e; have hp13 := hp13.ext e; have hp14 := hp14.ext e; have hp15 := hp15.ext e; have hp23 := hp23.ext e; have hp24 := hp24.ext e
  refine dletS (step_dMul ok h3 h4) fun d p34 ok e hp34 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hp01 := hp01.ext e; have hp02 := hp02.ext e; have hp03 := hp03.ext e; have hp04 := hp04.ext e; have hp05 := hp05.ext e; have hp12 := hp12.ext e; have hp13 := hp13.ext e; have hp14 := hp14.ext e; have hp15 := hp15.ext e; have hp23 := hp23.ext e; have hp24 := hp24.ext e; have hp25 := hp25.ext e
  refine dletS (step_dMul ok h3 h5) fun d p35 ok e hp35 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hp01 := hp01.ext e; have hp02 := hp02.ext e; have hp03 := hp03.ext e; have hp04 := hp04.ext e; have hp05 := hp05.ext e; have hp12 := hp12.ext e; have hp13 := hp13.ext e; have hp14 := hp14.ext e; have hp15 := hp15.ext e; have hp23 := hp23.ext e; have hp24 := hp24.ext e; have hp25 := hp25.ext e; have hp34 := hp34.ext e
  refine dletS (step_dMul ok h4 h5) fun d p45 ok e hp45 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e
  have hP : PairProdsEq d ⟨p01, p02, p03, p04, p05, p12, p13, p14, p15, p23, p24, p25, p34, p35, p45⟩ fs :=
    ⟨hp01.ext e, hp02.ext e, hp03.ext e, hp04.ext e, hp05.ext e,
     hp12.ext e, hp13.ext e, hp14.ext e, hp15.ext e,
     hp23.ext e, hp24.ext e, hp25.ext e,
     hp34.ext e, hp35.ext e, hp45⟩
  -- s1
  refine dletS (step_dAdd ok h1 h2) fun d a12 ok e ha12 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e
  refine dletS (step_dAdd ok h4 h5) fun d a45 ok e ha45 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have ha12 := ha12.ext e
  refine dletS (step_dAdd ok ha12 ha45) fun d a1245 ok e ha1245 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e
  refine dletS (step_dAdd ok h0 h3) fun d a03 ok e ha03 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have ha1245 := ha1245.ext e
  refine dletS (step_dSub ok ha1245 ha03) fun d s1 ok e hs1 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e
  -- s2
  refine dletS (step_dAdd ok h0 h2) fun d a02 ok e ha02 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e
  refine dletS (step_dAdd ok h3 h5) fun d a35 ok e ha35 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have ha02 := ha02.ext e
  refine dletS (step_dAdd ok ha02 ha35) fun d a0235 ok e ha0235 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e
  refine dletS (step_dAdd ok h1 h4) fun d a14 ok e ha14 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have ha0235 := ha0235.ext e
  refine dletS (step_dSub ok ha0235 ha14) fun d s2 ok e hs2 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e
  -- s3
  refine dletS (step_dAdd ok h0 h1) fun d a01 ok e ha01 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e
  refine dletS (step_dAdd ok h3 h4) fun d a34 ok e ha34 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have ha01 := ha01.ext e
  refine dletS (step_dAdd ok ha01 ha34) fun d a0134 ok e ha0134 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e
  refine dletS (step_dAdd ok h2 h5) fun d a25 ok e ha25 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have ha0134 := ha0134.ext e
  refine dletS (step_dSub ok ha0134 ha25) fun d s3 ok e hs3 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e
  -- deltaX
  refine dletS (step_dMul ok hP.hp03 hs1) fun d t1 ok e ht1 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e
  refine dletS (step_dMul ok hP.hp14 hs2) fun d t2 ok e ht2 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have ht1 := ht1.ext e
  refine dletS (step_dMul ok hP.hp25 hs3) fun d t3 ok e ht3 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have ht1 := ht1.ext e; have ht2 := ht2.ext e
  refine dletS (step_dMul ok hP.hp12 h3) fun d m1 ok e hm1 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have ht1 := ht1.ext e; have ht2 := ht2.ext e; have ht3 := ht3.ext e
  refine dletS (step_dMul ok hP.hp02 h4) fun d m2 ok e hm2 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have ht1 := ht1.ext e; have ht2 := ht2.ext e; have ht3 := ht3.ext e; have hm1 := hm1.ext e
  refine dletS (step_dMul ok hP.hp01 h5) fun d m3 ok e hm3 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have ht1 := ht1.ext e; have ht2 := ht2.ext e; have ht3 := ht3.ext e; have hm1 := hm1.ext e; have hm2 := hm2.ext e
  refine dletS (step_dMul ok hP.hp34 h5) fun d m4 ok e hm4 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have ht1 := ht1.ext e; have ht2 := ht2.ext e; have ht3 := ht3.ext e; have hm1 := hm1.ext e; have hm2 := hm2.ext e; have hm3 := hm3.ext e
  refine dletS (step_dAdd ok ht1 ht2) fun d t12 ok e ht12 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have ht3 := ht3.ext e; have hm1 := hm1.ext e; have hm2 := hm2.ext e; have hm3 := hm3.ext e; have hm4 := hm4.ext e
  refine dletS (step_dAdd ok ht12 ht3) fun d t123 ok e ht123 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hm1 := hm1.ext e; have hm2 := hm2.ext e; have hm3 := hm3.ext e; have hm4 := hm4.ext e
  refine dletS (step_dAdd ok hm1 hm2) fun d m12 ok e hm12 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have ht123 := ht123.ext e; have hm3 := hm3.ext e; have hm4 := hm4.ext e
  refine dletS (step_dAdd ok hm3 hm4) fun d m34 ok e hm34 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have ht123 := ht123.ext e; have hm12 := hm12.ext e
  refine dletS (step_dAdd ok hm12 hm34) fun d mAll ok e hmAll => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have ht123 := ht123.ext e
  refine dletS (step_dSub ok ht123 hmAll) fun d dNode ok e hdNode => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e
  -- q1425, q0325, q0314
  refine dletS (step_dAdd ok hP.hp14 hP.hp25) fun d q1425 ok e hq1425 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e
  refine dletS (step_dAdd ok hP.hp03 hP.hp25) fun d q0325 ok e hq0325 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e
  refine dletS (step_dAdd ok hP.hp03 hP.hp14) fun d q0314 ok e hq0314 => ?_
  have h0 := h0.ext e; have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e
  -- dx0
  refine dletS (step_dMul ok h0 hs1) fun d d0a ok e hd0a => ?_
  have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e
  refine dletS (step_dAdd ok hd0a hq1425) fun d d0p ok e hd0p => ?_
  have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e
  refine dletS (step_dAdd ok hP.hp12 hP.hp03) fun d d0n1 ok e hd0n1 => ?_
  have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hd0p := hd0p.ext e
  refine dletS (step_dAdd ok hd0n1 hP.hp45) fun d d0n ok e hd0n => ?_
  have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hd0p := hd0p.ext e
  refine dletS (step_dSub ok hd0p hd0n) fun d dx0 ok e hdx0 => ?_
  have h1 := h1.ext e; have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e
  -- dx1
  refine dletS (step_dMul ok h1 hs2) fun d d1a ok e hd1a => ?_
  have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e
  refine dletS (step_dAdd ok hd1a hq0325) fun d d1p ok e hd1p => ?_
  have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e
  refine dletS (step_dAdd ok hP.hp02 hP.hp14) fun d d1n1 ok e hd1n1 => ?_
  have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hd1p := hd1p.ext e
  refine dletS (step_dAdd ok hd1n1 hP.hp35) fun d d1n ok e hd1n => ?_
  have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hd1p := hd1p.ext e
  refine dletS (step_dSub ok hd1p hd1n) fun d dx1 ok e hdx1 => ?_
  have h2 := h2.ext e; have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e
  -- dx2
  refine dletS (step_dMul ok h2 hs3) fun d d2a ok e hd2a => ?_
  have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e
  refine dletS (step_dAdd ok hd2a hq0314) fun d d2p ok e hd2p => ?_
  have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e
  refine dletS (step_dAdd ok hP.hp01 hP.hp25) fun d d2n1 ok e hd2n1 => ?_
  have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hd2p := hd2p.ext e
  refine dletS (step_dAdd ok hd2n1 hP.hp34) fun d d2n ok e hd2n => ?_
  have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hd2p := hd2p.ext e
  refine dletS (step_dSub ok hd2p hd2n) fun d dx2 ok e hdx2 => ?_
  have h3 := h3.ext e; have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs1 := hs1.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e
  -- dx3
  refine dletS (step_dMul ok h3 hs1) fun d d3a ok e hd3a => ?_
  have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq1425 := hq1425.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e
  refine dletS (step_dAdd ok hd3a hq1425) fun d d3p ok e hd3p => ?_
  have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e
  refine dletS (step_dAdd ok hP.hp24 hP.hp03) fun d d3n1 ok e hd3n1 => ?_
  have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e; have hd3p := hd3p.ext e
  refine dletS (step_dAdd ok hd3n1 hP.hp15) fun d d3n ok e hd3n => ?_
  have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e; have hd3p := hd3p.ext e
  refine dletS (step_dSub ok hd3p hd3n) fun d dx3 ok e hdx3 => ?_
  have h4 := h4.ext e; have h5 := h5.ext e; have hP := hP.ext e; have hs2 := hs2.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e
  -- dx4
  refine dletS (step_dMul ok h4 hs2) fun d d4a ok e hd4a => ?_
  have h5 := h5.ext e; have hP := hP.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq0325 := hq0325.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e; have hdx3 := hdx3.ext e
  refine dletS (step_dAdd ok hd4a hq0325) fun d d4p ok e hd4p => ?_
  have h5 := h5.ext e; have hP := hP.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e; have hdx3 := hdx3.ext e
  refine dletS (step_dAdd ok hP.hp05 hP.hp14) fun d d4n1 ok e hd4n1 => ?_
  have h5 := h5.ext e; have hP := hP.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e; have hdx3 := hdx3.ext e; have hd4p := hd4p.ext e
  refine dletS (step_dAdd ok hd4n1 hP.hp23) fun d d4n ok e hd4n => ?_
  have h5 := h5.ext e; have hP := hP.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e; have hdx3 := hdx3.ext e; have hd4p := hd4p.ext e
  refine dletS (step_dSub ok hd4p hd4n) fun d dx4 ok e hdx4 => ?_
  have h5 := h5.ext e; have hP := hP.ext e; have hs3 := hs3.ext e; have hdNode := hdNode.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e; have hdx3 := hdx3.ext e
  -- dx5
  refine dletS (step_dMul ok h5 hs3) fun d d5a ok e hd5a => ?_
  have hP := hP.ext e; have hdNode := hdNode.ext e; have hq0314 := hq0314.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e; have hdx3 := hdx3.ext e; have hdx4 := hdx4.ext e
  refine dletS (step_dAdd ok hd5a hq0314) fun d d5p ok e hd5p => ?_
  have hP := hP.ext e; have hdNode := hdNode.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e; have hdx3 := hdx3.ext e; have hdx4 := hdx4.ext e
  refine dletS (step_dAdd ok hP.hp04 hP.hp25) fun d d5n1 ok e hd5n1 => ?_
  have hP := hP.ext e; have hdNode := hdNode.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e; have hdx3 := hdx3.ext e; have hdx4 := hdx4.ext e; have hd5p := hd5p.ext e
  refine dletS (step_dAdd ok hd5n1 hP.hp13) fun d d5n ok e hd5n => ?_
  have hP := hP.ext e; have hdNode := hdNode.ext e; have hdx0 := hdx0.ext e; have hdx1 := hdx1.ext e; have hdx2 := hdx2.ext e; have hdx3 := hdx3.ext e; have hdx4 := hdx4.ext e; have hd5p := hd5p.ext e
  refine dletS (step_dSub ok hd5p hd5n) fun d dx5 ok e hdx5 => ?_
  refine ⟨DagExt.refl d, ok,
    (hdNode.ext e).congr fun x => by unfold deltaX; ring,
    fun k => by
      fin_cases k
      · exact (hdx0.ext e).congr fun x => by simp only [restDihPerm, vec6, deltaX4, Fin.isValue]; ring
      · exact (hdx1.ext e).congr fun x => by simp only [restDihPerm, vec6, deltaX4, Fin.isValue]; ring
      · exact (hdx2.ext e).congr fun x => by simp only [restDihPerm, vec6, deltaX4, Fin.isValue]; ring
      · exact (hdx3.ext e).congr fun x => by simp only [restDihPerm, vec6, deltaX4, Fin.isValue]; ring
      · exact (hdx4.ext e).congr fun x => by simp only [restDihPerm, vec6, deltaX4, Fin.isValue]; ring
      · exact hdx5.congr fun x => by simp only [restDihPerm, vec6, deltaX4, Fin.isValue]; ring,
    fun j => by
      fin_cases j
      · exact (hdx3.ext e).congr fun x => by simp only [restDihPerm, vec6, deltaX4, Fin.isValue]; ring
      · exact (hdx4.ext e).congr fun x => by simp only [restDihPerm, vec6, deltaX4, Fin.isValue]; ring
      · exact hdx5.congr fun x => by simp only [restDihPerm, vec6, deltaX4, Fin.isValue]; ring
      · exact (hdx0.ext e).congr fun x => by simp only [restDihPerm, vec6, deltaX4, Fin.isValue]; ring
      · exact (hdx1.ext e).congr fun x => by simp only [restDihPerm, vec6, deltaX4, Fin.isValue]; ring
      · exact (hdx2.ext e).congr fun x => by simp only [restDihPerm, vec6, deltaX4, Fin.isValue]; ring,
    hP.ext e⟩

theorem buildUpsFast_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d)
    {P : PairProds} (hP : PairProdsEq d P (fun i x => x i * x i))
    (ia ib ic : Fin 6) (hlt : ia.val < ib.val) :
    let r := buildUpsFast P ia.val ib.val ic.val d
    DagStep d r.1 r.2 (fun x => upsX (x ia * x ia) (x ib * x ib) (x ic * x ic)) := by
  unfold buildUpsFast
  refine fdag_step_step (step_dAdd hd (hp.hx ia) (hp.hx ib)) fun d1 sab ok1 e1 hsab => ?_
  have hp := hp.ext e1; have hP := hP.ext e1
  refine fdag_step_step (step_dSub ok1 hsab (hp.hx ic)) fun d2 sabc ok2 e2 hsabc => ?_
  have hp := hp.ext e2; have hP := hP.ext e2
  refine fdag_step_step (step_dMul ok2 hsabc hsabc) fun d3 sq ok3 e3 hsq => ?_
  have hp := hp.ext e3; have hP := hP.ext e3
  refine fdag_step_step (step_dMul ok3 hp.hc4 (hP.get_lt ia ib hlt)) fun d4 p4 ok4 e4 hp4 => ?_
  have hsq := hsq.ext e4
  have s5 := step_dSub ok4 hp4 hsq
  exact ⟨s5.1, s5.2.1, s5.2.2.1, s5.2.2.2.congr fun x => by unfold upsX; ring⟩

theorem mkRad2Gt2FastAdapter_sound (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkRad2Gt2FastAdapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkRad2Gt2FastAdapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkRad2Gt2FastAdapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = rhoSub8DeltaY x) := by
  have h1 : ∀ sqrts,
      (∀ nd ∈ runDag buildRad2Gt2FastM sqrts, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI (runDag buildRad2Gt2FastM sqrts) [] = some (ff :: fs) ∧
        ∀ x, ff x = rhoSub8DeltaY x := by
    intro sqrts
    apply runDag_sound_of_step sqrts
    unfold buildRad2Gt2FastM
    have hd0 := dagInit_ok sqrts; have hp := preludeEq_init sqrts
    refine fdag_step_step (step_dMul hd0 (hp.hx 0) (hp.hx 3)) fun d p14 ok e hp14 => ?_
    have hp := hp.ext e
    refine fdag_step_step (step_dMul ok (hp.hx 1) (hp.hx 4)) fun d p25 ok e hp25 => ?_
    have hp := hp.ext e; have hp14 := hp14.ext e
    refine fdag_step_step (step_dMul ok (hp.hx 2) (hp.hx 5)) fun d p36 ok e hp36 => ?_
    have hp := hp.ext e; have hp14 := hp14.ext e; have hp25 := hp25.ext e
    refine fdag_step_step (step_dMul ok hp14 hp25) fun d a1 ok e ha1 => ?_
    have hp := hp.ext e; have hp14 := hp14.ext e; have hp25 := hp25.ext e; have hp36 := hp36.ext e
    refine fdag_step_step (step_dMul ok hp14 hp36) fun d a2 ok e ha2 => ?_
    have hp := hp.ext e; have hp14 := hp14.ext e; have hp25 := hp25.ext e; have hp36 := hp36.ext e; have ha1 := ha1.ext e
    refine fdag_step_step (step_dMul ok hp25 hp36) fun d a3 ok e ha3 => ?_
    have hp := hp.ext e; have hp14 := hp14.ext e; have hp25 := hp25.ext e; have hp36 := hp36.ext e; have ha1 := ha1.ext e; have ha2 := ha2.ext e
    refine fdag_step_step (step_dAdd ok ha1 ha2) fun d s1 ok e hs1 => ?_
    have hp := hp.ext e; have hp14 := hp14.ext e; have hp25 := hp25.ext e; have hp36 := hp36.ext e; have ha3 := ha3.ext e
    refine fdag_step_step (step_dAdd ok hs1 ha3) fun d s2 ok e hs2 => ?_
    have hp := hp.ext e; have hp14 := hp14.ext e; have hp25 := hp25.ext e; have hp36 := hp36.ext e
    refine fdag_step_step (step_dMul ok hp.hc2 hs2) fun d pos ok e hpos => ?_
    have hp := hp.ext e; have hp14 := hp14.ext e; have hp25 := hp25.ext e; have hp36 := hp36.ext e
    refine fdag_step_step (step_dMul ok hp14 hp14) fun d q1 ok e hq1 => ?_
    have hp := hp.ext e; have hp25 := hp25.ext e; have hp36 := hp36.ext e; have hpos := hpos.ext e
    refine fdag_step_step (step_dMul ok hp25 hp25) fun d q2 ok e hq2 => ?_
    have hp := hp.ext e; have hp36 := hp36.ext e; have hpos := hpos.ext e; have hq1 := hq1.ext e
    refine fdag_step_step (step_dMul ok hp36 hp36) fun d q3 ok e hq3 => ?_
    have hp := hp.ext e; have hpos := hpos.ext e; have hq1 := hq1.ext e; have hq2 := hq2.ext e
    refine fdag_step_step (step_dAdd ok hq1 hq2) fun d sq1 ok e hsq1 => ?_
    have hp := hp.ext e; have hpos := hpos.ext e; have hq3 := hq3.ext e
    refine fdag_step_step (step_dAdd ok hsq1 hq3) fun d sqAll ok e hsqAll => ?_
    have hp := hp.ext e; have hpos := hpos.ext e
    refine fdag_step_step (step_dSub ok hpos hsqAll) fun d rho ok e hrho => ?_
    have hp := hp.ext e
    have sD := buildDeltaOnly_spec ok (xs := vec6 6 7 8 9 10 11)
      (fs := fun i x => x i * x i)
      (fun i => by fin_cases i; exact hp.hx 0; exact hp.hx 1; exact hp.hx 2; exact hp.hx 3; exact hp.hx 4; exact hp.hx 5)
    refine fdag_step_step sD fun d dNode ok e hdNode => ?_
    have hrho := hrho.ext e
    refine fdag_step_step (step_dRat ok (mkQR 8 1)) fun d c8 ok e hc8 => ?_
    have hrho := hrho.ext e; have hdNode := hdNode.ext e
    refine fdag_step_step (step_dMul ok hc8 hdNode) fun d d8 ok e hd8 => ?_
    have hrho := hrho.ext e
    have sf := step_dSub ok hrho hd8
    exact ⟨sf.1, sf.2.1, sf.2.2.1, sf.2.2.2.congr fun x => by
      rw [qrToQ_mkQR 8 1 (by omega)]; unfold rhoSub8DeltaY rhoSub8Delta rhoX deltaX; norm_num; ring⟩
  exact ⟨fun _ sqrts => (h1 sqrts).1, fun _ sqrts _ =>
    let ⟨ff, fs, hf, heq⟩ := (h1 sqrts).2; ⟨ff, fs, hf, fun x _ => heq x⟩⟩

theorem buildDiffCFast_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d)
    {C : RestConsts} (hC : RestConstsEq d C)
    {cG ch0 c4g g0g : Nat}
    (hcG : NodeEq d cG (fun _ => (1 / 2 : ℝ)))
    (hch0 : NodeEq d ch0 (fun _ => (63 / 25 : ℝ)))
    (hc4g : NodeEq d c4g (fun _ => (4 * mm1 / Real.pi) * (1 / 2 : ℝ)))
    (hg0g : NodeEq d g0g (fun _ => gchi0R * (1 / 2 : ℝ)))
    (lmMask : Fin 6 → Bool) (axis k : Fin 6) :
    let r := buildDiffCFast C cG ch0 c4g g0g lmMask axis k d
    DagStep d r.1 r.2 (fun x =>
      let ck := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi)
      let ca := -(1 / 2 : ℝ) * (if lmMask axis then gchi0R + x axis * gchi1R else 4 * mm1 / Real.pi)
      ck * x axis - ca * x k) := by
  dsimp only
  unfold buildDiffCFast
  cases hk : lmMask k <;> cases ha : lmMask axis <;>
    simp only [Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · -- F, F
    refine fdag_step_step (step_dSub hd (hp.hy k) (hp.hy axis)) fun d1 dd ok1 e1 hdd => ?_
    have s2 := step_dMul ok1 (hc4g.ext e1) hdd
    exact ⟨s2.1, s2.2.1, s2.2.2.1, s2.2.2.2.congr fun x => by ring⟩
  · -- F, T
    refine fdag_step_step (step_dSub hd (hp.hy k) (hp.hy axis)) fun d1 d1n ok1 e1 hd1 => ?_
    have hp := hp.ext e1; have hC := hC.ext e1; have hcG := hcG.ext e1; have hch0 := hch0.ext e1
    refine fdag_step_step (step_dMul ok1 hC.hgchi0 hd1) fun d2 t1 ok2 e2 ht1 => ?_
    have hp := hp.ext e2; have hC := hC.ext e2; have hcG := hcG.ext e2; have hch0 := hch0.ext e2
    refine fdag_step_step (step_dMul ok2 hC.hgchi1 (hp.hy axis)) fun d3 ga ok3 e3 hga => ?_
    have hp := hp.ext e3; have hcG := hcG.ext e3; have hch0 := hch0.ext e3; have ht1 := ht1.ext e3
    refine fdag_step_step (step_dSub ok3 (hp.hy k) hch0) fun d4 d2n ok4 e4 hd2 => ?_
    have hcG := hcG.ext e4; have ht1 := ht1.ext e4; have hga := hga.ext e4
    refine fdag_step_step (step_dMul ok4 hga hd2) fun d5 t2 ok5 e5 ht2 => ?_
    have hcG := hcG.ext e5; have ht1 := ht1.ext e5
    refine fdag_step_step (step_dAdd ok5 ht1 ht2) fun d6 sn ok6 e6 hsn => ?_
    have s7 := step_dMul ok6 (hcG.ext e6) hsn
    exact ⟨s7.1, s7.2.1, s7.2.2.1, s7.2.2.2.congr fun x => by rw [← gchi0_add_h0_gchi1]; ring⟩
  · -- T, F
    refine fdag_step_step (step_dSub hd (hp.hy k) (hp.hy axis)) fun d1 d1n ok1 e1 hd1 => ?_
    have hp := hp.ext e1; have hC := hC.ext e1; have hcG := hcG.ext e1; have hch0 := hch0.ext e1
    refine fdag_step_step (step_dMul ok1 hC.hgchi0 hd1) fun d2 t1 ok2 e2 ht1 => ?_
    have hp := hp.ext e2; have hC := hC.ext e2; have hcG := hcG.ext e2; have hch0 := hch0.ext e2
    refine fdag_step_step (step_dMul ok2 hC.hgchi1 (hp.hy k)) fun d3 gk ok3 e3 hgk => ?_
    have hp := hp.ext e3; have hcG := hcG.ext e3; have hch0 := hch0.ext e3; have ht1 := ht1.ext e3
    refine fdag_step_step (step_dSub ok3 hch0 (hp.hy axis)) fun d4 d2n ok4 e4 hd2 => ?_
    have hcG := hcG.ext e4; have ht1 := ht1.ext e4; have hgk := hgk.ext e4
    refine fdag_step_step (step_dMul ok4 hgk hd2) fun d5 t2 ok5 e5 ht2 => ?_
    have hcG := hcG.ext e5; have ht1 := ht1.ext e5
    refine fdag_step_step (step_dAdd ok5 ht1 ht2) fun d6 sn ok6 e6 hsn => ?_
    have s7 := step_dMul ok6 (hcG.ext e6) hsn
    exact ⟨s7.1, s7.2.1, s7.2.2.1, s7.2.2.2.congr fun x => by rw [← gchi0_add_h0_gchi1]; ring⟩
  · -- T, T
    refine fdag_step_step (step_dSub hd (hp.hy k) (hp.hy axis)) fun d1 dd ok1 e1 hdd => ?_
    have s2 := step_dMul ok1 (hg0g.ext e1) hdd
    exact ⟨s2.1, s2.2.1, s2.2.2.1, s2.2.2.2.congr fun x => by ring⟩

private theorem fdag_forIn_cons {α β : Type} (a : α) (as : List α) (s : β)
    (f : α → β → DagM (ForInStep β)) (d : DagB) :
    (forIn (a :: as) s f) d =
      match f a s d with
      | (d', ForInStep.done s') => (d', s')
      | (d', ForInStep.yield s') => (forIn as s' f) d' := by
  simp only [List.forIn_cons, Bind.bind, Pure.pure]
  cases f a s d with
  | mk d' st => cases st <;> rfl

private theorem fdag_forIn_nil {α β : Type} (s : β)
    (f : α → β → DagM (ForInStep β)) (d : DagB) :
    (forIn ([] : List α) s f) d = (d, s) := by
  simp only [List.forIn_nil]; rfl

private theorem schlafliFast_face1_step (d0 : DagB) (P : PairProds) (acc0 : Nat)
    (ia ib ic : Fin 6) (hlt : ia.val < ib.val) (ta tb : Nat)
    (fAcc fa fb : (Fin 6 → ℝ) → ℝ)
    (hok : DagOK d0) (hp : PreludeEq d0) (hP : PairProdsEq d0 P (fun i x => x i * x i))
    (hAcc : NodeEq d0 acc0 fAcc) (ha : NodeEq d0 ta fa) (hb : NodeEq d0 tb fb) :
    let r := (do
      let sNum ← dAdd ta tb
      let u ← buildUpsFast P ia.val ib.val ic.val
      let uInv ← dInv u
      let p1 ← dMul sNum uInv
      let p2 ← dMul p1 idxC2
      dAdd acc0 p2) d0
    DagStep d0 r.1 r.2 (fun x =>
      fAcc x + (fa x + fb x) * (upsX (x ia * x ia) (x ib * x ib) (x ic * x ic))⁻¹ * 2) := by
  refine fdag_step_step (step_dAdd hok ha hb) fun d1 sNum ok1 e1 hsNum => ?_
  have hp := hp.ext e1; have hP := hP.ext e1; have hAcc := hAcc.ext e1
  refine fdag_step_step (buildUpsFast_spec ok1 hp hP ia ib ic hlt) fun d2 u ok2 e2 hu => ?_
  have hp := hp.ext e2; have hAcc := hAcc.ext e2; have hsNum := hsNum.ext e2
  refine fdag_step_step (step_dInv ok2 hu) fun d3 uInv ok3 e3 huInv => ?_
  have hp := hp.ext e3; have hAcc := hAcc.ext e3; have hsNum := hsNum.ext e3
  refine fdag_step_step (step_dMul ok3 hsNum huInv) fun d4 p1 ok4 e4 hp1 => ?_
  have hp := hp.ext e4; have hAcc := hAcc.ext e4
  refine fdag_step_step (step_dMul ok4 hp1 hp.hc2) fun d5 p2 ok5 e5 hp2 => ?_
  have hAcc := hAcc.ext e5
  exact step_dAdd ok5 hAcc hp2

private def schlafliFastRun2 (P : PairProds) (r1 : DagB × (Nat × List ((Nat × Nat × Nat) × List Nat))) : DagB × Nat :=
  (do
    let mut acc := r1.2.1
    for (face, terms) in r1.2.2 do
      match terms with
      | [] => pure ()
      | t0 :: ts =>
          let mut sNum := t0
          for t in ts do
            sNum ← dAdd sNum t
          let (ia, ib, ic) := face
          let u ← buildUpsFast P ia ib ic
          let uInv ← dInv u
          let p1 ← dMul sNum uInv
          let p2 ← dMul p1 idxC2
          acc ← dAdd acc p2
    pure acc) r1.1

private theorem schlafliFast_faces2_step (d0 : DagB) (P : PairProds) (acc0 : Nat)
    (ia1 ib1 ic1 ia2 ib2 ic2 : Fin 6) (h1 : ia1.val < ib1.val) (h2 : ia2.val < ib2.val)
    (t1a t1b t2a t2b : Nat)
    (l : List ((Nat × Nat × Nat) × List Nat))
    (hl : l = [((ia1.val, ib1.val, ic1.val), [t1a, t1b]), ((ia2.val, ib2.val, ic2.val), [t2a, t2b])])
    (fAcc f1a f1b f2a f2b : (Fin 6 → ℝ) → ℝ)
    (hok : DagOK d0) (hp : PreludeEq d0) (hP : PairProdsEq d0 P (fun i x => x i * x i))
    (hAcc : NodeEq d0 acc0 fAcc)
    (h1a : NodeEq d0 t1a f1a) (h1b : NodeEq d0 t1b f1b)
    (h2a : NodeEq d0 t2a f2a) (h2b : NodeEq d0 t2b f2b) :
    let r := schlafliFastRun2 P (d0, (acc0, l))
    DagStep d0 r.1 r.2 (fun x =>
      fAcc x
        + (f1a x + f1b x) * (upsX (x ia1 * x ia1) (x ib1 * x ib1) (x ic1 * x ic1))⁻¹ * 2
        + (f2a x + f2b x) * (upsX (x ia2 * x ia2) (x ib2 * x ib2) (x ic2 * x ic2))⁻¹ * 2) := by
  subst hl
  have heq : schlafliFastRun2 P (d0, (acc0, [((ia1.val, ib1.val, ic1.val), [t1a, t1b]), ((ia2.val, ib2.val, ic2.val), [t2a, t2b])])) =
    ((do
      let sNum ← dAdd t1a t1b
      let u ← buildUpsFast P ia1.val ib1.val ic1.val
      let uInv ← dInv u
      let p1 ← dMul sNum uInv
      let p2 ← dMul p1 idxC2
      dAdd acc0 p2) >>= fun acc1 =>
     (do
      let sNum ← dAdd t2a t2b
      let u ← buildUpsFast P ia2.val ib2.val ic2.val
      let uInv ← dInv u
      let p1 ← dMul sNum uInv
      let p2 ← dMul p1 idxC2
      dAdd acc1 p2)) d0 := by
    unfold schlafliFastRun2
    simp only [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure]
  dsimp only
  rw [heq]
  refine fdag_step_step (schlafliFast_face1_step d0 P acc0 ia1 ib1 ic1 h1 t1a t1b fAcc f1a f1b hok hp hP hAcc h1a h1b)
    fun d1 acc1 ok1 e1 hacc1 => ?_
  exact schlafliFast_face1_step d1 P acc1 ia2 ib2 ic2 h2 t2a t2b _ f2a f2b ok1 (hp.ext e1) (hP.ext e1) hacc1 (h2a.ext e1) (h2b.ext e1)

private theorem schlafliFast_alg_ring (a0 o3 d1a x1a z1a d1b x1b z1b d2a x2a z2a d2b x2b z2b u1 u2 : ℝ) :
    (a0 + o3 * 2) + (-d1a * x1a * z1a + -d1b * x1b * z1b) * u1 * 2 +
      (-d2a * x2a * z2a + -d2b * x2b * z2b) * u2 * 2 =
      a0 + (o3 - (d1a * x1a * z1a + d1b * x1b * z1b) * u1 -
        (d2a * x2a * z2a + d2b * x2b * z2b) * u2) * 2 := by ring

private structure DiffConstsEq (d : DagB) (cG ch0 c4g g0g : Nat) : Prop where
  hcG : NodeEq d cG (fun _ => (1 / 2 : ℝ))
  hch0 : NodeEq d ch0 (fun _ => (63 / 25 : ℝ))
  hc4g : NodeEq d c4g (fun _ => (4 * mm1 / Real.pi) * (1 / 2 : ℝ))
  hg0g : NodeEq d g0g (fun _ => gchi0R * (1 / 2 : ℝ))

private theorem DiffConstsEq.ext {d d' : DagB} (he : DagExt d d') {cG ch0 c4g g0g : Nat}
    (h : DiffConstsEq d cG ch0 c4g g0g) : DiffConstsEq d' cG ch0 c4g g0g :=
  ⟨h.hcG.ext he, h.hch0.ext he, h.hc4g.ext he, h.hg0g.ext he⟩

private theorem schlafliFast_alg_spec (axis : Fin 6) (lmMask : Fin 6 → Bool)
    (dCur : DagB) (C : RestConsts) (cG ch0 c4g g0g : Nat) (P : PairProds) (dxs : Fin 6 → Nat) (acc0 : Nat)
    (hok : DagOK dCur) (hpc : PreludeEq dCur) (hCc : RestConstsEq dCur C)
    (hDc : DiffConstsEq dCur cG ch0 c4g g0g)
    (hPc : PairProdsEq dCur P (fun i x => x i * x i))
    (hdxs : ∀ j : Fin 6, NodeEq dCur (dxs j) (dXPartY j))
    (hacc0 : NodeEq dCur acc0 (fun x => x axis * dXPartY axis x * (1 / 24 : ℝ))) :
    let r := (do
      let mut acc := acc0
      let mut faces : List ((Nat × Nat × Nat) × List Nat) := []
      for k in List.finRange 6 do
        if k != axis then
          let diffC ← buildDiffCFast C cG ch0 c4g g0g lmMask axis k
          match schlafliSlotInfo axis k with
          | none =>
              let dk ← dMul diffC k.val
              let t ← dMul dk idxC2
              acc ← dAdd acc t
          | some (face, dxEdge) =>
              let ndc ← dNeg diffC
              let ndck ← dMul ndc k.val
              let term ← dMul ndck (dxs dxEdge)
              if faces.any (fun (p : (Nat × Nat × Nat) × List Nat) => p.1 == face) then
                faces := faces.map (fun (p : (Nat × Nat × Nat) × List Nat) => if p.1 == face then (p.1, p.2 ++ [term]) else p)
              else
                faces := faces ++ [(face, [term])]
      for (face, terms) in faces do
        match terms with
        | [] => pure ()
        | t0 :: ts =>
            let mut sNum := t0
            for t in ts do
              sNum ← dAdd sNum t
            let (ia, ib, ic) := face
            let u ← buildUpsFast P ia ib ic
            let uInv ← dInv u
            let p1 ← dMul sNum uInv
            let p2 ← dMul p1 idxC2
            acc ← dAdd acc p2
      pure acc) dCur
    DagStep dCur r.1 r.2 (fun x =>
      let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi)
      let dc (k : Fin 6) : ℝ := c k * x axis - c axis * x k
      match axis with
      | 0 => (x 0 * dXPartY 0 x) * (1/24 : ℝ) + (dc 3 * x 3 - (dc 1 * x 1 * dXPartY 2 x + dc 5 * x 5 * dXPartY 4 x) * (upsX (x 0*x 0) (x 1*x 1) (x 5*x 5))⁻¹ - (dc 2 * x 2 * dXPartY 1 x + dc 4 * x 4 * dXPartY 5 x) * (upsX (x 0*x 0) (x 2*x 2) (x 4*x 4))⁻¹) * 2
      | 1 => (x 1 * dXPartY 1 x) * (1/24 : ℝ) + (dc 4 * x 4 - (dc 0 * x 0 * dXPartY 2 x + dc 5 * x 5 * dXPartY 3 x) * (upsX (x 0*x 0) (x 1*x 1) (x 5*x 5))⁻¹ - (dc 2 * x 2 * dXPartY 0 x + dc 3 * x 3 * dXPartY 5 x) * (upsX (x 1*x 1) (x 2*x 2) (x 3*x 3))⁻¹) * 2
      | 2 => (x 2 * dXPartY 2 x) * (1/24 : ℝ) + (dc 5 * x 5 - (dc 0 * x 0 * dXPartY 1 x + dc 4 * x 4 * dXPartY 3 x) * (upsX (x 0*x 0) (x 2*x 2) (x 4*x 4))⁻¹ - (dc 1 * x 1 * dXPartY 0 x + dc 3 * x 3 * dXPartY 4 x) * (upsX (x 1*x 1) (x 2*x 2) (x 3*x 3))⁻¹) * 2
      | 3 => (x 3 * dXPartY 3 x) * (1/24 : ℝ) + (dc 0 * x 0 - (dc 1 * x 1 * dXPartY 5 x + dc 2 * x 2 * dXPartY 4 x) * (upsX (x 1*x 1) (x 2*x 2) (x 3*x 3))⁻¹ - (dc 4 * x 4 * dXPartY 2 x + dc 5 * x 5 * dXPartY 1 x) * (upsX (x 3*x 3) (x 4*x 4) (x 5*x 5))⁻¹) * 2
      | 4 => (x 4 * dXPartY 4 x) * (1/24 : ℝ) + (dc 1 * x 1 - (dc 0 * x 0 * dXPartY 5 x + dc 2 * x 2 * dXPartY 3 x) * (upsX (x 0*x 0) (x 2*x 2) (x 4*x 4))⁻¹ - (dc 3 * x 3 * dXPartY 2 x + dc 5 * x 5 * dXPartY 0 x) * (upsX (x 3*x 3) (x 4*x 4) (x 5*x 5))⁻¹) * 2
      | 5 => (x 5 * dXPartY 5 x) * (1/24 : ℝ) + (dc 2 * x 2 - (dc 0 * x 0 * dXPartY 4 x + dc 1 * x 1 * dXPartY 3 x) * (upsX (x 0*x 0) (x 1*x 1) (x 5*x 5))⁻¹ - (dc 3 * x 3 * dXPartY 1 x + dc 4 * x 4 * dXPartY 0 x) * (upsX (x 3*x 3) (x 4*x 4) (x 5*x 5))⁻¹) * 2) := by
  let dcFun (k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
    (-(1 / 2 : ℝ) * (if lmMask k then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi)) * x axis
    - (-(1 / 2 : ℝ) * (if lmMask axis then gchi0R + x axis * gchi1R else 4 * mm1 / Real.pi)) * x k
  have mkFaceT : ∀ {d0 : DagB} (k dxE : Fin 6), DagOK d0 → PreludeEq d0 → RestConstsEq d0 C →
      DiffConstsEq d0 cG ch0 c4g g0g →
      NodeEq d0 (dxs dxE) (dXPartY dxE) →
      let r := (do let dc ← buildDiffCFast C cG ch0 c4g g0g lmMask axis k; let ndc ← dNeg dc; let ndck ← dMul ndc k.val; dMul ndck (dxs dxE)) d0
      DagStep d0 r.1 r.2 (fun x => -(dcFun k x) * x k * dXPartY dxE x) := by
    intro d0 k dxE ok0 p0 c0 dc0 dx0
    dsimp only
    refine fdag_step_step (buildDiffCFast_spec ok0 p0 c0 dc0.hcG dc0.hch0 dc0.hc4g dc0.hg0g lmMask axis k) fun d1 dc ok1 e1 hdc => ?_
    have p0 := p0.ext e1; have dx0 := dx0.ext e1
    refine fdag_step_step (step_dNeg ok1 p0.hc0 hdc) fun d2 ndc ok2 e2 hndc => ?_
    have p0 := p0.ext e2; have dx0 := dx0.ext e2
    refine fdag_step_step (step_dMul ok2 hndc (p0.hy k)) fun d3 ndck ok3 e3 hndck => ?_
    have dx0 := dx0.ext e3
    exact step_dMul ok3 hndck dx0
  have mkOppT : ∀ {d0 : DagB} (k : Fin 6) (accI : Nat) {fA : (Fin 6 → ℝ) → ℝ},
      DagOK d0 → PreludeEq d0 → RestConstsEq d0 C → DiffConstsEq d0 cG ch0 c4g g0g → NodeEq d0 accI fA →
      let r := (do let dc ← buildDiffCFast C cG ch0 c4g g0g lmMask axis k; let dk ← dMul dc k.val; let t ← dMul dk idxC2; dAdd accI t) d0
      DagStep d0 r.1 r.2 (fun x => fA x + dcFun k x * x k * 2) := by
    intro d0 k accI fA ok0 p0 c0 dc0 ha0
    dsimp only
    refine fdag_step_step (buildDiffCFast_spec ok0 p0 c0 dc0.hcG dc0.hch0 dc0.hc4g dc0.hg0g lmMask axis k) fun d1 dc ok1 e1 hdc => ?_
    have p0 := p0.ext e1; have ha0 := ha0.ext e1
    refine fdag_step_step (step_dMul ok1 hdc (p0.hy k)) fun d2 dk ok2 e2 hdk => ?_
    have p0 := p0.ext e2; have ha0 := ha0.ext e2
    refine fdag_step_step (step_dMul ok2 hdk p0.hc2) fun d3 t ok3 e3 ht => ?_
    have ha0 := ha0.ext e3
    exact step_dAdd ok3 ha0 ht
  have hfr6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [hfr6]
  let body1 : Fin 6 → Nat × List ((Nat × Nat × Nat) × List Nat) → DagM (ForInStep (Nat × List ((Nat × Nat × Nat) × List Nat))) :=
    fun k r => do
      let mut acc := r.1
      let mut faces := r.2
      if k != axis then
        let diffC ← buildDiffCFast C cG ch0 c4g g0g lmMask axis k
        match schlafliSlotInfo axis k with
        | none =>
            let dk ← dMul diffC k.val
            let t ← dMul dk idxC2
            acc ← dAdd acc t
        | some (face, dxEdge) =>
            let ndc ← dNeg diffC
            let ndck ← dMul ndc k.val
            let term ← dMul ndck (dxs dxEdge)
            if faces.any (fun (p : (Nat × Nat × Nat) × List Nat) => p.1 == face) then
              faces := faces.map (fun (p : (Nat × Nat × Nat) × List Nat) => if p.1 == face then (p.1, p.2 ++ [term]) else p)
            else
              faces := faces ++ [(face, [term])]
      pure (ForInStep.yield (acc, faces))
  have step_skip : ∀ (k : Fin 6) (ks : List (Fin 6)) (acc : Nat) (faces : List ((Nat × Nat × Nat) × List Nat)) (d : DagB),
      (k != axis) = false →
      (forIn (k :: ks) (acc, faces) body1) d = (forIn ks (acc, faces) body1) d := by
    intro k ks acc faces d hne
    rw [fdag_forIn_cons]; dsimp only [body1, Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have loop_opp : ∀ {k : Fin 6} {ks : List (Fin 6)} {acc : Nat} {faces : List ((Nat × Nat × Nat) × List Nat)}
      {d : DagB} {fA fOut : (Fin 6 → ℝ) → ℝ},
      (k != axis) = true → schlafliSlotInfo axis k = none →
      DagOK d → PreludeEq d → RestConstsEq d C → DiffConstsEq d cG ch0 c4g g0g → NodeEq d acc fA →
      (∀ d1 a1, DagOK d1 → DagExt d d1 → NodeEq d1 a1 (fun x => fA x + dcFun k x * x k * 2) →
        DagStep d1 (schlafliFastRun2 P ((forIn ks (a1, faces) body1) d1)).1 (schlafliFastRun2 P ((forIn ks (a1, faces) body1) d1)).2 fOut) →
      DagStep d (schlafliFastRun2 P ((forIn (k :: ks) (acc, faces) body1) d)).1 (schlafliFastRun2 P ((forIn (k :: ks) (acc, faces) body1) d)).2 fOut := by
    intro k ks acc faces d fA fOut hne hslot ok0 p0 c0 dc0 ha0 hk
    rw [fdag_forIn_cons]; dsimp only [body1, Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
    simp only [hne, ↓reduceIte, hslot]
    have s := mkOppT k acc ok0 p0 c0 dc0 ha0
    dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure] at s ⊢
    rcases hr : (let r := buildDiffCFast C cG ch0 c4g g0g lmMask axis k d; let r := dMul r.2 k.val r.1; let r := dMul r.2 idxC2 r.1; dAdd acc r.2 r.1) with ⟨d1, a1⟩
    rw [hr] at s
    have hrest := hk d1 a1 s.1 s.2.1 s.2.2.2
    exact ⟨hrest.1, s.2.1.trans hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩
  have loop_face : ∀ {k dxE : Fin 6} {ks : List (Fin 6)} {acc : Nat} {faces : List ((Nat × Nat × Nat) × List Nat)}
      {d : DagB} {face : Nat × Nat × Nat} {fOut : (Fin 6 → ℝ) → ℝ}
      (faces' : Nat → List ((Nat × Nat × Nat) × List Nat)),
      (k != axis) = true → schlafliSlotInfo axis k = some (face, dxE) →
      (∀ t1, (if faces.any (fun (p : (Nat × Nat × Nat) × List Nat) => p.1 == face) then
          faces.map (fun (p : (Nat × Nat × Nat) × List Nat) => if p.1 == face then (p.1, p.2 ++ [t1]) else p)
        else faces ++ [(face, [t1])]) = faces' t1) →
      DagOK d → PreludeEq d → RestConstsEq d C → DiffConstsEq d cG ch0 c4g g0g → NodeEq d (dxs dxE) (dXPartY dxE) →
      (∀ d1 t1, DagOK d1 → DagExt d d1 → NodeEq d1 t1 (fun x => -(dcFun k x) * x k * dXPartY dxE x) →
        DagStep d1 (schlafliFastRun2 P ((forIn ks (acc, faces' t1) body1) d1)).1 (schlafliFastRun2 P ((forIn ks (acc, faces' t1) body1) d1)).2 fOut) →
      DagStep d (schlafliFastRun2 P ((forIn (k :: ks) (acc, faces) body1) d)).1 (schlafliFastRun2 P ((forIn (k :: ks) (acc, faces) body1) d)).2 fOut := by
    intro k dxE ks acc faces d face fOut faces' hne hslot hfaces ok0 p0 c0 dc0 hdx0 hk
    rw [fdag_forIn_cons]; dsimp only [body1, Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
    simp only [hne, ↓reduceIte, hslot]
    have s := mkFaceT k dxE ok0 p0 c0 dc0 hdx0
    dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure] at s ⊢
    rcases hr : (let r := buildDiffCFast C cG ch0 c4g g0g lmMask axis k d; let r := dNeg r.2 r.1; let r := dMul r.2 k.val r.1; dMul r.2 (dxs dxE) r.1) with ⟨d1, t1⟩
    rw [hr] at s
    have hrest := hk d1 t1 s.1 s.2.1 s.2.2.2
    have hf1 := hfaces t1
    by_cases hany : (faces.any (fun (p : (Nat × Nat × Nat) × List Nat) => p.1 == face)) = true
    · simp only [hany, ↓reduceIte] at hf1 ⊢; rw [hf1]
      exact ⟨hrest.1, s.2.1.trans hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩
    · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hf1 ⊢; rw [hf1]
      exact ⟨hrest.1, s.2.1.trans hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩
  change DagStep dCur (schlafliFastRun2 P ((forIn ([0, 1, 2, 3, 4, 5] : List (Fin 6)) (acc0, []) body1) dCur)).1
    (schlafliFastRun2 P ((forIn ([0, 1, 2, 3, 4, 5] : List (Fin 6)) (acc0, []) body1) dCur)).2 _
  fin_cases axis
  · rw [step_skip 0 _ _ _ _ (by decide)]
    refine loop_face (fun t1 => [((0, 1, 5), [t1])]) (by decide) rfl (fun _ => rfl) hok hpc hCc hDc (hdxs 2) fun d1 t1 ok1 e1 ht1 => ?_
    have hpc := hpc.ext e1; have hCc := hCc.ext e1; have hDc := hDc.ext e1; have hPc := hPc.ext e1; have hdxs := fun j => (hdxs j).ext e1; have hacc0 := hacc0.ext e1
    refine loop_face (fun t2 => [((0, 1, 5), [t1]), ((0, 2, 4), [t2])]) (by decide) rfl (fun _ => rfl) ok1 hpc hCc hDc (hdxs 1) fun d2 t2 ok2 e2 ht2 => ?_
    have hpc := hpc.ext e2; have hCc := hCc.ext e2; have hDc := hDc.ext e2; have hPc := hPc.ext e2; have hdxs := fun j => (hdxs j).ext e2; have hacc0 := hacc0.ext e2; have ht1 := ht1.ext e2
    refine loop_opp (by decide) rfl ok2 hpc hCc hDc hacc0 fun d3 a3 ok3 e3 ha3 => ?_
    have hpc := hpc.ext e3; have hCc := hCc.ext e3; have hDc := hDc.ext e3; have hPc := hPc.ext e3; have hdxs := fun j => (hdxs j).ext e3; have ht1 := ht1.ext e3; have ht2 := ht2.ext e3
    refine loop_face (fun t4 => [((0, 1, 5), [t1]), ((0, 2, 4), [t2, t4])]) (by decide) rfl (fun _ => rfl) ok3 hpc hCc hDc (hdxs 5) fun d4 t4 ok4 e4 ht4 => ?_
    have hpc := hpc.ext e4; have hCc := hCc.ext e4; have hDc := hDc.ext e4; have hPc := hPc.ext e4; have hdxs := fun j => (hdxs j).ext e4; have ht1 := ht1.ext e4; have ht2 := ht2.ext e4; have ha3 := ha3.ext e4
    refine loop_face (fun t5 => [((0, 1, 5), [t1, t5]), ((0, 2, 4), [t2, t4])]) (by decide) rfl (fun _ => rfl) ok4 hpc hCc hDc (hdxs 4) fun d5 t5 ok5 e5 ht5 => ?_
    have hpc := hpc.ext e5; have hPc := hPc.ext e5; have ht1 := ht1.ext e5; have ht2 := ht2.ext e5; have ha3 := ha3.ext e5; have ht4 := ht4.ext e5
    rw [fdag_forIn_nil]
    have u := schlafliFast_faces2_step d5 P a3 0 1 5 0 2 4 (by omega) (by omega) t1 t5 t2 t4 [((0, 1, 5), [t1, t5]), ((0, 2, 4), [t2, t4])] rfl _ _ _ _ _ ok5 hpc hPc ha3 ht1 ht5 ht2 ht4
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.congr fun x => schlafliFast_alg_ring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · refine loop_face (fun t0 => [((0, 1, 5), [t0])]) (by decide) rfl (fun _ => rfl) hok hpc hCc hDc (hdxs 2) fun d0 t0 ok0 e0 ht0 => ?_
    have hpc := hpc.ext e0; have hCc := hCc.ext e0; have hDc := hDc.ext e0; have hPc := hPc.ext e0; have hdxs := fun j => (hdxs j).ext e0; have hacc0 := hacc0.ext e0
    rw [step_skip 1 _ _ _ _ (by decide)]
    refine loop_face (fun t2 => [((0, 1, 5), [t0]), ((1, 2, 3), [t2])]) (by decide) rfl (fun _ => rfl) ok0 hpc hCc hDc (hdxs 0) fun d2 t2 ok2 e2 ht2 => ?_
    have hpc := hpc.ext e2; have hCc := hCc.ext e2; have hDc := hDc.ext e2; have hPc := hPc.ext e2; have hdxs := fun j => (hdxs j).ext e2; have hacc0 := hacc0.ext e2; have ht0 := ht0.ext e2
    refine loop_face (fun t3 => [((0, 1, 5), [t0]), ((1, 2, 3), [t2, t3])]) (by decide) rfl (fun _ => rfl) ok2 hpc hCc hDc (hdxs 5) fun d3 t3 ok3 e3 ht3 => ?_
    have hpc := hpc.ext e3; have hCc := hCc.ext e3; have hDc := hDc.ext e3; have hPc := hPc.ext e3; have hdxs := fun j => (hdxs j).ext e3; have hacc0 := hacc0.ext e3; have ht0 := ht0.ext e3; have ht2 := ht2.ext e3
    refine loop_opp (by decide) rfl ok3 hpc hCc hDc hacc0 fun d4 a4 ok4 e4 ha4 => ?_
    have hpc := hpc.ext e4; have hCc := hCc.ext e4; have hDc := hDc.ext e4; have hPc := hPc.ext e4; have hdxs := fun j => (hdxs j).ext e4; have ht0 := ht0.ext e4; have ht2 := ht2.ext e4; have ht3 := ht3.ext e4
    refine loop_face (fun t5 => [((0, 1, 5), [t0, t5]), ((1, 2, 3), [t2, t3])]) (by decide) rfl (fun _ => rfl) ok4 hpc hCc hDc (hdxs 3) fun d5 t5 ok5 e5 ht5 => ?_
    have hpc := hpc.ext e5; have hPc := hPc.ext e5; have ht0 := ht0.ext e5; have ht2 := ht2.ext e5; have ht3 := ht3.ext e5; have ha4 := ha4.ext e5
    rw [fdag_forIn_nil]
    have u := schlafliFast_faces2_step d5 P a4 0 1 5 1 2 3 (by omega) (by omega) t0 t5 t2 t3 [((0, 1, 5), [t0, t5]), ((1, 2, 3), [t2, t3])] rfl _ _ _ _ _ ok5 hpc hPc ha4 ht0 ht5 ht2 ht3
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.congr fun x => schlafliFast_alg_ring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · refine loop_face (fun t0 => [((0, 2, 4), [t0])]) (by decide) rfl (fun _ => rfl) hok hpc hCc hDc (hdxs 1) fun d0 t0 ok0 e0 ht0 => ?_
    have hpc := hpc.ext e0; have hCc := hCc.ext e0; have hDc := hDc.ext e0; have hPc := hPc.ext e0; have hdxs := fun j => (hdxs j).ext e0; have hacc0 := hacc0.ext e0
    refine loop_face (fun t1 => [((0, 2, 4), [t0]), ((1, 2, 3), [t1])]) (by decide) rfl (fun _ => rfl) ok0 hpc hCc hDc (hdxs 0) fun d1 t1 ok1 e1 ht1 => ?_
    have hpc := hpc.ext e1; have hCc := hCc.ext e1; have hDc := hDc.ext e1; have hPc := hPc.ext e1; have hdxs := fun j => (hdxs j).ext e1; have hacc0 := hacc0.ext e1; have ht0 := ht0.ext e1
    rw [step_skip 2 _ _ _ _ (by decide)]
    refine loop_face (fun t3 => [((0, 2, 4), [t0]), ((1, 2, 3), [t1, t3])]) (by decide) rfl (fun _ => rfl) ok1 hpc hCc hDc (hdxs 4) fun d3 t3 ok3 e3 ht3 => ?_
    have hpc := hpc.ext e3; have hCc := hCc.ext e3; have hDc := hDc.ext e3; have hPc := hPc.ext e3; have hdxs := fun j => (hdxs j).ext e3; have hacc0 := hacc0.ext e3; have ht0 := ht0.ext e3; have ht1 := ht1.ext e3
    refine loop_face (fun t4 => [((0, 2, 4), [t0, t4]), ((1, 2, 3), [t1, t3])]) (by decide) rfl (fun _ => rfl) ok3 hpc hCc hDc (hdxs 3) fun d4 t4 ok4 e4 ht4 => ?_
    have hpc := hpc.ext e4; have hCc := hCc.ext e4; have hDc := hDc.ext e4; have hPc := hPc.ext e4; have hacc0 := hacc0.ext e4; have ht0 := ht0.ext e4; have ht1 := ht1.ext e4; have ht3 := ht3.ext e4
    refine loop_opp (by decide) rfl ok4 hpc hCc hDc hacc0 fun d5 a5 ok5 e5 ha5 => ?_
    have hpc := hpc.ext e5; have hPc := hPc.ext e5; have ht0 := ht0.ext e5; have ht1 := ht1.ext e5; have ht3 := ht3.ext e5; have ht4 := ht4.ext e5
    rw [fdag_forIn_nil]
    have u := schlafliFast_faces2_step d5 P a5 0 2 4 1 2 3 (by omega) (by omega) t0 t4 t1 t3 [((0, 2, 4), [t0, t4]), ((1, 2, 3), [t1, t3])] rfl _ _ _ _ _ ok5 hpc hPc ha5 ht0 ht4 ht1 ht3
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.congr fun x => schlafliFast_alg_ring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · refine loop_opp (by decide) rfl hok hpc hCc hDc hacc0 fun d0 a0 ok0 e0 ha0 => ?_
    have hpc := hpc.ext e0; have hCc := hCc.ext e0; have hDc := hDc.ext e0; have hPc := hPc.ext e0; have hdxs := fun j => (hdxs j).ext e0
    refine loop_face (fun t1 => [((1, 2, 3), [t1])]) (by decide) rfl (fun _ => rfl) ok0 hpc hCc hDc (hdxs 5) fun d1 t1 ok1 e1 ht1 => ?_
    have hpc := hpc.ext e1; have hCc := hCc.ext e1; have hDc := hDc.ext e1; have hPc := hPc.ext e1; have hdxs := fun j => (hdxs j).ext e1; have ha0 := ha0.ext e1
    refine loop_face (fun t2 => [((1, 2, 3), [t1, t2])]) (by decide) rfl (fun _ => rfl) ok1 hpc hCc hDc (hdxs 4) fun d2 t2 ok2 e2 ht2 => ?_
    have hpc := hpc.ext e2; have hCc := hCc.ext e2; have hDc := hDc.ext e2; have hPc := hPc.ext e2; have hdxs := fun j => (hdxs j).ext e2; have ha0 := ha0.ext e2; have ht1 := ht1.ext e2
    rw [step_skip 3 _ _ _ _ (by decide)]
    refine loop_face (fun t4 => [((1, 2, 3), [t1, t2]), ((3, 4, 5), [t4])]) (by decide) rfl (fun _ => rfl) ok2 hpc hCc hDc (hdxs 2) fun d4 t4 ok4 e4 ht4 => ?_
    have hpc := hpc.ext e4; have hCc := hCc.ext e4; have hDc := hDc.ext e4; have hPc := hPc.ext e4; have hdxs := fun j => (hdxs j).ext e4; have ha0 := ha0.ext e4; have ht1 := ht1.ext e4; have ht2 := ht2.ext e4
    refine loop_face (fun t5 => [((1, 2, 3), [t1, t2]), ((3, 4, 5), [t4, t5])]) (by decide) rfl (fun _ => rfl) ok4 hpc hCc hDc (hdxs 1) fun d5 t5 ok5 e5 ht5 => ?_
    have hpc := hpc.ext e5; have hPc := hPc.ext e5; have ha0 := ha0.ext e5; have ht1 := ht1.ext e5; have ht2 := ht2.ext e5; have ht4 := ht4.ext e5
    rw [fdag_forIn_nil]
    have u := schlafliFast_faces2_step d5 P a0 1 2 3 3 4 5 (by omega) (by omega) t1 t2 t4 t5 [((1, 2, 3), [t1, t2]), ((3, 4, 5), [t4, t5])] rfl _ _ _ _ _ ok5 hpc hPc ha0 ht1 ht2 ht4 ht5
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.congr fun x => schlafliFast_alg_ring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · refine loop_face (fun t0 => [((0, 2, 4), [t0])]) (by decide) rfl (fun _ => rfl) hok hpc hCc hDc (hdxs 5) fun d0 t0 ok0 e0 ht0 => ?_
    have hpc := hpc.ext e0; have hCc := hCc.ext e0; have hDc := hDc.ext e0; have hPc := hPc.ext e0; have hdxs := fun j => (hdxs j).ext e0; have hacc0 := hacc0.ext e0
    refine loop_opp (by decide) rfl ok0 hpc hCc hDc hacc0 fun d1 a1 ok1 e1 ha1 => ?_
    have hpc := hpc.ext e1; have hCc := hCc.ext e1; have hDc := hDc.ext e1; have hPc := hPc.ext e1; have hdxs := fun j => (hdxs j).ext e1; have ht0 := ht0.ext e1
    refine loop_face (fun t2 => [((0, 2, 4), [t0, t2])]) (by decide) rfl (fun _ => rfl) ok1 hpc hCc hDc (hdxs 3) fun d2 t2 ok2 e2 ht2 => ?_
    have hpc := hpc.ext e2; have hCc := hCc.ext e2; have hDc := hDc.ext e2; have hPc := hPc.ext e2; have hdxs := fun j => (hdxs j).ext e2; have ht0 := ht0.ext e2; have ha1 := ha1.ext e2
    refine loop_face (fun t3 => [((0, 2, 4), [t0, t2]), ((3, 4, 5), [t3])]) (by decide) rfl (fun _ => rfl) ok2 hpc hCc hDc (hdxs 2) fun d3 t3 ok3 e3 ht3 => ?_
    have hpc := hpc.ext e3; have hCc := hCc.ext e3; have hDc := hDc.ext e3; have hPc := hPc.ext e3; have hdxs := fun j => (hdxs j).ext e3; have ht0 := ht0.ext e3; have ha1 := ha1.ext e3; have ht2 := ht2.ext e3
    rw [step_skip 4 _ _ _ _ (by decide)]
    refine loop_face (fun t5 => [((0, 2, 4), [t0, t2]), ((3, 4, 5), [t3, t5])]) (by decide) rfl (fun _ => rfl) ok3 hpc hCc hDc (hdxs 0) fun d5 t5 ok5 e5 ht5 => ?_
    have hpc := hpc.ext e5; have hPc := hPc.ext e5; have ht0 := ht0.ext e5; have ha1 := ha1.ext e5; have ht2 := ht2.ext e5; have ht3 := ht3.ext e5
    rw [fdag_forIn_nil]
    have u := schlafliFast_faces2_step d5 P a1 0 2 4 3 4 5 (by omega) (by omega) t0 t2 t3 t5 [((0, 2, 4), [t0, t2]), ((3, 4, 5), [t3, t5])] rfl _ _ _ _ _ ok5 hpc hPc ha1 ht0 ht2 ht3 ht5
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.congr fun x => schlafliFast_alg_ring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · refine loop_face (fun t0 => [((0, 1, 5), [t0])]) (by decide) rfl (fun _ => rfl) hok hpc hCc hDc (hdxs 4) fun d0 t0 ok0 e0 ht0 => ?_
    have hpc := hpc.ext e0; have hCc := hCc.ext e0; have hDc := hDc.ext e0; have hPc := hPc.ext e0; have hdxs := fun j => (hdxs j).ext e0; have hacc0 := hacc0.ext e0
    refine loop_face (fun t1 => [((0, 1, 5), [t0, t1])]) (by decide) rfl (fun _ => rfl) ok0 hpc hCc hDc (hdxs 3) fun d1 t1 ok1 e1 ht1 => ?_
    have hpc := hpc.ext e1; have hCc := hCc.ext e1; have hDc := hDc.ext e1; have hPc := hPc.ext e1; have hdxs := fun j => (hdxs j).ext e1; have hacc0 := hacc0.ext e1; have ht0 := ht0.ext e1
    refine loop_opp (by decide) rfl ok1 hpc hCc hDc hacc0 fun d2 a2 ok2 e2 ha2 => ?_
    have hpc := hpc.ext e2; have hCc := hCc.ext e2; have hDc := hDc.ext e2; have hPc := hPc.ext e2; have hdxs := fun j => (hdxs j).ext e2; have ht0 := ht0.ext e2; have ht1 := ht1.ext e2
    refine loop_face (fun t3 => [((0, 1, 5), [t0, t1]), ((3, 4, 5), [t3])]) (by decide) rfl (fun _ => rfl) ok2 hpc hCc hDc (hdxs 1) fun d3 t3 ok3 e3 ht3 => ?_
    have hpc := hpc.ext e3; have hCc := hCc.ext e3; have hDc := hDc.ext e3; have hPc := hPc.ext e3; have hdxs := fun j => (hdxs j).ext e3; have ht0 := ht0.ext e3; have ht1 := ht1.ext e3; have ha2 := ha2.ext e3
    refine loop_face (fun t4 => [((0, 1, 5), [t0, t1]), ((3, 4, 5), [t3, t4])]) (by decide) rfl (fun _ => rfl) ok3 hpc hCc hDc (hdxs 0) fun d4 t4 ok4 e4 ht4 => ?_
    have hpc := hpc.ext e4; have hPc := hPc.ext e4; have ht0 := ht0.ext e4; have ht1 := ht1.ext e4; have ha2 := ha2.ext e4; have ht3 := ht3.ext e4
    rw [step_skip 5 _ _ _ _ (by decide), fdag_forIn_nil]
    have u := schlafliFast_faces2_step d4 P a2 0 1 5 3 4 5 (by omega) (by omega) t0 t1 t3 t4 [((0, 1, 5), [t0, t1]), ((3, 4, 5), [t3, t4])] rfl _ _ _ _ _ ok4 hpc hPc ha2 ht0 ht1 ht3 ht4
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.congr fun x => schlafliFast_alg_ring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

theorem mkSchlafliFastAdapter_sound (axis : Fin 6) (lmMask : Fin 6 → Bool) (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hd : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (ht : lmMask axis = true → ∀ x, (tBox root).mem x → dihRatio axis x < 1) :
    (∀ tags sqrts nd, nd ∈ mkSchlafliFastAdapter axis 2 lmMask tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkSchlafliFastAdapter axis 2 lmMask tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkSchlafliFastAdapter axis 2 lmMask tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = schlafliTarget axis lmMask x) := by
  have hbuild : ∀ sm sqrts, sm ≤ 1 →
      let out := runDag (buildSchlafliFastM axis 2 lmMask sm) sqrts
      (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = schlafliTarget axis lmMask x := by
    intro sm sqrts hsm
    suffices hstep : ∃ f, (let r := buildSchlafliFastM axis 2 lmMask sm (DagB.init sqrts);
        DagStep (DagB.init sqrts) r.1 r.2 f) ∧
        ∀ x, (tBox root).mem x → f x = schlafliTarget axis lmMask x by
      obtain ⟨f, hs, hfeq⟩ := hstep
      obtain ⟨hv, ff, fs, hf, hff⟩ := runDag_sound_of_step sqrts hs
      exact ⟨hv, ff, fs, hf, fun x hx => by rw [hff x, hfeq x hx]⟩
    have hd0 := dagInit_ok sqrts; have hp := preludeEq_init sqrts
    have hdx_eq : ∀ (j : Fin 6) (x : Fin 6 → ℝ),
        (let k : Fin 6 := ⟨(j.val + 3) % 6, by omega⟩; let p := restDihPerm k.val
         deltaX4 (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2))
           (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5))) = dXPartY j x := by
      intro j x; fin_cases j
      · dsimp only [Fin.val_mk]; rw [← dXPartY_eq_dX4_0]; simp only [restDihPerm, vec6, deltaX4, Fin.isValue]
      · dsimp only [Fin.val_mk]; rw [← dXPartY_eq_dX4_1]; simp only [restDihPerm, vec6, deltaX4, Fin.isValue]
      · dsimp only [Fin.val_mk]; rw [← dXPartY_eq_dX4_2]; simp only [restDihPerm, vec6, deltaX4, Fin.isValue]
      · dsimp only [Fin.val_mk]; rw [← dXPartY_eq_dX4_3]; simp only [restDihPerm, vec6, deltaX4, Fin.isValue]
      · dsimp only [Fin.val_mk]; rw [← dXPartY_eq_dX4_4]; simp only [restDihPerm, vec6, deltaX4, Fin.isValue]
      · dsimp only [Fin.val_mk]; rw [← dXPartY_eq_dX4_5]; simp only [restDihPerm, vec6, deltaX4, Fin.isValue]
    have htail : ∀ (dCur : DagB) (accIdx : Nat) (fAlg : (Fin 6 → ℝ) → ℝ)
        (C : RestConsts) (dNode dxA cNegG : Nat),
        DagOK dCur → PreludeEq dCur → RestConstsEq dCur C →
        NodeEq dCur accIdx fAlg → accIdx = dCur.len - 1 →
        NodeEq dCur dNode deltaXY →
        NodeEq dCur dxA (fun x => let p := restDihPerm axis.val
          deltaX4 (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2))
            (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5))) →
        NodeEq dCur cNegG (fun _ => -(1 / 2 : ℝ)) →
        let r := (do
          let mut acc := accIdx
          if lmMask axis then
            let sD ← dSqrt dNode
            let twoSD ← dMul idxC2 sD
            let dihA ← buildDihFromDx4 axis.val dxA twoSD sm C.pi2 C.pi4
            let sdDih ← dMul sD dihA
            let gc ← dMul C.gchi1 cNegG
            let t ← dMul sdDih gc
            acc ← dAdd acc t
          pure acc) dCur
        ∃ fOut, DagStep dCur r.1 r.2 fOut ∧
          ∀ x, (tBox root).mem x →
            fOut x = if lmMask axis then fAlg x - Real.sqrt (deltaXY x) * dihYPerm axis x * (gchi1R / 2) else fAlg x := by
      intro dCur accIdx fAlg C dNode dxA cNegG hok hpc hCc hacc htop hdN hdxA hng
      cases hlma : lmMask axis
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
        exact ⟨fAlg, ⟨hok, DagExt.refl dCur, htop, hacc⟩, fun _ _ => rfl⟩
      · simp only [↓reduceIte]
        refine fdag_ex_step (step_dSqrt hok hdN) fun dSD sD okSD eSD hsD => ?_
        have hpc := hpc.ext eSD; have hCc := hCc.ext eSD; have hacc := hacc.ext eSD; have hdxA := hdxA.ext eSD; have hng := hng.ext eSD
        refine fdag_ex_step (step_dMul okSD hpc.hc2 hsD) fun dTwo twoSD okTwo eTwo hTwo => ?_
        have hpc := hpc.ext eTwo; have hCc := hCc.ext eTwo; have hacc := hacc.ext eTwo; have hsD := hsD.ext eTwo; have hdxA := hdxA.ext eTwo; have hng := hng.ext eTwo
        have hpa : NodeEq dTwo axis.val (fun x => x (restDihPerm axis.val 0)) := by
          have : restDihPerm axis.val 0 = axis := by fin_cases axis <;> rfl
          rw [this]; exact hpc.hy axis
        refine fdag_ex_step (buildDihFromDx4_spec okTwo hpc.hc0 hpc.hc1 hpa hdxA hTwo hCc.hpi2 hCc.hpi4 sm) fun dDih dihA okDih eDih hdihA => ?_
        have hCc := hCc.ext eDih; have hacc := hacc.ext eDih; have hsD := hsD.ext eDih; have hng := hng.ext eDih
        refine fdag_ex_step (step_dMul okDih hsD hdihA) fun dSDD sdDih okSDD eSDD hsdDih => ?_
        have hCc := hCc.ext eSDD; have hacc := hacc.ext eSDD; have hng := hng.ext eSDD
        refine fdag_ex_step (step_dMul okSDD hCc.hgchi1 hng) fun dGC gc okGC eGC hgc => ?_
        have hacc := hacc.ext eGC; have hsdDih := hsdDih.ext eGC
        refine fdag_ex_step (step_dMul okGC hsdDih hgc) fun dT tN okT eT htN => ?_
        have hacc := hacc.ext eT
        refine fdag_ex_step_top (step_dAdd okT hacc htN) fun dFin accFin okFin eFin htopFin haccFin => ?_
        dsimp only [Pure.pure, Monad.toApplicative, Applicative.toPure]
        refine ⟨_, ⟨okFin, DagExt.refl dFin, htopFin, haccFin⟩, fun x hx => ?_⟩
        have hmode := dih_mode_eq (t := dihRatio axis x) (sm := sm) (fun _ => ht hlma x hx) (fun h0 h1 => by omega)
        have hdih := dihYPerm_eq_pi2_add_arctan axis x (hpos x hx) (hd x hx)
        dsimp only
        have harg : (let t := -(let p := restDihPerm axis.val; deltaX4 (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2)) (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5))) * (x (restDihPerm axis.val 0) * (2 * Real.sqrt (deltaXY x)))⁻¹
            if sm == 0 then Real.pi / 2 + Real.arctan t
            else if sm == 1 then Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹)
            else (Real.pi / 2 + Real.pi / 4) + Real.arctan ((t - 1) * (1 + t)⁻¹)) = dihYPerm axis x := by
          rw [hdih]; exact hmode
        rw [harg]; ring
    unfold buildSchlafliFastM
    refine fdag_ex_bind fun dC C hC => ?_
    have sC := buildRestConsts_spec hd0 hp; rw [hC] at sC
    refine ⟨sC.2.1, ?_⟩
    have hp := hp.ext sC.2.1; have hCe := sC.2.2
    refine fdag_ex_bind fun dD pD hD => ?_
    have sD := buildDeltaAndDxsFast_spec sC.1 (xs := vec6 6 7 8 9 10 11) (fs := fun i x => x i * x i)
      (fun i => by fin_cases i; exact hp.hx 0; exact hp.hx 1; exact hp.hx 2; exact hp.hx 3; exact hp.hx 4; exact hp.hx 5)
    rw [hD] at sD
    rcases pD with ⟨dNode, dxByDih, dxs, P⟩
    refine ⟨sD.1, ?_⟩
    have hp := hp.ext sD.1; have hCe := hCe.ext sD.1
    have hdNode := sD.2.2.1; have hdxByDih := sD.2.2.2.1; have hdxs := sD.2.2.2.2.1; have hP := sD.2.2.2.2.2
    refine fdag_ex_step (step_dRat sD.2.1 (mkQR 1 2)) fun dG cG ok e hcG => ?_
    have hp := hp.ext e; have hCe := hCe.ext e; have hdNode := hdNode.ext e; have hP := hP.ext e
    have hdxByDih := fun k => (hdxByDih k).ext e; have hdxs := fun k => (hdxs k).ext e
    refine fdag_ex_step (step_dRat ok (mkQR (-1) 2)) fun dNG cNegG ok e hcNegG => ?_
    have hp := hp.ext e; have hCe := hCe.ext e; have hdNode := hdNode.ext e; have hP := hP.ext e; have hcG := hcG.ext e
    have hdxByDih := fun k => (hdxByDih k).ext e; have hdxs := fun k => (hdxs k).ext e
    refine fdag_ex_step (step_dRat ok (mkQR 63 25)) fun dH0 ch0 ok e hch0 => ?_
    have hp := hp.ext e; have hCe := hCe.ext e; have hdNode := hdNode.ext e; have hP := hP.ext e; have hcG := hcG.ext e; have hcNegG := hcNegG.ext e
    have hdxByDih := fun k => (hdxByDih k).ext e; have hdxs := fun k => (hdxs k).ext e
    refine fdag_ex_step (step_dMul ok hCe.hc4mm1 hcG) fun d4g c4g ok e hc4g => ?_
    have hp := hp.ext e; have hCe := hCe.ext e; have hdNode := hdNode.ext e; have hP := hP.ext e; have hcG := hcG.ext e; have hcNegG := hcNegG.ext e; have hch0 := hch0.ext e
    have hdxByDih := fun k => (hdxByDih k).ext e; have hdxs := fun k => (hdxs k).ext e
    refine fdag_ex_step (step_dMul ok hCe.hgchi0 hcG) fun d0g g0g ok e hg0g => ?_
    have hp := hp.ext e; have hCe := hCe.ext e; have hdNode := hdNode.ext e; have hP := hP.ext e; have hcG := hcG.ext e; have hcNegG := hcNegG.ext e; have hch0 := hch0.ext e; have hc4g := hc4g.ext e
    have hdxByDih := fun k => (hdxByDih k).ext e; have hdxs := fun k => (hdxs k).ext e
    refine fdag_ex_step (step_dMul ok (hp.hy axis) (hdxs axis)) fun dYdx ydx ok e hydx => ?_
    have hp := hp.ext e; have hCe := hCe.ext e; have hdNode := hdNode.ext e; have hP := hP.ext e; have hcG := hcG.ext e; have hcNegG := hcNegG.ext e; have hch0 := hch0.ext e; have hc4g := hc4g.ext e; have hg0g := hg0g.ext e
    have hdxByDih := fun k => (hdxByDih k).ext e; have hdxs := fun k => (hdxs k).ext e
    refine fdag_ex_step (step_dRat ok (mkQR 1 24)) fun dG12 cG12 ok e hcG12 => ?_
    have hp := hp.ext e; have hCe := hCe.ext e; have hdNode := hdNode.ext e; have hP := hP.ext e; have hcG := hcG.ext e; have hcNegG := hcNegG.ext e; have hch0 := hch0.ext e; have hc4g := hc4g.ext e; have hg0g := hg0g.ext e; have hydx := hydx.ext e
    have hdxByDih := fun k => (hdxByDih k).ext e; have hdxs := fun k => (hdxs k).ext e
    refine fdag_ex_step (step_dMul ok hydx hcG12) fun dAcc0 acc0 okAcc0 e hacc0 => ?_
    have hp := hp.ext e; have hCe := hCe.ext e; have hdNode := hdNode.ext e; have hP := hP.ext e; have hcG := hcG.ext e; have hcNegG := hcNegG.ext e; have hch0 := hch0.ext e; have hc4g := hc4g.ext e; have hg0g := hg0g.ext e
    have hdxByDih := fun k => (hdxByDih k).ext e; have hdxs := fun k => (hdxs k).ext e
    have hcG' : NodeEq dAcc0 cG (fun _ => (1 / 2 : ℝ)) :=
      hcG.congr fun _ => by rw [qrToQ_mkQR 1 2 (by omega)]; norm_num
    have hch0' : NodeEq dAcc0 ch0 (fun _ => (63 / 25 : ℝ)) :=
      hch0.congr fun _ => by rw [qrToQ_mkQR 63 25 (by omega)]; norm_num
    have hc4g' : NodeEq dAcc0 c4g (fun _ => (4 * mm1 / Real.pi) * (1 / 2 : ℝ)) :=
      hc4g.congr fun _ => by rw [qrToQ_mkQR 1 2 (by omega)]; norm_num
    have hg0g' : NodeEq dAcc0 g0g (fun _ => gchi0R * (1 / 2 : ℝ)) :=
      hg0g.congr fun _ => by rw [qrToQ_mkQR 1 2 (by omega)]; norm_num
    have hdxs0 : ∀ j : Fin 6, NodeEq dAcc0 (dxs j) (dXPartY j) := fun j => (hdxs j).congr (hdx_eq j)
    have hacc0_eq : NodeEq dAcc0 acc0 (fun x => x axis * dXPartY axis x * (1 / 24 : ℝ)) :=
      hacc0.congr fun x => by rw [hdx_eq axis x, qrToQ_mkQR 1 24 (by omega)]; norm_num
    have hDc : DiffConstsEq dAcc0 cG ch0 c4g g0g := ⟨hcG', hch0', hc4g', hg0g'⟩
    have sAlg := schlafliFast_alg_spec axis lmMask dAcc0 C cG ch0 c4g g0g P dxs acc0
      okAcc0 hp hCe hDc hP hdxs0 hacc0_eq
    have dag_ex_bind2 : ∀ {α β : Type} {m1 : DagM α} {m2 : α → DagM β} {k : β → DagM Nat}
        {d0 : DagB} {P : ((Fin 6 → ℝ) → ℝ) → Prop},
        (∀ d2 b, ((m1 >>= fun a => m2 a >>= pure) d0) = (d2, b) →
          DagExt d0 d2 ∧ ∃ f, DagStep d2 (k b d2).1 (k b d2).2 f ∧ P f) →
        ∃ f, DagStep d0 ((m1 >>= fun a => m2 a >>= k) d0).1 ((m1 >>= fun a => m2 a >>= k) d0).2 f ∧ P f := by
      intro α β m1 m2 k d0 P h
      dsimp only [Bind.bind, Monad.toBind]
      rcases h1 : m1 d0 with ⟨d1, a⟩
      rcases h2 : m2 a d1 with ⟨d2, b⟩
      obtain ⟨he, f, hs, hp'⟩ := h d2 b (by
        dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
        rw [h1, h2])
      exact ⟨f, ⟨hs.1, he.trans hs.2.1, hs.2.2.1, hs.2.2.2⟩, hp'⟩
    refine dag_ex_bind2 fun dAlg accAlg hAlg => ?_
    have sAlg' : DagStep dAcc0 (dAlg, accAlg).1 (dAlg, accAlg).2 _ := hAlg ▸ sAlg
    refine ⟨sAlg'.2.1, ?_⟩
    obtain ⟨fOut, sTail, hfOut⟩ := htail dAlg accAlg _ C dNode (dxByDih axis) cNegG
      sAlg'.1 (hp.ext sAlg'.2.1) (hCe.ext sAlg'.2.1) sAlg'.2.2.2 sAlg'.2.2.1
      (hdNode.ext sAlg'.2.1) ((hdxByDih axis).ext sAlg'.2.1)
      ((hcNegG.ext sAlg'.2.1).congr fun _ => by rw [qrToQ_mkQR (-1) 2 (by omega)]; norm_num)
    exact ⟨fOut, sTail, fun x hx => by rw [hfOut x hx]; fin_cases axis <;> rfl⟩
  refine ⟨fun tags sqrts nd hnd => ?_, fun tags sqrts hne => ?_⟩
  · unfold mkSchlafliFastAdapter at hnd
    split at hnd
    · exact (hbuild tags sqrts ‹_›).1 nd hnd
    · simp at hnd
  · unfold mkSchlafliFastAdapter at hne ⊢
    by_cases hsig : tags ≤ 1
    · simp only [hsig, ↓reduceIte]; exact (hbuild tags sqrts hsig).2
    · simp only [hsig, ↓reduceIte] at hne; exact absurd rfl hne

end Kepler.Nli.Masters
