module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Kepler.Text.Fan.Polytope
public import Kepler.Statement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Marchal-Cell Edge Kit and Beta-Bump Potential (`bump.hl`)
-/

namespace Kepler.Text

open Kepler.Geom Set Classical

noncomputable def betaBump (V : Set V3) (e : Set V3) (X : Set V3) : ℝ :=
  let e' := VX V X \ e
  if X ∈ mcellSet V ∧ ¬nullSet X ∧ e ∈ criticalEdgeX V X ∧
      e' ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = e ∨ f = e' ∨ f ∈ subcriticalEdgeX V X then
    bump (radV e) - bump (radV e')
  else 0

namespace BumpP4

private theorem truncateSimplex_eq_take {ul : List V3} {j : ℕ} (h : j + 1 ≤ ul.length) :
    truncateSimplex j ul = ul.take (j + 1) := by
  have hspec : (truncateSimplex j ul).length = j + 1 ∧ initialSublist (truncateSimplex j ul) ul :=
    Classical.epsilon_spec (p := fun vl : List V3 => vl.length = j + 1 ∧ initialSublist vl ul)
      ⟨ul.take (j + 1), by rw [List.length_take]; omega,
       ⟨ul.drop (j + 1), (List.take_append_drop (j + 1) ul).symm⟩⟩
  obtain ⟨t, ht⟩ := hspec.2
  conv_rhs => rw [ht, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem hdtfnfz {V : Set V3} {ul : List V3} {k : ℕ} {X : Set V3}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hX : X = mcell k V ul) (hnull : ¬nullSet X) : VX V X = V ∩ X := by
  have hex : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 :=
    if hk : k < 4 then ⟨(k, ul), by omega, hbar, hX⟩
    else ⟨(4, ul), le_rfl, hbar, hX.trans (by
      simp only [mcell, ite_eq_right (show k ≠ 0 by omega), ite_eq_right (show k ≠ 1 by omega),
        ite_eq_right (show k ≠ 2 by omega), ite_eq_right (show k ≠ 3 by omega)]; rfl)⟩
  have hspec : (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧
      X = mcell (cellParams V X).1 V (cellParams V X).2 := Classical.epsilon_spec hex
  set N := cellParams V X with hN
  obtain ⟨h4, hbar', hX'⟩ := hspec
  have hne : mcell N.1 V N.2 ≠ ∅ := fun hc =>
    hnull (by change MeasureTheory.volume X = 0; rw [hX', hc, MeasureTheory.measure_empty])
  simp only [VX, ite_eq_right hnull, ← hN]
  rw [hX']
  rcases Nat.eq_zero_or_pos N.1 with h0 | h0
  · rw [ite_eq_left h0, h0, LEPJBDJ_0 V N.2 hsat hpack hbar']
  · rw [ite_eq_right (by omega : N.1 ≠ 0), LEPJBDJ V N.2 N.1 hsat hpack hbar' (by omega) h4 hne]

private theorem barV_elV_ne {V : Set V3} {ul : List V3} (hb : barV V 3 ul)
    {i j : ℕ} (hi : i < 4) (hj : j < 4) (hij : i ≠ j) : elV ul i ≠ elV ul j := by
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hij.symm (by omega)).symm
  intro heq
  have hlen : ul.length = 4 := hb.1
  have hsub1 : initialSublist (ul.take j) ul := ⟨ul.drop j, (List.take_append_drop j ul).symm⟩
  have hsub2 : initialSublist (ul.take (j + 1)) ul := ⟨ul.drop (j + 1), (List.take_append_drop (j + 1) ul).symm⟩
  have h1 := hb.2 (ul.take j) ⟨hsub1, by rw [List.length_take]; omega⟩
  have h2 := hb.2 (ul.take (j + 1)) ⟨hsub2, by rw [List.length_take]; omega⟩
  have hS : setOfList (ul.take j) = setOfList (ul.take (j + 1)) := by
    ext x; simp only [setOfList, Set.mem_ofPred_eq, List.take_succ_eq_append_getElem (by omega : j < ul.length),
      List.mem_append, List.mem_singleton]
    refine ⟨Or.inl, fun h => h.elim id fun hxj => ?_⟩
    have hi_mem : ul[i]'(by omega) ∈ ul.take j := by
      rw [List.mem_iff_getElem]; exact ⟨i, by rw [List.length_take]; omega, by simp⟩
    have hel : ul[j]'(by omega) = ul[i]'(by omega) := by
      simpa [elV, List.getElem?_eq_getElem (by omega : i < ul.length),
             List.getElem?_eq_getElem (by omega : j < ul.length)] using heq.symm
    exact hxj ▸ hel ▸ hi_mem
  have hvo : voronoiList V (ul.take j) = voronoiList V (ul.take (j + 1)) := by
    show voronoiSet V (setOfList _) = voronoiSet V (setOfList _); rw [hS]
  have e1 := h1.2.2; have e2 := h2.2.2
  rw [hvo, List.length_take] at e1; rw [List.length_take] at e2; omega

private theorem edgeX_pair_iff {V X s : Set V3} (hvx : VX V X = s) {u v : V3} :
    ({u, v} : Set V3) ∈ edgeX V X ↔ u ≠ v ∧ {u, v} ⊆ s := by
  simp only [edgeX, Set.mem_ofPred_eq, hvx]
  constructor
  · rintro ⟨u', v', hpair, hu', hv', hne'⟩
    have h1 : u = u' ∨ u = v' := by
      have : u ∈ ({u', v'} : Set V3) := hpair ▸ Set.mem_insert u {v}; simpa using this
    have h2 : v = u' ∨ v = v' := by
      have : v ∈ ({u', v'} : Set V3) := hpair ▸ Set.mem_insert_of_mem u (Set.mem_singleton v); simpa using this
    refine ⟨fun huv => ?_, fun x hx => by rcases hx with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> assumption⟩
    subst huv
    have hsub : ({u', v'} : Set V3) ⊆ {u} := hpair ▸ Set.insert_subset_iff.2 ⟨Set.mem_singleton u, Subset.rfl⟩
    exact hne' ((Set.mem_singleton_iff.1 (hsub (by simp))).trans (Set.mem_singleton_iff.1 (hsub (by simp))).symm)
  · rintro ⟨huv, hsub⟩
    exact ⟨u, v, rfl, hsub (by simp), hsub (by simp), huv⟩

private theorem criticalEdgeX_subset_VX {V X e : Set V3} (he : e ∈ criticalEdgeX V X) :
    e ⊆ VX V X := by
  obtain ⟨u, v, rfl, ⟨w, w', heq, hw, hw', -⟩, -, -⟩ := he
  intro x hx
  have hx' : x ∈ ({w, w'} : Set V3) := heq ▸ hx
  rcases hx' with rfl | rfl <;> assumption

theorem set_of_list4_explicit {α : Type} (a b c d : α) :
    setOfList [a, b, c, d] = {a, b, c, d} := by ext; simp [setOfList]

theorem SET_OF_LIST_TRUNCATE_1 (ul : List V3) (h : 2 ≤ ul.length) :
    setOfList (truncateSimplex 1 ul) = {elV ul 0, elV ul 1} := by
  rcases ul with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h
  · simp at h
  · rw [truncateSimplex_eq_take h]; ext; simp [setOfList, elV]

theorem SET_OF_LIST_TRUNCATE_2 (ul : List V3) (h : 3 ≤ ul.length) :
    setOfList (truncateSimplex 2 ul) = {elV ul 0, elV ul 1, elV ul 2} := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · rw [truncateSimplex_eq_take h]; ext; simp [setOfList, elV]

theorem VX_EMPTY (V : Set V3) (vl : List V3) (k : ℕ) (h : nullSet (mcell k V vl)) :
    VX V (mcell k V vl) = ∅ := by simp [VX, h]

theorem RIJRIED (V : Set V3) (vl : List V3) (k : ℕ) (h : nullSet (mcell k V vl)) :
    edgeX V (mcell k V vl) = ∅ := by simp [edgeX, VX_EMPTY V vl k h]

theorem HDTFNFZ_ALT (V : Set V3) (ul : List V3) (k : ℕ) (X : Set V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul)
    (_hX : X = mcell k V ul) (_hn : ¬nullSet X) : VX V X = V ∩ X :=
  hdtfnfz _hs _hp _hb _hX _hn

theorem V_CELL1_SINGLE (V : Set V3) (vl : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 vl) : V ∩ mcell1 V vl ⊆ {hdV vl} := by
  have hdis : mcell1 V vl = mcell 1 V vl := by simp [mcell]
  rw [hdis]
  by_cases h0 : mcell 1 V vl = ∅
  · simp [h0]
  · rw [LEPJBDJ V vl 1 _hs _hp _hb (by omega) (by omega) h0,
        truncateSimplex_eq_take (by have := _hb.1; omega)]
    rcases vl with _ | ⟨a, t⟩
    · have := _hb.1; simp at this
    · simp [setOfList, hdV]

theorem EDGE_IMP_K2 (V : Set V3) (vl : List V3) (k : ℕ) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 vl) (_hk : k ≤ 1) :
    edgeX V (mcell k V vl) = ∅ := by
  by_cases hn : nullSet (mcell k V vl)
  · exact RIJRIED V vl k hn
  · have hne : mcell k V vl ≠ ∅ := fun hc => hn (by rw [hc]; exact MeasureTheory.measure_empty)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : VX V (mcell 0 V vl) = ∅ := by rw [hdtfnfz _hs _hp _hb rfl hn, LEPJBDJ_0 V vl _hs _hp _hb]
      simp [edgeX, h0]
    · have hk1 : k = 1 := by omega
      subst hk1
      have hsub : VX V (mcell 1 V vl) ⊆ {hdV vl} := by
        rw [hdtfnfz _hs _hp _hb rfl hn]
        simpa [mcell] using V_CELL1_SINGLE V vl _hs _hp _hb
      ext e; simp only [edgeX, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, w, rfl, hu, hw, huv⟩
      exact huv ((Set.mem_singleton_iff.1 (hsub hu)).trans (Set.mem_singleton_iff.1 (hsub hw)).symm)

theorem MCELL2_VERTEX (V : Set V3) (ul : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) :
    VX V (mcell2 V ul) ⊆ {elV ul 0, elV ul 1} := by
  rw [show mcell2 V ul = mcell 2 V ul by simp [mcell]]
  by_cases hn : nullSet (mcell 2 V ul)
  · rw [VX_EMPTY V ul 2 hn]; exact Set.empty_subset _
  · have hne : mcell 2 V ul ≠ ∅ := fun hc => hn (by rw [hc]; exact MeasureTheory.measure_empty)
    rw [hdtfnfz _hs _hp _hb rfl hn, LEPJBDJ V ul 2 _hs _hp _hb (by omega) (by omega) hne,
        SET_OF_LIST_TRUNCATE_1 ul (by have := _hb.1; omega)]

theorem MCELL2_EDGE (V : Set V3) (ul : List V3) (e : Set V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) (_he : e ∈ edgeX V (mcell2 V ul)) :
    e = {elV ul 0, elV ul 1} := by
  obtain ⟨u, v, rfl, hu, hv, huv⟩ := _he
  have hsub := MCELL2_VERTEX V ul _hs _hp _hb
  rcases Set.mem_insert_iff.1 (hsub hu) with rfl | hu' <;>
    rcases Set.mem_insert_iff.1 (hsub hv) with rfl | hv'
  · exact absurd rfl huv
  · rw [Set.mem_singleton_iff.1 hv']
  · rw [Set.mem_singleton_iff.1 hu']; ext; simp; tauto
  · exact absurd ((Set.mem_singleton_iff.1 hu').trans (Set.mem_singleton_iff.1 hv').symm) huv

theorem MCELL4 (V : Set V3) (ul : List V3) : mcell4 V ul = mcell 4 V ul := by simp [mcell]
theorem MCELL3 (V : Set V3) (ul : List V3) : mcell3 V ul = mcell 3 V ul := by simp [mcell]
theorem MCELL2 (V : Set V3) (ul : List V3) : mcell2 V ul = mcell 2 V ul := by simp [mcell]
theorem MCELL1 (V : Set V3) (ul : List V3) : mcell1 V ul = mcell 1 V ul := by simp [mcell]

theorem MCELL4_EDGE (V : Set V3) (ul : List V3) (u v : V3) (_hp : Packing V)
    (_hs : saturated V) (_hn : ¬nullSet (mcell4 V ul)) (_hb : barV V 3 ul) :
    ({u, v} : Set V3) ∈ edgeX V (mcell4 V ul) ↔ u ≠ v ∧ {u, v} ⊆ setOfList ul := by
  rw [MCELL4] at _hn ⊢
  have hne : mcell 4 V ul ≠ ∅ := fun hc => _hn (by rw [hc]; exact MeasureTheory.measure_empty)
  have hvx : VX V (mcell 4 V ul) = setOfList ul := by
    rw [hdtfnfz _hs _hp _hb rfl _hn, LEPJBDJ V ul 4 _hs _hp _hb (by omega) (by omega) hne,
        truncateSimplex_eq_take (by have := _hb.1; omega), List.take_of_length_le (by have := _hb.1; omega)]
  exact edgeX_pair_iff hvx

theorem MCELL3_EDGE (V : Set V3) (ul : List V3) (u v : V3) (_hp : Packing V)
    (_hs : saturated V) (_hn : ¬nullSet (mcell3 V ul)) (_hb : barV V 3 ul) :
    ({u, v} : Set V3) ∈ edgeX V (mcell3 V ul) ↔
      u ≠ v ∧ {u, v} ⊆ setOfList (truncateSimplex 2 ul) := by
  rw [MCELL3] at _hn ⊢
  have hne : mcell 3 V ul ≠ ∅ := fun hc => _hn (by rw [hc]; exact MeasureTheory.measure_empty)
  have hvx : VX V (mcell 3 V ul) = setOfList (truncateSimplex 2 ul) := by
    rw [hdtfnfz _hs _hp _hb rfl _hn, LEPJBDJ V ul 3 _hs _hp _hb (by omega) (by omega) hne]
  exact edgeX_pair_iff hvx

theorem MCELL_EDGE (V : Set V3) (ul : List V3) (k : ℕ) (e : Set V3) (_hk : k < 4)
    (_hp : Packing V) (_hs : saturated V) (_hn : ¬nullSet (mcell k V ul))
    (_hb : barV V 3 ul) (_he : e ∈ edgeX V (mcell k V ul)) :
    e ⊆ setOfList (truncateSimplex 2 ul) := by
  have hne : mcell k V ul ≠ ∅ := fun hc => _hn (by rw [hc]; exact MeasureTheory.measure_empty)
  obtain ⟨p, q, rfl, hp, hq, -⟩ := _he
  rw [hdtfnfz _hs _hp _hb rfl _hn] at hp hq
  have hsub : V ∩ mcell k V ul ⊆ setOfList (truncateSimplex 2 ul) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [LEPJBDJ_0 V ul _hs _hp _hb]; exact Set.empty_subset _
    · rw [LEPJBDJ V ul k _hs _hp _hb hk (by omega) hne,
          truncateSimplex_eq_take (by have := _hb.1; omega),
          truncateSimplex_eq_take (by have := _hb.1; omega)]
      have htake : ul.take (k - 1 + 1) = (ul.take 3).take (k - 1 + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      intro z hz; exact List.mem_of_mem_take (htake ▸ hz)
  exact Set.insert_subset_iff.2 ⟨hsub hp, Set.singleton_subset_iff.2 (hsub hq)⟩

theorem DIFF_EDGEX (V : Set V3) (X : Set V3) (ul : List V3) (k : ℕ) (e : Set V3)
    (_hk : k < 4) (_hp : Packing V) (_hs : saturated V) (_hX : X = mcell k V ul)
    (_hn : ¬nullSet X) (_hb : barV V 3 ul) (_he : e ∈ edgeX V X) :
    VX V X \ e ∉ edgeX V X := by
  subst _hX; intro hcon
  have hE := MCELL_EDGE V ul k e _hk _hp _hs _hn _hb _he
  have hE' := MCELL_EDGE V ul k _ _hk _hp _hs _hn _hb hcon
  obtain ⟨p, q, rfl, -, -, hpq⟩ := _he
  obtain ⟨p', q', heq', -, -, hpq'⟩ := hcon
  have hp'd : p' ∉ ({p, q} : Set V3) := (heq' ▸ Set.mem_insert p' {q'} : p' ∈ VX V _ \ {p, q}).2
  have hq'd : q' ∉ ({p, q} : Set V3) := (heq' ▸ Set.mem_insert_of_mem p' rfl : q' ∈ VX V _ \ {p, q}).2
  have hsub : ({p, q, p', q'} : Set V3) ⊆ {elV ul 0, elV ul 1, elV ul 2} := by
    rw [← SET_OF_LIST_TRUNCATE_2 ul (by have := _hb.1; omega)]
    rintro z (rfl | rfl | rfl | rfl)
    · exact hE (by simp)
    · exact hE (by simp)
    · exact hE' (heq' ▸ by simp)
    · exact hE' (heq' ▸ by simp)
  have h4 : ({p, q, p', q'} : Set V3).ncard = 4 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp'd hq'd
    rw [Set.ncard_insert_of_notMem (by simp [hpq, Ne.symm hp'd.1, Ne.symm hq'd.1]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [Ne.symm hp'd.2, Ne.symm hq'd.2]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [hpq']) (Set.toFinite _), Set.ncard_singleton]
  have h3 : ({elV ul 0, elV ul 1, elV ul 2} : Set V3).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [barV_elV_ne _hb (by omega) (by omega) (by omega : 0 ≠ 1),
          barV_elV_ne _hb (by omega) (by omega) (by omega : 0 ≠ 2)]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [barV_elV_ne _hb (by omega) (by omega) (by omega : 1 ≠ 2)]) (Set.toFinite _),
        Set.ncard_singleton]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

theorem MCELL_BUMP_0 (V : Set V3) (ul : List V3) (e : Set V3) (k : ℕ)
    (_hk : k < 4) (_hp : Packing V) (_hs : saturated V) (_hb : barV V 3 ul)
    (_hn : ¬nullSet (mcell k V ul)) : betaBump V e (mcell k V ul) = 0 := by
  simp only [betaBump]
  refine ite_eq_right fun ⟨_, _, ⟨_, _, _, hxe, _, _⟩, ⟨_, _, _, hxe', _, _⟩, _⟩ =>
    DIFF_EDGEX V _ ul k e _hk _hp _hs rfl _hn _hb hxe hxe'

theorem BETA_BUMP_INVOLUTION (V : Set V3) (X : Set V3) (r : Set V3 → Set V3)
    (e : Set V3) (_hs : saturated V) (_hp : Packing V) (_hm : X ∈ mcellSet V)
    (_he : e ∈ criticalEdgeX V X) (hr : (fun e => VX V X \ e) = r) :
    r (r e) = e := by
  subst hr; have hsub := criticalEdgeX_subset_VX _he
  ext x; simp only [Set.mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => by_contra fun hc => h2 ⟨h1, hc⟩, fun hx => ⟨hsub hx, fun h => h.2 hx⟩⟩

theorem BETA_BUMP_INVOLUTION_CRITICAL (V : Set V3) (X : Set V3)
    (r : Set V3 → Set V3) (e : Set V3) (_hs : saturated V) (_hp : Packing V)
    (_hm : X ∈ mcellSet V) (_he : e ∈ criticalEdgeX V X)
    (_hb : betaBump V e X ≠ 0) (hr : (fun e => VX V X \ e) = r) :
    r e ∈ criticalEdgeX V X := by
  subst hr; by_contra hc; simp only [betaBump] at _hb
  exact _hb (ite_eq_right fun h => hc h.2.2.2.1)

theorem BETA_BUMP_INVOLUTION_NEG (V : Set V3) (X : Set V3) (r : Set V3 → Set V3)
    (e : Set V3) (_hs : saturated V) (_hp : Packing V) (_hm : X ∈ mcellSet V)
    (_he : e ∈ criticalEdgeX V X) (_hb : betaBump V e X ≠ 0)
    (hr : (fun e => VX V X \ e) = r) :
    betaBump V (r e) X = -betaBump V e X := by
  have hinv := BETA_BUMP_INVOLUTION V X r e _hs _hp _hm _he hr
  subst hr
  have hcond : X ∈ mcellSet V ∧ ¬nullSet X ∧ e ∈ criticalEdgeX V X ∧
      VX V X \ e ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = e ∨ f = VX V X \ e ∨ f ∈ subcriticalEdgeX V X := by
    by_contra hc; simp only [betaBump] at _hb; exact _hb (ite_eq_right hc)
  have hc2 : X ∈ mcellSet V ∧ ¬nullSet X ∧ VX V X \ e ∈ criticalEdgeX V X ∧
      e ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = VX V X \ e ∨ f = e ∨ f ∈ subcriticalEdgeX V X :=
    ⟨hcond.1, hcond.2.1, hcond.2.2.2.1, hcond.2.2.1, fun f hf => by
      rcases hcond.2.2.2.2 f hf with h | h | h <;> tauto⟩
  simp only [betaBump, hinv, ite_eq_left hc2, ite_eq_left hcond]; ring

theorem SUM_BETA_BUMP_LEMMA (V : Set V3) (X : Set V3) (_hs : saturated V)
    (_hp : Packing V) (_hm : X ∈ mcellSet V) :
    setSum {e | e ∈ criticalEdgeX V X} (fun e => betaBump V e X) = 0 := by
  let r : Set V3 → Set V3 := fun e => VX V X \ e
  have hfinVX : (VX V X).Finite := by
    simp only [VX]; split_ifs
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact Set.Finite.ofFinset (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset
        (fun _ => by simp [setOfList])
  have hfinE : (edgeX V X).Finite :=
    ((hfinVX.prod hfinVX).image fun p : V3 × V3 => ({p.1, p.2} : Set V3)).subset
      fun _ ⟨u, v, heq, hu, hv, _⟩ => ⟨(u, v), ⟨hu, hv⟩, heq.symm⟩
  have hfin : {e : Set V3 | e ∈ criticalEdgeX V X}.Finite :=
    hfinE.subset fun _ ⟨_, _, _, hxe, _, _⟩ => hxe
  set F := hfin.toFinset.filter fun e => betaBump V e X ≠ 0
  have hsplit : ∑ e ∈ hfin.toFinset, betaBump V e X = ∑ e ∈ F, betaBump V e X := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun e _ => by by_cases h : betaBump V e X = 0 <;> simp [h]
  have hcrit : ∀ e ∈ F, e ∈ criticalEdgeX V X := fun e he => by simpa using (Finset.mem_filter.1 he).1
  have hne0 : ∀ e ∈ F, betaBump V e X ≠ 0 := fun e he => (Finset.mem_filter.1 he).2
  have hneg : ∀ e ∈ F, betaBump V (r e) X = -betaBump V e X := fun e he =>
    BETA_BUMP_INVOLUTION_NEG V X r e _hs _hp _hm (hcrit e he) (hne0 e he) rfl
  have hmaps : ∀ e ∈ F, r e ∈ F := fun e he =>
    Finset.mem_filter.2 ⟨by simpa using BETA_BUMP_INVOLUTION_CRITICAL V X r e _hs _hp _hm (hcrit e he) (hne0 e he) rfl,
      fun h0 => hne0 e he (by linarith [hneg e he])⟩
  have hinv : ∀ e ∈ F, r (r e) = e := fun e he =>
    BETA_BUMP_INVOLUTION V X r e _hs _hp _hm (hcrit e he) rfl
  have hsum_neg : ∑ e ∈ F, betaBump V e X = -∑ e ∈ F, betaBump V e X := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_bij (fun e _ => r e) hmaps
      (fun a ha b hb hab => by rw [← hinv a ha, ← hinv b hb, hab])
      (fun b hb => ⟨r b, hmaps b hb, hinv b hb⟩)
      (fun e he => by linarith [hneg e he])
  rw [setSum, dite_eq_left hfin, hsplit]; linarith

theorem CRITICAL_EDGEX_BOUND :
    ∃ c1 : ℝ, ∀ (V : Set V3) (X : Set V3) (e : Set V3),
      e ∈ criticalEdgeX V X → abs (radV e - h0) ≤ c1 := by
  refine ⟨max |hminus - h0| |hplus - h0|, fun V X e he => ?_⟩
  obtain ⟨u, v, rfl, -, hlo, hhi⟩ := he
  have hlr : hl [u, v] = radV ({u, v} : Set V3) := congrArg radV (by ext; simp [setOfList])
  rw [hlr] at hlo hhi
  rw [abs_le]; constructor
  · linarith [le_max_left |hminus - h0| |hplus - h0|, neg_le_abs (hminus - h0)]
  · linarith [le_max_right |hminus - h0| |hplus - h0|, le_abs_self (hplus - h0)]

theorem ABS_BUMP (h c1 : ℝ) (hc : abs (h - h0) ≤ c1) :
    abs (bump h) ≤ abs 0.005 * (1 + c1 ^ 2 / abs ((hplus - h0) ^ 2)) := by
  have hsq : |h - h0| ^ 2 ≤ c1 ^ 2 := by nlinarith [abs_nonneg (h - h0)]
  have h1 : |1 - (h - h0) ^ 2 / (hplus - h0) ^ 2| ≤ 1 + c1 ^ 2 / |(hplus - h0) ^ 2| := by
    have hq : |(h - h0) ^ 2 / (hplus - h0) ^ 2| ≤ c1 ^ 2 / |(hplus - h0) ^ 2| := by
      rw [abs_div, abs_pow]; exact div_le_div_of_nonneg_right hsq (abs_nonneg _)
    exact (abs_sub _ _).trans (by simpa using add_le_add_left hq 1)
  rw [bump, abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem BOUND_BETA_BUMP :
    ∃ c : ℝ, ∀ (V : Set V3) (X : Set V3) (e : Set V3), saturated V → Packing V →
      X ∈ mcellSet V → e ∈ criticalEdgeX V X → betaBump V e X ≤ c := by
  obtain ⟨c1, hc1⟩ := CRITICAL_EDGEX_BOUND
  let B := |0.005| * (1 + c1 ^ 2 / |(hplus - h0) ^ 2|)
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) (by positivity)
  refine ⟨2 * B, fun V X e _ _ _ he => ?_⟩
  simp only [betaBump]; split_ifs with hcond
  · have h1 : |bump (radV e)| ≤ B := ABS_BUMP (radV e) c1 (hc1 V X e he)
    have h2 : |bump (radV (VX V X \ e))| ≤ B := ABS_BUMP (radV (VX V X \ e)) c1 (hc1 V X _ hcond.2.2.2.1)
    linarith [le_abs_self (bump (radV e)), neg_le_abs (bump (radV (VX V X \ e)))]
  · linarith

end BumpP4

end Kepler.Text
