module

public import Kepler.Text.Packing.Tskajxy.SolidTriangle
public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.Symmetry
public import Kepler.Text.Packing.MarchalCells.Measurability
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Packing.MarchalCells.EventuallyRadial
public import Kepler.Text.Packing.MarchalCells.NullBoundary
public import Kepler.Text.Packing.MarchalCells.GammaXBounds
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Local.DihedralBridge
public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.GaussBonnet.PolyCutHelpers
public import Kepler.Geom.SimplexVolume
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# TSKAJXY 4-Cell Dihedral, Solid Angle, and `gammaX` Identities

Proves `cellParamsD` uniqueness (`MCELL_CELL_PARAMETERS_D_EXIST`, `MCELL_PARAM_D_UL`),
the dihedral identity `DIHX_DIH_Y_lemma`, the 4-cell solid-angle formula
`SOL_SOL_Y_EXPLICIT`, and the 4-cell Marchal functional identity `gammaX_gamm4fgcy`.
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## `k = 4` cell utilities, `cellParamsD` uniqueness, and permutation witnesses -/

private theorem p20k_ne_empty {X : Set V3} (hn : ¬ nullSet X) : X ≠ ∅ :=
  fun h => hn (h ▸ measure_empty)

private theorem p20k_mcell_ge4 {i : ℕ} {V : Set V3} {ul : List V3} (hi : 4 ≤ i) :
    mcell i V ul = mcell 4 V ul :=
  (MCELL_EXPLICIT i V ul).2.2.2.2 hi

private theorem p20k_mcell4_hull {V : Set V3} {ul : List V3} (hne : mcell 4 V ul ≠ ∅) :
    mcell 4 V ul = convexHull ℝ (ul.toFinset : Set V3) := by
  have hexp : mcell 4 V ul =
      if hl ul < Real.sqrt 2 then convexHull ℝ (ul.toFinset : Set V3) else (∅ : Set V3) := rfl
  rw [hexp] at hne ⊢
  split_ifs at hne ⊢
  · rfl
  · exact absurd rfl hne

theorem p20k_barV_distinct {V : Set V3} {x0 x1 x2 x3 : V3}
    (hb : barV V 3 [x0, x1, x2, x3]) :
    x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 := by
  have h0 : affDim (voronoiList V [x0]) + 1 = 4 := (hb.2 [x0] ⟨⟨[x1, x2, x3], rfl⟩, by simp⟩).2.2
  have h1 : affDim (voronoiList V [x0, x1]) + 2 = 4 := (hb.2 [x0, x1] ⟨⟨[x2, x3], rfl⟩, by simp⟩).2.2
  have h2 : affDim (voronoiList V [x0, x1, x2]) + 3 = 4 := (hb.2 [x0, x1, x2] ⟨⟨[x3], rfl⟩, by simp⟩).2.2
  have h3 : affDim (voronoiList V [x0, x1, x2, x3]) + 4 = 4 := (hb.2 _ ⟨⟨[], rfl⟩, by simp⟩).2.2
  have contra : ∀ {ul vm : List V3} {m : ℤ}, affDim (voronoiList V ul) + (m + 1) = 4 →
      affDim (voronoiList V vm) + m = 4 →
      (ul.toFinset : Set V3) = (vm.toFinset : Set V3) → False := fun {ul vm _} hu hv hs => by
    have : voronoiList V ul = voronoiList V vm := congrArg (voronoiSet V) hs
    rw [this] at hu; omega
  refine ⟨fun h => contra h1 h0 (by subst h; ext z; simp),
    fun h => contra h2 h1 (by subst h; ext z; simp; tauto),
    fun h => contra h3 h2 (by subst h; ext z; simp; tauto),
    fun h => contra h2 h1 (by subst h; ext z; simp),
    fun h => contra h3 h2 (by subst h; ext z; simp; tauto),
    fun h => contra h3 h2 (by subst h; ext z; simp)⟩

private theorem p20k_VX_m4 (V : Set V3) (wl : List V3)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 wl)
    (hnull : ¬ nullSet (mcell 4 V wl)) :
    VX V (mcell 4 V wl) = (wl.toFinset : Set V3) := by
  rw [HDTFNFZ (v := 0) hs hp hb rfl hnull,
    LEPJBDJ V wl 4 hs hp hb (by omega) le_rfl (p20k_ne_empty hnull),
    TRUNCATE_SIMPLEX_REFL 3 wl hb.1]

/-- Swapping any two indices `i, j < 4` preserves `barV V 3` and `mcell 4`. -/
private theorem p20k_swap_wit {V : Set V3} {ul : List V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) (hne : mcell 4 V ul ≠ ∅)
    {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    barV V 3 (leftActionList (Equiv.swap i j) ul) ∧
      mcell 4 V (leftActionList (Equiv.swap i j) ul) = mcell 4 V ul := by
  have hfix : ∀ k : ℕ, 4 ≤ k → Equiv.swap i j k = k := fun k hk =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hperm : permutes (Equiv.swap i j) (Set.Icc 0 3) := fun k => by
    simp only [Set.mem_Icc, Nat.zero_le, true_and]
    rcases Nat.lt_or_ge k 4 with hk | hk
    · refine ⟨fun _ => ?_, fun _ => by omega⟩
      by_cases hki : k = i
      · subst hki; rw [Equiv.swap_apply_left]; omega
      · by_cases hkj : k = j
        · subst hkj; rw [Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]; omega
    · rw [hfix k hk]
  exact ⟨QZKSYKG1 hs hp hb (by simp) hne hperm hfix rfl,
    RVFXZBU (by simp) hs hp hb hperm hfix⟩

private theorem p20k_swap01 {V : Set V3} {a b c d : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [a, b, c, d])
    (hne : mcell 4 V [a, b, c, d] ≠ ∅) :
    barV V 3 [b, a, c, d] ∧ mcell 4 V [b, a, c, d] = mcell 4 V [a, b, c, d] := by
  simpa [leftActionList, List.range_succ, Equiv.swap_apply_def] using
    p20k_swap_wit hs hp hb hne (i := 0) (j := 1) (by omega) (by omega)

private theorem p20k_swap12 {V : Set V3} {a b c d : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [a, b, c, d])
    (hne : mcell 4 V [a, b, c, d] ≠ ∅) :
    barV V 3 [a, c, b, d] ∧ mcell 4 V [a, c, b, d] = mcell 4 V [a, b, c, d] := by
  simpa [leftActionList, List.range_succ, Equiv.swap_apply_def] using
    p20k_swap_wit hs hp hb hne (i := 1) (j := 2) (by omega) (by omega)

private theorem p20k_swap23 {V : Set V3} {a b c d : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [a, b, c, d])
    (hne : mcell 4 V [a, b, c, d] ≠ ∅) :
    barV V 3 [a, b, d, c] ∧ mcell 4 V [a, b, d, c] = mcell 4 V [a, b, c, d] := by
  simpa [leftActionList, List.range_succ, Equiv.swap_apply_def] using
    p20k_swap_wit hs hp hb hne (i := 2) (j := 3) (by omega) (by omega)

private theorem p20k_swap02 {V : Set V3} {a b c d : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [a, b, c, d])
    (hne : mcell 4 V [a, b, c, d] ≠ ∅) :
    barV V 3 [c, b, a, d] ∧ mcell 4 V [c, b, a, d] = mcell 4 V [a, b, c, d] := by
  simpa [leftActionList, List.range_succ, Equiv.swap_apply_def] using
    p20k_swap_wit hs hp hb hne (i := 0) (j := 2) (by omega) (by omega)

private theorem p20k_swap13 {V : Set V3} {a b c d : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [a, b, c, d])
    (hne : mcell 4 V [a, b, c, d] ≠ ∅) :
    barV V 3 [a, d, c, b] ∧ mcell 4 V [a, d, c, b] = mcell 4 V [a, b, c, d] := by
  simpa [leftActionList, List.range_succ, Equiv.swap_apply_def] using
    p20k_swap_wit hs hp hb hne (i := 1) (j := 3) (by omega) (by omega)

/-- Composed witness builders for the 6 edges of `[u0, u1, u2, u3]`. -/
private theorem p20k_wit_step {V : Set V3} {ul vl : List V3} {X : Set V3}
    (h1 : barV V 3 ul ∧ mcell 4 V ul = X)
    (hstep : barV V 3 ul → mcell 4 V ul ≠ ∅ → barV V 3 vl ∧ mcell 4 V vl = mcell 4 V ul)
    (hne : X ≠ ∅) : barV V 3 vl ∧ mcell 4 V vl = X := by
  have h2 := hstep h1.1 (h1.2 ▸ hne)
  exact ⟨h2.1, h2.2.trans h1.2⟩

private theorem p20k_cellParamsD_spec {V X : Set V3} {ul vl : List V3} {k : ℕ}
    (hk : k ≤ 4) (hX : X = mcell k V ul) (hb : barV V 3 ul) (his : initialSublist vl ul) :
    (cellParamsD V X vl).1 ≤ 4 ∧ barV V 3 (cellParamsD V X vl).2 ∧
      X = mcell (cellParamsD V X vl).1 V (cellParamsD V X vl).2 ∧
      initialSublist vl (cellParamsD V X vl).2 :=
  Classical.epsilon_spec (p := fun p : ℕ × List V3 =>
    p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧ initialSublist vl p.2) ⟨(k, ul), hk, hb, hX, his⟩

theorem MCELL_CELL_PARAMETERS_D_EXIST (V : Set V3) (ul vl : List V3) (k : ℕ) (X : Set V3)
    (hk : k ≤ 4) (hp : Packing V) (hs : saturated V) (hX : X = mcell k V ul)
    (hb : barV V 3 ul) (his : initialSublist vl ul) (hn : ¬nullSet X) :
    (cellParamsD V X vl).1 = k := by
  have heps := p20k_cellParamsD_spec hk hX hb his
  exact (AJRIPQN V (cellParamsD V X vl).2 ul (cellParamsD V X vl).1 k hs hp heps.2.1 hb
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; have := heps.1; omega)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)
    (by rw [← heps.2.2.1, ← hX, Set.inter_self]; exact hn)).1

theorem MCELL_PARAM_D_UL (V : Set V3) (ul ul' vl : List V3) (X : Set V3) (k : ℕ)
    (hk : k ≤ 4) (hp : Packing V) (hs : saturated V) (hX : X = mcell k V ul)
    (hb : barV V 3 ul) (hn : ¬nullSet X) (his : initialSublist ul' ul)
    (hvl : vl = (cellParamsD V X ul').2) :
    X = mcell k V vl ∧ barV V 3 vl ∧ initialSublist ul' vl := by
  have heps := p20k_cellParamsD_spec hk hX hb his
  subst hvl
  have hAj := AJRIPQN V ul (cellParamsD V X ul').2 k (cellParamsD V X ul').1 hs hp hb heps.2.1
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; have := heps.1; omega)
    (by rw [← heps.2.2.1, ← hX, Set.inter_self]; exact hn)
  exact ⟨by rw [hAj.1, ← hAj.2, ← hX], heps.2.1, heps.2.2.2⟩

private theorem p20k_dihX_m4 (V X : Set V3)
    (hp : Packing V) (hs : saturated V) (hn : ¬ nullSet X)
    (a b c d : V3) (hbarW : barV V 3 [a, b, c, d]) (hmW : mcell 4 V [a, b, c, d] = X) :
    dihX V X (a, b) = dihV a b c d := by
  have hVXw : VX V X = ({a, b, c, d} : Set V3) := by
    rw [← hmW, p20k_VX_m4 V [a, b, c, d] hp hs hbarW (hmW.symm ▸ hn)]
    ext z; simp
  have heps := p20k_cellParamsD_spec (vl := [a, b]) le_rfl hmW.symm hbarW ⟨[c, d], rfl⟩
  have hq1 : (cellParamsD V X [a, b]).1 = 4 :=
    MCELL_CELL_PARAMETERS_D_EXIST V [a, b, c, d] [a, b] 4 X le_rfl hp hs hmW.symm hbarW ⟨[c, d], rfl⟩ hn
  have hXw : X = mcell 4 V (cellParamsD V X [a, b]).2 := hq1 ▸ heps.2.2.1
  have hseteq : ((cellParamsD V X [a, b]).2.toFinset : Set V3) = ({a, b, c, d} : Set V3) := by
    rw [← p20k_VX_m4 V _ hp hs heps.2.1 (hXw ▸ hn), ← hXw, hVXw]
  rw [dihX]; simp only [hn, ↓reduceIte, hq1, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide]
  obtain ⟨yl, hy⟩ := heps.2.2.2
  have hbar := heps.2.1
  rcases yl with _ | ⟨v, _ | ⟨w, _ | _⟩⟩
  · rw [hy] at hbar; simp [barV] at hbar
  · rw [hy] at hbar; simp [barV] at hbar
  · rw [hy] at hbar hseteq
    have hdistW := p20k_barV_distinct hbar
    have hvin : v ∈ ({a, b, c, d} : Set V3) := hseteq ▸ (by simp : v ∈ ([a, b, v, w].toFinset : Set V3))
    have hwin : w ∈ ({a, b, c, d} : Set V3) := hseteq ▸ (by simp : w ∈ ([a, b, v, w].toFinset : Set V3))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvin hwin
    have hvcd : v = c ∨ v = d := by
      rcases hvin with h | h | h | h
      · exact absurd h.symm hdistW.2.1
      · exact absurd h.symm hdistW.2.2.2.1
      · exact Or.inl h
      · exact Or.inr h
    have hwcd : w = c ∨ w = d := by
      rcases hwin with h | h | h | h
      · exact absurd h.symm hdistW.2.2.1
      · exact absurd h.symm hdistW.2.2.2.2.1
      · exact Or.inl h
      · exact Or.inr h
    rcases hvcd with rfl | rfl <;> rcases hwcd with rfl | rfl
    · exact absurd rfl hdistW.2.2.2.2.2
    · rw [hy]; rfl
    · rw [hy]; exact (DIHV_SYM_2 _ _ _ _).symm
    · exact absurd rfl hdistW.2.2.2.2.2
  · rw [hy] at hbar; have hl := hbar.1; simp at hl

/-! ## Pair algebra, `dihX` swap, and `setSum` helpers -/

theorem p20k_pair_eq_pair {u v w z : V3} (huv : u ≠ v)
    (h : ({u, v} : Set V3) = {w, z}) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
  have hu : u = w ∨ u = z := by simpa using (Set.ext_iff.mp h u).mp (Or.inl rfl)
  have hv : v = w ∨ v = z := by simpa using (Set.ext_iff.mp h v).mp (Or.inr rfl)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl huv

private theorem p20k_pair_ne_sh1 {u v w : V3} (huv : u ≠ v) (huw : u ≠ w) (h : v ≠ w) :
    ({u, v} : Set V3) ≠ ({u, w} : Set V3) := fun hEq =>
  (p20k_pair_eq_pair huv hEq).elim (fun e => h e.2) (fun e => huw e.1)

theorem p20k_pair_ne_gen {u v w z : V3} (huv : u ≠ v) (h1 : u ≠ w) (h2 : u ≠ z) :
    ({u, v} : Set V3) ≠ ({w, z} : Set V3) := fun hEq =>
  (p20k_pair_eq_pair huv hEq).elim (fun e => h1 e.1) (fun e => h2 e.1)

theorem p20k_pair_ne_gen2 {u v w z : V3} (huv : u ≠ v) (h3 : v ≠ w) (h4 : v ≠ z) :
    ({u, v} : Set V3) ≠ ({w, z} : Set V3) := fun hEq =>
  (p20k_pair_eq_pair huv hEq).elim (fun e => h4 e.2) (fun e => h3 e.2)

private theorem p20k_dihX_swap (V X : Set V3) (a b c d : V3)
    (hp : Packing V) (hs : saturated V) (hn : ¬ nullSet X)
    (hb : barV V 3 [a, b, c, d]) (hX : mcell 4 V [a, b, c, d] = X) :
    dihX V X (b, a) = dihX V X (a, b) := by
  have hfw := p20k_dihX_m4 V X hp hs hn a b c d hb hX
  obtain ⟨hbarR, hmR⟩ := p20k_swap01 hs hp hb (hX ▸ p20k_ne_empty hn)
  rw [p20k_dihX_m4 V X hp hs hn b a c d hbarR (hmR.trans hX), hfw, DIHV_SYM a b c d]

private theorem p20k_edge_term_eps {V X : Set V3} {u v : V3} (huv : u ≠ v) (f : ℝ → ℝ)
    (hsym : dihX V X (v, u) = dihX V X (u, v)) :
    dihX V X
        ((Classical.epsilon fun r : V3 × V3 => ({u, v} : Set V3) = {r.1, r.2}).1,
          (Classical.epsilon fun r : V3 × V3 => ({u, v} : Set V3) = {r.1, r.2}).2) *
      f (hl [(Classical.epsilon fun r : V3 × V3 => ({u, v} : Set V3) = {r.1, r.2}).1,
        (Classical.epsilon fun r : V3 × V3 => ({u, v} : Set V3) = {r.1, r.2}).2]) =
    dihX V X (u, v) * f (hl [u, v]) := by
  have hspec := Classical.epsilon_spec
    (p := fun r : V3 × V3 => ({u, v} : Set V3) = {r.1, r.2}) ⟨(u, v), rfl⟩
  rcases p20k_pair_eq_pair huv hspec with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [← e1, ← e2]
  · rw [← e1, ← e2, hsym, HL_2, HL_2, dist_comm v u]

private theorem p20k_setSum_quad {α : Type*} {a b c d : α} (f : α → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    setSum {a, b, c, d} f = f a + f b + f c + f d := by
  unfold setSum
  simp only [Set.toFinite ({a, b, c, d} : Set α), ↓reduceDIte, Set.Finite.toFinset_insert,
    Set.Finite.toFinset_singleton, hab, hac, had, hbc, hbd, hcd, Finset.mem_insert,
    Finset.mem_singleton, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  ring

private theorem p20k_setSum_sext {α : Type*} {a b c d e g : α} (f : α → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hag : a ≠ g)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbg : b ≠ g)
    (hcd : c ≠ d) (hce : c ≠ e) (hcg : c ≠ g)
    (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g) :
    setSum {a, b, c, d, e, g} f = f a + f b + f c + f d + f e + f g := by
  unfold setSum
  simp only [Set.toFinite ({a, b, c, d, e, g} : Set α), ↓reduceDIte, Set.Finite.toFinset_insert,
    Set.Finite.toFinset_singleton, hab, hac, had, hae, hag, hbc, hbd, hbe, hbg, hcd, hce, hcg,
    hde, hdg, heg, Finset.mem_insert, Finset.mem_singleton, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  ring

/-! ## Non-coplanarity and `DIHX_DIH_Y_lemma` -/

open Module in
private theorem p20k_span_pair_ne_top (p q : V3) :
    Submodule.span ℝ ({p, q} : Set V3) ≠ ⊤ := fun h => by
  have hle : finrank ℝ (Submodule.span ℝ ({p, q} : Set V3)) ≤ 2 := by
    have hh := finrank_span_finset_le_card (R := ℝ) ({p, q} : Finset V3)
    unfold Set.finrank at hh
    rw [Finset.coe_insert, Finset.coe_singleton] at hh
    exact hh.trans (Finset.card_insert_le p {q})
  rw [h, finrank_top, finrank_euclideanSpace_fin] at hle
  omega

theorem p20k_plane_null (v0 p q : V3) :
    volume ((fun z : V3 => v0 + z) '' (Submodule.span ℝ ({p, q} : Set V3))) = 0 := by
  have hpre : (fun z : V3 => v0 + z) '' (Submodule.span ℝ ({p, q} : Set V3))
      = (fun z : V3 => -v0 + z) ⁻¹' (Submodule.span ℝ ({p, q} : Set V3)) :=
    Set.ext fun z => ⟨fun ⟨w, hw, hz⟩ => by simpa [← hz] using hw, fun h => ⟨-v0 + z, h, add_neg_cancel_left v0 z⟩⟩
  rw [hpre, measure_preimage_add]
  exact MeasureTheory.Measure.addHaar_submodule volume _ (p20k_span_pair_ne_top p q)

theorem p20k_cop_of_col {s : Set V3} {p q r w : V3} (hpq : p ≠ q)
    (hcol : Collinear ℝ ({p, q, r} : Set V3))
    (hmem : ∀ z : V3, z ∈ s → z ∈ ({p, q, r, w} : Set V3)) :
    Coplanar s :=
  ⟨p, q, w, fun z hz => by
    rcases hmem z hz with rfl | rfl | rfl | rfl
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
    · exact (affineSpan_mono ℝ (show ({p, q} : Set V3) ⊆ {p, q, w} by
        intro x hx; rcases hx with rfl | rfl <;> simp))
        (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq)
    · exact subset_affineSpan ℝ _ (by simp)⟩

private theorem p20k_not_coplanar {V X : Set V3} {u0 u1 u2 u3 : V3}
    (hX4 : X = mcell 4 V [u0, u1, u2, u3]) (hn : ¬ nullSet X) :
    ¬ Coplanar ({u0, u1, u2, u3} : Set V3) := by
  rintro ⟨p, q, r, hsub⟩
  have hsub2 : convexHull ℝ ({u0, u1, u2, u3} : Set V3) ⊆ (affineSpan ℝ ({p, q, r} : Set V3) : Set V3) :=
    convexHull_min hsub (affineSpan ℝ _).convex
  have hspan : (affineSpan ℝ ({p, q, r} : Set V3) : Set V3)
      ⊆ (fun z : V3 => p + z) '' (Submodule.span ℝ ({q - p, r - p} : Set V3)) := by
    have hW : affineSpan ℝ ({p, q, r} : Set V3) ≤
        AffineSubspace.mk' p (Submodule.span ℝ ({q - p, r - p} : Set V3)) := affineSpan_le.mpr <| by
      rintro z (rfl | rfl | rfl)
      · exact AffineSubspace.mem_mk'.mpr (by rw [vsub_self]; exact Submodule.zero_mem _)
      · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (by simp [vsub_eq_sub]))
      · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (by simp [vsub_eq_sub]))
    exact fun z hz => ⟨z -ᵥ p, AffineSubspace.mem_mk'.mp (hW hz), by simp⟩
  have hvX : volume X ≤ 0 := by
    rw [hX4, p20k_mcell4_hull (hX4 ▸ p20k_ne_empty hn),
      show ([u0, u1, u2, u3].toFinset : Set V3) = {u0, u1, u2, u3} by ext; simp]
    exact (measure_mono (hsub2.trans hspan)).trans_eq (p20k_plane_null p (q - p) (r - p))
  exact hn (le_antisymm hvX zero_le)

private theorem p20k_not_col_of_nc {u0 u1 u2 u3 p q r : V3} (w : V3)
    (hnc : ¬ Coplanar ({u0, u1, u2, u3} : Set V3)) (hpq : p ≠ q)
    (hsub : ({u0, u1, u2, u3} : Set V3) ⊆ {p, q, r, w}) :
    ¬ Collinear ℝ ({p, q, r} : Set V3) :=
  fun hcol => hnc (p20k_cop_of_col hpq hcol fun _ hz => hsub hz)

private theorem p20k_subset4 {a b c d p q r w : V3}
    (ha : a ∈ ({p, q, r, w} : Set V3)) (hb : b ∈ ({p, q, r, w} : Set V3))
    (hc : c ∈ ({p, q, r, w} : Set V3)) (hd : d ∈ ({p, q, r, w} : Set V3)) :
    ({a, b, c, d} : Set V3) ⊆ {p, q, r, w} := by
  rintro z (rfl | rfl | rfl | rfl) <;> assumption

theorem DIHX_DIH_Y_lemma (V X : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3) (i : ℕ)
    (y1 y2 y3 y4 y5 y6 : ℝ) (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hi : 4 ≤ i) (hX : X = mcell i V ul) (hn : ¬ nullSet X)
    (hul : ul = [u0, u1, u2, u3]) (hy1 : dist u0 u1 = y1) (hy2 : dist u0 u2 = y2)
    (hy3 : dist u0 u3 = y3) (hy4 : dist u2 u3 = y4) (hy5 : dist u1 u3 = y5)
    (hy6 : dist u1 u2 = y6) :
    dihX V X (u0, u1) = dihY y1 y2 y3 y4 y5 y6 ∧
      dihX V X (u0, u2) = dihY y2 y3 y1 y5 y6 y4 ∧
      dihX V X (u0, u3) = dihY y3 y1 y2 y6 y4 y5 ∧
      dihX V X (u2, u3) = dihY y4 y3 y5 y1 y6 y2 ∧
      dihX V X (u1, u3) = dihY y5 y1 y6 y2 y4 y3 ∧
      dihX V X (u1, u2) = dihY y6 y1 y5 y3 y4 y2 := by
  subst hul
  have hd := p20k_barV_distinct hb
  have hX4 : X = mcell 4 V [u0, u1, u2, u3] := by rw [hX, p20k_mcell_ge4 hi]
  have hne : X ≠ ∅ := p20k_ne_empty hn
  have hnc := p20k_not_coplanar hX4 hn
  have w0 : barV V 3 [u0, u1, u2, u3] ∧ mcell 4 V [u0, u1, u2, u3] = X := ⟨hb, hX4.symm⟩
  have w02 : barV V 3 [u0, u2, u3, u1] ∧ mcell 4 V [u0, u2, u3, u1] = X :=
    p20k_wit_step (p20k_wit_step w0 (p20k_swap12 hs hp) hne) (p20k_swap23 hs hp) hne
  have w03 : barV V 3 [u0, u3, u1, u2] ∧ mcell 4 V [u0, u3, u1, u2] = X :=
    p20k_wit_step (p20k_wit_step w0 (p20k_swap13 hs hp) hne) (p20k_swap23 hs hp) hne
  have w23 : barV V 3 [u2, u3, u0, u1] ∧ mcell 4 V [u2, u3, u0, u1] = X :=
    p20k_wit_step (p20k_wit_step w0 (p20k_swap02 hs hp) hne) (p20k_swap13 hs hp) hne
  have w13 : barV V 3 [u1, u3, u0, u2] ∧ mcell 4 V [u1, u3, u0, u2] = X :=
    p20k_wit_step (p20k_wit_step (p20k_wit_step w0 (p20k_swap01 hs hp) hne) (p20k_swap13 hs hp) hne)
      (p20k_swap23 hs hp) hne
  have w12 : barV V 3 [u1, u2, u0, u3] ∧ mcell 4 V [u1, u2, u0, u3] = X :=
    p20k_wit_step (p20k_wit_step w0 (p20k_swap01 hs hp) hne) (p20k_swap12 hs hp) hne
  have t10 : dist u1 u0 = y1 := dist_comm u1 u0 ▸ hy1
  have t20 : dist u2 u0 = y2 := dist_comm u2 u0 ▸ hy2
  have t30 : dist u3 u0 = y3 := dist_comm u3 u0 ▸ hy3
  have t32 : dist u3 u2 = y4 := dist_comm u3 u2 ▸ hy4
  have t31 : dist u3 u1 = y5 := dist_comm u3 u1 ▸ hy5
  have t21 : dist u2 u1 = y6 := dist_comm u2 u1 ▸ hy6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p20k_dihX_m4 V X hp hs hn u0 u1 u2 u3 w0.1 w0.2,
      DIHV_EQ_DIH_Y_4PT_B u0 u1 u2 u3
        (p20k_not_col_of_nc u3 hnc hd.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)))
        (p20k_not_col_of_nc u2 hnc hd.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp))),
      hy1, hy2, hy3, hy4, hy5, hy6]
  · rw [p20k_dihX_m4 V X hp hs hn u0 u2 u3 u1 w02.1 w02.2,
      DIHV_EQ_DIH_Y_4PT_B u0 u2 u3 u1
        (p20k_not_col_of_nc u1 hnc hd.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)))
        (p20k_not_col_of_nc u3 hnc hd.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp))),
      hy2, hy3, hy1, t31, t21, hy4]
  · rw [p20k_dihX_m4 V X hp hs hn u0 u3 u1 u2 w03.1 w03.2,
      DIHV_EQ_DIH_Y_4PT_B u0 u3 u1 u2
        (p20k_not_col_of_nc u2 hnc hd.2.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)))
        (p20k_not_col_of_nc u1 hnc hd.2.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp))),
      hy3, hy1, hy2, hy6, t32, t31]
  · rw [p20k_dihX_m4 V X hp hs hn u2 u3 u0 u1 w23.1 w23.2, DIHV_SYM u2 u3 u0 u1,
      DIHV_EQ_DIH_Y_4PT_B u3 u2 u0 u1
        (p20k_not_col_of_nc u1 hnc hd.2.2.2.2.2.symm (p20k_subset4 (by simp) (by simp) (by simp) (by simp)))
        (p20k_not_col_of_nc u0 hnc hd.2.2.2.2.2.symm (p20k_subset4 (by simp) (by simp) (by simp) (by simp))),
      t32, t30, t31, hy1, t21, t20]
  · rw [p20k_dihX_m4 V X hp hs hn u1 u3 u0 u2 w13.1 w13.2,
      DIHV_EQ_DIH_Y_4PT_B u1 u3 u0 u2
        (p20k_not_col_of_nc u2 hnc hd.2.2.2.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)))
        (p20k_not_col_of_nc u0 hnc hd.2.2.2.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp))),
      hy5, t10, hy6, hy2, t32, t30]
  · rw [p20k_dihX_m4 V X hp hs hn u1 u2 u0 u3 w12.1 w12.2,
      DIHV_EQ_DIH_Y_4PT_B u1 u2 u0 u3
        (p20k_not_col_of_nc u3 hnc hd.2.2.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)))
        (p20k_not_col_of_nc u0 hnc hd.2.2.2.1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp))),
      hy6, t10, hy5, hy3, hy4, t20]

/-! ## Solid angles (`SOL_SOL_Y_EXPLICIT`) and `gammaX_gamm4fgcy` -/

theorem SOL_SOLID_TRIANGLE_probe {a b c : ℝ} (v0 v1 v2 v3 : V3)
    (hnc : ¬ Coplanar ({v0, v1, v2, v3} : Set V3))
    (ha : a = dihV v0 v1 v2 v3) (hb : b = dihV v0 v2 v3 v1)
    (hc : c = dihV v0 v3 v1 v2) :
    sol v0 (convexHull ℝ ({v0, v1, v2, v3} : Set V3)) = a + b + c - Real.pi :=
  SOL_SOLID_TRIANGLE v0 v1 v2 v3 hnc ha hb hc

theorem SOL_SOL_Y_EXPLICIT (V X : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3) (i : ℕ)
    (y1 y2 y3 y4 y5 y6 : ℝ) (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hi : 4 ≤ i) (hX : X = mcell i V ul) (hn : ¬ nullSet X)
    (hul : ul = [u0, u1, u2, u3]) (hy1 : dist u0 u1 = y1) (hy2 : dist u0 u2 = y2)
    (hy3 : dist u0 u3 = y3) (hy4 : dist u2 u3 = y4) (hy5 : dist u1 u3 = y5)
    (hy6 : dist u1 u2 = y6) :
    sol u0 X = solY y1 y2 y3 y4 y5 y6 ∧
      sol u1 X = solY y1 y5 y6 y4 y2 y3 ∧
      sol u2 X = solY y4 y2 y6 y1 y5 y3 ∧
      sol u3 X = solY y4 y5 y3 y1 y2 y6 := by
  have _ := hs; have _ := hp
  subst hul
  have hd := p20k_barV_distinct hb
  have hX4 : X = mcell 4 V [u0, u1, u2, u3] := by rw [hX, p20k_mcell_ge4 hi]
  have hXhull : X = convexHull ℝ ({u0, u1, u2, u3} : Set V3) := by
    rw [hX4, p20k_mcell4_hull (hX4 ▸ p20k_ne_empty hn),
      show ([u0, u1, u2, u3].toFinset : Set V3) = {u0, u1, u2, u3} by ext; simp]
  have hnc := p20k_not_coplanar hX4 hn
  have t10 : dist u1 u0 = y1 := dist_comm u1 u0 ▸ hy1
  have t20 : dist u2 u0 = y2 := dist_comm u2 u0 ▸ hy2
  have t30 : dist u3 u0 = y3 := dist_comm u3 u0 ▸ hy3
  have t32 : dist u3 u2 = y4 := dist_comm u3 u2 ▸ hy4
  have t31 : dist u3 u1 = y5 := dist_comm u3 u1 ▸ hy5
  have t21 : dist u2 u1 = y6 := dist_comm u2 u1 ▸ hy6
  have sol_perm : ∀ (v0 v1 v2 v3 : V3), ({u0, u1, u2, u3} : Set V3) = {v0, v1, v2, v3} →
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 →
      sol v0 X = dihY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3) (dist v1 v3) (dist v1 v2) +
        dihY (dist v0 v2) (dist v0 v3) (dist v0 v1) (dist v3 v1) (dist v2 v1) (dist v2 v3) +
        dihY (dist v0 v3) (dist v0 v1) (dist v0 v2) (dist v1 v2) (dist v3 v2) (dist v3 v1) - Real.pi := by
    intro v0 v1 v2 v3 heq h01 h02 h03
    have hnc' : ¬ Coplanar ({v0, v1, v2, v3} : Set V3) := heq ▸ hnc
    have sub' : ∀ {a b c : V3} (d : V3), ({v0, v1, v2, v3} : Set V3) ⊆ {a, b, c, d} →
        a ≠ b → ¬ Collinear ℝ ({a, b, c} : Set V3) := fun d hs' hab =>
      p20k_not_col_of_nc d hnc' hab hs'
    rw [hXhull, heq, SOL_SOLID_TRIANGLE v0 v1 v2 v3 hnc' rfl rfl rfl,
      DIHV_EQ_DIH_Y_4PT_B v0 v1 v2 v3
        (sub' v3 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)) h01)
        (sub' v2 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)) h01),
      DIHV_EQ_DIH_Y_4PT_B v0 v2 v3 v1
        (sub' v1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)) h02)
        (sub' v3 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)) h02),
      DIHV_EQ_DIH_Y_4PT_B v0 v3 v1 v2
        (sub' v2 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)) h03)
        (sub' v1 (p20k_subset4 (by simp) (by simp) (by simp) (by simp)) h03)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sol_perm u0 u1 u2 u3 rfl hd.1 hd.2.1 hd.2.2.1,
      hy1, hy2, hy3, hy4, hy5, hy6, t31, t21, t32]; rfl
  · rw [sol_perm u1 u0 u3 u2 (Set.Subset.antisymm
        (p20k_subset4 (by simp) (by simp) (by simp) (by simp))
        (p20k_subset4 (by simp) (by simp) (by simp) (by simp))) hd.1.symm hd.2.2.2.2.1 hd.2.2.2.1,
      t10, hy5, hy6, t32, hy2, hy3, t20, t30, hy4]; rfl
  · rw [sol_perm u2 u1 u3 u0 (Set.Subset.antisymm
        (p20k_subset4 (by simp) (by simp) (by simp) (by simp))
        (p20k_subset4 (by simp) (by simp) (by simp) (by simp))) hd.2.2.2.1.symm hd.2.2.2.2.2 hd.2.1.symm,
      t21, hy4, t20, t30, t10, hy5, hy1, t31, hy3]; unfold solY; ring
  · rw [sol_perm u3 u2 u1 u0 (Set.Subset.antisymm
        (p20k_subset4 (by simp) (by simp) (by simp) (by simp))
        (p20k_subset4 (by simp) (by simp) (by simp) (by simp))) hd.2.2.2.2.2.symm hd.2.2.2.2.1.symm hd.2.2.1.symm,
      t32, t31, t30, t10, t20, t21, hy2, hy6, hy1]; rfl

theorem gammaX_gamm4fgcy (V X : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3) (i : ℕ)
    (y1 y2 y3 y4 y5 y6 : ℝ) (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hi : 4 ≤ i) (hX : X = mcell i V ul) (hn : ¬ nullSet X)
    (hul : ul = [u0, u1, u2, u3]) (hy1 : dist u0 u1 = y1) (hy2 : dist u0 u2 = y2)
    (hy3 : dist u0 u3 = y3) (hy4 : dist u2 u3 = y4) (hy5 : dist u1 u3 = y5)
    (hy6 : dist u1 u2 = y6) :
    volume.real X = volY y1 y2 y3 y4 y5 y6 ∧
      gammaX V X lmfun = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  subst hul
  have hd := p20k_barV_distinct hb
  have hX4 : X = mcell 4 V [u0, u1, u2, u3] := by rw [hX, p20k_mcell_ge4 hi]
  have hne : X ≠ ∅ := p20k_ne_empty hn
  have hVX : VX V X = {u0, u1, u2, u3} := by
    rw [hX4, p20k_VX_m4 V _ hp hs hb (hX4 ▸ hn)]
    ext; simp
  have hvol : volume.real X = volY y1 y2 y3 y4 y5 y6 := by
    rw [hX4, p20k_mcell4_hull (hX4 ▸ hne),
      show ([u0, u1, u2, u3].toFinset : Set V3) = {u0, u1, u2, u3} by ext; simp,
      volume_real_convexHull_tetra, hy1, hy2, hy3, hy4, hy5, hy6]
    simp only [volY, volXf, pow_two]
  obtain ⟨hs0, hs1, hs2, hs3⟩ := SOL_SOL_Y_EXPLICIT V X [u0, u1, u2, u3] u0 u1 u2 u3 i
    y1 y2 y3 y4 y5 y6 hs hp hb hi hX hn rfl hy1 hy2 hy3 hy4 hy5 hy6
  obtain ⟨hd01, hd02, hd03, hd23, hd13, hd12⟩ := DIHX_DIH_Y_lemma V X [u0, u1, u2, u3]
    u0 u1 u2 u3 i y1 y2 y3 y4 y5 y6 hs hp hb hi hX hn rfl hy1 hy2 hy3 hy4 hy5 hy6
  have w0 : barV V 3 [u0, u1, u2, u3] ∧ mcell 4 V [u0, u1, u2, u3] = X := ⟨hb, hX4.symm⟩
  have w02 := p20k_wit_step w0 (p20k_swap12 hs hp) hne
  have w03 := p20k_wit_step (p20k_wit_step w0 (p20k_swap13 hs hp) hne) (p20k_swap23 hs hp) hne
  have w23 := p20k_wit_step (p20k_wit_step w0 (p20k_swap02 hs hp) hne) (p20k_swap13 hs hp) hne
  have w13 := p20k_wit_step (p20k_wit_step (p20k_wit_step w0 (p20k_swap01 hs hp) hne)
    (p20k_swap13 hs hp) hne) (p20k_swap23 hs hp) hne
  have w12 := p20k_wit_step (p20k_wit_step w0 (p20k_swap01 hs hp) hne) (p20k_swap12 hs hp) hne
  have sw01 := p20k_dihX_swap V X u0 u1 u2 u3 hp hs hn w0.1 w0.2
  have sw02 := p20k_dihX_swap V X u0 u2 u1 u3 hp hs hn w02.1 w02.2
  have sw03 := p20k_dihX_swap V X u0 u3 u1 u2 hp hs hn w03.1 w03.2
  have sw23 := p20k_dihX_swap V X u2 u3 u0 u1 hp hs hn w23.1 w23.2
  have sw13 := p20k_dihX_swap V X u1 u3 u0 u2 hp hs hn w13.1 w13.2
  have sw12 := p20k_dihX_swap V X u1 u2 u0 u3 hp hs hn w12.1 w12.2
  have hedges : edgeX V X = ({({u0, u1} : Set V3), {u0, u2}, {u0, u3}, {u2, u3}, {u1, u3}, {u1, u2}} :
      Set (Set V3)) := by
    ext e
    simp only [edgeX, hVX, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, rfl, ha, hbv, hab⟩
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hbv with rfl | rfl | rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl (Set.pair_comm _ _)
      · exact absurd rfl hab
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl (Set.pair_comm _ _))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Set.pair_comm _ _)))))
      · exact absurd rfl hab
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl (Set.pair_comm _ _)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Set.pair_comm _ _)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Set.pair_comm _ _))))
      · exact absurd rfl hab
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨u0, u1, rfl, by simp, by simp, hd.1⟩
      · exact ⟨u0, u2, rfl, by simp, by simp, hd.2.1⟩
      · exact ⟨u0, u3, rfl, by simp, by simp, hd.2.2.1⟩
      · exact ⟨u2, u3, rfl, by simp, by simp, hd.2.2.2.2.2⟩
      · exact ⟨u1, u3, rfl, by simp, by simp, hd.2.2.2.2.1⟩
      · exact ⟨u1, u2, rfl, by simp, by simp, hd.2.2.2.1⟩
  refine ⟨hvol, ?_⟩
  unfold gammaX gamma4fgcy vol4f totalSolid
  rw [hvol, hVX, p20k_setSum_quad _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2,
    hs0, hs1, hs2, hs3, hedges,
    p20k_setSum_sext _
      (p20k_pair_ne_sh1 hd.1 hd.2.1 hd.2.2.2.1)
      (p20k_pair_ne_sh1 hd.1 hd.2.2.1 hd.2.2.2.2.1)
      (p20k_pair_ne_gen hd.1 hd.2.1 hd.2.2.1)
      (p20k_pair_ne_gen hd.1 hd.1 hd.2.2.1)
      (p20k_pair_ne_gen hd.1 hd.1 hd.2.1)
      (p20k_pair_ne_sh1 hd.2.1 hd.2.2.1 hd.2.2.2.2.2)
      (p20k_pair_ne_gen hd.2.1 hd.2.1 hd.2.2.1)
      (p20k_pair_ne_gen hd.2.1 hd.1 hd.2.2.1)
      (p20k_pair_ne_gen hd.2.1 hd.1 hd.2.1)
      (p20k_pair_ne_gen hd.2.2.1 hd.2.1 hd.2.2.1)
      (p20k_pair_ne_gen hd.2.2.1 hd.1 hd.2.2.1)
      (p20k_pair_ne_gen hd.2.2.1 hd.1 hd.2.1)
      (p20k_pair_ne_gen hd.2.2.2.2.2 hd.2.2.2.1.symm hd.2.2.2.2.2)
      (p20k_pair_ne_gen2 hd.2.2.2.2.2 hd.2.2.2.2.1.symm hd.2.2.2.2.2.symm)
      (p20k_pair_ne_sh1 hd.2.2.2.2.1 hd.2.2.2.1 hd.2.2.2.2.2.symm),
    p20k_edge_term_eps hd.1 lmfun sw01,
    p20k_edge_term_eps hd.2.1 lmfun sw02,
    p20k_edge_term_eps hd.2.2.1 lmfun sw03,
    p20k_edge_term_eps hd.2.2.2.2.2 lmfun sw23,
    p20k_edge_term_eps hd.2.2.2.2.1 lmfun sw13,
    p20k_edge_term_eps hd.2.2.2.1 lmfun sw12,
    hd01, hd02, hd03, hd23, hd13, hd12]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, ↓reduceIte,
    HL_2, hy1, hy2, hy3, hy4, hy5, hy6]
  ring

end Kepler.Text
