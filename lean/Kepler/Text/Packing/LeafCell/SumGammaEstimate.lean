module

public import Kepler.Text.Packing.MarchalCells.EventuallyRadial
public import Kepler.Text.Packing.MarchalCells.NullBoundary
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Packing.MarchalCells.AnnulusBoundary
public import Kepler.Text.Packing.MarchalCells.SmallestAngle
public import Kepler.Text.Packing.MarchalCells.CellRigidity
public import Kepler.Text.Packing.MarchalCells.ConicCapPositivity
public import Kepler.Text.Packing.MarchalCells.DihedralSymmetry
public import Kepler.Text.Packing.MarchalCells.GammaXBounds
public import Kepler.Text.Packing.MarchalCells.BetaBump
public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.TopologyFan
public import Kepler.Text.Fan.PolytopeEdges
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Iterate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Function.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Kepler.Text.Packing.LeafCell.Defs
public import Kepler.Text.Packing.LeafCell.AzimControl

@[expose] public section

/-!
# Leaf Cells: Cluster-Sum `gammaX` Lower-Bound Estimate

Flyspeck source: `packing/sum_gamma.hl` (lines 62–1462).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

/-! ### `setSum` arithmetic kit -/

private theorem p18_setSum_eq {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ) :
    setSum s f = ∑ x ∈ hs.toFinset, f x := by
  simp [setSum, hs]

private theorem p18_setSum_union {α : Type*} {s t : Set α} (hs : s.Finite) (ht : t.Finite)
    (hdisj : Disjoint s t) (f : α → ℝ) : setSum (s ∪ t) f = setSum s f + setSum t f := by
  rw [p18_setSum_eq (hs.union ht), p18_setSum_eq hs, p18_setSum_eq ht, Set.Finite.toFinset_union]
  exact Finset.sum_union (Finset.disjoint_left.mpr fun a ha hb =>
    Set.disjoint_left.mp hdisj (hs.mem_toFinset.mp ha) (ht.mem_toFinset.mp hb))

private theorem p18_setSum_add {α : Type*} {s : Set α} (hs : s.Finite) (f g : α → ℝ) :
    setSum s f + setSum s g = setSum s (fun x => f x + g x) := by
  simp only [p18_setSum_eq hs, Finset.sum_add_distrib]

private theorem p18_setSum_lmul {α : Type*} {s : Set α} (hs : s.Finite) (a : ℝ) (f : α → ℝ) :
    setSum s (fun x => a * f x) = a * setSum s f := by
  simp only [p18_setSum_eq hs, Finset.mul_sum]

private theorem p18_setSum_eq_zero {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ)
    (h : ∀ a ∈ s, f a = 0) : setSum s f = 0 := by
  rw [p18_setSum_eq hs]
  exact Finset.sum_eq_zero fun a ha => h a (hs.mem_toFinset.mp ha)

private theorem p18_setSum_const {α : Type*} {s : Set α} (hs : s.Finite) (c : ℝ) :
    setSum s (fun _ => c) = (Nat.card s : ℝ) * c := by
  simp [p18_setSum_eq hs, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card s hs]

private theorem p18_setSum_fubini {α β : Type*} {B : Set α} {A : Set β}
    (hB : B.Finite) (hA : A.Finite) (f : α → β → ℝ) :
    setSum B (fun X => setSum A (fun u => f X u)) =
      setSum A (fun u => setSum B (fun X => f X u)) := by
  simp only [p18_setSum_eq hB, p18_setSum_eq hA]; exact Finset.sum_comm

private theorem p18_setSum_superset_eq {α : Type*} {s t : Set α} (hs : s.Finite)
    (ht : t.Finite) (hsub : s ⊆ t) (f : α → ℝ)
    (hz : ∀ a ∈ t, a ∉ s → f a = 0) : setSum s f = setSum t f := by
  rw [p18_setSum_eq hs, p18_setSum_eq ht]
  exact Finset.sum_subset (fun a ha => ht.mem_toFinset.mpr (hsub (hs.mem_toFinset.mp ha)))
    fun a ha hna => hz a (ht.mem_toFinset.mp ha) (fun h => hna (hs.mem_toFinset.mpr h))

private theorem p18_setSum_filter {α : Type*} {A : Set α} (hA : A.Finite)
    (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    setSum {u | u ∈ A ∧ P u} f = setSum A (fun u => if P u then f u else 0) := by
  have hfin : ({u | u ∈ A ∧ P u} : Set α).Finite := hA.subset fun _ hu => hu.1
  rw [p18_setSum_eq hfin, p18_setSum_eq hA,
    show hfin.toFinset = hA.toFinset.filter P by ext u; simp, Finset.sum_filter]

private theorem p18_setSum_nonneg {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ)
    (h : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ setSum s f := by
  rw [p18_setSum_eq hs]
  exact Finset.sum_nonneg fun a ha => h a (hs.mem_toFinset.mp ha)

private theorem p18_setSum_le {α : Type*} {s : Set α} (hs : s.Finite) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a ≤ g a) : setSum s f ≤ setSum s g := by
  rw [p18_setSum_eq hs, p18_setSum_eq hs]
  exact Finset.sum_le_sum fun a ha => h a (hs.mem_toFinset.mp ha)

private theorem p18_setSum_congr {α : Type*} {s : Set α} (hs : s.Finite) {f g : α → ℝ}
    (h : ∀ a ∈ s, f a = g a) : setSum s f = setSum s g := by
  rw [p18_setSum_eq hs, p18_setSum_eq hs]
  exact Finset.sum_congr rfl fun a ha => h a (hs.mem_toFinset.mp ha)

private theorem p18_setSum_prod {α β : Type*} {A : Set α} {B : Set β} (ha : A.Finite)
    (hb : B.Finite) (f : α × β → ℝ) :
    setSum (A ×ˢ B) f = setSum A (fun a => setSum B (fun b => f (a, b))) := by
  simp only [p18_setSum_eq (ha.prod hb), p18_setSum_eq ha, p18_setSum_eq hb]
  rw [show (ha.prod hb).toFinset = ha.toFinset ×ˢ hb.toFinset by ext p; simp]
  exact Finset.sum_product ha.toFinset hb.toFinset f

/-! ### Ordered/unordered pair halving and pair-sum bound -/

private theorem p18_sum_pair_2_set (f : Set V3 → ℝ) (s : Set V3) (d : ℝ) (hs : s.Finite) :
    setSum {p : V3 × V3 | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ d}
        (fun p => f {p.1, p.2}) =
      2 * setSum {e : Set V3 | ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ dist m n ≤ d ∧ e = {m, n}} f := by
  classical
  set O : Set (V3 × V3) := {p | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ d}
  set E : Set (Set V3) := {e | ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ dist m n ≤ d ∧ e = {m, n}}
  have hOfin : O.Finite := (hs.prod hs).subset fun _ hp => ⟨hp.1, hp.2.1⟩
  have hEeq : E = (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' O := by
    ext e
    exact ⟨fun ⟨m, hm, n, hn, hne, hdle, he⟩ => ⟨(m, n), ⟨hm, hn, hne, hdle⟩, he.symm⟩,
      fun ⟨p, ⟨hm, hn, hne, hdle⟩, he⟩ => ⟨p.1, hm, p.2, hn, hne, hdle, he.symm⟩⟩
  have hEfin : E.Finite := hEeq ▸ hOfin.image _
  have hEtf : hEfin.toFinset = hOfin.toFinset.image (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) := by
    ext e; simp [hEeq]
  rw [p18_setSum_eq hOfin, p18_setSum_eq hEfin, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (t := hEfin.toFinset)
      (fun p hp => hEtf.symm ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨⟨a, b⟩, ⟨hm, hn, hne, hdle⟩, rfl⟩ := hEeq ▸ hEfin.mem_toFinset.mp he
  have hfib : hOfin.toFinset.filter (fun p => ({p.1, p.2} : Set V3) = {a, b}) = {(a, b), (b, a)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Set.pair_eq_pair_iff]
    constructor
    · rintro ⟨⟨_, _, huv, _⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨hm, hn, hne, hdle⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨hn, hm, hne.symm, dist_comm v u ▸ hdle⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hne' : (a, b) ≠ (b, a) := fun h => hne (Prod.mk.inj h).1
  rw [hfib, Finset.sum_pair hne', Set.pair_comm b a]
  ring

private theorem p18_pair_sum_bound {V T : Set V3} {r d M : ℝ} (hp : Packing V)
    (hTfin : T.Finite) (hTsub : T ⊆ V ∩ Metric.ball 0 r)
    (hcard : (Nat.card T : ℝ) ≤ d * r ^ 2) (hM : 0 ≤ M) :
    setSum {e : Set V3 | ∃ m ∈ T, ∃ n ∈ T, m ≠ n ∧ dist m n ≤ 2 * hplus ∧ e = {m, n}}
        (fun _ => M) ≤ 32 * (M * d) * r ^ 2 := by
  classical
  have hpair := p18_sum_pair_2_set (fun _ => M) T (2 * hplus) hTfin
  have hOeq : {p : V3 × V3 | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * hplus} =
      {p : V3 × V3 | p ∈ T ×ˢ T ∧ (p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * hplus)} := by
    ext p; exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  have hbound : setSum {p : V3 × V3 | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * hplus}
      (fun _ => M) ≤ 64 * (d * r ^ 2 * M) := by
    rw [hOeq, p18_setSum_filter (hTfin.prod hTfin) _ (fun _ => M), p18_setSum_prod hTfin hTfin]
    have hinner : ∀ m ∈ T, setSum T (fun n => if m ≠ n ∧ dist m n ≤ 2 * hplus then M else 0) ≤
        64 * M := fun m hm => by
      have hfin : ({n | n ∈ T ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : Set V3).Finite :=
        hTfin.subset fun _ hn => hn.1
      rw [← p18_setSum_filter hTfin _ (fun _ => M), p18_setSum_const hfin M]
      have hfin3 : (V ∩ Metric.ball m 3).Finite :=
        (hp.finite_inter_ball (r + 3)).subset fun a ha => ⟨ha.1, Metric.mem_ball.mpr <| by
          linarith [Metric.mem_ball.mp ha.2, Metric.mem_ball.mp (hTsub hm).2, dist_triangle a m 0]⟩
      have hsub : {n | n ∈ T ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} ⊆ V ∩ Metric.ball m 3 :=
        fun n ⟨hn, _, hdle⟩ => ⟨(hTsub hn).1, Metric.mem_ball.mpr <| by
          rw [dist_comm]; exact lt_of_le_of_lt hdle (by norm_num [hplus])⟩
      have hle : (Nat.card {n | n ∈ T ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : ℝ) ≤ 64 := by
        have h1 : Nat.card {n | n ∈ T ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} ≤
            Nat.card ↥(V ∩ Metric.ball m 3) := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]; exact Set.ncard_le_ncard hsub hfin3
        have h2 := BOUNDS_VGEN_klemma m V 3 (by norm_num) hp
        linarith [show (Nat.card {n | n ∈ T ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : ℝ) ≤
          (Nat.card ↥(V ∩ Metric.ball m 3) : ℝ) from Nat.cast_le.mpr h1]
      exact mul_le_mul_of_nonneg_right hle hM
    dsimp only
    refine (p18_setSum_le hTfin _ _ hinner).trans ?_
    rw [p18_setSum_const hTfin (64 * M)]
    calc (Nat.card T : ℝ) * (64 * M) ≤ (d * r ^ 2) * (64 * M) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 64 * (d * r ^ 2 * M) := by ring
  linarith [show 64 * (d * r ^ 2 * M) = 2 * (32 * (M * d) * r ^ 2) by ring]

/-! ### `sol0` / `mm1` / `mm2` positivity and `BOUND_GAMMA_X_lmfun` -/

private theorem p18_sol0_bounds : Real.pi / 6 ≤ sol0 ∧ sol0 < Real.pi / 5 := by
  have hpi := Real.pi_pos
  constructor
  · have hs0 : 0 ≤ Real.sin (Real.pi / 9) :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    have hval : Real.sqrt 3 / 2 = 3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3 := by
      rw [← Real.sin_pi_div_three, show Real.pi / 3 = 3 * (Real.pi / 9) by ring, Real.sin_three_mul]
    have hsq3 : (23 : ℝ) / 27 < Real.sqrt 3 / 2 := by
      have h46 := Real.sqrt_lt_sqrt (by norm_num) (show ((46 : ℝ) / 27) ^ 2 < 3 by norm_num)
      rw [Real.sqrt_sq (by norm_num)] at h46; linarith
    have hge : (1 : ℝ) / 3 ≤ Real.sin (Real.pi / 9) := by
      by_contra hc; push Not at hc
      have hsq : Real.sin (Real.pi / 9) ^ 2 < 1 / 9 := by nlinarith
      nlinarith [show 23 / 27 - (3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3) =
        (1 / 3 - Real.sin (Real.pi / 9)) *
          (3 - 4 * (Real.sin (Real.pi / 9) ^ 2 + Real.sin (Real.pi / 9) / 3 + 1 / 9)) by ring]
    have hcos : (1 : ℝ) / 3 ≤ Real.cos (7 * Real.pi / 18) := by
      rwa [show 7 * Real.pi / 18 = Real.pi / 2 - Real.pi / 9 by ring, Real.cos_pi_div_two_sub]
    have hkey := Real.arccos_le_arccos hcos
    rw [Real.arccos_cos (by linarith) (by linarith)] at hkey
    unfold sol0; linarith
  · have hcos2 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
      rw [show (2 : ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
        Real.cos_pi_div_five]
      have h25 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hsqrt5 : Real.sqrt 5 < 7 / 3 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
    have hkey : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
      calc Real.arccos (1 / 3) < Real.arccos (Real.cos (2 * Real.pi / 5)) :=
            Real.arccos_lt_arccos (Real.neg_one_le_cos _) (by linarith) (by norm_num)
        _ = 2 * Real.pi / 5 := Real.arccos_cos (by linarith) (by linarith)
    unfold sol0; linarith

private theorem p18_mm_nonneg : 0 ≤ mm1 ∧ 0 ≤ mm2 := by
  obtain ⟨hlo, hhi⟩ := p18_sol0_bounds
  have hpi := Real.pi_pos
  have htau : 0 < tau0 := by unfold tau0; linarith
  exact ⟨div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg 8)) htau.le,
    div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg 2)) (by linarith)⟩

private theorem p18_cellParams_spec (V X : Set V3) (hm : X ∈ mcellSet V) :
    (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧ X = mcell (cellParams V X).1 V
      (cellParams V X).2 := by
  obtain ⟨i, ul, rfl, hb⟩ := hm
  have hwit : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ mcell i V ul = mcell p.1 V p.2 := by
    rcases le_or_gt i 4 with h4 | h4
    · exact ⟨(i, ul), h4, hb, rfl⟩
    · exact ⟨(4, ul), le_rfl, hb, (MCELL_EXPLICIT i V ul).2.2.2.2 h4.le⟩
  exact Classical.epsilon_spec hwit

private theorem p18_vx_finite (V X : Set V3) : (VX V X).Finite := by
  classical
  unfold VX; dsimp only; split_ifs
  · exact Set.finite_empty
  · exact Set.finite_empty
  · exact Set.Finite.ofFinset (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset
      fun _ => by simp [setOfList]

private theorem p18_edgex_finite (V X : Set V3) : (edgeX V X).Finite :=
  ((p18_vx_finite V X).prod (p18_vx_finite V X)).image (fun p : V3 × V3 => ({p.1, p.2} : Set V3))
    |>.subset fun _ ⟨u, v, he, hu, hv, _⟩ => ⟨(u, v), ⟨hu, hv⟩, he.symm⟩

private theorem p18_vx_card_le4 (V X : Set V3) (hm : X ∈ mcellSet V) :
    Nat.card (VX V X) ≤ 4 := by
  classical
  obtain ⟨hk, hbarq, _⟩ := p18_cellParams_spec V X hm
  unfold VX; dsimp only; split_ifs with hnull hp0
  · simp
  · simp
  · set l := truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2
    have htsat : l.length = (cellParams V X).1 - 1 + 1 :=
      (Classical.epsilon_spec (p := fun vl : List V3 =>
        vl.length = (cellParams V X).1 - 1 + 1 ∧ initialSublist vl (cellParams V X).2)
        ⟨(cellParams V X).2.take ((cellParams V X).1 - 1 + 1),
          List.length_take_of_le (by rw [hbarq.1]; omega),
          ⟨(cellParams V X).2.drop _, (List.take_append_drop _ _).symm⟩⟩).1
    have hfinL : (setOfList l).Finite := Set.Finite.ofFinset l.toFinset fun _ => by simp [setOfList]
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfinL,
      show hfinL.toFinset = l.toFinset by ext x; simp [setOfList]]
    exact (List.toFinset_card_le l).trans (by omega)

private theorem p18_card_edgex_le16 (V X : Set V3) (hm : X ∈ mcellSet V) :
    Nat.card (edgeX V X) ≤ 16 := by
  have hfin := p18_vx_finite V X
  have hsub : edgeX V X ⊆ (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' (VX V X ×ˢ VX V X) :=
    fun _ ⟨u, v, he, hu, hv, _⟩ => ⟨(u, v), ⟨hu, hv⟩, he.symm⟩
  have h0 : Nat.card (edgeX V X) ≤
      Nat.card ((fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' (VX V X ×ˢ VX V X)) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hsub ((hfin.prod hfin).image _)
  have h1 : Nat.card (edgeX V X) ≤ Nat.card (VX V X ×ˢ VX V X) :=
    h0.trans (Nat.card_image_le (hfin.prod hfin))
  rw [Nat.card_congr (Equiv.Set.prod (VX V X) (VX V X)), Nat.card_prod] at h1
  exact h1.trans (by nlinarith [p18_vx_card_le4 V X hm])

private theorem p18_BOUND_GAMMA_X_lmfun :
    ∃ c : ℝ, ∀ (V X : Set V3), Packing V → saturated V → X ∈ mcellSet V →
      gammaX V X lmfun ≤ c := by
  classical
  have h1 : (0 : ℝ) < h0 / (h0 - 1) := by norm_num [h0]
  have ⟨hmm1, hmm2⟩ := p18_mm_nonneg
  have hcoef2 : (0 : ℝ) ≤ 2 * mm1 / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
  have hcoef8 : (0 : ℝ) ≤ 8 * mm2 / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
  refine ⟨4 / 3 * Real.pi * 8 ^ 3 + (8 * mm2 / Real.pi) * (16 * (Real.pi * (h0 / (h0 - 1)))),
    fun V X hp hs hm => ?_⟩
  rcases Set.eq_empty_or_nonempty X with rfl | ⟨p, hpX⟩
  · have hnull : nullSet (∅ : Set V3) := by simp [nullSet]
    have hvx0 : VX V ∅ = ∅ := by simp [VX, hnull]
    have hedg : edgeX V ∅ = ∅ := by ext e; simp [edgeX, hvx0]
    have hzero : gammaX V ∅ lmfun = 0 := by
      simp [gammaX, MeasureTheory.Measure.real_def, totalSolid, hvx0, hedg, setSum]
    rw [hzero]
    exact add_nonneg (by positivity) (mul_nonneg hcoef8 (mul_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le h1.le)))
  · have hvol : MeasureTheory.volume.real X ≤ 4 / 3 * Real.pi * 8 ^ 3 := by
      have hmono : MeasureTheory.volume.real X ≤ MeasureTheory.volume.real (Metric.ball p 8) :=
        MeasureTheory.measureReal_mono (MCELL_SUBSET_BALL8_2 V X p hp hs hm hpX) (by finiteness)
      have hball : MeasureTheory.volume.real (Metric.ball p 8) = 4 / 3 * Real.pi * 8 ^ 3 := by
        rw [MeasureTheory.Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
        ring
      linarith
    have hts : 0 ≤ totalSolid V X := p18_setSum_nonneg (FINITE_VX V X hp hs hm) _ fun x _ => by
      unfold sol; split
      · rename_i h
        exact div_nonneg (mul_nonneg (by norm_num) MeasureTheory.measureReal_nonneg)
          (pow_nonneg (Classical.choose_spec h).1.le 3)
      · exact le_rfl
    have hsum : setSum (edgeX V X) (fun e => if e ∈ edgeX V X then
        let q := Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}
        dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2]) else 0) ≤
        16 * (Real.pi * (h0 / (h0 - 1))) := by
      have hle : ∀ e ∈ edgeX V X, (if e ∈ edgeX V X then
          let q := Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}
          dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2]) else 0) ≤ Real.pi * (h0 / (h0 - 1)) :=
        fun e he => by
          simp only [he, ↓reduceIte]
          exact mul_le_mul (DIHX_LE_PI V X _ _)
            (lmfun_bounded (by rw [HL_2]; positivity)) (lmfun_pos_le _) Real.pi_pos.le
      refine (p18_setSum_le (p18_edgex_finite V X) _ _ hle).trans ?_
      rw [p18_setSum_const (p18_edgex_finite V X)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast p18_card_edgex_le16 V X hm)
        (mul_nonneg Real.pi_pos.le h1.le)
    unfold gammaX
    have hprod := mul_le_mul_of_nonneg_left hsum hcoef8
    have hts2 := mul_nonneg hcoef2 hts
    linarith

/-! ### Auxiliary cell / vertex / critical-edge bridges -/

private theorem p18_criticalEdgeX_finite (V X : Set V3) : (criticalEdgeX V X).Finite :=
  (p18_edgex_finite V X).subset fun _ ⟨_, _, he, hex, _, _⟩ => he ▸ hex

private theorem p18_vx_sub_cell (V X : Set V3) (u : V3) (hs : saturated V) (hp : Packing V)
    (hm : X ∈ mcellSet V) (hu : u ∈ VX V X) : u ∈ X := by
  obtain ⟨i, ul, rfl, hb⟩ := hm
  by_cases hnull : nullSet (mcell i V ul)
  · simp [VX, hnull] at hu
  · rw [HDTFNFZ (v := u) hs hp hb rfl hnull] at hu; exact hu.2

private theorem p18_vx_sub_V (V X : Set V3) (u : V3) (hm : X ∈ mcellSet V)
    (hu : u ∈ VX V X) : u ∈ V := by
  obtain ⟨hk, hbarq, _⟩ := p18_cellParams_spec V X hm
  unfold VX at hu; dsimp only at hu; split_ifs at hu with hnull hp0
  · exact hu.elim
  · exact hu.elim
  · exact BARV_SUBSET V 3 _ hbarq
      (SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET _ _ (by rw [hbarq.1]; omega) hu)

private theorem p18_crit_edge_mem_vx (V X : Set V3) (u v : V3)
    (he : ({u, v} : Set V3) ∈ criticalEdgeX V X) : u ∈ VX V X ∧ v ∈ VX V X ∧ u ≠ v := by
  obtain ⟨_, _, _, ⟨u0, v0, hpe, hu0, hv0, hne⟩, _, _⟩ := he
  rcases Set.pair_eq_pair_iff.mp hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu0, hv0, hne⟩
  · exact ⟨hv0, hu0, hne.symm⟩

private theorem p18_crit_family_card (V : Set V3) (u v : V3) (hs : saturated V)
    (hp : Packing V) (hu : u ∈ V) (c2n : ℕ)
    (hc2 : ∀ (W : Set V3) (w : V3), saturated W → Packing W → w ∈ W →
      Nat.card {Y : Set V3 | Y ∈ mcellSet W ∧ w ∈ VX W Y} ≤ c2n) :
    Nat.card {X : Set V3 | X ∈ mcellSet V ∧ ({u, v} : Set V3) ∈ criticalEdgeX V X} ≤ c2n := by
  have hsub : {X | X ∈ mcellSet V ∧ ({u, v} : Set V3) ∈ criticalEdgeX V X} ⊆
      {X | X ∈ mcellSet V ∧ u ∈ VX V X} := fun X hX =>
    ⟨hX.1, (p18_crit_edge_mem_vx V X u v hX.2).1⟩
  have hfin2 : ({X | X ∈ mcellSet V ∧ u ∈ VX V X} : Set (Set V3)).Finite :=
    (FINITE_MCELL_SET_LEMMA_2 V 8 u hp hs).subset fun X hX =>
      ⟨MCELL_SUBSET_BALL8_2 V X u hp hs hX.1 (p18_vx_sub_cell V X u hs hp hX.1 hX.2), hX.1⟩
  refine (?_ : Nat.card _ ≤ Nat.card _).trans (hc2 V u hs hp hu)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard hsub hfin2

/-! ### `SUM_GAMMAX_LMFUN_ESTIMATE`: cluster-sum main assembly -/

theorem SUM_GAMMAX_LMFUN_ESTIMATE : SUM_GAMMAX_LMFUN_ESTIMATE_concl := by
  intro V
  classical
  by_cases hsp : saturated V ∧ Packing V
  swap
  · exact ⟨0, fun _ hsat hpack _ _ _ => absurd ⟨hsat, hpack⟩ hsp⟩
  obtain ⟨hs, hp⟩ := hsp
  obtain ⟨c1, hc1⟩ := p18_BOUND_GAMMA_X_lmfun
  obtain ⟨c2n, hc2⟩ := CARD_MCELL_CONTAINS_POINT_klemma
  obtain ⟨c3, hc3⟩ := BumpP4.BOUND_BETA_BUMP
  obtain ⟨d1, hd1⟩ := PACKING_BALL_BOUNDARY V 0 0 8 hp
  obtain ⟨d3, hd3⟩ := PACKING_BALL_BOUNDARY V 0 0 16 hp
  simp only [add_zero] at hd1 hd3
  set c2 : ℝ := (c2n : ℝ)
  set cc1 : ℝ := max c1 1
  set cc3 : ℝ := max c3 1
  have hc2pos : 0 ≤ c2 := Nat.cast_nonneg _
  have hcc1pos : 0 ≤ cc1 := le_trans zero_le_one (le_max_right c1 1)
  have hcc3pos : 0 ≤ cc3 := le_trans zero_le_one (le_max_right c3 1)
  refine ⟨-(32 * (c2 * cc1 * d1) + 32 * (c2 * cc3 * d3)), fun r hsat hpack hr1 hcc hts => ?_⟩
  set T1 : Set V3 := V ∩ Metric.ball 0 r
  set T3 : Set V3 := {u | u ∈ V ∧ u ∈ Metric.ball 0 r ∧ u ∉ Metric.ball 0 (r - 8)}
  set T3' : Set V3 := {u | u ∈ V ∧ u ∈ Metric.ball 0 r ∧ u ∉ Metric.ball 0 (r - 16)}
  have hT1fin : T1.Finite := hp.finite_inter_ball r
  have hT3sub : T3 ⊆ T1 := fun _ hu => ⟨hu.1, hu.2.1⟩
  have hT3'sub : T3' ⊆ T1 := fun _ hu => ⟨hu.1, hu.2.1⟩
  have hT3fin : T3.Finite := hT1fin.subset hT3sub
  have hT3'fin : T3'.Finite := hT1fin.subset hT3'sub
  have hd1r : (Nat.card T3 : ℝ) ≤ d1 * r ^ 2 := by
    rw [show T3 = (V ∩ Metric.ball 0 r) \ (V ∩ Metric.ball 0 (r - 8)) by
      ext u; simp [T3]; tauto]
    exact hd1 r hr1
  have hd3r : (Nat.card T3' : ℝ) ≤ d3 * r ^ 2 := by
    rw [show T3' = (V ∩ Metric.ball 0 r) \ (V ∩ Metric.ball 0 (r - 16)) by
      ext u; simp [T3']; tauto]
    exact hd3 r hr1
  set B : Set (Set V3) := {X | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
  set B0 : Set (Set V3) := {X | X ∈ B ∧ criticalEdgeX V X = ∅}
  set B1 : Set (Set V3) := {X | X ∈ B ∧ criticalEdgeX V X ≠ ∅}
  have hBfin : B.Finite := FINITE_MCELL_SET_LEMMA V r hp hs
  have hB0fin : B0.Finite := hBfin.subset fun _ hX => hX.1
  have hB1fin : B1.Finite := hBfin.subset fun _ hX => hX.1
  have hB0pos : 0 ≤ setSum B0 (fun X => gammaX V X lmfun) :=
    p18_setSum_nonneg hB0fin _ fun X hX => hts V X hsat hpack hX.1.2 hX.2
  have hBsplit : B = B0 ∪ B1 := by ext X; simp only [B0, B1, Set.mem_union, Set.mem_ofPred]; tauto
  have hB0B1disj : Disjoint B0 B1 := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  set T2 : Set (Set V3) := {y | ∃ u ∈ T1, ∃ v ∈ T1, u ≠ v ∧ y = {u, v} ∧ hl [u, v] ≤ hplus}
  let pairsOf (S : Set V3) : Set (Set V3) :=
    {e | ∃ m ∈ S, ∃ n ∈ S, m ≠ n ∧ dist m n ≤ 2 * hplus ∧ e = {m, n}}
  set T4 := pairsOf T3
  set T4' := pairsOf T3'
  have hT2fin : T2.Finite :=
    ((hT1fin.prod hT1fin).image (fun p : V3 × V3 => ({p.1, p.2} : Set V3))).subset
      fun _ ⟨u, hu, v, hv, _, he, _⟩ => ⟨(u, v), ⟨hu, hv⟩, he.symm⟩
  have hPairsFin : ∀ {S : Set V3}, S.Finite → (pairsOf S).Finite := fun hS =>
    ((hS.prod hS).image (fun p : V3 × V3 => ({p.1, p.2} : Set V3))).subset
      fun _ ⟨m, hm, n, hn, _, _, he⟩ => ⟨(m, n), ⟨hm, hn⟩, he.symm⟩
  have hPairsSub : ∀ {S : Set V3}, S ⊆ T1 → pairsOf S ⊆ T2 := fun hS _ ⟨m, hm, n, hn, hne, hdle, he⟩ =>
    ⟨m, hS hm, n, hS hn, hne, he, by rw [HL_2]; linarith⟩
  have hT4fin : T4.Finite := hPairsFin hT3fin
  have hT4'fin : T4'.Finite := hPairsFin hT3'fin
  have hT4sub : T4 ⊆ T2 := hPairsSub hT3sub
  have hT4'sub : T4' ⊆ T2 := hPairsSub hT3'sub
  have hcritT2 : ∀ X ∈ B, ∀ e ∈ criticalEdgeX V X, e ∈ T2 := by
    intro X hX e he
    rcases he with ⟨u, v, rfl, hex, hlo, hhi⟩
    obtain ⟨huVX, hvVX, huv⟩ := p18_crit_edge_mem_vx V X u v ⟨u, v, rfl, hex, hlo, hhi⟩
    exact ⟨u, ⟨p18_vx_sub_V V X u hX.2 huVX, hX.1 (p18_vx_sub_cell V X u hs hp hX.2 huVX)⟩,
      v, ⟨p18_vx_sub_V V X v hX.2 hvVX, hX.1 (p18_vx_sub_cell V X v hs hp hX.2 hvVX)⟩,
      huv, rfl, hhi⟩
  have hcritXset : ∀ X ∈ B, criticalEdgeX V X = {e | e ∈ T2 ∧ e ∈ criticalEdgeX V X} :=
    fun X hX => Set.ext fun e => ⟨fun he => ⟨hcritT2 X hX e he, he⟩, fun h => h.2⟩
  have hT2pts : ∀ e ∈ T2, ∃ u v : V3, e = {u, v} ∧ u ≠ v ∧
      u ∈ V ∧ u ∈ Metric.ball 0 r ∧ v ∈ V ∧ v ∈ Metric.ball 0 r ∧ dist u v ≤ 2 * hplus := by
    rintro e ⟨u, hu, v, hv, hne, rfl, hle⟩
    exact ⟨u, v, rfl, hne, hu.1, hu.2, hv.1, hv.2, by rw [HL_2] at hle; linarith⟩
  have hfamfin : ∀ e ∈ T2, (cellCluster V e).Finite := fun e he => by
    obtain ⟨u, v, rfl, _, _, _, _, _, _⟩ := hT2pts e he
    exact (FINITE_MCELL_SET_LEMMA_2 V 8 u hp hs).subset fun X hX =>
      ⟨MCELL_SUBSET_BALL8_2 V X u hp hs hX.2 (CRITICAL_EDGEX_SUBSET_MCELL V X _ hp hs hX.2 hX.1 (by simp)), hX.2⟩
  have hfamcard : ∀ e ∈ T2, (Nat.card (cellCluster V e) : ℝ) ≤ c2 := fun e he => by
    obtain ⟨u, v, rfl, _, huV, _, _, _, _⟩ := hT2pts e he
    rw [show cellCluster V {u, v} = {X | X ∈ mcellSet V ∧ ({u, v} : Set V3) ∈ criticalEdgeX V X}
      by ext X; simp only [cellCluster, Set.mem_ofPred]; tauto]
    exact Nat.cast_le.mpr (p18_crit_family_card V u v hs hp huV c2n hc2)
  let inB (s : ℝ) (e : Set V3) : Set (Set V3) := {X | X ∈ cellCluster V e ∧ X ⊆ Metric.ball 0 s}
  let outB (s : ℝ) (e : Set V3) : Set (Set V3) := {X | X ∈ cellCluster V e ∧ ¬(X ⊆ Metric.ball 0 s)}
  have hInFin : ∀ s, ∀ e ∈ T2, (inB s e).Finite := fun _ e he => (hfamfin e he).subset fun _ h => h.1
  have hOutFin : ∀ s, ∀ e ∈ T2, (outB s e).Finite := fun _ e he => (hfamfin e he).subset fun _ h => h.1
  have hSplit : ∀ s e, cellCluster V e = inB s e ∪ outB s e := fun s e => by
    ext X; simp only [inB, outB, Set.mem_union, Set.mem_ofPred]; tauto
  have hDisj : ∀ s e, Disjoint (inB s e) (outB s e) := fun _ _ =>
    Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hSubLe : ∀ {e : Set V3}, e ∈ T2 → ∀ {S : Set (Set V3)}, S ⊆ cellCluster V e →
      ∀ {M : ℝ}, 0 ≤ M → ∀ {f : Set V3 → ℝ}, (∀ X ∈ S, f X ≤ M) → setSum S f ≤ c2 * M := by
    intro e he S hS M hM f hf
    have hSfin : S.Finite := (hfamfin e he).subset hS
    refine (p18_setSum_le hSfin _ _ hf).trans ?_
    rw [p18_setSum_const hSfin M]
    have hcardS : (Nat.card S : ℝ) ≤ (Nat.card (cellCluster V e) : ℝ) := Nat.cast_le.mpr <| by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]; exact Set.ncard_le_ncard hS (hfamfin e he)
    exact mul_le_mul_of_nonneg_right (hcardS.trans (hfamcard e he)) hM
  have hOutEmpty : ∀ {s : ℝ} {e : Set V3}, e ∈ T2 →
      e ∉ pairsOf {u | u ∈ V ∧ u ∈ Metric.ball 0 r ∧ u ∉ Metric.ball 0 (s - 8)} →
      outB s e = ∅ := by
    intro s e he hne
    obtain ⟨u, v, rfl, huv, huV, huB, hvV, hvB, hdle⟩ := hT2pts e he
    refine Set.eq_empty_iff_forall_notMem.mpr fun X ⟨hfam, hnotsub⟩ => ?_
    obtain ⟨p, hpX, hpball⟩ := Set.not_subset.mp hnotsub
    have hsubX := CRITICAL_EDGEX_SUBSET_MCELL V X {u, v} hp hs hfam.2 hfam.1
    have hpu : dist p u < 8 := MCELL_SUBSET_BALL8_2 V X u hp hs hfam.2 (hsubX (by simp)) hpX
    have hpv : dist p v < 8 := MCELL_SUBSET_BALL8_2 V X v hp hs hfam.2 (hsubX (by simp)) hpX
    have hp0 : s ≤ dist p 0 := not_lt.mp fun hc => hpball (Metric.mem_ball.mpr hc)
    exact hne ⟨u, ⟨huV, huB, fun h => by linarith [Metric.mem_ball.mp h, dist_triangle p u 0]⟩,
      v, ⟨hvV, hvB, fun h => by linarith [Metric.mem_ball.mp h, dist_triangle p v 0]⟩,
      huv, hdle, rfl⟩
  -- reweight B1 over T2
  have hreweight : setSum B1 (fun X => gammaX V X lmfun) =
      setSum T2 (fun e => setSum (inB r e) (fun X => gammaX V X lmfun * criticalWeight V X)) := by
    have hstep : ∀ X ∈ B1, gammaX V X lmfun =
        setSum T2 (fun e => if e ∈ criticalEdgeX V X then gammaX V X lmfun * criticalWeight V X else 0) := by
      intro X ⟨hXB, hne⟩
      have hfinC := p18_criticalEdgeX_finite V X
      have hpos : (0 : ℝ) < (Nat.card (criticalEdgeX V X) : ℝ) := Nat.cast_pos.mpr <| by
        obtain ⟨e, he⟩ := Set.ne_empty_iff_nonempty.mp hne
        rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfinC]
        exact Finset.card_pos.mpr ⟨e, hfinC.mem_toFinset.mpr he⟩
      have h1 : setSum (criticalEdgeX V X) (fun _ => gammaX V X lmfun * criticalWeight V X) =
          gammaX V X lmfun := by
        rw [p18_setSum_lmul hfinC, p18_setSum_const hfinC, criticalWeight, mul_comm _ (1 / _),
          div_mul_cancel₀ 1 hpos.ne', mul_one]
      conv_lhs => rw [← h1, hcritXset X hXB, p18_setSum_filter hT2fin]
    rw [p18_setSum_congr hB1fin hstep, p18_setSum_fubini hB1fin hT2fin]
    refine p18_setSum_congr hT2fin fun e _ => ?_
    rw [← p18_setSum_filter hB1fin]
    congr 1
    ext Y
    refine ⟨fun ⟨⟨⟨h1, h2⟩, _⟩, h3⟩ => ⟨⟨h3, h2⟩, h1⟩,
      fun ⟨⟨h3, h2⟩, h1⟩ => ⟨⟨⟨h1, h2⟩, fun hc => Set.notMem_empty e (hc ▸ h3)⟩, h3⟩⟩
  -- per-edge cluster inequality summed over T2
  have hQ1 : 0 ≤ setSum T2 (fun e => setSum (inB r e) (fun X => gammaX V X lmfun * criticalWeight V X)) +
      setSum T2 (fun e => setSum (outB r e) (fun X => gammaX V X lmfun * criticalWeight V X)) +
      setSum T2 (fun e => setSum (cellCluster V e) (fun X => betaBumpV1 V e X)) := by
    rw [p18_setSum_add hT2fin, p18_setSum_add hT2fin]
    refine p18_setSum_nonneg hT2fin _ fun e he => ?_
    have h0 : 0 ≤ setSum (cellCluster V e)
        (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V e X) := by
      simpa only [clusterGamma] using hcc e
    rw [← p18_setSum_add (hfamfin e he),
      hSplit r e, p18_setSum_union (hInFin r e he) (hOutFin r e he) (hDisj r e),
      ← hSplit r e] at h0
    linarith
  -- inner (ball (r - 8)) beta-bump sum vanishes
  have hQ3in : setSum T2 (fun e => setSum (inB (r - 8) e) (fun X => betaBumpV1 V e X)) = 0 := by
    set B8 : Set (Set V3) := {X | X ⊆ Metric.ball 0 (r - 8) ∧ X ∈ mcellSet V}
    have htfin : B8.Finite := FINITE_MCELL_SET_LEMMA_2 V (r - 8) 0 hp hs
    have hstep : ∀ e, setSum (inB (r - 8) e) (fun X => betaBumpV1 V e X) =
        setSum B8 (fun X => if e ∈ criticalEdgeX V X then betaBumpV1 V e X else 0) := fun e => by
      rw [← p18_setSum_filter htfin]; congr 1
      ext X; simp only [inB, cellCluster, B8, Set.mem_ofPred]; tauto
    simp only [hstep]
    rw [p18_setSum_fubini hT2fin htfin]
    refine p18_setSum_eq_zero htfin _ fun X ⟨hsubt, hmX⟩ => ?_
    have hXB : X ∈ B := ⟨hsubt.trans (Metric.ball_subset_ball (by linarith)), hmX⟩
    rw [← p18_setSum_filter hT2fin, ← hcritXset X hXB]
    exact BumpP4.SUM_BETA_BUMP_LEMMA V X hs hp hmX
  -- T2 remainder bounds via T4 / T4'
  have hT2Q2 : setSum T2 (fun e => setSum (outB r e)
      (fun X => gammaX V X lmfun * criticalWeight V X)) ≤ 32 * (c2 * cc1 * d1) * r ^ 2 := by
    rw [← p18_setSum_superset_eq hT4fin hT2fin hT4sub _ fun e he hne => by
      rw [hOutEmpty he hne]; exact p18_setSum_eq_zero Set.finite_empty _ fun _ h => h.elim]
    refine (p18_setSum_le hT4fin _ _ fun e he => hSubLe (S := outB r e) (hT4sub he) (fun _ h => h.1) hcc1pos fun X hX => ?_).trans
      (by simpa only [mul_assoc] using p18_pair_sum_bound hp hT3fin hT3sub hd1r (mul_nonneg hc2pos hcc1pos))
    have hgm : gammaX V X lmfun ≤ cc1 := (hc1 V X hp hs hX.1.2).trans (le_max_left _ _)
    have hW0 : 0 ≤ criticalWeight V X := div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hW1 : criticalWeight V X ≤ 1 := by
      unfold criticalWeight
      by_cases h0 : Nat.card (criticalEdgeX V X) = 0
      · simp [h0]
      · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))).mpr
          (by exact_mod_cast Nat.pos_of_ne_zero h0)
    nlinarith
  have hT2Q3 : setSum T2 (fun e => setSum (cellCluster V e) (fun X => betaBumpV1 V e X)) ≤
      32 * (c2 * cc3 * d3) * r ^ 2 := by
    have hQ3split : setSum T2 (fun e => setSum (cellCluster V e) (fun X => betaBumpV1 V e X)) =
        setSum T2 (fun e => setSum (inB (r - 8) e) (fun X => betaBumpV1 V e X)) +
        setSum T2 (fun e => setSum (outB (r - 8) e) (fun X => betaBumpV1 V e X)) := by
      rw [p18_setSum_add hT2fin]
      exact p18_setSum_congr hT2fin fun e he => by
        rw [hSplit (r - 8) e, p18_setSum_union (hInFin _ e he) (hOutFin _ e he) (hDisj _ e)]
    rw [hQ3split, hQ3in, zero_add, ← p18_setSum_superset_eq hT4'fin hT2fin hT4'sub _ fun e he hne => by
      have hne' : e ∉ pairsOf {u | u ∈ V ∧ u ∈ Metric.ball 0 r ∧ u ∉ Metric.ball 0 (r - 8 - 8)} := by
        rwa [show r - 8 - 8 = r - 16 by ring]
      rw [hOutEmpty (s := r - 8) he hne']
      exact p18_setSum_eq_zero Set.finite_empty _ fun _ h => h.elim]
    refine (p18_setSum_le hT4'fin _ _ fun e he => hSubLe (S := outB (r - 8) e) (hT4'sub he) (fun _ h => h.1) hcc3pos fun X hX =>
      (hc3 V X e hs hp hX.1.2 hX.1.1).trans (le_max_left _ _)).trans
      (by simpa only [mul_assoc] using p18_pair_sum_bound hp hT3'fin hT3'sub hd3r (mul_nonneg hc2pos hcc3pos))
  -- final assembly
  rw [hBsplit, p18_setSum_union hB0fin hB1fin hB0B1disj, hreweight]
  linarith

end

end Kepler.Text
