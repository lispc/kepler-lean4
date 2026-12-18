module

public import Kepler.Text.Packing.Tskajxy.Cell4Gamma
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
# TSKAJXY 3-Cell `gammaX` Identity (`gammaX_gamma3f`) and `HJKDESR1a_1cell`

Proves the 3-cell Marchal functional identity `gammaX_gamma3f` (`TSKAJXY1.hl:3730`)
and the numeric 1-cell positivity seed `HJKDESR1a_1cell` (`TSKAJXY1.hl:5652`).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

private theorem p20g_isClosed_voronoiList (V : Set V3) (wl : List V3) :
    IsClosed (voronoiList V wl) := by
  rw [voronoiList, voronoiSet]
  refine isClosed_sInter fun K hK => ?_
  obtain ⟨w, _, rfl⟩ := hK
  have h : voronoiClosed V w = ⋂ u ∈ V, {x : V3 | dist x w ≤ dist x u} := by
    ext x; simp [voronoiClosed]
  rw [h]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (Continuous.dist continuous_id continuous_const)
      (Continuous.dist continuous_id continuous_const)

private theorem p20g_closestPoint_mem {K : Set V3} {x : V3} (hne : K.Nonempty)
    (hc : IsClosed K) : closestPoint K x ∈ K := by
  obtain ⟨k0, hk0⟩ := hne
  have hcomp : IsCompact (K ∩ Metric.closedBall x (dist k0 x)) :=
    (isCompact_closedBall x (dist k0 x)).inter_left hc
  obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn ⟨k0, hk0, Metric.mem_closedBall.2 le_rfl⟩
    (Continuous.dist continuous_const continuous_id).continuousOn
  have hmin' : ∀ z ∈ K, dist x y ≤ dist x z := fun z hz => by
    by_cases hz' : z ∈ Metric.closedBall x (dist k0 x)
    · exact hmin ⟨hz, hz'⟩
    · have hgt : dist k0 x < dist x z := by
        by_contra hc'; exact hz' (Metric.mem_closedBall.2 (dist_comm z x ▸ le_of_not_gt hc'))
      have h2 : dist x y ≤ dist x k0 := hmin ⟨hk0, Metric.mem_closedBall.2 le_rfl⟩
      rw [dist_comm x k0] at h2; exact h2.trans hgt.le
  exact (Classical.epsilon_spec (p := fun w : V3 => w ∈ K ∧ ∀ z ∈ K, dist x w ≤ dist x z)
    ⟨y, hy.1, hmin'⟩).1

private theorem p20g_hull4_coplanar_null {X : Set V3} {p q r t : V3}
    (hX : X = convexHull ℝ ({p, q, r, t} : Set V3))
    (hcop : Coplanar ({p, q, r, t} : Set V3)) : volume X = 0 := by
  obtain ⟨pl, ql, rl, hsub⟩ := hcop
  have hsub2 : X ⊆ (affineSpan ℝ ({pl, ql, rl} : Set V3) : Set V3) := by
    rw [hX]
    refine convexHull_min (fun z hz => ?_) (affineSpan ℝ ({pl, ql, rl} : Set V3)).convex
    rcases hz with rfl | rfl | rfl | rfl <;> exact hsub (by simp)
  have hW : affineSpan ℝ ({pl, ql, rl} : Set V3) ≤
      AffineSubspace.mk' pl (Submodule.span ℝ ({ql - pl, rl - pl} : Set V3)) := by
    rw [affineSpan_le]
    rintro z (rfl | rfl | rfl)
    · exact AffineSubspace.mem_mk'.mpr (by rw [vsub_self]; exact Submodule.zero_mem _)
    · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (by simp [vsub_eq_sub]))
    · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (by simp [vsub_eq_sub]))
  have hspan : (affineSpan ℝ ({pl, ql, rl} : Set V3) : Set V3) ⊆
      (fun z : V3 => pl + z) '' (Submodule.span ℝ ({ql - pl, rl - pl} : Set V3)) :=
    fun z hz => ⟨z -ᵥ pl, AffineSubspace.mem_mk'.mp (hW hz), by simp⟩
  exact le_antisymm ((measure_mono (hsub2.trans hspan)).trans_eq (p20k_plane_null pl _ _)) zero_le

private theorem p20g_mcell3_cond {V X : Set V3} {a b c d : V3}
    (hXW : X = mcell 3 V [a, b, c, d]) (hneX : X ≠ ∅) :
    hl (truncateSimplex 2 [a, b, c, d]) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl [a, b, c, d] := by
  by_contra hc
  exact hneX (by rw [hXW]; change mcell3 V [a, b, c, d] = ∅; simp [mcell3, hc])

private theorem p20g_apex_dist3 (V X : Set V3) (a b c d : V3)
    (hs : saturated V) (hp : Packing V) (hbarW : barV V 3 [a, b, c, d])
    (hXW : X = mcell 3 V [a, b, c, d]) (hneX : X ≠ ∅) :
    dist (mxi V [a, b, c, d]) a = Real.sqrt 2 ∧
      dist (mxi V [a, b, c, d]) b = Real.sqrt 2 ∧
      dist (mxi V [a, b, c, d]) c = Real.sqrt 2 := by
  obtain ⟨hlow, hhigh⟩ := p20g_mcell3_cond hXW hneX
  have hT2 := (TRUNCATE_SIMPLEX_EXPLICIT_2 a b c d).2
  have hT3 := TRUNCATE_SIMPLEX_EXPLICIT_3 a b c d
  have hsubV : setOfList [a, b, c, d] ⊆ V := (hbarW.2 [a, b, c, d] ⟨⟨[], rfl⟩, by simp⟩).2.1
  have hne_of_dim : ∀ {S : Set V3}, 0 ≤ affDim S → S.Nonempty := fun {S} h => by
    by_contra hc
    have he : S = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => hc ⟨x, hx⟩
    rw [he, affDim_empty] at h; norm_num at h
  have hK2ne : (voronoiList V [a, b, c]).Nonempty := hne_of_dim <| by
    have h2 := (hbarW.2 [a, b, c] ⟨INITIAL_SUBLIST_APPEND [a, b, c] [d], by simp⟩).2.2
    simp only [List.length_cons, List.length_nil] at h2; omega
  have hK3ne : (voronoiList V [a, b, c, d]).Nonempty := hne_of_dim <| by
    have h3 := (hbarW.2 [a, b, c, d] ⟨⟨[], rfl⟩, by simp⟩).2.2
    simp only [List.length_cons, List.length_nil] at h3; omega
  have hw2 : omegaListN V [a, b, c, d] 2 ∈ voronoiList V [a, b, c] :=
    hT2 ▸ p20g_closestPoint_mem (hT2.symm ▸ hK2ne) (p20g_isClosed_voronoiList V _)
  have hw3 : omegaListN V [a, b, c, d] 3 ∈ voronoiList V [a, b, c] := by
    have h3 : omegaListN V [a, b, c, d] 3 ∈ voronoiList V (truncateSimplex 3 [a, b, c, d]) :=
      p20g_closestPoint_mem (hT3.symm ▸ hK3ne) (p20g_isClosed_voronoiList V _)
    rw [hT3] at h3
    unfold voronoiList voronoiSet at h3 ⊢
    refine Set.sInter_mono (fun K hK => ?_) h3
    obtain ⟨v, hv, rfl⟩ := hK
    refine ⟨v, ?_, rfl⟩
    simp only [setOfList, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    tauto
  obtain ⟨s, hseg, hdistS, hsmx⟩ :=
    MXI_EXPLICIT V [a, b, c, d] a b c d hs hp hbarW rfl hlow hhigh
  have hconv : Convex ℝ (voronoiList V [a, b, c]) :=
    convex_sInter fun K hK => by obtain ⟨w, _, rfl⟩ := hK; exact CONVEX_VORONOI_CLOSED V w
  have hmxi_mem : mxi V [a, b, c, d] ∈ voronoiList V [a, b, c] :=
    convexHull_min (s := {omegaListN V [a, b, c, d] 2, omegaListN V [a, b, c, d] 3})
      (fun _ hz => by rcases hz with rfl | rfl; exacts [hw2, hw3]) hconv
      (by rw [convexHull_pair, ← hsmx]; exact hseg)
  have hda : dist (mxi V [a, b, c, d]) a = Real.sqrt 2 := by
    rw [← hsmx, dist_comm]; exact hdistS
  have heq_dist : ∀ x ∈ ({a, b, c} : Set V3), dist (mxi V [a, b, c, d]) x = Real.sqrt 2 := by
    intro x hx
    have hcA : mxi V [a, b, c, d] ∈ voronoiClosed V a :=
      hmxi_mem _ ⟨a, by simp [setOfList], rfl⟩
    have hx_list : x ∈ setOfList [a, b, c] := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp [setOfList]
    have hcX : mxi V [a, b, c, d] ∈ voronoiClosed V x := hmxi_mem _ ⟨x, hx_list, rfl⟩
    have hxV : x ∈ V := hsubV (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp [setOfList])
    have haV : a ∈ V := hsubV (by simp [setOfList])
    rw [← hda]
    exact le_antisymm (hcX a haV) (hcA x hxV)
  exact ⟨hda, heq_dist b (by simp), heq_dist c (by simp)⟩

private theorem p20g_perm_wit3 (V : Set V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hne : mcell 3 V [u0, u1, u2, u3] ≠ ∅) (p : Equiv.Perm ℕ)
    (hperm : permutes p (Set.Icc 0 2)) (hfixp : ∀ j : ℕ, 3 ≤ j → p j = j) :
    barV V 3 (leftActionList p [u0, u1, u2, u3]) ∧
      mcell 3 V (leftActionList p [u0, u1, u2, u3]) = mcell 3 V [u0, u1, u2, u3] :=
  ⟨QZKSYKG1 hs hp hb (by simp) hne hperm hfixp rfl,
   RVFXZBU (by simp) hs hp hb hperm hfixp⟩

private theorem p20g_swap_perm {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) :
    permutes (Equiv.swap i j) (Set.Icc 0 2) ∧ ∀ k : ℕ, 3 ≤ k → Equiv.swap i j k = k := by
  refine ⟨fun x => ?_, fun k hk => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩
  rw [Equiv.swap_apply_def]; split_ifs <;> simp <;> omega

private theorem p20g_dihX_edge (V X : Set V3) (u0 u1 u2 : V3)
    (hs : saturated V) (hp : Packing V) (hn : ¬ nullSet X)
    (hcol3 : ¬ Collinear ℝ ({u0, u1, u2} : Set V3))
    {a b c d : V3} (hW : X = mcell 3 V [a, b, c, d])
    (hbarW : barV V 3 [a, b, c, d])
    (htri : ({a, b, c} : Set V3) = ({u0, u1, u2} : Set V3)) :
    dihX V X (a, b) =
      dihY (dist a b) (dist a c) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (dist b c) := by
  have hXne : X ≠ ∅ := fun h => hn (by rw [h]; exact measure_empty)
  have hnabc : ¬ Collinear ℝ ({a, b, c} : Set V3) := htri.symm ▸ hcol3
  have hex : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧
      initialSublist [a, b] p.2 := ⟨(3, [a, b, c, d]), by omega, hbarW, hW, ⟨[c, d], rfl⟩⟩
  have heps : (cellParamsD V X [a, b]).1 ≤ 4 ∧ barV V 3 (cellParamsD V X [a, b]).2 ∧
      X = mcell (cellParamsD V X [a, b]).1 V (cellParamsD V X [a, b]).2 ∧
      initialSublist [a, b] (cellParamsD V X [a, b]).2 :=
    Classical.epsilon_spec (p := fun p : ℕ × List V3 =>
      p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧ initialSublist [a, b] p.2) hex
  obtain ⟨_, hbarQ, hXw, ⟨yl, hy⟩⟩ := heps
  have hq1 : (cellParamsD V X [a, b]).1 = 3 :=
    MCELL_CELL_PARAMETERS_D_EXIST V [a, b, c, d] [a, b] 3 X (by omega) hp hs hW hbarW
      ⟨[c, d], rfl⟩ hn
  have hXQ : X = mcell 3 V (cellParamsD V X [a, b]).2 := hq1 ▸ hXw
  obtain ⟨v, w, hyl⟩ : ∃ v w, yl = [v, w] := by
    have hlen := hbarQ.1; rw [hy] at hlen
    rcases yl with _ | ⟨v, _ | ⟨w, _ | _⟩⟩ <;> simp at hlen
    exact ⟨v, w, rfl⟩
  have hq2 : (cellParamsD V X [a, b]).2 = [a, b, v, w] := by rw [hy, hyl]; rfl
  rw [hq2] at hbarQ hXQ
  have hsetQ : setOfList [a, b, v] = ({a, b, c} : Set V3) := by
    have h3 : V ∩ X = setOfList [a, b, v] := by
      rw [hXQ, ← (TRUNCATE_SIMPLEX_EXPLICIT_2 a b v w).2]
      exact LEPJBDJ V [a, b, v, w] 3 hs hp hbarQ (by omega) (by omega) (hXQ ▸ hXne)
    have h2 : V ∩ X = setOfList [a, b, c] := by
      rw [hW, ← (TRUNCATE_SIMPLEX_EXPLICIT_2 a b c d).2]
      exact LEPJBDJ V [a, b, c, d] 3 hs hp hbarW (by omega) (by omega) (hW ▸ hXne)
    rw [← h3, h2]; ext z; simp [setOfList]
  have hdW := p20k_barV_distinct (x0 := a) (x1 := b) (x2 := v) (x3 := w) hbarQ
  have hvc : v = c := by
    have hvin : v ∈ ({a, b, c} : Set V3) := hsetQ ▸ (by simp [setOfList] : v ∈ setOfList [a, b, v])
    rcases hvin with h | h | h
    · exact absurd h.symm hdW.2.1
    · exact absurd h.symm hdW.2.2.2.1
    · exact h
  rcases hvc with rfl
  obtain ⟨gpa, gpb, gpc⟩ := p20g_apex_dist3 V X a b v w hs hp hbarQ hXQ hXne
  have hncQ : ¬ Coplanar ({a, b, v, mxi V [a, b, v, w]} : Set V3) := fun hcop => by
    have hcq := p20g_mcell3_cond hXQ hXne
    have hxhull : X = convexHull ℝ ({a, b, v, mxi V [a, b, v, w]} : Set V3) := by
      rw [hXQ]; change mcell3 V [a, b, v, w] = _
      unfold mcell3; split_ifs with h
      · rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 a b v w).2]
        congr 1; ext z; simp [setOfList]; tauto
      · exact absurd hcq h
    exact hn (p20g_hull4_coplanar_null hxhull hcop)
  have hnc2 : ¬ Collinear ℝ ({a, b, mxi V [a, b, v, w]} : Set V3) := fun hcol =>
    hncQ (p20k_cop_of_col (w := v) hdW.1 hcol (fun _ hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto))
  have f1 := DIHV_EQ_DIH_Y_4PT_B a b v (mxi V [a, b, v, w]) hnabc hnc2
  simp only [dihX, hn, ite_false, hq1, Nat.reduceEqDiff, ite_true, hq2, dihu3, elV,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [f1, dist_comm a (mxi V [a, b, v, w]), gpa, dist_comm v (mxi V [a, b, v, w]), gpc,
    dist_comm b (mxi V [a, b, v, w]), gpb]

private theorem p20g_dihY_rev (a b c d e f : ℝ) :
    dihY a b c d e f = dihY a f e d c b := by
  unfold dihY dihXf
  rw [show deltaX (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) =
      deltaX (a * a) (f * f) (e * e) (d * d) (c * c) (b * b) by unfold deltaX; ring,
    show deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) =
      deltaX4 (a * a) (f * f) (e * e) (d * d) (c * c) (b * b) by unfold deltaX4; ring]

private theorem p20g_edge_term_eps2 {V X : Set V3} {u v : V3} (huv : u ≠ v) (f : ℝ → ℝ)
    (hsym : dihX V X (v, u) = dihX V X (u, v)) (q : V3 × V3)
    (hq : ({u, v} : Set V3) = {q.1, q.2}) :
    dihX V X q * f (hl [q.1, q.2]) = dihX V X (u, v) * f (hl [u, v]) := by
  rcases q with ⟨a, b⟩
  rcases p20k_pair_eq_pair huv hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [hsym, HL_2, HL_2, dist_comm v u]

private theorem p20g_setSum_triple {α : Type*} {a b c : α} (f : α → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    setSum ({a, b, c} : Set α) f = f a + f b + f c := by
  unfold setSum
  simp only [Set.toFinite, dite_true, Set.Finite.toFinset_insert, Set.Finite.toFinset_singleton]
  simp [hab, hac, hbc, add_assoc]

private theorem p20g_sol_tetra {X : Set V3} {p q r m : V3} {dpq dpr dqr : ℝ}
    (hX : X = convexHull ℝ ({p, q, r, m} : Set V3))
    (hnc : ¬ Coplanar ({p, q, r, m} : Set V3))
    (hpq : p ≠ q) (hpr : p ≠ r) (hpm' : p ≠ m)
    (hdpq : dist p q = dpq) (hdpr : dist p r = dpr) (hdqr : dist q r = dqr)
    (hpm : dist p m = Real.sqrt 2) (hqm : dist q m = Real.sqrt 2) (hrm : dist r m = Real.sqrt 2) :
    sol p X = solY dpq dpr (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) dqr := by
  have hncf : ∀ {a b c : V3} (d : V3), a ≠ b →
      (∀ z, z ∈ ({p, q, r, m} : Set V3) → z ∈ ({a, b, c, d} : Set V3)) →
      ¬ Collinear ℝ ({a, b, c} : Set V3) :=
    fun d hab hsub hcol => hnc (p20k_cop_of_col (w := d) hab hcol hsub)
  have s := SOL_SOLID_TRIANGLE (a := dihV p q r m) (b := dihV p r m q) (c := dihV p m q r)
    p q r m hnc rfl rfl rfl
  rw [← hX] at s
  rw [DIHV_EQ_DIH_Y_4PT_B p q r m (hncf m hpq fun _ h => h)
      (hncf r hpq fun _ h => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢; tauto),
    DIHV_EQ_DIH_Y_4PT_B p r m q
      (hncf q hpr fun _ h => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢; tauto)
      (hncf m hpr fun _ h => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢; tauto),
    DIHV_EQ_DIH_Y_4PT_B p m q r
      (hncf r hpm' fun _ h => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢; tauto)
      (hncf q hpm' fun _ h => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢; tauto),
    hdpq, hdpr, hpm, hqm, hrm, dist_comm m r, hrm, dist_comm m q, hqm, hdqr,
    dist_comm r q, hdqr] at s
  exact s

/-- HOL `gammaX_gamma3f` (TSKAJXY1.hl:4178). -/
theorem gammaX_gamma3f (V X : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (y4 y5 y6 : ℝ) (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hX : X = mcell 3 V ul) (hn : ¬ nullSet X) (hul : ul = [u0, u1, u2, u3])
    (hy4 : dist u1 u2 = y4) (hy5 : dist u0 u2 = y5) (hy6 : dist u0 u1 = y6) :
    volume.real X = volY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 ∧
      sol u0 X = solY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 ∧
      sol u1 X = solY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5 ∧
      sol u2 X = solY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ∧
      dihX V X (u0, u1) = dihY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5 ∧
      dihX V X (u0, u2) = dihY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 ∧
      dihX V X (u1, u2) = dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ∧
      gammaX V X lmfun = gamma3f y4 y5 y6 (Real.sqrt 2) lmfun := by
  subst hul
  have hd := p20k_barV_distinct hb
  have e10 : dist u1 u0 = y6 := dist_comm u1 u0 ▸ hy6
  have e20 : dist u2 u0 = y5 := dist_comm u2 u0 ▸ hy5
  have e21 : dist u2 u1 = y4 := dist_comm u2 u1 ▸ hy4
  have hXne : X ≠ ∅ := fun h => hn (by rw [h]; exact measure_empty)
  set m := mxi V [u0, u1, u2, u3]
  obtain ⟨dm0, dm1, dm2⟩ := p20g_apex_dist3 V X u0 u1 u2 u3 hs hp hb hX hXne
  have d0m : dist u0 m = Real.sqrt 2 := dist_comm u0 m ▸ dm0
  have d1m : dist u1 m = Real.sqrt 2 := dist_comm u1 m ▸ dm1
  have d2m : dist u2 m = Real.sqrt 2 := dist_comm u2 m ▸ dm2
  have hcq := p20g_mcell3_cond hX hXne
  have hX3u : X = convexHull ℝ ({u0, u1, u2, m} : Set V3) := by
    rw [hX]; change mcell3 V [u0, u1, u2, u3] = _
    unfold mcell3; split_ifs with h
    · rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
      congr 1; ext z; simp only [setOfList, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_false]; tauto
    · exact absurd hcq h
  have hnc : ¬ Coplanar ({u0, u1, u2, m} : Set V3) := fun hcop =>
    hn (p20g_hull4_coplanar_null hX3u hcop)
  have hVX : VX V X = ({u0, u1, u2} : Set V3) := by
    rw [HDTFNFZ (v := u0) hs hp hb hX hn, hX,
      LEPJBDJ V [u0, u1, u2, u3] 3 hs hp hb (by omega) (by omega) (hX ▸ hXne),
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
    ext z; simp [setOfList]
  have hcol3 : ¬ Collinear ℝ ({u0, u1, u2} : Set V3) := fun hcol =>
    hnc (p20k_cop_of_col hd.1 hcol (fun _ hz => hz))
  have hne_m : ∀ {x : V3}, dist x m = Real.sqrt 2 → x ≠ m := fun hdx h => by
    rw [h, dist_self] at hdx; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hvol : volume.real X = volY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := by
    have hX3m : X = convexHull ℝ ({m, u0, u1, u2} : Set V3) := by
      rw [hX3u]; congr 1; ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hX3m, volume_real_convexHull_tetra m u0 u1 u2, dm0, dm1, dm2, hy4, hy5, hy6]
    simp [volY, volXf, sq]
  have eq021 : ({u0, u2, u1, m} : Set V3) = {u0, u1, u2, m} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have eq102 : ({u1, u0, u2, m} : Set V3) = {u0, u1, u2, m} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have eq210 : ({u2, u1, u0, m} : Set V3) = {u0, u1, u2, m} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have s0 := p20g_sol_tetra (eq021.symm ▸ hX3u) (eq021.symm ▸ hnc)
    hd.2.1 hd.1 (hne_m d0m) hy5 hy6 e21 d0m d2m d1m
  have s1 := p20g_sol_tetra (eq102.symm ▸ hX3u) (eq102.symm ▸ hnc)
    hd.1.symm hd.2.2.2.1 (hne_m d1m) e10 hy4 hy5 d1m d0m d2m
  have s2 := p20g_sol_tetra (eq210.symm ▸ hX3u) (eq210.symm ▸ hnc)
    hd.2.2.2.1.symm hd.2.1.symm (hne_m d2m) e21 e20 e10 d2m d1m d0m
  -- Permutations of `[u0, u1, u2, u3]` fixing index 3
  have mk_dih : ∀ {a b c : V3} (p : Equiv.Perm ℕ),
      permutes p (Set.Icc 0 2) → (∀ j, 3 ≤ j → p j = j) →
      leftActionList p [u0, u1, u2, u3] = [a, b, c, u3] →
      ({a, b, c} : Set V3) = {u0, u1, u2} →
      dihX V X (a, b) =
        dihY (dist a b) (dist a c) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (dist b c) := by
    intro a b c p hpm hfx hla htri
    have hw := p20g_perm_wit3 V u0 u1 u2 u3 hs hp hb (hX ▸ hXne) p hpm hfx
    rw [hla] at hw
    exact p20g_dihX_edge V X u0 u1 u2 hs hp hn hcol3 (hX.trans hw.2.symm) hw.1 htri
  have hsw01 := p20g_swap_perm (i := 0) (j := 1) (by omega) (by omega)
  have hsw12 := p20g_swap_perm (i := 1) (j := 2) (by omega) (by omega)
  have hsw02 := p20g_swap_perm (i := 0) (j := 2) (by omega) (by omega)
  have dX01 := p20g_dihX_edge V X u0 u1 u2 hs hp hn hcol3 hX hb rfl
  have dX10 := mk_dih (a := u1) (b := u0) (c := u2) (Equiv.swap 0 1) hsw01.1 hsw01.2
    (by simp [leftActionList, List.range_succ, Equiv.swap_apply_def]) (by ext; simp; tauto)
  have dX02 := mk_dih (a := u0) (b := u2) (c := u1) (Equiv.swap 1 2) hsw12.1 hsw12.2
    (by simp [leftActionList, List.range_succ, Equiv.swap_apply_def]) (by ext; simp; tauto)
  have dX21 := mk_dih (a := u2) (b := u1) (c := u0) (Equiv.swap 0 2) hsw02.1 hsw02.2
    (by simp [leftActionList, List.range_succ, Equiv.swap_apply_def]) (by ext; simp; tauto)
  have dX20 := mk_dih (a := u2) (b := u0) (c := u1) ((Equiv.swap 0 1).trans (Equiv.swap 0 2))
    (fun x => (hsw01.1 x).trans (hsw02.1 _))
    (fun j hj => by simp [Equiv.trans_apply, hsw01.2 j hj, hsw02.2 j hj])
    (by simp [leftActionList, List.range_succ, Equiv.swap_apply_def])
    (by ext; simp; tauto)
  have dX12 := mk_dih (a := u1) (b := u2) (c := u0) ((Equiv.swap 0 2).trans (Equiv.swap 0 1))
    (fun x => (hsw02.1 x).trans (hsw01.1 _))
    (fun j hj => by simp [Equiv.trans_apply, hsw02.2 j hj, hsw01.2 j hj])
    (by simp [leftActionList, List.range_succ, Equiv.swap_apply_def])
    (by ext; simp; tauto)
  have fD01 : dihX V X (u0, u1) = dihY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5 := by
    rw [dX01, hy6, hy5, hy4]; exact p20g_dihY_rev _ _ _ _ _ _
  have fD10 : dihX V X (u1, u0) = dihY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5 := by
    rw [dX10, e10, hy4, hy5]
  have fD02 : dihX V X (u0, u2) = dihY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 := by
    rw [dX02, hy5, hy6, e21]
  have fD20 : dihX V X (u2, u0) = dihY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 := by
    rw [dX20, e20, e21, hy6]; exact p20g_dihY_rev _ _ _ _ _ _
  have fD12 : dihX V X (u1, u2) = dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 := by
    rw [dX12, hy4, e10, e20]; exact p20g_dihY_rev _ _ _ _ _ _
  have fD21 : dihX V X (u2, u1) = dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 := by
    rw [dX21, e21, e20, e10]
  have hedges : edgeX V X = ({({u1, u0} : Set V3), {u0, u2}, {u2, u1}} : Set (Set V3)) := by
    ext e; simp only [edgeX, Set.mem_ofPred_eq, hVX]
    constructor
    · rintro ⟨a, b, rfl, ha, hbv, hab⟩
      rcases ha with rfl | rfl | rfl <;> rcases hbv with rfl | rfl | rfl <;>
        first | exact absurd rfl hab | simp [Set.pair_comm]
    · rintro (rfl | rfl | rfl)
      · exact ⟨u1, u0, rfl, by simp, by simp, hd.1.symm⟩
      · exact ⟨u0, u2, rfl, by simp, by simp, hd.2.1⟩
      · exact ⟨u2, u1, rfl, by simp, by simp, hd.2.2.2.1.symm⟩
  refine ⟨hvol, s0, s1, s2, fD01, fD02, fD12, ?_⟩
  unfold gammaX gamma3f vol3r vol3f
  rw [hvol, show totalSolid V X = sol u0 X + sol u1 X + sol u2 X from by
      unfold totalSolid; rw [hVX]; exact p20g_setSum_triple _ hd.1 hd.2.1 hd.2.2.2.1,
    s0, s1, s2, hedges, p20g_setSum_triple _
      (p20k_pair_ne_gen hd.1.symm hd.1.symm hd.2.2.2.1)
      (p20k_pair_ne_gen2 hd.1.symm hd.2.1 hd.1)
      (p20k_pair_ne_gen hd.2.1 hd.2.1 hd.1)]
  rw [p20g_edge_term_eps2 hd.1.symm lmfun (fD01.trans fD10.symm) _
      (Classical.epsilon_spec (p := fun r : V3 × V3 => ({u1, u0} : Set V3) = {r.1, r.2}) ⟨(u1, u0), rfl⟩),
    p20g_edge_term_eps2 hd.2.1 lmfun (fD20.trans fD02.symm) _
      (Classical.epsilon_spec (p := fun r : V3 × V3 => ({u0, u2} : Set V3) = {r.1, r.2}) ⟨(u0, u2), rfl⟩),
    p20g_edge_term_eps2 hd.2.2.2.1.symm lmfun (fD12.trans fD21.symm) _
      (Classical.epsilon_spec (p := fun r : V3 × V3 => ({u2, u1} : Set V3) = {r.1, r.2}) ⟨(u2, u1), rfl⟩),
    fD10, fD02, fD21, HL_2, HL_2, HL_2, e10, hy5, e21]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, ite_true]
  unfold solY; ring

/-- HOL `HJKDESR1a_1cell` (TSKAJXY1.hl:5652). -/
theorem HJKDESR1a_1cell : 0 < 8 * Real.pi * Real.sqrt 2 / 3 - 8 * mm1 := by
  have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  have ha : Real.arccos (1 / 3) ≤ Real.pi / 2 - 1 / 3 := by
    have hstep := Real.arccos_le_arccos
      ((Real.cos_pi_div_two_sub (1 / 3)).trans_le (Real.sin_lt (by norm_num)).le)
    rwa [Real.arccos_cos (by linarith) (by linarith)] at hstep
  have hsol : sol0 ≤ Real.pi / 2 - 1 := by change 3 * Real.arccos (1 / 3) - Real.pi ≤ _; linarith
  have htau : 0 < tau0 := by change 0 < 4 * Real.pi - 20 * sol0; linarith
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]; norm_num
  have key : 0 < Real.pi * tau0 - 6 * sol0 := by
    have h1 : Real.pi * tau0 - 6 * sol0 = 4 * Real.pi ^ 2 - (20 * Real.pi + 6) * sol0 := by
      change Real.pi * (4 * Real.pi - 20 * sol0) - 6 * sol0 = _; ring
    rw [h1]
    have h3 := mul_le_mul_of_nonneg_left hsol (show (0 : ℝ) ≤ 20 * Real.pi + 6 by positivity)
    nlinarith [hpi1, hpi2]
  change 0 < 8 * Real.pi * Real.sqrt 2 / 3 - 8 * (sol0 * Real.sqrt 8 / tau0)
  rw [h8, show 8 * Real.pi * Real.sqrt 2 / 3 - 8 * (sol0 * (2 * Real.sqrt 2) / tau0) =
    8 * Real.sqrt 2 / (3 * tau0) * (Real.pi * tau0 - 6 * sol0) by field_simp; ring]
  positivity

end Kepler.Text
