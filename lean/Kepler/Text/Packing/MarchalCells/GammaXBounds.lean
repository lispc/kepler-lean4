module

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
public import Kepler.Text.Packing.MarchalCells.QzksykgCover
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Fan.Polytope
public import Kepler.Geom.LuneVolume
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Kepler.Text.Packing.MarchalCells.AnnulusBoundary
public import Kepler.Text.Packing.MarchalCells.SmallestAngle
public import Kepler.Text.Packing.MarchalCells.CellRigidity
public import Kepler.Text.Packing.MarchalCells.DihedralSymmetry

@[expose] public section

/-!
# Marchal Cells: Cell Vertex Cardinality and `gammaX` Uniform Bounds (`marchal3.hl`)
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

noncomputable def gammaY (V : Set V3) (X : Set V3) (f : ℝ → ℝ) : Set V3 → ℝ :=
  fun e => if e ∈ edgeX V X then
    dihX V X (pairOf e) * f (hl [(pairOf e).1, (pairOf e).2])
  else 0

theorem BETA_SET_2_THM {β : Type*} [Nonempty β] (g : Set V3 → β) (u0 v0 : V3) :
    patternPair (fun u v => g {u, v}) {u0, v0} = g {u0, v0} :=
  pre_beta _ _ _ ⟨g, fun _ _ => rfl⟩

theorem SUM_PAIR_2_SET (f : Set V3 → ℝ) (s : Set V3) (d : ℝ) (hs : s.Finite) :
    setSum {p : V3 × V3 | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ d}
        (fun p => f {p.1, p.2}) =
      2 * setSum {e : Set V3 | ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ dist m n ≤ d ∧ e = {m, n}} f := by
  let O : Set (V3 × V3) := {p | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ d}
  let E : Set (Set V3) := {e | ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ dist m n ≤ d ∧ e = {m, n}}
  let φ : V3 × V3 → Set V3 := fun p => {p.1, p.2}
  have hOfin : O.Finite := (hs.prod hs).subset fun p hp => ⟨hp.1, hp.2.1⟩
  have hEeq : E = φ '' O := by
    ext e; simp only [E, O, φ, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨m, hm, n, hn, hne, hd, he⟩ => ⟨(m, n), ⟨hm, hn, hne, hd⟩, he.symm⟩,
           fun ⟨p, ⟨hm, hn, hne, hd⟩, he⟩ => ⟨p.1, hm, p.2, hn, hne, hd, he.symm⟩⟩
  have hEfin : E.Finite := hEeq ▸ hOfin.image φ
  have hEtf : hEfin.toFinset = hOfin.toFinset.image φ := by
    ext e; simp [hEeq]
  rw [setSum, dite_eq_left hOfin, setSum, dite_eq_left hEfin, hEtf,
      ← Finset.sum_fiberwise_of_maps_to (t := hOfin.toFinset.image φ)
          (fun p hp => Finset.mem_image_of_mem φ hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp he
  have hp0O : p0 ∈ O := hOfin.mem_toFinset.mp hp0
  obtain ⟨hm, hn, hne, hdle⟩ := hp0O
  have hcomm : φ (p0.2, p0.1) = φ p0 := Set.pair_comm p0.2 p0.1
  have heqf : hOfin.toFinset.filter (fun p => φ p = φ p0) = {(p0.1, p0.2), (p0.2, p0.1)} := by
    ext p; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpO, hpe⟩
      have h1 : p.1 ∈ φ p0 := hpe ▸ by simp [φ]
      have h2 : p.2 ∈ φ p0 := hpe ▸ by simp [φ]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hpO.2.2.1
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
      · exact absurd (h1.trans h2.symm) hpO.2.2.1
    · rintro (rfl | rfl)
      · exact ⟨⟨hm, hn, hne, hdle⟩, rfl⟩
      · exact ⟨⟨hn, hm, hne.symm, dist_comm p0.1 p0.2 ▸ hdle⟩, hcomm⟩
  have hne' : (p0.1, p0.2) ≠ (p0.2, p0.1) := fun h => hne (Prod.mk.inj h).1
  rw [heqf, Finset.sum_pair hne']; simp only [φ, Set.pair_comm p0.2 p0.1]; ring

theorem H0_LT_SQRT2 : h0 < Real.sqrt 2 := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1.26 ^ 2) (by norm_num : (1.26 : ℝ) ^ 2 < 2)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.26)] at h

theorem gamma_y_pos_le (V : Set V3) (X : Set V3) (e : Set V3) (_hp : Packing V)
    (_hs : saturated V) (_hm : X ∈ mcellSet V) (he : e ∈ edgeX V X) :
    0 ≤ gammaY V X lmfun e := by
  rw [gammaY, ite_eq_left he]
  exact mul_nonneg (DIHX_RANGE V X _ _).1 (lmfun_pos_le _)

theorem CARD_LIST_klemma {α : Type*} (s : Set α) (t : Set (List α)) (_hs : s.Finite)
    (_ht : t.Finite) :
    Nat.card {y : List α | ∃ u0 ∈ s, ∃ y1 ∈ t, y = u0 :: y1} = Nat.card s * Nat.card t := by
  have heq : {y : List α | ∃ u0 ∈ s, ∃ y1 ∈ t, y = u0 :: y1} =
      (fun p : α × List α => p.1 :: p.2) '' (s ×ˢ t) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    exact ⟨fun ⟨u0, hu0, y1, hy1, h⟩ => ⟨(u0, y1), ⟨hu0, hy1⟩, h.symm⟩,
           fun ⟨p, hp, h⟩ => ⟨p.1, hp.1, p.2, hp.2, h.symm⟩⟩
  rw [heq, p15_card_image _ _ (fun _ _ _ _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2),
      Nat.card_congr (Equiv.Set.prod s t), Nat.card_prod]

theorem CARD_LIST_klemma_2 {α : Type*} (s : Set α) (t : Set (List α)) (hs : s.Finite)
    (ht : t.Finite) :
    Nat.card {y : List α | ∃ u0 ∈ s, ∃ y1 ∈ t, y = u0 :: y1} = Nat.card s * Nat.card t :=
  CARD_LIST_klemma s t hs ht

theorem CARD_LIST_4_klemma {α : Type*} (s : Set α) (_hs : s.Finite) :
    Nat.card {y : List α | ∃ u0 ∈ s, ∃ u1 ∈ s, ∃ u2 ∈ s, ∃ u3 ∈ s, y = [u0, u1, u2, u3]}
      = Nat.card s * Nat.card s * Nat.card s * Nat.card s := by
  have heq : {y : List α | ∃ u0 ∈ s, ∃ u1 ∈ s, ∃ u2 ∈ s, ∃ u3 ∈ s, y = [u0, u1, u2, u3]} =
      (fun p : ((α × α) × α) × α => [p.1.1.1, p.1.1.2, p.1.2, p.2]) '' (((s ×ˢ s) ×ˢ s) ×ˢ s) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    exact ⟨fun ⟨u0, h0, u1, h1, u2, h2, u3, h3, h⟩ => ⟨(((u0, u1), u2), u3), ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h.symm⟩,
           fun ⟨p, hp, h⟩ => ⟨p.1.1.1, hp.1.1.1, p.1.1.2, hp.1.1.2, p.1.2, hp.1.2, p.2, hp.2, h.symm⟩⟩
  rw [heq, p15_card_image _ _ (fun p _ q _ h => by
        simp only [List.cons.injEq, and_true] at h
        exact Prod.ext (Prod.ext (Prod.ext h.1 h.2.1) h.2.2.1) h.2.2.2),
      Nat.card_congr (Equiv.Set.prod ((s ×ˢ s) ×ˢ s) s), Nat.card_prod,
      Nat.card_congr (Equiv.Set.prod (s ×ˢ s) s), Nat.card_prod,
      Nat.card_congr (Equiv.Set.prod s s), Nat.card_prod]

theorem BOUNDS_VGEN_klemma (u0 : V3) (V : Set V3) (r : ℝ) (hr : 0 ≤ r) (hp : Packing V) :
    ((Nat.card ↥(V ∩ Metric.ball u0 r) : ℕ) : ℝ) ≤ (r + 1) ^ 3 := by
  have key : ∀ T : Finset V3, (∀ v ∈ T, v ∈ V ∩ Metric.ball u0 r) → (T.card : ℝ) ≤ (r + 1) ^ 3 := by
    intro T hT
    have hdisj : (T : Set V3).PairwiseDisjoint (fun v => Metric.ball v 1) := fun u hu v hv hne =>
      Set.disjoint_left.2 fun w hwu hwv => by
        have := hp.dist_ge_two (hT u hu).1 (hT v hv).1 hne
        rw [Metric.mem_ball] at hwu hwv
        linarith [dist_triangle u w v, dist_comm u w ▸ hwu]
    have hsub : (⋃ v ∈ T, Metric.ball v 1) ⊆ Metric.ball u0 (r + 1) := by
      rintro w hw; simp only [mem_iUnion, exists_prop] at hw
      obtain ⟨v, hvT, hwv⟩ := hw
      have hvr : dist v u0 < r := Metric.mem_ball.mp (hT v hvT).2
      rw [Metric.mem_ball] at hwv ⊢; linarith [dist_triangle w v u0]
    have hle := measure_mono hsub (μ := volume)
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hle
    simp only [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul] at hle
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    nlinarith [Real.pi_pos]
  have hfin : (V ∩ Metric.ball u0 r).Finite := by
    by_contra hinf
    obtain ⟨T, hTsub, hTcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (Nat.floor ((r + 1) ^ 3) + 1)
    have hb := key T fun v hv => hTsub (Finset.mem_coe.mpr hv)
    rw [hTcard] at hb; push_cast at hb
    linarith [Nat.lt_floor_add_one ((r + 1) ^ 3)]
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  exact key hfin.toFinset fun v hv => hfin.mem_toFinset.mp hv

theorem BOUNDS_V4_klemma (u0 : V3) (V : Set V3) (hp : Packing V) :
    Nat.card ↥(V ∩ Metric.ball u0 4) ≤ 125 := by
  have h := BOUNDS_VGEN_klemma u0 V 4 (by norm_num) hp
  norm_num at h; exact_mod_cast h

theorem CARD_MCELL_CONTAINS_POINT_klemma :
    ∃ c : ℕ, ∀ (V : Set V3) (u0 : V3), saturated V → Packing V → u0 ∈ V →
      Nat.card {X : Set V3 | X ∈ mcellSet V ∧ u0 ∈ VX V X} ≤ c := by
  refine ⟨5 * 125 ^ 4, fun V u0 hs hp _ => ?_⟩
  let S : Set V3 := V ∩ Metric.ball u0 4
  have hSfin : S.Finite := (hp.finite_inter_ball (4 + ‖u0‖)).subset fun x ⟨hxV, hxb⟩ =>
    ⟨hxV, Metric.mem_ball.2 <| by
      have : dist x u0 < 4 := Metric.mem_ball.1 hxb
      linarith [dist_triangle x u0 0, show dist u0 0 = ‖u0‖ by rw [dist_eq_norm, sub_zero]]⟩
  let L : Set (List V3) := {y | ∃ u0 ∈ S, ∃ u1 ∈ S, ∃ u2 ∈ S, ∃ u3 ∈ S, y = [u0, u1, u2, u3]}
  have hLfin : L.Finite :=
    (((hSfin.prod (hSfin.prod (hSfin.prod hSfin))).image
      fun q : V3 × V3 × V3 × V3 => [q.1, q.2.1, q.2.2.1, q.2.2.2]).subset
      fun _ ⟨a, ha, b, hb, c, hc, d, hd, h⟩ => ⟨(a, b, c, d), ⟨ha, hb, hc, hd⟩, h.symm⟩)
  have hsub : {X : Set V3 | X ∈ mcellSet V ∧ u0 ∈ VX V X} ⊆
      (fun t : ℕ × List V3 => mcell t.1 V t.2) '' ((Set.Iic (4 : ℕ)) ×ˢ L) := by
    rintro X ⟨hm, hu0vx⟩
    obtain ⟨hk4, hbarp, hXp⟩ := p15_cellParams_exists_of_mcellSet V X hm
    by_cases hnull : nullSet X
    · rw [VX, ite_eq_left hnull] at hu0vx; exact hu0vx.elim
    by_cases hk0 : (cellParams V X).1 = 0
    · rw [VX, ite_eq_right hnull, ite_eq_left hk0] at hu0vx; exact hu0vx.elim
    have hu0tr : u0 ∈ setOfList (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2) := by
      rwa [VX, ite_eq_right hnull, ite_eq_right hk0] at hu0vx
    obtain ⟨⟨yl, hyl⟩, -⟩ := (TRUNCATE_SIMPLEX_INITIAL_SUBLIST ((cellParams V X).1 - 1)
      (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2) (cellParams V X).2).1
      ⟨rfl, by have := hbarp.1; omega⟩
    have hu0list : u0 ∈ setOfList (cellParams V X).2 := hyl ▸ List.mem_append_left _ hu0tr
    obtain ⟨a, b, c, d, hulp⟩ := BARV_3_EXPLICIT V (cellParams V X).2 hbarp
    have hpts : ∀ z ∈ setOfList (cellParams V X).2, z ∈ S := fun z hz =>
      ⟨BARV_SUBSET V 3 _ hbarp hz, p15_barV3ImpFinite2 hp hs hbarp hu0list hz⟩
    exact ⟨((cellParams V X).1, (cellParams V X).2),
      ⟨hk4, a, hpts a (by simp [hulp, setOfList]), b, hpts b (by simp [hulp, setOfList]),
            c, hpts c (by simp [hulp, setOfList]), d, hpts d (by simp [hulp, setOfList]), hulp⟩, hXp.symm⟩
  have hdomfin : ((Set.Iic (4 : ℕ)) ×ˢ L).Finite := (Set.finite_Iic 4).prod hLfin
  have hS125 : Nat.card S ≤ 125 := BOUNDS_V4_klemma u0 V hp
  have h1 : Nat.card {X : Set V3 | X ∈ mcellSet V ∧ u0 ∈ VX V X} ≤ Nat.card ↥((Set.Iic (4 : ℕ)) ×ˢ L) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hsub (hdomfin.image _)).trans (Set.ncard_image_le hdomfin)
  rw [Nat.card_coe_set_eq ((Set.Iic (4 : ℕ)) ×ˢ L), Set.ncard_prod, Set.ncard_Iic_nat,
      ← Nat.card_coe_set_eq, CARD_LIST_4_klemma S hSfin] at h1
  have h2 := Nat.mul_le_mul hS125 hS125
  have h4 : Nat.card S * Nat.card S * Nat.card S * Nat.card S ≤ 125 ^ 4 := by
    calc _ = (Nat.card S * Nat.card S) * (Nat.card S * Nat.card S) := by ring
      _ ≤ (125 * 125) * (125 * 125) := Nat.mul_le_mul h2 h2
      _ = 125 ^ 4 := by norm_num
  exact h1.trans (Nat.mul_le_mul_left 5 h4)

theorem MCELL_SUBSET_BALL8_2 (V : Set V3) (X : Set V3) (v : V3) (hp : Packing V)
    (hs : saturated V) (hm : X ∈ mcellSet V) (hv : v ∈ X) : X ⊆ Metric.ball v 8 := by
  obtain ⟨i, ul, rfl, hb⟩ := hm
  exact MCELL_SUBSET_BALL8 v ul i V hp hs hb hv

theorem EDGEX_SUBSET_MCELL (V : Set V3) (X : Set V3) (e : Set V3) (hp : Packing V)
    (hs : saturated V) (hm : X ∈ mcellSet V) (he : e ∈ edgeX V X) : e ⊆ X := by
  obtain ⟨i, ul, rfl, hb⟩ := hm
  obtain ⟨u0, u1, rfl, hu0, hu1, _⟩ := he
  by_cases hnull : nullSet (mcell i V ul)
  · rw [VX, ite_eq_left hnull] at hu0; exact hu0.elim
  · have hVX := @HDTFNFZ V ul i u0 (mcell i V ul) hs hp hb rfl hnull
    rintro z (rfl | rfl)
    · exact (hVX ▸ hu0).2
    · exact (hVX ▸ hu1).2

theorem CRITICAL_EDGEX_SUBSET_MCELL (V : Set V3) (X : Set V3) (e : Set V3) (hp : Packing V)
    (hs : saturated V) (hm : X ∈ mcellSet V) (he : e ∈ criticalEdgeX V X) : e ⊆ X := by
  obtain ⟨u0, u1, rfl, hex, _, _⟩ := he
  exact EDGEX_SUBSET_MCELL V X {u0, u1} hp hs hm hex

private theorem finite_VX_raw (V X : Set V3) : (VX V X).Finite := by
  simp only [VX]; split_ifs
  · exact Set.finite_empty
  · exact Set.finite_empty
  · exact p15_setOfList_finite _

private theorem finite_edgeX_raw (V X : Set V3) : (edgeX V X).Finite :=
  (((finite_VX_raw V X).prod (finite_VX_raw V X)).image fun p : V3 × V3 => ({p.1, p.2} : Set V3)).subset
    fun _ ⟨u, v, h, hu, hv, _⟩ => ⟨(u, v), ⟨hu, hv⟩, h.symm⟩

theorem FINITE_VX (V : Set V3) (X : Set V3) (_hp : Packing V) (_hs : saturated V)
    (_hm : X ∈ mcellSet V) : (VX V X).Finite :=
  finite_VX_raw V X

theorem CARD_EDGEX_LE_16 (V : Set V3) (X : Set V3) (_hp : Packing V) (_hs : saturated V)
    (hm : X ∈ mcellSet V) : Nat.card (edgeX V X) ≤ 16 := by
  have hn : Nat.card (VX V X) ≤ 4 := by
    by_cases hnull : nullSet X
    · simp [VX, hnull]
    obtain ⟨hk, hbarq, _⟩ := p15_cellParams_exists_of_mcellSet V X hm
    by_cases hp0 : (cellParams V X).1 = 0
    · simp [VX, hnull, hp0]
    rw [VX, ite_eq_right hnull, ite_eq_right hp0]
    set tl := truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2
    have htsat : tl.length = (cellParams V X).1 - 1 + 1 :=
      (Classical.epsilon_spec (p := fun vl : List V3 => vl.length = (cellParams V X).1 - 1 + 1 ∧
        initialSublist vl (cellParams V X).2)
        ⟨(cellParams V X).2.take ((cellParams V X).1 - 1 + 1),
          List.length_take_of_le (by rw [hbarq.1]; omega),
          ⟨(cellParams V X).2.drop _, (List.take_append_drop _ _).symm⟩⟩).1
    have hfinL : (setOfList tl).Finite := Set.Finite.ofFinset tl.toFinset fun _ => by simp [setOfList]
    have heqf : hfinL.toFinset = tl.toFinset := by ext; simp [setOfList]
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfinL, heqf]
    exact (List.toFinset_card_le tl).trans (by omega)
  have hfin := finite_VX_raw V X
  have hsub : edgeX V X ⊆ (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' (VX V X ×ˢ VX V X) :=
    fun _ ⟨u, v, h, hu, hv, _⟩ => ⟨(u, v), ⟨hu, hv⟩, h.symm⟩
  have h1 : Nat.card (edgeX V X) ≤ Nat.card (VX V X ×ˢ VX V X) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hsub ((hfin.prod hfin).image _)).trans (Set.ncard_image_le (hfin.prod hfin))
  rw [Nat.card_congr (Equiv.Set.prod (VX V X) (VX V X)), Nat.card_prod] at h1
  exact h1.trans (by simpa using Nat.mul_le_mul hn hn)

theorem gamma_y_lmfun_bound2 :
    ∃ d : ℝ, ∀ (V : Set V3) (X : Set V3) (e : Set V3), Packing V → saturated V →
      X ∈ mcellSet V → e ∈ edgeX V X → gammaY V X lmfun e ≤ d := by
  refine ⟨Real.pi * (h0 / (h0 - 1)), fun V X e _ _ _ he => ?_⟩
  rw [gammaY, ite_eq_left he]
  exact mul_le_mul (DIHX_LE_PI V X _ _) (lmfun_bounded (by rw [HL_2]; positivity)) (lmfun_pos_le _) Real.pi_pos.le

private theorem sol0_bounds : Real.pi / 6 ≤ sol0 ∧ sol0 < Real.pi / 5 := by
  constructor
  · have hs0 : 0 ≤ Real.sin (Real.pi / 9) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
    have hval : Real.sqrt 3 / 2 = 3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3 := by
      rw [← Real.sin_pi_div_three, show Real.pi / 3 = 3 * (Real.pi / 9) by ring, Real.sin_three_mul]
    have hsq3 : (23 : ℝ) / 27 < Real.sqrt 3 / 2 := by
      have h46 := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ ((46 : ℝ) / 27) ^ 2) (by norm_num : ((46 : ℝ) / 27) ^ 2 < 3)
      rw [Real.sqrt_sq (by norm_num)] at h46; linarith
    have hge : (1 : ℝ) / 3 ≤ Real.sin (Real.pi / 9) := by
      by_contra hc; push Not at hc
      have hsq : Real.sin (Real.pi / 9) ^ 2 < 1 / 9 := by nlinarith
      have hfac : 23 / 27 - (3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3) =
          (1 / 3 - Real.sin (Real.pi / 9)) * (3 - 4 * (Real.sin (Real.pi / 9) ^ 2 + Real.sin (Real.pi / 9) / 3 + 1 / 9)) := by ring
      have hpos : 0 < (1 / 3 - Real.sin (Real.pi / 9)) * (3 - 4 * (Real.sin (Real.pi / 9) ^ 2 + Real.sin (Real.pi / 9) / 3 + 1 / 9)) :=
        mul_pos (by linarith) (by linarith)
      linarith
    have hcos : (1 : ℝ) / 3 ≤ Real.cos (7 * Real.pi / 18) := by
      rw [show 7 * Real.pi / 18 = Real.pi / 2 - Real.pi / 9 by ring, Real.cos_pi_div_two_sub]; exact hge
    have hkey := Real.arccos_le_arccos hcos
    rw [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hkey
    unfold sol0; linarith
  · have hcos2 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
      rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hsqrt5 : Real.sqrt 5 < 7 / 3 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
    have hkey : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
      have := Real.arccos_lt_arccos (Real.neg_one_le_cos _) (show Real.cos (2 * Real.pi / 5) < 1 / 3 by linarith) (by norm_num)
      rwa [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this
    unfold sol0; linarith

theorem BOUND_GAMMA_X_lmfun :
    ∃ c : ℝ, ∀ (V : Set V3) (X : Set V3), Packing V → saturated V → X ∈ mcellSet V →
      gammaX V X lmfun ≤ c := by
  have ⟨hsol_lo, hsol_hi⟩ := sol0_bounds
  have htau : 0 < tau0 := by unfold tau0; linarith [Real.pi_pos]
  have hmm1 : 0 ≤ mm1 := div_nonneg (mul_nonneg (by linarith [Real.pi_pos]) (Real.sqrt_nonneg 8)) htau.le
  have hmm2 : 0 ≤ mm2 := div_nonneg (mul_nonneg (by linarith [Real.pi_pos]) (Real.sqrt_nonneg 2)) (by linarith)
  have hcoef2 : 0 ≤ 2 * mm1 / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
  have hcoef8 : 0 ≤ 8 * mm2 / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
  have h1 : (0 : ℝ) < h0 / (h0 - 1) := by norm_num [h0]
  refine ⟨4 / 3 * Real.pi * 8 ^ 3 + (8 * mm2 / Real.pi) * (16 * (Real.pi * (h0 / (h0 - 1)))),
    fun V X hp hs hm => ?_⟩
  rcases Set.eq_empty_or_nonempty X with rfl | ⟨p, hpX⟩
  · have hnull : nullSet (∅ : Set V3) := measure_empty
    have hvx0 : VX V ∅ = ∅ := by simp [VX, hnull]
    have hedg : edgeX V ∅ = ∅ := by ext; simp [edgeX, hvx0]
    have hzero : gammaX V ∅ lmfun = 0 := by
      simp [gammaX, totalSolid, hvx0, hedg, setSum, Measure.real_def]
    rw [hzero]; positivity
  · have hball : volume.real (Metric.ball p 8) = 4 / 3 * Real.pi * 8 ^ 3 := by
      rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]; ring
    have hvol : volume.real X ≤ 4 / 3 * Real.pi * 8 ^ 3 :=
      hball ▸ measureReal_mono (MCELL_SUBSET_BALL8_2 V X p hp hs hm hpX) (by finiteness)
    have hts : 0 ≤ totalSolid V X := by
      rw [totalSolid, setSum, dite_eq_left (finite_VX_raw V X)]
      refine Finset.sum_nonneg fun x _ => ?_
      unfold sol; split
      · rename_i h
        exact div_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) (pow_nonneg (Classical.choose_spec h).1.le 3)
      · exact le_rfl
    have hfinE := finite_edgeX_raw V X
    let gE : Set V3 → ℝ := fun e => if e ∈ edgeX V X then
      let q := Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}
      dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2]) else 0
    have hsum : setSum (edgeX V X) gE ≤ 16 * (Real.pi * (h0 / (h0 - 1))) := by
      rw [setSum, dite_eq_left hfinE]
      have hle := Finset.sum_le_card_nsmul hfinE.toFinset gE (Real.pi * (h0 / (h0 - 1))) fun e _ => by
        dsimp only [gE]; split_ifs
        · exact mul_le_mul (DIHX_LE_PI V X _ _) (lmfun_bounded (by rw [HL_2]; positivity)) (lmfun_pos_le _) Real.pi_pos.le
        · exact mul_nonneg Real.pi_pos.le h1.le
      rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfinE, ← Nat.card_coe_set_eq] at hle
      have h16 : (Nat.card (edgeX V X) : ℝ) ≤ 16 := by exact_mod_cast CARD_EDGEX_LE_16 V X hp hs hm
      exact hle.trans (mul_le_mul_of_nonneg_right h16 (by positivity))
    show volume.real X - (2 * mm1 / Real.pi) * totalSolid V X + (8 * mm2 / Real.pi) * _ ≤ _
    nlinarith [mul_nonneg hcoef2 hts, mul_le_mul_of_nonneg_left hsum hcoef8]

end Kepler.Text
