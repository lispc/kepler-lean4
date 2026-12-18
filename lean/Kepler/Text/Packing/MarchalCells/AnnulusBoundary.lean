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
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Iterate
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Function.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Marchal Cells: Annulus Boundary Counting and Ball Bounds

Flyspeck source: `packing/marchal3.hl` (lines 47–1167).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Support kit and chapter definitions -/

def intBall (c : V3) (r : ℝ) : Set V3 :=
  {x : V3 | (∀ i : Fin 3, ∃ n : ℤ, (x i : ℝ) = (n : ℝ)) ∧ x ∈ Metric.ball c r}

noncomputable def conicCap (v0 v1 : V3) (r a : ℝ) : Set V3 :=
  Metric.closedBall v0 r ∩ rconeGt v0 v1 a

def wedge (v0 v1 w1 w2 : V3) : Set V3 :=
  {y : V3 | ¬Collinear3 v0 v1 y ∧ 0 < azim v0 v1 w1 y ∧
    azim v0 v1 w1 y < azim v0 v1 w1 w2}

noncomputable def patternPair {β : Type*} [Nonempty β] (g : V3 → V3 → β) : Set V3 → β :=
  fun e => Classical.epsilon fun x : β => ∃ u v : V3, e = ({u, v} : Set V3) ∧ g u v = x

noncomputable def pairOf (e : Set V3) : V3 × V3 :=
  Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}

theorem p15_arcV_sym (u v w : V3) : arcV u v w = arcV u w v := by
  unfold arcV; congr 1; simp [dotProduct_comm, mul_comm]

theorem p15_dihV_range (x y z t : V3) : 0 ≤ dihV x y z t ∧ dihV x y z t ≤ Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem p15_setOfList_finite {α : Type*} (ul : List α) : (setOfList ul).Finite :=
  ul.toFinset.finite_toSet.subset fun _ hx => List.mem_toFinset.mpr hx

theorem p15_card_image {α β : Type*} (F : α → β) (S : Set α)
    (hInj : Set.InjOn F S) : Nat.card ↥(F '' S) = Nat.card ↥S :=
  Nat.card_congr (Equiv.Set.imageOfInjOn F S hInj).symm

theorem p15_dot_contOn {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → V3} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x ⬝ᵥ g x) s := by
  simpa only [← inner_eq_dot] using hf.inner hg

/-! ## Rogers/Voronoi membership and finite Marchal cell sets -/

private theorem p15_omega_mem_voronoi_hd (V : Set V3) (ul : List V3)
    (hb : barV V 3 ul) {i : ℕ} (hi : i ≤ 3) :
    omegaListN V ul i ∈ voronoiClosed V (hdV ul) := by
  have hw := OMEGA_LIST_N_IN_VORONOI_LIST V ul 3 i hb hi
  exact Set.mem_sInter.mp hw _ ⟨hdV ul, by
    rw [← HD_TRUNCATE_SIMPLEX ul i (by rw [hb.1]; omega)]
    exact HD_IN_SET_OF_LIST _ (by rw [LENGTH_TRUNCATE_SIMPLEX i ul (by rw [hb.1]; omega)]; omega),
    rfl⟩

theorem HD_IN_ROGERS (V : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) : hdV ul ∈ rogers V ul := by
  rw [ROGERS_EXPLICIT V ul hs hp hb]
  exact subset_convexHull ℝ _ (Set.mem_insert _ _)

theorem ROGERS_SUBSET_VORONOI_CLOSED (V : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) : rogers V ul ⊆ voronoiClosed V (hdV ul) := by
  rw [ROGERS_EXPLICIT V ul hs hp hb]
  refine convexHull_min ?_ (CONVEX_VORONOI_CLOSED V (hdV ul))
  rintro z (rfl | rfl | rfl | rfl)
  · intro w _; rw [dist_self]; exact dist_nonneg
  · exact p15_omega_mem_voronoi_hd V ul hb (by omega)
  · exact p15_omega_mem_voronoi_hd V ul hb (by omega)
  · exact p15_omega_mem_voronoi_hd V ul hb (by omega)

theorem p15_barV3ImpFinite2 {V : Set V3} {ul : List V3} {v : V3}
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hv : v ∈ setOfList ul) :
    setOfList ul ⊆ Metric.ball v 4 := by
  obtain ⟨a, ha1, -, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V ul hp hs hb
  have hamem : a ∈ voronoiList V ul := ha1 ▸ Set.mem_singleton a
  have key : ∀ s ∈ setOfList ul, dist a s < 2 := fun s hsmem => by
    obtain ⟨y, hyV, hyd⟩ := hs a
    exact lt_of_le_of_lt ((Set.mem_sInter.mp hamem _ ⟨s, hsmem, rfl⟩) y hyV) hyd
  intro s hsmem
  rw [Metric.mem_ball]
  linarith [dist_triangle s a v, dist_comm s a, key s hsmem, key v hv]

theorem HD_IN_MCELL (V : Set V3) (ul : List V3) (i : ℕ) (X : Set V3)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell i V ul)
    (hne : X ≠ ∅) (hi : i ≠ 0) : hdV ul ∈ X := by
  subst hX
  rcases Nat.lt_or_ge i 4 with hlt | h4
  · interval_cases i
    · exact absurd rfl hi
    · rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1] at hne ⊢
      split_ifs at hne ⊢ with hcond
      · refine ⟨⟨HD_IN_ROGERS V ul hs hp hb, by simp [Metric.mem_closedBall, Real.sqrt_nonneg]⟩, ?_⟩
        intro hm; simp [rconeGt] at hm
      · exact absurd rfl hne
    · rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2] at hne ⊢
      split_ifs at hne ⊢ with hcond
      · have hale : hl (truncateSimplex 1 ul) / Real.sqrt 2 ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr hcond.1.le
        refine ⟨⟨by simp [rconeGe], ?_⟩,
          CONVEX_HULL_4_SUBSET_AFF_GE_2_2 _ _ _ _ (subset_convexHull ℝ _ (by simp))⟩
        simp only [rconeGe, Set.mem_ofPred_eq]
        rw [show (hdV ul - hdV ul.tail) ⬝ᵥ (hdV ul - hdV ul.tail) = ‖hdV ul - hdV ul.tail‖ ^ 2 from
          (inner_eq_dot _ _).symm.trans (real_inner_self_eq_norm_sq _), dist_eq_norm, sq]
        nlinarith [mul_nonneg (norm_nonneg (hdV ul - hdV ul.tail)) (norm_nonneg (hdV ul - hdV ul.tail))]
      · exact absurd rfl hne
    · rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3] at hne ⊢
      split_ifs at hne ⊢ with hcond
      · refine subset_convexHull ℝ _ (Or.inl ?_)
        rw [← HD_TRUNCATE_SIMPLEX ul 2 (by rw [hb.1]; omega)]
        exact HD_IN_SET_OF_LIST _ (by rw [LENGTH_TRUNCATE_SIMPLEX 2 ul (by rw [hb.1]; omega)]; omega)
      · exact absurd rfl hne
  · rw [(MCELL_EXPLICIT i V ul).2.2.2.2 h4, mcell4] at hne ⊢
    split_ifs at hne ⊢ with hcond
    · exact subset_convexHull ℝ _ (HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega))
    · exact absurd rfl hne

theorem FINITE_MCELL_SET_lemma1 (V : Set V3) (ul : List V3) (i : ℕ) (r : ℝ) (X : Set V3)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell i V ul)
    (hball : X ⊆ Metric.ball 0 r) (hne : X ≠ ∅) :
    ∀ u ∈ setOfList ul, u ∈ Metric.ball 0 (r + 6) := by
  have hsub : setOfList ul ⊆ Metric.ball (hdV ul) 4 :=
    p15_barV3ImpFinite2 hp hs hb (HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega))
  have hhd0 : dist (hdV ul) 0 < r + 2 := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · obtain ⟨s, hsmem⟩ := Set.ne_empty_iff_nonempty.mp hne
      have hs0 : dist s 0 < r := hball hsmem
      rw [hX, (MCELL_EXPLICIT 0 V ul).1] at hsmem
      obtain ⟨y, hyV, hyd⟩ := hs s
      have h1 : dist s (hdV ul) ≤ dist s y := ROGERS_SUBSET_VORONOI_CLOSED V ul hs hp hb hsmem.1 y hyV
      linarith [dist_triangle (hdV ul) s 0, dist_comm (hdV ul) s]
    · have : dist (hdV ul) 0 < r := hball (HD_IN_MCELL V ul i X hp hs hb hX hne hpos.ne')
      linarith
  intro u hu
  have hu4 : dist u (hdV ul) < 4 := hsub hu
  rw [Metric.mem_ball]
  linarith [dist_triangle u (hdV ul) 0]

def FINITE_MCELL_SET_LEMMA_concl : Prop :=
  ∀ (V : Set V3) (r : ℝ), Packing V → saturated V →
    {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}.Finite

theorem FINITE_MCELL_SET_LEMMA : FINITE_MCELL_SET_LEMMA_concl := by
  intro V r hp hs
  set B := V ∩ Metric.ball 0 (r + 6)
  have hB : B.Finite := hp.finite_inter_ball (r + 6)
  set L4 : Set (List V3) := (fun q : V3 × V3 × V3 × V3 => [q.1, q.2.1, q.2.2.1, q.2.2.2]) ''
    (B ×ˢ (B ×ˢ (B ×ˢ B)))
  have hL4 : L4.Finite := (hB.prod (hB.prod (hB.prod hB))).image _
  refine (Set.Finite.insert (∅ : Set V3) (((Set.finite_Iic 4).prod hL4).image
    fun t : ℕ × List V3 => mcell t.1 V t.2)).subset ?_
  rintro X ⟨hballX, i, ul, hXmul, hbul⟩
  by_cases hne : X = ∅
  · exact Or.inl hne
  · refine Or.inr ⟨(min i 4, ul), ⟨min_le_right i 4, ?_⟩, ?_⟩
    · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbul
      have hm : ∀ u ∈ setOfList [u0, u1, u2, u3], u ∈ B := fun u hu =>
        ⟨BARV_SUBSET V 3 _ hbul hu, FINITE_MCELL_SET_lemma1 V _ i r X hp hs hbul hXmul hballX hne u hu⟩
      exact ⟨(u0, u1, u2, u3), ⟨hm u0 (by simp [setOfList]), hm u1 (by simp [setOfList]),
        hm u2 (by simp [setOfList]), hm u3 (by simp [setOfList])⟩, rfl⟩
    · rcases le_or_gt i 4 with hle | hgt
      · rw [min_eq_left hle, hXmul]
      · rw [min_eq_right hgt.le, hXmul]
        exact ((MCELL_EXPLICIT i V ul).2.2.2.2 hgt.le).symm

/-! ## Shell volume and lattice / packing annulus counting -/

private theorem p15_norm_sq_eq_sum_three (x : V3) :
    ‖x‖ ^ 2 = ∑ i : Fin 3, ((x : Fin 3 → ℝ) i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem p15_coord_sq_le_norm_sq (z : V3) (i : Fin 3) :
    ((z : Fin 3 → ℝ) i) ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [p15_norm_sq_eq_sum_three z]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem p15w1_intBall_finite (c : V3) (r : ℝ) : (intBall c r).Finite := by
  set B : ℝ := r + ‖c‖ + 1
  set f : V3 → (Fin 3 → ℤ) := fun x i => Int.floor ((x : Fin 3 → ℝ) i)
  have hinj : Set.InjOn f (intBall c r) := fun x hx y hy hxy =>
    WithLp.ofLp_injective 2 <| funext fun i => by
      obtain ⟨nx, hnx⟩ := hx.1 i
      obtain ⟨ny, hny⟩ := hy.1 i
      have hi := congrFun hxy i
      simp only [f, hnx, hny, Int.floor_intCast] at hi
      rw [hnx, hny, hi]
  have himage : f '' (intBall c r) ⊆ Set.univ.pi fun _ : Fin 3 => Set.Ico ⌊-B⌋ ⌈B⌉ := by
    rintro _ ⟨x, ⟨-, hxball⟩, rfl⟩
    have hxb : ‖x - c‖ < r := by simpa [dist_eq_norm] using hxball
    have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hxb
    refine Set.mem_pi.mpr fun i _ => ?_
    have hcabs : |(c : Fin 3 → ℝ) i| ≤ ‖c‖ := by
      have := p15_coord_sq_le_norm_sq c i
      rw [abs_le]; constructor <;> nlinarith [norm_nonneg c]
    have hxabs : |(x : Fin 3 → ℝ) i - (c : Fin 3 → ℝ) i| < r := by
      have h1 : ((x : Fin 3 → ℝ) i - (c : Fin 3 → ℝ) i) ^ 2 < r ^ 2 :=
        lt_of_le_of_lt (p15_coord_sq_le_norm_sq (x - c) i)
          ((sq_lt_sq₀ (norm_nonneg _) hrpos.le).mpr hxb)
      rw [abs_lt]; constructor <;> nlinarith
    have hci := abs_le.mp hcabs
    have hxi := abs_lt.mp hxabs
    exact ⟨Int.floor_le_floor (by linarith),
      Int.cast_lt (R := ℝ).mp (lt_of_le_of_lt (Int.floor_le _) (lt_of_lt_of_le (by linarith) (Int.le_ceil B)))⟩
  exact (Set.finite_image_iff hinj).mp ((Set.Finite.pi fun _ => Set.finite_Ico _ _).subset himage)

private theorem p15_intBall_dist_ge {x y : V3}
    (hx : ∀ i : Fin 3, ∃ n : ℤ, (x i : ℝ) = (n : ℝ))
    (hy : ∀ i : Fin 3, ∃ n : ℤ, (y i : ℝ) = (n : ℝ)) (hne : x ≠ y) : 1 ≤ dist x y := by
  have hxy : (x : Fin 3 → ℝ) ≠ (y : Fin 3 → ℝ) := fun hc => hne (WithLp.ofLp_injective 2 hc)
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, (x : Fin 3 → ℝ) i ≠ (y : Fin 3 → ℝ) i := by
    by_contra hc; push Not at hc; exact hxy (funext hc)
  obtain ⟨nx, hnx⟩ := hx i
  obtain ⟨ny, hny⟩ := hy i
  have hint : nx - ny ≠ 0 := fun h0 => hi (by rw [hnx, hny, sub_eq_zero.mp h0])
  have hab : (1 : ℝ) ≤ |((nx - ny : ℤ) : ℝ)| :=
    le_of_not_gt (by exact_mod_cast Int.abs_lt_one_iff.not.mpr hint)
  have hcoord : (1 : ℝ) ≤ ((x : Fin 3 → ℝ) i - (y : Fin 3 → ℝ) i) ^ 2 := by
    rw [hnx, hny, show ((nx : ℝ) - (ny : ℝ)) = ((nx - ny : ℤ) : ℝ) by push_cast; ring, ← sq_abs]
    nlinarith
  have h2 := p15_coord_sq_le_norm_sq (x - y) i
  rw [WithLp.ofLp_sub, Pi.sub_apply] at h2
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x - y)]

private theorem p15_volume_ball_ne_top (p : V3) (r : ℝ) : volume (Metric.ball p r) ≠ ⊤ := by
  rw [EuclideanSpace.volume_ball_fin_three]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

theorem BOUNDARY_VOLUME (p : V3) (k1 k2 : ℝ) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      volume.real (Metric.ball p (r + k1) \ Metric.ball p (r - k2)) ≤ C * r ^ 2 := by
  refine ⟨(Real.pi * 4 / 3) * (3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2), fun r hr1 => ?_⟩
  by_cases hk : 0 ≤ k1 + k2
  · have hRle : r - k2 ≤ r + k1 := by linarith
    rw [measureReal_sdiff (Metric.ball_subset_ball hRle) measurableSet_ball (p15_volume_ball_ne_top _ _)]
    have hvol : ∀ t : ℝ, volume.real (Metric.ball p t) = max t 0 ^ 3 * (Real.pi * 4 / 3) := fun t => by
      rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal (by positivity)]
    rw [hvol, hvol, ← sub_mul]
    set u := max (r + k1) 0
    set l := max (r - k2) 0
    have hu0 : 0 ≤ u := le_max_right _ _
    have hl0 : 0 ≤ l := le_max_right _ _
    have hlu : l ≤ u := max_le_max hRle le_rfl
    have hub : u ≤ (|k1| + 1) * r := max_le (by nlinarith [le_abs_self k1, abs_nonneg k1]) (by positivity)
    have hud : u - l ≤ max (k1 + k2) 0 := by
      have : u ≤ max (k1 + k2) 0 + l := max_le
        (by linarith [le_max_left (k1 + k2) 0, le_max_left (r - k2) 0])
        (by linarith [le_max_right (k1 + k2) 0, le_max_right (r - k2) 0])
      linarith
    have hq : u ^ 2 + u * l + l ^ 2 ≤ 3 * u ^ 2 := by
      nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hlu), sq_nonneg (u - l)]
    have hM0 : 0 ≤ max (k1 + k2) 0 := le_max_right _ _
    have hu2 : u ^ 2 ≤ ((|k1| + 1) * r) ^ 2 := pow_le_pow_left₀ hu0 hub 2
    have hcube : u ^ 3 - l ^ 3 ≤ 3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2 * r ^ 2 := by
      calc u ^ 3 - l ^ 3 = (u - l) * (u ^ 2 + u * l + l ^ 2) := by ring
        _ ≤ max (k1 + k2) 0 * (3 * u ^ 2) := mul_le_mul hud hq (by positivity) hM0
        _ ≤ max (k1 + k2) 0 * (3 * ((|k1| + 1) * r) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hM0
        _ = 3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2 * r ^ 2 := by ring
    have hcpos : 0 < Real.pi * 4 / 3 := by positivity
    nlinarith
  · rw [sdiff_eq_empty.mpr (Metric.ball_subset_ball (by linarith)), measureReal_empty,
      max_eq_right (not_le.mp hk).le]
    ring_nf; exact le_rfl

/-- Shared ball-packing shell cardinality bound for any finite `(2 * ρ)`-separated subset of a shell. -/
private theorem p15_shell_card_bound (p : V3) (k1 k2 ρ : ℝ) (hρ : 0 < ρ)
    (P : V3 → Prop) (hsep : ∀ u v, P u → P v → u ≠ v → 2 * ρ ≤ dist u v)
    (hfin : ∀ r : ℝ, ({z | P z ∧ z ∈ Metric.ball p (r + k1)} \
      {z | P z ∧ z ∈ Metric.ball p (r - k2)}).Finite) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      ((Nat.card ↥({z | P z ∧ z ∈ Metric.ball p (r + k1)} \
        {z | P z ∧ z ∈ Metric.ball p (r - k2)}) : ℕ) : ℝ) ≤ C * r ^ 2 := by
  obtain ⟨Cv, hCv⟩ := BOUNDARY_VOLUME p (k1 + ρ) (k2 + ρ)
  refine ⟨Cv / (Real.pi * 4 / 3 * ρ ^ 3), fun r hr1 => ?_⟩
  set A := {z | P z ∧ z ∈ Metric.ball p (r + k1)} \ {z | P z ∧ z ∈ Metric.ball p (r - k2)}
  have hfinA := hfin r
  have hshell : (⋃ z ∈ hfinA.toFinset, Metric.ball z ρ) ⊆
      Metric.ball p (r + (k1 + ρ)) \ Metric.ball p (r - (k2 + ρ)) := by
    intro w hw
    simp only [Set.mem_iUnion, exists_prop] at hw
    obtain ⟨z, hzT, hwz⟩ := hw
    obtain ⟨⟨hzP, hzp⟩, hzn⟩ := hfinA.mem_toFinset.mp hzT
    have hzp' : dist z p < r + k1 := Metric.mem_ball.mp hzp
    have hwz' : dist w z < ρ := Metric.mem_ball.mp hwz
    have hzn' : r - k2 ≤ dist z p := le_of_not_gt fun h => hzn ⟨hzP, Metric.mem_ball.mpr h⟩
    refine ⟨Metric.mem_ball.mpr (by linarith [dist_triangle w z p]), fun h => ?_⟩
    rw [Metric.mem_ball] at h
    linarith [dist_triangle z w p, dist_comm z w]
  have hdisj : (hfinA.toFinset : Set V3).PairwiseDisjoint (fun z => Metric.ball z ρ) := by
    intro u hu v hv hne
    have hdist := hsep u v (hfinA.mem_toFinset.mp hu).1.1 (hfinA.mem_toFinset.mp hv).1.1 hne
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne'
    obtain ⟨w, hwu, hwv⟩ := Set.ne_empty_iff_nonempty.mp hne'
    rw [Metric.mem_ball] at hwu hwv
    linarith [dist_triangle u w v, dist_comm u w]
  have hle := measureReal_mono hshell
    (ne_top_of_le_ne_top (p15_volume_ball_ne_top _ _) (measure_mono Set.sdiff_subset)) (μ := volume)
  rw [measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
    (fun _ _ => p15_volume_ball_ne_top _ _)] at hle
  have hbv : ∀ z ∈ hfinA.toFinset, volume.real (Metric.ball z ρ) = Real.pi * 4 / 3 * ρ ^ 3 := fun z _ => by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [Finset.sum_congr rfl hbv, Finset.sum_const, nsmul_eq_mul] at hle
  have hcard : ((hfinA.toFinset.card : ℕ) : ℝ) * (Real.pi * 4 / 3 * ρ ^ 3) ≤ Cv * r ^ 2 :=
    le_trans hle (hCv r hr1)
  have hnat : Nat.card ↥A = hfinA.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfinA]
  rw [hnat]
  have hunit : 0 < Real.pi * 4 / 3 * ρ ^ 3 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hunit]
  exact hcard

theorem CARD_BOUNDARY_INT_BALL_BOUND_1 (x : V3) (k1 k2 : ℝ) (hk1 : 0 < k1) (hk2 : 0 < k2) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (((Nat.card ↥((intBall x (r + k1)) \ (intBall x (r - k2))) : ℕ) : ℝ)) ≤ C * r ^ 2 := by
  have _ := hk1; have _ := hk2
  exact p15_shell_card_bound x k1 k2 (1 / 2) (by norm_num)
    (fun z => ∀ i : Fin 3, ∃ n : ℤ, (z i : ℝ) = (n : ℝ))
    (fun u v hu hv hne => by linarith [p15_intBall_dist_ge hu hv hne])
    (fun r => (p15w1_intBall_finite x (r + k1)).sdiff)

theorem CARD_BOUNDARY_INT_BALL_BOUND (x : V3) (k1 k2 : ℝ) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (((Nat.card ↥((intBall x (r + k1)) \ (intBall x (r - k2))) : ℕ) : ℝ)) ≤ C * r ^ 2 :=
  p15_shell_card_bound x k1 k2 (1 / 2) (by norm_num)
    (fun z => ∀ i : Fin 3, ∃ n : ℤ, (z i : ℝ) = (n : ℝ))
    (fun u v hu hv hne => by linarith [p15_intBall_dist_ge hu hv hne])
    (fun r => (p15w1_intBall_finite x (r + k1)).sdiff)

theorem PACKING_BALL_BOUNDARY (V : Set V3) (p : V3) (k1 k2 : ℝ) (hp : Packing V) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (((Nat.card ↥((V ∩ Metric.ball p (r + k1)) \ (V ∩ Metric.ball p (r - k2))) : ℕ) : ℝ))
        ≤ C * r ^ 2 :=
  p15_shell_card_bound p k1 k2 1 one_pos (· ∈ V)
    (fun u v hu hv hne => by linarith [hp.dist_ge_two hu hv hne])
    (fun r => (hp.finite_inter_ball (r + k1 + ‖p‖ + 1)).subset fun v hv =>
      ⟨hv.1.1, Metric.mem_ball.mpr (by
        have hvp : dist v p < r + k1 := Metric.mem_ball.mp hv.1.2
        have hpd : dist p 0 = ‖p‖ := by rw [dist_eq_norm, sub_zero]
        linarith [dist_triangle v p 0])⟩)

/-! ## Radius-4 enclosure of Marchal cells (`MCELL_SUBSET_BALL_4`) -/

private theorem p15_hl_pair2 (u v : V3) : hl [u, v] = dist u v / 2 := by
  have hset : setOfList [u, v] = ({u, v} : Set V3) := by ext x; simp [setOfList]
  have hcc : circumcenter ({u, v} : Set V3) = midpoint ℝ u v := CIRCUMCENTER_2 u v
  have key : radV ({u, v} : Set V3) = dist (circumcenter ({u, v} : Set V3)) u :=
    (Classical.epsilon_spec (p := fun c : ℝ => ∀ w ∈ ({u, v} : Set V3),
        c = dist (circumcenter ({u, v} : Set V3)) w)
      ⟨dist (midpoint ℝ u v) u, fun w hw => by
        rw [hcc]; rcases hw with rfl | rfl <;> simp⟩) u (Set.mem_insert u {v})
  show radV (setOfList [u, v]) = dist u v / 2
  rw [hset, key, hcc]; simp; ring

theorem p15_omega_dist_hd (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (j : ℕ) (hj : j ≤ 3) :
    dist (hdV ul) (omegaListN V ul j) < 2 := by
  have _ := hp
  obtain ⟨y, hyV, hyd⟩ := hs (omegaListN V ul j)
  rcases Nat.eq_zero_or_pos j with rfl | _
  · rw [omegaListN, dist_self]; norm_num
  · have h1 : dist (omegaListN V ul j) (hdV ul) ≤ dist (omegaListN V ul j) y :=
      p15_omega_mem_voronoi_hd V ul hb hj y hyV
    rw [dist_comm]; linarith

theorem MCELL_SUBSET_BALL_4 (V : Set V3) (X : Set V3) (hp : Packing V) (hs : saturated V)
    (hm : X ∈ mcellSet V) : ∃ p : V3, X ⊆ Metric.ball p 4 := by
  obtain ⟨i, ul, rfl, hb⟩ := hm
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hb
  refine ⟨hdV ul, ?_⟩
  have hlist4 : setOfList ul ⊆ Metric.ball (hdV ul) 4 :=
    p15_barV3ImpFinite2 hp hs hb (HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega))
  have hrog : rogers V ul ⊆ Metric.ball (hdV ul) 4 := by
    rw [ROGERS_EXPLICIT V ul hs hp hb]
    refine convexHull_min ?_ (convex_ball _ _)
    rintro z (rfl | rfl | rfl | rfl)
    · rw [Metric.mem_ball, dist_self]; norm_num
    · exact Metric.mem_ball.mpr (by rw [dist_comm]; linarith [p15_omega_dist_hd V ul hp hs hb 1 (by omega)])
    · exact Metric.mem_ball.mpr (by rw [dist_comm]; linarith [p15_omega_dist_hd V ul hp hs hb 2 (by omega)])
    · exact Metric.mem_ball.mpr (by rw [dist_comm]; linarith [p15_omega_dist_hd V ul hp hs hb 3 (by omega)])
  rcases Nat.lt_or_ge i 4 with hlt | h4
  · interval_cases i
    · rw [(MCELL_EXPLICIT 0 V ul).1, mcell0]; exact fun _ hx => hrog hx.1
    · rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1]; split_ifs
      · exact fun _ hx => hrog hx.1.1
      · exact Set.empty_subset _
    · rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2]; split_ifs with hc
      · subst hul
        have ha_val : hl (truncateSimplex 1 [u0, u1, u2, u3]) / Real.sqrt 2 =
            dist u0 u1 / (2 * Real.sqrt 2) := by
          rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, p15_hl_pair2]; ring
        have hdpos : 0 < dist u0 u1 :=
          dist_pos.mpr (p12_barV_head_tail_ne hp hb)
        intro x ⟨⟨hx1, hx2⟩, _⟩
        simp only [rconeGe, hdV, List.tail_cons, List.headD_cons, ha_val, Set.mem_ofPred_eq] at hx1 hx2
        have hdot : (x - u0) ⬝ᵥ (u1 - u0) + (x - u1) ⬝ᵥ (u0 - u1) = dist u0 u1 ^ 2 := by
          have h1 : (x - u0) ⬝ᵥ (u1 - u0) + (x - u1) ⬝ᵥ (u0 - u1) = (u1 - u0) ⬝ᵥ (u1 - u0) := by
            simp only [dotProduct, PiLp.sub_apply, Pi.sub_apply, Fin.sum_univ_three]; ring
          have h2 : (u1 - u0) ⬝ᵥ (u1 - u0) = ‖u1 - u0‖ ^ 2 :=
            (inner_eq_dot (u1 - u0) (u1 - u0)).symm.trans (real_inner_self_eq_norm_sq _)
          rw [h1, h2, dist_comm, dist_eq_norm]
        have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        set c := dist u0 u1 * (dist u0 u1 / (2 * Real.sqrt 2))
        have hcpos : 0 < c := by positivity
        have hkey : (dist x u0 + dist x u1) * c ≤ (2 * Real.sqrt 2) * c := by
          have hval : dist u0 u1 ^ 2 = (2 * Real.sqrt 2) * c := by simp only [c]; field_simp
          rw [dist_comm u1 u0] at hx1
          linarith
        have hdx : dist x u0 + dist x u1 ≤ 2 * Real.sqrt 2 := le_of_mul_le_mul_right hkey hcpos
        rw [Metric.mem_ball]; simp only [hdV, List.headD_cons]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), dist_nonneg (x := x) (y := u1)]
      · exact Set.empty_subset _
    · rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3]; split_ifs with hc
      · obtain ⟨s, -, hdist, hseq⟩ := MXI_EXPLICIT V ul u0 u1 u2 u3 hs hp hb hul hc.1 hc.2
        refine convexHull_min ?_ (convex_ball _ _)
        rintro z (hz | rfl)
        · exact hlist4 (SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul 2 (by rw [hb.1]; norm_num) hz)
        · rw [← hseq, Metric.mem_ball, dist_comm, hdist]
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      · exact Set.empty_subset _
  · rw [(MCELL_EXPLICIT i V ul).2.2.2.2 h4, mcell4]; split_ifs
    · exact convexHull_min hlist4 (convex_ball _ _)
    · exact Set.empty_subset _

end Kepler.Text
