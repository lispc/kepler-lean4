module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.Symmetry
public import Kepler.Text.Packing.MarchalCells.Measurability
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.Analysis.Convex.StrictCombination
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Kepler.Text.Packing.MarchalCells.RadialAnnotations
public import Kepler.Text.Packing.MarchalCells.VoronoiList3

@[expose] public section

/-!
# Marchal Cells: `MXI_EXPLICIT`, `CLOSED_MCELL`, Projections, and `leftActionList` (`marchal2.hl`, Part 3)

Port of Flyspeck `packing/marchal2.hl` (lines 2445–6594):
* Explicit Rogers simplex and `mxi` characterizations (`ROGERS_EXPLICIT`,
  `CLOSEST_POINT_SING`, `MXI_EXPLICIT`, `CONVEX_HULL_4_IMP_2_2`, `MXI_EXPLICIT_OLD`).
* Closedness of every Marchal cell `mcell k V ul` (`CLOSED_MCELL`).
* Orthogonal projection `proj_point`, affine-hull lemmas (`PARALLEL_PROJECTION`,
  `TRANSLATE_AFFINE_KY_LEMMA1`, `IN_AFFINE_HULL_KY_LEMMA3*`), and `S₃` permutation
  preservation (`LEFT_ACTION_LIST_PROPERTIES_p12`).
-/

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## `ROGERS_EXPLICIT`, `CLOSEST_POINT_SING`, `MXI_EXPLICIT`, `CONVEX_HULL_4_IMP_2_2` -/

theorem ROGERS_EXPLICIT (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) :
    rogers V ul = convexHull ℝ {hdV ul, omegaListN V ul 1, omegaListN V ul 2,
      omegaListN V ul 3} := by
  have h4 : ul.length = 4 := hb.1
  refine congrArg (convexHull ℝ) (Set.ext fun y => ?_)
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨j, hj, hy⟩ => ?_, fun h => ?_⟩
  · rw [h4] at hj; subst hy; interval_cases j <;> simp [hdV, omegaListN]
  · rcases h with rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩

theorem CLOSEST_POINT_SING (a b : V3) : closestPoint {a} b = a :=
  Set.mem_singleton_iff.mp
    (Classical.epsilon_spec (p := fun y : V3 => y ∈ ({a} : Set V3) ∧
        ∀ z ∈ ({a} : Set V3), dist b y ≤ dist b z)
      ⟨a, Set.mem_singleton a, fun _ hz => (Set.mem_singleton_iff.mp hz) ▸ le_rfl⟩).1

theorem MXI_EXPLICIT (V : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hul : ul = [u0, u1, u2, u3]) (h2 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h3 : Real.sqrt 2 ≤ hl ul) :
    ∃ s : V3, s ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3) ∧
      dist (hdV ul) s = Real.sqrt 2 ∧ s = mxi V ul := by
  subst hul
  have hTR2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hbar2 : barV V 2 [u0, u1, u2] := by
    simpa [hTR2] using TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by omega)
  have hl2' : hl [u0, u1, u2] < Real.sqrt 2 := hTR2 ▸ h2
  have hlt2 : dist u0 (omegaListN V [u0, u1, u2, u3] 2) < Real.sqrt 2 := by
    rw [OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3, XNHPWAB1 V [u0, u1, u2] 2 hp hbar2 hl2', dist_comm]
    change dist (circumcenter (setOfList [u0, u1, u2])) (hdV [u0, u1, u2]) < Real.sqrt 2
    rw [← HL_EQ_DIST0 V 2 [u0, u1, u2] hp hbar2]
    exact hl2'
  obtain ⟨a, ha1, -, ha3⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V [u0, u1, u2, u3] hp hs hb
  have hw3e : omegaListN V [u0, u1, u2, u3] 3 = a := by
    show closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 2) = a
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3, ha1]
    exact CLOSEST_POINT_SING a _
  have hge3 : Real.sqrt 2 ≤ dist u0 (omegaListN V [u0, u1, u2, u3] 3) := by
    rw [hw3e]; exact ha3 ▸ h3
  obtain ⟨c, hcseg, hcdist⟩ := SEGMENT_INTER_CBALL_LEMMA u0 (Real.sqrt 2)
    (omegaListN V [u0, u1, u2, u3] 2) (omegaListN V [u0, u1, u2, u3] 3) hlt2.le hge3
  have hmxiP : mxi V [u0, u1, u2, u3] ∈ convexHull ℝ
        {omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3} ∧
      dist (mxi V [u0, u1, u2, u3]) (hdV [u0, u1, u2, u3]) = Real.sqrt 2 := by
    unfold mxi
    simp only [not_le.mpr h2, ↓reduceIte]
    exact Classical.epsilon_spec (show ∃ y : V3,
        y ∈ convexHull ℝ {omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3} ∧
        dist y (hdV [u0, u1, u2, u3]) = Real.sqrt 2 from
      ⟨c, by rw [p12_hull_pair]; exact hcseg, by rw [dist_comm]; exact hcdist⟩)
  exact ⟨mxi V [u0, u1, u2, u3], by rw [← p12_hull_pair]; exact hmxiP.1,
    (dist_comm _ _).trans hmxiP.2, rfl⟩

theorem CONVEX_HULL_4_IMP_2_2 (a b c d p : V3) (hp : p ∈ convexHull ℝ {a, b, c, d}) :
    ∃ m n : V3, p ∈ segment ℝ m n ∧ m ∈ segment ℝ a b ∧ n ∈ segment ℝ c d := by
  rw [CONVEX_HULL_4 a b c d] at hp
  obtain ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, rfl⟩ := hp
  rcases eq_or_ne (t3 + t4) 0 with h0 | h0
  · have h3 : t3 = 0 := by linarith
    have h4 : t4 = 0 := by linarith
    simp only [h3, h4, zero_smul, add_zero]
    exact ⟨t1 • a + t2 • b, d, left_mem_segment ℝ _ _,
      ⟨t1, t2, ht1, ht2, by linarith, rfl⟩, right_mem_segment ℝ c d⟩
  · rcases eq_or_ne (t1 + t2) 0 with h0' | h0'
    · have h1 : t1 = 0 := by linarith
      have h2 : t2 = 0 := by linarith
      simp only [h1, h2, zero_smul, zero_add]
      exact ⟨a, t3 • c + t4 • d, right_mem_segment ℝ _ _,
        left_mem_segment ℝ a b, ⟨t3, t4, ht3, ht4, by linarith, rfl⟩⟩
    · have hM : 0 < t1 + t2 := lt_of_le_of_ne (by linarith) (Ne.symm h0')
      have hN : 0 < t3 + t4 := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      refine ⟨(t1 / (t1 + t2)) • a + (t2 / (t1 + t2)) • b,
        (t3 / (t3 + t4)) • c + (t4 / (t3 + t4)) • d,
        ⟨t1 + t2, t3 + t4, hM.le, hN.le, by linarith, ?_⟩,
        ⟨t1 / (t1 + t2), t2 / (t1 + t2), div_nonneg ht1 hM.le, div_nonneg ht2 hM.le,
          by field_simp [hM.ne'], rfl⟩,
        ⟨t3 / (t3 + t4), t4 / (t3 + t4), div_nonneg ht3 hN.le, div_nonneg ht4 hN.le,
          by field_simp [hN.ne'], rfl⟩⟩
      simp only [smul_add, smul_smul]
      field_simp [hM.ne', hN.ne']
      abel

theorem MXI_EXPLICIT_OLD (V : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hul : ul = [u0, u1, u2, u3]) (h2 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h3 : Real.sqrt 2 ≤ hl ul) :
    ∃ s : V3, s ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3) ∧
      dist u0 s = Real.sqrt 2 ∧ s = mxi V ul := by
  subst hul; exact MXI_EXPLICIT V _ u0 u1 u2 u3 hs hp hb rfl h2 h3

/-! ## `CLOSED_MCELL` -/

private theorem p12_mcell2_affGe_disjoint (V : Set V3) (ul : List V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (h3 : Real.sqrt 2 ≤ hl ul) :
    Disjoint ({hdV ul, hdV ul.tail} : Set V3) ({mxi V ul, omegaListN V ul 3} : Set V3) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  have hu0V : u0 ∈ V := BARV_IMP_u0_IN_V V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl
  have hu1V : u1 ∈ V :=
    (hb.2 [u0, u1] ⟨⟨[u2, u3], rfl⟩, by norm_num⟩).2.1 (by simp [setOfList])
  have hu01 : u0 ≠ u1 := p12_barV_head_tail_ne hp hb
  have hω_vor : ∀ {i : ℕ} {v : V3}, i = 2 ∨ i = 3 → v ∈ ({u0, u1} : Set V3) →
      omegaListN V [u0, u1, u2, u3] i ∈ voronoiClosed V v := by
    intro i v hi hv
    have hmem := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 i hb (by omega)
    refine Set.mem_sInter.mp hmem _ ⟨v, ?_, rfl⟩
    rcases hi with rfl | rfl
    · rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
      rcases hv with rfl | rfl <;> simp [setOfList]
    · rw [TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3]
      rcases hv with rfl | rfl <;> simp [setOfList]
  rw [Set.disjoint_left]
  intro a ha ha'
  simp only [hdV, Set.mem_insert_iff, Set.mem_singleton_iff, List.tail_cons, List.headD_cons] at ha ha'
  have h_not_ω : ∀ {i : ℕ}, i = 2 ∨ i = 3 → a = omegaListN V [u0, u1, u2, u3] i → False := by
    intro i hi heq
    rcases ha with ha0 | ha1
    · rw [ha0] at heq
      have h0 := hω_vor hi (Or.inr rfl) u0 hu0V
      rw [← heq, dist_self] at h0; exact hu01 (dist_eq_zero.mp (le_antisymm h0 dist_nonneg))
    · rw [ha1] at heq
      have h0 := hω_vor hi (Or.inl rfl) u1 hu1V
      rw [← heq, dist_self] at h0; exact hu01 (dist_eq_zero.mp (le_antisymm h0 dist_nonneg)).symm
  rcases ha' with hm | hw3
  · by_cases hc : Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3])
    · exact h_not_ω (Or.inl rfl) (hm.trans (by simp [mxi, hc]))
    · obtain ⟨_, _, hs2, hs3⟩ :=
        MXI_EXPLICIT V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl (lt_of_not_ge hc) h3
      rw [hs3, ← hm] at hs2
      rcases ha with ha0 | ha1
      · subst ha0; simp only [hdV, List.headD_cons, dist_self] at hs2
        linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      · subst ha1; simp only [hdV, List.headD_cons] at hs2
        linarith [hp.dist_ge_two hu0V hu1V hu01, p12_sqrt2_lt_two]
  · exact h_not_ω (Or.inr rfl) hw3

theorem CLOSED_MCELL (V : Set V3) (ul : List V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) :
    ∀ k : ℕ, IsClosed (mcell k V ul) := by
  intro k
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · exact (CLOSED_ROGERS V ul hs hp hb).inter Metric.isOpen_ball.isClosed_compl
    · show IsClosed (mcell1 V ul); rw [mcell1]
      split_ifs with hle
      · have hopen : IsOpen (rconeGt (hdV ul) (hdV ul.tail)
            (hl (truncateSimplex 1 ul) / Real.sqrt 2)) := by
          have hF : Continuous fun x : V3 =>
              (x - hdV ul) ⬝ᵥ (hdV ul.tail - hdV ul)
              - dist x (hdV ul) * dist (hdV ul.tail) (hdV ul)
                * (hl (truncateSimplex 1 ul) / Real.sqrt 2) := by fun_prop
          convert hF.isOpen_preimage (Set.Ioi 0) isOpen_Ioi using 1
          ext x; simp [rconeGt, sub_pos]
        exact ((CLOSED_ROGERS V ul hs hp hb).inter Metric.isClosed_closedBall).inter
          hopen.isClosed_compl
      · exact isClosed_empty
    · show IsClosed (mcell2 V ul); rw [mcell2]
      split_ifs with hcond
      · have ha : 0 < hl (truncateSimplex 1 ul) / Real.sqrt 2 :=
          div_pos (BARV_IMP_HL_1_POS_LT V ul hs hp hb) (Real.sqrt_pos.mpr (by norm_num))
        exact ((CLOSED_RCONE_GE (hdV ul) (hdV ul.tail) _ ha).inter
          (CLOSED_RCONE_GE (hdV ul.tail) (hdV ul) _ ha)).inter
          (p12_isClosed_affGe_pair_pair (p12_mcell2_affGe_disjoint V ul hs hp hb hcond.2))
      · exact isClosed_empty
    · show IsClosed (mcell3 V ul); rw [mcell3]
      split_ifs with hcond
      · exact (Set.Finite.isCompact_convexHull ℝ
          ((p12_setOfList_finite (truncateSimplex 2 ul)).union (Set.finite_singleton _))).isClosed
      · exact isClosed_empty
  · rw [mcell]; simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
      show k ≠ 3 by omega, ↓reduceIte, mcell4]
    split_ifs
    · exact (Set.Finite.isCompact_convexHull ℝ (p12_setOfList_finite ul)).isClosed
    · exact isClosed_empty

/-! ## `proj_point`, Projections, and Affine-Hull Lemmas -/

def proj_point (e x : V3) : V3 := x - projHL e x

theorem PRO_EXP (e x : V3) : proj_point e x = ((x ⬝ᵥ e) / (e ⬝ᵥ e)) • e := by
  rw [proj_point, projHL, projection, sub_sub_cancel]

theorem projection_proj_point (e x : V3) : projHL e x = x - proj_point e x := by
  rw [proj_point, sub_sub_cancel]

private theorem p12_proj_point_add (e u v : V3) :
    proj_point e (u + v) = proj_point e u + proj_point e v := by
  rw [PRO_EXP, PRO_EXP, PRO_EXP, WithLp.ofLp_add, add_dotProduct, add_div, add_smul]

private theorem p12_proj_point_smul (e : V3) (c : ℝ) (v : V3) :
    proj_point e (c • v) = c • proj_point e v := by
  rw [PRO_EXP, PRO_EXP, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, smul_smul, mul_div_assoc']

theorem BETWEEN_PROJ_POINT (a b x e : V3) (hx : x ∈ segment ℝ a b) :
    proj_point e x ∈ segment ℝ (proj_point e a) (proj_point e b) := by
  rw [← p12_hull_pair] at hx ⊢
  have h2 : proj_point e x ∈ convexHull ℝ ((proj_point e) '' ({a, b} : Set V3)) := by
    rw [← IsLinearMap.image_convexHull ⟨p12_proj_point_add e, p12_proj_point_smul e⟩]
    exact Set.mem_image_of_mem _ hx
  simpa [Set.image_pair] using h2

theorem PARALLEL_PROJECTION (x y a b : V3) (hx : x ∈ segment ℝ a y) (hab : a ≠ b) :
    ∃ k : ℝ, k ≤ 1 ∧ 0 ≤ k ∧
      projHL (b - a) (x - a) = k • projHL (b - a) (y - a) := by
  have _ := hab
  obtain ⟨α, β, hα, hβ, hsum, hxe⟩ := mem_segment_iff_div.mp hx
  refine ⟨β / (α + β), (div_le_one hsum).mpr (by linarith), div_nonneg hβ hsum.le, ?_⟩
  have hsub : x - a = (β / (α + β)) • (y - a) := by
    have h1 : α / (α + β) = 1 - β / (α + β) := by
      have : α / (α + β) + β / (α + β) = 1 := by rw [← add_div, div_self hsum.ne']
      linarith
    rw [← hxe, h1, sub_smul, one_smul, smul_sub]; abel
  rw [hsub, projection_proj_point, projection_proj_point, p12_proj_point_smul, ← smul_sub]

theorem OMEGA_LIST_TRUNCATE_1_NEW1 (V : Set V3) (u0 u1 u2 : V3) :
    omegaListN V [u0, u1, u2] 1 = omegaList V [u0, u1] := by
  show closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2])) (omegaListN V [u0, u1, u2] 0)
    = closestPoint (voronoiList V (truncateSimplex 1 [u0, u1])) (omegaListN V [u0, u1] 0)
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1, (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u0).1]
  rfl

theorem TRANSLATE_AFFINE_KY_LEMMA1 (a b c x y z : V3) (k : ℝ)
    (ha : a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (hb : b ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (hc : c ∈ affineSpan ℝ ({x, y, z} : Set V3)) :
    a + k • (b - c) ∈ affineSpan ℝ ({x, y, z} : Set V3) := by
  have hdir : k • (b - c) ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction :=
    Submodule.smul_mem _ k (by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hb hc)
  simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hdir ha

theorem IN_AFFINE_HULL_KY_LEMMA3 (x y z p a : V3) (r : ℝ)
    (h1 : p + a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (h2 : p + r • a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (hr : r ≠ 1) : p ∈ affineSpan ℝ ({x, y, z} : Set V3) := by
  have hv' : (r - 1) • a ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction := by
    have hv := AffineSubspace.vsub_mem_direction h2 h1
    rw [sub_smul, one_smul]; rwa [vsub_eq_sub, add_sub_add_left_eq_sub] at hv
  have hneg : (-a : V3) ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction := by
    have h := Submodule.smul_mem (affineSpan ℝ ({x, y, z} : Set V3)).direction (r - 1)⁻¹ hv'
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hr), one_smul] at h
    exact Submodule.neg_mem _ h
  simpa [vadd_eq_add] using (AffineSubspace.vadd_mem_iff_mem_direction (-a) h1).mpr hneg

theorem IN_AFFINE_HULL_KY_LEMMA3_alt (x y z p a : V3) (r : ℝ)
    (h1 : p - a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (h2 : p - r • a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (hr : r ≠ 1) : p ∈ affineSpan ℝ ({x, y, z} : Set V3) := by
  simpa [sub_eq_add_neg, smul_neg] using
    IN_AFFINE_HULL_KY_LEMMA3 x y z p (-a) r
      (by simpa [sub_eq_add_neg] using h1)
      (by simpa [sub_eq_add_neg, smul_neg] using h2) hr

theorem IN_AFFINE_HULL_3_KY_LEMMA2 (X Y Z a b c : V3)
    (hX : X ∈ affineSpan ℝ ({a, b, c} : Set V3))
    (hY : Y ∈ affineSpan ℝ ({a, b, c} : Set V3))
    (hZ : Z ∈ segment ℝ X Y) : Z ∈ affineSpan ℝ ({a, b, c} : Set V3) :=
  (affineSpan_le.mpr (Set.pair_subset hX hY))
    (convexHull_subset_affineSpan ({X, Y} : Set V3) (by rwa [p12_hull_pair]))

/-! ## `LEFT_ACTION_LIST_PROPERTIES_p12` (delegates to `Symmetry.LEFT_ACTION_LIST_PROPERTIES`) -/

theorem LEFT_ACTION_LIST_PROPERTIES_p12 {V : Set V3} {ul xl : List V3} {p : Equiv.Perm ℕ}
    (hpack : Packing V) (hsat : saturated V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j)
    (hxl : xl = leftActionList p ul) :
    barV V 3 xl ∧
      omegaListN V xl 2 = omegaListN V ul 2 ∧
      omegaListN V xl 3 = omegaListN V ul 3 ∧
      mxi V xl = mxi V ul :=
  LEFT_ACTION_LIST_PROPERTIES hpack hsat hbar h1 h2 hperm hfix hxl

end Kepler.Text
end
