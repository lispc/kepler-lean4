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
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Iterate
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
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
public import Kepler.Text.Packing.LeafCell.ArclengthMono
public import Kepler.Text.Packing.LeafCell.ChiMsbCell
public import Kepler.Text.Packing.LeafCell.CellConvexity
public import Kepler.Text.Packing.LeafCell.Compatibility
public import Kepler.Text.Packing.LeafCell.EdgeFirst23

@[expose] public section

/-!
# Leaf Cells: Edge-First Reparameterization for 4-Cells and `FCHKUGT`

Flyspeck source: `packing/leaf_cell.hl` (lines 3375–3528).
Proves edge-first reparameterization for 4-cells (`MCELL4_EDGE_FIRST`), stem-edge
inclusion (`STEM_EDGEX`), and the leaf-cell incidence theorem (`FCHKUGT`).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

private def pa18e_dotR (a : V3) : V3 →ₗ[ℝ] ℝ where
  toFun x := inner ℝ a x
  map_add' x y := inner_add_right a x y
  map_smul' r x := real_inner_smul_right a x r

private theorem pa18_card3_of_distinct {a b c : V3} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    Nat.card ({a, b, c} : Set V3) = 3 := by
  change ({a, b, c} : Set V3).ncard = 3
  rw [Set.ncard_insert_of_notMem (by simp [h1, h2]), Set.ncard_insert_of_notMem (by simp [h3]),
    Set.ncard_singleton]

private theorem pa18e_finrank_ker_dot {a : V3} (ha : a ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (pa18e_dotR a)) = 2 := by
  have hDpos : 0 < pa18e_dotR a a := by
    show 0 < inner ℝ a a; rw [real_inner_self_eq_norm_sq]; positivity
  have hrange_ne : LinearMap.range (pa18e_dotR a) ≠ ⊥ := fun hbot =>
    hDpos.ne' ((Submodule.mem_bot (R := ℝ)).mp (hbot ▸ ⟨a, rfl⟩))
  have hnk := LinearMap.finrank_range_add_finrank_ker (pa18e_dotR a)
  rw [show Module.finrank ℝ V3 = 3 from finrank_euclideanSpace_fin] at hnk
  have hfrle : Module.finrank ℝ (LinearMap.range (pa18e_dotR a)) ≤ 1 := by
    simpa using Submodule.finrank_mono (le_top : LinearMap.range (pa18e_dotR a) ≤ ⊤)
  have hfrne : Module.finrank ℝ (LinearMap.range (pa18e_dotR a)) ≠ 0 :=
    fun h => hrange_ne (Submodule.finrank_eq_zero.mp h)
  omega

private theorem pa18e_affDim_affineSpan (s : Set V3) :
    affDim ((affineSpan ℝ s : Set V3)) = affDim s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [affDim_empty, AffineSubspace.span_empty]
  · simp only [affDim, Set.ne_empty_iff_nonempty.mpr hs,
      Set.ne_empty_iff_nonempty.mpr (hs.mono (subset_affineSpan ℝ s)), ↓reduceIte]
    rw [← AffineSubspace.direction_eq_vectorSpan (affineSpan ℝ s), direction_affineSpan]

private theorem pa18e_affDim_bis_pair {u0 u1 : V3} (hne : u0 ≠ u1) :
    affDim (bis u0 u1) = 2 := by
  rw [BIS_EQ_HYPERPLANE, show {x : V3 | 2 * ((u1 - u0) ⬝ᵥ x) = u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0} =
    {x : V3 | (u1 - u0) ⬝ᵥ x = (u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0) / 2} by
      ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
  exact affDim_hyperplane (sub_ne_zero.mpr hne.symm) _

private theorem pa18e_radv_mono {s t : Set V3} (hs : ¬ affineDependent s)
    (hsub : t ⊆ s) (hne : t.Nonempty) : radV t ≤ radV s := by
  classical
  have hainds : AffineIndependent ℝ (fun x : ↥s => (x : V3)) := not_not.mp hs
  have haindt : AffineIndependent ℝ (fun x : ↥t => (x : V3)) :=
    hainds.comp_embedding
      (⟨fun x => ⟨(x : V3), hsub x.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩ : ↥t ↪ ↥s)
  have hctd : ∀ w ∈ t, radV t = dist (circumcenter t) w :=
    fun w hw => OAPVION2_concl t (not_not.mpr haindt) w hw
  have hcsd : ∀ w ∈ s, radV s = dist (circumcenter s) w :=
    fun w hw => OAPVION2_concl s hs w hw
  have horth : ∀ w ∈ t, ∀ w' ∈ t, inner ℝ (circumcenter s - circumcenter t) (w - w') = 0 := fun w hw w' hw' => by
    have eqR : ∀ (c : V3) (r : ℝ) (z : V3), r = dist c z →
        ‖z‖ ^ 2 - 2 * inner ℝ c z + ‖c‖ ^ 2 = r ^ 2 := fun c r z hz => by
      have h := norm_sub_sq_real z c
      rw [← dist_eq_norm, dist_comm, ← hz, real_inner_comm] at h; exact h.symm
    have t1 := eqR _ _ w (hctd w hw); have t1' := eqR _ _ w' (hctd w' hw')
    have s1 := eqR _ _ w (hcsd w (hsub hw)); have s1' := eqR _ _ w' (hcsd w' (hsub hw'))
    rw [inner_sub_right, inner_sub_left, inner_sub_left]
    linarith only [t1, t1', s1, s1']
  have hctHull := OAPVION1 t (Set.ne_empty_iff_nonempty.mpr hne) (not_not.mpr haindt)
  have hperp : ∀ w ∈ t, inner ℝ (circumcenter s - circumcenter t) (w - circumcenter t) = 0 := fun w hw => by
    have h1 : (w -ᵥ circumcenter t : V3) ∈ (affineSpan ℝ t).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ t hw) hctHull
    rw [direction_affineSpan, vsub_eq_sub] at h1
    have hle : vectorSpan ℝ t ≤ LinearMap.ker (pa18e_dotR (circumcenter s - circumcenter t)) := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨p, hp, p', hp', rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]; dsimp only [pa18e_dotR, LinearMap.coe_mk, AddHom.coe_mk]
      rw [vsub_eq_sub]; exact horth p hp p' hp'
    exact LinearMap.mem_ker.mp (hle h1)
  obtain ⟨w0, hw0⟩ := hne
  have hpyth : ‖w0 - circumcenter s‖ ^ 2 = ‖w0 - circumcenter t‖ ^ 2 + ‖circumcenter s - circumcenter t‖ ^ 2 := by
    rw [show w0 - circumcenter s = (w0 - circumcenter t) - (circumcenter s - circumcenter t) by abel,
      norm_sub_sq_real, real_inner_comm, hperp w0 hw0, mul_zero, sub_zero]
  have h1 : ‖w0 - circumcenter t‖ = radV t := by rw [← dist_eq_norm, dist_comm]; exact (hctd w0 hw0).symm
  have h2 : ‖w0 - circumcenter s‖ = radV s := by rw [← dist_eq_norm, dist_comm]; exact (hcsd w0 (hsub hw0)).symm
  have h2s : radV t ^ 2 ≤ radV s ^ 2 := by
    rw [← h1, ← h2, hpyth]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hp0 : 0 ≤ radV t := by rw [hctd w0 hw0]; exact dist_nonneg
  have hq0 : 0 ≤ radV s := by rw [hcsd w0 (hsub hw0)]; exact dist_nonneg
  exact (sq_le_sq₀ hp0 hq0).mp h2s

private theorem pa18e_affines_inter_ball_eq (s t : Set V3) (x : V3) (r : ℝ)
    (hs : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = s)
    (ht : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = t)
    (hr : 0 < r) (heq : s ∩ Metric.ball x r = t ∩ Metric.ball x r)
    (hx : x ∈ s) : s = t := by
  have hxt : x ∈ t := by
    have h1 : x ∈ s ∩ Metric.ball x r := ⟨hx, Metric.mem_ball_self hr⟩
    rw [heq] at h1; exact h1.1
  obtain ⟨Ks, rfl⟩ := hs; obtain ⟨Kt, rfl⟩ := ht
  have shift : ∀ K : AffineSubspace ℝ V3, x ∈ K →
      ∃ L : Submodule ℝ V3, (L : Set V3) = (fun p : V3 => p - x) '' (K : Set V3) := fun K hxK =>
    ⟨K.direction, by ext q; exact ⟨fun hq => ⟨q + x, AffineSubspace.vadd_mem_of_mem_direction hq hxK, by simp⟩,
      fun ⟨p, hp, h⟩ => h ▸ AffineSubspace.vsub_mem_direction hp hxK⟩⟩
  have hshift : ((fun p : V3 => p - x) '' (Ks : Set V3)) ∩ Metric.ball 0 r =
      ((fun p : V3 => p - x) '' (Kt : Set V3)) ∩ Metric.ball 0 r := by
    ext q; simp only [Set.mem_inter_iff, Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor <;> rintro ⟨⟨p, hp, rfl⟩, hqb⟩
    · have h2 : p ∈ (Kt : Set V3) ∩ Metric.ball x r := heq ▸ ⟨hp, by rwa [Metric.mem_ball, dist_eq_norm]⟩
      exact ⟨⟨p, h2.1, rfl⟩, hqb⟩
    · have h2 : p ∈ (Ks : Set V3) ∩ Metric.ball x r := heq.symm ▸ ⟨hp, by rwa [Metric.mem_ball, dist_eq_norm]⟩
      exact ⟨⟨p, h2.1, rfl⟩, hqb⟩
  have hsub := SUBSPACES_INTER_BALL_EQ_IMP_EQ _ _ r (shift Ks hx) (shift Kt hxt) hr hshift
  ext p
  have hinj : ∀ A : Set V3, (p - x ∈ (fun q : V3 => q - x) '' A) ↔ p ∈ A := fun A =>
    ⟨fun ⟨p', hp', h⟩ => by simpa [show p' = p by simpa using h] using hp', fun hp => ⟨p, hp, rfl⟩⟩
  rw [← hinj, ← hinj, hsub]

private theorem pa18e_YIFVQDV_lemma (V : Set V3) (vl : List V3) (hV : Packing V)
    (hsub : setOfList vl ⊆ V) (hind : ¬ affineDependent (setOfList vl))
    (hhl : hl vl < Real.sqrt 2) :
    affDim (voronoiList V vl) = affDim (⋂₀ {bis (hdV vl) v | v ∈ setOfList vl}) := by
  classical
  cases vl with
  | nil =>
    have h1 : voronoiList V [] = univ := by ext q; simp [voronoiList, voronoiSet, setOfList]
    have h2 : ⋂₀ {bis (hdV []) v | v ∈ setOfList []} = univ := by ext q; simp [setOfList]
    rw [h1, h2]
  | cons a t =>
    set vl := a :: t
    have hgap : ∀ u ∈ setOfList vl, ∀ v ∈ V \ setOfList vl,
        dist v (circumcenter (setOfList vl)) > dist u (circumcenter (setOfList vl)) :=
      fun u hu v hv => XYOFCGX V (setOfList vl) (circumcenter (setOfList vl)) hV hsub hind rfl hhl u v hu hv
    obtain ⟨r, hrpos, hrgap⟩ := NEIGHBORHOOD_lemma V (setOfList vl) (circumcenter (setOfList vl)) hV hsub hgap
    have hdm : hdV vl ∈ setOfList vl := by simp [vl, setOfList, hdV]
    have hpH : circumcenter (setOfList vl) ∈ (affineSpan ℝ (voronoiList V vl) : Set V3) :=
      subset_affineSpan ℝ _ (CIRCUMCENTER_IN_VORONOI_SET V (setOfList vl) hV hsub hind hhl)
    have heq : (affineSpan ℝ (voronoiList V vl) : Set V3) ∩ Metric.ball (circumcenter (setOfList vl)) r =
        (⋂₀ {bis (hdV vl) v | v ∈ setOfList vl}) ∩ Metric.ball (circumcenter (setOfList vl)) r := by
      ext q; constructor
      · rintro ⟨hqa, hqb⟩; exact ⟨AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS V vl hsub hqa, hqb⟩
      · rintro ⟨hqt, hqb⟩
        have hqvc : q ∈ voronoiClosed V (hdV vl) := fun w hw => by
          by_cases hwS : w ∈ setOfList vl
          · exact le_of_eq (Set.mem_sInter.mp hqt _ ⟨w, hwS, rfl⟩)
          · have hg := hrgap q hqb (hdV vl) hdm w ⟨hw, hwS⟩
            rw [dist_comm w q, dist_comm (hdV vl) q] at hg; exact hg.le
        have hqvl : q ∈ voronoiList V vl := by
          rw [VORONOI_LIST_EQ_INTERS_BIS V vl hsub (by simp [vl])]; exact ⟨hqvc, hqt⟩
        exact ⟨subset_affineSpan ℝ _ hqvl, hqb⟩
    have hspaneq := pa18e_affines_inter_ball_eq _ _ _ r ⟨affineSpan ℝ (voronoiList V vl), rfl⟩
      ⟨affineSpan ℝ _, AFFINE_HULL_INTERS_BIS _ _⟩ hrpos heq hpH
    rw [← pa18e_affDim_affineSpan, hspaneq]

private theorem pa18e_bis_mk' (a b : V3) :
    (AffineSubspace.mk' ((2⁻¹ : ℝ) • (a + b)) (LinearMap.ker (pa18e_dotR (b - a))) : Set V3) = bis a b := by
  ext x; rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker]
  show inner ℝ (b - a) (x - (2⁻¹ : ℝ) • (a + b)) = 0 ↔ dist x a = dist x b
  rw [inner_sub_right, real_inner_smul_right, dist_eq_norm, dist_eq_norm,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real x a, norm_sub_sq_real x b]
  have hE : inner ℝ (b - a) (a + b) = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
    rw [inner_add_right, inner_sub_left, inner_sub_left, real_inner_comm b a,
      real_inner_self_eq_norm_sq a, real_inner_self_eq_norm_sq b]; ring
  rw [inner_sub_left, hE]
  constructor <;> intro h <;> linarith [real_inner_comm x a, real_inner_comm x b]

private theorem pa18e_vectorSpan_triple (x y z : V3) :
    vectorSpan ℝ ({x, y, z} : Set V3) = Submodule.span ℝ ({y - x, z - x} : Set V3) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (show x ∈ ({x, y, z} : Set V3) from by simp)]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, rfl | rfl | rfl, rfl⟩
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  · rintro _ (rfl | rfl)
    · exact Submodule.subset_span ⟨y, by simp, rfl⟩
    · exact Submodule.subset_span ⟨z, by simp, rfl⟩

private theorem pa18e_affDim_bis2 {u v w : V3} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hnc : Module.finrank ℝ (vectorSpan ℝ ({u, v, w} : Set V3)) = 2) :
    affDim (bis u v ∩ bis u w) = 1 := by
  classical
  have hfin : ({u, v, w} : Set V3).Finite := by simp
  have : Fintype ↥({u, v, w} : Set V3) := hfin.fintype
  have hind3 : ¬ affineDependent ({u, v, w} : Set V3) := by
    rw [affineDependent, not_not, affineIndependent_iff_not_finrank_vectorSpan_le ℝ
      (fun x : ↥({u, v, w} : Set V3) => (x : V3))
      (by rw [← Nat.card_eq_fintype_card]; exact pa18_card3_of_distinct huv huw hvw),
      Subtype.range_coe, hnc]
    norm_num
  have hc0 : circumcenter ({u, v, w} : Set V3) ∈ bis u v ∩ bis u w :=
    ⟨by show dist _ u = dist _ v; linarith [OAPVION2_concl _ hind3 u (by simp), OAPVION2_concl _ hind3 v (by simp)],
     by show dist _ u = dist _ w; linarith [OAPVION2_concl _ hind3 u (by simp), OAPVION2_concl _ hind3 w (by simp)]⟩
  set K1 := AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + v)) (LinearMap.ker (pa18e_dotR (v - u)))
  set K2 := AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + w)) (LinearMap.ker (pa18e_dotR (w - u)))
  have hK1 : (K1 : Set V3) = bis u v := pa18e_bis_mk' u v
  have hK2 : (K2 : Set V3) = bis u w := pa18e_bis_mk' u w
  have hc0mem : circumcenter ({u, v, w} : Set V3) ∈ ↑(K1 ⊓ K2) := by
    rw [AffineSubspace.mem_inf_iff]
    exact ⟨SetLike.mem_coe.mp (hK1.symm ▸ hc0.1), SetLike.mem_coe.mp (hK2.symm ▸ hc0.2)⟩
  have hcarrier : (bis u v ∩ bis u w : Set V3) = ↑(K1 ⊓ K2) := by rw [← hK1, ← hK2, ← AffineSubspace.coe_inf]
  have hdirEq : (K1 ⊓ K2).direction = LinearMap.ker (pa18e_dotR (v - u)) ⊓ LinearMap.ker (pa18e_dotR (w - u)) := by
    rw [AffineSubspace.direction_inf_of_mem_inf hc0mem, AffineSubspace.direction_mk', AffineSubspace.direction_mk']
  rw [affDim, ite_eq_right_iff.mpr fun h => absurd h (Set.ne_empty_iff_nonempty.mpr ⟨_, hc0⟩),
    hcarrier, ← AffineSubspace.direction_eq_vectorSpan, hdirEq]
  have hle : LinearMap.ker (pa18e_dotR (v - u)) ⊓ LinearMap.ker (pa18e_dotR (w - u)) ≤
      (Submodule.span ℝ ({v - u, w - u} : Set V3))ᗮ := fun q hq => by
    rw [Submodule.mem_orthogonal]; intro y hy
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
    have hq1 : inner ℝ (v - u) q = 0 := hq.1
    have hq2 : inner ℝ (w - u) q = 0 := hq.2
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hq1, hq2]; ring
  have hleFr := Submodule.finrank_mono hle
  have horthrank : Module.finrank ℝ ((Submodule.span ℝ ({v - u, w - u} : Set V3))ᗮ) = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v - u, w - u} : Set V3))
    rw [← pa18e_vectorSpan_triple] at h ⊢
    rw [hnc, show Module.finrank ℝ V3 = 3 from finrank_euclideanSpace_fin] at h
    omega
  have hsubmod := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (pa18e_dotR (v - u))) (LinearMap.ker (pa18e_dotR (w - u)))
  have htop : Module.finrank ℝ ↥(LinearMap.ker (pa18e_dotR (v - u)) ⊔ LinearMap.ker (pa18e_dotR (w - u))) ≤ 3 :=
    (Submodule.finrank_mono (le_top : _ ≤ ⊤)).trans (by rw [finrank_top]; exact finrank_euclideanSpace_fin.le)
  rw [pa18e_finrank_ker_dot (sub_ne_zero.mpr huv.symm),
    pa18e_finrank_ker_dot (sub_ne_zero.mpr huw.symm)] at hsubmod
  rw [horthrank] at hleFr
  have hfr1 : Module.finrank ℝ ↥(LinearMap.ker (pa18e_dotR (v - u)) ⊓ LinearMap.ker (pa18e_dotR (w - u))) = 1 := by omega
  rw [hfr1]; rfl

private theorem pa18e_nc3_of_affInd4 {q0 q1 q2 q3 y x0 x1 x2 : V3}
    (hind : ¬ affineDependent ({q0, q1, q2, q3} : Set V3))
    (hcard : Nat.card ({q0, q1, q2, q3} : Set V3) = 4)
    (hyq : y ∈ ({q0, q1, q2, q3} : Set V3))
    (hsub : ({x0, x1, x2} : Set V3) ⊆ ({q0, q1, q2, q3} : Set V3))
    (hyne : ∀ t ∈ ({x0, x1, x2} : Set V3), t ≠ y)
    (hd : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2) :
    Module.finrank ℝ (vectorSpan ℝ ({x0, x1, x2} : Set V3)) = 2 := by
  classical
  have hup : Module.finrank ℝ (vectorSpan ℝ ({x0, x1, x2} : Set V3)) ≤ 2 := by
    rw [pa18e_vectorSpan_triple]; exact pa18_vol4_span_pair_le (x1 - x0) (x2 - x0)
  have hfin4 : ({q0, q1, q2, q3} : Set V3).Finite := by simp
  have hy3 : y ∉ ({x0, x1, x2} : Set V3) := fun hm => hyne y hm rfl
  have h4eq : ({y, x0, x1, x2} : Set V3) = ({q0, q1, q2, q3} : Set V3) := by
    refine Set.eq_of_subset_of_ncard_le (Set.insert_subset hyq hsub) ?_ hfin4
    rw [Set.ncard_insert_of_notMem hy3]
    have h3 : ({x0, x1, x2} : Set V3).ncard = 3 := pa18_card3_of_distinct hd.1 hd.2.1 hd.2.2
    have h4 : ({q0, q1, q2, q3} : Set V3).ncard = 4 := hcard
    omega
  have hchord : vectorSpan ℝ ({q0, q1, q2, q3} : Set V3) ≤
      vectorSpan ℝ ({x0, x1, x2} : Set V3) ⊔ Submodule.span ℝ ({y - x0} : Set V3) := by
    rw [← h4eq, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p, hp, p', hp', rfl⟩
    rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
    · simp
    · dsimp only; rw [vsub_eq_sub, show p - p' = (p - x0) - (p' - x0) by module]
      exact sub_mem (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
        (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hp' (by simp)))
    · dsimp only; rw [vsub_eq_sub, show p - p' = (p - x0) - (p' - x0) by module]
      exact sub_mem (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hp (by simp)))
        (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
    · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hp hp')
  have hQ1 : Module.finrank ℝ ↥(vectorSpan ℝ ({x0, x1, x2} : Set V3) ⊔ Submodule.span ℝ ({y - x0} : Set V3)) ≤
      Module.finrank ℝ (vectorSpan ℝ ({x0, x1, x2} : Set V3)) + 1 := by
    have hsm := Submodule.finrank_sup_add_finrank_inf_eq
      (vectorSpan ℝ ({x0, x1, x2} : Set V3)) (Submodule.span ℝ ({y - x0} : Set V3))
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({y - x0} : Set V3)) = 1 :=
      finrank_span_singleton (sub_ne_zero.mpr fun h => hy3 (h ▸ by simp))
    omega
  have : Fintype ↥({q0, q1, q2, q3} : Set V3) := hfin4.fintype
  have hge : 3 ≤ Module.finrank ℝ (vectorSpan ℝ ({q0, q1, q2, q3} : Set V3)) := by
    have hind' := not_not.mp hind
    rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ
      (fun x : ↥({q0, q1, q2, q3} : Set V3) => (x : V3))
      (by rwa [← Nat.card_eq_fintype_card]), Subtype.range_coe] at hind'
    omega
  have hmono := Submodule.finrank_mono hchord
  omega

private theorem pa18e_initSublist_four {a b c d : V3} {zl : List V3}
    (hini : initialSublist zl [a, b, c, d]) (hz : 0 < zl.length) :
    zl = [a, b, c, d] ∨ zl = [a, b, c] ∨ zl = [a, b] ∨ zl = [a] := by
  obtain ⟨yl, hyl⟩ := hini
  rcases zl with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨v, t⟩⟩⟩⟩⟩
  · simp at hz
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hyl; grind
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hyl; grind
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hyl; grind
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hyl; grind
  · have := congrArg List.length hyl; simp at this

private theorem pa18e_barV3_of_set (V : Set V3) (w0 w1 w2 w3 : V3) (hp : Packing V)
    (hsub : setOfList [w0, w1, w2, w3] ⊆ V)
    (hd : w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3)
    (hind : ¬ affineDependent (setOfList [w0, w1, w2, w3]))
    (hhl : hl [w0, w1, w2, w3] < Real.sqrt 2)
    (hfull : voronoiNondg V [w0, w1, w2, w3])
    (x0 x1 x2 x3 : V3) (hset : setOfList [x0, x1, x2, x3] = setOfList [w0, w1, w2, w3])
    (hdistx : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3) :
    barV V 3 [x0, x1, x2, x3] := by
  classical
  rw [hl] at hhl
  have hsab : setOfList [w0, w1, w2, w3] = {w0, w1, w2, w3} := by ext t; simp [setOfList]
  have hs4 : ({x0, x1, x2, x3} : Set V3) = setOfList [x0, x1, x2, x3] := by ext t; simp [setOfList]
  have hcardx : Nat.card ({x0, x1, x2, x3} : Set V3) = 4 := by
    rw [hs4, hset, hsab]
    exact pa18_card4_of_distinct hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
  have hindx : ¬ affineDependent ({x0, x1, x2, x3} : Set V3) := by rw [hs4, hset]; exact hind
  refine ⟨rfl, fun vl ⟨hini, hpos⟩ => ?_⟩
  rcases pa18e_initSublist_four hini hpos with rfl | rfl | rfl | rfl
  · exact (pa18_voronoiNondg_congr hset rfl).2 hfull
  · have hs3 : setOfList [x0, x1, x2] = {x0, x1, x2} := by ext t; simp [setOfList]
    have hsub3w : setOfList [x0, x1, x2] ⊆ setOfList [w0, w1, w2, w3] := by
      rw [← hset]; intro t ht; simp only [setOfList, Set.mem_ofPred_eq, List.mem_cons] at ht ⊢; tauto
    have hfr3 : Module.finrank ℝ (vectorSpan ℝ ({x0, x1, x2} : Set V3)) = 2 :=
      pa18e_nc3_of_affInd4 (y := x3) hindx hcardx (by simp)
        (by intro t ht; rcases ht with rfl | rfl | rfl <;> simp)
        (by intro t ht; rcases ht with rfl | rfl | rfl; exacts [hdistx.2.2.1, hdistx.2.2.2.2.1, hdistx.2.2.2.2.2])
        ⟨hdistx.1, hdistx.2.1, hdistx.2.2.2.1⟩
    have hind3 : ¬ affineDependent (setOfList [x0, x1, x2]) := by
      rw [hs3, affineDependent, not_not]
      have : Fintype ↥({x0, x1, x2} : Set V3) := (by simp : ({x0, x1, x2} : Set V3).Finite).fintype
      rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ (fun x : ↥({x0, x1, x2} : Set V3) => (x : V3))
        (by rw [← Nat.card_eq_fintype_card]; exact pa18_card3_of_distinct hdistx.1 hdistx.2.1 hdistx.2.2.2.1),
        Subtype.range_coe, hfr3]; norm_num
    have hhl3 : hl [x0, x1, x2] < Real.sqrt 2 :=
      lt_of_le_of_lt (pa18e_radv_mono hind hsub3w ⟨x0, by simp [setOfList]⟩) hhl
    refine ⟨by norm_num, hsub3w.trans hsub, ?_⟩
    show affDim (voronoiList V [x0, x1, x2]) + ((3 : ℕ) : ℤ) = 4
    rw [pa18e_YIFVQDV_lemma V [x0, x1, x2] hp (hsub3w.trans hsub) hind3 hhl3, hs3]
    have hbis3 : ⋂₀ {bis x0 v | v ∈ ({x0, x1, x2} : Set V3)} = bis x0 x1 ∩ bis x0 x2 := by
      ext q; simp only [Set.mem_sInter, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨h _ ⟨x1, by simp, rfl⟩, h _ ⟨x2, by simp, rfl⟩⟩
      · rintro ⟨h1, h2⟩ _ ⟨z, rfl | rfl | rfl, rfl⟩
        · rfl
        · exact h1
        · exact h2
    change affDim (⋂₀ {bis x0 v | v ∈ ({x0, x1, x2} : Set V3)}) + ((3 : ℕ) : ℤ) = 4
    rw [hbis3, pa18e_affDim_bis2 hdistx.1 hdistx.2.1 hdistx.2.2.2.1 hfr3]; norm_num
  · have hs2 : setOfList [x0, x1] = {x0, x1} := by ext t; simp [setOfList]
    have hsub2w : setOfList [x0, x1] ⊆ setOfList [w0, w1, w2, w3] := by
      rw [← hset]; intro t ht; simp only [setOfList, Set.mem_ofPred_eq, List.mem_cons] at ht ⊢; tauto
    have hind2 : ¬ affineDependent (setOfList [x0, x1]) := by
      rw [hs2, affineDependent, not_not]
      have : Fintype ↥({x0, x1} : Set V3) := (by simp : ({x0, x1} : Set V3).Finite).fintype
      have hcard2 : Nat.card ({x0, x1} : Set V3) = 2 := by
        change ({x0, x1} : Set V3).ncard = 2
        rw [Set.ncard_insert_of_notMem (by simp [hdistx.1]), Set.ncard_singleton]
      rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ (fun x : ↥({x0, x1} : Set V3) => (x : V3))
        (by rwa [← Nat.card_eq_fintype_card]), Subtype.range_coe, vectorSpan_pair_rev,
        finrank_span_singleton (show (x1 -ᵥ x0 : V3) ≠ 0 from sub_ne_zero.mpr hdistx.1.symm)]; norm_num
    have hhl2 : hl [x0, x1] < Real.sqrt 2 :=
      lt_of_le_of_lt (pa18e_radv_mono hind hsub2w ⟨x0, by simp [setOfList]⟩) hhl
    refine ⟨by norm_num, hsub2w.trans hsub, ?_⟩
    show affDim (voronoiList V [x0, x1]) + ((2 : ℕ) : ℤ) = 4
    rw [pa18e_YIFVQDV_lemma V [x0, x1] hp (hsub2w.trans hsub) hind2 hhl2, hs2]
    have hbis2 : ⋂₀ {bis x0 v | v ∈ ({x0, x1} : Set V3)} = bis x0 x1 := by
      ext q; simp only [Set.mem_sInter, Set.mem_ofPred_eq]
      constructor
      · intro h; exact h _ ⟨x1, by simp, rfl⟩
      · rintro h _ ⟨z, rfl | rfl, rfl⟩
        · rfl
        · exact h
    change affDim (⋂₀ {bis x0 v | v ∈ ({x0, x1} : Set V3)}) + ((2 : ℕ) : ℤ) = 4
    rw [hbis2, pa18e_affDim_bis_pair hdistx.1]; norm_num
  · refine ⟨by norm_num, fun t ht => hsub (hset ▸ by simp only [setOfList, Set.mem_ofPred_eq, List.mem_cons] at ht ⊢; tauto), ?_⟩
    show affDim (voronoiList V [x0]) + ((1 : ℕ) : ℤ) = 4
    rw [VORONOI_LIST_SING V x0, AFF_DIM_VORONOI_CLOSED V x0 hp]; norm_num

/-- HOL `MCELL4_EDGE_FIRST` (leaf_cell.hl:3375). -/
theorem MCELL4_EDGE_FIRST {V : Set V3} {ul : List V3} {u v : V3} (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul)
    (he : {u, v} ∈ edgeX V (mcell4 V ul)) :
    ∃ vl, barV V 3 vl ∧ u = vl.getD 0 0 ∧ v = vl.getD 1 0 ∧ mcell4 V ul = mcell4 V vl := by
  have hnn : ¬ nullSet (mcell4 V ul) := fun hnull => by
    obtain ⟨u', -, -, hu', -, -⟩ := he
    simp [VX, hnull] at hu'
  have hhl : hl ul < Real.sqrt 2 := by_contra fun hcon => hnn (by
    show MeasureTheory.volume (mcell4 V ul) = 0; simp [mcell4, hcon])
  obtain ⟨hune, husub⟩ := (BumpP4.MCELL4_EDGE V ul u v hp hs hnn hb).mp he
  obtain ⟨a, b, c, d, rfl⟩ := BARV_3_EXPLICIT V ul hb
  have hdw := pa18e_barV3_distinct V a b c d hp hb
  have hcard := pa18_card4_of_distinct hdw.1 hdw.2.1 hdw.2.2.1 hdw.2.2.2.1 hdw.2.2.2.2.1 hdw.2.2.2.2.2
  have hind := pa18e_affInd_of_barV3 V a b c d hp hb hdw
  have hsab : setOfList [a, b, c, d] = {a, b, c, d} := by ext t; simp [setOfList]
  rw [hsab] at husub
  obtain ⟨e, f, hset4⟩ := SET2_INSERT2 husub hune hcard
  have hcard4 : ({u, v, e, f} : Set V3).ncard = 4 := by rw [← hset4]; exact hcard
  have hle3 : ∀ p q r : V3, ({p, q, r} : Set V3).ncard ≤ 3 := fun p q r => by
    have := Set.ncard_insert_le p {q, r}; have := Set.ncard_insert_le q {r}
    have := Set.ncard_singleton r; omega
  have hde : u ≠ e := fun h => by have := hle3 e v f; rw [show ({u, v, e, f} : Set V3) = {e, v, f} by rw [h]; ext; simp; tauto] at hcard4; omega
  have hdf : u ≠ f := fun h => by have := hle3 f v e; rw [show ({u, v, e, f} : Set V3) = {f, v, e} by rw [h]; ext; simp; tauto] at hcard4; omega
  have hdve : v ≠ e := fun h => by have := hle3 u e f; rw [show ({u, v, e, f} : Set V3) = {u, e, f} by rw [h]; ext; simp] at hcard4; omega
  have hdvf : v ≠ f := fun h => by have := hle3 u f e; rw [show ({u, v, e, f} : Set V3) = {u, f, e} by rw [h]; ext; simp; tauto] at hcard4; omega
  have hdef : e ≠ f := fun h => by have := hle3 u v f; rw [show ({u, v, e, f} : Set V3) = {u, v, f} by rw [h]; ext; simp] at hcard4; omega
  have hset4' : setOfList [u, v, e, f] = setOfList [a, b, c, d] := by
    rw [show setOfList [u, v, e, f] = {u, v, e, f} by ext; simp [setOfList], ← hset4, hsab]
  have hhl' : hl [u, v, e, f] < Real.sqrt 2 := by rw [hl, hset4']; exact hhl
  have hbar' := pa18e_barV3_of_set V a b c d hp (BARV_SUBSET V 3 [a, b, c, d] hb) hdw
    (hsab.symm ▸ hind) hhl (hb.2 [a, b, c, d] ⟨⟨[], (List.append_nil _).symm⟩, by simp⟩)
    u v e f hset4' ⟨hune, hde, hdf, hdve, hdvf, hdef⟩
  refine ⟨[u, v, e, f], hbar', rfl, rfl, ?_⟩
  simp [mcell4, hhl, hhl', hset4']

/-- HOL `STEM_EDGEX` (leaf_cell.hl:3375–3432). -/
theorem STEM_EDGEX {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V ul) :
    {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0} ∈ edgeX V (ccCell V ul) := by
  obtain ⟨hbarU, htrU, -⟩ := (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'
  obtain ⟨he0, he1, -⟩ := EL_CC_UH (V := V) (ul := ul) hp hs hl'
  obtain ⟨u0, u1, u2, rfl⟩ : ∃ u0 u1 u2, ul = [u0, u1, u2] := ⟨_, _, _, list3_eq ul hl'.1.1⟩
  have htrU2 : truncateSimplex 2 (ccUh V [u0, u1, u2]) = [u0, u1, u2] := htrU
  have h0 : (ccUh V [u0, u1, u2]).getD 0 0 = u0 := by rw [he0]; simp
  have h1 : (ccUh V [u0, u1, u2]).getD 1 0 = u1 := by rw [he1]; simp
  rw [h0, h1]
  have hcol := GBEWYFX (V := V) (ul := [u0, u1, u2]) hp hs hl'
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hcol
  have hne01 : u0 ≠ u1 := ne₁₂_of_not_collinear hcol
  have hnull := CC_CELL_NOT_NULLSET hp hs hl'
  rcases CC_KE_34 V [u0, u1, u2] with h3 | h4
  · have hm : ccCell V [u0, u1, u2] = mcell3 V (ccUh V [u0, u1, u2]) := by simp [ccCell, h3, mcell]
    rw [hm] at hnull ⊢
    rw [BumpP4.MCELL3_EDGE V (ccUh V [u0, u1, u2]) u0 u1 hp hs hnull hbarU, htrU2]
    exact ⟨hne01, fun z hz => by rcases hz with rfl | rfl <;> simp [setOfList]⟩
  · have hm : ccCell V [u0, u1, u2] = mcell4 V (ccUh V [u0, u1, u2]) := by simp [ccCell, h4, mcell]
    rw [hm] at hnull ⊢
    rw [BumpP4.MCELL4_EDGE V (ccUh V [u0, u1, u2]) u0 u1 hp hs hnull hbarU, LIST_OF_CC_UH hs hp hl', h0, h1]
    exact ⟨hne01, fun z hz => by rcases hz with rfl | rfl <;> simp [setOfList]⟩

private theorem pa18w5_affsign_mem_affSpan {s t : Set V3} {sgn : ℝ → Prop} {v : V3}
    (hv : Affsign sgn s t v) : v ∈ (affineSpan ℝ (s ∪ t) : Set V3) := by
  obtain ⟨f, hfin, hvec, -, hone⟩ := hv
  by_cases hF : hfin.toFinset = ∅
  · rw [hF, Finset.sum_empty] at hone; norm_num at hone
  · obtain ⟨w₀, hw₀F⟩ := Finset.ne_empty_iff_nonempty.mp hF
    have hw₀S : w₀ ∈ s ∪ t := (Set.Finite.mem_toFinset hfin).1 hw₀F
    have key : v - w₀ = ∑ w ∈ hfin.toFinset, f w • (w - w₀) := by
      rw [Finset.sum_congr rfl fun w _ => smul_sub _ _ _, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hvec, hone, one_smul]
    have hd : v -ᵥ w₀ ∈ (affineSpan ℝ (s ∪ t)).direction := by
      rw [direction_affineSpan, vectorSpan_def, vsub_eq_sub, key]
      exact Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_vsub.2 ⟨w, (Set.Finite.mem_toFinset hfin).1 hw, w₀, hw₀S, rfl⟩))
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hd (subset_affineSpan ℝ (s ∪ t) hw₀S)

private theorem pa18w5_X_IN_AFF_GT_X {S : Set V3} (hS : S.Finite) (x : V3) :
    x ∈ affGt S ({x} : Set V3) := by
  have hfin : (S ∪ {x}).Finite := by simp [hS]
  have hmem : x ∈ hfin.toFinset := by simp
  refine ⟨fun w => if w = x then 1 else 0, hfin, ?_, fun w hw => by simp [Set.mem_singleton_iff.mp hw], ?_⟩
  · rw [Finset.sum_eq_single_of_mem x hmem (fun u _ hu => by simp [hu])]; simp
  · rw [Finset.sum_eq_single_of_mem x hmem (fun u _ hu => by simp [hu])]; simp

/-- HOL `FCHKUGT` (leaf_cell.hl:3432–3528). -/
theorem FCHKUGT {V : Set V3} {u0 u1 u2 u2' : V3} (hs : saturated V) (hp : Packing V)
    (hA : ccA0 [u0, u1, u2] = ccA0 [u0, u1, u2'])
    (hl1 : leaf V [u0, u1, u2]) (hl2 : leaf V [u0, u1, u2']) : u2 = u2' := by
  have hA' : affGt ({u0, u1} : Set V3) {u2} = affGt ({u0, u1} : Set V3) {u2'} := by
    simpa [ccA0] using hA
  have hne01 : u0 ≠ u1 := by
    have hcol := GBEWYFX (V := V) (ul := [u0, u1, u2]) hp hs hl1
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hcol
    exact ne₁₂_of_not_collinear hcol
  obtain ⟨hl1s, -⟩ := ZASUVOR hp hs hl1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, u2]) hp hs hl1
  obtain ⟨g0, g1, g2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, u2']) hp hs hl2
  obtain ⟨w0, w1, w2⟩ := EL_CC_UH (V := V) (ul := [u1, u0, u2]) hp hs hl1s
  rw [pa18_getD3_0] at f0 g0 w0; rw [pa18_getD3_1] at f1 g1 w1; rw [pa18_getD3_2] at f2 g2 w2
  have sV : stem [u0, u1, u2'] = {u0, u1} := by rw [STEM_OF_LEAF hl2, pa18_getD3_0, pa18_getD3_1]
  have sU : stem [u0, u1, u2] = {u0, u1} := by rw [STEM_OF_LEAF hl1, pa18_getD3_0, pa18_getD3_1]
  have sW : stem [u1, u0, u2] = {u1, u0} := by rw [STEM_OF_LEAF hl1s, pa18_getD3_0, pa18_getD3_1]
  have hpair : ({u0, u1} : Set V3) = {u1, u0} := Set.pair_comm u0 u1
  have he : {(ccUh V [u0, u1, u2]).getD 0 0, (ccUh V [u0, u1, u2]).getD 1 0} ∈
      edgeX V (ccCell V [u0, u1, u2']) := by
    have h0 := STEM_EDGEX (V := V) (ul := [u0, u1, u2']) hp hs hl2
    have hset : ({(ccUh V [u0, u1, u2]).getD 0 0, (ccUh V [u0, u1, u2]).getD 1 0} : Set V3) =
        {(ccUh V [u0, u1, u2']).getD 0 0, (ccUh V [u0, u1, u2']).getD 1 0} := by rw [f0, f1, g0, g1]
    rwa [hset]
  have hnA : ccCell V [u0, u1, u2'] ∩ ccA0 [u0, u1, u2] ≠ ∅ := by
    rw [hA, Set.inter_comm]; exact NUNRRDS_0 (V := V) (ul := [u0, u1, u2']) hp hs hl2
  have hdich : ccCell V [u0, u1, u2'] = ccCell V [u0, u1, u2] ∨
      ccCell V [u0, u1, u2'] = ccCell V [u1, u0, u2] :=
    (Classical.em _).imp_right fun hne => by
      have h := CFFONNL hp hs hl1 (CC_CELL_IN_MCELL_SET hs hp hl2) he hnA hne
      rwa [f1, f0, f2] at h
  rcases CC_KE_34 V [u0, u1, u2'] with h3 | h4
  · rcases hdich with hc | hd
    · exact (congrArg (fun L : List V3 => L.getD 2 0)
        (FUEIMOV_3 hs hp hl2 hl1 h3 (by rw [g0, g1, f0, f1]) hc)).symm
    · exact (congrArg (fun L : List V3 => L.getD 2 0)
        (FUEIMOV_3 hs hp hl2 hl1s h3 (by rw [g0, g1, w0, w1, hpair]) hd)).symm
  · by_contra hne22
    rcases hdich with hc | hd
    · have hF := FUEIMOV_4 hs hp hl2 hl1 hc (sV.trans sU.symm) h4 (fun hL => hne22 (congrArg (·.getD 2 0) hL).symm)
      rw [g1, g0, g2, LIST_OF_CC_UH hs hp hl1, f0, f1, f2] at hF
      exact hne01 (congrArg (·.getD 0 0) hF)
    · have hF := FUEIMOV_4 hs hp hl2 hl1s hd (sV.trans (hpair.trans sW.symm)) h4 (fun hL => hne01 (congrArg (·.getD 0 0) hL))
      rw [g1, g0, g2, LIST_OF_CC_UH hs hp hl1s, w0, w1, w2] at hF
      have hpp : u2 = if ccKe V [u0, u1, u2'] = 3 then mxi V (ccUh V [u0, u1, u2'])
          else (ccUh V [u0, u1, u2']).getD 3 0 := by
        rw [ite_eq_right_iff.mpr (by omega)]; exact congrArg (·.getD 2 0) hF
      have hnc := CC_CELL_NOT_COPLANAR_EXTREME hp hs hl2 hpp
      rw [g0, g1, g2] at hnc
      refine hnc ⟨u0, u1, u2, fun t ht => ?_⟩
      rcases ht with rfl | rfl | ht | rfl
      · exact subset_affineSpan ℝ _ (by simp)
      · exact subset_affineSpan ℝ _ (by simp)
      · rw [ht]
        have hx : u2' ∈ affGt ({u0, u1} : Set V3) {u2} :=
          hA' ▸ pa18w5_X_IN_AFF_GT_X (by simp : ({u0, u1} : Set V3).Finite) u2'
        have heq : ({u0, u1} : Set V3) ∪ {u2} = {u0, u1, u2} := by ext; simp; tauto
        exact heq ▸ pa18w5_affsign_mem_affSpan hx
      · exact subset_affineSpan ℝ _ (by simp)

end

end Kepler.Text
