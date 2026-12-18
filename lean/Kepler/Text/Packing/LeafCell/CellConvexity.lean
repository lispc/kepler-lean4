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
public import Kepler.Text.Packing.LeafCell.ArclengthMono
public import Kepler.Text.Packing.LeafCell.ChiMsbCell

@[expose] public section

/-!
# Leaf Cells: Cayley–Menger Coplanarity Bridge and Marchal-Cell Convexity

Flyspeck source: `packing/leaf_cell.hl` (lines 1529–2177) and `Collect_geom2`.
-/

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

/-! ## `cc_cell` non-degeneracy and sign -/

/-- HOL `CELL3_NONDEG` (leaf_cell.hl:1529-1575). -/
theorem CELL3_NONDEG {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h3 : ccKe V ul = 3) :
    (mxi V (ccUh V ul)) ∉ affineSpan ℝ (ul.toFinset : Set V3) ∧
      0 < chiMsb ul (mxi V (ccUh V ul)) := by
  have hbar := (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'
  have hQ := Classical.choose_spec (Classical.choose_spec (cc_pe_exists V ul)) hp hs hl'
  have hlen4 : (ccUh V ul).length = 4 := hbar.1.1
  have ho3 : omegaListN V (ccUh V ul) 3 = ccPe1 V ul := by
    have : omegaList V (ccUh V ul) = omegaListN V (ccUh V ul) 3 := by simp [omegaList, hlen4]
    exact this ▸ hbar.2.2
  have ho2 : omegaListN V (ccUh V ul) 2 = circumcenter (ul.toFinset : Set V3) := by
    have hstab : omegaListN V (ccUh V ul) 2 = omegaListN V (truncateSimplex 2 (ccUh V ul)) 2 :=
      OMEGA_LIST_N_LEMMA V (ccUh V ul) 2 0 (by omega)
    have hstab2 : omegaListN V ul 2 = omegaList V ul := by simp [omegaList, hl'.1.1]
    have htr : truncateSimplex 2 (ccUh V ul) = ul := hbar.2.1
    rw [hstab, htr, hstab2, XNHPWAB1 V ul 2 hp hl'.1 hl'.2]
  obtain ⟨⟨t, ht0, _, hmxi⟩, hdist⟩ := MXI_BETWEEN hp hs hl' h3 rfl
  have hchi : chiMsb ul (mxi V (ccUh V ul)) = t * chiMsb ul (ccPe1 V ul) := by
    rw [hmxi, CHI_MSB_ADDITIVE ul _ _ (1 - t) t (by ring), ho2, ho3,
      JDHAWAY_1 hp hs hl', mul_zero, zero_add]
  have htpos : 0 < t := lt_of_le_of_ne ht0 fun htz => by
    have hmx0 : mxi V (ccUh V ul) = circumcenter (ul.toFinset : Set V3) := by
      simp [hmxi, ← htz, ho2, ho3]
    have hd : dist (circumcenter (ul.toFinset : Set V3)) (hdV ul) = Real.sqrt 2 := by
      rw [dist_comm, ← hmx0, show hdV ul = (ccUh V ul).getD 0 0 from by
        rw [(EL_CC_UH hp hs hl').1]; cases ul <;> rfl]
      exact hdist
    linarith [HL_EQ_DIST0 V 2 ul hp hl'.1, hl'.2]
  have hpos : 0 < chiMsb ul (mxi V (ccUh V ul)) := hchi ▸ mul_pos htpos hQ.2.2
  exact ⟨fun hmem => absurd (AFFINE_IMP_CHI_MSB_0 ul _ hl'.1.1 hmem) hpos.ne', hpos⟩

/-- HOL `CELL_NN` (leaf_cell.hl:1529-1575). -/
theorem CELL_NN {V : Set V3} {ul : List V3} {p : V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (hp' : p ∈ ccCell V ul) :
    0 ≤ chiMsb ul p := by
  have h34 := CC_CELL34 (V := V) (ul := ul)
    (pp := if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) hp hs hl' rfl
  have h3l : ul.length = 3 := hl'.1.1
  have hul3 := list3_eq ul h3l
  have hchi0 : ∀ i ∈ ({0, 1, 2} : Set ℕ), 0 ≤ chiMsb ul (ul.getD i 0) := by
    intro i hi
    have hmem : ul.getD i 0 ∈ (ul.toFinset : Set V3) := by
      rw [hul3]; rcases hi with rfl | rfl | rfl <;> simp
    rw [AFFINE_IMP_CHI_MSB_0 ul _ h3l (mem_affineSpan ℝ hmem)]
  refine convexHull_min ?_ (CHI_MSB_CONVEX ul) (h34 ▸ hp')
  intro q hq
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl'
  rcases hq with rfl | rfl | rfl | rfl
  · exact f0 ▸ hchi0 0 (by simp)
  · exact f1 ▸ hchi0 1 (by simp)
  · exact f2 ▸ hchi0 2 (by simp)
  · split_ifs with h3
    · exact (CELL3_NONDEG hp hs hl' h3).2.le
    · exact (K4_CHI_MSB_POS hp hs hl' ((CC_KE_34 V ul).resolve_left h3)).le

/-- HOL `delta_delta_x` (leaf_cell.hl:1576-1584). -/
theorem delta_delta_x (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaP x1 x2 x3 x6 x5 x4 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaP, deltaX]; ring

/-! ## Cayley–Menger `delta` ↔ coplanarity and positive tetrahedron volume -/

private theorem pa18_deltaP_eq_chi (x1 x2 x3 x4 : V3) :
    deltaP (dist x1 x2 ^ 2) (dist x1 x3 ^ 2) (dist x1 x4 ^ 2)
        (dist x2 x3 ^ 2) (dist x2 x4 ^ 2) (dist x3 x4 ^ 2)
      = 4 * (crossProduct ((x2 - x1 : V3) : Fin 3 → ℝ)
          ((x3 - x1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((x4 - x1 : V3) : Fin 3 → ℝ)) ^ 2 := by
  set a : Fin 3 → ℝ := ((x2 - x1 : V3) : Fin 3 → ℝ)
  set b : Fin 3 → ℝ := ((x3 - x1 : V3) : Fin 3 → ℝ)
  set c : Fin 3 → ℝ := ((x4 - x1 : V3) : Fin 3 → ℝ)
  have d1 : ∀ z : V3, dist x1 z ^ 2 = ((z - x1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((z - x1 : V3) : Fin 3 → ℝ) :=
    fun z => by rw [dist_comm, dist_eq_norm, norm_sq_eq_dot]
  have d2 : ∀ y z : V3, dist y z ^ 2 =
      (((y - x1 : V3) : Fin 3 → ℝ) - ((z - x1 : V3) : Fin 3 → ℝ)) ⬝ᵥ
      (((y - x1 : V3) : Fin 3 → ℝ) - ((z - x1 : V3) : Fin 3 → ℝ)) := fun y z => by
    rw [dist_eq_norm, norm_sq_eq_dot, ← coe_sub18]; congr 2 <;> abel
  have dmix : ∀ f g : Fin 3 → ℝ, (f - g) ⬝ᵥ (f - g) = f ⬝ᵥ f + g ⬝ᵥ g - 2 * (f ⬝ᵥ g) :=
    fun f g => by rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm f g]; ring
  have k1 : ∀ A B C AB AC BC : ℝ,
      deltaP A B C (A + B - 2 * AB) (A + C - 2 * AC) (B + C - 2 * BC) =
        4 * (A * B * C + 2 * (AB * AC * BC) - A * BC ^ 2 - B * AC ^ 2 - C * AB ^ 2) :=
    fun _ _ _ _ _ _ => by simp only [deltaP]; ring
  have k2 : (crossProduct a b ⬝ᵥ c) ^ 2 =
      (a ⬝ᵥ a) * (b ⬝ᵥ b) * (c ⬝ᵥ c) + 2 * ((a ⬝ᵥ b) * (a ⬝ᵥ c) * (b ⬝ᵥ c)) -
        (a ⬝ᵥ a) * (b ⬝ᵥ c) ^ 2 - (b ⬝ᵥ b) * (a ⬝ᵥ c) ^ 2 - (c ⬝ᵥ c) * (a ⬝ᵥ b) ^ 2 := by
    rw [cross_apply]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  rw [d1 x2, d1 x3, d1 x4, d2 x2 x3, d2 x2 x4, d2 x3 x4]
  change deltaP (a ⬝ᵥ a) (b ⬝ᵥ b) (c ⬝ᵥ c) ((a - b) ⬝ᵥ (a - b)) ((a - c) ⬝ᵥ (a - c))
    ((b - c) ⬝ᵥ (b - c)) = _
  rw [dmix a b, dmix a c, dmix b c, k1, k2]

/-- HOL `POS_EQ_NOT_COPLANANR` (collect_geom2.hl:979-988). -/
theorem POS_EQ_NOT_COPLANANR (x1 x2 x3 x4 : V3) :
    0 < deltaP (dist x1 x2 ^ 2) (dist x1 x3 ^ 2) (dist x1 x4 ^ 2)
        (dist x2 x3 ^ 2) (dist x2 x4 ^ 2) (dist x3 x4 ^ 2) ↔
      ¬ CoplanarAlt ({x1, x2, x3, x4} : Set V3) := by
  rw [pa18_deltaP_eq_chi]
  constructor
  · intro h hcop
    obtain ⟨u, v, w, hsub⟩ := coplanar_eq_coplanar_alt.mpr hcop
    rw [pa18_coplanar_chi_zero hsub] at h; norm_num at h
  · intro hnc
    have hne := coplanar_cross_dot x1 x2 x3 x4 (fun hc => hnc (coplanar_eq_coplanar_alt.mp hc))
    exact mul_pos (by norm_num) (sq_pos_iff.2 hne)

private theorem pa18_vol4_vectorSpan4 (a b c d : V3) :
    vectorSpan ℝ ({a, b, c, d} : Set V3)
      = Submodule.span ℝ ({b - a, c - a, d - a} : Set V3) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ ({a, b, c, d} : Set V3) from by simp)]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨p, rfl | rfl | rfl | rfl, rfl⟩
    · simp
    all_goals exact Submodule.subset_span (by simp)
  · rintro _ (rfl | rfl | rfl)
    · exact Submodule.subset_span ⟨b, by simp, rfl⟩
    · exact Submodule.subset_span ⟨c, by simp, rfl⟩
    · exact Submodule.subset_span ⟨d, by simp, rfl⟩

theorem pa18_vol4_span_pair_le (x y : V3) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set V3)) ≤ 2 := by
  have h2 := finrank_span_finset_le_card (R := ℝ) ({x, y} : Finset V3)
  rw [Set.finrank, show (({x, y} : Finset V3) : Set V3) = ({x, y} : Set V3) from by simp] at h2
  exact h2.trans ((Finset.card_insert_le x {y}).trans (by simp))

private theorem pa18_vol4_linInd {a b c d : V3}
    (h : ¬Coplanar ({a, b, c, d} : Set V3)) :
    LinearIndependent ℝ ![b - a, c - a, d - a] := by
  rw [linearIndependent_iff_card_eq_finrank_span,
    show Set.range ![b - a, c - a, d - a] = ({b - a, c - a, d - a} : Set V3) from by
      ext x; simp; tauto]
  by_contra hfr
  simp only [Fintype.card_fin] at hfr
  have h3le : ({b - a, c - a, d - a} : Set V3).finrank ℝ ≤ 3 :=
    (Submodule.finrank_mono le_top).trans (by simp)
  have h2' : Module.finrank ℝ (vectorSpan ℝ ({a, b, c, d} : Set V3)) ≤ 2 := by
    rw [pa18_vol4_vectorSpan4]; change ({b - a, c - a, d - a} : Set V3).finrank ℝ ≤ 2; omega
  have haff : affDim ({a, b, c, d} : Set V3) ≤ 2 := by
    rw [affDim_of_nonempty ⟨a, by simp⟩]; exact_mod_cast h2'
  exact h (AFF_DIM_LE_2_IMP_COPLANAR _ haff)

private theorem pa18_vol4_hull_pos {a b c d : V3}
    (hind : LinearIndependent ℝ ![b - a, c - a, d - a]) :
    0 < MeasureTheory.volume (convexHull ℝ ({a, b, c, d} : Set V3)) := by
  set b0 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  set w : Fin 3 → V3 := ![b - a, c - a, d - a]
  set f : V3 →ₗ[ℝ] V3 := b0.constr ℝ w
  have hfeq : ∀ t, f t = ∑ i, b0.equivFun t i • w i := fun t => by
    conv_lhs => rw [← b0.sum_equivFun t]
    simp [f]
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr fun t ht => by
    have h0 : b0.equivFun t = 0 := funext (Fintype.linearIndependent_iff.mp hind _ (hfeq t ▸ ht))
    rw [← b0.equivFun.symm_apply_apply t, h0, map_zero]
  set e : V3 ≃ₗ[ℝ] V3 := LinearEquiv.ofBijective f ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  set σ : Set V3 := {t | (∀ i, 0 ≤ b0.equivFun t i) ∧
    b0.equivFun t 0 + b0.equivFun t 1 + b0.equivFun t 2 ≤ 1}
  set u : V3 := b0.equivFun.symm (fun _ => (1 / 4 : ℝ))
  have hcoord : ∀ (t : V3) (i : Fin 3), |b0.equivFun t i - 1 / 4| ≤ ‖t - u‖ := fun t i => by
    have hmap : b0.equivFun (t - u) i = b0.equivFun t i - 1 / 4 := by
      rw [map_sub, Pi.sub_apply, show b0.equivFun u i = 1 / 4 from
        congrFun (b0.equivFun.apply_symm_apply _) i]
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← hmap, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hball : Metric.ball u (1 / 12) ⊆ σ := fun t ht => by
    have hnorm : ‖t - u‖ < (1 : ℝ) / 12 := Metric.mem_ball.1 ht
    have h0 := abs_le.1 ((hcoord t 0).trans hnorm.le)
    have h1 := abs_le.1 ((hcoord t 1).trans hnorm.le)
    have h2 := abs_le.1 ((hcoord t 2).trans hnorm.le)
    refine ⟨fun i => ?_, by linarith⟩
    have hi := abs_le.1 ((hcoord t i).trans hnorm.le); linarith
  have hσpos : 0 < MeasureTheory.volume σ :=
    (Metric.isOpen_ball.measure_pos _ ⟨u, Metric.mem_ball_self (by norm_num)⟩).trans_le
      (MeasureTheory.measure_mono hball)
  have hσsub : σ ⊆ e ⁻¹' ((fun x => a + x) ⁻¹' (convexHull ℝ ({a, b, c, d} : Set V3))) := by
    intro t ⟨hnn, hsum⟩
    refine mem_convexHull_of_exists_fintype
      (w := ![1 - (b0.equivFun t 0 + b0.equivFun t 1 + b0.equivFun t 2),
        b0.equivFun t 0, b0.equivFun t 1, b0.equivFun t 2]) (z := ![a, b, c, d]) ?_ ?_ ?_ ?_
    · intro i; fin_cases i
      · show 0 ≤ 1 - (b0.equivFun t 0 + b0.equivFun t 1 + b0.equivFun t 2); linarith
      · exact hnn 0
      · exact hnn 1
      · exact hnn 2
    · rw [Fin.sum_univ_four]
      show (1 - (b0.equivFun t 0 + b0.equivFun t 1 + b0.equivFun t 2)) +
        b0.equivFun t 0 + b0.equivFun t 1 + b0.equivFun t 2 = 1; ring
    · intro i; fin_cases i <;> simp
    · change _ = a + f t
      rw [hfeq t, Fin.sum_univ_three, Fin.sum_univ_four]
      simp only [w, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three]
      module
  by_contra h0
  have hzero : MeasureTheory.volume (convexHull ℝ ({a, b, c, d} : Set V3)) = 0 :=
    le_antisymm (not_lt.1 h0) zero_le
  have hle : MeasureTheory.volume σ ≤ 0 := (MeasureTheory.measure_mono hσsub).trans <| by
    rw [MeasureTheory.Measure.addHaar_preimage_linearEquiv MeasureTheory.volume e _,
      MeasureTheory.measure_preimage_add _ _ _, hzero, mul_zero]
  exact hσpos.not_ge hle

/-- HOL `ZWVCBMN` (leaf_cell.hl:1585-1629). -/
theorem ZWVCBMN (a b c d : V3) (h : ¬Coplanar ({a, b, c, d} : Set V3)) :
    0 < MeasureTheory.volume (convexHull ℝ ({a, b, c, d} : Set V3)) :=
  pa18_vol4_hull_pos (pa18_vol4_linInd h)

private theorem pa18_ncol3_affDep {a b c : V3} (h : ¬Collinear3 a b c) :
    ¬affineDependent ({a, b, c} : Set V3) := by
  have hdim := NOT_COLLINEAR_AFF_DIM2 a b c h
  have hfin : Module.finrank ℝ (vectorSpan ℝ ({a, b, c} : Set V3)) = 2 := by
    simp [affDim] at hdim; exact_mod_cast hdim
  have hcard : Nat.card ({a, b, c} : Set V3) = 3 := by
    change ({a, b, c} : Set V3).ncard = 3
    rw [Set.ncard_insert_of_notMem (by simp [ne₁₂_of_not_collinear h, ne₁₃_of_not_collinear h]),
      Set.ncard_insert_of_notMem (by simp [ne₂₃_of_not_collinear h]), Set.ncard_singleton]
  have hcardfi : Fintype.card ↥({a, b, c} : Set V3) = 3 := by rwa [Nat.card_eq_fintype_card] at hcard
  intro hdep
  refine hdep ?_
  rw [affineIndependent_iff_le_finrank_vectorSpan ℝ
    (fun x : ↥({a, b, c} : Set V3) => (x : V3)) (n := 2) hcardfi, Subtype.range_coe]
  exact hfin.ge

/-! ## Voronoi-list identities and `mcell3` non-planarity -/

/-- HOL `MXI_IN_VORONOI_LIST` (leaf_cell.hl:1630-1665). -/
theorem MXI_IN_VORONOI_LIST {V : Set V3} {vl : List V3} (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 vl) (h1 : Real.sqrt 2 ≤ hl vl)
    (h2 : hl (truncateSimplex 2 vl) < Real.sqrt 2) :
    mxi V vl ∈ voronoiList V (truncateSimplex 2 vl) ∧
      dist (vl.getD 0 0) (mxi V vl) = Real.sqrt 2 := by
  have ho2 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V vl 3 2 2 hp hs hb le_rfl (by omega)
  have ho3 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V vl 3 2 3 hp hs hb (by omega) (by omega)
  obtain ⟨s, hseg, hdist, hmxi⟩ :=
    MXI_EXPLICIT V vl (vl.getD 0 0) (vl.getD 1 0) (vl.getD 2 0) (vl.getD 3 0) hs hp hb
      (list4_eq vl hb.1) h2 h1
  refine ⟨convexHull_min ?_ (CONVEX_VORONOI_LIST V _) (by rw [convexHull_pair, ← hmxi]; exact hseg),
    by rw [show vl.getD 0 0 = hdV vl from by cases vl <;> simp [hdV], ← hmxi]; exact hdist⟩
  rintro _ (rfl | rfl)
  · exact ho2
  · exact ho3

/-- HOL `VORONOI_LIST_EQ` (leaf_cell.hl:1666-1687). -/
theorem VORONOI_LIST_EQ {V : Set V3} {ul : List V3} {p : V3} {k : ℕ}
    (hp : p ∈ voronoiList V ul) (hb : barV V k ul) :
    ∃ r : ℝ, ∀ q ∈ (ul.toFinset : Set V3), dist p q = r := by
  rw [voronoiList, voronoiSet, Set.mem_sInter] at hp
  have hle : ∀ v ∈ (ul.toFinset : Set V3), ∀ w ∈ V, dist p v ≤ dist p w :=
    fun v hv => hp _ ⟨v, hv, rfl⟩
  have hhd := HD_IN_SET_OF_LIST ul (by have := hb.1; omega)
  have hsub := BARV_SUBSET V k ul hb
  exact ⟨dist p (hdV ul), fun q hq => le_antisymm (hle q hq _ (hsub hhd)) (hle _ hhd q (hsub hq))⟩

/-- HOL `NOT_COL_IMP_RADV` (leaf_cell.hl:1688-1869). -/
theorem NOT_COL_IMP_RADV (va vb vc : V3) (h : ¬Collinear3 va vb vc) :
    ∀ w ∈ ({va, vb, vc} : Set V3),
      radV ({va, vb, vc} : Set V3) = dist (circumcenter ({va, vb, vc} : Set V3)) w :=
  OAPVION2_concl ({va, vb, vc} : Set V3) (pa18_ncol3_affDep h)

/-- HOL `MCELL3_NONPLANAR` (leaf_cell.hl:1698-1794). -/
theorem MCELL3_NONPLANAR {V : Set V3} {vl : List V3} (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 vl) (h1 : Real.sqrt 2 ≤ hl vl)
    (h2 : hl (truncateSimplex 2 vl) < Real.sqrt 2) :
    ¬Coplanar (mcell3 V vl) := by
  have e0 := BARV3_TRUNC2 hb
  have hb2 := TRUNCATE_SIMPLEX_BARV V 2 3 vl hb (by omega)
  have hT : ((truncateSimplex 2 vl).toFinset : Set V3) =
      ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) := by rw [e0]; ext; simp
  have hncol : ¬Collinear3 (vl.getD 0 0) (vl.getD 1 0) (vl.getD 2 0) := by
    have := GBEWYFX hp hs ⟨hb2, h2⟩; rwa [e0] at this
  have hmxi := MXI_IN_VORONOI_LIST hp hs hb h1 h2
  have hnotin : mxi V vl ∉ (affineSpan ℝ ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) : Set V3) := by
    intro hmem
    obtain ⟨r, hr⟩ := VORONOI_LIST_EQ hmxi.1 hb2
    have hd0 : dist (mxi V vl) (vl.getD 0 0) = Real.sqrt 2 := by rw [dist_comm]; exact hmxi.2
    have hr0 : dist (mxi V vl) (vl.getD 0 0) = r := hr _ (by rw [hT]; simp)
    have hcirc := OAPVION3 ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3)
      (pa18_ncol3_affDep hncol) (mxi V vl) hmem
      ⟨Real.sqrt 2, fun w hw => by rw [hr w (hT.symm ▸ hw), ← hr0, hd0]⟩
    have hhlbad : hl (truncateSimplex 2 vl) = Real.sqrt 2 := by
      change radV ((truncateSimplex 2 vl).toFinset : Set V3) = Real.sqrt 2
      rw [hT, NOT_COL_IMP_RADV _ _ _ hncol (vl.getD 0 0) (by simp), ← hcirc, hd0]
    linarith
  rintro ⟨u, v, w, hcsub⟩
  have hm3 : mcell3 V vl = convexHull ℝ (((truncateSimplex 2 vl).toFinset : Set V3) ∪ {mxi V vl}) := by
    simp [mcell3, h1, h2]
  have hdimU : affDim (insert (mxi V vl) ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3)) ≤ 2 :=
    COPLANAR_IMP_AFF_DIM ⟨u, v, w, fun q hq => hcsub <| by
      rw [hm3]; exact subset_convexHull ℝ _ (by
        rw [hT]; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto)⟩
  rw [affDim_insert_of_notMem ⟨vl.getD 0 0, by simp⟩ hnotin,
    NOT_COLLINEAR_AFF_DIM2 _ _ _ hncol] at hdimU
  norm_num at hdimU

/-! ## Marchal-cell convexity and affine intersections -/

/-- HOL `MCELL2_SUBSET_AFF_GE`. -/
theorem MCELL2_SUBSET_AFF_GE (V : Set V3) (ul : List V3) :
    mcell2 V ul ⊆ affGe {hdV ul, hdV ul.tail} {mxi V ul, omegaListN V ul 3} := by
  unfold mcell2; split_ifs
  · exact fun _ hx => hx.2
  · exact Set.empty_subset _

/-- HOL `CONDS_IN_CONV2_pa18`. -/
theorem CONDS_IN_CONV2_pa18 {v w : V3} {t2 t3 : ℝ} (h2 : 0 ≤ t2) (h3 : 0 ≤ t3)
    (hne : ¬(t2 = 0 ∧ t3 = 0)) :
    (t2 / (t2 + t3)) • v + (t3 / (t2 + t3)) • w ∈ convexHull ℝ ({v, w} : Set V3) := by
  have hpos : 0 < t2 + t3 := lt_of_le_of_ne (add_nonneg h2 h3) fun h0 =>
    hne ⟨by linarith, by linarith⟩
  rw [convexHull_pair]
  exact ⟨t2 / (t2 + t3), t3 / (t2 + t3), div_nonneg h2 hpos.le, div_nonneg h3 hpos.le,
    by field_simp, rfl⟩

private theorem pa18_mem_convexHull_triple {a b c p : V3} :
    c ∈ convexHull ℝ ({a, b, p} : Set V3) ↔
      ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
        c = u • a + v • b + w • p := by
  have hset : ({a, b, p, p} : Set V3) = ({a, b, p} : Set V3) := by ext; simp
  rw [← hset, CONVEX_HULL_4]
  exact ⟨fun ⟨t1, t2, t3, t4, h1, h2, h3, h4, hs, hc⟩ =>
      ⟨t1, t2, t3 + t4, h1, h2, add_nonneg h3 h4, by linarith, by rw [hc]; module⟩,
    fun ⟨u, v, w, h1, h2, h3, hs, hc⟩ =>
      ⟨u, v, w, 0, h1, h2, h3, le_rfl, by linarith, by rw [hc]; module⟩⟩

/-- HOL `CONVEX_PLANE_INTER` (leaf_cell.hl:1870-2053). -/
theorem CONVEX_PLANE_INTER (a b p q : V3) (hab : a ≠ b) (hd : a ≠ p ∧ b ≠ p)
    (hq : q ∈ affGt {a, b} {p}) :
    ∃ c, c ∈ affGt {a, b} {p} ∧
      c ∈ convexHull ℝ ({a, b, p} : Set V3) ∩ convexHull ℝ ({a, b, q} : Set V3) := by
  obtain ⟨t3, ht3, t2, hvec⟩ := (affGt_pair_iff hab hd.1.symm hd.2.symm).1 hq
  have hqrep : q = (1 - t2 - t3) • a + t2 • b + t3 • p := by
    have : q = a + (q - a) := by module
    rw [this, hvec]; module
  have hm1 : (0 : ℝ) ≤ max (1 - t2 - t3) 0 := le_max_right _ _
  have hm2 : (0 : ℝ) ≤ max t2 0 := le_max_right _ _
  have hle1 : 1 - t2 - t3 ≤ max (1 - t2 - t3) 0 := le_max_left _ _
  have hle2 : t2 ≤ max t2 0 := le_max_left _ _
  set D := 2 * max (1 - t2 - t3) 0 + 2 * max t2 0 + t3 + 1
  have hDpos : 0 < D := by linarith
  have hτpos : 0 < t3 / D := div_pos ht3 hDpos
  have hτ1 : t3 / D ≤ 1 := (div_le_one hDpos).2 (by linarith)
  refine ⟨((1 - t3 / D) / 2) • a + ((1 - t3 / D) / 2) • b + (t3 / D) • p, ?_, ?_, ?_⟩
  · exact (affGt_pair_iff hab hd.1.symm hd.2.symm).2 ⟨t3 / D, hτpos, (1 - t3 / D) / 2, by module⟩
  · exact pa18_mem_convexHull_triple.2 ⟨(1 - t3 / D) / 2, (1 - t3 / D) / 2, t3 / D,
      by linarith, by linarith, hτpos.le, by ring, rfl⟩
  · refine pa18_mem_convexHull_triple.2 ⟨(1 - t3 / D) / 2 - (1 - t2 - t3) / D,
      (1 - t3 / D) / 2 - t2 / D, 1 / D, ?_, ?_, by positivity, by field_simp; ring, ?_⟩
    · rw [show (1 - t3 / D) / 2 - (1 - t2 - t3) / D =
        (2 * max t2 0 + 1 + 2 * (max (1 - t2 - t3) 0 - (1 - t2 - t3))) / (2 * D) by
        dsimp [D]; field_simp; ring]
      exact div_nonneg (by linarith) (by linarith)
    · rw [show (1 - t3 / D) / 2 - t2 / D =
        (2 * max (1 - t2 - t3) 0 + 1 + 2 * (max t2 0 - t2)) / (2 * D) by
        dsimp [D]; field_simp; ring]
      exact div_nonneg (by linarith) (by linarith)
    · rw [hqrep]
      apply WithLp.ofLp_injective; funext i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

private theorem pa18_disjoint_of_notCoplanar {a b c p : V3}
    (hnc : ¬Coplanar ({a, b, c, p} : Set V3)) : Disjoint ({a, b, c} : Set V3) {p} := by
  rw [Set.disjoint_singleton_right]
  intro hmem
  refine hnc ⟨a, b, c, fun t ht => ?_⟩
  rcases ht with rfl | rfl | rfl | rfl
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ hmem

/-- HOL `CONVEX_R3_INTER` (leaf_cell.hl:1870-2053). -/
theorem CONVEX_R3_INTER (a b c p q : V3) (hnc : ¬Coplanar ({a, b, c, p} : Set V3))
    (hq : q ∈ affGt {a, b, c} {p}) :
    ∃ d : V3, ¬Coplanar ({a, b, c, d} : Set V3) ∧
      d ∈ convexHull ℝ ({a, b, c, p} : Set V3) ∩ convexHull ℝ ({a, b, c, q} : Set V3) := by
  rw [AFF_GT_3_1 a b c p (pa18_disjoint_of_notCoplanar hnc)] at hq
  obtain ⟨t1, t2, t3, t4, ht4, hsum4, hpoint⟩ := hq
  set D := 4 + 3 * |t1| + 3 * |t2| + 3 * |t3|
  have hDpos : 0 < D := by positivity
  have hs1 : 1 / D ≤ 1 := (div_le_one hDpos).2 (by linarith [abs_nonneg t1, abs_nonneg t2, abs_nonneg t3])
  have hw : ∀ t : ℝ, 3 * |t| ≤ D - 1 → 0 ≤ (1 - 1 / D) / 3 + 1 / D * t := fun t ht => by
    field_simp; linarith [neg_abs_le t]
  have hw1 := hw t1 (by linarith [abs_nonneg t2, abs_nonneg t3])
  have hw2 := hw t2 (by linarith [abs_nonneg t1, abs_nonneg t3])
  have hw3 := hw t3 (by linarith [abs_nonneg t1, abs_nonneg t2])
  have hcomb : (1 - 1 / D) / 3 + 1 / D * t1 + ((1 - 1 / D) / 3 + 1 / D * t2) +
      ((1 - 1 / D) / 3 + 1 / D * t3) + 1 / D * t4 = 1 := by field_simp; linarith
  have hdcomb : ((1 - 1 / D) / 3) • a + ((1 - 1 / D) / 3) • b + ((1 - 1 / D) / 3) • c +
      (1 / D) • q = ((1 - 1 / D) / 3 + 1 / D * t1) • a + ((1 - 1 / D) / 3 + 1 / D * t2) • b +
      ((1 - 1 / D) / 3 + 1 / D * t3) • c + (1 / D * t4) • p := by rw [hpoint]; module
  refine ⟨((1 - 1 / D) / 3) • a + ((1 - 1 / D) / 3) • b + ((1 - 1 / D) / 3) • c + (1 / D) • q,
    fun hc => ?_, ?_, ?_⟩
  · have h0 := (CHI_MSB_COPLANAR a b c _).1 hc
    rw [hdcomb, chi_msb_additive_d a b c p _ _ _ _ hcomb] at h0
    have hχp : chiMsb [a, b, c] p ≠ 0 := fun h => hnc ((CHI_MSB_COPLANAR a b c p).2 h)
    exact hχp ((mul_eq_zero.1 h0).resolve_left (by positivity))
  · rw [CONVEX_HULL_4]
    exact ⟨_, _, _, _, hw1, hw2, hw3, by positivity, hcomb, hdcomb⟩
  · rw [CONVEX_HULL_4]
    exact ⟨_, _, _, _, by linarith, by linarith, by linarith, by positivity, by ring, rfl⟩

private theorem pa18_convex_affGe {s t : Set V3} (hfin : (s ∪ t).Finite) :
    Convex ℝ (affGe s t) := by
  rintro x ⟨f1, _, hx1, hx2, hx3⟩ y ⟨f2, _, hy1, hy2, hy3⟩ a b ha hb hab
  refine ⟨fun p => a * f1 p + b * f2 p, hfin, ?_, fun p hp =>
    add_nonneg (mul_nonneg ha (hx2 p hp)) (mul_nonneg hb (hy2 p hp)), ?_⟩
  · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hx1, hy1]
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx3, hy3, mul_one]; exact hab

/-- HOL `MCELL2_CONVEX` (leaf_cell.hl:2054-2131). -/
theorem MCELL2_CONVEX {V : Set V3} {vl : List V3} (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 vl) : Convex ℝ (mcell2 V vl) := by
  unfold mcell2; split_ifs
  · have hrcone := div_nonneg (BARV_IMP_HL_1_POS_LT V vl hs hp hb).le (Real.sqrt_nonneg 2)
    have hfin : (({hdV vl, hdV vl.tail} ∪ {mxi V vl, omegaListN V vl 3} : Set V3).Finite) :=
      (Set.toFinite _).union (Set.toFinite _)
    exact ((CONVEX_RCONE_GE _ _ _ hrcone).inter (CONVEX_RCONE_GE _ _ _ hrcone)).inter
      (pa18_convex_affGe hfin)
  · exact convex_empty

/-- HOL `MCELL_CONVEX` (leaf_cell.hl:2054-2131). -/
theorem MCELL_CONVEX {V : Set V3} {vl : List V3} {k : ℕ} (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 vl) (hk : 2 ≤ k) : Convex ℝ (mcell k V vl) := by
  match k with
  | 2 => exact MCELL2_CONVEX hs hp hb
  | 3 =>
    show Convex ℝ (mcell3 V vl)
    unfold mcell3; split_ifs
    · exact convex_convexHull ℝ _
    · exact convex_empty
  | n + 4 =>
    have : mcell (n + 4) V vl = mcell4 V vl := by simp [mcell]
    rw [this]; unfold mcell4; split_ifs
    · exact convex_convexHull ℝ _
    · exact convex_empty

/-! ## `chiMsb` positivity and `AJRIPQN_0` -/

/-- HOL `CHI_MSB_AFF_GT_0` (leaf_cell.hl:2132-2177). -/
theorem CHI_MSB_AFF_GT_0 (a b c q q' : V3)
    (hnc : ¬Coplanar ({a, b, c, q} : Set V3))
    (hq : 0 < chiMsb [a, b, c] q) (hq' : 0 < chiMsb [a, b, c] q') :
    q' ∈ affGt {a, b, c} {q} := by
  have hnc' : ¬Coplanar ({a, q, b, c} : Set V3) := by
    rwa [show ({a, q, b, c} : Set V3) = {a, b, c, q} from by ext; simp; tauto]
  have hli := pa18_vol4_linInd hnc'
  have hspan : Submodule.span ℝ (Set.range ![q - a, b - a, c - a]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, finrank_euclideanSpace_fin]; simp)
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).1
    (hspan.symm ▸ Submodule.mem_top : q' - a ∈ _)
  have hdec : f 0 • (q - a) + f 1 • (b - a) + f 2 • (c - a) = q' - a := by
    simpa [Fin.sum_univ_three] using hf
  have hrep : q' = (1 - f 0 - f 1 - f 2) • a + f 1 • b + f 2 • c + f 0 • q := by
    have : q' = a + (q' - a) := by module
    rw [this, ← hdec]; module
  have hchiq' : chiMsb [a, b, c] q' = f 0 * chiMsb [a, b, c] q := by
    rw [hrep]; exact chi_msb_additive_d a b c q _ _ _ _ (by ring)
  rw [AFF_GT_3_1 a b c q (pa18_disjoint_of_notCoplanar hnc)]
  exact ⟨1 - f 0 - f 1 - f 2, f 1, f 2, f 0, by nlinarith, by ring, hrep⟩

/-- HOL `CHI_MSB_POS2` (leaf_cell.hl:2132-2177). -/
theorem CHI_MSB_POS2 (a b c d p : V3) (hd : a ≠ b ∧ b ≠ c)
    (hd' : d ∈ affGt {a, b} {c}) :
    reEqvl (chiMsb [a, b, d] p) (chiMsb [a, b, c] p) := by
  by_cases hca : c = a
  · subst hca
    have hzc : chiMsb [c, b, c] p = 0 := by
      rw [chiMsb_det]; exact Matrix.det_eq_zero_of_row_eq_zero 2 (by intro j; simp)
    have hd0 : chiMsb [c, b, d] p = 0 := by
      rw [chi_msb_swap_23 c b d p, neg_eq_zero]
      obtain ⟨f, hfin, hdsum, -, hdsum1⟩ := hd'
      have hE : hfin.toFinset = {c, b} := by ext w; simp
      rw [hE, Finset.sum_pair hd.1] at hdsum hdsum1
      refine AFFINE_IMP_CHI_MSB_0 [c, b, p] d (by norm_num) ?_
      have hset : ([c, b, p].toFinset : Set V3) = ({c, b, p} : Set V3) := by ext; simp
      rw [hset]
      have hsub : affineSpan ℝ ({c, b} : Set V3) ≤ affineSpan ℝ ({c, b, p} : Set V3) :=
        affineSpan_mono ℝ (by intro x hx; rcases hx with rfl | rfl <;> simp)
      refine hsub ?_
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      exact ⟨f b, by rw [hdsum, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        show f c = 1 - f b by linarith]; module⟩
    rw [hd0, hzc]; exact ⟨1, one_pos, by ring⟩
  · obtain ⟨t3, ht3, hcoe, hdvec⟩ := (affGt_pair_iff hd.1 hca hd.2.symm).1 hd'
    have hadd : chiMsb [a, b, p] d = t3 * chiMsb [a, b, p] c := by
      rw [chiMsb_det a b p d, chiMsb_det a b p c, hdvec]
      simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val', WithLp.ofLp_add, WithLp.ofLp_smul, coe_sub18, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    exact ⟨t3, ht3, by linear_combination (chi_msb_swap_23 a b d p) - hadd -
      t3 * (chi_msb_swap_23 a b c p)⟩

/-- HOL `MCELL_ARG_REDUCE` (leaf_cell.hl:2132-2177). -/
theorem MCELL_ARG_REDUCE (V : Set V3) (ul : List V3) (i : ℕ) :
    ∃ j, j ≤ 4 ∧ mcell i V ul = mcell j V ul := by
  match i with
  | 0 | 1 | 2 | 3 => exact ⟨_, by omega, rfl⟩
  | n + 4 => exact ⟨4, by omega, by simp [mcell]⟩

/-- HOL `AJRIPQN_0` (leaf_cell.hl:2132-2177). -/
theorem AJRIPQN_0 {V : Set V3} {ul vl : List V3} {i j : ℕ} (hp : Packing V)
    (hs : saturated V) (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (hvol : ¬nullSet (mcell i V ul ∩ mcell j V vl)) :
    mcell j V vl = mcell i V ul := by
  obtain ⟨i', hi', hi'e⟩ := MCELL_ARG_REDUCE V ul i
  obtain ⟨j', hj', hj'e⟩ := MCELL_ARG_REDUCE V vl j
  have hmem : ∀ n ≤ 4, n ∈ ({0, 1, 2, 3, 4} : Set ℕ) := fun n hn => by simp; omega
  rw [hi'e, hj'e]
  exact (AJRIPQN V ul vl i' j' hs hp hb1 hb2 (hmem i' hi') (hmem j' hj')
    (by rwa [← hi'e, ← hj'e])).2.symm

end

end Kepler.Text
