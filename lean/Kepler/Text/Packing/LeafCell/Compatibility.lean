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
public import Kepler.Text.Packing.LeafCell.CellConvexity

@[expose] public section

/-!
# Leaf Cells: `CFFONNL` Compatibility and Extreme-Point Rigidity (`FUEIMOV`)

Flyspeck source: `packing/leaf_cell.hl` (lines 2178–3103).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

/-! ### Local helpers -/

private theorem pa18_ccUh_barV {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V ul) : barV V 3 (ccUh V ul) :=
  (Classical.choose_spec (cc_uh_exists V ul) hp hs hl').1

private theorem pa18_ccUh_trunc {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V ul) : truncateSimplex 2 (ccUh V ul) = ul :=
  (Classical.choose_spec (cc_uh_exists V ul) hp hs hl').2.1

private theorem pa18_ccKe_eq3_imp {V : Set V3} {ul : List V3} (h3 : ccKe V ul = 3) :
    Real.sqrt 2 ≤ hl (ccUh V ul) := by
  unfold ccKe at h3; split_ifs at h3 with h <;> [norm_num at h3; exact not_lt.mp h]

private theorem pa18_ccKe_eq4_imp {V : Set V3} {ul : List V3} (h4 : ccKe V ul = 4) :
    hl (ccUh V ul) < Real.sqrt 2 := by
  unfold ccKe at h4; split_ifs at h4 with h <;> [exact h; norm_num at h4]

private theorem pa18_pair_eq_cases {a b c d : V3} (h : ({a, b} : Set V3) = {c, d}) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hc : c ∈ ({a, b} : Set V3) := h ▸ by simp
  have hd : d ∈ ({a, b} : Set V3) := h ▸ by simp
  have ha : a ∈ ({c, d} : Set V3) := h.symm ▸ by simp
  have hb : b ∈ ({c, d} : Set V3) := h.symm ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc hd ha hb
  grind

/-! ### CFFONNL assembly kit (leaf_cell.hl:2178-2514) -/

/-- `getD` reads a 3-list positionally. -/
theorem pa18_getD3_0 (a b c : V3) : ([a, b, c] : List V3).getD 0 0 = a := rfl

theorem pa18_getD3_1 (a b c : V3) : ([a, b, c] : List V3).getD 1 0 = b := rfl

theorem pa18_getD3_2 (a b c : V3) : ([a, b, c] : List V3).getD 2 0 = c := rfl

theorem pa18_set3 (a b c : V3) :
    ([a, b, c].toFinset : Set V3) = ({a, b, c} : Set V3) := by
  ext t; simp

/-- Subsets of a coplanar set are Lebesgue-null. -/
theorem pa18_coplanar_measure_null {s t : Set V3} (hcop : Coplanar s)
    (hsub : t ⊆ s) : MeasureTheory.volume t = 0 := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  have hvs : vectorSpan ℝ ({u, v, w} : Set V3)
      = Submodule.span ℝ ({v - u, w - u} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : u ∈ ({u, v, w} : Set V3))]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro z ⟨q, hq, rfl⟩
      rcases hq with rfl | rfl | rfl
      · simp
      · exact Submodule.subset_span (Or.inl rfl)
      · exact Submodule.subset_span (Or.inr rfl)
    · rintro z (rfl | rfl)
      · exact Submodule.subset_span ⟨v, by simp, rfl⟩
      · exact Submodule.subset_span ⟨w, by simp, rfl⟩
  have hne : (affineSpan ℝ ({u, v, w} : Set V3) : AffineSubspace ℝ V3) ≠ ⊤ := by
    intro htop
    have hdir : (affineSpan ℝ ({u, v, w} : Set V3)).direction = ⊤ :=
      htop ▸ AffineSubspace.direction_top ℝ V3 V3
    have h2 := finrank_span_finset_le_card (R := ℝ) ({v - u, w - u} : Finset V3)
    unfold Set.finrank at h2
    rw [Finset.coe_insert, Finset.coe_singleton] at h2
    have hle : Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction ≤ 2 := by
      rw [direction_affineSpan, hvs]
      exact h2.trans ((Finset.card_insert_le _ _).trans (by simp))
    rw [hdir, finrank_top] at hle
    norm_num at hle
  exact MeasureTheory.measure_mono_null (hsub.trans hsp)
    (MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume _ hne)

/-- `chiMsb ul ·` is affine in the point (`CHI_MSB_ADDITIVE`), so its
nonnegative halfspace is convex. -/
theorem pa18_chi_halfspace_convex (ul : List V3) :
    Convex ℝ {z : V3 | 0 ≤ chiMsb ul z} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [CHI_MSB_ADDITIVE ul x y a b hab]
  positivity

/-- The apex of the cc-cell (`mxi` for `k = 3`, `(ccUh V ul).getD 3 0` for `k = 4`)
lies in the cell with strictly positive `chiMsb`. -/
theorem pa18_ccCell_apex_pos {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    ∃ a : V3, a ∈ ccCell V ul ∧ 0 < chiMsb ul a := by
  have h34 := CC_CELL34 (V := V) (ul := ul)
    (pp := if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) hp hs hl' rfl
  by_cases hk : ccKe V ul = 3
  · simp only [h34, hk, ↓reduceIte]
    exact ⟨mxi V (ccUh V ul), subset_convexHull ℝ _ (by simp), (CELL3_NONDEG hp hs hl' hk).2⟩
  · have h4 : ccKe V ul = 4 := (CC_KE_34 V ul).resolve_left hk
    simp only [h34, hk, ↓reduceIte]
    exact ⟨(ccUh V ul).getD 3 0, subset_convexHull ℝ _ (by simp), K4_CHI_MSB_POS hp hs hl' h4⟩

/-- HOL `CFFONNL` (leaf_cell.hl:2178-2514). -/
theorem CFFONNL {V : Set V3} {ul : List V3} {X : Set V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (hX : X ∈ mcellSet V)
    (he : {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0} ∈ edgeX V X)
    (hA : X ∩ ccA0 ul ≠ ∅) (hne : X ≠ ccCell V ul) :
    X = ccCell V [(ccUh V ul).getD 1 0, (ccUh V ul).getD 0 0, (ccUh V ul).getD 2 0] := by
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := ul) hp hs hl'
  obtain ⟨u0, u1, u2, rfl⟩ : ∃ u0 u1 u2, ul = [u0, u1, u2] := ⟨_, _, _, list3_eq ul hl'.1.1⟩
  rw [e0, e1, pa18_getD3_0, pa18_getD3_1] at he
  rw [e1, e0, e2, pa18_getD3_1, pa18_getD3_0, pa18_getD3_2]
  have hcol0 := GBEWYFX (V := V) (ul := [u0, u1, u2]) hp hs hl'
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hcol0
  have hne01 : u0 ≠ u1 := ne₁₂_of_not_collinear hcol0
  have hne02 : u0 ≠ u2 := ne₁₃_of_not_collinear hcol0
  have hne12 : u1 ≠ u2 := ne₂₃_of_not_collinear hcol0
  obtain ⟨i, ul2, hXeq, hbar2⟩ := hX
  have hnullX : ¬nullSet X := fun hcon => by
    rw [hXeq] at hcon; rw [hXeq, BumpP4.RIJRIED V ul2 i hcon] at he; exact he
  have hXcop : ¬Coplanar X := fun hc => hnullX (pa18_coplanar_measure_null hc subset_rfl)
  simp only [ccA0, List.getElem!_cons_zero, List.getElem!_cons_succ] at hA
  obtain ⟨p, hpX, hpA⟩ := Set.ne_empty_iff_nonempty.mp hA
  have hdim2 : affDim ({u0, u1, u2} : Set V3) = 2 :=
    pa18_set3 u0 u1 u2 ▸ MHFTTZN1 V [u0, u1, u2] 2 hp hl'.1
  obtain ⟨q, hqX, hqspan⟩ :
      ∃ q, q ∈ X ∧ q ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) := by
    by_contra hcon; push Not at hcon; exact hXcop ⟨u0, u1, u2, hcon⟩
  have hχq : chiMsb [u0, u1, u2] q ≠ 0 := fun h0 => by
    refine hqspan (COPLANAR_INSERT q hdim2 ?_)
    convert (CHI_MSB_COPLANAR u0 u1 u2 q).2 h0 using 1
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hstemsub : ({u0, u1} : Set V3) ⊆ X :=
    EDGEX_SUBSET_MCELL V X ({u0, u1} : Set V3) hp hs ⟨i, ul2, hXeq, hbar2⟩ he
  have hik2 : 2 ≤ i := by
    by_contra hcon
    rw [hXeq, BumpP4.EDGE_IMP_K2 V ul2 i hs hp hbar2 (by omega)] at he; exact he
  have hconvX : Convex ℝ X := hXeq ▸ MCELL_CONVEX hs hp hbar2 hik2
  obtain ⟨wl, hwlpos, hwlleaf, hwlast, hwlpair, hwne01, hwne12, hwlcase⟩ :
      ∃ wl : List V3, 0 < chiMsb wl q ∧ leaf V wl ∧ wl.getD 2 0 = u2 ∧
        ({wl.getD 0 0, wl.getD 1 0} : Set V3) = {u0, u1} ∧
        wl.getD 0 0 ≠ wl.getD 1 0 ∧ wl.getD 1 0 ≠ wl.getD 2 0 ∧
        (wl = [u0, u1, u2] ∨ wl = [u1, u0, u2]) := by
    by_cases hsign : 0 < chiMsb [u0, u1, u2] q
    · exact ⟨[u0, u1, u2], hsign, hl', rfl, rfl, hne01, hne12, Or.inl rfl⟩
    · refine ⟨[u1, u0, u2], ?_, (ZASUVOR hp hs hl').1, rfl,
        by ext t; simp; tauto, hne01.symm, hne02, Or.inr rfl⟩
      rw [chi_msb_swap_01 u1 u0 u2 q]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hsign) hχq)
  have hbarY : barV V 3 (ccUh V wl) := pa18_ccUh_barV hp hs hwlleaf
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH (V := V) (ul := wl) hp hs hwlleaf
  have hcc34 := CC_CELL34 (V := V) (ul := wl)
    (pp := if ccKe V wl = 3 then mxi V (ccUh V wl) else (ccUh V wl).getD 3 0) hp hs hwlleaf rfl
  rw [f0, f1, f2] at hcc34
  have hconvY : Convex ℝ (ccCell V wl) := by
    unfold ccCell; rcases CC_KE_34 V wl with hk | hk <;> rw [hk] <;>
      exact MCELL_CONVEX hs hp hbarY (by omega)
  have hwl3 : wl = [wl.getD 0 0, wl.getD 1 0, wl.getD 2 0] := list3_eq wl hwlleaf.1.1
  have hwlset : ({wl.getD 0 0, wl.getD 1 0, wl.getD 2 0} : Set V3) = {u0, u1, u2} := by
    rcases hwlcase with rfl | rfl
    · rfl
    · ext t; simp; tauto
  have hmemY : ({u0, u1, u2} : Set V3) ⊆ ccCell V wl := by
    rw [hcc34, ← hwlset]
    rintro z (rfl | rfl | rfl) <;> exact subset_convexHull ℝ _ (by simp)
  obtain ⟨q', hq'Y, hq'χ⟩ := pa18_ccCell_apex_pos hp hs hwlleaf
  obtain ⟨c, hcA, hcH1, hcH2⟩ := CONVEX_PLANE_INTER u0 u1 u2 p hne01 ⟨hne02, hne12⟩ hpA
  obtain ⟨k1, hk1, heq1⟩ := CHI_MSB_POS2 (wl.getD 0 0) (wl.getD 1 0) (wl.getD 2 0) c q
    ⟨hwne01, hwne12⟩ (by rw [hwlpair, hwlast]; exact hcA)
  obtain ⟨k2, hk2, heq2⟩ := CHI_MSB_POS2 (wl.getD 0 0) (wl.getD 1 0) (wl.getD 2 0) c q'
    ⟨hwne01, hwne12⟩ (by rw [hwlpair, hwlast]; exact hcA)
  have hχcq : 0 < chiMsb [wl.getD 0 0, wl.getD 1 0, c] q := by
    rw [heq1, ← hwl3]; exact mul_pos hk1 hwlpos
  have hχcq' : 0 < chiMsb [wl.getD 0 0, wl.getD 1 0, c] q' := by
    rw [heq2, ← hwl3]; exact mul_pos hk2 hq'χ
  have hncq : ¬Coplanar ({wl.getD 0 0, wl.getD 1 0, c, q} : Set V3) := fun hc =>
    hχcq.ne' ((CHI_MSB_COPLANAR (wl.getD 0 0) (wl.getD 1 0) c q).1 hc)
  obtain ⟨d, hdnc, hdH1, hdH2⟩ := CONVEX_R3_INTER (wl.getD 0 0) (wl.getD 1 0) c q q' hncq
    (CHI_MSB_AFF_GT_0 (wl.getD 0 0) (wl.getD 1 0) c q q' hncq hχcq hχcq')
  have hwl0u : wl.getD 0 0 ∈ ({u0, u1} : Set V3) := by rw [← hwlpair]; simp
  have hwl1u : wl.getD 1 0 ∈ ({u0, u1} : Set V3) := by rw [← hwlpair]; simp
  have hwl0Y : wl.getD 0 0 ∈ ccCell V wl := hmemY (hwlset ▸ by simp)
  have hwl1Y : wl.getD 1 0 ∈ ccCell V wl := hmemY (hwlset ▸ by simp)
  have hcX : c ∈ X := convexHull_min (by
    rintro z (rfl | rfl | rfl)
    · exact hstemsub (by simp)
    · exact hstemsub (by simp)
    · exact hpX) hconvX hcH2
  have hcY : c ∈ ccCell V wl := convexHull_min hmemY hconvY hcH1
  have hdX : d ∈ X := convexHull_min (by
    rintro z (rfl | rfl | rfl | rfl)
    · exact hstemsub hwl0u
    · exact hstemsub hwl1u
    · exact hcX
    · exact hqX) hconvX hdH1
  have hdY : d ∈ ccCell V wl := convexHull_min (by
    rintro z (rfl | rfl | rfl | rfl)
    · exact hwl0Y
    · exact hwl1Y
    · exact hcY
    · exact hq'Y) hconvY hdH2
  have hsubXY : convexHull ℝ ({wl.getD 0 0, wl.getD 1 0, c, d} : Set V3) ⊆ X ∩ ccCell V wl :=
    convexHull_min (by
      rintro z (rfl | rfl | rfl | rfl)
      · exact ⟨hstemsub hwl0u, hwl0Y⟩
      · exact ⟨hstemsub hwl1u, hwl1Y⟩
      · exact ⟨hcX, hcY⟩
      · exact ⟨hdX, hdY⟩) (hconvX.inter hconvY)
  have hnullXY : ¬nullSet (X ∩ ccCell V wl) := fun h0 =>
    (ZWVCBMN (wl.getD 0 0) (wl.getD 1 0) c d hdnc).ne' (MeasureTheory.measure_mono_null hsubXY h0)
  have hXYc : X = ccCell V wl :=
    hXeq.trans (AJRIPQN_0 (V := V) (ul := ul2) (vl := ccUh V wl) (i := i)
      (j := ccKe V wl) hp hs hbar2 hbarY (hXeq ▸ hnullXY)).symm
  rcases hwlcase with rfl | rfl
  · exact absurd hXYc hne
  · exact hXYc

/-! ### Swap-refutation kit -/

/-- Every point of the cc-cell has nonnegative `chiMsb`. -/
theorem pa18_ccCell_chi_nonneg {V : Set V3} {u0 u1 u2 : V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V [u0, u1, u2]) :
    ∀ z ∈ ccCell V [u0, u1, u2], 0 ≤ chiMsb [u0, u1, u2] z := by
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, u2]) hp hs hl'
  have h0 : ∀ w ∈ ({u0, u1, u2} : Set V3), 0 ≤ chiMsb [u0, u1, u2] w := fun w hw =>
    (AFFINE_IMP_CHI_MSB_0 [u0, u1, u2] w (by simp)
      (subset_affineSpan ℝ _ (by rw [pa18_set3]; exact hw))).symm.le
  have hvtx : ({(ccUh V [u0, u1, u2]).getD 0 0, (ccUh V [u0, u1, u2]).getD 1 0,
      (ccUh V [u0, u1, u2]).getD 2 0,
      if ccKe V [u0, u1, u2] = 3 then mxi V (ccUh V [u0, u1, u2])
      else (ccUh V [u0, u1, u2]).getD 3 0} : Set V3)
      ⊆ {z : V3 | 0 ≤ chiMsb [u0, u1, u2] z} := by
    rintro w (rfl | rfl | rfl | rfl)
    · rw [e0, pa18_getD3_0]; exact h0 u0 (by simp)
    · rw [e1, pa18_getD3_1]; exact h0 u1 (by simp)
    · rw [e2, pa18_getD3_2]; exact h0 u2 (by simp)
    · split_ifs with hk
      · exact (CELL3_NONDEG hp hs hl' hk).2.le
      · exact (K4_CHI_MSB_POS hp hs hl' ((CC_KE_34 V _).resolve_left hk)).le
  intro z hz
  rw [CC_CELL34 (V := V) (ul := [u0, u1, u2])
    (pp := if ccKe V [u0, u1, u2] = 3 then mxi V (ccUh V [u0, u1, u2])
      else (ccUh V [u0, u1, u2]).getD 3 0) hp hs hl' rfl] at hz
  exact convexHull_min hvtx (pa18_chi_halfspace_convex [u0, u1, u2]) hz

/-- The two orientations of the cc-cell are distinct sets. -/
theorem pa18_ccCell_swap_ne {V : Set V3} {u0 u1 u2 : V3} (hp : Packing V)
    (hs : saturated V) (hl : leaf V [u0, u1, u2]) :
    ccCell V [u0, u1, u2] ≠ ccCell V [u1, u0, u2] := by
  intro hEq
  obtain ⟨a, haY, haχ⟩ := pa18_ccCell_apex_pos hp hs hl
  have h1 := pa18_ccCell_chi_nonneg hp hs (ZASUVOR hp hs hl).1 a (hEq ▸ haY)
  rw [chi_msb_swap_01 u1 u0 u2 a] at h1
  linarith

/-- HOL `CC_CELL_IN_MCELL_SET` (leaf_cell.hl:2515-2584). -/
theorem CC_CELL_IN_MCELL_SET {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) : ccCell V ul ∈ mcellSet V :=
  ⟨ccKe V ul, ccUh V ul, rfl, pa18_ccUh_barV hp hs hl'⟩

/-- HOL `CARD4_ALL_DISTINCT`. -/
theorem CARD4_ALL_DISTINCT {a b c d : V3} (h4 : Nat.card ({a, b, c, d} : Set V3) = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hle3 : ∀ x y z : V3, Nat.card ({x, y, z} : Set V3) ≤ 3 := fun x y z => by
    change ({x, y, z} : Set V3).ncard ≤ 3
    have h1 := Set.ncard_insert_le x ({y, z} : Set V3)
    have h2 := Set.ncard_insert_le y ({z} : Set V3)
    have h3 := Set.ncard_singleton z
    omega
  have hne : ∀ x y z : V3, ({a, b, c, d} : Set V3) = {x, y, z} → False := fun x y z heq => by
    have := hle3 x y z; rw [← heq] at this; omega
  refine ⟨fun h => hne a c d ?_, fun h => hne a b d ?_, fun h => hne a b c ?_,
    fun h => hne a b d ?_, fun h => hne a b c ?_, fun h => hne a b c ?_⟩ <;>
    (subst h; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

/-- HOL `LENGTH4_SET2`. -/
theorem LENGTH4_SET2 {a b c d e f : V3} (h4 : Nat.card ({a, b, c, d} : Set V3) = 4)
    (hset : ([a, b, c, d].toFinset : Set V3) = ([a, b, e, f].toFinset : Set V3)) :
    (e = c ∧ f = d) ∨ (e = d ∧ f = c) := by
  have h4s : ∀ (p q r s : V3), ([p, q, r, s].toFinset : Set V3) = {p, q, r, s} := fun p q r s => by
    ext t; simp
  rw [h4s, h4s] at hset
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := CARD4_ALL_DISTINCT h4
  obtain ⟨_, hae, haf, hbe, hbf, hef⟩ := CARD4_ALL_DISTINCT (hset ▸ h4)
  have he : e ∈ ({a, b, c, d} : Set V3) := hset ▸ by simp
  have hf : f ∈ ({a, b, c, d} : Set V3) := hset ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he hf
  grind

/-- HOL `LENGTH4_SET2_SWAP01`. -/
theorem LENGTH4_SET2_SWAP01 {a b c d e f : V3}
    (h4 : Nat.card ({a, b, c, d} : Set V3) = 4)
    (hset : ([a, b, c, d].toFinset : Set V3) = ([b, a, e, f].toFinset : Set V3)) :
    (e = c ∧ f = d) ∨ (e = d ∧ f = c) :=
  LENGTH4_SET2 h4 (hset.trans (by ext t; simp; tauto))

/-- HOL `MCELL4_NONPLANAR` (leaf_cell.hl:1608-1629). -/
private theorem pa18_mcell4_nonplanar {V : Set V3} {vl : List V3} (hp : Packing V)
    (hb : barV V 3 vl) (hhl : hl vl < Real.sqrt 2) : ¬Coplanar (mcell4 V vl) := by
  simp only [mcell4, hhl, ↓reduceIte]
  intro hcop
  obtain ⟨x, hplane, hsub⟩ := coplanar_eq_coplanar_alt.1 hcop
  have h1 : affDim (vl.toFinset : Set V3) ≤ 2 :=
    COPLANAR_IMP_AFF_DIM (coplanar_eq_coplanar_alt.2
      ⟨x, hplane, fun q hq => hsub (subset_convexHull ℝ _ hq)⟩)
  have h2 := MHFTTZN1 V vl 3 hp hb
  omega

/-- HOL `CC_CELL_NOT_COPLANAR` (leaf_cell.hl:2585-2621). -/
theorem CC_CELL_NOT_COPLANAR {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) : ¬Coplanar (ccCell V ul) := by
  have hb := pa18_ccUh_barV hp hs hl'
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl'
  rcases CC_KE_34 V ul with h3 | h4
  · rw [ccCell, h3, (MCELL_EXPLICIT 3 V (ccUh V ul)).2.2.2.1]
    refine MCELL3_NONPLANAR hp hs hb (pa18_ccKe_eq3_imp h3) ?_
    rw [BARV3_TRUNC2 hb, e0, e1, e2, ← list3_eq ul hl'.1.1]
    exact hl'.2
  · rw [ccCell, h4, (MCELL_EXPLICIT 4 V (ccUh V ul)).2.2.2.2 (Nat.le_refl 4)]
    exact pa18_mcell4_nonplanar hp hb (pa18_ccKe_eq4_imp h4)

/-- HOL `CC_CELL_NOT_COPLANAR_EXTREME` (leaf_cell.hl:2622-2640). -/
theorem CC_CELL_NOT_COPLANAR_EXTREME {V : Set V3} {ul : List V3} {pp : V3}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hpp : pp = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) :
    ¬Coplanar ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0, pp} : Set V3) := by
  rintro ⟨u2, v2, w2, hcpsub⟩
  refine CC_CELL_NOT_COPLANAR hp hs hl' ⟨u2, v2, w2, ?_⟩
  rw [CC_CELL34 (V := V) (ul := ul) (pp := pp) hp hs hl' hpp]
  exact convexHull_min hcpsub (AffineSubspace.convex _)

/-- HOL `CC_CELL_NOT_NULLSET` (leaf_cell.hl:2641-2661). -/
theorem CC_CELL_NOT_NULLSET {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) : ¬nullSet (ccCell V ul) := by
  intro hnull
  have h34 := CC_CELL34 (V := V) (ul := ul)
    (pp := if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) hp hs hl' rfl
  have hnc := CC_CELL_NOT_COPLANAR_EXTREME (V := V) (ul := ul)
    (pp := if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) hp hs hl' rfl
  rw [nullSet, h34] at hnull
  exact (ZWVCBMN _ _ _ _ hnc).ne' hnull

/-- Four pairwise-distinct points give a 4-element set. -/
theorem pa18_card4_of_distinct {a b c d : V3} (h1 : a ≠ b) (h2 : a ≠ c)
    (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    Nat.card ({a, b, c, d} : Set V3) = 4 := by
  change ({a, b, c, d} : Set V3).ncard = 4
  rw [Set.ncard_insert_of_notMem (by simp; tauto),
    Set.ncard_insert_of_notMem (by simp; tauto),
    Set.ncard_insert_of_notMem (by simp; tauto), Set.ncard_singleton]

private theorem pa18_coplanar4_of_card_ne4 {a b c d : V3}
    (hcard : Nat.card ({a, b, c, d} : Set V3) ≠ 4) : Coplanar ({a, b, c, d} : Set V3) := by
  by_contra hnc
  have hsub : ∀ x y z : V3, ({a, b, c, d} : Set V3) ⊆ {x, y, z} → False := fun x y z h =>
    hnc ⟨x, y, z, h.trans (subset_affineSpan ℝ _)⟩
  refine hcard (pa18_card4_of_distinct ?_ ?_ ?_ ?_ ?_ ?_) <;>
    intro h <;> subst h
  · exact hsub a c d (by rintro q (rfl | rfl | rfl | rfl) <;> simp)
  · exact hsub a b d (by rintro q (rfl | rfl | rfl | rfl) <;> simp)
  · exact hsub a b c (by rintro q (rfl | rfl | rfl | rfl) <;> simp)
  · exact hsub a b d (by rintro q (rfl | rfl | rfl | rfl) <;> simp)
  · exact hsub a b c (by rintro q (rfl | rfl | rfl | rfl) <;> simp)
  · exact hsub a b c (by rintro q (rfl | rfl | rfl | rfl) <;> simp)

/-- HOL `CC_CELL_EXTREME_CARD` (leaf_cell.hl:2662-2678). -/
theorem CC_CELL_EXTREME_CARD {V : Set V3} {ul : List V3} {pp : V3}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hpp : pp = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) :
    Nat.card ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0, pp} : Set V3)
      = 4 := by
  by_contra hcon
  exact CC_CELL_NOT_COPLANAR_EXTREME hp hs hl' hpp (pa18_coplanar4_of_card_ne4 hcon)

/-- HOL `CC_CELL_INDEPENDENT` (leaf_cell.hl:2679-2708). -/
theorem CC_CELL_INDEPENDENT {V : Set V3} {ul : List V3} {pp : V3}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hpp : pp = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) :
    AffineIndependent ℝ (fun x : ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
      (ccUh V ul).getD 2 0, pp} : Set V3) => (x : V3)) := by
  set S : Set V3 := {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0, pp}
  have hcard := CC_CELL_EXTREME_CARD hp hs hl' hpp
  have hne : S ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨(ccUh V ul).getD 0 0, by simp [S]⟩
  have hfin : S.Finite := ((Set.finite_singleton pp).insert _).insert _ |>.insert _
  let : Fintype ↥S := hfin.fintype
  have hcardfi : Fintype.card ↥S = 4 := by rwa [Nat.card_eq_fintype_card] at hcard
  rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ (fun x : ↥S => (x : V3)) (n := 2) hcardfi,
    Subtype.range_coe]
  intro hle
  refine CC_CELL_NOT_COPLANAR_EXTREME hp hs hl' hpp (AFF_DIM_LE_2_IMP_COPLANAR S ?_)
  rw [affDim_ne_empty hne]; exact_mod_cast hle

/-- HOL `CC_CELL_CONVEX_HULL_INJ` (leaf_cell.hl:2709-2731). -/
theorem CC_CELL_CONVEX_HULL_INJ {V : Set V3} {ul vl : List V3} {pu pv : V3}
    (hp : Packing V) (hs : saturated V) (hl1 : leaf V ul) (hl2 : leaf V vl)
    (hpu : pu = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0)
    (hpv : pv = if ccKe V vl = 3 then mxi V (ccUh V vl) else (ccUh V vl).getD 3 0)
    (heq : ccCell V ul = ccCell V vl) :
    ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0, pu} : Set V3)
      = {(ccUh V vl).getD 0 0, (ccUh V vl).getD 1 0, (ccUh V vl).getD 2 0, pv} := by
  have hhull : convexHull ℝ ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
      (ccUh V ul).getD 2 0, pu} : Set V3) = convexHull ℝ ({(ccUh V vl).getD 0 0,
      (ccUh V vl).getD 1 0, (ccUh V vl).getD 2 0, pv} : Set V3) := by
    rw [← CC_CELL34 hp hs hl1 hpu, ← CC_CELL34 hp hs hl2 hpv, heq]
  exact (CONVEX_HULL_EQ_EQ_SET_EQ _ _
    (fun h => h (CC_CELL_INDEPENDENT hp hs hl1 hpu))
    (fun h => h (CC_CELL_INDEPENDENT hp hs hl2 hpv))).1 hhull

/-- HOL `FUEIMOV_K` (leaf_cell.hl:2732-2749). -/
theorem FUEIMOV_K {V : Set V3} {ul vl : List V3} (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V ul) (hl2 : leaf V vl) (heq : ccCell V ul = ccCell V vl) :
    ccKe V ul = ccKe V vl :=
  (AJRIPQN V (ccUh V ul) (ccUh V vl) (ccKe V ul) (ccKe V vl) hs hp
    (pa18_ccUh_barV hp hs hl1) (pa18_ccUh_barV hp hs hl2)
    (by rcases CC_KE_34 V ul with h | h <;> simp [h])
    (by rcases CC_KE_34 V vl with h | h <;> simp [h])
    (by change ¬nullSet (ccCell V ul ∩ ccCell V vl); rw [heq, Set.inter_self]
        exact CC_CELL_NOT_NULLSET hp hs hl2)).1

/-- HOL `MCELL4_EXTREME_POINT` (leaf_cell.hl:2793-?). -/
theorem MCELL4_EXTREME_POINT {V : Set V3} {ul vl : List V3} (hs : saturated V)
    (hp : Packing V) (hl1 : leaf V ul) (hl2 : leaf V vl)
    (heq : ccCell V ul = ccCell V vl) (h4 : ccKe V ul = 4) :
    ((ccUh V ul).toFinset : Set V3) = ((ccUh V vl).toFinset : Set V3) := by
  have h4v : ccKe V vl = 4 := (FUEIMOV_K hs hp hl1 hl2 heq).symm.trans h4
  rw [SET_OF_LIST_CC_UH hs hp hl1, SET_OF_LIST_CC_UH hs hp hl2]
  exact CC_CELL_CONVEX_HULL_INJ hp hs hl1 hl2 (by simp [h4]) (by simp [h4v]) heq

/-- HOL `STEM_OF_LEAF` (leaf_cell.hl:2793-?). -/
theorem STEM_OF_LEAF {V : Set V3} {ul : List V3} (hl' : leaf V ul) :
    stem ul = {ul.getD 0 0, ul.getD 1 0} := by
  rw [stem, list3_eq ul hl'.1.1]
  have hinit : initialSublist [ul.getD 0 0, ul.getD 1 0]
      [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := ⟨[ul.getD 2 0], rfl⟩
  rw [((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 1 _ _).2 ⟨hinit, by simp⟩).1]
  ext t; simp

/-- HOL `FUEIMOV_4` (leaf_cell.hl:2793-2894). -/
theorem FUEIMOV_4 {V : Set V3} {ul vl : List V3} (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V ul) (hl2 : leaf V vl) (heq : ccCell V ul = ccCell V vl)
    (hst : stem ul = stem vl) (h4 : ccKe V ul = 4) (hne : ul ≠ vl) :
    ccUh V vl = [(ccUh V ul).getD 1 0, (ccUh V ul).getD 0 0, (ccUh V ul).getD 3 0,
      (ccUh V ul).getD 2 0] := by
  have h4v : ccKe V vl = 4 := (FUEIMOV_K hs hp hl1 hl2 heq).symm.trans h4
  have hset4 : ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
      (ccUh V ul).getD 3 0} : Set V3) = {(ccUh V vl).getD 0 0, (ccUh V vl).getD 1 0,
      (ccUh V vl).getD 2 0, (ccUh V vl).getD 3 0} := by
    rw [← SET_OF_LIST_CC_UH hs hp hl1, ← SET_OF_LIST_CC_UH hs hp hl2]
    exact MCELL4_EXTREME_POINT hs hp hl1 hl2 heq h4
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl2
  have hcard4 : Nat.card ({ul.getD 0 0, ul.getD 1 0, ul.getD 2 0,
      (ccUh V ul).getD 3 0} : Set V3) = 4 := by
    rw [← e0, ← e1, ← e2]
    exact CC_CELL_EXTREME_CARD hp hs hl1 (by simp [h4])
  have hul3 : ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := list3_eq ul hl1.1.1
  have hvl3 : vl = [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] := list3_eq vl hl2.1.1
  have hU3 : 0 < chiMsb [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] ((ccUh V ul).getD 3 0) :=
    (show chiMsb ul _ = _ by conv_lhs => rw [hul3]) ▸ K4_CHI_MSB_POS hp hs hl1 h4
  have hV3 : 0 < chiMsb [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] ((ccUh V vl).getD 3 0) :=
    (show chiMsb vl _ = _ by conv_lhs => rw [hvl3]) ▸ K4_CHI_MSB_POS hp hs hl2 h4v
  rw [e0, e1, e2, f0, f1, f2] at hset4
  have h4s : ∀ (p q r s : V3), ({p, q, r, s} : Set V3) = ([p, q, r, s].toFinset : Set V3) :=
    fun p q r s => by ext t; simp
  rcases pa18_pair_eq_cases (STEM_OF_LEAF hl1 ▸ STEM_OF_LEAF hl2 ▸ hst) with
    ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩
  · rw [hv0, hv1, h4s, h4s] at hset4
    rcases LENGTH4_SET2 hcard4 hset4 with ⟨he1, _⟩ | ⟨he1, he2⟩
    · exact absurd (by rw [hul3, hvl3, hv0, hv1, he1]) hne
    · rw [chi_msb_swap_23] at hU3; rw [hv0, hv1, he1, he2] at hV3; linarith
  · rw [hv0, hv1, h4s, h4s] at hset4
    rcases LENGTH4_SET2_SWAP01 hcard4 hset4 with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · rw [chi_msb_swap_01] at hU3; rw [hv0, hv1, he1, he2] at hV3; linarith
    · rw [LIST_OF_CC_UH hs hp hl2, f0.trans hv0, f1.trans hv1, f2.trans he1, he2, e1, e0, e2]

/-- HOL `MXI_NOT_IN_V` (leaf_cell.hl:2894-2948). -/
theorem MXI_NOT_IN_V {V : Set V3} {ul : List V3} (hs : saturated V) (hp : Packing V)
    (hl' : leaf V ul) (h3 : ccKe V ul = 3) : mxi V (ccUh V ul) ∉ V := by
  have hbar := pa18_ccUh_barV hp hs hl'
  have hdist : dist ((ccUh V ul).getD 0 0) (mxi V (ccUh V ul)) = Real.sqrt 2 :=
    (MXI_IN_VORONOI_LIST hp hs hbar (pa18_ccKe_eq3_imp h3)
      (by rw [pa18_ccUh_trunc hp hs hl']; exact hl'.2)).2
  have hdIn : (ccUh V ul).getD 0 0 ∈ V :=
    BARV_SUBSET V 3 (ccUh V ul) hbar (by rw [SET_OF_LIST_CC_UH hs hp hl']; simp)
  have hne : (ccUh V ul).getD 0 0 ≠ mxi V (ccUh V ul) := fun he => by
    rw [he, dist_self] at hdist
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne hdist
  have hsq2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  intro hIn
  have h2le := Packing.dist_ge_two hp hdIn hIn hne
  linarith

/-- HOL `MCELL_V_INTER_EXTREME` (leaf_cell.hl:2949-2976). -/
theorem MCELL_V_INTER_EXTREME {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) (h3 : ccKe V ul = 3) :
    V ∩ {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
        mxi V (ccUh V ul)} = (ul.toFinset : Set V3) := by
  have hul3 : (ul.toFinset : Set V3) = {ul.getD 0 0, ul.getD 1 0, ul.getD 2 0} := by
    conv_lhs => rw [list3_eq ul hl'.1.1]
    exact pa18_set3 _ _ _
  have hsubV : (ul.toFinset : Set V3) ⊆ V := BARV_SUBSET V 2 ul hl'.1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl'
  rw [f0, f1, f2, hul3]
  ext q
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hqV, rfl | rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hqV (MXI_NOT_IN_V hs hp hl' h3)
  · rintro (rfl | rfl | rfl) <;>
      exact ⟨hsubV (hul3 ▸ by simp), by simp⟩

/-- HOL `MCELL_EXTREME_DIFF_V` (leaf_cell.hl:2977-3000). -/
theorem MCELL_EXTREME_DIFF_V {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) (h3 : ccKe V ul = 3) :
    ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
        mxi V (ccUh V ul)} : Set V3) \ V = {mxi V (ccUh V ul)} := by
  have hsubV : ({ul.getD 0 0, ul.getD 1 0, ul.getD 2 0} : Set V3) ⊆ V := by
    rw [← pa18_set3, ← list3_eq ul hl'.1.1]; exact BARV_SUBSET V 2 ul hl'.1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl'
  rw [f0, f1, f2]
  ext q
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hqV⟩
    · exact absurd (hsubV (by simp)) hqV
    · exact absurd (hsubV (by simp)) hqV
    · exact absurd (hsubV (by simp)) hqV
    · rfl
  · rintro rfl; exact ⟨by simp, MXI_NOT_IN_V hs hp hl' h3⟩

/-- HOL `FUEIMOV_3` (leaf_cell.hl:3000-3114). -/
theorem FUEIMOV_3 {V : Set V3} {ul vl : List V3} (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V ul) (hl2 : leaf V vl) (h3 : ccKe V ul = 3)
    (hst : ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0} : Set V3)
        = {(ccUh V vl).getD 0 0, (ccUh V vl).getD 1 0})
    (heq : ccCell V ul = ccCell V vl) : ul = vl := by
  have h3v : ccKe V vl = 3 := (FUEIMOV_K hs hp hl1 hl2 heq).symm.trans h3
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl2
  have hset4 := CC_CELL_CONVEX_HULL_INJ (pu := mxi V (ccUh V ul)) (pv := mxi V (ccUh V vl))
    hp hs hl1 hl2 (by simp [h3]) (by simp [h3v]) heq
  have hmxi : mxi V (ccUh V ul) = mxi V (ccUh V vl) :=
    Set.singleton_eq_singleton_iff.mp <| by
      rw [← MCELL_EXTREME_DIFF_V hs hp hl1 h3, ← MCELL_EXTREME_DIFF_V hs hp hl2 h3v, hset4]
  have hul3 : ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := list3_eq ul hl1.1.1
  have hvl3 : vl = [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] := list3_eq vl hl2.1.1
  have htri : ({ul.getD 0 0, ul.getD 1 0, ul.getD 2 0} : Set V3)
      = {vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} := by
    rw [← pa18_set3, ← pa18_set3, ← hul3, ← hvl3,
      ← MCELL_V_INTER_EXTREME hs hp hl1 h3, ← MCELL_V_INTER_EXTREME hs hp hl2 h3v, hset4]
  have hcard : Nat.card ({ul.getD 0 0, ul.getD 1 0, ul.getD 2 0,
      mxi V (ccUh V ul)} : Set V3) = 4 := by
    rw [← e0, ← e1, ← e2]
    exact CC_CELL_EXTREME_CARD hp hs hl1 (by simp [h3])
  obtain ⟨_, d02, _, d12, _, _⟩ := CARD4_ALL_DISTINCT hcard
  have hu2m : ul.getD 2 0 ∈ ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) := htri ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2m
  have hU3 : 0 < chiMsb [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] (mxi V (ccUh V ul)) :=
    (show chiMsb ul _ = _ by conv_lhs => rw [hul3]) ▸ (CELL3_NONDEG hp hs hl1 h3).2
  have hV3 : 0 < chiMsb [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] (mxi V (ccUh V vl)) :=
    (show chiMsb vl _ = _ by conv_lhs => rw [hvl3]) ▸ (CELL3_NONDEG hp hs hl2 h3v).2
  rw [e0, e1, f0, f1] at hst
  rcases pa18_pair_eq_cases hst with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩
  · rw [hv0, hv1] at hu2m
    rcases hu2m with hc | hc | hc
    · exact absurd hc d02.symm
    · exact absurd hc d12.symm
    · rw [hul3, hvl3, hv0, hv1, hc.symm]
  · rw [hv0, hv1] at hu2m
    rcases hu2m with hc | hc | hc
    · exact absurd hc d12.symm
    · exact absurd hc d02.symm
    · rw [hv0, hv1, hc.symm, chi_msb_swap_01, ← hmxi] at hV3; linarith

end

end Kepler.Text
