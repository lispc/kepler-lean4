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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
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

@[expose] public section

/-!
# Leaf Cells: Oriented Determinant (`chiMsb`) and `ccCell` Structure

Flyspeck source: `packing/leaf_cell.hl` (lines 424–1528).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

def Permutes (p : ℕ → ℕ) (s : Set ℕ) : Prop :=
  (∀ x ∈ s, p x ∈ s) ∧ (∀ x ∉ s, p x = x) ∧ ∀ x y : ℕ, p x = p y → x = y

theorem PERMUTES_a_PERMUTES_b {p : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b)
    (h : Permutes p ((Finset.range (a + 1) : Finset ℕ))) :
    Permutes p ((Finset.range (b + 1) : Finset ℕ)) := by
  refine ⟨fun x hx => ?_, fun x hx => h.2.1 x fun hm => hx <| by
    simp only [Finset.mem_coe, Finset.mem_range] at hm ⊢; omega, h.2.2⟩
  simp only [Finset.mem_coe, Finset.mem_range] at hx ⊢
  rcases le_or_gt x a with hle | hgt
  · have hx' := h.1 x (by simp only [Finset.mem_coe, Finset.mem_range]; omega)
    simp only [Finset.mem_coe, Finset.mem_range] at hx'; omega
  · have := h.2.1 x (by simp only [Finset.mem_coe, Finset.mem_range]; omega); omega

private theorem pa18_initSublist_three {a b c : V3} {zl : List V3}
    (hini : initialSublist zl [a, b, c]) (hz : 0 < zl.length) :
    zl = [a, b, c] ∨ zl = [a, b] ∨ zl = [a] := by
  obtain ⟨yl, hyl⟩ := hini
  rcases zl with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hz hyl
  · rcases hyl with ⟨rfl, _⟩; exact Or.inr (Or.inr rfl)
  · rcases hyl with ⟨rfl, rfl, _⟩; exact Or.inr (Or.inl rfl)
  · rcases hyl with ⟨rfl, rfl, rfl, _⟩; exact Or.inl rfl

theorem pa18_voronoiNondg_congr {V : Set V3} {a b : List V3}
    (hset : (a.toFinset : Set V3) = (b.toFinset : Set V3)) (hlen : a.length = b.length) :
    voronoiNondg V a ↔ voronoiNondg V b := by
  simp only [voronoiNondg, voronoiList, hset, hlen]

theorem ZASUVOR {V : Set V3} {u0 u1 u2 : V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V [u0, u1, u2]) :
    leaf V [u1, u0, u2] ∧ stem [u0, u1, u2] = stem [u1, u0, u2] := by
  have _ := hs
  obtain ⟨hbar, hhl⟩ := hl'
  have hset : ([u1, u0, u2].toFinset : Set V3) = ([u0, u1, u2].toFinset : Set V3) := by
    ext x; simp; tauto
  have hsetp : ([u1, u0].toFinset : Set V3) = ([u0, u1].toFinset : Set V3) := by
    ext x; simp; tauto
  have hfull : voronoiNondg V [u0, u1, u2] := hbar.2 _ ⟨⟨[], by simp⟩, by simp⟩
  have hbar' : barV V 2 [u1, u0, u2] := ⟨rfl, fun vl ⟨hini, hpos⟩ => by
    rcases pa18_initSublist_three hini hpos with rfl | rfl | rfl
    · exact (pa18_voronoiNondg_congr hset rfl).mpr hfull
    · exact (pa18_voronoiNondg_congr hsetp rfl).mpr (hbar.2 [u0, u1] ⟨⟨[u2], rfl⟩, by simp⟩)
    · refine ⟨by norm_num, fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'; · exact hfull.2.1 (by simp)
        · exact absurd hx' (by simp)
      · show affDim (voronoiList V [u1]) + ((1 : ℕ) : ℤ) = 4
        rw [VORONOI_LIST_SING V u1, AFF_DIM_VORONOI_CLOSED V u1 hp]; norm_num⟩
  refine ⟨⟨hbar', by unfold hl; rw [hset]; exact hhl⟩, ?_⟩
  unfold stem
  rw [((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 1 [u0, u1] [u0, u1, u2]).mpr ⟨⟨[u2], rfl⟩, by simp⟩).1,
    ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 1 [u1, u0] [u1, u0, u2]).mpr ⟨⟨[u2], rfl⟩, by simp⟩).1]
  exact hsetp.symm

theorem truncate_set_of_list {vl : List V3} {k : ℕ}
    (hk : 0 < k) (hlen : vl.length = k + 1) :
    (vl.toFinset : Set V3) ⊆ ((truncateSimplex (k - 1) vl).toFinset : Set V3) ∪ {vl.getD k 0} := by
  have hspec : (truncateSimplex (k - 1) vl).length = (k - 1) + 1 ∧
      initialSublist (truncateSimplex (k - 1) vl) vl :=
    Classical.epsilon_spec (p := fun xl : List V3 => xl.length = (k - 1) + 1 ∧ initialSublist xl vl)
      ⟨vl.take ((k - 1) + 1), List.length_take_of_le (by omega),
        ⟨vl.drop ((k - 1) + 1), (List.take_append_drop ((k - 1) + 1) vl).symm⟩⟩
  obtain ⟨yl, hyl⟩ := hspec.2
  have htrlen : (truncateSimplex (k - 1) vl).length = k := by omega
  have hyl1 : yl.length = 1 := by
    have := congrArg List.length hyl; rw [List.length_append] at this; omega
  rcases yl with _ | ⟨y, _ | _⟩ <;> simp at hyl1
  have hyk : vl.getD k 0 = y := by
    rw [hyl, List.getD_append_right _ _ _ _ htrlen.le, htrlen]; simp
  intro x hx
  rw [hyl] at hx
  rcases List.mem_append.mp (List.mem_toFinset.mp hx) with hx' | hx'
  · exact Or.inl (Finset.mem_coe.mpr (List.mem_toFinset.mpr hx'))
  · rw [hyk]; exact Or.inr (by simpa using hx')

theorem list3_eq (ul : List V3) (h : ul.length = 3) :
    ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at h; rfl

theorem list4_eq (ul : List V3) (h : ul.length = 4) :
    ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, ul.getD 3 0] := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h; rfl

theorem coe_sub18 (a b : V3) :
    ((a - b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) - (b : Fin 3 → ℝ) := rfl

theorem chiMsb_det (a b c d : V3) :
    chiMsb [a, b, c] d
      = Matrix.det ![((d - a : V3) : Fin 3 → ℝ), ((b - a : V3) : Fin 3 → ℝ),
        ((c - a : V3) : Fin 3 → ℝ)] := by
  have h1 : chiMsb [a, b, c] d
      = ((d - a : V3) : Fin 3 → ℝ) ⬝ᵥ crossProduct ((b - a : V3) : Fin 3 → ℝ)
          ((c - a : V3) : Fin 3 → ℝ) := by
    simp only [chiMsb, List.getElem!_cons_succ, List.getElem!_cons_zero]
    exact dotProduct_comm _ _
  rw [h1, triple_product_eq_det]

private theorem dist_sq_diff (x a b : V3) :
    (a - b) ⬝ᵥ (2 • x - (a + b)) = ‖x - b‖ ^ 2 - ‖x - a‖ ^ 2 := by
  rw [Kepler.Geom.norm_sq_eq_dot (x - b), Kepler.Geom.norm_sq_eq_dot (x - a)]
  simp only [WithLp.ofLp_sub, dotProduct_sub, dotProduct_smul, dotProduct_add, dotProduct_comm]
  ring

theorem DIST_LE_HALF_PLANE (x a b : V3) :
    dist x a ≤ dist x b ↔ 0 ≤ (a - b) ⬝ᵥ (2 • x - (a + b)) := by
  rw [dist_eq_norm, dist_eq_norm, dist_sq_diff]
  constructor <;> intro h <;> nlinarith [norm_nonneg (x - a), norm_nonneg (x - b)]

theorem DIST_EQ_HALF_PLANE (x a b : V3) :
    dist x a = dist x b ↔ (a - b) ⬝ᵥ (2 • x - (a + b)) = 0 := by
  rw [dist_eq_norm, dist_eq_norm, dist_sq_diff]
  constructor <;> intro h <;> nlinarith [norm_nonneg (x - a), norm_nonneg (x - b)]

private theorem pa18_dist_lt_half_plane (x a b : V3) :
    dist x a < dist x b ↔ 0 < (a - b) ⬝ᵥ (2 • x - (a + b)) := by
  rw [dist_eq_norm, dist_eq_norm, dist_sq_diff]
  constructor <;> intro h <;> nlinarith [norm_nonneg (x - a), norm_nonneg (x - b)]

theorem FUZBZGI_0 {V : Set V3} {ul : List V3} {p1 p2 : V3} {t1 t2 : ℝ}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hv : voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3)) (hne : p1 ≠ p2)
    (hc : circumcenter (ul.toFinset : Set V3) = t1 • p1 + t2 • p2) (hts : t1 + t2 = 1)
    (hfac : ∀ f, FacetOf f (voronoiList V ul) → f = {p1} ∨ f = {p2}) :
    0 < t2 := by
  have _ := hfac
  have hbar : barV V 2 ul := hl'.1
  have hfac1 : FacetOf {p1} (voronoiList V ul) := by
    rw [hv, convexHull_pair]; exact FACET_OF_SEGMENT p1 p2 hne
  obtain ⟨vl, hbar3, htr, hom⟩ := NWVRFMF (V := V) (ul := ul) (p := p1) hp hs hl' hfac1
  have hvl4 : vl.length = 4 := hbar3.1
  have hsub : (ul.toFinset : Set V3) ⊆ (vl.toFinset : Set V3) :=
    htr ▸ SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET vl 2 (by omega)
  have hhdvmem : hdV vl ∈ (vl.toFinset : Set V3) := HD_IN_SET_OF_LIST vl (by omega)
  have helV3mem : elV vl 3 ∈ (vl.toFinset : Set V3) := by
    have h3lt : 3 < vl.length := by omega
    rw [show elV vl 3 = vl[3]'h3lt from List.getD_eq_getElem (l := vl) (0 : V3) h3lt]
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem h3lt))
  have helV3V : elV vl 3 ∈ V := BARV_SUBSET V 3 vl hbar3 helV3mem
  have helV3notin : elV vl 3 ∉ (ul.toFinset : Set V3) := fun hmem => by
    have hsub' : (vl.toFinset : Set V3) ⊆ (ul.toFinset : Set V3) := fun x hx => by
      rcases truncate_set_of_list (k := 3) (by omega) hvl4 hx with h | h
      · exact htr ▸ h
      · rw [Set.mem_singleton_iff.mp h]; exact hmem
    have h1 := MHFTTZN1 V vl 3 hp hbar3
    have h2 := MHFTTZN1 V ul 2 hp hbar
    rw [Set.Subset.antisymm hsub' hsub] at h1; omega
  have hcirc : circumcenter (vl.toFinset : Set V3) = p1 := by
    obtain ⟨a, hcell, hca, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V vl hp hs hbar3
    have hmem : omegaList V vl ∈ voronoiList V vl := by
      have h0 := OMEGA_LIST_N_IN_VORONOI_LIST V vl 3 3 hbar3 le_rfl
      rw [TRUNCATE_SIMPLEX_REFL 3 vl hvl4] at h0
      show omegaListN V vl (vl.length - 1) ∈ voronoiList V vl
      rwa [hvl4]
    have ha : omegaList V vl = a := Set.mem_singleton_iff.mp (hcell ▸ hmem)
    rw [← hca, ← ha, hom]
  have hd1 : (hdV ul - elV vl 3) ⬝ᵥ (2 • p1 - (hdV ul + elV vl 3)) = 0 :=
    (DIST_EQ_HALF_PLANE p1 (hdV ul) (elV vl 3)).mp <| by
      have hhdveq : hdV vl = hdV ul := htr ▸ (HD_TRUNCATE_SIMPLEX vl 2 (by omega)).symm
      rw [← hcirc, ← hhdveq]
      exact (HL_PROPERTIES V vl 3 hp hbar3 (hdV vl) hhdvmem).trans
        (HL_PROPERTIES V vl 3 hp hbar3 (elV vl 3) helV3mem).symm
  have hp2closed : p2 ∈ voronoiClosed V (hdV ul) :=
    VORONOI_LIST_SUBSET_VORONOI_CLOSED V ul (by rw [hbar.1]; omega)
      (hv ▸ subset_convexHull ℝ _ (by simp))
  have hd2 : 0 ≤ (hdV ul - elV vl 3) ⬝ᵥ (2 • p2 - (hdV ul + elV vl 3)) :=
    (DIST_LE_HALF_PLANE p2 (hdV ul) (elV vl 3)).mp (hp2closed (elV vl 3) helV3V)
  have hhdu : hdV ul ∈ (ul.toFinset : Set V3) := HD_IN_SET_OF_LIST ul (by rw [hbar.1]; omega)
  have hXY := XYOFCGX V (ul.toFinset : Set V3) (circumcenter (ul.toFinset : Set V3)) hp
    (BARV_SUBSET V 2 ul hbar) (BARV_AFFINE_INDEPENDENT V ul 2 hp hbar) rfl hl'.2
    (hdV ul) (elV vl 3) hhdu ⟨helV3V, helV3notin⟩
  have hposdot := (pa18_dist_lt_half_plane (circumcenter (ul.toFinset : Set V3)) (hdV ul) (elV vl 3)).mp
    (by rwa [dist_comm _ (hdV ul), dist_comm _ (elV vl 3)])
  have hvec : 2 • circumcenter (ul.toFinset : Set V3) - (hdV ul + elV vl 3)
      = t1 • (2 • p1 - (hdV ul + elV vl 3)) + t2 • (2 • p2 - (hdV ul + elV vl 3)) := by
    rw [hc]
    conv_lhs => rw [show hdV ul + elV vl 3 = (t1 + t2) • (hdV ul + elV vl 3) by rw [hts, one_smul]]
    simp only [smul_add, add_smul, smul_sub, smul_comm (2 : ℕ)]; abel
  have hvecPi : 2 • (circumcenter (ul.toFinset : Set V3)).ofLp - ((hdV ul).ofLp + (elV vl 3).ofLp)
      = t1 • (2 • p1.ofLp - ((hdV ul).ofLp + (elV vl 3).ofLp))
        + t2 • (2 • p2.ofLp - ((hdV ul).ofLp + (elV vl 3).ofLp)) := by
    simpa using congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hvec
  have hdot : (hdV ul - elV vl 3) ⬝ᵥ (2 • circumcenter (ul.toFinset : Set V3) - (hdV ul + elV vl 3))
      = t1 * ((hdV ul - elV vl 3) ⬝ᵥ (2 • p1 - (hdV ul + elV vl 3)))
        + t2 * ((hdV ul - elV vl 3) ⬝ᵥ (2 • p2 - (hdV ul + elV vl 3))) := by
    rw [hvecPi, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hdot, hd1, mul_zero, zero_add] at hposdot
  nlinarith

theorem FUZBZGI_1 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    ∃ p1 p2 : V3, ∃ t1 t2 : ℝ, voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3) ∧
      p1 ≠ p2 ∧ circumcenter (ul.toFinset : Set V3) = t1 • p1 + t2 • p2 ∧ t1 + t2 = 1 ∧
      0 < t1 ∧ 0 < t2 := by
  obtain ⟨p1, p2, hv, hne, hfac⟩ := YBZFUPO hp hs hl'
  have hspan : circumcenter (ul.toFinset : Set V3) ∈ (affineSpan ℝ (voronoiList V ul) : Set V3) :=
    (MHFTTZN3 V ul 2 hp hl'.1 ▸ Set.mem_singleton _).1
  rw [hv, affineSpan_convexHull] at hspan
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hspan
  have hcc : circumcenter (ul.toFinset : Set V3) = (1 - r) • p1 + r • p2 := by
    rw [← hr, AffineMap.lineMap_apply_module]
  have hpos2 : 0 < r := FUZBZGI_0 hp hs hl' hv hne hcc (by ring) hfac
  have hpos1 : 0 < 1 - r := FUZBZGI_0 hp hs hl' (hv.trans (congrArg _ (Set.pair_comm p1 p2)))
    hne.symm (by rw [hcc, add_comm]) (by ring) fun f hf => (hfac f hf).symm
  exact ⟨p1, p2, 1 - r, r, hv, hne, hcc, by ring, hpos1, hpos2⟩

/-! ## `chiMsb` swap, additivity, convexity, and coplanarity laws -/

theorem chi_msb_swap_01 (a b c d : V3) :
    chiMsb [a, b, c] d = -chiMsb [b, a, c] d := by
  rw [chiMsb_det, chiMsb_det]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val', coe_sub18, Pi.sub_apply]
  ring

theorem chi_msb_swap_23 (a b c d : V3) :
    chiMsb [a, b, c] d = -chiMsb [a, b, d] c := by
  rw [chiMsb_det, chiMsb_det]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val', coe_sub18, Pi.sub_apply]
  ring

theorem chi_msb_swap_12 (a b c d : V3) :
    chiMsb [a, b, c] d = -chiMsb [a, c, b] d := by
  rw [chiMsb_det, chiMsb_det]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val', coe_sub18, Pi.sub_apply]
  ring

theorem chi_msb_additive_a (a b c d : V3) (t1 t2 t3 t4 : ℝ) (ht : t1 + t2 + t3 + t4 = 1) :
    chiMsb [t1 • a + t2 • b + t3 • c + t4 • d, b, c] d = t1 * chiMsb [a, b, c] d := by
  have ht4 : t4 = 1 - t1 - t2 - t3 := by linarith
  subst ht4
  rw [chiMsb_det, chiMsb_det]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val', coe_sub18, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  ring

theorem chi_msb_additive_d (a b c d : V3) (t1 t2 t3 t4 : ℝ) (ht : t1 + t2 + t3 + t4 = 1) :
    chiMsb [a, b, c] (t1 • a + t2 • b + t3 • c + t4 • d) = t4 * chiMsb [a, b, c] d := by
  have ht4 : t4 = 1 - t1 - t2 - t3 := by linarith
  subst ht4
  rw [chiMsb_det, chiMsb_det]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val', coe_sub18, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  ring

theorem CHI_MSB_ADDITIVE (ul : List V3) (p1 p2 : V3) (t1 t2 : ℝ) (ht : t1 + t2 = 1) :
    chiMsb ul (t1 • p1 + t2 • p2) = t1 * chiMsb ul p1 + t2 * chiMsb ul p2 := by
  have key : ((t1 • p1 + t2 • p2 - ul[0]! : V3) : Fin 3 → ℝ)
      = t1 • ((p1 - ul[0]! : V3) : Fin 3 → ℝ) + t2 • ((p2 - ul[0]! : V3) : Fin 3 → ℝ) := by
    funext i
    simp only [coe_sub18, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination ((ul[0]! : Fin 3 → ℝ) i) * ht
  simp only [chiMsb]
  rw [key, dotProduct_add, dotProduct_smul, dotProduct_smul]
  ring

theorem CHI_MSB_CONVEX (ul : List V3) : Convex ℝ {p | 0 ≤ chiMsb ul p} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ chiMsb ul (a • x + b • y)
  rw [CHI_MSB_ADDITIVE ul x y a b hab]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem AFFINE_IMP_CHI_MSB_0 (ul : List V3) (p : V3) (hlen : ul.length = 3)
    (hp : p ∈ affineSpan ℝ (ul.toFinset : Set V3)) : chiMsb ul p = 0 := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ul = [a, b, c] := ⟨_, _, _, list3_eq ul hlen⟩
  have hset : ([a, b, c].toFinset : Set V3) = ({a, b, c} : Set V3) := by ext t; simp
  rw [hset] at hp
  have hdir : (p -ᵥ a : V3) ∈ vectorSpan ℝ ({a, b, c} : Set V3) := by
    have h := AffineSubspace.vsub_mem_direction hp (mem_affineSpan ℝ (Set.mem_insert a ({b, c} : Set V3)))
    rwa [direction_affineSpan] at h
  have hsub : vectorSpan ℝ ({a, b, c} : Set V3) ≤ Submodule.span ℝ ({a - b, a - c} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_left (k := ℝ) (Set.mem_insert a ({b, c} : Set V3)), Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx1 | hx1 | hx1
    · rw [hx1]; change a -ᵥ a ∈ _; rw [vsub_self]; exact Submodule.zero_mem _
    · rw [hx1]; exact Submodule.subset_span (Or.inl rfl)
    · rw [hx1]; exact Submodule.subset_span (Or.inr rfl)
  obtain ⟨r2, r3, hv2⟩ := Submodule.mem_span_pair.mp (hsub hdir)
  have hrow : ((p - a : V3) : Fin 3 → ℝ)
      = (-r2) • ((b - a : V3) : Fin 3 → ℝ) + (-r3) • ((c - a : V3) : Fin 3 → ℝ) := by
    have hv' := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hv2
    funext i
    have hi := congrFun hv' i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, coe_sub18, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, vsub_eq_sub] at hi ⊢
    linarith
  rw [chiMsb_det, hrow]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val', coe_sub18, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem pa18_coplanar_chi_zero {x1 x2 x3 x4 u v w : V3}
    (hsub : ({x1, x2, x3, x4} : Set V3) ⊆ (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) :
    crossProduct ((x2 - x1 : V3) : Fin 3 → ℝ) ((x3 - x1 : V3) : Fin 3 → ℝ) ⬝ᵥ
        ((x4 - x1 : V3) : Fin 3 → ℝ) = 0 := by
  have hspan : (affineSpan ℝ ({u, v, w} : Set V3)).direction
      ≤ Submodule.span ℝ ({v - u, w - u} : Set V3) := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert u _),
      Submodule.span_le]
    rintro _ ⟨q, rfl | rfl | rfl, rfl⟩
    · simp
    · exact Submodule.subset_span (Or.inl rfl)
    · exact Submodule.subset_span (Or.inr rfl)
  have hcoord : ∀ p ∈ ({x1, x2, x3, x4} : Set V3), ∃ α β : ℝ,
      ((p - x1 : V3) : Fin 3 → ℝ) = α • ((v - u : V3) : Fin 3 → ℝ) + β • ((w - u : V3) : Fin 3 → ℝ) :=
    fun p hp => by
      obtain ⟨α, β, h⟩ := Submodule.mem_span_pair.mp (hspan (AffineSubspace.vsub_mem_direction
        (SetLike.mem_coe.mpr (hsub hp)) (SetLike.mem_coe.mpr (hsub (Set.mem_insert x1 _)))))
      exact ⟨α, β, by simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, vsub_eq_sub] using
        (congrArg (fun z : V3 => (z : Fin 3 → ℝ)) h).symm⟩
  obtain ⟨α1, α2, hA⟩ := hcoord x2 (by simp)
  obtain ⟨β1, β2, hB⟩ := hcoord x3 (by simp)
  obtain ⟨γ1, γ2, hC⟩ := hcoord x4 (by simp)
  rw [hA, hB, hC]
  set P1 : Fin 3 → ℝ := ((v - u : V3) : Fin 3 → ℝ)
  set P2 : Fin 3 → ℝ := ((w - u : V3) : Fin 3 → ℝ)
  have hlin : crossProduct (α1 • P1 + α2 • P2) (β1 • P1 + β2 • P2)
      = (α1 * β2 - α2 * β1) • crossProduct P1 P2 := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, cross_self,
      smul_zero, zero_add, add_zero, smul_smul, ← cross_anticomm P1 P2, smul_neg, sub_smul,
      mul_comm β1 α2, mul_comm β2 α1]
    abel
  rw [hlin, smul_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (crossProduct P1 P2) P1, dotProduct_comm (crossProduct P1 P2) P2,
    dot_self_cross, dot_cross_self, smul_zero, smul_zero, add_zero, smul_zero]

private theorem pa18_chiMsb_getD (ul : List V3) (p : V3) :
    chiMsb ul p = crossProduct ((ul.getD 1 0 - ul.getD 0 0 : V3) : Fin 3 → ℝ)
      ((ul.getD 2 0 - ul.getD 0 0 : V3) : Fin 3 → ℝ) ⬝ᵥ
      ((p - ul.getD 0 0 : V3) : Fin 3 → ℝ) := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩ <;> simp [chiMsb, show (default : V3) = 0 from rfl]

theorem CHI_MSB_IMP_COPLANAR (ul : List V3) (p : V3) (h : chiMsb ul p = 0) :
    Coplanar ({ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, p} : Set V3) := by
  rw [pa18_chiMsb_getD] at h
  by_contra hnc
  exact (coplanar_cross_dot (ul.getD 0 0) (ul.getD 1 0) (ul.getD 2 0) p hnc) h

theorem CHI_MSB_COPLANAR (a b c d : V3) :
    Coplanar ({a, b, c, d} : Set V3) ↔ chiMsb [a, b, c] d = 0 :=
  ⟨fun ⟨_, _, _, hsub⟩ => by
    simp only [chiMsb, List.getElem!_cons_succ, List.getElem!_cons_zero]
    exact pa18_coplanar_chi_zero hsub,
   fun h => by by_contra hnc; exact coplanar_cross_dot a b c d hnc h⟩

theorem JDHAWAY_0 {V : Set V3} {ul : List V3} {p1 p2 : V3} {t1 t2 : ℝ}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hv : voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3)) (hne : p1 ≠ p2)
    (hc : circumcenter (ul.toFinset : Set V3) = t1 • p1 + t2 • p2) (hts : t1 + t2 = 1)
    (hpos : 0 < t1 ∧ 0 < t2) : chiMsb ul p1 ≠ 0 := by
  have _ := hs
  intro hchi
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ul = [a, b, c] := ⟨_, _, _, list3_eq ul hl'.1.1⟩
  have hcop : Coplanar (insert p1 ([a, b, c].toFinset : Set V3)) := by
    have hins : insert p1 ([a, b, c].toFinset : Set V3) =
        ({[a, b, c].getD 0 0, [a, b, c].getD 1 0, [a, b, c].getD 2 0, p1} : Set V3) := by
      ext t; simp; tauto
    exact hins ▸ CHI_MSB_IMP_COPLANAR [a, b, c] p1 hchi
  have haff := COPLANAR_INSERT p1 (MHFTTZN1 V [a, b, c] 2 hp hl'.1) hcop
  have hv2 : p1 ∈ (affineSpan ℝ (voronoiList V [a, b, c]) : Set V3) := by
    rw [hv, affineSpan_convexHull]; exact mem_affineSpan ℝ (by simp)
  have hp1c : p1 = circumcenter ([a, b, c].toFinset : Set V3) :=
    Set.mem_singleton_iff.mp (MHFTTZN3 V [a, b, c] 2 hp hl'.1 ▸ ⟨hv2, haff⟩)
  have hz2 : t2 • p1 = t2 • p2 := by
    have h1 : t1 • p1 + t2 • p1 = t1 • p1 + t2 • p2 := by
      rw [← add_smul, hts, one_smul]; exact hp1c.trans hc
    exact add_left_cancel h1
  exact hne (smul_right_injective V3 hpos.2.ne' hz2)

theorem JDHAWAY_1 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    chiMsb ul (circumcenter (ul.toFinset : Set V3)) = 0 := by
  have _ := hs
  exact AFFINE_IMP_CHI_MSB_0 ul _ hl'.1.1 (BARV_CIRCUMCENTER_EXISTS V ul 2 hp hl'.1)

theorem JDWAWAY {V : Set V3} {ul : List V3} {p1 p2 : V3} {t1 t2 : ℝ}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hv : voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3)) (hne : p1 ≠ p2)
    (hc : circumcenter (ul.toFinset : Set V3) = t1 • p1 + t2 • p2) (hts : t1 + t2 = 1)
    (hpos : 0 < t1 ∧ 0 < t2) :
    chiMsb ul p1 ≠ 0 ∧ chiMsb ul p2 ≠ 0 ∧ (chiMsb ul p1 < 0 ↔ 0 < chiMsb ul p2) := by
  have h1 := JDHAWAY_0 hp hs hl' hv hne hc hts hpos
  have h2 := JDHAWAY_0 hp hs hl' (hv.trans (congrArg _ (Set.pair_comm p1 p2)))
    hne.symm (by rw [hc, add_comm]) (by linarith) ⟨hpos.2, hpos.1⟩
  have hadd : t1 * chiMsb ul p1 + t2 * chiMsb ul p2 = 0 := by
    rw [← CHI_MSB_ADDITIVE ul p1 p2 t1 t2 hts, ← hc]; exact JDHAWAY_1 hp hs hl'
  exact ⟨h1, h2, ⟨fun hlt => by nlinarith, fun hp2 => by nlinarith⟩⟩

/-! ## `ccCell`, `ccUh`, and `affine_invert` -/

theorem CC_CELL4 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h4 : ccKe V ul = 4) :
    ccCell V ul = convexHull ℝ ((ccUh V ul).toFinset : Set V3) := by
  have _ := hp; have _ := hs; have _ := hl'
  unfold ccCell ccKe at *
  rw [h4]
  have hif : hl (ccUh V ul) < Real.sqrt 2 := by
    by_contra hc; simp only [hc, ↓reduceIte] at h4; norm_num at h4
  show mcell 4 V (ccUh V ul) = _
  rw [(MCELL_EXPLICIT 4 V _).2.2.2.2 le_rfl, mcell4]
  simp only [hif, ↓reduceIte]

theorem CC_KE_34 (V : Set V3) (ul : List V3) : ccKe V ul = 3 ∨ ccKe V ul = 4 := by
  unfold ccKe; split <;> [exact Or.inr rfl; exact Or.inl rfl]

private theorem pa18_ccUh_spec {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    barV V 3 (ccUh V ul) ∧ truncateSimplex 2 (ccUh V ul) = ul ∧
      omegaList V (ccUh V ul) = ccPe1 V ul :=
  (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'

theorem BARV3_TRUNC2 {V : Set V3} {ul : List V3} (hb : barV V 3 ul) :
    truncateSimplex 2 ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := by
  rw [list4_eq ul hb.1]
  exact ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 2 [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] _).mpr
    ⟨⟨[ul.getD 3 0], rfl⟩, by simp⟩).1

theorem CC_CELL3 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h3 : ccKe V ul = 3) :
    ccCell V ul = convexHull ℝ (((truncateSimplex 2 (ccUh V ul)).toFinset : Set V3) ∪
      {mxi V (ccUh V ul)}) := by
  have hbar := pa18_ccUh_spec hp hs hl'
  unfold ccCell ccKe at *
  rw [h3]
  have hle : Real.sqrt 2 ≤ hl (ccUh V ul) := le_of_not_gt fun hc => by
    simp only [hc, ↓reduceIte] at h3; norm_num at h3
  have hlt : hl (truncateSimplex 2 (ccUh V ul)) < Real.sqrt 2 := hbar.2.1.symm ▸ hl'.2
  show mcell 3 V (ccUh V ul) = _
  rw [(MCELL_EXPLICIT 3 V _).2.2.2.1, mcell3]
  simp only [hlt, hle, and_self, ↓reduceIte]

theorem LIST_OF_CC_UH {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) :
    ccUh V ul = [(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
      (ccUh V ul).getD 3 0] :=
  list4_eq _ (pa18_ccUh_spec hp hs hl').1.1

theorem SET_OF_LIST_CC_UH {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) :
    ((ccUh V ul).toFinset : Set V3) = {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
      (ccUh V ul).getD 2 0, (ccUh V ul).getD 3 0} := by
  rw [LIST_OF_CC_UH hs hp hl']; ext t; simp

theorem CC_CELL34 {V : Set V3} {ul : List V3} {pp : V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul)
    (hpp : pp = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) :
    ccCell V ul = convexHull ℝ ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
      (ccUh V ul).getD 2 0, pp} : Set V3) := by
  have hbar := pa18_ccUh_spec hp hs hl'
  by_cases h3 : ccKe V ul = 3
  · simp only [h3, ↓reduceIte] at hpp
    rw [CC_CELL3 hp hs hl' h3, hpp, BARV3_TRUNC2 hbar.1]
    congr 1; ext t; simp; tauto
  · have h4 : ccKe V ul = 4 := (CC_KE_34 V ul).resolve_left h3
    simp only [h3, ↓reduceIte] at hpp
    rw [CC_CELL4 hp hs hl' h4, SET_OF_LIST_CC_UH hs hp hl', hpp]

theorem U2_IN_CC_CELL {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    (ccUh V ul).getD 2 0 ∈ ccCell V ul := by
  rw [CC_CELL34 hp hs hl' rfl]
  exact subset_convexHull ℝ _ (by simp)

theorem U2_IN_AFF_GT {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    (ccUh V ul).getD 2 0 ∈ affGt {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0}
      {(ccUh V ul).getD 2 0} := by
  have _ := hp; have _ := hs; have _ := hl'
  set a := (ccUh V ul).getD 0 0
  set b := (ccUh V ul).getD 1 0
  set c := (ccUh V ul).getD 2 0
  have hfin : ({a, b} ∪ {c} : Set V3).Finite := by simp
  refine ⟨fun w => if w = c then (1 : ℝ) else 0, hfin, ?_, fun w hw => by simp [Set.mem_singleton_iff.mp hw], ?_⟩
  · rw [Finset.sum_eq_single c (fun _ _ hw => by simp [hw])
      (fun hc => absurd (hfin.mem_toFinset.mpr (Or.inr rfl)) hc)]
    simp
  · rw [Finset.sum_eq_single c (fun _ _ hw => by simp [hw])
      (fun hc => absurd (hfin.mem_toFinset.mpr (Or.inr rfl)) hc)]
    simp

theorem EL_CC_UH {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    (ccUh V ul).getD 0 0 = ul.getD 0 0 ∧ (ccUh V ul).getD 1 0 = ul.getD 1 0 ∧
      (ccUh V ul).getD 2 0 = ul.getD 2 0 := by
  have hb := pa18_ccUh_spec hp hs hl'
  have heq := (BARV3_TRUNC2 hb.1).symm.trans (hb.2.1.trans (list3_eq ul hl'.1.1))
  simpa using heq

theorem NUNRRDS_0 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    ccA0 ul ∩ ccCell V ul ≠ ∅ := by
  have hA := U2_IN_AFF_GT hp hs hl'
  have hC := U2_IN_CC_CELL hp hs hl'
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl'
  have hget : ul[0]! = ul.getD 0 0 ∧ ul[1]! = ul.getD 1 0 ∧ ul[2]! = ul.getD 2 0 := by
    have h3 := hl'.1.1
    rcases ul with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at h3 ⊢
  have hmem : (ccUh V ul).getD 2 0 ∈ ccA0 ul := by
    unfold ccA0; rw [hget.1, hget.2.1, hget.2.2, ← e0, ← e1, ← e2]; exact hA
  exact Set.ne_empty_iff_nonempty.mpr ⟨_, hmem, hC⟩

theorem AFF_GE_MONO_TRANS_pa18 {X Y S : Set V3} (h : S ⊆ X) :
    affGe (X \ S) (Y ∪ S) ⊆ affGe X Y := by
  rintro v ⟨f, hfin, hvsum, hsgn, hone⟩
  set E : Set V3 := (X \ S) ∪ (Y ∪ S)
  have hEq : E = X ∪ Y := Set.ext fun w => by
    simp only [E, Set.mem_union, Set.mem_sdiff]
    exact ⟨fun hw => hw.elim (fun h1 => Or.inl h1.1) (fun h2 => h2.elim Or.inr (fun hs => Or.inl (h hs))),
      fun hw => hw.elim (fun hx => if hs : w ∈ S then Or.inr (Or.inr hs) else Or.inl ⟨hx, hs⟩)
        (fun hy => Or.inr (Or.inl hy))⟩
  have hfinXY : (X ∪ Y).Finite := hEq ▸ hfin
  have hfs : hfin.toFinset = hfinXY.toFinset := by ext w; simp [hEq]
  exact ⟨f, hfinXY, hfs ▸ hvsum, fun w hw => hsgn w (Or.inl hw), hfs ▸ hone⟩

theorem K4_CHI_MSB_EQVL {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h4 : ccKe V ul = 4) :
    reEqvl (chiMsb ul ((ccUh V ul).getD 3 0)) (chiMsb ul (ccPe1 V ul)) := by
  have hbar := pa18_ccUh_spec hp hs hl'
  have hQ : 0 < chiMsb ul (ccPe1 V ul) :=
    (Classical.choose_spec (Classical.choose_spec (cc_pe_exists V ul)) hp hs hl').2.2
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl'
  have hhl4 : hl (ccUh V ul) < Real.sqrt 2 := by
    unfold ccKe at h4; by_contra hcon; simp only [hcon, ↓reduceIte] at h4; norm_num at h4
  have hmem := XNHPWAB2 V (ccUh V ul) 3 hp hbar.1 hhl4
  rw [SET_OF_LIST_CC_UH hs hp hl', hbar.2.2, CONVEX_HULL_4] at hmem
  obtain ⟨t1, t2, t3, t4, _, _, _, ht4, hsum, hccPe⟩ := hmem
  have key : chiMsb ul (ccPe1 V ul) = t4 * chiMsb ul ((ccUh V ul).getD 3 0) := by
    have hstep : ∀ q : V3, chiMsb ul q = chiMsb [(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0] q :=
      fun q => by rw [e0, e1, e2]; conv_lhs => rw [list3_eq ul hl'.1.1]
    rw [hstep (ccPe1 V ul), hstep _, hccPe, chi_msb_additive_d _ _ _ _ _ _ _ _ hsum]
  have ht4pos : 0 < t4 := lt_of_le_of_ne ht4 fun h0 => hQ.ne' (by rw [key, ← h0, zero_mul])
  exact ⟨t4⁻¹, inv_pos.mpr ht4pos, by rw [key]; field_simp⟩

theorem K4_CHI_MSB_POS {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h4 : ccKe V ul = 4) :
    0 < chiMsb ul ((ccUh V ul).getD 3 0) := by
  have hQ := Classical.choose_spec (Classical.choose_spec (cc_pe_exists V ul)) hp hs hl'
  obtain ⟨t, ht0, heq⟩ := K4_CHI_MSB_EQVL hp hs hl' h4
  exact heq ▸ mul_pos ht0 hQ.2.2

theorem MXI_BETWEEN {V : Set V3} {ul vl : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h3 : ccKe V ul = 3)
    (hv : ccUh V ul = vl) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      mxi V vl = (1 - t) • omegaListN V vl 2 + t • omegaListN V vl 3) ∧
      dist (vl.getD 0 0) (mxi V vl) = Real.sqrt 2 := by
  subst hv
  have hbar := pa18_ccUh_spec hp hs hl'
  have hle : Real.sqrt 2 ≤ hl (ccUh V ul) := le_of_not_gt fun hcon => by
    unfold ccKe at h3; simp only [hcon, ↓reduceIte] at h3; norm_num at h3
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl'
  have h2 : hl (truncateSimplex 2 (ccUh V ul)) < Real.sqrt 2 := by
    rw [BARV3_TRUNC2 hbar.1, e0, e1, e2, ← list3_eq ul hl'.1.1]; exact hl'.2
  obtain ⟨s, ⟨u, w, hu, hw, hsum, hpt⟩, hdist, hmxi⟩ :=
    MXI_EXPLICIT V (ccUh V ul) _ _ _ _ hs hp hbar.1 (LIST_OF_CC_UH hs hp hl') h2 hle
  refine ⟨⟨w, hw, by linarith, by rw [← hmxi, ← hpt, show u = 1 - w by linarith]⟩, ?_⟩
  rw [← hmxi, show (ccUh V ul).getD 0 0 = hdV (ccUh V ul) by cases ccUh V ul <;> simp [hdV]]
  exact hdist

theorem affine_invert {u : ℝ} {p q : V3} {s : Set V3} (hu : u ≠ 0)
    (haff : affineSpan ℝ s = s)
    (hm : (1 - u) • p + u • q ∈ s) (hp : p ∈ s) : q ∈ s := by
  have hr : (1 - u) • p + u • q ∈ (affineSpan ℝ s : Set V3) := by rw [haff]; exact hm
  have hps : p ∈ (affineSpan ℝ s : Set V3) := by rw [haff]; exact hp
  have hdir : (((1 - u) • p + u • q) -ᵥ p : V3) ∈ (affineSpan ℝ s).direction :=
    AffineSubspace.vsub_mem_direction hr hps
  have hscale : (q -ᵥ p : V3) = u⁻¹ • (((1 - u) • p + u • q) -ᵥ p) := by
    rw [vsub_eq_sub, vsub_eq_sub, smul_sub, smul_add, smul_smul, smul_smul,
      show u⁻¹ * (1 - u) = u⁻¹ - 1 by rw [mul_sub, mul_one, inv_mul_cancel₀ hu],
      sub_smul, one_smul, inv_mul_cancel₀ hu, one_smul]
    abel
  have hmem : q ∈ (affineSpan ℝ s : Set V3) := by
    have h1 := AffineSubspace.vadd_mem_of_mem_direction
      (hscale ▸ Submodule.smul_mem _ u⁻¹ hdir) hps
    rwa [vsub_vadd] at h1
  rwa [haff] at hmem

end

end Kepler.Text
