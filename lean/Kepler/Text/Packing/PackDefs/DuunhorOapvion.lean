module

public import Kepler.Text.Packing.PackDefs.PolytopeGltvhum
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Packing.PackingJGXZYGW
public import Kepler.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Rogers Disjointness (`DUUNHOR_concl`) and Circumcenter Characterization (`OAPVION1..3`)

Proves that distinct Rogers simplices intersect in a coplanar set (`DUUNHOR_concl`,
`pack_concl.hl:21-22`) and characterizes the circumcenter and circumradius of a nonempty
affinely independent set (`OAPVION1_concl`, `OAPVION2_concl`, `OAPVION3_concl`).
-/

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

private theorem affDim_le_three (s : Set V3) : affDim s ≤ 3 := by
  by_cases hs0 : s = ∅
  · rw [hs0, affDim_empty]; omega
  · rw [affDim, ite_eq_right_iff.mpr fun h => absurd h hs0]
    have h := Submodule.finrank_mono (le_top : vectorSpan ℝ s ≤ ⊤)
    rw [finrank_top, finrank_euclideanSpace_fin] at h
    exact Nat.cast_le.2 (by simpa using h)

private theorem range_union_Ico_image (f : ℕ → V3) {m : ℕ} (hm : m ≤ 4) :
    (Finset.range m).image f ∪ (Finset.Ico m 4).image f = (Finset.range 4).image f := by
  ext z; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
  exact ⟨by rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩) <;> exact ⟨j, by omega, h⟩,
    fun ⟨j, hj, h⟩ => if hjm : j < m then Or.inl ⟨j, hjm, h⟩ else Or.inr ⟨j, ⟨by omega, hj⟩, h⟩⟩

private theorem image_range_Ico_disjoint {f : ℕ → V3}
    (hinj : ∀ i < 4, ∀ j < 4, i ≠ j → f i ≠ f j) {m : ℕ} (_hm : m ≤ 4) :
    Disjoint ((Finset.range m).image f) ((Finset.Ico m 4).image f) := by
  refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx1
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hx2
  rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hj
  exact hinj i (by omega) j hj.2 (by omega) hji.symm

private theorem early_completion_mem_hull {f g : ℕ → V3} {ss : V3 → ℝ} {w : V3} {i k : ℕ}
    (hi : i < k) (hk3 : k ≤ 3) (hpre : ∀ j < k, f j = g j)
    (hss0 : ∀ x ∈ (Finset.range 4).image f, 0 ≤ ss x)
    (hss1 : ∑ x ∈ (Finset.range 4).image f, ss x = 1)
    (hssw : ∑ x ∈ (Finset.range 4).image f, ss x • x = w)
    (hsum : ∑ x ∈ (Finset.range (i + 1)).image f, ss x = 1) :
    w ∈ convexHull ℝ ↑((Finset.range k).image g) := by
  classical
  set P := (Finset.range (i + 1)).image f
  set Q := (Finset.range 4).image f
  set Y := (Finset.range k).image g
  have hPQ : P ⊆ Q := Finset.image_subset_image (Finset.range_mono (by omega))
  have hPY : P ⊆ Y := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    have hjk : j < k := by rw [Finset.mem_range] at hj; omega
    exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjk, (hpre j hjk).symm⟩
  have h0 : ∑ y ∈ Q \ P, ss y = 0 := by linarith [Finset.sum_sdiff hPQ (f := ss)]
  have hcompl : ∀ z ∈ Q, z ∉ P → ss z = 0 := fun z hz1 hz2 =>
    (Finset.sum_eq_zero_iff_of_nonneg fun y hy => hss0 y (Finset.mem_sdiff.1 hy).1).1 h0 z
      (Finset.mem_sdiff.2 ⟨hz1, hz2⟩)
  refine (p2g_mem_convexHull_finset (s := Y) (x := w)).2
    ⟨fun y => if y ∈ P then ss y else 0, ?_, ?_, ?_⟩
  · intro y _; dsimp only; split_ifs with hy
    · exact hss0 y (hPQ hy)
    · exact le_rfl
  · rw [← Finset.sum_subset hPY (fun x _ hx => by simp [hx])]
    simpa [Finset.sum_ite_mem, Finset.inter_self] using hsum
  · have h1 : ∑ x ∈ Y, (if x ∈ P then ss x else 0) • x = ∑ x ∈ P, ss x • x := by
      rw [← Finset.sum_subset hPY (fun x _ hx => by simp [hx])]
      exact Finset.sum_congr rfl fun x hx => by simp [hx]
    have h2 : ∑ x ∈ P, ss x • x = ∑ x ∈ Q, ss x • x :=
      Finset.sum_subset hPQ fun x hx1 hx2 => by rw [hcompl x hx1 hx2, zero_smul]
    rw [h1, h2, hssw]

private theorem suffix_ray_mem_voronoi {V : Set V3} {ul : List V3} (hP : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) {m : ℕ} (_hm : m ≤ 3) {ss : V3 → ℝ}
    (hss0 : ∀ x ∈ (Finset.range 4).image (omegaListN V ul), 0 ≤ ss x)
    {A : ℝ} (hA : A < 1)
    (hsum : ∑ x ∈ (Finset.Ico m 4).image (omegaListN V ul), ss x = 1 - A) :
    (1 - A)⁻¹ • ∑ x ∈ (Finset.Ico m 4).image (omegaListN V ul), ss x • x
      ∈ voronoiList V (truncateSimplex m ul) := by
  set R := (Finset.Ico m 4).image (omegaListN V ul)
  have hsubV : (R : Set V3) ⊆ voronoiList V (truncateSimplex m ul) := by
    rintro y hy; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    exact p2g_OMEGA_LIST_N_IN_VORONOI_LIST_GEN V ul 3 m j hP hs hul hj1 (by omega)
  have hRQ : R ⊆ (Finset.range 4).image (omegaListN V ul) :=
    Finset.image_subset_image fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
  refine convexHull_min hsubV (p2g_CONVEX_VORONOI_LIST V (truncateSimplex m ul)) ?_
  refine p2g_mem_convexHull_finset.2 ⟨fun y => (1 - A)⁻¹ * ss y,
    fun y hy => mul_nonneg (inv_nonneg.2 (by linarith)) (hss0 y (hRQ hy)), ?_, ?_⟩
  · rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ (by linarith)]
  · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ => (smul_smul _ _ _).symm

/-- HOL `DUUNHOR_concl` (pack_concl.hl:21-23): distinct Rogers simplices
meet in a coplanar set. -/
theorem DUUNHOR_concl : ∀ (V : Set V3) (ul vl : List V3), Packing V → saturated V →
    barV V 3 ul → barV V 3 vl → rogers V ul ≠ rogers V vl →
    Coplanar (rogers V ul ∩ rogers V vl) := by
  rintro V ul vl hP hs hul hvl hne
  have h4u : ul.length = 4 := by simp [hul.1]
  have h4v : vl.length = 4 := by simp [hvl.1]
  by_cases hdu : affDim (rogers V ul) = 3; swap
  · exact Kepler.Geom.Coplanar.subset Set.inter_subset_left
      (p2g_AFF_DIM_LE_2_IMP_COPLANAR _ (by have := affDim_le_three (rogers V ul); omega))
  by_cases hdv : affDim (rogers V vl) = 3; swap
  · exact Kepler.Geom.Coplanar.subset Set.inter_subset_right
      (p2g_AFF_DIM_LE_2_IMP_COPLANAR _ (by have := affDim_le_three (rogers V vl); omega))
  classical
  set fu := omegaListN V ul; set fv := omegaListN V vl
  -- §0 Find the smallest divergence index `k < 4`.
  have hAne : ∃ j, j < 4 ∧ ¬(fu j = fv j ∧
      voronoiList V (truncateSimplex j ul) = voronoiList V (truncateSimplex j vl)) := by
    by_contra hall; push Not at hall; apply hne
    have himg : fu '' {j : ℕ | j < 4} = fv '' {j : ℕ | j < 4} := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (hall j hj).1.symm.trans h⟩,
        fun ⟨j, hj, h⟩ => ⟨j, hj, (hall j hj).1.trans h⟩⟩
    unfold rogers; rw [h4u, h4v, himg]
  obtain ⟨k, hk4, hkA, hpre⟩ : ∃ k < 4,
      ¬(fu k = fv k ∧ voronoiList V (truncateSimplex k ul) = voronoiList V (truncateSimplex k vl)) ∧
      ∀ i < k, fu i = fv i ∧ voronoiList V (truncateSimplex i ul) = voronoiList V (truncateSimplex i vl) :=
    ⟨Nat.find hAne, (Nat.find_spec hAne).1, (Nat.find_spec hAne).2, fun i hi => by
      by_contra h; exact Nat.find_min hAne hi ⟨by have := (Nat.find_spec hAne).1; omega, h⟩⟩
  have hk3 : k ≤ 3 := by omega
  have hvk : voronoiList V (truncateSimplex k ul) ≠ voronoiList V (truncateSimplex k vl) := by
    intro hveq; refine hkA ⟨?_, hveq⟩
    rcases k with _ | m
    · rw [p2g_TRUNCATE_0_EQ_HEAD ul (by omega), p2g_TRUNCATE_0_EQ_HEAD vl (by omega),
        p2g_VORONOI_LIST_SING, p2g_VORONOI_LIST_SING] at hveq
      exact p2g_VORONOI_CLOSED_EQ_LEMMA V (hdV ul) (hdV vl) hP
        (p2g_BARV_SUBSET V 3 ul hul (p2g_HD_IN_SET_OF_LIST ul (by omega)))
        (p2g_BARV_SUBSET V 3 vl hvl (p2g_HD_IN_SET_OF_LIST vl (by omega))) hveq
    · show closestPoint (voronoiList V (truncateSimplex (m + 1) ul)) (fu m) =
        closestPoint (voronoiList V (truncateSimplex (m + 1) vl)) (fv m)
      rw [hveq, (hpre m (by omega)).1]
  -- §1 Index-image sets and injectivity.
  have hru : rogers V ul = convexHull ℝ ↑((Finset.range 4).image fu) := by
    unfold rogers; rw [h4u]; congr 1; ext x; simp [fu]
  have hrv : rogers V vl = convexHull ℝ ↑((Finset.range 4).image fv) := by
    unfold rogers; rw [h4v]; congr 1; ext x; simp [fv]
  have hinj : ∀ i < 4, ∀ j < 4, i ≠ j → fu i ≠ fu j :=
    fun i hi4 j hj4 hij => p2g_ROGERS_AFF_DIM_FULL V ul hul hdu i j hi4 hj4 hij
  have hinjv : ∀ i < 4, ∀ j < 4, i ≠ j → fv i ≠ fv j :=
    fun i hi4 j hj4 hij => p2g_ROGERS_AFF_DIM_FULL V vl hvl hdv i j hi4 hj4 hij
  -- §2 Pointwise covering of `rogers V ul ∩ rogers V vl`.
  have hcover : ∀ w ∈ rogers V ul, w ∈ rogers V vl →
      w ∈ convexHull ℝ (↑((Finset.range k).image fu) ∪
        (voronoiList V (truncateSimplex k ul) ∩ voronoiList V (truncateSimplex k vl))) := by
    intro w hwu hwv
    rw [hru] at hwu; rw [hrv] at hwv
    obtain ⟨ss, hss0, hss1, hssw⟩ := p2g_mem_convexHull_finset.1 hwu
    obtain ⟨tt, htt0, htt1, httw⟩ := p2g_mem_convexHull_finset.1 hwv
    by_cases hcov : ∃ i < k, (∑ y ∈ (Finset.range (i + 1)).image fu, ss y = 1 ∨
        ∑ y ∈ (Finset.range (i + 1)).image fv, tt y = 1)
    · obtain ⟨i, hi, hsum | hsum⟩ := hcov
      · exact convexHull_mono Set.subset_union_left
          (early_completion_mem_hull hi hk3 (fun _ _ => rfl) hss0 hss1 hssw hsum)
      · exact convexHull_mono Set.subset_union_left
          (early_completion_mem_hull hi hk3 (fun j hj => (hpre j hj).1.symm) htt0 htt1 httw hsum)
    · have hcovneg1 : ∀ i < k, ∑ y ∈ (Finset.range (i + 1)).image fu, ss y ≠ 1 :=
        fun i hi h => hcov ⟨i, hi, Or.inl h⟩
      have hcovneg2 : ∀ i < k, ∑ y ∈ (Finset.range (i + 1)).image fv, tt y ≠ 1 :=
        fun i hi h => hcov ⟨i, hi, Or.inr h⟩
      -- Prefix weights agree (strong induction + `ODIGPXU`).
      have hss_tt : ∀ i, i < k → ss (fu i) = tt (fv i) := by
        intro i; induction i using Nat.strongRecOn with
        | ind n ih =>
          intro hi
          have hn4 : n < 4 := by omega
          have hp0 : fu n = fv n := (hpre n hi).1
          set Lu := (Finset.range (n + 1)).image fu; set Ru := (Finset.Ico (n + 1) 4).image fu
          set Lv := (Finset.range (n + 1)).image fv; set Rv := (Finset.Ico (n + 1) 4).image fv
          have hdisjLu := image_range_Ico_disjoint hinj (m := n + 1) (by omega)
          have hdisjLv := image_range_Ico_disjoint hinjv (m := n + 1) (by omega)
          have hu4 := range_union_Ico_image fu (m := n + 1) (by omega)
          have hv4 := range_union_Ico_image fv (m := n + 1) (by omega)
          have hsplit : ∑ x ∈ (Finset.range 4).image fu, ss x = ∑ x ∈ Lu, ss x + ∑ x ∈ Ru, ss x := by
            rw [← hu4, Finset.sum_union hdisjLu]
          have hsplit' : ∑ x ∈ (Finset.range 4).image fv, tt x = ∑ x ∈ Lv, tt x + ∑ x ∈ Rv, tt x := by
            rw [← hv4, Finset.sum_union hdisjLv]
          have hlt1 : ∑ x ∈ Lu, ss x < 1 := by
            have hle : ∑ x ∈ Lu, ss x ≤ 1 := by
              rw [← hss1]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.image_subset_image (Finset.range_mono (by omega))) (fun x hx _ => hss0 x hx)
            exact lt_of_le_of_ne hle (hcovneg1 n hi)
          have hlt1' : ∑ x ∈ Lv, tt x < 1 := by
            have hle : ∑ x ∈ Lv, tt x ≤ 1 := by
              rw [← htt1]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.image_subset_image (Finset.range_mono (by omega))) (fun x hx _ => htt0 x hx)
            exact lt_of_le_of_ne hle (hcovneg2 n hi)
          have hpIn := suffix_ray_mem_voronoi hP hs hul (m := n + 1) (by omega) hss0 hlt1 (by linarith)
          have hqIn := suffix_ray_mem_voronoi hP hs hvl (m := n + 1) (by omega) htt0 hlt1' (by linarith)
          obtain ⟨Fu, hFuFac, hFuEq, -⟩ := p2g_OMEGA_LIST_N_IN_FACET V ul 3 n hP hs hul (by omega)
          obtain ⟨Fv, hFvFac, hFvEq, -⟩ := p2g_OMEGA_LIST_N_IN_FACET V vl 3 n hP hs hvl (by omega)
          have hPpoly : polyhedron (voronoiList V (truncateSimplex n ul)) :=
            p2g_POLYHEDRON_VORONOI_LIST V (truncateSimplex n ul) hP hs
              ((p2g_SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul n (by omega)).trans (p2g_BARV_SUBSET V 3 ul hul))
          have hp0not : fu n ∉ voronoiList V (truncateSimplex (n + 1) ul) ∪
              voronoiList V (truncateSimplex (n + 1) vl) := by
            rintro (h | h)
            · exact hinj (n + 1) (by omega) n hn4 (by omega) (p2g_OMEGA_LIST_N_EQ V ul n h)
            · rw [hp0] at h
              exact hinjv (n + 1) (by omega) n hn4 (by omega) (p2g_OMEGA_LIST_N_EQ V vl n h)
          have hLuEq : Lu = Lv := by
            ext z; simp only [Lu, Lv, Finset.mem_image, Finset.mem_range]
            exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (hpre j (by omega)).1.symm.trans h⟩,
              fun ⟨j, hj, h⟩ => ⟨j, hj, (hpre j (by omega)).1.trans h⟩⟩
          have hp0Lu : fu n ∈ Lu := Finset.mem_image.2 ⟨n, Finset.mem_range.2 (by omega), rfl⟩
          have hp0Lv : fv n ∈ Lv := Finset.mem_image.2 ⟨n, Finset.mem_range.2 (by omega), rfl⟩
          have hEquiv : ∀ x ∈ Lv, x ≠ fv n → ss x = tt x := fun x hx hx0 => by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
            have hjr := Finset.mem_range.1 hj
            have hjn : j ≠ n := fun h => hx0 (by rw [h])
            rw [← (hpre j (by omega)).1, ih j (by omega) (by omega), (hpre j (by omega)).1]
          have hEraseEq : Lu.erase (fu n) = Lv.erase (fv n) := by rw [hLuEq, hp0]
          have hDELnum : ∑ x ∈ Lu.erase (fu n), ss x = ∑ x ∈ Lv.erase (fv n), tt x := by
            rw [hEraseEq]; exact Finset.sum_congr rfl fun x hx =>
              hEquiv x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
          have hDELv' : ∑ x ∈ Lu.erase (fu n), ss x • x = ∑ x ∈ Lv.erase (fv n), tt x • x := by
            rw [hEraseEq]; exact Finset.sum_congr rfl fun x hx =>
              congrArg (· • x) (hEquiv x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1)
          have hSAe := (Finset.sum_erase_add _ (fun x => ss x) hp0Lu).symm
          have hSBe := (Finset.sum_erase_add _ (fun x => tt x) hp0Lv).symm
          have hSAw := (Finset.sum_erase_add _ (fun x => ss x • x) hp0Lu).symm
          have hSBw := (Finset.sum_erase_add _ (fun x => tt x • x) hp0Lv).symm
          have hcore : ss (fu n) • fu n + ∑ x ∈ Ru, ss x • x =
              tt (fu n) • fu n + ∑ x ∈ Rv, tt x • x := by
            have hw : ∑ x ∈ (Finset.range 4).image fu, ss x • x =
                ∑ x ∈ (Finset.range 4).image fv, tt x • x := hssw.trans httw.symm
            rw [← hu4, Finset.sum_union hdisjLu, ← hv4, Finset.sum_union hdisjLv,
              hSAw, hSBw, show tt (fv n) • fv n = tt (fu n) • fu n by rw [hp0]] at hw
            linear_combination (norm := module) hw - hDELv'
          have hst := p2g_ODIGPXU (voronoiList V (truncateSimplex n ul))
            (voronoiList V (truncateSimplex (n + 1) ul))
            (voronoiList V (truncateSimplex (n + 1) vl)) (fu n)
            ((1 - ∑ x ∈ Lu, ss x)⁻¹ • ∑ x ∈ Ru, ss x • x)
            ((1 - ∑ x ∈ Lv, tt x)⁻¹ • ∑ x ∈ Rv, tt x • x)
            (1 - ∑ x ∈ Lu, ss x) (1 - ∑ x ∈ Lv, tt x)
            hPpoly (p2g_OMEGA_LIST_N_IN_VORONOI_LIST V ul 3 n hul (by omega)) hp0not
            (hFuEq.symm ▸ hFuFac) ((hpre n hi).2.symm ▸ hFvEq.symm ▸ hFvFac)
            hpIn hqIn (by linarith) (by linarith) (by
              rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul,
                smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
              have h1 : 1 - (1 - ∑ x ∈ Lu, ss x) = ss (fu n) + ∑ x ∈ Lu.erase (fu n), ss x := by linarith
              have h2 : 1 - (1 - ∑ x ∈ Lv, tt x) = tt (fu n) + ∑ x ∈ Lv.erase (fv n), tt x := by
                rw [hSBe, hp0]; ring
              rw [h1, h2, add_smul, add_smul, hDELnum]
              linear_combination (norm := module) hcore)
          linarith [hSAe, hSBe, hDELnum]
      -- §2' Cover the suffix via normalized `p ∈ voronoiList trunc_k ul ∩ voronoiList trunc_k vl`.
      set Yu := (Finset.range k).image fu; set Ru := (Finset.Ico k 4).image fu
      set Yv := (Finset.range k).image fv; set Rv := (Finset.Ico k 4).image fv
      have hYeq : Yu = Yv := by
        ext z; simp only [Yu, Yv, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (hpre j hj).1.symm.trans h⟩,
          fun ⟨j, hj, h⟩ => ⟨j, hj, (hpre j hj).1.trans h⟩⟩
      have hptYv : ∀ x ∈ Yv, ss x = tt x := fun x hx => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        have hik := Finset.mem_range.1 hi
        rw [← (hpre i hik).1, hss_tt i hik, (hpre i hik).1]
      have hdisjU := image_range_Ico_disjoint hinj (m := k) (by omega)
      have hdisjV := image_range_Ico_disjoint hinjv (m := k) (by omega)
      have hu4b := range_union_Ico_image fu (m := k) (by omega)
      have hv4b := range_union_Ico_image fv (m := k) (by omega)
      have hvw2 : ∑ x ∈ (Finset.range 4).image fv, tt x • x = ∑ x ∈ Yv, tt x • x + ∑ x ∈ Rv, tt x • x := by
        rw [← hv4b, Finset.sum_union hdisjV]
      have hvt2 : ∑ x ∈ (Finset.range 4).image fv, tt x = ∑ x ∈ Yv, tt x + ∑ x ∈ Rv, tt x := by
        rw [← hv4b, Finset.sum_union hdisjV]
      have hust2 : ∑ x ∈ (Finset.range 4).image fu, ss x = ∑ x ∈ Yu, ss x + ∑ x ∈ Ru, ss x := by
        rw [← hu4b, Finset.sum_union hdisjU]
      have hEqGe : ∑ x ∈ Rv, tt x • x = ∑ x ∈ Ru, ss x • x := by
        have hYsum : ∑ x ∈ Yu, ss x • x = ∑ x ∈ Yv, tt x • x := by
          rw [hYeq]; exact Finset.sum_congr rfl fun x hx => congrArg (· • x) (hptYv x hx)
        have hw : ∑ x ∈ Yu, ss x • x + ∑ x ∈ Ru, ss x • x =
            ∑ x ∈ Yv, tt x • x + ∑ x ∈ Rv, tt x • x := by
          rw [← Finset.sum_union hdisjU, hu4b, ← Finset.sum_union hdisjV, hv4b]; exact hssw.trans httw.symm
        rw [hYsum] at hw; linear_combination (norm := module) hw.symm
      set A := ∑ x ∈ Yv, tt x
      have hgeRv : 0 ≤ ∑ x ∈ Rv, tt x := Finset.sum_nonneg fun x hx => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        exact htt0 _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Finset.mem_Ico.1 hi).2, rfl⟩)
      have hAne : 1 - A ≠ 0 := by
        rcases k with _ | m
        · simp [A, Yv]
        · intro h; exact hcovneg2 m (by omega) (by linarith)
      have hAlt1 : A < 1 := lt_of_le_of_ne (by linarith) (fun h => hAne (by linarith))
      set p := (1 - A)⁻¹ • ∑ x ∈ Rv, tt x • x
      have hpXv : p ∈ voronoiList V (truncateSimplex k vl) :=
        suffix_ray_mem_voronoi hP hs hvl hk3 htt0 hAlt1 (by linarith)
      have hpXu : p ∈ voronoiList V (truncateSimplex k ul) := by
        change (1 - A)⁻¹ • ∑ x ∈ Rv, tt x • x ∈ _
        rw [hEqGe]
        have hYsumS : ∑ x ∈ Yu, ss x = A := by
          rw [hYeq]; exact Finset.sum_congr rfl fun x hx => hptYv x hx
        exact suffix_ray_mem_voronoi hP hs hul hk3 hss0 hAlt1 (by linarith)
      have hpXnotY : p ∉ Yu := by
        intro hcon; obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 hcon
        have hik := Finset.mem_range.1 hi
        have hmem0 : fv i ∈ voronoiList V (truncateSimplex k vl) := by
          rw [← (hpre i hik).1, hix]; exact hpXv
        exact hinjv (i + 1) (by omega) i (by omega) (by omega)
          (p2g_OMEGA_LIST_N_EQ_GEN V vl 3 i k hP hs hvl hik hk3 hmem0)
      have hsubXX : (↑(Yu ∪ {p}) : Set V3) ⊆ ↑Yu ∪
          (voronoiList V (truncateSimplex k ul) ∩ voronoiList V (truncateSimplex k vl)) := by
        rw [Finset.coe_union, Finset.coe_singleton]
        rintro z (hz | rfl)
        · exact Or.inl hz
        · exact Or.inr ⟨hpXu, hpXv⟩
      refine convexHull_mono hsubXX ((p2g_mem_convexHull_finset (s := Yu ∪ {p}) (x := w)).2
        ⟨fun y => if y = p then 1 - A else tt y, ?_, ?_, ?_⟩)
      · intro y hy; dsimp only
        rcases Finset.mem_union.1 hy with hy | hy
        · have hyne : y ≠ p := fun h => hpXnotY (h ▸ hy)
          simp only [hyne, ↓reduceIte]
          rw [hYeq] at hy
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
          exact htt0 _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega), rfl⟩)
        · rw [Finset.mem_singleton.1 hy]; simp; linarith
      · have hdisj := (Finset.disjoint_singleton_left.2 hpXnotY).symm
        rw [Finset.sum_union hdisj, Finset.sum_singleton]
        simp only [↓reduceIte]
        have hpt : ∑ x ∈ Yu, (if x = p then 1 - A else tt x) = A := by
          rw [hYeq]; exact Finset.sum_congr rfl fun x hx => by
            have hne : x ≠ p := fun h => hpXnotY (hYeq ▸ h ▸ hx); simp [hne]
        linarith
      · have hdisj := (Finset.disjoint_singleton_left.2 hpXnotY).symm
        rw [Finset.sum_union hdisj, Finset.sum_singleton]
        dsimp only
        simp only [↓reduceIte]
        have hpt : ∑ x ∈ Yu, (if x = p then 1 - A else tt x) • x = ∑ x ∈ Yv, tt x • x := by
          rw [hYeq]; exact Finset.sum_congr rfl fun x hx => by
            have hne : x ≠ p := fun h => hpXnotY (hYeq ▸ h ▸ hx); simp [hne]
        rw [hpt, smul_smul, mul_inv_cancel₀ hAne, one_smul, ← hvw2, httw]
  -- §3 Dimension finish: `affDim (rogers ul ∩ rogers vl) ≤ 2` implies `Coplanar`.
  rcases Set.eq_empty_or_nonempty (rogers V ul ∩ rogers V vl) with hInt0 | hIntne
  · exact p2g_AFF_DIM_LE_2_IMP_COPLANAR _ (by rw [hInt0, affDim_empty]; norm_num)
  have hdimX : affDim (voronoiList V (truncateSimplex k ul) ∩
      voronoiList V (truncateSimplex k vl)) ≤ 2 - (k : ℤ) := by
    rcases Nat.eq_zero_or_pos k with hk0 | kpos
    · rw [hk0]
      have hu0 := p2g_TRUNCATE_0_EQ_HEAD ul (by omega)
      have hv0 := p2g_TRUNCATE_0_EQ_HEAD vl (by omega)
      have hduv : hdV ul ≠ hdV vl := fun h => hvk (by rw [hk0, hu0, hv0, h])
      rw [hu0, hv0, p2g_VORONOI_LIST_SING, p2g_VORONOI_LIST_SING]
      by_cases hX0 : voronoiClosed V (hdV ul) ∩ voronoiClosed V (hdV vl) = ∅
      · rw [hX0, affDim_empty]; norm_num
      · refine (affDim_mono (p2g_INTER_VORONOI_SUBSET_BISECTOR V (hdV ul) (hdV vl)
            (p2g_BARV_SUBSET V 3 ul hul (p2g_HD_IN_SET_OF_LIST ul (by omega)))
            (p2g_BARV_SUBSET V 3 vl hvl (p2g_HD_IN_SET_OF_LIST vl (by omega))))
            (Set.ne_empty_iff_nonempty.mp hX0)).trans ?_
        rw [affDim_hyperplane (smul_ne_zero two_ne_zero (sub_ne_zero.2 hduv))]; omega
    · have hbarP := p2g_TRUNCATE_SIMPLEX_BARV V (k - 1) 3 ul hul (by omega)
      have hbarPv := p2g_TRUNCATE_SIMPLEX_BARV V (k - 1) 3 vl hvl (by omega)
      have hk1 : k - 1 + 1 = k := by omega
      have hFuFace : FacetOf (voronoiList V (truncateSimplex k ul))
          (voronoiList V (truncateSimplex (k - 1) ul)) :=
        (p2g_IDBEZAL V _ (k - 1) _ hs hP hbarP (by omega)).2
          ⟨truncateSimplex k ul, rfl, hk1 ▸ p2g_TRUNCATE_SIMPLEX_BARV V k 3 ul hul (by omega),
            p2g_TRUNCATE_TRUNCATE_SIMPLEX ul (k - 1) k (by omega) (by omega)⟩
      have hFvFace : FacetOf (voronoiList V (truncateSimplex k vl))
          (voronoiList V (truncateSimplex (k - 1) ul)) := by
        rw [(hpre (k - 1) (by omega)).2]
        exact (p2g_IDBEZAL V _ (k - 1) _ hs hP hbarPv (by omega)).2
          ⟨truncateSimplex k vl, rfl, hk1 ▸ p2g_TRUNCATE_SIMPLEX_BARV V k 3 vl hvl (by omega),
            p2g_TRUNCATE_TRUNCATE_SIMPLEX vl (k - 1) k (by omega) (by omega)⟩
      have hXface : FaceOf (voronoiList V (truncateSimplex k ul) ∩
          voronoiList V (truncateSimplex k vl)) (voronoiList V (truncateSimplex k ul)) :=
        (faceOf_face hFuFace.1).2 ⟨faceOf_inter hFuFace.1 hFvFace.1, Set.inter_subset_left⟩
      have hXne : voronoiList V (truncateSimplex k ul) ∩
          voronoiList V (truncateSimplex k vl) ≠ voronoiList V (truncateSimplex k ul) := by
        intro hcon
        have hFF := faceOf_subset hFuFace.1 (hcon ▸ Set.inter_subset_right) hFvFace.1.1
        have := FACE_OF_AFF_DIM_LT (FaceOf.imp_convex hFvFace.1) hFF hvk
        linarith [hFuFace.2.2, hFvFace.2.2]
      have hPdim := p2g_AFF_DIM_VORONOI_LIST V (truncateSimplex (k - 1) ul) (k - 1) hbarP
      have := FACE_OF_AFF_DIM_LT (FaceOf.imp_convex hFuFace.1) hXface hXne
      have := hFuFace.2.2
      omega
  have hYcard' : (Nat.card (((Finset.range k).image fu : Finset V3) : Set V3) : ℤ) ≤ (k : ℤ) := by
    have h1 : Nat.card (((Finset.range k).image fu : Finset V3) : Set V3) = ((Finset.range k).image fu).card :=
      Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
    rw [h1]; exact Nat.cast_le.2 (Finset.card_image_le.trans (by simp))
  have h1 := affDim_mono (fun w (hw : w ∈ rogers V ul ∩ rogers V vl) => hcover w hw.1 hw.2) hIntne
  rw [p2g_affDim_convexHull] at h1
  have h2 := p2g_AFF_DIM_FINITE_UNION_LE
    (((Finset.range k).image fu : Finset V3) : Set V3)
    (voronoiList V (truncateSimplex k ul) ∩ voronoiList V (truncateSimplex k vl))
    (Finset.finite_toSet _)
  exact p2g_AFF_DIM_LE_2_IMP_COPLANAR _ (by linarith)

/-- HOL `CIRCUMCENTER_LEMMA` (`Rogers.hl:3816`): a nonempty affinely independent
set has a unique equidistant point in its affine span, selected by `circumcenter`/`radV`. -/
private theorem circumcenterRadVUnique_p2 (S : Set V3) (hne : S.Nonempty)
    (hind : ¬affineDependent S) :
    ∃ q : V3, circumcenter S = q ∧ q ∈ (affineSpan ℝ S : Set V3) ∧
      (∀ z ∈ S, radV S = dist q z) ∧
      (∀ q' : V3, q' ∈ (affineSpan ℝ S : Set V3) →
        (∃ c : ℝ, ∀ z ∈ S, dist q' z = c) → q' = q) := by
  have : Nonempty ↥S := hne.to_subtype
  have hai : AffineIndependent ℝ (fun x : S => (x : V3)) := not_not.mp hind
  have : Finite ↥S := (finite_vectorSpan_iff_finite ℝ hai).mp inferInstance
  have hrange : Set.range (fun x : S => (x : V3)) = S := Subtype.range_coe
  obtain ⟨cs, ⟨hcmem, hcontains⟩, hcsuniq⟩ := hai.existsUnique_dist_eq
  rw [hrange] at hcmem hcontains
  have hdist' : ∀ z ∈ S, cs.radius = dist cs.center z := fun z hz => by
    rw [dist_comm]; exact (hcontains hz).symm
  have huniq : ∀ q' c', q' ∈ (affineSpan ℝ S : Set V3) → (∀ z ∈ S, dist q' z = c') → q' = cs.center :=
    fun q' c' hqm hc => congrArg EuclideanGeometry.Sphere.center
      (hcsuniq ⟨q', c'⟩ ⟨hrange.symm ▸ hqm, by rintro _ ⟨z, rfl⟩; exact (dist_comm (z : V3) q').trans (hc z z.2)⟩)
  have hccp : circumcenter S = cs.center := by
    obtain ⟨hcpred1, c₀, hc₀⟩ := Classical.epsilon_spec
      (p := fun v : V3 => v ∈ (affineSpan ℝ S : Set V3) ∧ ∃ c : ℝ, ∀ z ∈ S, c = dist v z)
      ⟨cs.center, hcmem, cs.radius, hdist'⟩
    exact huniq _ c₀ hcpred1 fun z hz => (hc₀ z hz).symm
  have hrad : radV S = cs.radius := by
    obtain ⟨z0, hz0⟩ := hne
    have hspec : ∀ z ∈ S, radV S = dist (circumcenter S) z := Classical.epsilon_spec
      (p := fun c : ℝ => ∀ z ∈ S, c = dist (circumcenter S) z)
      ⟨cs.radius, fun z hz => hccp ▸ hdist' z hz⟩
    rw [hspec z0 hz0, hccp, dist_comm]; exact hcontains hz0
  exact ⟨cs.center, hccp, hcmem, fun z hz => hrad.trans (hdist' z hz),
    fun q' hqm' ⟨c', hc'⟩ => huniq q' c' hqm' hc'⟩

/-- HOL `OAPVION1_concl` (pack_concl.hl:35-36): the circumcenter lies on the affine hull. -/
theorem OAPVION1_concl : ∀ S : Set V3, S ≠ ∅ → ¬affineDependent S →
    circumcenter S ∈ (affineSpan ℝ S : Set V3) := fun S h1 h2 => by
  obtain ⟨q, hccp, hqm, -, -⟩ := circumcenterRadVUnique_p2 S (Set.ne_empty_iff_nonempty.mp h1) h2
  exact hccp ▸ hqm

/-- HOL `OAPVION2_concl` (pack_concl.hl:38-39): all points are at circumradius distance. -/
theorem OAPVION2_concl : ∀ S : Set V3, ¬affineDependent S →
    ∀ w ∈ S, radV S = dist (circumcenter S) w := fun S h2 w hw => by
  obtain ⟨q, hccp, -, hd, -⟩ := circumcenterRadVUnique_p2 S ⟨w, hw⟩ h2
  exact hccp ▸ hd w hw

/-- HOL `OAPVION3_concl` (pack_concl.hl:41-42): characterization of the circumcenter. -/
theorem OAPVION3_concl : ∀ S : Set V3, ¬affineDependent S →
    ∀ p : V3, p ∈ (affineSpan ℝ S : Set V3) → (∃ c : ℝ, ∀ w ∈ S, dist p w = c) →
      p = circumcenter S := fun S h2 p hspan hc => by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [AffineSubspace.span_empty] at hspan
  · obtain ⟨q, hccp, -, -, hu⟩ := circumcenterRadVUnique_p2 S hne h2
    exact (hu p hspan hc).trans hccp.symm

end Kepler.Text
