module

public import Kepler.Text.Packing.PackDefs.PolytopeGltvhum
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.Symmetry
public import Kepler.Text.Packing.MarchalCells.Measurability
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Kepler.Text.Packing.MarchalCells.RadialAnnotations
public import Mathlib.Analysis.Convex.StrictCombination

@[expose] public section

/-!
# Marchal Cells: Radial Cones and Singleton `voronoiList` of Length 3 (`marchal2.hl`, Part 2)

Port of Flyspeck `packing/marchal2.hl` (lines 609–2444):
* Packing-point intersections and 4-point convex hull radiality (`BARV_IMP_u0_IN_V`,
  `ROGERS_INTER_V_LEMMA`, `CONVEX_HULL_4`, `EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1`,
  `U0_NOT_IN_CONVEX_HULL_FROM_ROGERS`).
* Radial-cone containment inside Voronoi cells (`RCONE_GE_TRANS`,
  `RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA`,
  `RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE`).
* Convex hull splitting, affine independence of `barV`, singleton `voronoiList` for
  4-point lists, and furthest-point distance bounds (`CONVEX_HULL_BREAK_KY_LEMMA`,
  `AFF_INDEPENDENT_SET_OF_LIST_BARV`, `VORONOI_LIST_3_SINGLETON_EXPLICIT`,
  `SIMPLEX_FURTHEST_LT_2`, `DIST_BETWEEN_FURTHEST_LT`).
-/

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## marchal2.hl:609–669 `BARV_IMP_u0_IN_V`, `ROGERS_INTER_V_LEMMA`, `CONVEX_HULL_4` -/

/-- HOL `BARV_IMP_u0_IN_V` (marchal2.hl:609). -/
theorem BARV_IMP_u0_IN_V (V : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) (hul : ul = [u0, u1, u2, u3]) :
    u0 ∈ V :=
  (hb.2 ul ⟨⟨[], (List.append_nil _).symm⟩, by rw [hul]; exact Nat.succ_pos 3⟩).2.1
    (by rw [hul]; simp [setOfList])

/-- HOL `ROGERS_INTER_V_LEMMA` (marchal2.hl:626). -/
theorem ROGERS_INTER_V_LEMMA (V : Set V3) (ul : List V3) (v : V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul)
    (_hv : v ∈ V) (_hr : v ∈ rogers V ul) : v = hdV ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul _hb
  have hu0 := BARV_IMP_u0_IN_V V _ u0 u1 u2 u3 _hs _hp _hb rfl
  have hgl := (GLTVHUM_concl V u0 v ⟨_hp, _hs⟩ hu0).2
    ⟨_, _hb, _hr, (TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2⟩
  change v = u0
  exact dist_eq_zero.mp (le_antisymm (by simpa using hgl v _hv) dist_nonneg)

/-- HOL `CONVEX_HULL_4` (marchal2.hl:669). -/
theorem CONVEX_HULL_4 (a b c d : V3) :
    convexHull ℝ {a, b, c, d} =
      {z | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧
        t1 + t2 + t3 + t4 = 1 ∧ z = t1 • a + t2 • b + t3 • c + t4 • d} := by
  set S : Set V3 := {z | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧
    t1 + t2 + t3 + t4 = 1 ∧ z = t1 • a + t2 • b + t3 • c + t4 • d}
  have hvsub : ({a, b, c, d} : Set V3) ⊆ S := by
    rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, 0, le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 0, 0, 1, le_rfl, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
  have hvconv : Convex ℝ S := by
    rintro _ ⟨x1, x2, x3, x4, hx1, hx2, hx3, hx4, hxsum, rfl⟩
      _ ⟨y1, y2, y3, y4, hy1, hy2, hy3, hy4, hysum, rfl⟩ u v hu hv huv
    refine ⟨u * x1 + v * y1, u * x2 + v * y2, u * x3 + v * y3, u * x4 + v * y4,
      by positivity, by positivity, by positivity, by positivity,
      by linear_combination u * hxsum + v * hysum + huv,
      by simp only [add_smul, smul_add, smul_smul]; abel⟩
  have hconv := convex_convexHull (𝕜 := ℝ) (s := ({a, b, c, d} : Set V3))
  have ha : a ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hd : d ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  refine Set.Subset.antisymm (convexHull_min hvsub hvconv) ?_
  rintro _ ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, rfl⟩
  rcases eq_or_ne (t3 + t4) 0 with h0 | h0
  · have h3 : t3 = 0 := by linarith
    have h4 : t4 = 0 := by linarith
    simpa [h3, h4] using hconv ha hb ht1 ht2 (by linarith)
  · have hS : 0 < t3 + t4 := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    have h234 : 0 < t2 + t3 + t4 := by linarith
    have hn := hconv hc hd (div_nonneg ht3 hS.le) (div_nonneg ht4 hS.le) (by field_simp)
    have hm := hconv hb hn (div_nonneg ht2 h234.le) (div_nonneg hS.le h234.le)
      (by field_simp [h234.ne']; ring)
    have hz : t1 • a + t2 • b + t3 • c + t4 • d =
        t1 • a + (t2 + t3 + t4) • ((t2 / (t2 + t3 + t4)) • b +
          ((t3 + t4) / (t2 + t3 + t4)) • ((t3 / (t3 + t4)) • c + (t4 / (t3 + t4)) • d)) := by
      simp only [smul_add, smul_smul]; field_simp [h234.ne', hS.ne']; abel
    rw [hz]
    exact hconv ha hm ht1 h234.le (by linarith)

/-! ## marchal2.hl:681–1284 Radiality & elementary helpers -/

/-- HOL `REAL_LE_DIV_SIMPLIFY_KY_LEMMA` (marchal2.hl:681). -/
theorem REAL_LE_DIV_SIMPLIFY_KY_LEMMA (a b c : ℝ) (ha : 0 < a) (hb : b ≤ c / a) :
    a * b ≤ c := by
  linarith [(le_div_iff₀ ha).mp hb]

/-- HOL `EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1` (marchal2.hl:697). -/
theorem EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1 (a b c d : V3)
    (ha : a ∉ convexHull ℝ {b, c, d}) :
    eventuallyRadial_p12 a (convexHull ℝ {a, b, c, d}) := by
  have hc : IsClosed (convexHull ℝ ({b, c, d} : Set V3)) :=
    ((((Set.finite_singleton d).insert c).insert b).isCompact_convexHull ℝ).isClosed
  obtain ⟨f, u, hseple, hfau⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (s := ({b, c, d} : Set V3))) hc ha
  have hfb : f b < u := hseple b (subset_convexHull ℝ _ (by simp))
  have hfc : f c < u := hseple c (subset_convexHull ℝ _ (by simp))
  have hfd : f d < u := hseple d (subset_convexHull ℝ _ (by simp))
  have hw : 0 < f (a - b) := by rw [map_sub]; linarith
  have hsep : ∀ z ∈ convexHull ℝ ({a, b, c, d} : Set V3), f z ≤ f a := fun z hz => by
    rw [CONVEX_HULL_4] at hz
    obtain ⟨t1, t2, t3, t4, _, m2, m3, m4, msum, rfl⟩ := hz
    simp only [map_add, map_smul, smul_eq_mul]
    have hrew : t1 * f a + t2 * f b + t3 * f c + t4 * f d =
        f a - (t2 * (f a - f b) + t3 * (f a - f c) + t4 * (f a - f d)) := by
      linear_combination f a * msum
    linarith [mul_nonneg m2 (show 0 ≤ f a - f b by linarith),
      mul_nonneg m3 (show 0 ≤ f a - f c by linarith),
      mul_nonneg m4 (show 0 ≤ f a - f d by linarith)]
  have hnorm : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e =>
    ha (e ▸ subset_convexHull ℝ _ (by simp)))
  refine ⟨0, le_rfl, fun ε hε => ?_⟩
  have hδpos : 0 < min ε 1 / (2 * ‖a - b‖) := by positivity
  refine ⟨a + (min ε 1 / (2 * ‖a - b‖)) • (a - b), dist_nonneg, ?_, fun hin => ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos,
      show min ε 1 / (2 * ‖a - b‖) * ‖a - b‖ = min ε 1 / 2 by field_simp [hnorm.ne']]
    linarith [min_le_left ε 1]
  · have hbound := hsep _ hin
    rw [map_add, map_smul, smul_eq_mul] at hbound
    nlinarith [mul_pos hδpos hw]

/-- HOL `U0_NOT_IN_CONVEX_HULL_FROM_ROGERS` (marchal2.hl:1014). -/
theorem U0_NOT_IN_CONVEX_HULL_FROM_ROGERS (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    hdV ul ∉ convexHull ℝ {omegaListN V ul 1, omegaListN V ul 2,
      omegaListN V ul 3} := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul _hb
  have hu0V := BARV_IMP_u0_IN_V V _ u0 u1 u2 u3 _hs _hp _hb rfl
  have hu01 := p12_barV_head_tail_ne _hp _hb
  have hsub : {omegaListN V [u0, u1, u2, u3] 1, omegaListN V [u0, u1, u2, u3] 2,
      omegaListN V [u0, u1, u2, u3] 3} ⊆ voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]) := by
    rintro _ (rfl | rfl | rfl)
    · exact OMEGA_LIST_N_IN_VORONOI_LIST_GEN V _ 3 1 1 _hp _hs _hb (by omega) (by omega)
    · exact OMEGA_LIST_N_IN_VORONOI_LIST_GEN V _ 3 1 2 _hp _hs _hb (by omega) (by omega)
    · exact OMEGA_LIST_N_IN_VORONOI_LIST_GEN V _ 3 1 3 _hp _hs _hb (by omega) (by omega)
  intro hcon
  have hu0mem := convexHull_min hsub (CONVEX_VORONOI_LIST _ _) hcon
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, voronoiList, voronoiSet,
    Set.mem_sInter] at hu0mem
  have h0 : dist u0 u1 ≤ dist u0 u0 := hu0mem _ ⟨u1, by simp [setOfList], rfl⟩ u0 hu0V
  exact hu01 (dist_eq_zero.1 (le_antisymm (by simpa using h0) dist_nonneg))

/-- HOL `RADIAL_VS_RADIAL_NORM` (marchal2.hl:1151). -/
theorem RADIAL_VS_RADIAL_NORM (r : ℝ) (x : V3) (C : Set V3) :
    radial_p12 r x C ↔ radialNorm_p12 r x C :=
  ⟨fun ⟨hr0, h⟩ => ⟨hr0, fun ε hε => let ⟨u, h1, h2, h3⟩ := h ε hε; ⟨u, ⟨h1, h2⟩, h3⟩⟩,
   fun ⟨hr0, h⟩ => ⟨hr0, fun ε hε => let ⟨u, h1, h3⟩ := h ε hε; ⟨u, h1.1, h1.2, h3⟩⟩⟩

/-- HOL `EVENTUALLY_RADIAL_INTER` (marchal2.hl:1161). -/
theorem EVENTUALLY_RADIAL_INTER (x : V3) (C C' : Set V3)
    (h : eventuallyRadial_p12 x C) (_h' : eventuallyRadial_p12 x C') :
    eventuallyRadial_p12 x (C ∩ C') :=
  let ⟨r, hr0, hr⟩ := h
  ⟨r, hr0, fun ε hε => let ⟨u, h1, h2, h3⟩ := hr ε hε; ⟨u, h1, h2, fun hm => h3 hm.1⟩⟩

/-- HOL `SET_EQ_LEMMA` (marchal2.hl:1242). -/
theorem SET_EQ_LEMMA (A B : Set V3) :
    A = B ↔ ∀ x, (x ∈ A → x ∈ B) ∧ (x ∈ B → x ∈ A) :=
  ⟨fun h _ => h ▸ ⟨id, id⟩, fun h => Set.ext fun x => ⟨(h x).1, (h x).2⟩⟩

/-- HOL `SET_OF_0_TO_3` (marchal2.hl:1245). -/
theorem SET_OF_0_TO_3 : {j : ℕ | j < 4} = {0, 1, 2, 3} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- HOL `SET_OF_0_TO_2` (marchal2.hl:1260). -/
theorem SET_OF_0_TO_2 : {j : ℕ | j ≤ 2} = {0, 1, 2} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- HOL `ZERO_LT_SQRT_2` (marchal2.hl:1273). -/
theorem ZERO_LT_SQRT_2 : (1 : ℝ) < Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- HOL `RCONE_GE_TRANS` (marchal2.hl:1284). -/
theorem RCONE_GE_TRANS (a b : V3) (r : ℝ) (x : V3) (t : ℝ) (h0 : 0 ≤ t)
    (hx : a + x ∈ rconeGe a b r) : a + t • x ∈ rconeGe a b r := by
  have hx' : ‖x‖ * dist b a * r ≤ inner ℝ x (b - a) := by
    have h1 : dist (a + x) a * dist b a * r ≤ inner ℝ (a + x - a) (b - a) := by
      rw [inner_eq_dot]; exact hx
    rwa [dist_eq_norm, add_sub_cancel_left] at h1
  suffices h : dist (a + t • x) a * dist b a * r ≤ inner ℝ (a + t • x - a) (b - a) by
    exact h.trans (inner_eq_dot (a + t • x - a) (b - a)).le
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0,
    real_inner_smul_left]
  nlinarith [mul_le_mul_of_nonneg_left hx' h0]

/-! ## marchal2.hl:1302 & :1440 Radial-cone projection & reciprocity -/

/-- HOL `RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA` (marchal2.hl:1302). -/
theorem RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA (a b : V3) (r : ℝ)
    (x : V3) (V : Set V3) (hr : 0 < r) (hab : a ≠ b) (ha : a ∈ V) (hb : b ∈ V)
    (hx : x ∈ rconeGe a b r ∩ voronoiClosed V a) :
    ∃ s, s ∈ convexHull ℝ {a, b} ∧ (x - s) ⬝ᵥ (a - b) = 0 := by
  let _ := ha
  obtain ⟨hcone0, hcell⟩ := hx
  have hconeI : dist x a * dist b a * r ≤ inner ℝ (x - a) (b - a) := by
    rw [inner_eq_dot]; exact hcone0
  have hDposI : 0 < inner ℝ (b - a) (b - a) := by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)) 2
  set t : ℝ := inner ℝ (x - a) (b - a) / inner ℝ (b - a) (b - a)
  have htkeyI : inner ℝ (x - a) (b - a) = t * inner ℝ (b - a) (b - a) := by
    simp only [t]; field_simp [hDposI.ne']
  have ht0 : 0 ≤ t := div_nonneg (le_trans (by positivity) hconeI) hDposI.le
  have horthI : inner ℝ (x - (a + t • (b - a))) (b - a) = 0 := by
    rw [show x - (a + t • (b - a)) = (x - a) - t • (b - a) by abel,
      inner_sub_left, real_inner_smul_left, htkeyI, sub_self]
  by_cases htt : t ≤ 1
  · refine ⟨a + t • (b - a), ?_, ?_⟩
    · rw [p12_hull_pair]; exact ⟨1 - t, t, by linarith, ht0, by ring, by module⟩
    · exact (inner_eq_dot (x - (a + t • (b - a))) (a - b)).symm.trans (by
        rw [show a - b = -(b - a) by abel, inner_neg_right, horthI, neg_zero])
  · exfalso
    have hsmul : ∀ c : ℝ, ‖c • (b - a)‖ ^ 2 = c ^ 2 * inner ℝ (b - a) (b - a) := fun c => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq]
    have hle2 : ‖x - a‖ ^ 2 ≤ ‖x - b‖ ^ 2 := by
      have h3 := hcell b hb
      rw [dist_eq_norm, dist_eq_norm] at h3
      nlinarith [norm_nonneg (x - a), norm_nonneg (x - b)]
    have hsqA : ‖x - a‖ ^ 2 = ‖x - (a + t • (b - a))‖ ^ 2 + t ^ 2 * inner ℝ (b - a) (b - a) := by
      rw [show x - a = (x - (a + t • (b - a))) + t • (b - a) by abel, norm_add_sq_real,
        real_inner_smul_right, horthI, hsmul]; ring
    have hsqB : ‖x - b‖ ^ 2 = ‖x - (a + t • (b - a))‖ ^ 2 + (1 - t) ^ 2 * inner ℝ (b - a) (b - a) := by
      rw [show x - b = (x - (a + t • (b - a))) + (t - 1) • (b - a) by module, norm_add_sq_real,
        real_inner_smul_right, horthI, hsmul]; ring
    nlinarith [mul_pos hDposI (show (0 : ℝ) < 2 * t - 1 by linarith)]

/-- HOL `RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE` (marchal2.hl:1440). -/
theorem RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE (V : Set V3) (a b : V3) (r : ℝ)
    (x : V3) (hp : Packing V) (hs : saturated V) (ha : a ∈ V) (hb : b ∈ V)
    (hab : a ≠ b) (hr : 0 < r) (hrle : r ≤ 1)
    (hx1 : x ∈ rconeGe a b r) (hx2 : x ∈ voronoiClosed V a) :
    x ∈ rconeGe b a r := by
  let _ := hp; let _ := hs
  obtain ⟨s, hs_seg, hs_orth0⟩ := RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA
    a b r x V hr hab ha hb ⟨hx1, hx2⟩
  rw [p12_hull_pair] at hs_seg
  obtain ⟨u, t, hu, ht0, huw, hs_vec⟩ := hs_seg
  have hsI : inner ℝ (x - s) (b - a) = 0 := by
    have h0 : inner ℝ (x - s) (a - b) = 0 := (inner_eq_dot (x - s) (a - b)).trans hs_orth0
    rw [show b - a = -(a - b) by abel, inner_neg_right, h0, neg_zero]
  have hconeI : dist x a * dist b a * r ≤ inner ℝ (x - a) (b - a) := by
    rw [inner_eq_dot]; exact hx1
  have hDposI : 0 < inner ℝ (b - a) (b - a) := by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)) 2
  have hsmul : ∀ c : ℝ, ‖c • (b - a)‖ ^ 2 = c ^ 2 * inner ℝ (b - a) (b - a) := fun c => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq]
  have hsa : s - a = t • (b - a) := by rw [← hs_vec, show u = 1 - t by linarith]; module
  have hsb : s - b = -(u • (b - a)) := by rw [← hs_vec, show u = 1 - t by linarith]; module
  have hF1I : inner ℝ (x - a) (b - a) = t * inner ℝ (b - a) (b - a) := by
    rw [show x - a = (x - s) + (s - a) by abel, inner_add_left, hsI, hsa,
      real_inner_smul_left, zero_add]
  have hpytA : ‖x - a‖ ^ 2 = ‖x - s‖ ^ 2 + t ^ 2 * inner ℝ (b - a) (b - a) := by
    rw [show x - a = (x - s) + t • (b - a) by rw [← hsa]; abel, norm_add_sq_real,
      real_inner_smul_right, hsI, hsmul]; ring
  have hpytB : ‖x - b‖ ^ 2 = ‖x - s‖ ^ 2 + u ^ 2 * inner ℝ (b - a) (b - a) := by
    rw [show x - b = (x - s) + -(u • (b - a)) by rw [← hsb]; abel, norm_add_sq_real,
      inner_neg_right, real_inner_smul_right, hsI, norm_neg, hsmul]; ring
  have htu : t ≤ u := by
    have h3 := hx2 b hb
    rw [dist_eq_norm, dist_eq_norm] at h3
    have h6 : ‖x - a‖ ^ 2 ≤ ‖x - b‖ ^ 2 := by nlinarith [norm_nonneg (x - a), norm_nonneg (x - b)]
    rw [hpytA, hpytB] at h6
    by_contra hcon
    have hlt : 0 < (t - u) * inner ℝ (b - a) (b - a) := mul_pos (by linarith) hDposI
    have hsq : t ^ 2 - u ^ 2 = t - u := by linear_combination (t - u) * huw
    nlinarith
  suffices h : dist x b * dist a b * r ≤ inner ℝ (x - b) (a - b) by
    exact h.trans (inner_eq_dot (x - b) (a - b)).le
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · have hxa : x = a := dist_eq_zero.mp (by
      by_contra hc
      have hpos : 0 < dist x a * dist b a * r :=
        mul_pos (mul_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hc)) (dist_pos.mpr hab.symm)) hr
      linarith [hF1I])
    rw [hxa, dist_eq_norm, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖a - b‖]
  · have hsq2 : (t * ‖x - b‖) ^ 2 ≤ (u * ‖x - a‖) ^ 2 := by
      rw [mul_pow, mul_pow, hpytB, hpytA]
      nlinarith [sq_nonneg ‖x - s‖, mul_nonneg (sub_nonneg.mpr htu) (add_nonneg hu ht0)]
    have hkey2 : t * ‖x - b‖ ≤ u * ‖x - a‖ :=
      le_of_sq_le_sq hsq2 (mul_nonneg hu (norm_nonneg _))
    have h8I : ‖x - a‖ * ‖b - a‖ * r ≤ t * inner ℝ (b - a) (b - a) := by
      rw [dist_eq_norm, dist_eq_norm] at hconeI; linarith
    have hstep3 : t * ‖x - b‖ * (‖b - a‖ * r) ≤ u * (t * inner ℝ (b - a) (b - a)) :=
      (mul_le_mul_of_nonneg_right hkey2 (mul_nonneg (norm_nonneg _) hr.le)).trans
        (by linear_combination mul_le_mul_of_nonneg_left h8I hu)
    have hgoalI : ‖x - b‖ * (‖b - a‖ * r) ≤ u * inner ℝ (b - a) (b - a) := by nlinarith
    have h1 : inner ℝ (x - b) (a - b) = u * inner ℝ (b - a) (b - a) := by
      rw [show x - b = (x - s) + -(u • (b - a)) by rw [← hsb]; abel,
        show a - b = -(b - a) by abel, inner_add_left, inner_neg_right, hsI,
        inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left]; ring
    rw [h1, dist_eq_norm, dist_eq_norm, norm_sub_rev a b, mul_assoc]
    exact hgoalI

/-! ## marchal2.hl:1693–2424 Hull splitting, affine independence, singleton Voronoi, furthest points -/

/-- HOL `OMEGA_LIST_1_EXPLICIT_NEW` (marchal2.hl:1693). -/
theorem OMEGA_LIST_1_EXPLICIT_NEW (a b c d : V3) (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul)
    (hul : ul = [a, b, c, d]) (hh : hl [a, b] < Real.sqrt 2) :
    omegaListN V ul 1 = circumcenter {a, b} := by
  subst hul
  have hb1 : barV V 1 [a, b] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_1 a b c d).2.2 ▸ TRUNCATE_SIMPLEX_BARV V 1 3 _ hb (by omega)
  rw [OMEGA_LIST_TRUNCATE_1, XNHPWAB1 V [a, b] 1 _hp hb1 hh]
  exact congrArg circumcenter (by ext x; simp [setOfList])

/-- HOL `IN_SET_IMP_IN_CONVEX_HULL_SET` (marchal2.hl:1724). -/
theorem IN_SET_IMP_IN_CONVEX_HULL_SET (a : V3) (S : Set V3) (ha : a ∈ S) :
    a ∈ convexHull ℝ S := subset_convexHull ℝ S ha

/-- HOL `CONVEX_HULL_BREAK_KY_LEMMA` (marchal2.hl:1737). -/
theorem CONVEX_HULL_BREAK_KY_LEMMA (a b c d x : V3) (hx : x ∈ segment ℝ a b) :
    convexHull ℝ {a, b, c, d} =
      convexHull ℝ {a, x, c, d} ∪ convexHull ℝ {x, b, c, d} := by
  obtain ⟨q, k, hq, hk, hqk, hxL⟩ := hx
  have hseg : x ∈ convexHull ℝ ({a, b} : Set V3) := by
    rw [p12_hull_pair]; exact ⟨q, k, hq, hk, hqk, hxL⟩
  have hxh : x ∈ convexHull ℝ ({a, b, c, d} : Set V3) :=
    convexHull_mono (by intro y hy; simp at hy ⊢; tauto) hseg
  have hmono1 : convexHull ℝ {a, x, c, d} ⊆ convexHull ℝ {a, b, c, d} :=
    convexHull_min (by rintro _ (rfl | rfl | rfl | rfl) <;> [exact subset_convexHull ℝ _ (by simp);
      exact hxh; exact subset_convexHull ℝ _ (by simp); exact subset_convexHull ℝ _ (by simp)])
      (convex_convexHull ℝ _)
  have hmono2 : convexHull ℝ {x, b, c, d} ⊆ convexHull ℝ {a, b, c, d} :=
    convexHull_min (by rintro _ (rfl | rfl | rfl | rfl) <;> [exact hxh;
      exact subset_convexHull ℝ _ (by simp); exact subset_convexHull ℝ _ (by simp);
      exact subset_convexHull ℝ _ (by simp)]) (convex_convexHull ℝ _)
  refine Set.Subset.antisymm ?_ (Set.union_subset hmono1 hmono2)
  intro z hz
  rw [CONVEX_HULL_4] at hz
  obtain ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, rfl⟩ := hz
  rcases eq_or_lt_of_le hk with rfl | hkpos
  · have hxa : x = a := by rw [← hxL, show q = 1 by linarith]; simp
    exact Or.inr (by rw [CONVEX_HULL_4]; exact ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, by rw [hxa]⟩)
  rcases eq_or_lt_of_le hq with rfl | hqpos
  · have hxb : x = b := by rw [← hxL, show k = 1 by linarith]; simp
    exact Or.inl (by rw [CONVEX_HULL_4]; exact ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, by rw [hxb]⟩)
  rcases le_or_gt t2 ((t1 + t2) * k) with hle | hgt
  · refine Or.inl ?_
    rw [CONVEX_HULL_4]
    refine ⟨t1 + t2 - t2 / k, t2 / k, t3, t4,
      sub_nonneg.mpr ((div_le_iff₀ hkpos).mpr hle), div_nonneg ht2 hkpos.le, ht3, ht4, by linarith, ?_⟩
    rw [← hxL, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
      div_mul_cancel₀ _ hkpos.ne']
    have : t1 + t2 - t2 / k + t2 / k * q = t1 := by
      have := mul_add (t2 / k) q k; rw [hqk, mul_one, div_mul_cancel₀ _ hkpos.ne'] at this; linarith
    rw [this]
  · refine Or.inr ?_
    rw [CONVEX_HULL_4]
    refine ⟨t1 / q, t1 + t2 - t1 / q, t3, t4,
      div_nonneg ht1 hqpos.le, ?_, ht3, ht4, by linarith, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ hqpos]; nlinarith
    · rw [← hxL, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hqpos.ne',
        add_assoc (t1 • a) ((t1 / q * k) • b), ← add_smul]
      have : t1 / q * k + (t1 + t2 - t1 / q) = t2 := by
        have := mul_add (t1 / q) q k; rw [hqk, mul_one, div_mul_cancel₀ _ hqpos.ne'] at this; linarith
      rw [this]

/-- HOL `CONVEX_HULL_4_SUBSET_AFF_GE_2_2` (marchal2.hl:2002). -/
theorem CONVEX_HULL_4_SUBSET_AFF_GE_2_2 (a b c d : V3) :
    convexHull ℝ {a, b, c, d} ⊆ affGe {a, b} {c, d} := by
  have hfin : (({a, b} : Set V3) ∪ {c, d}).Finite := by simp
  refine convexHull_min ?_ (p12_convex_affGe hfin)
  rintro _ (rfl | rfl | rfl | rfl)
  · exact p12_mem_affGe_vertex hfin (by simp)
  · exact p12_mem_affGe_vertex hfin (by simp)
  · exact p12_mem_affGe_vertex_t hfin (by simp)
  · exact p12_mem_affGe_vertex_t hfin (by simp)

/-- HOL `AFF_INDEPENDENT_SET_OF_LIST_BARV` (marchal2.hl:2117). -/
theorem AFF_INDEPENDENT_SET_OF_LIST_BARV (V : Set V3) (ul : List V3)
    (_hp : Packing V) (_hs : saturated V) (_hb : barV V 3 ul) :
    ¬affineDependent (setOfList ul) := by
  have hE : setOfList ul = (ul.toFinset : Set V3) := by ext x; simp [setOfList]
  have hcard : Nat.card (setOfList ul) ≤ 4 := by
    rw [hE, Nat.card_coe_set_eq, ncard_coe_finset]
    exact (List.toFinset_card_le ul).trans _hb.1.le
  have hdim := MHFTTZN1 V ul 3 _hp _hb
  exact p6_affdep_of_dim (setOfList ul) (p12_setOfList_finite ul) (by omega)

private theorem p12_affDim_eq_zero (S : Set V3) (h : affDim S = 0) :
    ∃ a : V3, S = {a} := by
  have hne : S ≠ ∅ := fun he => by rw [he, affDim_empty] at h; omega
  obtain ⟨a, ha⟩ := Set.ne_empty_iff_nonempty.mp hne
  have hbot : vectorSpan ℝ S = ⊥ := Submodule.finrank_eq_zero.mp (by rw [affDim, ite_eq_right hne] at h; omega)
  refine ⟨a, Set.ext fun b => ⟨fun hb => ?_, fun hb => hb ▸ ha⟩⟩
  have hdir : b - a ∈ (⊥ : Submodule ℝ V3) :=
    hbot ▸ (vectorSpan_def ℝ S ▸ Submodule.subset_span (Set.mem_vsub.2 ⟨b, hb, a, ha, rfl⟩))
  exact sub_eq_zero.mp (Submodule.mem_bot ℝ |>.mp hdir)

/-- HOL `VORONOI_LIST_3_SINGLETON_EXPLICIT` (marchal2.hl:2231). -/
theorem VORONOI_LIST_3_SINGLETON_EXPLICIT (V : Set V3) (ul : List V3)
    (_hp : Packing V) (_hs : saturated V) (_hb : barV V 3 ul) :
    ∃ a, voronoiList V ul = {a} ∧ a = circumcenter (setOfList ul) ∧
      hl ul = dist (hdV ul) a := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul _hb
  have hvn := _hb.2 [u0, u1, u2, u3] ⟨⟨[], (List.append_nil _).symm⟩, by simp⟩
  have hdim0 : affDim (voronoiList V [u0, u1, u2, u3]) = 0 := by have := hvn.2.2; simp at this; omega
  obtain ⟨a, ha⟩ := p12_affDim_eq_zero _ hdim0
  have hamem : a ∈ voronoiList V [u0, u1, u2, u3] := ha ▸ rfl
  have hcell : ∀ u ∈ setOfList [u0, u1, u2, u3], ∀ w ∈ V, dist a u ≤ dist a w := fun u hu w hw =>
    Set.mem_sInter.1 hamem _ ⟨u, hu, rfl⟩ w hw
  have hu0 : u0 ∈ setOfList [u0, u1, u2, u3] := by simp [setOfList]
  have hcell' : ∀ u ∈ setOfList [u0, u1, u2, u3], dist a u = dist a u0 := fun u hu =>
    le_antisymm (hcell u hu u0 (hvn.2.1 hu0)) (hcell u0 hu0 u (hvn.2.1 hu))
  have hdep := AFF_INDEPENDENT_SET_OF_LIST_BARV V [u0, u1, u2, u3] _hp _hs _hb
  have hne : setOfList [u0, u1, u2, u3] ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨u0, hu0⟩
  have hdir : vectorSpan ℝ (setOfList [u0, u1, u2, u3]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      have hdim3 := MHFTTZN1 V [u0, u1, u2, u3] 3 _hp _hb
      rw [affDim, ite_eq_right hne] at hdim3
      rw [finrank_euclideanSpace_fin]; omega)
  have hspanmem : a ∈ (affineSpan ℝ (setOfList [u0, u1, u2, u3]) : Set V3) := by
    have hdir2 : a - u0 ∈ (affineSpan ℝ (setOfList [u0, u1, u2, u3])).direction := by
      rw [direction_affineSpan, hdir]; trivial
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hdir2 (subset_affineSpan ℝ _ hu0)
  have hac := OAPVION3 (setOfList [u0, u1, u2, u3]) hdep a hspanmem ⟨dist a u0, hcell'⟩
  refine ⟨a, ha, hac, ?_⟩
  have hO2 := OAPVION2 (setOfList [u0, u1, u2, u3]) hdep u0 hu0
  change radV (setOfList [u0, u1, u2, u3]) = dist u0 a
  rw [hO2, ← hac, dist_comm]

/-- HOL `SIMPLEX_FURTHEST_LT_2` (marchal2.hl:2393). -/
theorem SIMPLEX_FURTHEST_LT_2 (a : V3) (s : Set V3) (hs : s.Finite)
    (hx : x ∈ convexHull ℝ s) (hxs : x ∉ s) :
    ∃ y, y ∈ s ∧ ‖x - a‖ < ‖y - a‖ := by
  classical
  let T := hs.toFinset
  have hxT : x ∈ convexHull ℝ (T : Set V3) := by simpa [T, hs.coe_toFinset] using hx
  rw [Finset.convexHull_eq] at hxT
  obtain ⟨w, hw0, hw1, hcm⟩ := hxT
  have hxsum : (∑ y ∈ T, w y • y) = x := (Finset.centerMass_eq_of_sum_1 T id hw1).symm.trans hcm
  obtain ⟨q, hqT, hqw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw1]; norm_num : (∑ y ∈ T, w y) ≠ 0)
  have h2pts : ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0 := by
    by_contra hc
    have hzall : ∀ y ∈ T, y ≠ q → w y = 0 := fun y hyT hyq => by
      by_contra hwy; exact hc ⟨y, hyT, q, hqT, hyq, hwy, hqw⟩
    have hwq1 : w q = 1 := by
      rw [← hw1, Finset.sum_eq_single q (fun y hyT hyq => hzall y hyT hyq) (fun h => absurd hqT h)]
    have hxeq : x = q := by
      rw [← hxsum, Finset.sum_eq_single q (fun y hyT hyq => by rw [hzall y hyT hyq, zero_smul])
        (fun h => absurd hqT h), hwq1, one_smul]
    exact hxs (hxeq ▸ hs.mem_toFinset.mp hqT)
  obtain ⟨i, hiT, j, hjT, hij, hwi, hwj⟩ := h2pts
  have hIm : (T.image fun y => dist y a).Nonempty := Finset.image_nonempty.2 ⟨i, hiT⟩
  let r : ℝ := (T.image fun y => dist y a).max' hIm
  obtain ⟨ystar, hyt, hrdist⟩ := Finset.mem_image.mp (Finset.max'_mem _ hIm)
  have hzlt : (∑ y ∈ T, w y • (y - a)) = x - a := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hxsum, hw1, one_smul]
  have hmain := norm_sum_lt_of_strictConvexSpace (t := T) (w := w) (r := r) (z := fun y => y - a)
    hw0 hw1 hiT hjT (fun h => hij (sub_left_inj.mp h)) hwi hwj
    (fun y hy => dist_eq_norm y a ▸ Finset.le_max' (T.image fun z => dist z a) (dist y a)
      (Finset.mem_image_of_mem (fun z => dist z a) hy))
  have hlt : ‖x - a‖ < ‖ystar - a‖ := by simpa [r, hzlt, ← hrdist, dist_eq_norm] using hmain
  exact ⟨ystar, hs.mem_toFinset.mp hyt, hlt⟩

/-- HOL `DIST_BETWEEN_FURTHEST_LT` (marchal2.hl:2424). -/
theorem DIST_BETWEEN_FURTHEST_LT (x a b s : V3) (hs : s ∈ segment ℝ a b)
    (hsa : s ≠ a) (hsb : s ≠ b) (hab : a ≠ b)
    (hd : dist x b ≤ dist x a) : dist x s < dist x a := by
  obtain ⟨u, t, hu, ht0, hut, hse⟩ := hs
  have hu' : u = 1 - t := by linarith
  subst hu'
  have htpos : 0 < t := lt_of_le_of_ne ht0 fun h => hsa (by rw [← hse, ← h]; simp)
  have hupos : 0 < 1 - t := lt_of_le_of_ne hu fun h => hsb (by rw [← hse, show t = 1 by linarith]; simp)
  have hids : x - s = (1 - t) • (x - a) + t • (x - b) := by rw [← hse]; module
  have hsq : ‖x - s‖ ^ 2 = (1 - t) * ‖x - a‖ ^ 2 + t * ‖x - b‖ ^ 2 - t * (1 - t) * ‖b - a‖ ^ 2 := by
    have hnorm : ∀ w : V3, ‖w‖ ^ 2 = inner ℝ w w := fun w => (real_inner_self_eq_norm_sq w).symm
    rw [hids, show b - a = (x - a) - (x - b) by abel]
    simp only [hnorm, inner_sub_right, inner_sub_left, inner_add_left, inner_add_right,
      real_inner_smul_right, real_inner_comm]
    ring
  have hdb : ‖x - b‖ ^ 2 ≤ ‖x - a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hd) 2
  have hpos : 0 < t * (1 - t) * ‖b - a‖ ^ 2 :=
    mul_pos (mul_pos htpos hupos) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)) 2)
  have hlt2 : ‖x - s‖ ^ 2 < ‖x - a‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hdb ht0]
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (x - s), norm_nonneg (x - a)]

end Kepler.Text
end
