module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Packing.PackingJGXZYGW
public import Kepler.Statement

@[expose] public section

/-!
# Voronoi Cell Bisectors, Halfspaces, and Face Chains

Self-contained Voronoi/bisector/halfspace lemmas (`initialSublist`, `truncateSimplex`,
`bisLe`, `voronoiClosed`, `voronoiList`, `omegaListN`, `HALFSPACE_EQ`, `IDBEZAL`,
`POLYHEDRON_VORONOI_LIST`) supporting `GLTVHUM_concl` and `DUUNHOR_concl`.
-/

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

private def bis (u v : V3) : Set V3 := {x | dist x u = dist x v}

/-! ### §0 `initialSublist` / `truncateSimplex` kit -/

private theorem p2g_INITIAL_SUBLIST_UNIQUE {xl yl zl : List V3} {n : ℕ}
    (h1 : initialSublist xl zl) (h2 : initialSublist yl zl)
    (hl1 : xl.length = n) (hl2 : yl.length = n) : xl = yl := by
  obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
  rcases List.append_eq_append_iff.1 (ht1.symm.trans ht2) with ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩ <;>
    simp_all

private theorem p2g_INITIAL_SUBLIST_TRANS {xl yl zl : List V3}
    (h1 : initialSublist xl yl) (h2 : initialSublist yl zl) : initialSublist xl zl := by
  obtain ⟨t1, rfl⟩ := h1; obtain ⟨t2, rfl⟩ := h2
  exact ⟨t1 ++ t2, by rw [List.append_assoc]⟩

/-- pack3.hl:1051 `INITIAL_SUBLIST_REFL`. -/
theorem p2g_INITIAL_SUBLIST_REFL (ul : List V3) : initialSublist ul ul := ⟨[], by simp⟩

private theorem p2g_INITIAL_SUBLIST_LENGTH_LE {xl zl : List V3}
    (h : initialSublist xl zl) : xl.length ≤ zl.length := by
  obtain ⟨yl, rfl⟩ := h; simp

private theorem p2g_INITIAL_SUBLIST_HD (ul : List V3) (h : 1 ≤ ul.length) :
    initialSublist [hdV ul] ul := by
  cases ul with
  | nil => simp at h
  | cons a t => exact ⟨t, rfl⟩

/-- pack3.hl:1303 `SET_OF_LIST_INITIAL_SUBLIST_SUBSET`. -/
theorem p2g_SET_OF_LIST_INITIAL_SUBLIST_SUBSET {vl ul : List V3}
    (h : initialSublist vl ul) : (vl.toFinset : Set V3) ⊆ (ul.toFinset : Set V3) := by
  obtain ⟨t, rfl⟩ := h
  intro x hx
  simp only [Finset.mem_coe, List.mem_toFinset] at hx ⊢
  exact List.mem_append_left t hx

private theorem p2g_trunc_init_len (k : ℕ) (zl : List V3) (h : k + 1 ≤ zl.length) :
    initialSublist (truncateSimplex k zl) zl ∧ (truncateSimplex k zl).length = k + 1 := by
  have heps := @Classical.epsilon_spec _
    (fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl zl)
    ⟨zl.take (k + 1), List.length_take_of_le h,
      ⟨zl.drop (k + 1), (List.take_append_drop (k + 1) zl).symm⟩⟩
  exact ⟨heps.2, heps.1⟩

/-- pack3.hl:1760 `TRUNCATE_SIMPLEX_INITIAL_SUBLIST`. -/
theorem p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST (k : ℕ) (xl zl : List V3) :
    (truncateSimplex k zl = xl ∧ k + 1 ≤ zl.length) ↔
      initialSublist xl zl ∧ xl.length = k + 1 := by
  constructor
  · rintro ⟨rfl, hle⟩; exact p2g_trunc_init_len k zl hle
  · rintro ⟨hinit, hlen⟩
    have hle : k + 1 ≤ zl.length := hlen ▸ p2g_INITIAL_SUBLIST_LENGTH_LE hinit
    have hw := p2g_trunc_init_len k zl hle
    exact ⟨p2g_INITIAL_SUBLIST_UNIQUE hw.1 hinit hw.2 hlen, hle⟩

/-- pack3.hl:1777 `TRUNCATE_SIMPLEX_BARV`. -/
theorem p2g_TRUNCATE_SIMPLEX_BARV (V : Set V3) (r k : ℕ) (zl : List V3)
    (hbar : barV V k zl) (hr : r ≤ k) : barV V r (truncateSimplex r zl) := by
  have h1 := p2g_trunc_init_len r zl (by have := hbar.1; omega)
  exact ⟨h1.2, fun wl hwl => hbar.2 wl ⟨p2g_INITIAL_SUBLIST_TRANS hwl.1 h1.1, hwl.2⟩⟩

/-- pack3.hl:1792 `TRUNCATE_SIMPLEX_REFL`. -/
theorem p2g_TRUNCATE_SIMPLEX_REFL (k : ℕ) (ul : List V3) (h : ul.length = k + 1) :
    truncateSimplex k ul = ul :=
  ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul ul).2 ⟨p2g_INITIAL_SUBLIST_REFL ul, h⟩).1

/-- pack3.hl:1799 `TRUNCATE_0_EQ_HEAD`. -/
theorem p2g_TRUNCATE_0_EQ_HEAD (ul : List V3) (h : 1 ≤ ul.length) :
    truncateSimplex 0 ul = [hdV ul] :=
  ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST 0 [hdV ul] ul).2 ⟨p2g_INITIAL_SUBLIST_HD ul h, rfl⟩).1

/-- HOL `TRUNCATE_TRUNCATE_SIMPLEX` (`pack3.hl:1831`). -/
theorem p2g_TRUNCATE_TRUNCATE_SIMPLEX (ul : List V3) (i j : ℕ) (hij : i ≤ j)
    (h : j + 1 ≤ ul.length) :
    truncateSimplex i (truncateSimplex j ul) = truncateSimplex i ul := by
  have hB := p2g_trunc_init_len j ul h
  have hA := p2g_trunc_init_len i (truncateSimplex j ul) (by omega)
  have hC := p2g_trunc_init_len i ul (by omega)
  exact p2g_INITIAL_SUBLIST_UNIQUE (p2g_INITIAL_SUBLIST_TRANS hA.1 hB.1) hC.1 hA.2 hC.2

private theorem p2g_HD_TRUNCATE_SIMPLEX (ul : List V3) (j : ℕ) (h : j + 1 ≤ ul.length) :
    hdV (truncateSimplex j ul) = hdV ul := by
  have ⟨⟨yl, hyl⟩, hlen⟩ := p2g_trunc_init_len j ul h
  cases ul with
  | nil => simp at h
  | cons a t =>
    cases hs : truncateSimplex j (a :: t) with
    | nil => simp [hs] at hlen
    | cons b s => rw [hs] at hyl; exact (List.cons.inj hyl).1.symm

/-- pack3.hl:1686 `BARV_SUBSET`. -/
theorem p2g_BARV_SUBSET (V : Set V3) (k : ℕ) (ul : List V3) (hbar : barV V k ul) :
    (ul.toFinset : Set V3) ⊆ V :=
  (hbar.2 ul ⟨p2g_INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩).2.1

private theorem p2g_BARV_CONS (V : Set V3) (k : ℕ) (ul : List V3) (hbar : barV V k ul) :
    ∃ hd : V3, ∃ tl : List V3, ul = hd :: tl ∧ hd = hdV ul := by
  cases ul with
  | nil => exact absurd hbar.1 (by simp)
  | cons a t => exact ⟨a, t, rfl, rfl⟩

/-- pack3.hl:1740 `BARV_IMP_K_LE_3`. -/
theorem p2g_BARV_IMP_K_LE_3 (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : k ≤ 3 := by
  have := (hbar.2 ul ⟨p2g_INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩).1
  have := hbar.1; omega

/-! ### §1 Bisector kit -/

private theorem p2g_dist_sq_sub (u v x : V3) :
    dist x v ^ 2 - dist x u ^ 2 = v ⬝ᵥ v - u ⬝ᵥ u - 2 * ((v - u) ⬝ᵥ x) := by
  have key : ∀ w : V3, dist x w ^ 2 = ‖x‖ ^ 2 - 2 * (w ⬝ᵥ x) + w ⬝ᵥ w := fun w => by
    rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_comm x w, inner_eq_dot,
      ← real_inner_self_eq_norm_sq w, inner_eq_dot]
  rw [key v, key u, ← inner_eq_dot (v - u) x, inner_sub_left, inner_eq_dot, inner_eq_dot]; ring

/-- Dot-product characterization of the bisector `{y | dist y u = dist y v}`. -/
theorem p2g_bis_mem_eq (u v x : V3) :
    x ∈ ({y : V3 | dist y u = dist y v} : Set V3) ↔ 2 * ((v - u) ⬝ᵥ x) = v ⬝ᵥ v - u ⬝ᵥ u := by
  change dist x u = dist x v ↔ _
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
  have := p2g_dist_sq_sub u v x; constructor <;> intro h <;> linarith

private theorem p2g_bis_mem_le (u v x : V3) :
    x ∈ bisLe u v ↔ 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u := by
  change dist x u ≤ dist x v ↔ _
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  have := p2g_dist_sq_sub u v x; constructor <;> intro h <;> linarith

private theorem p2g_BIS_EQ_HYPERPLANE (u v : V3) :
    bis u v = {x : V3 | 2 * ((v - u) ⬝ᵥ x) = v ⬝ᵥ v - u ⬝ᵥ u} :=
  Set.ext (p2g_bis_mem_eq u v)

private theorem p2g_BIS_LE_EQ_HALFSPACE (u v : V3) :
    bisLe u v = {x : V3 | 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u} :=
  Set.ext (p2g_bis_mem_le u v)

private theorem p2g_CONVEX_BIS_LE (u v : V3) : Convex ℝ (bisLe u v) := by
  intro x hx y hy a b ha hb hab
  rw [p2g_bis_mem_le] at hx hy ⊢
  rw [← inner_eq_dot (v - u), inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_eq_dot, inner_eq_dot]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have h3 : (a + b) * (v ⬝ᵥ v - u ⬝ᵥ u) = v ⬝ᵥ v - u ⬝ᵥ u := by rw [hab, one_mul]
  linarith

private theorem p2g_CLOSED_BIS_LE (u v : V3) : IsClosed (bisLe u v) := by
  rw [p2g_BIS_LE_EQ_HALFSPACE]
  have hc : Continuous fun x : V3 => (v - u) ⬝ᵥ x := by
    simpa [inner_eq_dot] using (continuous_const.inner continuous_id : Continuous fun t : V3 => inner ℝ (v - u) t)
  exact isClosed_le (continuous_const.mul hc) continuous_const

private theorem p2g_CONVEX_BIS (u v : V3) : Convex ℝ (bis u v) := by
  have h : bis u v = bisLe u v ∩ bisLe v u :=
    Set.ext fun _ => ⟨fun h => ⟨h.le, h.symm.le⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
  rw [h]; exact (p2g_CONVEX_BIS_LE u v).inter (p2g_CONVEX_BIS_LE v u)

private theorem p2g_BIS_FACE_OF_BIS_LE (u v : V3) : FaceOf (bis u v) (bisLe u v) := by
  refine ⟨fun _ hx => le_of_eq hx, p2g_CONVEX_BIS u v, fun a b x ha hb hx hseg => ?_⟩
  rw [p2g_bis_mem_le] at ha hb
  dsimp only [bis] at hx ⊢
  simp only [p2g_bis_mem_eq] at hx ⊢
  obtain ⟨t1, t2, ht1, ht2, ht12, hxt⟩ := hseg
  have hxlin : 2 * ((v - u) ⬝ᵥ x) = t1 * (2 * ((v - u) ⬝ᵥ a)) + t2 * (2 * ((v - u) ⬝ᵥ b)) := by
    rw [← hxt, ← inner_eq_dot, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_eq_dot, inner_eq_dot]; ring
  have h1 := mul_le_mul_of_nonneg_left ha ht1.le
  have h2 := mul_le_mul_of_nonneg_left hb ht2.le
  have h3 : (t1 + t2) * (v ⬝ᵥ v - u ⬝ᵥ u) = v ⬝ᵥ v - u ⬝ᵥ u := by rw [ht12, one_mul]
  exact ⟨mul_left_cancel₀ ht1.ne' (by linarith), mul_left_cancel₀ ht2.ne' (by linarith)⟩

/-! ### §2 Voronoi cell kit -/

private theorem p2g_CLOSED_PACKING (V : Set V3) (hV : Packing V) : IsClosed V := by
  refine closure_subset_iff_isClosed.1 fun x hxc => ?_
  by_contra hxV
  obtain ⟨y0, hy0V, hy0d⟩ := Metric.mem_closure_iff.1 hxc 1 one_pos
  have hpos : 0 < dist x y0 := dist_pos.2 fun h => hxV (h ▸ hy0V)
  obtain ⟨z, hzV, hzd⟩ := Metric.mem_closure_iff.1 hxc (min 1 (dist x y0 / 2))
    (lt_min one_pos (half_pos hpos))
  have hzy : y0 = z := hV y0 hy0V z hzV (by
    have := dist_triangle y0 x z; rw [dist_comm y0 x] at this
    linarith [min_le_left (1 : ℝ) (dist x y0 / 2)])
  rw [← hzy] at hzd
  linarith [min_le_right (1 : ℝ) (dist x y0 / 2)]

/-- pack3.hl:613 `CENTER_IN_VORONOI_CELL`. -/
theorem p2g_CENTER_IN_VORONOI_CELL (V : Set V3) (v : V3) :
    v ∈ voronoiClosed V v ∧ v ∈ ({x : V3 | ∀ w ∈ V, w ≠ v → dist x v < dist x w} : Set V3) :=
  ⟨fun _ _ => by rw [dist_self]; exact dist_nonneg,
   fun _ _ hwne => by rw [dist_self]; exact dist_pos.2 (Ne.symm hwne)⟩

private theorem p2g_VORONOI_CLOSED_CONTAINS_BALL (V : Set V3) (v : V3) (hV : Packing V) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball v r ⊆ voronoiClosed V v := by
  by_cases hvV : v ∈ V
  · refine ⟨1, one_pos, fun x hx w hw => ?_⟩
    by_cases hvw : w = v
    · exact hvw ▸ le_refl _
    · have h2 : 2 ≤ dist v w := dist_comm w v ▸ hV.dist_ge_two hw hvV hvw
      have := Metric.mem_ball.1 hx; have := dist_triangle v x w; rw [dist_comm v x] at this
      linarith
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (p2g_CLOSED_PACKING V hV).isOpen_compl v hvV
    refine ⟨ε / 4, by linarith, fun x hx u hu => ?_⟩
    have hge : ε ≤ dist v u := le_of_not_gt fun hlt =>
      hball (Metric.mem_ball.2 (dist_comm v u ▸ hlt)) hu
    have := Metric.mem_ball.1 hx; have := dist_triangle v x u; rw [dist_comm v x] at this
    linarith

/-- pack3.hl:753 `AFF_DIM_VORONOI_CLOSED`. -/
theorem p2g_AFF_DIM_VORONOI_CLOSED (V : Set V3) (v : V3) (hV : Packing V) :
    affDim (voronoiClosed V v) = 3 := by
  obtain ⟨r, hr, hball⟩ := p2g_VORONOI_CLOSED_CONTAINS_BALL V v hV
  have hne : voronoiClosed V v ≠ ∅ := Set.ne_empty_iff_nonempty.2 ⟨v, hball (Metric.mem_ball_self hr)⟩
  have htop : affineSpan ℝ (voronoiClosed V v) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior
      ⟨v, interior_maximal ((subset_convexHull ℝ _).trans (convexHull_mono hball))
        Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
  have hd : vectorSpan ℝ (voronoiClosed V v) = ⊤ := by
    rw [← direction_affineSpan, htop]; exact AffineSubspace.direction_top _ _ _
  rw [affDim_ne_empty hne, hd, finrank_top, finrank_euclideanSpace_fin]; norm_num

private theorem p2g_VORONOI_CLOSED_EQ_INTERS_BIS_LE (S : Set V3) (v : V3) :
    voronoiClosed S v = ⋂₀ ((fun w : V3 => bisLe v w) '' S) :=
  Set.ext fun _ => ⟨fun h _ ⟨w, hw, heq⟩ => heq ▸ h w hw, fun h w hw => h _ ⟨w, hw, rfl⟩⟩

/-- pack3.hl:940 `CONVEX_VORONOI_CLOSED`. -/
theorem p2g_CONVEX_VORONOI_CLOSED (S : Set V3) (v : V3) : Convex ℝ (voronoiClosed S v) := by
  rw [p2g_VORONOI_CLOSED_EQ_INTERS_BIS_LE]
  exact convex_sInter (by rintro _ ⟨w, -, rfl⟩; exact p2g_CONVEX_BIS_LE v w)

/-- pack3.hl:949 `CLOSED_VORONOI_CLOSED`. -/
theorem p2g_CLOSED_VORONOI_CLOSED (S : Set V3) (v : V3) : IsClosed (voronoiClosed S v) := by
  rw [p2g_VORONOI_CLOSED_EQ_INTERS_BIS_LE]
  exact isClosed_sInter (by rintro _ ⟨w, -, rfl⟩; exact p2g_CLOSED_BIS_LE v w)

/-- pack3.hl:1961 `VORONOI_LIST_SING`. -/
theorem p2g_VORONOI_LIST_SING (V : Set V3) (u : V3) : voronoiList V [u] = voronoiClosed V u := by
  ext x
  simp only [voronoiList, voronoiSet, Set.mem_sInter, Finset.mem_coe, List.mem_toFinset,
    List.mem_singleton]
  exact ⟨fun h => h _ ⟨u, rfl, rfl⟩, fun h _ ⟨_, hv, hvt⟩ => hvt ▸ hv ▸ h⟩

private theorem p2g_VORONOI_LIST_INTER_BIS (V : Set V3) (ul : List V3) (v : V3) (h : V3)
    (t : List V3) (hsub : (ul.toFinset : Set V3) ⊆ V) (hv : v ∈ V) (hcons : ul = h :: t) :
    voronoiList V ul ∩ bis h v = voronoiList V (ul ++ [v]) := by
  subst hcons
  have hVh : h ∈ V := hsub (by simp)
  ext x
  simp only [voronoiList, voronoiSet, Set.mem_inter_iff, bis, Set.mem_sInter,
    Finset.mem_coe, List.mem_toFinset, List.cons_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨hxl, hbis⟩ _ ⟨w, hw | hwt | hw, rfl⟩ z hz
    · rw [hw]; exact hxl _ ⟨h, Or.inl rfl, rfl⟩ z hz
    · exact hxl _ ⟨w, Or.inr hwt, rfl⟩ z hz
    · rw [hw, ← hbis]; exact hxl _ ⟨h, Or.inl rfl, rfl⟩ z hz
  · intro hxm
    refine ⟨fun _ ⟨w, hw, hT⟩ => hT ▸ hxm _ ⟨w, hw.imp id Or.inl, rfl⟩, ?_⟩
    exact le_antisymm (hxm _ ⟨h, Or.inl rfl, rfl⟩ v hv)
      (hxm _ ⟨v, Or.inr (Or.inr rfl), rfl⟩ h hVh)

/-- pack3.hl:2380 `CONVEX_VORONOI_LIST`. -/
theorem p2g_CONVEX_VORONOI_LIST (V : Set V3) (ul : List V3) : Convex ℝ (voronoiList V ul) :=
  convex_sInter (by rintro _ ⟨w, -, rfl⟩; exact p2g_CONVEX_VORONOI_CLOSED V w)

/-- pack3.hl:2370 `CLOSED_VORONOI_LIST`. -/
theorem p2g_CLOSED_VORONOI_LIST (V : Set V3) (ul : List V3) : IsClosed (voronoiList V ul) :=
  isClosed_sInter (by rintro _ ⟨w, -, rfl⟩; exact p2g_CLOSED_VORONOI_CLOSED V w)

/-! ### §3 `omegaListN` kit (`pack3.hl:2423/2451/2472`) -/

/-- pack3.hl:2391 `AFF_DIM_VORONOI_LIST`. -/
theorem p2g_AFF_DIM_VORONOI_LIST (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : affDim (voronoiList V ul) = 3 - k := by
  have := hbar.1
  have := (hbar.2 ul ⟨p2g_INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩).2.2
  omega

/-- HOL `BARV_IMP_VORONOI_LIST_NOT_EMPTY` (`pack3.hl:2451`). -/
theorem p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : voronoiList V ul ≠ ∅ := fun hc => by
  have hdim := p2g_AFF_DIM_VORONOI_LIST V ul k hbar
  rw [hc, affDim_empty] at hdim
  have := p2g_BARV_IMP_K_LE_3 V ul k hbar; omega

/-- HOL `OMEGA_LIST_N_LEMMA` (`pack3.hl:2423`). -/
theorem p2g_OMEGA_LIST_N_LEMMA (V : Set V3) (ul : List V3) (k i : ℕ)
    (h : k + i + 1 ≤ ul.length) :
    omegaListN V ul k = omegaListN V (truncateSimplex (k + i) ul) k := by
  induction k generalizing i with
  | zero =>
    show hdV ul = hdV (truncateSimplex (0 + i) ul)
    rw [Nat.zero_add]; exact (p2g_HD_TRUNCATE_SIMPLEX ul i (by omega)).symm
  | succ k ih =>
    have h2 := ih (i + 1) (by omega)
    rw [show k + (i + 1) = k + 1 + i by omega] at h2
    show closestPoint (voronoiList V (truncateSimplex (k + 1) ul)) (omegaListN V ul k) =
      closestPoint (voronoiList V (truncateSimplex (k + 1) (truncateSimplex (k + 1 + i) ul)))
        (omegaListN V (truncateSimplex (k + 1 + i) ul) k)
    rw [p2g_TRUNCATE_TRUNCATE_SIMPLEX ul (k + 1) (k + 1 + i) (by omega) (by omega), h2]

/-- HOL `OMEGA_LIST_N_IN_VORONOI_LIST` (`pack3.hl:2472`). -/
theorem p2g_OMEGA_LIST_N_IN_VORONOI_LIST (V : Set V3) (ul : List V3) (k i : ℕ)
    (hbar : barV V k ul) (hi : i ≤ k) :
    omegaListN V ul i ∈ voronoiList V (truncateSimplex i ul) := by
  have hbl := hbar.1
  induction i with
  | zero =>
    rw [show omegaListN V ul 0 = hdV ul from rfl, p2g_TRUNCATE_0_EQ_HEAD ul (by omega),
      p2g_VORONOI_LIST_SING]
    exact (p2g_CENTER_IN_VORONOI_CELL V (hdV ul)).1
  | succ n _ =>
    set K := voronoiList V (truncateSimplex (n + 1) ul)
    have hKne : K.Nonempty := Set.ne_empty_iff_nonempty.1
      (p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY V _ (n + 1)
        (p2g_TRUNCATE_SIMPLEX_BARV V (n + 1) k ul hbar hi))
    obtain ⟨y, hyK, hynorm⟩ := exists_norm_eq_iInf_of_complete_convex hKne
      (p2g_CLOSED_VORONOI_LIST V _).isComplete (p2g_CONVEX_VORONOI_LIST V _) (omegaListN V ul n)
    have hmin : ∀ z ∈ K, dist (omegaListN V ul n) y ≤ dist (omegaListN V ul n) z := fun z hz => by
      rw [dist_eq_norm, dist_eq_norm, hynorm]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨z, hz⟩ : K)
    exact (Classical.epsilon_spec
      (p := fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist (omegaListN V ul n) y ≤ dist (omegaListN V ul n) z)
      ⟨y, hyK, hmin⟩).1

/-! ### §4 Voronoi list face chain and canonical halfspace representation -/

private theorem p2g_voronoi_list_eq_inters_bis (V : Set V3) (ul : List V3)
    (hsub : (ul.toFinset : Set V3) ⊆ V) (h1 : 1 ≤ ul.length) :
    voronoiList V ul =
      voronoiClosed V (hdV ul) ∩ ⋂₀ {bis (hdV ul) u | u ∈ (ul.toFinset : Set V3)} := by
  have hhd_mem : hdV ul ∈ (ul.toFinset : Set V3) := by
    cases ul with
    | nil => simp at h1
    | cons a t => simp [hdV]
  ext x
  simp only [voronoiList, voronoiSet, Set.mem_inter_iff, Set.mem_sInter]
  constructor
  · intro hx
    have hA : x ∈ voronoiClosed V (hdV ul) := hx _ ⟨hdV ul, hhd_mem, rfl⟩
    refine ⟨hA, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact le_antisymm (hA u (hsub hu)) ((hx _ ⟨u, hu, rfl⟩) (hdV ul) (hsub hhd_mem))
  · rintro ⟨hx1, hxI⟩ _ ⟨u, hu, rfl⟩ w hw
    have hC : dist x (hdV ul) = dist x u := hxI _ ⟨u, hu, rfl⟩
    exact hC ▸ hx1 w hw

private theorem p2g_KHEJKCI_GEN (V : Set V3) (k r : ℕ) (ul vl : List V3)
    (hk : barV V k ul) (hr : barV V r vl) (hinit : initialSublist ul vl) :
    FaceOf (voronoiList V vl) (voronoiList V ul) := by
  obtain ⟨h, t, hcons, -⟩ := p2g_BARV_CONS V k ul hk
  obtain ⟨yl, hvle⟩ := hinit
  have hvcons : vl = h :: (t ++ yl) := by rw [hvle, hcons]; rfl
  have hsubU : ((h :: t).toFinset : Set V3) ⊆ V := hcons ▸ p2g_BARV_SUBSET V k ul hk
  have hsubV : ((h :: (t ++ yl)).toFinset : Set V3) ⊆ V := hvcons ▸ p2g_BARV_SUBSET V r vl hr
  rw [hcons, hvcons, p2g_voronoi_list_eq_inters_bis V (h :: t) hsubU (by simp),
    p2g_voronoi_list_eq_inters_bis V (h :: (t ++ yl)) hsubV (by simp)]
  have hsubTT : ((h :: t).toFinset : Set V3) ⊆ ((h :: (t ++ yl)).toFinset : Set V3) := fun u hu => by
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.mem_append] at hu ⊢; tauto
  refine ⟨by rintro x ⟨hx1, hx2⟩; exact ⟨hx1, by rintro _ ⟨u, hu, rfl⟩; exact hx2 _ ⟨u, hsubTT hu, rfl⟩⟩,
    (p2g_CONVEX_VORONOI_CLOSED V _).inter (convex_sInter (by rintro _ ⟨u, -, rfl⟩; exact p2g_CONVEX_BIS _ _)),
    ?_⟩
  rintro a b x ⟨ha1, -⟩ ⟨hb1, -⟩ ⟨-, hx2⟩ hseg
  have hstep : ∀ u ∈ ((h :: (t ++ yl)).toFinset : Set V3), a ∈ bis h u ∧ b ∈ bis h u := fun u hu =>
    (p2g_BIS_FACE_OF_BIS_LE h u).2.2 a b x (ha1 u (hsubV hu)) (hb1 u (hsubV hu))
      (hx2 _ ⟨u, hu, rfl⟩) hseg
  exact ⟨⟨ha1, by rintro _ ⟨u, hu, rfl⟩; exact (hstep u hu).1⟩,
    ⟨hb1, by rintro _ ⟨u, hu, rfl⟩; exact (hstep u hu).2⟩⟩

private theorem p2g_MID_POINT_EXISTS (v w : V3) (d : ℝ) (hd1 : 0 ≤ d) (hd2 : d ≤ dist v w) :
    ∃ x : V3, dist v x + dist x w = dist v w ∧ dist v x = d := by
  by_cases hvw : v = w
  · subst hvw; exact ⟨v, by simp [show d = 0 by linarith [dist_self v]]⟩
  have hD : 0 < dist v w := dist_pos.2 hvw
  have hnorm : ‖w - v‖ = dist v w := by rw [← dist_eq_norm, dist_comm]
  set x := v + (d / dist v w) • (w - v)
  have hx1 : dist v x = d := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hd1 hD.le), hnorm, div_mul_cancel₀ _ hD.ne']
  have hx2 : dist x w = dist v w - d := by
    rw [dist_eq_norm, show x - w = (d / dist v w - 1) • (w - v) by dsimp only [x]; module,
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 ((div_le_one hD).2 hd2)), hnorm]
    field_simp; ring
  exact ⟨x, by linarith, hx1⟩

private theorem p2g_KIUMVTC (p : V3) (r : ℝ) (V : Set V3) (hV : Packing V) :
    (V ∩ Metric.ball p r).Finite := by
  have hV' : Packing ((· - p) '' V) := by
    rintro _ ⟨u, huV, rfl⟩ _ ⟨v, hvV, rfl⟩ hlt
    exact congrArg (· - p) (hV u huV v hvV (by simpa [dist_eq_norm] using hlt))
  refine ((hV'.finite_inter_ball r).image (· + p)).subset fun x ⟨hxV, hxb⟩ => ?_
  refine ⟨x - p, ⟨⟨x, hxV, rfl⟩, Metric.mem_ball.2 ?_⟩, sub_add_cancel x p⟩
  simpa [dist_eq_norm] using Metric.mem_ball.1 hxb

/-- pack3.hl:767 `VORONOI_BALL2`. -/
theorem p2g_VORONOI_BALL2 (V : Set V3) (v : V3) (hs : saturated V) :
    voronoiClosed V v ⊆ Metric.ball v 2 := fun x hx =>
  let ⟨y, hy, hxy⟩ := hs x; Metric.mem_ball.2 (lt_of_le_of_lt (hx y hy) hxy)

private theorem p2g_VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE (V : Set V3) (v : V3) (hV : Packing V)
    (hs : saturated V) :
    ∃ W : Set V3, W ⊆ V ∧ v ∉ W ∧ W.Finite ∧
      voronoiClosed V v = ⋂₀ ((fun u : V3 => bisLe v u) '' W) := by
  refine ⟨(V ∩ Metric.ball v 4) \ {v}, fun _ hu => hu.1.1, fun h => h.2 rfl,
    (p2g_KIUMVTC v 4 V hV).subset Set.sdiff_subset, Set.ext fun x => ?_⟩
  constructor
  · rintro hx _ ⟨u, hu, rfl⟩; exact hx u hu.1.1
  · intro hx w hw
    by_cases hwv : w = v; · exact hwv ▸ le_refl _
    by_cases hwb : w ∈ Metric.ball v 4; · exact hx _ ⟨w, ⟨⟨hw, hwb⟩, hwv⟩, rfl⟩
    simp only [Metric.mem_ball, not_lt] at hwb
    have hx2 : dist x v ≤ 2 := by
      by_contra hcon; push Not at hcon
      obtain ⟨q, hqx, hqv⟩ := p2g_MID_POINT_EXISTS v x 2 (by norm_num) (by rw [dist_comm]; linarith)
      obtain ⟨p, hpV, hpq⟩ := hs q
      have hpb : dist p v < 4 := by
        have := dist_triangle p q v; rw [dist_comm p q, dist_comm q v] at this; linarith
      have hpv : p ≠ v := fun h0 => by rw [h0, dist_comm] at hpq; linarith
      have hB : dist x v ≤ dist x p := hx _ ⟨p, ⟨⟨hpV, Metric.mem_ball.2 hpb⟩, hpv⟩, rfl⟩
      have := dist_triangle x q p; rw [dist_comm v x, dist_comm q x] at hqx; linarith
    have := dist_triangle w x v; rw [dist_comm w x] at this; linarith

private theorem p2g_polyhedron_bisLe (u v : V3) : polyhedron (bisLe u v) := by
  by_cases huv : u = v
  · rw [huv, show bisLe v v = Set.univ by ext y; simp [bisLe]]; exact POLYHEDRON_UNIV
  rw [p2g_BIS_LE_EQ_HALFSPACE]
  have hset : {x : V3 | 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u} =
      {x : V3 | ((2 : ℝ) • (v - u)) ⬝ᵥ x ≤ v ⬝ᵥ v - u ⬝ᵥ u} :=
    Set.ext fun x => by simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
  rw [hset]
  exact POLYHEDRON_HALFSPACE_LE (fun h0 => huv (sub_eq_zero.1
    ((smul_eq_zero.1 h0).resolve_left (by norm_num))).symm) _

private theorem p2g_minimal_inters_aux {α : Type*} (s t : Set α) (f : Set (Set α))
    (hf : f.Finite) (hs : s = t ∩ ⋂₀ f) :
    ∃ g ⊆ f, s = t ∩ ⋂₀ g ∧ ∀ g' ⊂ g, s ⊂ t ∩ ⋂₀ g' := by
  classical
  set A : Set (Set (Set α)) := {g | g ⊆ f ∧ s = t ∩ ⋂₀ g}
  obtain ⟨g, hgA, hmin⟩ := Set.exists_min_image A (fun g => Nat.card g)
    (hf.powerset.subset fun _ hg => hg.1) ⟨f, Subset.rfl, hs⟩
  refine ⟨g, hgA.1, hgA.2, fun g' hg' => Set.ssubset_iff_subset_ne.2
    ⟨hgA.2 ▸ fun _ ⟨hx1, hx2⟩ => ⟨hx1, fun T hT => hx2 T (hg'.1 hT)⟩, fun heq => ?_⟩⟩
  exact absurd (hmin g' ⟨hg'.1.trans hgA.1, heq⟩) (not_le.2 ((hf.subset hgA.1).card_lt_card hg'))

private theorem p2g_VORONOI_LIST_BIS_LE (V : Set V3) (h : V3) (t : List V3)
    (hsub : ((h :: t).toFinset : Set V3) ⊆ V) :
    voronoiList V (h :: t) = voronoiClosed V h ∩ ⋂₀ ((fun u : V3 => bisLe u h) '' (t.toFinset : Set V3)) := by
  have hVh : h ∈ V := hsub (by simp)
  ext x
  simp only [voronoiList, voronoiSet, Set.mem_inter_iff, Set.mem_sInter, Set.mem_image,
    Finset.mem_coe, List.mem_toFinset, List.mem_cons]
  constructor
  · intro hx
    refine ⟨hx _ ⟨h, Or.inl rfl, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩; exact hx _ ⟨u, Or.inr hu, rfl⟩ h hVh
  · rintro ⟨hcell, hu⟩ _ ⟨v, rfl | hv, rfl⟩
    · exact hcell
    · exact fun w hw => le_trans (hu _ ⟨v, hv, rfl⟩) (hcell w hw)

private theorem p2g_VORONOI_BARV_CANONICAL (V : Set V3) (k : ℕ) (ul : List V3)
    (hP : Packing V) (hs : saturated V) (hk : barV V k ul) :
    ∃ K : Set (Set V3), K.Finite ∧
      voronoiList V ul = (affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K ∧
      (∀ a ∈ K, ∃ v ∈ V, v ≠ hdV ul ∧ (a = bisLe v (hdV ul) ∨ a = bisLe (hdV ul) v)) ∧
      ∀ K' ⊂ K, voronoiList V ul ⊂
        (affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K' := by
  obtain ⟨h, t, hcons, -⟩ := p2g_BARV_CONS V k ul hk
  have hsub : ((h :: t).toFinset : Set V3) ⊆ V := hcons ▸ p2g_BARV_SUBSET V k ul hk
  rw [hcons]; change ∃ K : Set (Set V3), K.Finite ∧ voronoiList V (h :: t) = _ ∧
    (∀ a ∈ K, ∃ v ∈ V, v ≠ h ∧ (a = bisLe v h ∨ a = bisLe h v)) ∧ _
  obtain ⟨W, hWV, -, hWfin, hWeq⟩ := p2g_VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE V h hP hs
  have huniv : ∀ z : V3, bisLe z z = Set.univ := fun z => by ext; simp [bisLe]
  set K₀ : Set (Set V3) := (fun u => bisLe h u) '' W ∪ (fun u => bisLe u h) '' (t.toFinset : Set V3)
  have hK₀fin : (K₀ \ {Set.univ}).Finite :=
    ((hWfin.image _).union ((Finset.finite_toSet t.toFinset).image _)).subset Set.sdiff_subset
  have hInterU : ⋂₀ (K₀ \ {Set.univ}) = ⋂₀ K₀ := Set.ext fun _ =>
    ⟨fun h S hS => if hU : S = Set.univ then hU.symm ▸ trivial else h S ⟨hS, hU⟩,
     fun h S ⟨hS, _⟩ => h S hS⟩
  have heqK : voronoiList V (h :: t) =
      (affineSpan ℝ (voronoiList V (h :: t)) : Set V3) ∩ ⋂₀ (K₀ \ {Set.univ}) := by
    rw [hInterU, Set.sInter_union, ← hWeq, ← p2g_VORONOI_LIST_BIS_LE V h t hsub]
    exact (Set.inter_eq_self_of_subset_right (subset_affineSpan ℝ _)).symm
  obtain ⟨g, hg₀, hgeq, hgmin⟩ := p2g_minimal_inters_aux _ _ _ hK₀fin heqK
  refine ⟨g, hK₀fin.subset hg₀, hgeq, fun a ha => ?_, hgmin⟩
  obtain ⟨⟨u, huW, rfl⟩ | ⟨u, hut, rfl⟩, haU⟩ := hg₀ ha
  · exact ⟨u, hWV huW, fun h0 => haU (h0 ▸ huniv h), Or.inr rfl⟩
  · exact ⟨u, hsub (by simp only [Finset.mem_coe, List.mem_toFinset] at hut ⊢; exact List.mem_cons_of_mem h hut),
      fun h0 => haU (h0 ▸ huniv h), Or.inl rfl⟩

private theorem p2g_initial_sublist_prefix {w u z : List V3}
    (h1 : initialSublist w z) (h2 : initialSublist u z) (hlen : w.length ≤ u.length) :
    initialSublist w u := by
  obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
  rcases List.append_eq_append_iff.1 (ht1.symm.trans ht2) with ⟨t, hw, -⟩ | ⟨t, hu, -⟩
  · exact ⟨t, hw⟩
  · rw [hu, List.length_append] at hlen
    have ht0 : t = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨[], by rw [hu, ht0, List.append_nil, List.append_nil]⟩

private theorem p2g_HALFSPACE_EQ (a : V3) (b : ℝ) (c : V3) (d : ℝ) :
    {x : V3 | a ⬝ᵥ x ≤ b} = {x : V3 | c ⬝ᵥ x ≤ d} ↔
      (∃ t : ℝ, c = t • a ∧ d = t * b ∧ 0 < t) ∨
        (a = 0 ∧ c = 0 ∧ ((0 ≤ b ∧ 0 ≤ d) ∨ (b < 0 ∧ d < 0))) := by
  have hzdot : ∀ x : V3, (0 : V3) ⬝ᵥ x = 0 := fun _ => zero_dotProduct _
  have hdotself : ∀ y : V3, y ⬝ᵥ y = 0 → y = 0 := fun y h =>
    WithLp.ofLp_injective 2 (by simpa using dotProduct_self_eq_zero.1 h)
  have hsmulL : ∀ (r : ℝ) (y z : V3), ((r • y : V3) : V3) ⬝ᵥ z = r * (y ⬝ᵥ z) := fun r _ _ => smul_dotProduct r _ _
  have hsmulR : ∀ (r : ℝ) (y z : V3), y ⬝ᵥ ((r • z : V3) : V3) = r * (y ⬝ᵥ z) := fun r _ _ => dotProduct_smul r _ _
  have haddR : ∀ y z w : V3, y ⬝ᵥ ((z + w : V3) : V3) = y ⬝ᵥ z + y ⬝ᵥ w := fun _ _ _ => dotProduct_add _ _ _
  constructor
  · intro heq
    have hiff : ∀ x : V3, a ⬝ᵥ x ≤ b ↔ c ⬝ᵥ x ≤ d := fun x => by
      simpa only [Set.mem_ofPred_eq] using Set.ext_iff.1 heq x
    by_cases ha : a = 0
    · subst ha
      by_cases hc : c = 0
      · subst hc
        have hz : 0 ≤ b ↔ 0 ≤ d := by simpa [hzdot] using hiff 0
        exact Or.inr ⟨rfl, rfl, by by_cases hb : 0 ≤ b <;> [exact Or.inl ⟨hb, hz.1 hb⟩; exact Or.inr ⟨lt_of_not_ge hb, lt_of_not_ge (fun hd => hb (hz.2 hd))⟩]⟩
      · exfalso
        have hcc : c ⬝ᵥ c ≠ 0 := fun h0 => hc (hdotself c h0)
        by_cases hb : 0 ≤ b
        · have h1 := (hiff (((d + 1) / (c ⬝ᵥ c)) • c)).1 (by rw [hzdot]; exact hb)
          rw [hsmulR, div_mul_cancel₀ _ hcc] at h1; linarith
        · have h1 := (hiff ((d / (c ⬝ᵥ c)) • c)).2 (by rw [hsmulR, div_mul_cancel₀ _ hcc])
          rw [hzdot] at h1; exact hb h1
    · have haa : a ⬝ᵥ a ≠ 0 := fun h0 => ha (hdotself a h0)
      have hge0 : 0 ≤ a ⬝ᵥ a := by rw [← inner_eq_dot, real_inner_self_eq_norm_sq]; positivity
      have key : ∀ u : ℝ, u * ((a ⬝ᵥ a) * (c ⬝ᵥ c) - (a ⬝ᵥ c) * (a ⬝ᵥ c)) ≤
          d * (a ⬝ᵥ a) - b * (a ⬝ᵥ c) := fun u => by
        set w := (b - u * (a ⬝ᵥ c)) / (a ⬝ᵥ a)
        have hwaa : w * (a ⬝ᵥ a) = b - u * (a ⬝ᵥ c) := div_mul_cancel₀ _ haa
        have hcx : c ⬝ᵥ ((w • a + u • c : V3) : V3) ≤ d := (hiff (w • a + u • c)).1 (by
          rw [haddR, hsmulR, hsmulR, hwaa]; linarith)
        rw [haddR, hsmulR, hsmulR, dotProduct_comm c.ofLp a.ofLp] at hcx
        have h3 := mul_le_mul_of_nonneg_right hcx hge0
        have e1 : w * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (b - u * (a ⬝ᵥ c)) * (a ⬝ᵥ c) := by rw [← hwaa]; ring
        nlinarith
      have hCauchy : (a ⬝ᵥ a) * (c ⬝ᵥ c) - (a ⬝ᵥ c) * (a ⬝ᵥ c) = 0 := by
        by_contra hne
        have := key ((d * (a ⬝ᵥ a) - b * (a ⬝ᵥ c) + 1) / ((a ⬝ᵥ a) * (c ⬝ᵥ c) - (a ⬝ᵥ c) * (a ⬝ᵥ c)))
        rw [div_mul_cancel₀ _ hne] at this; linarith
      set s := (a ⬝ᵥ c) / (a ⬝ᵥ a)
      have hSab : s * (a ⬝ᵥ a) = a ⬝ᵥ c := div_mul_cancel₀ _ haa
      have hcc' : c ⬝ᵥ c = s * (a ⬝ᵥ c) := mul_right_cancel₀ haa (by
        have : s * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (a ⬝ᵥ c) * (a ⬝ᵥ c) := by rw [← hSab]; ring
        linarith)
      have hceq : c = s • a := sub_eq_zero.1 (hdotself _ (by
        rw [← inner_eq_dot, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          inner_eq_dot, inner_eq_dot, inner_eq_dot, inner_eq_dot,
          dotProduct_comm c.ofLp a.ofLp, hcc', hSab]; ring))
      have htest : ∀ r : ℝ, a ⬝ᵥ (((r / (a ⬝ᵥ a)) • a : V3) : V3) = r := fun r => by
        rw [hsmulR, div_mul_cancel₀ _ haa]
      have htestC : ∀ r : ℝ, c ⬝ᵥ (((r / (a ⬝ᵥ a)) • a : V3) : V3) = s * r := fun r => by
        rw [hceq, hsmulL, htest]
      have hs0 : s ≠ 0 := fun h0 => by
        have h1 := (hiff (((b - 1) / (a ⬝ᵥ a)) • a)).1 (by rw [htest]; linarith)
        have h2 := (hiff (((b + 1) / (a ⬝ᵥ a)) • a)).2 (by rw [htestC, h0, zero_mul] at h1 ⊢; exact h1)
        rw [htest] at h2; linarith
      have h1 : s * b ≤ d := by
        have := (hiff ((b / (a ⬝ᵥ a)) • a)).1 (by rw [htest]); rwa [htestC] at this
      have h4 : d / s ≤ b := by
        have := (hiff (((d / s) / (a ⬝ᵥ a)) • a)).2 (by rw [htestC, mul_div_cancel₀ _ hs0])
        rwa [htest] at this
      have hpos : 0 < s := lt_of_le_of_ne (le_of_not_gt fun hsneg => by
        have := (hiff (((b + 1) / (a ⬝ᵥ a)) • a)).2 (by rw [htestC]; nlinarith)
        rw [htest] at this; linarith) (Ne.symm hs0)
      exact Or.inl ⟨s, hceq, le_antisymm ((div_le_iff₀' hpos).1 h4) h1, hpos⟩
  · rintro (⟨t, rfl, rfl, ht⟩ | ⟨rfl, rfl, hsign⟩)
    · exact Set.ext fun x => by simp only [Set.mem_ofPred_eq, hsmulL, mul_le_mul_iff_of_pos_left ht]
    · exact Set.ext fun x => by
        simp only [Set.mem_ofPred_eq, hzdot]
        rcases hsign with ⟨hb, hd⟩ | ⟨hb, hd⟩
        · exact ⟨fun _ => hd, fun _ => hb⟩
        · exact iff_of_false (not_le.2 hb) (not_le.2 hd)

private theorem p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a v w : V3) (b : ℝ) (ha : a ≠ 0)
    (h : {x : V3 | a ⬝ᵥ x ≤ b} = bisLe v w) : {x : V3 | a ⬝ᵥ x = b} = bis v w := by
  have h2 : {x : V3 | a ⬝ᵥ x ≤ b} = {y : V3 | ((2 : ℝ) • (w - v)) ⬝ᵥ y ≤ w ⬝ᵥ w - v ⬝ᵥ v} := by
    rw [h, p2g_BIS_LE_EQ_HALFSPACE]
    exact Set.ext fun _ => by simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
  rcases (p2g_HALFSPACE_EQ a b _ _).1 h2 with ⟨t, ht1, ht2, ht3⟩ | hcase
  · rw [p2g_BIS_EQ_HYPERPLANE v w]
    refine Set.ext fun y => ?_
    have e1 : 2 * ((w - v) ⬝ᵥ y) = t * (a ⬝ᵥ y) := by
      have : ((2 : ℝ) • (w - v)) ⬝ᵥ y = t * (a ⬝ᵥ y) := by
        rw [ht1, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
      simpa [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul] using this
    simp only [Set.mem_ofPred_eq, e1, ht2, mul_eq_mul_left_iff, ht3.ne', or_false]
  · exact absurd hcase.1 ha

private theorem p2g_FACET_OF_POLYHEDRON_EXPLICIT_BIS (V : Set V3) (K : Set (Set V3)) (s : Set V3)
    (u : V3) (h1 : K.Finite) (h2 : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ K)
    (h3 : ∀ a ∈ K, ∃ v ∈ V, v ≠ u ∧ (a = bisLe v u ∨ a = bisLe u v))
    (h4 : ∀ K' ⊂ K, s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ K') (c : Set V3) :
    FacetOf c s ↔ ∃ v ∈ V, (bisLe v u ∈ K ∨ bisLe u v ∈ K) ∧ c = s ∩ bis u v := by
  classical
  have hbisRep : ∀ p q : V3, p ≠ q →
      ((2 : ℝ) • (q - p) ≠ 0 ∧ bisLe p q = {x : V3 | ((2 : ℝ) • (q - p)) ⬝ᵥ x ≤ q ⬝ᵥ q - p ⬝ᵥ p}) :=
    fun p q hpq =>
      ⟨fun hc => hpq (sub_eq_zero.1 ((smul_eq_zero.1 hc).resolve_left (by norm_num))).symm,
       (p2g_BIS_LE_EQ_HALFSPACE p q).trans (Set.ext fun _ => by
         simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul])⟩
  have hsk : ∀ h : Set V3, ∃ a : V3, ∃ b : ℝ, h ∈ K → a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b} := fun h => by
    by_cases hK : h ∈ K
    · obtain ⟨v, -, hvu, rfl | rfl⟩ := h3 h hK
      · exact ⟨_, _, fun _ => hbisRep v u hvu⟩
      · exact ⟨_, _, fun _ => hbisRep u v hvu.symm⟩
    · exact ⟨0, 0, fun hm => absurd hm hK⟩
  choose a b hab using hsk
  rw [FACET_OF_POLYHEDRON_EXPLICIT (s := s) (F := K) a b h1 h2 hab h4 c]
  have hbisSym : ∀ p q : V3, bis p q = bis q p := fun _ _ => Set.ext fun _ => eq_comm
  constructor
  · rintro ⟨h, hK, rfl⟩
    obtain ⟨v, hvV, -, rfl | rfl⟩ := h3 h hK
    · have hp := p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ v u _ (hab _ hK).1 (hab _ hK).2.symm
      exact ⟨v, hvV, Or.inl hK, by rw [hp, hbisSym]⟩
    · have hp := p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ u v _ (hab _ hK).1 (hab _ hK).2.symm
      exact ⟨v, hvV, Or.inr hK, by rw [hp]⟩
  · rintro ⟨v, -, hK | hK, rfl⟩
    · have hp := p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ v u _ (hab _ hK).1 (hab _ hK).2.symm
      exact ⟨bisLe v u, hK, by rw [hp, hbisSym]⟩
    · have hp := p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS _ u v _ (hab _ hK).1 (hab _ hK).2.symm
      exact ⟨bisLe u v, hK, by rw [hp]⟩

/-- Rogers.hl:523 `IDBEZAL`. -/
theorem p2g_IDBEZAL (V : Set V3) (ul : List V3) (k : ℕ) (F : Set V3)
    (hs : saturated V) (hP : Packing V) (hbar : barV V k ul) (h3 : k < 3) :
    FacetOf F (voronoiList V ul) ↔
      ∃ vl : List V3, F = voronoiList V vl ∧ barV V (k + 1) vl ∧
        truncateSimplex k vl = ul := by
  constructor
  · intro hF
    obtain ⟨h, t, hcons, hhd⟩ := p2g_BARV_CONS V k ul hbar
    have hsub : (ul.toFinset : Set V3) ⊆ V := p2g_BARV_SUBSET V k ul hbar
    obtain ⟨K, hKfin, hKeq, hKprop, hKmin⟩ := p2g_VORONOI_BARV_CANONICAL V k ul hP hs hbar
    obtain ⟨v, hvV, -, hFv⟩ :=
      (p2g_FACET_OF_POLYHEDRON_EXPLICIT_BIS V K _ (hdV ul) hKfin hKeq hKprop hKmin F).1 hF
    have hFext : voronoiList V (ul ++ [v]) = F := by
      rw [← p2g_VORONOI_LIST_INTER_BIS V ul v (hdV ul) t hsub hvV (hhd ▸ hcons), hFv]
    refine ⟨ul ++ [v], hFext.symm, ⟨by simp [hbar.1], ?_⟩,
      ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul (ul ++ [v])).2 ⟨⟨[v], rfl⟩, hbar.1⟩).1⟩
    rintro w ⟨hwinit, hwpos⟩
    by_cases hlen : w.length ≤ k + 1
    · exact hbar.2 w ⟨p2g_initial_sublist_prefix hwinit ⟨[v], rfl⟩ (by rw [hbar.1]; exact hlen), hwpos⟩
    · have hwle := p2g_INITIAL_SUBLIST_LENGTH_LE hwinit
      have hlen4 : (ul ++ [v]).length = k + 2 := by simp [hbar.1]
      have hwEq : w = ul ++ [v] :=
        p2g_INITIAL_SUBLIST_UNIQUE hwinit (p2g_INITIAL_SUBLIST_REFL _) (by omega) rfl
      subst hwEq
      refine ⟨by omega, fun z hz => by
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact hsub (by simp [hz])
          · exact hvV, ?_⟩
      have := hF.2.2; rw [p2g_AFF_DIM_VORONOI_LIST V ul k hbar] at this
      rw [hFext, hlen4]; omega
  · rintro ⟨vl, rfl, hbarvl, hts⟩
    obtain ⟨hinit, -⟩ := (p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul vl).1
      ⟨hts, by have := hbarvl.1; omega⟩
    exact ⟨p2g_KHEJKCI_GEN V k (k + 1) ul vl hbar hbarvl hinit,
      p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY V vl (k + 1) hbarvl,
      by rw [p2g_AFF_DIM_VORONOI_LIST V vl (k + 1) hbarvl,
           p2g_AFF_DIM_VORONOI_LIST V ul k hbar]; omega⟩

/-- pack3.hl:2297 `POLYHEDRON_VORONOI_LIST`. -/
theorem p2g_POLYHEDRON_VORONOI_LIST (V : Set V3) (ul : List V3) (hV : Packing V)
    (hs : saturated V) (hsub : (ul.toFinset : Set V3) ⊆ V) : polyhedron (voronoiList V ul) := by
  rcases ul with _ | ⟨h, t⟩
  · rw [show voronoiList V [] = Set.univ by ext; simp [voronoiList, voronoiSet]]
    exact POLYHEDRON_UNIV
  · obtain ⟨W, -, -, hWfin, hWeq⟩ := p2g_VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE V h hV hs
    rw [p2g_VORONOI_LIST_BIS_LE V h t hsub, hWeq]
    exact POLYHEDRON_INTER
      (POLYHEDRON_INTERS (hWfin.image _) (by rintro _ ⟨u, -, rfl⟩; exact p2g_polyhedron_bisLe h u))
      (POLYHEDRON_INTERS ((Finset.finite_toSet t.toFinset).image _) (by rintro _ ⟨u, -, rfl⟩; exact p2g_polyhedron_bisLe u h))

end Kepler.Text
