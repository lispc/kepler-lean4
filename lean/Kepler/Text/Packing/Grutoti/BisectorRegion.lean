/-
Kepler.Text.Packing.Grutoti.BisectorRegion — Bisector hyperplane, midpoint bridge,
critical radius, and interface cone lemmas for `GRUTOTI`.
-/

module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.ConicCapVolume
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Packing.MarchalCells.SmallestAngle
public import Kepler.Text.Packing.MarchalCells.ConicCapPositivity
public import Kepler.Text.Packing.MarchalCells.CellClearance

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## The edge-cell family and mechanical chain links -/

/-- HOL `conic_cap`. -/
noncomputable def grutotiConicCap (v0 v1 : V3) (r a : ℝ) : Set V3 :=
  Metric.closedBall v0 r ∩ rconeGt v0 v1 a

/-- marchal3.hl `RCONE_GT_SUBSET`. -/
theorem grutoti_rconeGt_subset (u0 u1 : V3) (a b : ℝ) (h : a ≤ b) :
    rconeGt u0 u1 b ⊆ rconeGt u0 u1 a := fun _ hx =>
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) hx

/-- HL GRUTOTI.hl:7227 `s = {X | mcell_set V X ∧ edgeX V X e}`. -/
def grutotiEdgeCells (V : Set V3) (e : Set V3) : Set (Set V3) :=
  {X | X ∈ mcellSet V ∧ e ∈ edgeX V X}

/-- HL GRUTOTI.hl:62-64: the edge is a `barV V 1` simplex. -/
theorem grutoti_barV (V : Set V3) (u0 u1 : V3) (hs : saturated V)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2) : barV V 1 [u0, u1] :=
  HL_LE_SQRT2_IMP_BARV_1 V u0 u1 hs hp hu0 hu1 hne hhl

theorem grutoti_cap_subset_closedBall (u0 u1 : V3) (r d : ℝ) :
    grutotiConicCap u0 u1 r d ⊆ Metric.closedBall u0 r := Set.inter_subset_left

theorem grutoti_cap_rcone_mono (u0 u1 : V3) (r c d : ℝ) (h : c ≤ d) :
    grutotiConicCap u0 u1 r d ⊆ rconeGt u0 u1 c :=
  Set.inter_subset_right.trans (grutoti_rconeGt_subset u0 u1 c d h)

theorem grutoti_setSum_mul_div (T : Set (Set V3)) (c : ℝ) (f : Set V3 → ℝ)
    (hT : T.Finite) :
    setSum T (fun X => c * f X / (2 * Real.pi)) = c * setSum T f / (2 * Real.pi) := by
  rw [setSum, dite_eq_left hT, setSum, dite_eq_left hT, ← Finset.sum_div, ← Finset.mul_sum]

theorem grutoti_concl_arith (w S volD : ℝ) (hvol : 0 < volD)
    (hsum : w = volD) (hpivot : w = volD * S / (2 * Real.pi)) :
    S = 2 * Real.pi := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h : volD * S = volD * (2 * Real.pi) := by
    have := (div_eq_iff hpi).mp (hpivot.symm.trans hsum)
    linarith
  exact mul_left_cancel₀ hvol.ne' h

/-! ## Measure, affine-span, and cell-parameter helpers -/

theorem p23_setSum_congr {α : Type*} {s : Set α} {f g : α → ℝ}
    (hs : s.Finite) (h : ∀ x ∈ s, f x = g x) : setSum s f = setSum s g := by
  rw [setSum, dite_eq_left hs, setSum, dite_eq_left hs]
  exact Finset.sum_congr rfl fun x hx => h x (hs.mem_toFinset.mp hx)

theorem p23_dihX_of_nullSet (V : Set V3) (X : Set V3) (p : V3 × V3)
    (h : nullSet X) : dihX V X p = 0 := ite_eq_left h

theorem p23_measure_setSum_biUnion {ι : Type*} {s : Set ι} {f : ι → Set V3}
    (hs : s.Finite) (hmeas : ∀ i ∈ s, MeasurableSet (f i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → volume (f i ∩ f j) = 0)
    (hne : ∀ i ∈ s, volume (f i) ≠ ⊤) :
    setSum s (fun i => volume.real (f i)) = volume.real (⋃₀ (f '' s)) := by
  classical
  have hbU : (⋃ a ∈ s, f a) = ⋃ a ∈ hs.toFinset, f a := by ext; simp
  have hd : Set.Pairwise (↑hs.toFinset) (Function.onFun (AEDisjoint volume) f) :=
    fun i hi j hj hij => hpair i (hs.mem_toFinset.mp hi) j (hs.mem_toFinset.mp hj) hij
  have hm : ∀ b ∈ hs.toFinset, NullMeasurableSet (f b) volume :=
    fun b hb => (hmeas b (hs.mem_toFinset.mp hb)).nullMeasurableSet
  rw [setSum, dite_eq_left hs, Set.sUnion_image, hbU]
  show ∑ w ∈ hs.toFinset, (volume (f w)).toReal = (volume (⋃ a ∈ hs.toFinset, f a)).toReal
  rw [MeasureTheory.measure_biUnion_finset₀ hd hm,
    ENNReal.toReal_sum fun i hi => hne i (hs.mem_toFinset.mp hi)]

theorem p23_mem_affineSpan_triple (v0 v1 w z : V3) (c₂ c₃ : ℝ)
    (hz : z = v0 + c₂ • (v1 - v0) + c₃ • (w - v0)) :
    z ∈ (affineSpan ℝ ({v0, v1, w} : Set V3)) := by
  have h0 : v0 ∈ affineSpan ℝ ({v0, v1, w} : Set V3) := mem_affineSpan ℝ (by simp)
  have h1 : v1 ∈ affineSpan ℝ ({v0, v1, w} : Set V3) := mem_affineSpan ℝ (by simp)
  have h2 : w ∈ affineSpan ℝ ({v0, v1, w} : Set V3) := mem_affineSpan ℝ (by simp)
  have dsum : c₂ • (v1 - v0) + c₃ • (w - v0) ∈ (affineSpan ℝ ({v0, v1, w} : Set V3)).direction :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction h1 h0))
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction h2 h0))
  have hv := AffineSubspace.vadd_mem_of_mem_direction dsum h0
  rwa [vadd_eq_add, add_comm, ← add_assoc, ← hz] at hv

theorem p23_coplanar_affineSpan_triple (u v w : V3) :
    Coplanar ℝ ((affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) := by
  show Module.rank ℝ ↥((affineSpan ℝ ({u, v, w} : Set V3)).direction) ≤ 2
  rw [direction_affineSpan]
  exact _root_.coplanar_triple (k := ℝ) u v w

theorem p23_coplanar_affineSpan_null {T S : Set V3} (hS : Coplanar ℝ S)
    (hT : T ⊆ (affineSpan ℝ S : Set V3)) : volume T = 0 := by
  have hfin2 : Module.finrank ℝ (vectorSpan ℝ S) ≤ 2 :=
    (coplanar_iff_finrank_le_two (k := ℝ)).mp hS
  have hvs : (vectorSpan ℝ S : Submodule ℝ V3) ≠ ⊤ := fun htop => by
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin2
    omega
  exact measure_mono_null hT (Measure.addHaar_affineSubspace volume _ fun hE =>
    hvs (AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V3 V3 hE))

theorem p23_trunc_init_len (k : ℕ) (zl : List V3) (h : k + 1 ≤ zl.length) :
    initialSublist (truncateSimplex k zl) zl ∧ (truncateSimplex k zl).length = k + 1 := by
  have heps := @Classical.epsilon_spec _
    (fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl zl)
    ⟨zl.take (k + 1), List.length_take_of_le (by omega),
      ⟨zl.drop (k + 1), (List.take_append_drop (k + 1) zl).symm⟩⟩
  exact ⟨heps.2, heps.1⟩

theorem p23_edge_cell_k_ge_two (V : Set V3) (X : Set V3) (u0 u1 : V3)
    (hm : X ∈ mcellSet V) (hu0 : u0 ∈ VX V X) (hu1 : u1 ∈ VX V X) (hne : u0 ≠ u1) :
    2 ≤ (cellParams V X).1 := by
  obtain ⟨i, ul, hX, hbar⟩ := hm
  have hX4 : X = mcell (min i 4) V ul := by
    rcases Nat.lt_or_ge i 4 with hlt | hle
    · rw [hX, min_eq_left hlt.le]
    · rw [hX, min_eq_right hle, (MCELL_EXPLICIT i V ul).2.2.2.2 hle,
        (MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl]
  have hwit : (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧
      X = mcell (cellParams V X).1 V (cellParams V X).2 :=
    Classical.epsilon_spec
      (p := fun q : ℕ × List V3 => q.1 ≤ 4 ∧ barV V 3 q.2 ∧ X = mcell q.1 V q.2)
      ⟨(min i 4, ul), by omega, hbar, hX4⟩
  unfold VX at hu0 hu1
  by_cases hnull : nullSet X
  · simp [hnull] at hu0
  · simp only [hnull, ↓reduceIte] at hu0 hu1
    by_cases hk0 : (cellParams V X).1 = 0
    · simp [hk0] at hu0
    · simp only [hk0, ↓reduceIte] at hu0 hu1
      have h4 : (cellParams V X).2.length = 4 := hwit.2.1.1
      have hlen : (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).length
          = (cellParams V X).1 := by
        have := (p23_trunc_init_len ((cellParams V X).1 - 1) (cellParams V X).2 (by omega)).2
        omega
      rcases h : truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2 with _ | ⟨a, _ | ⟨b, t2⟩⟩
      · simp [h] at hu0
      · simp only [h, Finset.mem_coe, List.mem_toFinset, List.mem_singleton] at hu0 hu1
        exact absurd (hu0.trans hu1.symm) hne
      · rw [h] at hlen; simp at hlen; omega

/-! ## Voronoi cover of the edge interface -/

theorem grutoti_vor_cover (V : Set V3) (u0 u1 : V3) (hp : Packing V)
    (hs : saturated V) (hbar : barV V 1 [u0, u1]) :
    voronoiList V [u0, u1] =
      ⋃₀ {convexHull ℝ {omegaListN V vl 1, omegaListN V vl 2, omegaListN V vl 3} |
          vl ∈ {vl : List V3 | barV V 3 vl ∧ truncateSimplex 1 vl = [u0, u1]}} := by
  have h3mem : voronoiList V [u0, u1] =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc 1 (3 - 1)} ∪ voronoiList V vl) |
        vl ∈ {vl : List V3 | barV V 3 vl ∧ truncateSimplex 1 vl = [u0, u1]}} := by
    have h := GLTVHUM_lemma1 V [u0, u1] 1 hp hs (by norm_num) hbar
    have hmem : (3 : ℕ) ∈ _ := h ▸ (by simp : (3 : ℕ) ∈ (Finset.Icc 1 3 : Set ℕ))
    exact hmem.2
  have key : ∀ vl : List V3, barV V 3 vl →
      convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc 1 (3 - 1)} ∪ voronoiList V vl) =
        convexHull ℝ {omegaListN V vl 1, omegaListN V vl 2, omegaListN V vl 3} := by
    intro vl hb
    obtain ⟨a, hsingle, -, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V vl hp hs hb
    have homeg : omegaListN V vl 3 = a := by
      change closestPoint (voronoiList V (truncateSimplex 3 vl)) (omegaListN V vl 2) = a
      rw [TRUNCATE_SIMPLEX_REFL 3 vl hb.1, hsingle]
      exact CLOSEST_POINT_SING a (omegaListN V vl 2)
    congr 1; rw [hsingle, homeg]
    ext z; simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_Icc,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨i, ⟨hi1, hi2⟩, rfl⟩ | rfl)
      · have : i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl <;> simp
      · simp
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨1, by omega, rfl⟩
      · exact Or.inl ⟨2, by omega, rfl⟩
      · exact Or.inr rfl
  rw [h3mem]
  ext X; simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨_, ⟨vl, ⟨hb, htr⟩, rfl⟩, hX⟩
  · exact ⟨_, ⟨vl, ⟨hb, htr⟩, rfl⟩, key vl hb ▸ hX⟩
  · exact ⟨_, ⟨vl, ⟨hb, htr⟩, rfl⟩, (key vl hb).symm ▸ hX⟩

/-! ## B1–B4: Bisector hyperplane, midpoint bridge, critical radius, and cone -/

/-- The bisector hyperplane `(x - u0) · (u1 - u0) = d²/2`. -/
def p23Bis (u0 u1 : V3) : Set V3 :=
  {x | inner ℝ (x - u0) (u1 - u0) = dist u0 u1 ^ 2 / 2}

private theorem p23_dist_eq_bis (u0 u1 x : V3) :
    dist x u0 = dist x u1 ↔ x ∈ p23Bis u0 u1 := by
  have e0 : dist x u0 ^ 2 = ‖x - u0‖ ^ 2 := by rw [dist_eq_norm]
  have e1 : dist x u1 ^ 2 = ‖x - u0‖ ^ 2 - 2 * inner ℝ (x - u0) (u1 - u0) + ‖u1 - u0‖ ^ 2 := by
    rw [dist_eq_norm, show x - u1 = (x - u0) - (u1 - u0) by abel, norm_sub_sq_real]
  have hd : ‖u1 - u0‖ = dist u0 u1 := by rw [dist_comm, dist_eq_norm]
  rw [hd] at e1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, e0, e1]
  change _ ↔ inner ℝ (x - u0) (u1 - u0) = dist u0 u1 ^ 2 / 2
  constructor <;> intro h <;> linarith

private theorem p23_bis_closed (u0 u1 : V3) : IsClosed (p23Bis u0 u1) :=
  isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const) continuous_const

theorem p23_voronoiList_pair (V : Set V3) (u0 u1 : V3) :
    voronoiList V [u0, u1] = voronoiClosed V u0 ∩ voronoiClosed V u1 := by
  change ⋂₀ {voronoiClosed V v | v ∈ (([u0, u1] : List V3).toFinset : Set V3)} = _
  ext x; simp; grind

theorem p23_voronoiList_sub_bis (V : Set V3) (u0 u1 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) :
    voronoiList V [u0, u1] ⊆ p23Bis u0 u1 := fun x hx => by
  rw [p23_voronoiList_pair] at hx
  exact (p23_dist_eq_bis u0 u1 x).mp (le_antisymm (hx.1 u1 hu1) (hx.2 u0 hu0))

private theorem p23_midpoint_dists (u0 u1 : V3) :
    dist (u0 + (1 / 2 : ℝ) • (u1 - u0)) u0 = dist u0 u1 / 2 ∧
    dist (u0 + (1 / 2 : ℝ) • (u1 - u0)) u1 = dist u0 u1 / 2 := by
  have h1 : u0 + (1 / 2 : ℝ) • (u1 - u0) - u0 = (1 / 2 : ℝ) • (u1 - u0) := by module
  have h2 : u0 + (1 / 2 : ℝ) • (u1 - u0) - u1 = (1 / 2 : ℝ) • (u0 - u1) := by module
  simp only [dist_eq_norm, h1, h2, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), norm_sub_rev u1 u0]
  constructor <;> ring

private theorem p23_bisector_unbounded (u0 u1 : V3) (hne : u0 ≠ u1) :
    ¬ Bornology.IsBounded (p23Bis u0 u1) := by
  intro hb
  obtain ⟨K, hK⟩ := Metric.isBounded_iff.mp hb
  have hnz : (u1 - u0 : V3) ≠ 0 := sub_ne_zero.mpr hne.symm
  set N : Submodule ℝ V3 := Submodule.span ℝ {u1 - u0}
  have hrk : 0 < Module.finrank ℝ ↥Nᗮ := by
    have hdim := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℝ) (E := V3) N
    rw [finrank_span_singleton hnz, finrank_euclideanSpace_fin] at hdim
    omega
  obtain ⟨w, hw0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := ↥Nᗮ)).mp hrk
  have hwne : (w : V3) ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hwpos : 0 < ‖(w : V3)‖ := norm_pos_iff.mpr hwne
  have hwdot : inner ℝ (w : V3) (u1 - u0) = 0 :=
    (Submodule.mem_orthogonal' N (w : V3)).mp w.2 (u1 - u0) (Submodule.mem_span_singleton_self _)
  set p : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0)
  have hpm : p ∈ p23Bis u0 u1 :=
    (p23_dist_eq_bis u0 u1 p).mp ((p23_midpoint_dists u0 u1).1.trans (p23_midpoint_dists u0 u1).2.symm)
  set t : ℝ := (|K| + 1) / ‖(w : V3)‖
  have htpos : 0 < t := div_pos (by linarith [abs_nonneg K]) hwpos
  have hy : p + t • (w : V3) ∈ p23Bis u0 u1 := by
    show inner ℝ (p + t • (w : V3) - u0) (u1 - u0) = _
    rw [show p + t • (w : V3) - u0 = (p - u0) + t • (w : V3) by abel,
      inner_add_left, real_inner_smul_left, hpm, hwdot, mul_zero, add_zero]
  have hdist : dist p (p + t • (w : V3)) = |K| + 1 := by
    rw [dist_eq_norm, show p - (p + t • (w : V3)) = -(t • (w : V3)) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos htpos, div_mul_cancel₀ _ hwpos.ne']
  linarith [hK hpm hy, le_abs_self K]

private theorem p23_midpoint_dist_gt (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (_hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2) :
    ∀ w ∈ V, w ≠ u0 → w ≠ u1 →
      dist u0 u1 / 2 < dist (u0 + (1 / 2 : ℝ) • (u1 - u0)) w := by
  intro w hw hw0 hw1
  set d := dist u0 u1
  set p : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0)
  have hd8 : d ^ 2 < 8 := by
    rw [HL_2] at hhl
    nlinarith [dist_nonneg (x := u0) (y := u1), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have apol : 4 * dist p w ^ 2 = 2 * (dist w u0 ^ 2 + dist w u1 ^ 2) - d ^ 2 := by
    have h1 : (2 : ℝ) • (p - w) = (u0 - w) + (u1 - w) := by simp only [p]; module
    have h2 : u0 - u1 = (u0 - w) - (u1 - w) := by abel
    have hpar := parallelogram_law_with_norm ℝ (u0 - w) (u1 - w)
    rw [← h1, ← h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hpar
    simp only [dist_eq_norm, d, norm_sub_rev w u0, norm_sub_rev w u1]
    nlinarith [hpar]
  have hge0 : 2 ≤ dist w u0 := hp.dist_ge_two hw hu0 hw0
  have hge1 : 2 ≤ dist w u1 := hp.dist_ge_two hw hu1 hw1
  nlinarith [dist_nonneg (x := p) (y := w), dist_nonneg (x := u0) (y := u1)]

theorem p23_midpoint_mem_voronoiList (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2) :
    u0 + (1 / 2 : ℝ) • (u1 - u0) ∈ voronoiList V [u0, u1] := by
  obtain ⟨hpu0, hpu1⟩ := p23_midpoint_dists u0 u1
  have key := p23_midpoint_dist_gt V u0 u1 hp hu0 hu1 hne hhl
  rw [p23_voronoiList_pair]
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · by_cases hw0 : w = u0; · subst hw0; exact le_rfl
    by_cases hw1 : w = u1; · subst hw1; rw [hpu0, hpu1]
    rw [hpu0]; exact (key w hw hw0 hw1).le
  · by_cases hw0 : w = u0; · subst hw0; rw [hpu1, hpu0]
    by_cases hw1 : w = u1; · subst hw1; exact le_rfl
    rw [hpu1]; exact (key w hw hw0 hw1).le

theorem p23_bis_pythagoras (u0 u1 z : V3) (hz : z ∈ p23Bis u0 u1) :
    dist u0 z ^ 2 = ‖z - (u0 + (1 / 2 : ℝ) • (u1 - u0))‖ ^ 2 + (dist u0 u1 / 2) ^ 2 := by
  set p : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0)
  have hpn : p - u0 = (1 / 2 : ℝ) • (u1 - u0) := by simp only [p]; module
  have hd : ‖u1 - u0‖ = dist u0 u1 := by rw [dist_comm, dist_eq_norm]
  have h3 : ‖p - u0‖ = dist u0 u1 / 2 := by
    rw [hpn, norm_smul, Real.norm_of_nonneg (by norm_num), hd]; ring
  have h4 : inner ℝ (z - p) (p - u0) = 0 := by
    rw [hpn, real_inner_smul_right, show z - p = (z - u0) - (p - u0) by abel,
      inner_sub_left, hz, hpn, real_inner_smul_left, real_inner_self_eq_norm_sq, hd]
    ring
  rw [dist_comm, dist_eq_norm, show z - u0 = (z - p) + (p - u0) by abel,
    norm_add_sq_real, h4, h3]
  ring

theorem p23_finite_inter_ball (V : Set V3) (hp : Packing V) (v : V3) (r : ℝ) :
    (V ∩ Metric.ball v r).Finite := by
  have hp' : Packing ((fun x : V3 => x - v) '' V) := by
    rintro _ ⟨u, huV, rfl⟩ _ ⟨w, hwV, rfl⟩ hlt
    exact congrArg (· - v) (hp u huV w hwV (by simpa [dist_eq_norm] using hlt))
  refine ((Packing.finite_inter_ball hp' r).image (v + ·)).subset ?_
  rintro x ⟨hxV, hxb⟩
  exact ⟨x - v, ⟨Set.mem_image_of_mem _ hxV, by simpa [Metric.mem_ball, dist_eq_norm] using hxb⟩,
    by abel⟩

private theorem p23_region_exists_delta (V : Set V3) (u0 u1 : V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) :
    ∃ δ : ℝ, dist u0 u1 / 2 < δ ∧ ∀ y ∈ p23Bis u0 u1, dist u0 y < δ →
      y ∈ voronoiList V [u0, u1] := by
  set d := dist u0 u1
  set p : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0)
  have hdpos : 0 < d := dist_pos.mpr hne
  have hdp8 : d / 2 < 2 := by
    rw [HL_2] at hhl
    have : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  obtain ⟨hu0p, hu1p⟩ := p23_midpoint_dists u0 u1
  have hgt := p23_midpoint_dist_gt V u0 u1 hp hu0 hu1 hne hhl
  set A : Set V3 := (V ∩ Metric.ball p 8) \ {u0, u1}
  have hAfin : A.Finite := (p23_finite_inter_ball V hp p 8).sdiff
  have hAne : A.Nonempty := by
    set y0 : V3 := p + (4 / (d / 2)) • (u0 - p)
    have hy0 : dist p y0 = 4 := by
      have hn : ‖u0 - p‖ = d / 2 := by rw [← dist_eq_norm, dist_comm, hu0p]
      rw [dist_eq_norm, show p - y0 = -((4 / (d / 2)) • (u0 - p)) by simp only [y0]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hn]
      field_simp
    obtain ⟨z', hz'V, hz'd⟩ := hs y0
    have hz'8 : dist z' p < 8 := by rw [dist_comm]; linarith [dist_triangle p y0 z']
    have hz'0 : z' ≠ u0 := fun h => by
      subst h; linarith [dist_triangle p z' y0, dist_comm z' y0]
    have hz'1 : z' ≠ u1 := fun h => by
      subst h; linarith [dist_triangle p z' y0, dist_comm z' y0]
    exact ⟨z', ⟨hz'V, hz'8⟩, by simp [hz'0, hz'1]⟩
  obtain ⟨a', ha'A, hamin⟩ := Set.exists_min_image A (dist p) hAfin hAne
  have ha'ball : dist p a' < 8 := by rw [dist_comm]; exact ha'A.1.2
  have hapos : d / 2 < dist p a' :=
    hgt a' ha'A.1.1 (fun h => ha'A.2 (by simp [h])) (fun h => ha'A.2 (by simp [h]))
  set d0 := (dist p a' - d / 2) / 4 with hd0_def
  have hd00 : 0 < d0 := by rw [hd0_def]; linarith
  have hS' : ∀ x ∈ p23Bis u0 u1, dist p x < d0 → x ∈ voronoiList V [u0, u1] := by
    intro x hxb hxd
    have hdist : dist x u0 = dist x u1 := (p23_dist_eq_bis u0 u1 x).mpr hxb
    have hnear : ∀ w ∈ V, w ≠ u0 → w ≠ u1 → dist x u0 ≤ dist x w := fun w hw hw0 hw1 => by
      have hwge : dist p a' ≤ dist p w := by
        by_cases hwb : w ∈ Metric.ball p 8
        · exact hamin w ⟨⟨hw, hwb⟩, by simp [hw0, hw1]⟩
        · have : 8 ≤ dist p w := by
            rw [Metric.mem_ball, dist_comm, not_lt] at hwb; exact hwb
          linarith
      linarith [dist_triangle p x w, dist_triangle x p u0, dist_comm x p, hd0_def]
    rw [p23_voronoiList_pair]
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · by_cases hw0 : w = u0; · subst hw0; exact le_rfl
      by_cases hw1 : w = u1; · subst hw1; rw [hdist]
      exact hnear w hw hw0 hw1
    · rw [← hdist]
      by_cases hw0 : w = u0; · subst hw0; exact le_rfl
      by_cases hw1 : w = u1; · subst hw1; rw [hdist]
      exact hnear w hw hw0 hw1
  set S2 := p23Bis u0 u1 ∩ (Metric.ball p d0)ᶜ
  have hS2cl : IsClosed S2 := (p23_bis_closed u0 u1).inter Metric.isOpen_ball.isClosed_compl
  have hS2ne : S2.Nonempty := by
    by_contra hcon
    refine p23_bisector_unbounded u0 u1 hne
      ((Metric.isBounded_ball (x := p) (r := d0)).subset fun x hx => ?_)
    by_contra hx2; exact hcon ⟨x, hx, hx2⟩
  obtain ⟨z, ⟨hzbis, hzball⟩, hdz⟩ := hS2cl.exists_infDist_eq_dist hS2ne u0
  have hzp : z ≠ p := fun h => by
    subst h; exact hzball (Metric.mem_ball_self hd00)
  have hd2 : (d / 2) ^ 2 < dist u0 z ^ 2 := by
    rw [p23_bis_pythagoras u0 u1 z hzbis]
    have : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
    nlinarith
  refine ⟨dist u0 z, by nlinarith [dist_nonneg (x := u0) (y := z)], fun y hyb hlt => ?_⟩
  have hyin : y ∈ Metric.ball p d0 := by
    by_contra hyball
    have hle := Metric.infDist_le_dist_of_mem (s := S2) (x := u0) ⟨hyb, hyball⟩
    linarith
  exact hS' y hyb (by rw [dist_comm]; exact hyin)

theorem p23_region_exists_c (V : Set V3) (u0 u1 : V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      rconeGt u0 u1 c ⊆ Set.ofPred (affGeAlt {u0} (voronoiList V [u0, u1])) ∧
      rconeGt u0 u1 c ⊆ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2) := by
  obtain ⟨δ, hδcrit, hcrit⟩ := p23_region_exists_delta V u0 u1 hs hp hu0 hu1 hne hhl
  have hdpos : 0 < dist u0 u1 := dist_pos.mpr hne
  have hδ0 : 0 < δ := lt_of_le_of_lt (by positivity) hδcrit
  set b := dist u0 u1 / 2 / δ
  have hb0 : 0 < b := div_pos (by linarith) hδ0
  have hb1 : b < 1 := (div_lt_one hδ0).mpr hδcrit
  have hbincl : ∀ x ∈ rconeGt u0 u1 b, affGeAlt {u0} (voronoiList V [u0, u1]) x := by
    intro x hx
    rw [rconeGt, Set.mem_ofPred_eq, dist_comm u1 u0, ← inner_eq_dot] at hx
    have hx' : dist x u0 * (dist u0 u1 * b) < inner ℝ (x - u0) (u1 - u0) := by
      have : (WithLp.toLp 2 (u1.ofLp - u0.ofLp) : V3) = u1 - u0 := rfl
      rw [this] at hx; linarith
    have hxn : x ≠ u0 := fun h => by subst h; simp at hx'
    have ht0 : 0 < dist x u0 := dist_pos.mpr hxn
    set ww : V3 := (dist x u0)⁻¹ • (x - u0)
    have hwn : ‖ww‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), ← dist_eq_norm,
        inv_mul_cancel₀ ht0.ne']
    have hwx : x - u0 = dist x u0 • ww := by
      rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    have hwdot : dist u0 u1 * b < inner ℝ ww (u1 - u0) := by
      have : dist x u0 * (dist u0 u1 * b) < dist x u0 * inner ℝ ww (u1 - u0) := by
        rw [← real_inner_smul_left, ← hwx]; exact hx'
      exact lt_of_mul_lt_mul_left this ht0.le
    have hqpos : 0 < inner ℝ ww (u1 - u0) := lt_trans (mul_pos hdpos hb0) hwdot
    set s : ℝ := (dist u0 u1 ^ 2 / 2) / inner ℝ ww (u1 - u0)
    have hs0 : 0 < s := div_pos (by positivity) hqpos
    set y : V3 := u0 + s • ww
    have hywu : y - u0 = s • ww := by simp only [y]; abel
    have hybis : y ∈ p23Bis u0 u1 := by
      show inner ℝ (y - u0) (u1 - u0) = _
      rw [hywu, real_inner_smul_left]; exact div_mul_cancel₀ _ hqpos.ne'
    have hdy : dist u0 y = s := by
      rw [dist_comm, dist_eq_norm, hywu, norm_smul, Real.norm_of_nonneg hs0.le, hwn, mul_one]
    have hyne : y ≠ u0 := fun h => hs0.ne' (by rw [← hdy, h, dist_self])
    have hsδ : s < δ := by
      rw [div_lt_iff₀ hqpos]
      have : dist u0 u1 ^ 2 / 2 = dist u0 u1 * b * δ := by
        simp only [b]; field_simp
      rw [this]; linarith [mul_lt_mul_of_pos_right hwdot hδ0]
    have hyS : y ∈ voronoiList V [u0, u1] := hcrit y hybis (hdy ▸ hsδ)
    set hh : ℝ := dist x u0 / s
    have hh0 : 0 < hh := div_pos ht0 hs0
    have hxeq : x = (1 - hh) • u0 + hh • y := by
      have : x - u0 = hh • (y - u0) := by
        rw [hywu, smul_smul, div_mul_cancel₀ _ hs0.ne', hwx]
      rw [show x = u0 + (x - u0) by abel, this]; module
    have hfin : (({u0} ∪ {y} : Set V3)).Finite := by simp
    have htofin : hfin.toFinset = ({u0, y} : Finset V3) := by ext; simp [or_comm]
    have hnotmem : u0 ∉ ({y} : Finset V3) := by simp [hyne.symm]
    refine ⟨fun v => if v = u0 then 1 - hh else if v = y then hh else 0, {y},
      Set.finite_singleton y, by simpa using hyS, ?_, ?_, ?_⟩
    · rw [linCombo, dite_eq_left hfin, htofin, Finset.sum_insert hnotmem, Finset.sum_singleton]
      simpa [hyne] using hxeq
    · intro z hz; subst hz; simp [hyne, hh0.le]
    · rw [setSum, dite_eq_left hfin, htofin, Finset.sum_insert hnotmem, Finset.sum_singleton]
      simp [hyne]
  have hhl1 : hl [u0, u1] / Real.sqrt 2 < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr hhl
  refine ⟨max b (hl [u0, u1] / Real.sqrt 2), lt_max_of_lt_left hb0, max_lt hb1 hhl1,
    fun x hx => hbincl x (RCONE_GT_SUBSET u0 u1 b _ (le_max_left _ _) hx),
    fun x hx => RCONE_GT_SUBSET u0 u1 (hl [u0, u1] / Real.sqrt 2) _ (le_max_right _ _) hx⟩

end Kepler.Text
