module

public import Kepler.Text.Packing.Qzyzmjc.Qzyzmjc

/-!
# Kepler.Text.Packing.Qzyzmjc.Kizhltl

Open Voronoi cell kit, almost-everywhere disjoint finite-union volume
identities, and the `KIZHLTL1`/`KIZHLTL2`/`KIZHLTL4` ball-sum theorems.

HOL provenance: `packing/KIZHLTL.hl`.
-/

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Open Voronoi Cell Kit -/

/-- HOL `voronoi_open` (sphere.hl:304; pack1.hl:153). -/
def voronoiOpenP16 (V : Set V3) (v : V3) : Set V3 :=
  {x | ∀ w ∈ V, w ≠ v → dist x v < dist x w}

private theorem p16_voronoi_in_ball {V : Set V3} {x v : V3} (hsat : saturated V)
    (hx : x ∈ voronoiOpenP16 V v) : dist x v < 2 := by
  obtain ⟨y, hyV, hyd⟩ := hsat x
  by_cases hyv : y = v
  · exact hyv ▸ hyd
  · exact (hx y hyV hyv).trans hyd

private theorem p16_open_voronoi (v : V3) (V : Set V3) (hV : Packing V) (hs : saturated V) :
    IsOpen (voronoiOpenP16 V v) := by
  classical
  rw [Metric.isOpen_iff]
  rintro x₀ hx₀
  have hD : dist x₀ v < 2 := p16_voronoi_in_ball hs hx₀
  set F : Set V3 := (V ∩ Metric.ball v 4) \ {v}
  have hFfin : F.Finite := (hV.finite_inter_ball (‖v‖ + 4)).subset fun w ⟨⟨hwS, hwb⟩, _⟩ => by
    refine ⟨hwS, Metric.mem_ball.2 ?_⟩
    have htri := dist_triangle 0 v w
    rw [dist_zero_right]; rw [Metric.mem_ball, dist_comm] at hwb
    simp only [dist_zero_left] at htri; linarith
  have hmin : ∃ m : ℝ, 0 < m ∧ ∀ w ∈ F, dist x₀ v + m ≤ dist x₀ w := by
    by_cases hFe : F = ∅
    · exact ⟨1, one_pos, fun w hw => (hFe ▸ hw).elim⟩
    · have hne : hFfin.toFinset.Nonempty := by
        obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.mp hFe
        exact ⟨w, hFfin.mem_toFinset.mpr hw⟩
      have htne := hne.image (fun w => dist x₀ w - dist x₀ v)
      refine ⟨(hFfin.toFinset.image (fun w => dist x₀ w - dist x₀ v)).min' htne, ?_, ?_⟩
      · rcases Finset.mem_image.mp (Finset.min'_mem _ htne) with ⟨w₀, hw₀, hw₀eq⟩
        obtain ⟨⟨hwS, -⟩, hwv⟩ := hFfin.mem_toFinset.mp hw₀
        linarith [hx₀ w₀ hwS hwv]
      · intro w hw
        have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem (fun w => dist x₀ w - dist x₀ v)
          (hFfin.mem_toFinset.mpr hw))
        linarith
  obtain ⟨m, hmpos, hmle⟩ := hmin
  refine ⟨min (m / 3) ((2 - dist x₀ v) / 3), lt_min (by linarith) (by linarith), fun y hy w hwS hwv => ?_⟩
  rw [Metric.mem_ball] at hy
  have hy1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 := lt_of_lt_of_le hy (min_le_right _ _)
  by_cases hwF : w ∈ F
  · linarith [hmle w hwF, dist_triangle x₀ y w, dist_triangle y x₀ v, dist_comm x₀ y]
  · have hw4 : (4 : ℝ) ≤ dist v w := by
      by_contra hc
      exact hwF ⟨⟨hwS, Metric.mem_ball.2 (by rw [dist_comm]; linarith)⟩, hwv⟩
    linarith [dist_triangle v y w, dist_triangle y x₀ v, dist_comm v y]

private theorem p16_tie_not_interior {V : Set V3} {v w x : V3} {ε : ℝ}
    (hpack : Packing V) (hv : v ∈ V) (hwV : w ∈ V) (hwv : w ≠ v)
    (htie : dist x w = dist x v) (hball : Metric.ball x ε ⊆ voronoiClosed V v) (hε : 0 < ε) :
    False := by
  have hd2 : (2 : ℝ) ≤ ‖v - w‖ := by simpa [dist_eq_norm] using hpack.dist_ge_two hv hwV hwv.symm
  set s : ℝ := ε / (2 * ‖v - w‖ ^ 2)
  have spos : 0 < s := by positivity
  set z : V3 := x - s • (v - w)
  have hzball : z ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, show z - x = -(s • (v - w)) by simp only [z]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos spos, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v - w‖ ^ 2)]
    exact mul_lt_mul_of_pos_left (by nlinarith) hε
  have hle : ‖z - v‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
    have := hball hzball w hwV
    rw [dist_eq_norm, dist_eq_norm] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hkey : inner ℝ (x - v) (v - w) - inner ℝ (x - w) (v - w) = -‖v - w‖ ^ 2 := by
    rw [← inner_sub_left, show (x - v) - (x - w) = -(v - w) by abel,
      inner_neg_left, real_inner_self_eq_norm_sq]
  have hnormeq : ‖x - w‖ ^ 2 = ‖x - v‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, htie]
  have hzv : ‖z - v‖ ^ 2 = ‖x - v‖ ^ 2 - 2 * s * inner ℝ (x - v) (v - w) + s ^ 2 * ‖v - w‖ ^ 2 := by
    rw [show z - v = (x - v) - s • (v - w) by simp only [z]; abel, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hzw : ‖z - w‖ ^ 2 = ‖x - w‖ ^ 2 - 2 * s * inner ℝ (x - w) (v - w) + s ^ 2 * ‖v - w‖ ^ 2 := by
    rw [show z - w = (x - w) - s • (v - w) by simp only [z]; abel, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  nlinarith [mul_pos spos (show (0 : ℝ) < ‖v - w‖ ^ 2 by nlinarith)]

private theorem p16_volume_ball_lt_top (c : V3) (q : ℝ) : volume (Metric.ball c q) < ⊤ := by
  rw [EuclideanSpace.volume_ball_fin_three]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top

private theorem p16_measure_voronoi_closed_open (V : Set V3) (v : V3)
    (hpack : Packing V) (hsat : saturated V) (hv : v ∈ V) :
    volume.real (voronoiClosed V v) = volume.real (voronoiOpenP16 V v) := by
  have hsub : voronoiOpenP16 V v ⊆ voronoiClosed V v := fun x hx w hw => by
    by_cases h : w = v
    · subst h; simp
    · exact (hx w hw h).le
  have hmeasO : MeasurableSet (voronoiOpenP16 V v) := (p16_open_voronoi v V hpack hsat).measurableSet
  have hclos : IsClosed (voronoiClosed V v) := CLOSED_VORONOI_CLOSED V v
  have hint : interior (voronoiClosed V v) ⊆ voronoiOpenP16 V v := fun x hx w hw hwv => by
    by_contra hcon
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    exact p16_tie_not_interior hpack hv hw hwv
      (le_antisymm (not_lt.mp hcon) (interior_subset hx w hw)) (hball.trans interior_subset) hε
  have hnull : volume (voronoiClosed V v \ voronoiOpenP16 V v) = 0 :=
    measure_mono_null (by
      rw [hclos.frontier_eq]; exact fun x ⟨hx1, hx2⟩ => ⟨hx1, fun hm => hx2 (hint hm)⟩)
      (Convex.addHaar_frontier volume (CONVEX_VORONOI_CLOSED V v))
  have hltO : volume (voronoiOpenP16 V v) < ⊤ :=
    (measure_mono (hsub.trans (VORONOI_BALL2 V v hsat))).trans_lt (p16_volume_ball_lt_top v 2)
  have hadd := measure_union_add_inter (μ := volume) (voronoiClosed V v \ voronoiOpenP16 V v) hmeasO
  rw [Set.sdiff_union_of_subset hsub, Set.sdiff_inter_self, measure_empty, add_zero, hnull,
    zero_add] at hadd
  simp only [Measure.real_def, hadd]

/-! ## a.e.-disjoint finite unions & hyperplane nullity -/

private theorem p16_ae_biUnion {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Set V3)
    (hm : ∀ i ∈ s, MeasurableSet (f i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → volume (f i ∩ f j) = 0) :
    volume (⋃ i ∈ s, f i) = ∑ i ∈ s, volume (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hms : MeasurableSet (⋃ j ∈ s, f j) :=
      MeasurableSet.biUnion s.countable_toSet fun j hj => hm j (Finset.mem_insert_of_mem hj)
    have hnull : volume (f i ∩ ⋃ j ∈ s, f j) = 0 := by
      rw [Set.inter_iUnion₂, show (⋃ j ∈ s, f i ∩ f j) = ⋃ j ∈ (s : Set ι), (f i ∩ f j) from rfl,
        measure_biUnion_null_iff s.countable_toSet]
      exact fun j hj => hpair i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun hc => hi (hc ▸ hj))
    have hadd := measure_union_add_inter (μ := volume) (f i) hms
    rw [hnull, add_zero] at hadd
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, hadd,
      ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk hjk => hpair j (Finset.mem_insert_of_mem hj) k
          (Finset.mem_insert_of_mem hk) hjk)]

private theorem p16_measure_setSum_image {α : Type} {S : Set α} (hS : S.Finite) (g : α → Set V3)
    (hm : ∀ t ∈ S, MeasurableSet (g t))
    (hginj : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b)
    (hd : ∀ a ∈ S, ∀ b ∈ S, g a ≠ g b → volume (g a ∩ g b) = 0)
    (htop : ∀ t ∈ S, volume (g t) ≠ ⊤) :
    volume.real (⋃₀ (g '' S)) = setSum S (fun t => volume.real (g t)) := by
  classical
  simp only [setSum, hS, ↓reduceDIte]
  rw [show ⋃₀ (g '' S) = ⋃ t ∈ hS.toFinset, g t by ext x; simp]
  have hae := p16_ae_biUnion hS.toFinset g
    (fun t ht => hm t (hS.mem_toFinset.mp ht))
    (fun a ha b hb hne => hd a (hS.mem_toFinset.mp ha) b (hS.mem_toFinset.mp hb)
      (fun hc => hne (hginj a (hS.mem_toFinset.mp ha) b (hS.mem_toFinset.mp hb) hc)))
  simpa only [Measure.real_def, hae] using
    ENNReal.toReal_sum (fun t ht => htop t (hS.mem_toFinset.mp ht))

private theorem p16_closed_voronoi_inter_null (V : Set V3) {s t : V3}
    (hs : s ∈ V) (ht : t ∈ V) (hne : s ≠ t) :
    volume (voronoiClosed V s ∩ voronoiClosed V t) = 0 := by
  set a : V3 := t - s
  set b : ℝ := (‖t‖ ^ 2 - ‖s‖ ^ 2) / 2
  have ha : a ≠ 0 := sub_ne_zero.mpr hne.symm
  have haa : (inner ℝ a a : ℝ) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  set p : V3 := (b / inner ℝ a a) • a
  have hpin : inner ℝ p a = b := by
    simp only [p, real_inner_smul_left, div_mul_cancel₀ b haa]
  set H : AffineSubspace ℝ V3 := AffineSubspace.mk' p (Submodule.span ℝ {a})ᗮ
  have hcoe : (H : Set V3) = {x : V3 | inner ℝ x a = b} := by
    ext x; simp only [H, SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_orthogonal,
      vsub_eq_sub, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have := hx a (Submodule.subset_span rfl)
      rw [inner_sub_right, real_inner_comm x a, real_inner_comm p a, hpin] at this; linarith
    · intro hx u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [real_inner_smul_left, inner_sub_right, real_inner_comm x a, real_inner_comm p a,
        hx, hpin, sub_self, mul_zero]
  have hneTop : H ≠ ⊤ := fun h => by
    have hx : p + a ∈ (H : Set V3) := h ▸ trivial
    rw [hcoe, Set.mem_ofPred_eq, inner_add_left, hpin] at hx; exact haa (by linarith)
  refine measure_mono_null (fun x ⟨hx1, hx2⟩ => ?_)
    (hcoe ▸ Measure.addHaar_affineSubspace volume H hneTop)
  have hsq : ‖x - s‖ ^ 2 = ‖x - t‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, le_antisymm (hx1 t ht) (hx2 s hs)]
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsq
  simp only [a, b, Set.mem_ofPred_eq, inner_sub_right]; linarith

private theorem p16_mcell_cap4 (V : Set V3) (ul : List V3) (i : ℕ) :
    mcell i V ul = mcell (min i 4) V ul := by
  rcases lt_or_ge i 4 with h | h
  · rw [min_eq_left h.le]
  · rw [min_eq_right h, (MCELL_EXPLICIT i V ul).2.2.2.2 h, ← (MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl]

private theorem p16_setSumCongr {α : Type*} {s : Set α} {f g : α → ℝ}
    (h : ∀ a ∈ s, f a = g a) : setSum s f = setSum s g := by
  classical
  by_cases hs : s.Finite
  · simp only [setSum, hs, ↓reduceDIte]
    exact Finset.sum_congr rfl fun a ha => h a (hs.mem_toFinset.mp ha)
  · simp only [setSum, hs, ↓reduceDIte]

/-! ## `KIZHLTL1` -/

/-- HOL `KIZHLTL1` (KIZHLTL.hl:46-279). -/
theorem KIZHLTL1 : ∀ V : Set V3, ∃ c : ℝ, ∀ r : ℝ, saturated V → Packing V →
    1 ≤ r →
    setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} volume.real +
        c * r ^ 2 ≤
      setSum (V ∩ Metric.ball 0 r) (fun u => volume.real (voronoiOpenP16 V u)) := by
  intro V
  by_cases hmain : saturated V ∧ Packing V
  · obtain ⟨hs, hp⟩ := hmain
    refine ⟨-((24 : ℝ) / 3) * Real.pi, fun r _ _ hr => ?_⟩
    classical
    have hr0 : (0 : ℝ) ≤ r := by linarith
    set S : Set (Set V3) := {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
    have hSfin : S.Finite := FINITE_MCELL_SET_LEMMA V r hp hs
    have hmeas : ∀ X ∈ S, MeasurableSet X := fun X hX => by
      obtain ⟨i, ul, rfl, hb⟩ := hX.2; exact MEASURABLE_MCELL V ul i hs hp hb
    have hpair : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → volume (s ∩ t) = 0 := fun s hs' t ht' hne => by
      obtain ⟨i, ul, rfl, hb⟩ := hs'.2
      obtain ⟨i', ul', rfl, hb'⟩ := ht'.2
      by_contra hnn
      have hm : ∀ k : ℕ, min k 4 ∈ ({0, 1, 2, 3, 4} : Set ℕ) := fun k => by
        rcases Nat.lt_or_ge k 4 with h4 | h4
        · rw [min_eq_left h4.le]; simp; omega
        · rw [min_eq_right h4]; simp
      have hv : ¬nullSet (mcell (min i 4) V ul ∩ mcell (min i' 4) V ul') := by
        rw [← p16_mcell_cap4, ← p16_mcell_cap4]; exact hnn
      obtain ⟨_, heq⟩ := AJRIPQN V ul ul' (min i 4) (min i' 4) hs hp hb hb' (hm i) (hm i') hv
      exact hne (by rw [p16_mcell_cap4 V ul i, p16_mcell_cap4 V ul' i', heq])
    have hstepA : setSum S volume.real = volume.real (⋃₀ S) := by
      have h := p16_measure_setSum_image hSfin id hmeas (fun _ _ _ _ h => h) hpair
        (fun X hX => ((measure_mono hX.1).trans_lt (p16_volume_ball_lt_top 0 r)).ne)
      simpa using h.symm
    have hD1 : setSum S volume.real ≤ volume.real (Metric.ball (0 : V3) r) :=
      hstepA ▸ ENNReal.toReal_mono (p16_volume_ball_lt_top 0 r).ne
        (measure_mono fun x ⟨X, hX, hxX⟩ => hX.1 hxX)
    have hA : (V ∩ Metric.ball 0 r).Finite := hp.finite_inter_ball r
    have hC0 : setSum (V ∩ Metric.ball 0 r) (fun u => volume.real (voronoiOpenP16 V u)) =
        setSum (V ∩ Metric.ball 0 r) (fun u => volume.real (voronoiClosed V u)) :=
      p16_setSumCongr fun u hu => (p16_measure_voronoi_closed_open V u hp hs hu.1).symm
    have hC1 : volume.real (⋃₀ ((fun u => voronoiClosed V u) '' (V ∩ Metric.ball 0 r))) =
        setSum (V ∩ Metric.ball 0 r) (fun u => volume.real (voronoiClosed V u)) :=
      p16_measure_setSum_image hA (voronoiClosed V)
        (fun t _ => (CLOSED_VORONOI_CLOSED V t).measurableSet)
        (fun a ha b _ hab => by
          have hm : a ∈ voronoiClosed V b := by
            rw [← hab]; exact fun w _ => by rw [dist_self]; exact dist_nonneg
          exact dist_eq_zero.mp (le_antisymm (by simpa using hm a ha.1) dist_nonneg))
        (fun a ha b hb hne => p16_closed_voronoi_inter_null V ha.1 hb.1 fun hc => hne (hc ▸ rfl))
        (fun t _ => ((measure_mono (VORONOI_BALL2 V t hs)).trans_lt
          (p16_volume_ball_lt_top t 2)).ne)
    have hC2sub : Metric.ball (0 : V3) (r - 2) ⊆
        ⋃₀ ((fun u => voronoiClosed V u) '' (V ∩ Metric.ball 0 r)) := fun x hx => by
      obtain ⟨v, hvV, hxv⟩ := TIWWFYQ V x hp hs
      obtain ⟨y, hyV, hyd⟩ := hs x
      refine ⟨voronoiClosed V v, ⟨v, ⟨hvV, Metric.mem_ball.2 ?_⟩, rfl⟩, hxv⟩
      linarith [Metric.mem_ball.1 hx, hxv y hyV, dist_triangle v x 0, dist_comm v x]
    have hC2sub' : ⋃₀ ((fun u => voronoiClosed V u) '' (V ∩ Metric.ball 0 r)) ⊆
        Metric.ball (0 : V3) (r + 2) := by
      rintro x ⟨_, ⟨u, hu, rfl⟩, hxY⟩
      obtain ⟨y, hyV, hyd⟩ := hs x
      exact Metric.mem_ball.2 (by
        linarith [Metric.mem_ball.1 hu.2, hxY y hyV, dist_triangle 0 u x,
          dist_comm u x, dist_comm u 0, dist_comm x 0])
    have hC2top : volume (⋃₀ ((fun u => voronoiClosed V u) '' (V ∩ Metric.ball 0 r))) ≠ ⊤ :=
      ((measure_mono hC2sub').trans_lt (p16_volume_ball_lt_top 0 (r + 2))).ne
    have hC2 : volume.real (Metric.ball (0 : V3) (r - 2)) ≤
        volume.real (⋃₀ ((fun u => voronoiClosed V u) '' (V ∩ Metric.ball 0 r))) :=
      ENNReal.toReal_mono hC2top (measure_mono hC2sub)
    rw [hC0, ← hC1]
    rcases lt_or_ge r 6 with h6 | h6
    · have hmono : Real.pi * r ^ 3 ≤ 6 * Real.pi * r ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (show (0:ℝ) ≤ 6 - r by linarith)) (sq_nonneg r)]
      rw [p16_volume_ball_real hr0] at hD1
      linarith [measureReal_nonneg (μ := volume)
        (s := ⋃₀ ((fun u => voronoiClosed V u) '' (V ∩ Metric.ball 0 r)))]
    · rw [p16_volume_ball_real hr0] at hD1
      rw [p16_volume_ball_real (by linarith : (0 : ℝ) ≤ r - 2)] at hC2
      have hexp : (r - 2) ^ 3 = r ^ 3 - 6 * r ^ 2 + 12 * r - 8 := by ring
      rw [hexp] at hC2
      nlinarith [Real.pi_pos]
  · exact ⟨0, fun _ hs' hp' _ => absurd ⟨hs', hp'⟩ hmain⟩

/-! ## `setSum` & Constant Helpers for `KIZHLTL2` / `KIZHLTL4` -/

private theorem p16_setSum_mono {α : Type*} {s : Set α} (hs : s.Finite) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a ≤ g a) : setSum s f ≤ setSum s g := by
  simp only [setSum, hs, ↓reduceDIte]
  exact Finset.sum_le_sum fun a ha => h a (hs.mem_toFinset.mp ha)

private theorem p16_setSum_le_of_subset {α : Type*} {s t : Set α} (hs : s.Finite)
    (ht : t.Finite) (hsub : s ⊆ t) (f : α → ℝ) (hnn : ∀ a ∈ t, 0 ≤ f a) :
    setSum s f ≤ setSum t f := by
  simp only [setSum, hs, ht, ↓reduceDIte]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => ht.mem_toFinset.mpr (hsub (hs.mem_toFinset.mp ha)))
    (fun a ha _ => hnn a (ht.mem_toFinset.mp ha))

private theorem p16_sol_nonneg (x : V3) (C : Set V3) : 0 ≤ sol x C := by
  unfold sol; split
  · rename_i h
    exact div_nonneg (mul_nonneg (by norm_num) measureReal_nonneg)
      (pow_nonneg (Classical.choose_spec h).1.le 3)
  · exact le_rfl

private theorem p16_setSum_const {α : Type*} {s : Set α} (hs : s.Finite) (c : ℝ) :
    setSum s (fun _ => c) = (Nat.card s : ℝ) * c := by
  simp only [setSum, hs, ↓reduceDIte, Finset.sum_const, nsmul_eq_mul,
    Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card s hs]

private theorem p16_setSum_fubini {α β : Type*} {B : Set α} {A : Set β}
    (hB : B.Finite) (hA : A.Finite) (f : α → β → ℝ) :
    setSum B (fun X => setSum A (fun u => f X u)) =
      setSum A (fun u => setSum B (fun X => f X u)) := by
  simp only [setSum, hB, hA, ↓reduceDIte]; exact Finset.sum_comm

private theorem p16_setSum_filter {α : Type*} {A : Set α} (hA : A.Finite)
    (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    setSum {u | u ∈ A ∧ P u} f = setSum A (fun u => if P u then f u else 0) := by
  have hfin : ({u | u ∈ A ∧ P u} : Set α).Finite := hA.subset fun _ hu => hu.1
  simp only [setSum, hfin, hA, ↓reduceDIte]
  rw [show hfin.toFinset = hA.toFinset.filter P by ext; simp, Finset.sum_filter]

private theorem p16_setSum_superset_eq {α : Type*} {s t : Set α} (hs : s.Finite)
    (ht : t.Finite) (hsub : s ⊆ t) (f : α → ℝ) (hz : ∀ a ∈ t, a ∉ s → f a = 0) :
    setSum s f = setSum t f := by
  simp only [setSum, hs, ht, ↓reduceDIte]
  exact Finset.sum_subset (fun a ha => ht.mem_toFinset.mpr (hsub (hs.mem_toFinset.mp ha)))
    fun a ha hns => hz a (ht.mem_toFinset.mp ha) (fun hc => hns (hs.mem_toFinset.mpr hc))

private theorem p16_setSum_lmull {α : Type*} {s : Set α} (hs : s.Finite) (c : ℝ) (f : α → ℝ) :
    setSum s (fun x => c * f x) = c * setSum s f := by
  simp only [setSum, hs, ↓reduceDIte, Finset.mul_sum]

private theorem p16_setSum_prod {A U : Set V3} (hA : A.Finite) (hU : U.Finite) (F : V3 × V3 → ℝ) :
    setSum (A ×ˢ U) F = setSum A (fun u => setSum U (fun v => F (u, v))) := by
  simp only [setSum, hA.prod hU, hA, hU, ↓reduceDIte, ← Set.Finite.toFinset_prod hA hU]
  exact Finset.sum_product _ _ _

private theorem p16_vx_finite (V X : Set V3) : (VX V X).Finite := by
  unfold VX; split
  · exact Set.finite_empty
  · simp only []; split
    · exact Set.finite_empty
    · exact Set.Finite.ofFinset
        (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset (by simp [setOfList])

private theorem p16_vx_sub {V : Set V3} (hs : saturated V) (hp : Packing V)
    {X : Set V3} (hm : X ∈ mcellSet V) : VX V X ⊆ V ∩ X := fun z hz => by
  obtain ⟨i, ul, hXm, hb⟩ := hm
  by_cases hnull : nullSet X
  · simp [VX, hnull] at hz
  · rwa [@HDTFNFZ V ul i z X hs hp hb hXm hnull] at hz

private theorem p16_tau0_pos : 0 < tau0 := by
  have hcos2 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show (2 : ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five, div_pow]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hsqrt5 : Real.sqrt 5 < 7 / 3 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have hkey : Real.arccos (1 / 3) < 2 * Real.pi / 5 := calc
    Real.arccos (1 / 3) < Real.arccos (Real.cos (2 * Real.pi / 5)) :=
      Real.arccos_lt_arccos (Real.neg_one_le_cos _) (by linarith) (by norm_num)
    _ = 2 * Real.pi / 5 := Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  unfold tau0 sol0; linarith

private theorem p16_mm1_nonneg : 0 ≤ mm1 := by
  have hsol0 : 0 ≤ sol0 := by
    have h1 := Real.arccos_le_arccos (show (1 / 3 : ℝ) ≤ 1 / 2 by norm_num)
    rw [Real.arccos_eq_of_eq_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      Real.cos_pi_div_three.symm] at h1
    unfold sol0; linarith
  exact div_nonneg (mul_nonneg hsol0 (Real.sqrt_nonneg 8)) p16_tau0_pos.le

private theorem p16_mm2_nonneg : 0 ≤ mm2 := by
  have hs0 : 0 ≤ Real.sin (Real.pi / 9) :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).le
  have hval : Real.sqrt 3 / 2 = 3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3 := by
    rw [← Real.sin_pi_div_three, show Real.pi / 3 = 3 * (Real.pi / 9) by ring, Real.sin_three_mul]
  have hsq3 : (23 : ℝ) / 27 < Real.sqrt 3 / 2 := by
    have h46 := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ ((46 : ℝ) / 27) ^ 2) (by norm_num : ((46 : ℝ) / 27) ^ 2 < 3)
    rw [Real.sqrt_sq (by norm_num)] at h46; linarith
  have hge : (1 : ℝ) / 3 ≤ Real.sin (Real.pi / 9) := by
    by_contra hcon
    set s := Real.sin (Real.pi / 9)
    have hs1 : s < 1 / 3 := lt_of_not_ge hcon
    have hfac : 23 / 27 - (3 * s - 4 * s ^ 3) = (1 / 3 - s) * (3 - 4 * (s ^ 2 + s / 3 + 1 / 9)) := by ring
    have hpos2 : 0 < (1 / 3 - s) * (3 - 4 * (s ^ 2 + s / 3 + 1 / 9)) :=
      mul_pos (by linarith) (by nlinarith)
    linarith
  have hkey : 7 * Real.pi / 18 ≤ Real.arccos (1 / 3) := by
    have h1 := Real.arccos_le_arccos (show (1 : ℝ) / 3 ≤ Real.cos (7 * Real.pi / 18) by
      rw [show 7 * Real.pi / 18 = Real.pi / 2 - Real.pi / 9 by ring, Real.cos_pi_div_two_sub]; exact hge)
    rwa [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
  unfold mm2 sol0
  exact div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg 2)) (by linarith [p16_tau0_pos])

/-! ## `KIZHLTL2` -/

/-- HOL `KIZHLTL2` (KIZHLTL.hl:285-527). -/
theorem KIZHLTL2 : ∀ V : Set V3, ∃ c : ℝ, ∀ r : ℝ, saturated V → Packing V →
    1 ≤ r →
    ((Nat.card ((V ∩ Metric.ball 0 r : Set V3)) : ℕ) : ℝ) * 8 * mm1 + c * r ^ 2 ≤
      (2 * mm1 / Real.pi) *
        setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} (totalSolid V) := by
  intro V
  by_cases hmain : saturated V ∧ Packing V
  · obtain ⟨hs, hp⟩ := hmain
    obtain ⟨C, hCB⟩ := PACKING_BALL_BOUNDARY V 0 0 8 hp
    refine ⟨(2 * mm1 / Real.pi) * (4 * Real.pi) * (-C), fun r _ _ hr => ?_⟩
    classical
    set B : Set (Set V3) := {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
    have hBfin : B.Finite := FINITE_MCELL_SET_LEMMA V r hp hs
    have hA1fin : (V ∩ Metric.ball 0 r).Finite := hp.finite_inter_ball r
    have hA2fin : (V ∩ Metric.ball 0 (r - 8)).Finite := hp.finite_inter_ball (r - 8)
    have hA2sub : V ∩ Metric.ball 0 (r - 8) ⊆ V ∩ Metric.ball 0 r := fun u hu =>
      ⟨hu.1, Metric.mem_ball.2 (by linarith [Metric.mem_ball.1 hu.2])⟩
    have hcard : ((Nat.card ↑(V ∩ Metric.ball 0 r) - Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) : ℕ) : ℝ) ≤
        C * r ^ 2 := by
      have hdiff : Nat.card ↑(V ∩ Metric.ball 0 r) - Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) =
          Nat.card ↑((V ∩ Metric.ball 0 r) \ (V ∩ Metric.ball 0 (r - 8))) := by
        have hsd := hA1fin.sdiff (t := V ∩ Metric.ball 0 (r - 8))
        have hsubF : hA2fin.toFinset ⊆ hA1fin.toFinset := fun a ha =>
          hA1fin.mem_toFinset.mpr (hA2sub (hA2fin.mem_toFinset.mp ha))
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
          Set.ncard_eq_toFinset_card _ hA1fin, Set.ncard_eq_toFinset_card _ hA2fin,
          Set.ncard_eq_toFinset_card _ hsd, Set.Finite.toFinset_sdiff hA1fin hA2fin hsd,
          Finset.card_sdiff, Finset.inter_comm, Finset.inter_eq_right.mpr hsubF]
      rw [hdiff]; simpa using hCB r hr
    have e8set : ∀ u ∈ V ∩ Metric.ball 0 (r - 8),
        {X : Set V3 | X ∈ B ∧ u ∈ VX V X} = {X : Set V3 | X ∈ mcellSet V ∧ u ∈ VX V X} := by
      intro u hu; ext X; constructor
      · rintro ⟨hXB, huX⟩; exact ⟨hXB.2, huX⟩
      · rintro ⟨hXm, huX⟩
        refine ⟨⟨fun z hz => ?_, hXm⟩, huX⟩
        obtain ⟨p, hp4⟩ := MCELL_SUBSET_BALL_4 V X hp hs hXm
        exact Metric.mem_ball.2 (by
          linarith [Metric.mem_ball.1 (hp4 (p16_vx_sub hs hp hXm huX).2),
            Metric.mem_ball.1 (hp4 hz), Metric.mem_ball.1 hu.2,
            dist_triangle 0 u z, dist_triangle u p z, dist_comm u 0, dist_comm z 0, dist_comm p z])
    have hchain : ((Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) : ℕ) : ℝ) * (4 * Real.pi) ≤
        setSum B (totalSolid V) := by
      rw [← p16_setSum_const hA2fin (4 * Real.pi)]
      calc setSum (V ∩ Metric.ball 0 (r - 8)) (fun _ => 4 * Real.pi)
          = setSum (V ∩ Metric.ball 0 (r - 8))
              (fun u => setSum {X : Set V3 | X ∈ B ∧ u ∈ VX V X} (fun X => sol u X)) :=
            p16_setSumCongr fun u hu => by rw [e8set u hu, QZYZMJC V u hs hp hu.1]
        _ = setSum (V ∩ Metric.ball 0 (r - 8))
              (fun u => setSum B (fun X => if u ∈ VX V X then sol u X else 0)) :=
            p16_setSumCongr fun u _ => p16_setSum_filter hBfin _ _
        _ = setSum B (fun X => setSum (V ∩ Metric.ball 0 (r - 8))
              (fun u => if u ∈ VX V X then sol u X else 0)) :=
            (p16_setSum_fubini hBfin hA2fin _).symm
        _ = setSum B (fun X => setSum {u : V3 | u ∈ V ∩ Metric.ball 0 (r - 8) ∧ u ∈ VX V X}
              (fun u => sol u X)) :=
            p16_setSumCongr fun X _ => (p16_setSum_filter hA2fin _ _).symm
        _ ≤ setSum B (totalSolid V) :=
            p16_setSum_mono hBfin _ _ fun X _ => p16_setSum_le_of_subset
              (s := {u : V3 | u ∈ V ∩ Metric.ball 0 (r - 8) ∧ u ∈ VX V X})
              (hA2fin.subset fun _ hu => hu.1) (p16_vx_finite V X) (fun _ hu => hu.2)
              _ (fun u _ => p16_sol_nonneg u X)
    have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hmm1 : 0 ≤ mm1 := p16_mm1_nonneg
    have hN2N1 : Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) ≤ Nat.card ↑(V ∩ Metric.ball 0 r) := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]; exact Set.ncard_le_ncard hA2sub hA1fin
    rw [Nat.cast_sub hN2N1] at hcard
    have hkeyeq : (2 * mm1 / Real.pi) * (4 * Real.pi) = 8 * mm1 := by field_simp; ring
    have h1 := mul_le_mul_of_nonneg_left hchain
      (div_nonneg (show (0 : ℝ) ≤ 2 * mm1 by linarith) Real.pi_pos.le)
    have h2 : (2 * mm1 / Real.pi) * (((Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) : ℕ) : ℝ) * (4 * Real.pi)) =
        ((Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) : ℕ) : ℝ) * 8 * mm1 := by field_simp; ring
    rw [h2] at h1
    rw [hkeyeq]
    nlinarith [mul_le_mul_of_nonneg_right (show ((Nat.card ↑(V ∩ Metric.ball 0 r) : ℕ) : ℝ) ≤
      ((Nat.card ↑(V ∩ Metric.ball 0 (r - 8)) : ℕ) : ℝ) + C * r ^ 2 by linarith)
      (show (0 : ℝ) ≤ 8 * mm1 by linarith)]
  · exact ⟨0, fun _ hs' hp' _ => absurd ⟨hs', hp'⟩ hmain⟩

/-! ## `KIZHLTL4` -/

private theorem p16_epsilon_pair {e : Set V3} (h : ∃ p : V3 × V3, e = {p.1, p.2}) :
    {(Classical.epsilon fun w : V3 × V3 => e = {w.1, w.2}).1,
      (Classical.epsilon fun w : V3 × V3 => e = {w.1, w.2}).2} = e :=
  (Classical.epsilon_spec_aux inferInstance (fun w : V3 × V3 => e = {w.1, w.2}) h).symm

private noncomputable def p16_gammaE (V X : Set V3) (f : ℝ → ℝ) (e : Set V3) : ℝ :=
  if e ∈ edgeX V X then
    dihX V X ((Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}).1,
      (Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}).2) *
      f (hl [(Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}).1,
        (Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}).2])
  else 0

private theorem p16_radV_pair (u v : V3) : radV {u, v} = hl [u, v] := by
  unfold hl; congr 1; ext; simp [setOfList]

/-- HOL `KIZHLTL4` (KIZHLTL.hl:533-1032). -/
theorem KIZHLTL4 : ∀ V : Set V3, ∃ c : ℝ, ∀ r : ℝ, saturated V → Packing V →
    1 ≤ r →
    (8 * mm2 / Real.pi) *
        setSum {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
          (fun X => setSum (edgeX V X) fun e =>
            let q := Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}
            if {q.1, q.2} ∈ edgeX V X then
              dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2])
            else 0)
      + c * r ^ 2 ≤
      8 * mm2 * setSum (V ∩ Metric.ball 0 r)
        (fun u => setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
          (fun v => lmfun (hl [u, v]))) := by
  intro V
  by_cases hmain : saturated V ∧ Packing V
  · obtain ⟨hs, hp⟩ := hmain
    refine ⟨0, fun r _ _ _ => ?_⟩
    classical
    set S1 : Set (Set V3) := {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
    set V1 : Set V3 := V ∩ Metric.ball 0 r
    set T1 : Set (Set V3) := {e : Set V3 | ∃ u ∈ V1, ∃ v ∈ V1, e = {u, v}}
    set T2 : Set (Set V3) :=
      {e : Set V3 | ∃ m ∈ V1, ∃ n ∈ V1, m ≠ n ∧ dist m n ≤ 2 * h0 ∧ e = {m, n}}
    have hS1fin : S1.Finite := FINITE_MCELL_SET_LEMMA V r hp hs
    have hV1fin : V1.Finite := hp.finite_inter_ball r
    have hT1fin : T1.Finite := FINITE_SET_PRODUCT_KY_LEMMA V1 hV1fin
    have hT2sub : T2 ⊆ T1 := fun _ ⟨m, hm, n, hn, _, _, hme⟩ => ⟨m, hm, n, hn, hme⟩
    have hT2fin : T2.Finite := hT1fin.subset hT2sub
    have hEsubT1 : ∀ X ∈ S1, ∀ e ∈ edgeX V X, e ∈ T1 := fun X hX e ⟨u, v, huv, hu, hv, _⟩ => by
      have huVX := p16_vx_sub hs hp hX.2 hu
      have hvVX := p16_vx_sub hs hp hX.2 hv
      exact ⟨u, ⟨huVX.1, hX.1 huVX.2⟩, v, ⟨hvVX.1, hX.1 hvVX.2⟩, huv⟩
    have hstep12 : setSum S1 (fun X => setSum (edgeX V X) fun e =>
          let q := Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}
          if {q.1, q.2} ∈ edgeX V X then dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2]) else 0) =
        setSum T1 (fun e => setSum {X : Set V3 | X ∈ S1 ∧ e ∈ edgeX V X}
          (fun X => p16_gammaE V X lmfun e)) := by
      have h1 : setSum S1 (fun X => setSum (edgeX V X) fun e =>
            let q := Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}
            if {q.1, q.2} ∈ edgeX V X then dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2]) else 0) =
          setSum S1 (fun X => setSum {e : Set V3 | e ∈ T1 ∧ e ∈ edgeX V X}
            (fun e => p16_gammaE V X lmfun e)) := p16_setSumCongr fun X hX => by
        nth_rw 1 [show edgeX V X = {e | e ∈ T1 ∧ e ∈ edgeX V X} by
          ext e; exact ⟨fun he => ⟨hEsubT1 X hX e he, he⟩, And.right⟩]
        refine p16_setSumCongr fun e he => ?_
        rcases he with ⟨_, he⟩
        obtain ⟨u, v, huv, _, _, _⟩ := id he
        have hguard : {(Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}).1,
            (Classical.epsilon fun u : V3 × V3 => e = {u.1, u.2}).2} ∈ edgeX V X :=
          (p16_epsilon_pair ⟨(u, v), huv⟩).symm ▸ he
        simp only [p16_gammaE, hguard, he, ↓reduceIte]
      rw [h1, p16_setSumCongr fun X _ => p16_setSum_filter hT1fin _ _,
        p16_setSum_fubini hS1fin hT1fin _,
        p16_setSumCongr fun e _ => (p16_setSum_filter hS1fin _ _).symm]
    have hstep3 : setSum T1 (fun e => setSum {X : Set V3 | X ∈ S1 ∧ e ∈ edgeX V X}
          (fun X => p16_gammaE V X lmfun e)) =
        setSum T2 (fun e => setSum {X : Set V3 | X ∈ S1 ∧ e ∈ edgeX V X}
          (fun X => p16_gammaE V X lmfun e)) := by
      refine (p16_setSum_superset_eq hT2fin hT1fin hT2sub _ fun e ⟨u, hu, v, hv, huv⟩ he2 => ?_).symm
      have hfin : ({X : Set V3 | X ∈ S1 ∧ e ∈ edgeX V X}).Finite := hS1fin.subset fun _ h => h.1
      simp only [setSum, hfin, ↓reduceDIte]
      refine Finset.sum_eq_zero fun X hX => ?_
      obtain ⟨_, hed⟩ := hfin.mem_toFinset.mp hX
      by_cases hcuv : u = v
      · obtain ⟨p, q, hpq, _, _, hpqne⟩ := hed
        rw [huv, hcuv] at hpq
        rcases Set.pair_eq_pair_iff.mp hpq with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · exact (hpqne (r1.symm.trans r2)).elim
        · exact (hpqne (r2.symm.trans r1)).elim
      · have hdist : 2 * h0 < dist u v := lt_of_not_ge fun hle => he2 ⟨u, hu, v, hv, hcuv, hle, huv⟩
        have hlE : hl [(Classical.epsilon fun w : V3 × V3 => e = {w.1, w.2}).1,
            (Classical.epsilon fun w : V3 × V3 => e = {w.1, w.2}).2] = dist u v / 2 := by
          rw [HL_2]
          rcases Set.pair_eq_pair_iff.mp ((p16_epsilon_pair ⟨(u, v), huv⟩).trans huv) with ⟨r1, r2⟩ | ⟨r1, r2⟩
          · rw [r1, r2]
          · rw [r1, r2, dist_comm]
        simp only [p16_gammaE, hed, ↓reduceIte, hlE, lmfun, show ¬ dist u v / 2 ≤ h0 by linarith,
          mul_zero]
    have hstep4 : setSum T2 (fun e => setSum {X : Set V3 | X ∈ S1 ∧ e ∈ edgeX V X}
          (fun X => p16_gammaE V X lmfun e)) ≤
        setSum T2 (fun e => setSum {X : Set V3 | X ∈ mcellSet V ∧ e ∈ edgeX V X}
          (fun X => p16_gammaE V X lmfun e)) :=
      p16_setSum_mono hT2fin _ _ fun e ⟨m, _, n, _, _, _, hme⟩ =>
        p16_setSum_le_of_subset (s := {X : Set V3 | X ∈ S1 ∧ e ∈ edgeX V X})
          (t := {X : Set V3 | X ∈ mcellSet V ∧ e ∈ edgeX V X})
          (hS1fin.subset fun _ h => h.1) (FINITE_EDGE_X2 V e m n hp hs hme)
          (fun _ h => ⟨h.1.2, h.2⟩) _ fun X hX => by
            simp only [p16_gammaE, hX.2, ↓reduceIte]
            exact mul_nonneg (DIHX_RANGE V X _ _).1 (lmfun_pos_le _)
    have hstep5 : setSum T2 (fun e => setSum {X : Set V3 | X ∈ mcellSet V ∧ e ∈ edgeX V X}
          (fun X => p16_gammaE V X lmfun e)) =
        setSum T2 (fun e => 2 * Real.pi * lmfun (radV e)) :=
      p16_setSumCongr fun e ⟨m, hm, n, hn, hne, hdist, hme⟩ => by
        subst hme
        have hXfin := FINITE_EDGE_X2 V {m, n} m n hp hs rfl
        have hperX : ∀ X ∈ {X : Set V3 | X ∈ mcellSet V ∧ {m, n} ∈ edgeX V X},
            p16_gammaE V X lmfun {m, n} = lmfun (hl [m, n]) * dihX V X (m, n) := fun X ⟨hmset, hed⟩ => by
          simp only [p16_gammaE, hed, ↓reduceIte]; rw [mul_comm]
          obtain ⟨p, q, hpq, _, _, _⟩ := id hed
          rcases Set.pair_eq_pair_iff.mp (p16_epsilon_pair (e := {m, n}) ⟨(p, q), hpq⟩) with
            ⟨r1, r2⟩ | ⟨r1, r2⟩
          · rw [r1, r2]
          · rw [r1, r2, DIHX_SYM V X m n hp hs hmset hed, HL_2, HL_2, dist_comm]
        rw [p16_setSumCongr hperX, p16_setSum_lmull hXfin,
          GRUTOTI V m n {m, n} hs hp hm.1 hn.1 hne
            (by rw [HL_2]; linarith [H0_LT_SQRT2, hdist]) rfl, p16_radV_pair]
        ring
    have hball_shift : ∀ {u v : V3}, u ∈ V1 → dist u v ≤ 2 * h0 →
        v ∈ Metric.ball 0 (r + 2 * h0) := fun {u v} hu hd =>
      Metric.mem_ball.2 (by
        linarith [Metric.mem_ball.1 hu.2, dist_triangle 0 u v, dist_comm u 0, dist_comm v 0])
    have hV2fin : (V ∩ Metric.ball 0 (r + 2 * h0)).Finite := hp.finite_inter_ball _
    set OPB : Set (V3 × V3) := {p | p.1 ∈ V1 ∧ p.2 ∈ V ∧ p.2 ≠ p.1 ∧ dist p.1 p.2 ≤ 2 * h0}
    have hOPB_eq : OPB = {p | p ∈ V1 ×ˢ (V ∩ Metric.ball 0 (r + 2 * h0)) ∧
        p.2 ≠ p.1 ∧ dist p.1 p.2 ≤ 2 * h0} := by
      ext p; exact ⟨fun h => ⟨⟨h.1, h.2.1, hball_shift h.1 h.2.2.2⟩, h.2.2⟩,
        fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩
    have hOPB_fin : OPB.Finite := by
      rw [hOPB_eq]; exact (hV1fin.prod hV2fin).subset fun _ hp => hp.1
    have hfinalkey : 2 * setSum T2 (fun e => lmfun (radV e)) ≤
        setSum V1 (fun u => setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
          (fun v => lmfun (hl [u, v]))) := by
      rw [show T2 = {e | ∃ m ∈ V1, ∃ n ∈ V1, m ≠ n ∧ dist m n ≤ 2 * h0 ∧ e = {m, n}} from rfl,
        ← SUM_PAIR_2_SET (fun e => lmfun (radV e)) V1 (2 * h0) hV1fin]
      refine (p16_setSum_le_of_subset
        (s := {p : V3 × V3 | p.1 ∈ V1 ∧ p.2 ∈ V1 ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * h0}) (t := OPB)
        ((hV1fin.prod hV1fin).subset fun _ hp => ⟨hp.1, hp.2.1⟩) hOPB_fin
        (fun _ hp => ⟨hp.1, hp.2.1.1, hp.2.2.1.symm, hp.2.2.2⟩) _
        (fun _ _ => lmfun_pos_le _)).trans ?_
      rw [hOPB_eq, p16_setSum_filter (hV1fin.prod hV2fin), p16_setSum_prod hV1fin hV2fin]
      refine le_of_eq (p16_setSumCongr fun u hu => ?_)
      rw [← p16_setSum_filter hV2fin,
        show {v | v ∈ V ∩ Metric.ball 0 (r + 2 * h0) ∧ v ≠ u ∧ dist u v ≤ 2 * h0} =
          {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0} by
          ext v; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hball_shift hu h.2.2⟩, h.2⟩⟩]
      exact p16_setSumCongr fun v _ => congrArg lmfun (p16_radV_pair u v)
    have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hmm2 : 0 ≤ mm2 := p16_mm2_nonneg
    have hstep6 : (8 * mm2 / Real.pi) * setSum T2 (fun e => 2 * Real.pi * lmfun (radV e)) =
        8 * mm2 * (2 * setSum T2 (fun e => lmfun (radV e))) := by
      rw [p16_setSum_lmull hT2fin (2 * Real.pi)]; field_simp
    rw [zero_mul, add_zero, hstep12, hstep3]
    exact ((mul_le_mul_of_nonneg_left (hstep4.trans hstep5.le)
      (div_nonneg (by linarith) Real.pi_pos.le)).trans_eq hstep6).trans
      (mul_le_mul_of_nonneg_left hfinalkey (by linarith))
  · exact ⟨0, fun _ hs' hp' _ => absurd ⟨hs', hp'⟩ hmain⟩

end Kepler.Text
