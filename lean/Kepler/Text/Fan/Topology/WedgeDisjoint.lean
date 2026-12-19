module

public import Kepler.Text.Fan.Topology.CyclicWedge

/-!
# Kepler.Text.Fan.Topology.WedgeDisjoint

`wedge3Fan` orbit wedges, pairwise disjointness of `aff` / `affGt` regions,
`VBTIKLP`, `IBZWFFH`, and `aff_ge_inter_aff_ge` (`fan/topology.hl:1237-2288`).
-/

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Complex

namespace TopologyInternal
end TopologyInternal
open TopologyInternal

variable {x v u w : V3} {V : Set V3} {E : Set (Set V3)} {w1 w2 : V3}

/-! ## `wedge3Fan` and Orbit Wedges (`topology.hl:1237-1343`) -/

theorem in2_orbits_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E) (i : ℕ) :
    {v, (sigmaFan x V E v)^[i] u} ∈ E :=
  (properties_of_setOfEdge_fan x V E v _ hfan).mpr
    (iterates_mem_setOfEdge hfan v u ((properties_of_setOfEdge_fan x V E v u hfan).mp hvu) i)

theorem TopologyInternal.fan_x_ne_v (hfan : FAN x V E) (hvu : {v, u} ∈ E) : x ≠ v :=
  fun he => fan_not_collinear hfan hvu (collinear3_of_eq he.symm)

theorem remark_power_map_points (hfan : FAN x V E) (hvu : {v, u} ∈ E) (i : ℕ) :
    (sigmaFan x V E v)^[i] u ∈ setOfEdge v V E ∧
    {v, (sigmaFan x V E v)^[i] u} ∈ E ∧
    ¬ Collinear3 x v ((sigmaFan x V E v)^[i] u) ∧
    x ≠ (sigmaFan x V E v)^[i] u ∧
    v ≠ (sigmaFan x V E v)^[i] u ∧
    (sigmaFan x V E v)^[i] u ∉ (affineSpan ℝ ({x, v} : Set V3) : Set V3) := by
  have hw_edge := in2_orbits_fan hfan hvu i
  have hncw := fan_not_collinear hfan hw_edge
  exact ⟨(properties_of_setOfEdge_fan x V E v _ hfan).mp hw_edge, hw_edge, hncw,
    fun he => hncw (collinear3_pair_left he.symm),
    fun he => hncw (collinear3_pair_right he.symm),
    fun hwa => hncw ((collinear3_iff_mem_affineSpan (fan_x_ne_v hfan hvu)).mpr hwa)⟩

private theorem azim_sum_core (hxv : v ≠ x) (hncu : ¬ Collinear3 x v u)
    (hnc1 : ¬ Collinear3 x v w1) (hnc2 : ¬ Collinear3 x v w2) :
    ∃ n : ℤ, azim x v u w2 = azim x v u w1 + azim x v w1 w2 + (n : ℝ) * (2 * Real.pi) := by
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v - x) (sub_ne_zero.mpr hxv)
  have hax : (v - x : V3) = dist v x • f3 := dist_eq_norm v x ▸ halign
  obtain ⟨ψ, ru, r1, hru, hr1, hzu, hzw1⟩ := azim_frame_spec hncu hnc1 hon hax hxv
  obtain ⟨ψ2, ru2, r2, hru2, hr2, hzu2, hzw2⟩ := azim_frame_spec hncu hnc2 hon hax hxv
  obtain ⟨ψ', r1', r2', hr1', hr2', hzw1', hzw2'⟩ := azim_frame_spec hnc1 hnc2 hon hax hxv
  have hψu := exp_pos_mul_eq hru hru2 (hzu.symm.trans hzu2)
  have hE2 := exp_pos_mul_eq hr1 hr1' (hzw1.symm.trans hzw1')
  have hE1' := exp_pos_mul_eq hr2 hr2' (hzw2.symm.trans hzw2')
  rw [exp_add_I, exp_add_I, ← hψu] at hE1'
  rw [exp_add_I] at hE2
  rw [← hE2] at hE1'
  have hE3 : Complex.exp (((azim x v u w2 : ℝ) : ℂ) * I) =
      Complex.exp ((((azim x v u w1 + azim x v w1 w2 : ℝ) : ℂ)) * I) :=
    mul_left_cancel₀ (Complex.exp_ne_zero _) (by rw [hE1', mul_assoc, ← exp_add_I])
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE3
  refine ⟨n, ?_⟩
  have hc2 : ((azim x v u w2 : ℝ) : ℂ) * I =
      (((azim x v u w1 + azim x v w1 w2 + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * I := by
    rw [hn]; push_cast; ring
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hc2

private theorem eq_of_add_int_two_pi {a b : ℝ} {n : ℤ}
    (h : a = b + (n : ℝ) * (2 * Real.pi)) (hlo : -(2 * Real.pi) < a - b)
    (hhi : a - b < 2 * Real.pi) : a = b := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases Int.lt_trichotomy n 0 with hneg | rfl | hpos
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    nlinarith
  · simpa using h
  · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith

theorem sum4_azim_fan (hxv : v ≠ x) (hncu : ¬ Collinear3 x v u)
    (hnc1 : ¬ Collinear3 x v w1) (hnc2 : ¬ Collinear3 x v w2)
    (hle : azim x v u w1 ≤ azim x v u w2) :
    azim x v u w2 = azim x v u w1 + azim x v w1 w2 := by
  obtain ⟨n, hn⟩ := azim_sum_core hxv hncu hnc1 hnc2
  have := azim_nonneg x v u w1; have := azim_nonneg x v w1 w2
  have := azim_lt_two_pi x v u w2; have := azim_lt_two_pi x v w1 w2
  exact eq_of_add_int_two_pi hn (by linarith) (by linarith)

theorem sum3_azim_fan (hxv : v ≠ x) (hncu : ¬ Collinear3 x v u)
    (hnc1 : ¬ Collinear3 x v w1) (hnc2 : ¬ Collinear3 x v w2)
    (hlt : azim x v u w1 + azim x v w1 w2 < 2 * Real.pi) :
    azim x v u w2 = azim x v u w1 + azim x v w1 w2 := by
  obtain ⟨n, hn⟩ := azim_sum_core hxv hncu hnc1 hnc2
  have := azim_nonneg x v u w1; have := azim_nonneg x v w1 w2
  have := azim_nonneg x v u w2; have := azim_lt_two_pi x v u w2
  exact eq_of_add_int_two_pi hn (by linarith) (by linarith)

noncomputable def wedge3Fan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3)
    (i : ℕ) : Set V3 :=
  {y | ifAzimsFan x V E v u i < azim x v u y ∧
    azim x v u y < ifAzimsFan x V E v u (i + 1) ∧ y ∈ complementSet x v}

theorem sum5_azim_fan (hxv : v ≠ x) (hncu : ¬ Collinear3 x v u)
    (hnc1 : ¬ Collinear3 x v w1) (hnc2 : ¬ Collinear3 x v w2)
    (hle : azim x v w1 w2 ≤ azim x v u w2) :
    azim x v u w2 = azim x v u w1 + azim x v w1 w2 := by
  obtain ⟨n, hn⟩ := azim_sum_core hxv hncu hnc1 hnc2
  have := azim_nonneg x v u w1; have := azim_nonneg x v w1 w2
  have := azim_lt_two_pi x v u w1; have := azim_lt_two_pi x v u w2
  exact eq_of_add_int_two_pi hn (by linarith) (by linarith)

theorem ifAzimsFan_eq_azim (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3)
    (i : ℕ) (hin : i < (setOfEdge v V E).ncard) :
    ifAzimsFan x V E v u i = azim x v u ((sigmaFan x V E v)^[i] u) := by
  simp [ifAzimsFan, Nat.ne_of_lt hin]

theorem wDartFan_of_ncard_gt_one (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E)
    (hcard : 1 < (setOfEdge v V E).ncard) (i : ℕ) :
    wDartFan x V E (x, v, (sigmaFan x V E v)^[i] u, (sigmaFan x V E v)^[i + 1] u)
      = wedge x v ((sigmaFan x V E v)^[i] u) ((sigmaFan x V E v)^[i + 1] u) := by
  have _ := hfan; have _ := hvu
  simp [wDartFan, hcard, Function.iterate_succ_apply']

private theorem mem_complementSet_iff_noncollinear (hfan : FAN x V E)
    (hvu : {v, u} ∈ E) (y : V3) :
    y ∈ complementSet x v ↔ ¬ Collinear3 x v y :=
  ⟨complementSet_noncollinear (fan_x_ne_v hfan hvu),
   fun hnc hyaff => hnc ((collinear3_iff_mem_affineSpan (fan_x_ne_v hfan hvu)).mpr hyaff)⟩

private theorem ncard_pos_of_edge (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    0 < (setOfEdge v V E).ncard :=
  (Set.ncard_pos (remark_finite_fan1 v V E hfan.2.2.1.1)).mpr
    ⟨u, (properties_of_setOfEdge_fan x V E v u hfan).mp hvu⟩

private theorem setOfEdge_eq_singleton_of_ncard_one (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hcard : (setOfEdge v V E).ncard = 1) : setOfEdge v V E = {u} := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
  have hu : u = a := Set.mem_singleton_iff.mp (ha ▸ (properties_of_setOfEdge_fan x V E v u hfan).mp hvu)
  exact ha.trans (by rw [hu])

private theorem ncard_gt_one_of_ne_edges (hfan : FAN x V E) (hvw : {v, w} ∈ E)
    (hvw1 : {v, w1} ∈ E) (hne : w ≠ w1) : 1 < (setOfEdge v V E).ncard := by
  have hpos := ncard_pos_of_edge hfan hvw
  by_contra hle
  have h1 : (setOfEdge v V E).ncard = 1 := by omega
  have hsoe := setOfEdge_eq_singleton_of_ncard_one hfan hvw h1
  have hw1 : w1 = w := Set.mem_singleton_iff.mp (hsoe ▸ (properties_of_setOfEdge_fan x V E v w1 hfan).mp hvw1)
  exact hne hw1.symm

private theorem ifAzimsFan_succ_eq_add {i : ℕ} (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hcard : 1 < (setOfEdge v V E).ncard) (hin : i < (setOfEdge v V E).ncard) :
    ifAzimsFan x V E v u (i + 1) =
      azim x v u ((sigmaFan x V E v)^[i] u) +
        azim x v ((sigmaFan x V E v)^[i] u) ((sigmaFan x V E v)^[i + 1] u) := by
  have hne_u : setOfEdge v V E ≠ {u} := fun he => by rw [he] at hcard; simp at hcard
  by_cases hne_i : i + 1 = (setOfEdge v V E).ncard
  · have hpm : (sigmaFan x V E v)^[i + 1] u = u := order_power_sigmaFan x V E hfan hvu hne_i
    have hθ0 : azim x v u ((sigmaFan x V E v)^[i] u) ≠ 0 := fun hθ =>
      key_lemma_cyclic x V E hfan hvu i (by omega) hin
        (unique_azim0_point_fan hfan hvu (in2_orbits_fan hfan hvu i) hθ).symm
    have hcomp := azim_compl (fan_not_collinear hfan hvu) (remark_power_map_points hfan hvu i).2.2.1
    simp only [hθ0, ↓reduceIte] at hcomp
    rw [hpm, hcomp]; simp only [ifAzimsFan, hne_i, ↓reduceIte]; ring
  · have hsuc : i + 1 < (setOfEdge v V E).ncard := by omega
    rw [ifAzimsFan_eq_azim x V E v u (i + 1) hsuc]
    exact sum_azim_power_sigmaFan hfan hvu hne_u (i + 1) i (by omega) hsuc

theorem wDart_eq_wedge3_fan {i : ℕ} (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hin : i < (setOfEdge v V E).ncard) (hcard : 1 < (setOfEdge v V E).ncard) :
    wDartFan x V E (x, v, (sigmaFan x V E v)^[i] u, (sigmaFan x V E v)^[i + 1] u)
      = wedge3Fan x V E v u i := by
  rw [wDartFan_of_ncard_gt_one hfan hvu hcard i]
  have hsucc := ifAzimsFan_succ_eq_add hfan hvu hcard hin
  have hcur := ifAzimsFan_eq_azim x V E v u i hin
  have hle2pi : ifAzimsFan x V E v u (i + 1) ≤ 2 * Real.pi := by
    by_cases h : i + 1 = (setOfEdge v V E).ncard
    · simp [ifAzimsFan, h]
    · rw [ifAzimsFan_eq_azim x V E v u (i + 1) (by omega)]
      exact (azim_lt_two_pi _ _ _ _).le
  have hncu := fan_not_collinear hfan hvu
  have hncpm := (remark_power_map_points hfan hvu i).2.2.1
  have hvx := (fan_x_ne_v hfan hvu).symm
  ext y; rw [wedge, wedge3Fan]
  constructor
  · rintro ⟨hnc, hlo, hhi⟩
    have htrans := sum3_azim_fan hvx hncu hncpm hnc (by linarith)
    exact ⟨by linarith, by linarith, (mem_complementSet_iff_noncollinear hfan hvu y).mpr hnc⟩
  · rintro ⟨hlo, hhi, hcomp⟩
    have hnc := (mem_complementSet_iff_noncollinear hfan hvu y).mp hcomp
    have htrans := sum4_azim_fan hvx hncu hncpm hnc (by linarith)
    exact ⟨hnc, by linarith, by linarith⟩

theorem aff_subset_aff_ge {x v w : V3} (hdisj : Disjoint ({x, v} : Set V3) {w}) :
    (affineSpan ℝ ({x, v} : Set V3) : Set V3) ⊆ affGe {x, v} {w} := by
  intro y hy
  rw [affine_hull_2_fan] at hy
  obtain ⟨a, b, hab, rfl⟩ := hy
  have hfin : ({x, v} ∪ {w} : Set V3).Finite := Set.toFinite _
  by_cases hvx : v = x
  · subst hvx
    have hxw : v ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inl rfl) rfl
    have h2 : hfin.toFinset = ({v, w} : Finset V3) := by ext z; simp; tauto
    refine ⟨fun z => if z = v then 1 else 0, hfin, ?_, fun z hz => ?_, ?_⟩
    · rw [h2, Finset.sum_pair hxw]; simp [hxw.symm, ← add_smul, hab]
    · rcases Set.mem_singleton_iff.mp hz with rfl; simp [hxw.symm]
    · rw [h2, Finset.sum_pair hxw]; simp [hxw.symm]
  · have hxw : x ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inl rfl) rfl
    have hvw : v ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inr rfl) rfl
    have h3 : hfin.toFinset = ({x, v, w} : Finset V3) := by ext z; simp; tauto
    have hxnm : x ∉ ({v, w} : Finset V3) := by simp [Ne.symm hvx, hxw]
    refine ⟨fun z => if z = x then a else if z = v then b else 0, hfin, ?_, fun z hz => ?_, ?_⟩
    · rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvw]; simp [hvx, hxw.symm, hvw.symm]
    · rcases Set.mem_singleton_iff.mp hz with rfl; simp [hxw.symm, hvw.symm]
    · rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvw]; simp [hvx, hxw.symm, hvw.symm, hab]

theorem UNION_FAN (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (Set.univ : Set V3) =
      (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪
      (⋃ i ∈ {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard}, wedge3Fan x V E v u i) ∪
      (⋃ i ∈ {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard}, wedge2Fan x V E v u i) := by
  ext y; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, true_iff]
  have hn_pos := ncard_pos_of_edge hfan hvu
  by_cases hcoll : Collinear3 x v y
  · exact Or.inl (Or.inl ((collinear3_iff_mem_affineSpan (fan_x_ne_v hfan hvu)).mp hcoll))
  · have hcomp := (mem_complementSet_iff_noncollinear hfan hvu y).mpr hcoll
    have hif0 : ifAzimsFan x V E v u 0 = 0 := by
      rw [ifAzimsFan_eq_azim x V E v u 0 hn_pos]; exact azim_self x v u
    have h_exists : ∃ i, i ≤ (setOfEdge v V E).ncard ∧ ifAzimsFan x V E v u i > azim x v u y :=
      ⟨(setOfEdge v V E).ncard, le_rfl, by simp [ifAzimsFan, azim_lt_two_pi]⟩
    set i := Nat.find h_exists
    obtain ⟨hi_bound, hi_gt⟩ := Nat.find_spec h_exists
    have hi0 : 0 < i := Nat.pos_of_ne_zero fun h => by
      have hi_gt' : ifAzimsFan x V E v u i > azim x v u y := hi_gt
      have := azim_nonneg x v u y; rw [h, hif0] at hi_gt'; linarith
    have hle_prev : ifAzimsFan x V E v u (i - 1) ≤ azim x v u y := by
      by_contra hgt
      exact Nat.find_min h_exists (by omega : i - 1 < i) ⟨by omega, lt_of_not_ge hgt⟩
    rcases eq_or_lt_of_le hle_prev with heq | hlt
    · exact Or.inr ⟨i - 1, ⟨Nat.zero_le _, by omega⟩, heq, hcomp⟩
    · exact Or.inl (Or.inr ⟨i - 1, ⟨Nat.zero_le _, by omega⟩, hlt,
        by rwa [show i - 1 + 1 = i by omega], hcomp⟩)

theorem wDart_eq_wedge3_of_ncard_eq_one (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hcard : (setOfEdge v V E).ncard = 1) :
    wDartFan x V E (x, v, u, sigmaFan x V E v u) = wedge3Fan x V E v u 0 := by
  have hsoe := setOfEdge_eq_singleton_of_ncard_one hfan hvu hcard
  have hncu := fan_not_collinear hfan hvu
  have hxv := fan_x_ne_v hfan hvu
  have hxu : x ≠ u := fun he => hncu (collinear3_pair_left he.symm)
  have hvu' : v ≠ u := fun he => hncu (collinear3_pair_right he.symm)
  have hdisj : Disjoint ({x, v} : Set V3) {u} := by
    rw [Set.disjoint_singleton_right]; simp [hxu.symm, hvu'.symm]
  have key : ∀ y : V3, ¬ Collinear3 x v y → (y ∈ affGe {x, v} {u} ↔ azim x v u y = 0) := by
    intro y hyncol
    constructor
    · rintro ⟨f, hfin, hsum, hpos, hone⟩
      have h3 : hfin.toFinset = ({x, v, u} : Finset V3) := by ext z; simp; tauto
      have hxnm : x ∉ ({v, u} : Finset V3) := by simp [hxv, hxu]
      rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvu'] at hsum hone
      have hfu0 : f u ≠ 0 := fun h0 => hyncol ((collinear3_iff_mem_affineSpan hxv).mpr (by
        rw [affine_hull_2_fan]
        exact ⟨f x, f v, by linarith, by rw [hsum, h0, zero_smul, add_zero]⟩))
      have hfu : 0 < f u := lt_of_le_of_ne (hpos u rfl) hfu0.symm
      exact (azim_eq_zero_iff_alt hncu hyncol).mpr
        ((affGt_pair_iff hxv hxu.symm hvu'.symm).mpr
          ⟨f u, hfu, f v, by rw [hsum, show f x = 1 - f v - f u by linarith]; module⟩)
    · intro h0
      obtain ⟨f, hfin, hsum, hpos, hone⟩ := (azim_eq_zero_iff_alt hncu hyncol).mp h0
      exact ⟨f, hfin, hsum, fun w hw => (hpos w hw).le, hone⟩
  have hif0 : ifAzimsFan x V E v u 0 = 0 := by simp [ifAzimsFan, hcard, azim_self]
  have hif1 : ifAzimsFan x V E v u (0 + 1) = 2 * Real.pi := by simp [ifAzimsFan, hcard]
  have hunfold : wDartFan x V E (x, v, u, sigmaFan x V E v u) = Set.univ \ affGe {x, v} {u} := by
    simp [wDartFan, hsoe]
  rw [hunfold, wedge3Fan, hif0, hif1]
  ext y; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hy
    have hyaff : y ∉ (affineSpan ℝ ({x, v} : Set V3) : Set V3) := fun h => hy (aff_subset_aff_ge hdisj h)
    have hyncol : ¬ Collinear3 x v y := fun hc => hyaff ((collinear3_iff_mem_affineSpan hxv).mp hc)
    have haz : azim x v u y ≠ 0 := fun h0 => hy ((key y hyncol).mpr h0)
    exact ⟨lt_of_le_of_ne (azim_nonneg x v u y) haz.symm, azim_lt_two_pi x v u y, hyaff⟩
  · rintro ⟨hlo, _, hycomp⟩ hyge
    have hyncol : ¬ Collinear3 x v y := fun hc => hycomp ((collinear3_iff_mem_affineSpan hxv).mp hc)
    exact hlo.ne' ((key y hyncol).mp hyge)

theorem eq_set_wdart_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (fun w : V3 => wDartFan x V E (x, v, w, sigmaFan x V E v w)) '' {w | {v, w} ∈ E} =
      (fun i : ℕ => wedge3Fan x V E v u i) '' {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard} := by
  have hn_pos := ncard_pos_of_edge hfan hvu
  by_cases hcard : 1 < (setOfEdge v V E).ncard
  · ext y; constructor
    · rintro ⟨w, hwE, rfl⟩
      obtain ⟨j, hj, rfl⟩ := iterates_mem_sigmaFan hfan hvu ((properties_of_setOfEdge_fan x V E v w hfan).mp hwE)
      have h := wDart_eq_wedge3_fan hfan hvu hj hcard
      rw [Function.iterate_succ_apply'] at h
      exact ⟨j, ⟨Nat.zero_le _, hj⟩, h.symm⟩
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      have h := wDart_eq_wedge3_fan hfan hvu hi hcard
      rw [Function.iterate_succ_apply'] at h
      exact ⟨_, in2_orbits_fan hfan hvu i, h⟩
  · have hcard1 : (setOfEdge v V E).ncard = 1 := by omega
    have hsoe := setOfEdge_eq_singleton_of_ncard_one hfan hvu hcard1
    ext y; constructor
    · rintro ⟨w, hwE, rfl⟩
      have hwu : w = u := Set.mem_singleton_iff.mp (hsoe ▸ (properties_of_setOfEdge_fan x V E v w hfan).mp hwE)
      subst hwu
      exact ⟨0, ⟨le_rfl, hn_pos⟩, (wDart_eq_wedge3_of_ncard_eq_one hfan hvu hcard1).symm⟩
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨u, hvu, wDart_eq_wedge3_of_ncard_eq_one hfan hvu hcard1⟩

theorem eq_set_aff_gt (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (fun w : V3 => affGt {x, v} {w}) '' {w | {v, w} ∈ E} =
      (fun i : ℕ => wedge2Fan x V E v u i) '' {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard} := by
  ext y; constructor
  · rintro ⟨w, hwE, rfl⟩
    obtain ⟨j, hj, rfl⟩ := iterates_mem_sigmaFan hfan hvu ((properties_of_setOfEdge_fan x V E v w hfan).mp hwE)
    exact ⟨j, ⟨Nat.zero_le _, hj⟩, wedge2Fan_eq_affGt_fan hfan hvu j (Nat.ne_of_lt hj)⟩
  · rintro ⟨i, ⟨_, hi⟩, rfl⟩
    exact ⟨_, in2_orbits_fan hfan hvu i, (wedge2Fan_eq_affGt_fan hfan hvu i (Nat.ne_of_lt hi)).symm⟩

theorem UNION1_FAN (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (Set.univ : Set V3) =
      (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪
      (⋃ w ∈ {w | {v, w} ∈ E}, wDartFan x V E (x, v, w, sigmaFan x V E v w)) ∪
      (⋃ w ∈ {w | {v, w} ∈ E}, affGt {x, v} {w}) := by
  have h1 := UNION_FAN hfan hvu
  rw [← Set.sUnion_image, ← Set.sUnion_image, ← eq_set_wdart_fan hfan hvu,
    ← eq_set_aff_gt hfan hvu, Set.sUnion_image, Set.sUnion_image] at h1
  exact h1

theorem disjoint_wedge3_aff (x v u : V3) (V : Set V3) (E : Set (Set V3)) (i : ℕ) :
    wedge3Fan x V E v u i ∩ affineSpan ℝ {x, v} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨⟨_, _, hc⟩, h⟩ => hc h

theorem disjoint_fan1 (hfan : FAN x V E) (hvw : {v, w} ∈ E) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
      (affineSpan ℝ ({x, v} : Set V3) : Set V3) = ∅ := by
  have hncw := fan_not_collinear hfan hvw
  unfold wDartFan; dsimp only
  split_ifs with hcard hsoe hsoe0
  · exact Set.eq_empty_of_forall_notMem fun y ⟨hy, hyaff⟩ =>
      (mem_complementSet_iff_noncollinear hfan hvw y).mpr hy.1 hyaff
  · have hdisj : Disjoint ({x, v} : Set V3) {w} := by
      rw [Set.disjoint_singleton_right]
      exact fun hm => hm.elim (fun he => hncw (collinear3_pair_left he)) (fun he => hncw (collinear3_pair_right he))
    exact Set.eq_empty_of_forall_notMem fun _ ⟨hyge, hyaff⟩ => hyge.2 (aff_subset_aff_ge hdisj hyaff)
  · exact Set.eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ => h1.2 h2
  · exact Set.empty_inter _

theorem TopologyInternal.affGt_subset_affGe (s t : Set V3) : affGt s t ⊆ affGe s t :=
  fun _ ⟨f, hfin, hsum, hpos, hone⟩ => ⟨f, hfin, hsum, fun w hw => (hpos w hw).le, hone⟩

theorem disjoint_set_fan (hfan : FAN x V E) (hvw : {v, w} ∈ E) (hvw1 : {v, w1} ∈ E) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩ affGt {x, v} {w1} = ∅ := by
  have hn_pos := ncard_pos_of_edge hfan hvw
  by_cases hww1 : w = w1
  · subst hww1
    by_cases hcard : 1 < (setOfEdge v V E).ncard
    · have hwDart0 := wDart_eq_wedge3_fan hfan hvw hn_pos hcard
      rw [Function.iterate_succ_apply', Function.iterate_zero_apply] at hwDart0
      have hgt0 := (wedge2Fan_eq_affGt_fan hfan hvw 0 (Nat.ne_of_lt hn_pos)).symm
      rw [Function.iterate_zero_apply] at hgt0
      rw [hwDart0, hgt0]
      refine Set.eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨hlo, -, -⟩, ⟨hz, -⟩⟩; linarith
    · have hsoe := setOfEdge_eq_singleton_of_ncard_one hfan hvw (by omega)
      have hunfold : wDartFan x V E (x, v, w, sigmaFan x V E v w) = Set.univ \ affGe {x, v} {w} := by
        simp [wDartFan, hsoe]
      rw [hunfold]
      exact Set.eq_empty_of_forall_notMem fun _ ⟨hyge, hygt⟩ => hyge.2 (affGt_subset_affGe _ _ hygt)
  · have hcard := ncard_gt_one_of_ne_edges hfan hvw hvw1 hww1
    have hne_u : setOfEdge v V E ≠ {w} := fun he => by rw [he] at hcard; simp at hcard
    obtain ⟨j, hj, rfl⟩ := iterates_mem_sigmaFan hfan hvw ((properties_of_setOfEdge_fan x V E v w1 hfan).mp hvw1)
    have hne_j0 : j ≠ 0 := fun he => hww1 (by simp [he])
    have hwDart0 := wDart_eq_wedge3_fan hfan hvw hn_pos hcard
    rw [Function.iterate_succ_apply', Function.iterate_zero_apply] at hwDart0
    rw [hwDart0, (wedge2Fan_eq_affGt_fan hfan hvw j (Nat.ne_of_lt hj)).symm]
    refine Set.eq_empty_of_forall_notMem ?_
    rintro y ⟨⟨_, hhi, -⟩, hweq, -⟩
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hne_j0) with rfl | h1j
    · linarith
    · have hstr := azim_lt_power_sigmaFan hfan hvw hne_u j 1 h1j hj
      rw [← ifAzimsFan_eq_azim x V E v w 1 hcard, ← ifAzimsFan_eq_azim x V E v w j hj] at hstr
      linarith

theorem disjoint_fan2 (hfan : FAN x V E) (hvw : {v, w} ∈ E)
    (hvw1 : {v, w1} ∈ E) (hw1ne : w ≠ w1) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
    wDartFan x V E (x, v, w1, sigmaFan x V E v w1) = ∅ := by
  have hcard := ncard_gt_one_of_ne_edges hfan hvw hvw1 hw1ne
  have hne_u : setOfEdge v V E ≠ {w} := fun he => by rw [he] at hcard; simp at hcard
  obtain ⟨j, hj, rfl⟩ := iterates_mem_sigmaFan hfan hvw ((properties_of_setOfEdge_fan x V E v w1 hfan).mp hvw1)
  have hne_j0 : j ≠ 0 := fun he => hw1ne (by simp [he])
  have hwDart0 := wDart_eq_wedge3_fan hfan hvw (i := 0) (by omega) hcard
  rw [Function.iterate_succ_apply', Function.iterate_zero_apply] at hwDart0
  have hwDartj := wDart_eq_wedge3_fan hfan hvw hj hcard
  rw [Function.iterate_succ_apply'] at hwDartj
  rw [hwDart0, hwDartj]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro y ⟨⟨_, hhi, -⟩, ⟨hloj, -, -⟩⟩
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hne_j0) with rfl | h1j
  · linarith
  · have hstr := azim_lt_power_sigmaFan hfan hvw hne_u j 1 h1j hj
    rw [← ifAzimsFan_eq_azim x V E v w 1 hcard, ← ifAzimsFan_eq_azim x V E v w j hj] at hstr
    linarith

/-! ## Disjointness Family and `VBTIKLP` (`topology.hl:2033-2288`) -/

theorem mem_affGe_pair {x v w : V3} (hdisj : Disjoint ({x, v} : Set V3) {w})
    (hxv : x ≠ v) {y : V3} :
    y ∈ affGe {x, v} {w} ↔
      ∃ t1 t2 t3 : ℝ, 0 ≤ t3 ∧ t1 + t2 + t3 = 1 ∧ y = t1 • x + t2 • v + t3 • w := by
  have hxw : x ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inl rfl) rfl
  have hvw' : v ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inr rfl) rfl
  have hxnm : x ∉ ({v, w} : Finset V3) := by simp [hxv, hxw]
  constructor
  · rintro ⟨f, hfin, hsum, hpos, hone⟩
    have h3 : hfin.toFinset = ({x, v, w} : Finset V3) := by ext z; simp; tauto
    rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvw'] at hsum hone
    exact ⟨f x, f v, f w, hpos w rfl, by linarith, by rw [hsum]; module⟩
  · rintro ⟨t1, t2, t3, ht3, hsum, hy⟩
    have hfin : ({x, v} ∪ {w} : Set V3).Finite := Set.toFinite _
    have h3 : hfin.toFinset = ({x, v, w} : Finset V3) := by ext z; simp; tauto
    refine ⟨fun z => if z = w then t3 else if z = v then t2 else t1, hfin, ?_, fun z hz => ?_, ?_⟩
    · rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvw']
      simp only [hxv, hxw, hvw', ↓reduceIte, hy]; module
    · rcases Set.mem_singleton_iff.mp hz with rfl; simpa using ht3
    · rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvw']
      simp only [hxv, hxw, hvw', ↓reduceIte]; linarith

theorem mem_affGe_singleton_pair {x v w : V3}
    (hdisj : Disjoint ({x} : Set V3) {v, w}) (hvw' : v ≠ w) {y : V3} :
    y ∈ affGe {x} {v, w} ↔
      ∃ t1 t2 t3 : ℝ, 0 ≤ t2 ∧ 0 ≤ t3 ∧ t1 + t2 + t3 = 1 ∧ y = t1 • x + t2 • v + t3 • w := by
  have hxv : x ≠ v := Set.disjoint_iff_forall_ne.mp hdisj rfl (Or.inl rfl)
  have hxw : x ≠ w := Set.disjoint_iff_forall_ne.mp hdisj rfl (Or.inr rfl)
  constructor
  · rintro ⟨f, hfin, hsum, hpos, hone⟩
    have h3 : hfin.toFinset = ({x, v, w} : Finset V3) := by ext z; simp; tauto
    have hxnm : x ∉ ({v, w} : Finset V3) := by simp [hxv, hxw]
    rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvw'] at hsum hone
    exact ⟨f x, f v, f w, hpos v (Or.inl rfl), hpos w (Or.inr rfl), by linarith, by rw [hsum]; module⟩
  · rintro ⟨t1, t2, t3, ht2, ht3, hsum, hy⟩
    rw [show t1 = 1 - t2 - t3 by linarith] at hy
    exact Affsign.of_triple t2 t3 ht2 ht3 hy hxv hxw hvw'

theorem disjoint_fan3 (hfan : FAN x V E) (hvw : {v, w} ∈ E) :
    (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∩ affGt {x, v} {w} = ∅ := by
  have hncw := fan_not_collinear hfan hvw
  have hxv := fan_x_ne_v hfan hvw
  have hxw : x ≠ w := fun he => hncw (collinear3_pair_left he.symm)
  have hvw' : v ≠ w := fun he => hncw (collinear3_pair_right he.symm)
  refine Set.eq_empty_of_forall_notMem fun y ⟨hyaff, hygt⟩ => ?_
  rw [affine_hull_2_fan] at hyaff
  obtain ⟨t1, t2, ht, rfl⟩ := hyaff
  obtain ⟨c, hc, h, hy⟩ := (affGt_pair_iff hxv hxw.symm hvw'.symm).mp hygt
  have h1 : c • (w - x) = (t1 - 1 + h) • x + (t2 - h) • v := by
    have : c • (w - x) = t1 • x + t2 • v - x - h • (v - x) := by rw [hy]; module
    rw [this]; module
  refine hncw ((collinear3_iff_mem_affineSpan hxv).mpr (by
    rw [affine_hull_2_fan]
    refine ⟨1 + c⁻¹ * (t1 - 1 + h), c⁻¹ * (t2 - h),
      by linear_combination c⁻¹ * ht, ?_⟩
    have h3 : w = x + c⁻¹ • (c • (w - x)) := by rw [inv_smul_smul₀ hc.ne']; module
    rw [h3, h1]; module))

theorem remark3_fan (hfan : FAN x V E) (hvw : {v, w} ∈ E)
    (hvw1 : {v, w1} ∈ E) (hww1 : w ≠ w1) :
    affGt {x, v} {w} ∩ affGt {x, v} {w1} = ∅ := by
  obtain ⟨i, hi, rfl⟩ := iterates_mem_sigmaFan hfan hvw ((properties_of_setOfEdge_fan x V E v w1 hfan).mp hvw1)
  have hn_pos : 0 < (setOfEdge v V E).ncard := by omega
  have hgt0 := (wedge2Fan_eq_affGt_fan hfan hvw 0 (Nat.ne_of_lt hn_pos)).symm
  rw [Function.iterate_zero_apply] at hgt0
  rw [hgt0, (wedge2Fan_eq_affGt_fan hfan hvw i (Nat.ne_of_lt hi)).symm]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨hz0, -⟩, ⟨hzi, -⟩⟩
  rw [ifAzimsFan_eq_azim x V E v w 0 hn_pos, Function.iterate_zero_apply, azim_self] at hz0
  rw [ifAzimsFan_eq_azim x V E v w i hi] at hzi
  exact hww1 (unique_azim0_point_fan hfan hvw hvw1 (hzi.trans hz0.symm))

theorem VBTIKLP (hfan : FAN x V E) :
    (∀ v u : V3, {v, u} ∈ E →
      (Set.univ : Set V3) =
        (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪
        (⋃ w ∈ {w | {v, w} ∈ E}, wDartFan x V E (x, v, w, sigmaFan x V E v w)) ∪
        (⋃ w ∈ {w | {v, w} ∈ E}, affGt {x, v} {w})) ∧
    (∀ v w : V3, {v, w} ∈ E →
      wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
        (affineSpan ℝ ({x, v} : Set V3) : Set V3) = ∅) ∧
    (∀ v w w1 : V3, {v, w} ∈ E → {v, w1} ∈ E →
      wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩ affGt {x, v} {w1} = ∅) ∧
    (∀ v w w1 : V3, {v, w} ∈ E → {v, w1} ∈ E → w ≠ w1 →
      wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
      wDartFan x V E (x, v, w1, sigmaFan x V E v w1) = ∅) ∧
    (∀ v w w1 : V3, {v, w} ∈ E → {v, w1} ∈ E → w ≠ w1 →
      affGt {x, v} {w} ∩ affGt {x, v} {w1} = ∅) ∧
    (∀ v w : V3, {v, w} ∈ E →
      (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∩ affGt {x, v} {w} = ∅) :=
  ⟨fun _ _ h => UNION1_FAN hfan h, fun _ _ h => disjoint_fan1 hfan h,
   fun _ _ _ h h1 => disjoint_set_fan hfan h h1, fun _ _ _ h h1 hne => disjoint_fan2 hfan h h1 hne,
   fun _ _ _ h h1 hne => remark3_fan hfan h h1 hne, fun _ _ h => disjoint_fan3 hfan h⟩

theorem disjiont_union_fan (hfan : FAN x V E) (hvw : {v, w} ∈ E) (hvw1 : {v, w1} ∈ E) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
      ((affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪ affGt {x, v} {w1}) = ∅ := by
  rw [Set.inter_union_distrib_left, disjoint_set_fan hfan hvw hvw1,
    disjoint_fan1 hfan hvw, Set.union_empty]

theorem aff_ge_subset_aff_gt_union_aff (hfan : FAN x V E) (hvw : {v, w} ∈ E) :
    affGe {x} {v, w} ⊆ affGt {x, v} {w} ∪ (affineSpan ℝ ({x, v} : Set V3) : Set V3) := by
  have hncw := fan_not_collinear hfan hvw
  have hxv := fan_x_ne_v hfan hvw
  have hxw : x ≠ w := fun he => hncw (collinear3_pair_left he.symm)
  have hvw' : v ≠ w := fun he => hncw (collinear3_pair_right he.symm)
  have hdisj : Disjoint ({x} : Set V3) {v, w} := by rw [Set.disjoint_singleton_left]; simp [hxv, hxw]
  intro y hy
  obtain ⟨t1, t2, t3, _, ht3, hsum, rfl⟩ := (mem_affGe_singleton_pair hdisj hvw').mp hy
  rcases eq_or_lt_of_le ht3 with rfl | ht3pos
  · exact Or.inr (by rw [affine_hull_2_fan]; exact ⟨t1, t2, by linarith, by simp⟩)
  · exact Or.inl ((affGt_pair_iff hxv hxw.symm hvw'.symm).mpr
      ⟨t3, ht3pos, t2, by rw [show t1 = 1 - t2 - t3 by linarith]; module⟩)

theorem IBZWFFH (hfan : FAN x V E) (hvw : {v, w} ∈ E) (hvw1 : {v, w1} ∈ E) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩ affGe {x} {v, w1} = ∅ :=
  Set.eq_empty_of_subset_empty
    ((Set.inter_subset_inter_right _ (Set.union_comm _ _ ▸ aff_ge_subset_aff_gt_union_aff hfan hvw1)).trans
      (disjiont_union_fan hfan hvw hvw1).subset)

theorem aff_ge_inter_aff_ge {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    affGe {x} {v, w} = affGe {x, v} {w} ∩ affGe {x, w} {v} := by
  have hxv : x ≠ v := fun he => hnc (collinear3_of_eq he.symm)
  have hxw : x ≠ w := fun he => hnc (collinear3_pair_left he.symm)
  have hvw' : v ≠ w := fun he => hnc (collinear3_pair_right he.symm)
  have hdisj1 : Disjoint ({x} : Set V3) {v, w} := by rw [Set.disjoint_singleton_left]; simp [hxv, hxw]
  have hdisj2 : Disjoint ({x, v} : Set V3) {w} := by rw [Set.disjoint_singleton_right]; simp [hxw.symm, hvw'.symm]
  have hdisj3 : Disjoint ({x, w} : Set V3) {v} := by rw [Set.disjoint_singleton_right]; simp [hxv.symm, hvw']
  ext y; constructor
  · intro hy
    obtain ⟨t1, t2, t3, ht2, ht3, hsum, rfl⟩ := (mem_affGe_singleton_pair hdisj1 hvw').mp hy
    exact ⟨(mem_affGe_pair hdisj2 hxv).mpr ⟨t1, t2, t3, ht3, hsum, rfl⟩,
      (mem_affGe_pair hdisj3 hxw).mpr ⟨t1, t3, t2, ht2, by linarith, by module⟩⟩
  · rintro ⟨hy1, hy2⟩
    obtain ⟨t1, t2, t3, ht3, hsum1, hy1⟩ := (mem_affGe_pair hdisj2 hxv).mp hy1
    obtain ⟨t1', t2', t3', ht3', hsum2, hy2⟩ := (mem_affGe_pair hdisj3 hxw).mp hy2
    have hsub : (t3 - t2') • w = (t1' - t1) • x + (t3' - t2) • v := by
      have h12 : t1 • x + t2 • v + t3 • w = t1' • x + t2' • w + t3' • v := hy1.symm.trans hy2
      calc (t3 - t2') • w = (t1 • x + t2 • v + t3 • w) - (t1 • x + t2 • v + t2' • w) := by module
        _ = (t1' • x + t2' • w + t3' • v) - (t1 • x + t2 • v + t2' • w) := by rw [h12]
        _ = (t1' - t1) • x + (t3' - t2) • v := by module
    by_cases hz : t3 - t2' = 0
    · exact (mem_affGe_singleton_pair hdisj1 hvw').mpr
        ⟨t1', t3', t2', ht3', by linarith, by linarith, by rw [hy2]; module⟩
    · exfalso
      refine hnc ((collinear3_iff_mem_affineSpan hxv).mpr (by
        rw [affine_hull_2_fan]
        refine ⟨(t3 - t2')⁻¹ * (t1' - t1), (t3 - t2')⁻¹ * (t3' - t2), ?_, ?_⟩
        · rw [← mul_add, show t1' - t1 + (t3' - t2) = t3 - t2' by linarith, inv_mul_cancel₀ hz]
        · rw [← inv_smul_smul₀ hz w, hsub]; module))

end Kepler.Text
