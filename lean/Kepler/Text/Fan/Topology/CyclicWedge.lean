module

public import Kepler.Text.Fan.Fan
public import Mathlib.Order.Interval.Set.Nat

/-!
# Kepler.Text.Fan.Topology.CyclicWedge

Orbit counting, azimuth monotonicity, single-cyclicity (`key_lemma_cyclic_fan`),
winding-angle sums, and `wedge2Fan` decomposition for fans in `ℝ³`.

HOL provenance: `fan/topology.hl:1-1234`.
-/

@[expose] public section

namespace Kepler.Text

open Kepler.Geom
open Kepler.Text.Fan
open Complex

variable {x v u w : V3} {V : Set V3} {E : Set (Set V3)}

/-- HOL topology.hl:17 `CARD_SIGMA_FAN`。 -/
theorem card_sigmaFan_image (hfan : FAN x V E) (v : V3) :
    ((sigmaFan x V E v) '' (setOfEdge v V E)).ncard = (setOfEdge v V E).ncard :=
  Set.InjOn.ncard_image (fun _ ha _ hb heq => mono_sigma_fan hfan ha hb heq)

/-- HOL topology.hl:35 `MONO_AZIM_SIGMA_FAN`。 -/
theorem mono_azim_sigmaFan (hfan : FAN x V E) (hu : {v, u} ∈ E)
    (hw : {v, w} ∈ E) (hne : sigmaFan x V E v w ≠ u) :
    azim x v u w ≤ azim x v u (sigmaFan x V E v w) := by
  have hu1 := (properties_of_setOfEdge_fan x V E v u hfan).mp hu
  have hw1 := (properties_of_setOfEdge_fan x V E v w hfan).mp hw
  have hσedge : {v, sigmaFan x V E v w} ∈ E := (sigma_fan_in_setOfEdge hfan hw1).1
  by_cases huw : u = w
  · rw [huw, azim_self]; exact azim_nonneg _ _ _ _
  · have hne1 : setOfEdge v V E ≠ {w} := fun h => huw (Set.mem_singleton_iff.mp (h ▸ hu1))
    have hσ3u := (SIGMA_FAN hne1 hfan hw1).2.2 u hu1 huw
    have hsum := sum2_azim_fan hfan hw hσedge hu hσ3u
    have hσu_ne : azim x v (sigmaFan x V E v w) u ≠ 0 := fun h0 =>
      hne (unique_azim0_point_fan hfan hσedge hu h0)
    rw [azim_compl (fan_not_collinear hfan hw) (fan_not_collinear hfan hu),
      azim_compl (fan_not_collinear hfan hσedge) (fan_not_collinear hfan hu)]
    simp only [hσu_ne, ↓reduceIte]
    split_ifs
    · linarith [azim_lt_two_pi x v (sigmaFan x V E v w) u]
    · linarith [azim_nonneg x v w (sigmaFan x V E v w)]

/-! ## Affine Complements and `ifAzimsFan` (`topology.hl:239-285`) -/

def complementSet (x v : V3) : Set V3 := {y | y ∉ (affineSpan ℝ ({x, v} : Set V3) : Set V3)}

theorem subset_aff (x v : V3) :
    (affineSpan ℝ ({x, v} : Set V3) : Set V3) ⊆ (Set.univ : Set V3) := Set.subset_univ _

theorem union_aff (x v : V3) :
    (Set.univ : Set V3) = (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪ complementSet x v :=
  (Set.eq_univ_of_forall fun y => em (y ∈ (affineSpan ℝ ({x, v} : Set V3) : Set V3))).symm

noncomputable def ifAzimsFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) (i : ℕ) : ℝ :=
  if i = (setOfEdge v V E).ncard then 2 * Real.pi else azim x v u ((sigmaFan x V E v)^[i] u)

theorem ifAzimsFan_mem (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) (i : ℕ) :
    0 ≤ ifAzimsFan x V E v u i ∧ ifAzimsFan x V E v u i ≤ 2 * Real.pi := by
  unfold ifAzimsFan; split_ifs
  · exact ⟨by positivity, le_rfl⟩
  · exact ⟨azim_nonneg x v u _, (azim_lt_two_pi x v u _).le⟩

def setOfOrbitsPointsFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) : Set V3 :=
  {y | ∃ i : ℕ, (sigmaFan x V E v)^[i] u = y}

noncomputable def numberOfOrbitsFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) : ℕ :=
  (setOfOrbitsPointsFan x V E v u).ncard

theorem addition_sigmaFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) (m n : ℕ) :
    (sigmaFan x V E v)^[m + n] u = (sigmaFan x V E v)^[m] ((sigmaFan x V E v)^[n] u) :=
  Function.iterate_add_apply _ m n u

theorem image_power_map_points (hfan : FAN x V E) (hvu : {v, u} ∈ E) (i : ℕ) :
    (sigmaFan x V E v)^[i] u ∈ setOfEdge v V E := by
  induction i with
  | zero => exact (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  | succ i ih => rw [Function.iterate_succ']; exact sigma_fan_in_setOfEdge hfan ih

/-! ## Basic Orbit Properties (`topology.hl:295-360`) -/

theorem fix_point_sigmaFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3)
    (q i : ℕ) (h : (sigmaFan x V E v)^[i] u = u) : (sigmaFan x V E v)^[q * i] u = u := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, h, ih]

theorem iterates_mem_orbits (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) (i : ℕ) :
    (sigmaFan x V E v)^[i] u ∈ setOfOrbitsPointsFan x V E v u := ⟨i, rfl⟩

theorem mem_orbits_self (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) :
    u ∈ setOfOrbitsPointsFan x V E v u := ⟨0, rfl⟩

theorem sigma_mem_orbits (x : V3) (V : Set V3) (E : Set (Set V3)) (v u w : V3)
    (hw : w ∈ setOfOrbitsPointsFan x V E v u) :
    sigmaFan x V E v w ∈ setOfOrbitsPointsFan x V E v u := by
  obtain ⟨i, rfl⟩ := hw; exact ⟨i + 1, Function.iterate_succ_apply' _ i u⟩

theorem orbits_subset_setOfEdge (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    setOfOrbitsPointsFan x V E v u ⊆ setOfEdge v V E :=
  fun _ ⟨i, hi⟩ => hi ▸ image_power_map_points hfan hvu i

theorem card_orbits_le_setOfEdge (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (setOfOrbitsPointsFan x V E v u).ncard ≤ (setOfEdge v V E).ncard :=
  Set.ncard_le_ncard (orbits_subset_setOfEdge hfan hvu) (remark_finite_fan1 v V E hfan.2.2.1.1)

theorem finite_orbits_sigmaFan (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (setOfOrbitsPointsFan x V E v u).Finite :=
  (remark_finite_fan1 v V E hfan.2.2.1.1).subset (orbits_subset_setOfEdge hfan hvu)

theorem orbits_eq_series (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3)
    (i : ℕ) (h : (sigmaFan x V E v)^[i] u = u) (hi : i ≠ 0) :
    setOfOrbitsPointsFan x V E v u = {y | ∃ j : ℕ, j < i ∧ (sigmaFan x V E v)^[j] u = y} := by
  ext y; refine ⟨fun ⟨i', hi'⟩ => ?_, fun ⟨j, _, hj⟩ => ⟨j, hj⟩⟩
  refine ⟨i' % i, Nat.mod_lt _ (Nat.pos_of_ne_zero hi), ?_⟩
  rw [← hi']
  conv_rhs => rw [← Nat.mod_add_div i' i]
  rw [Function.iterate_add_apply, Nat.mul_comm i (i' / i),
    fix_point_sigmaFan x V E v u (i' / i) i h]

theorem card_orbits_le_period (x : V3) (V : Set V3) (E : Set (Set V3))
    (v u : V3) (i : ℕ) (h : (sigmaFan x V E v)^[i] u = u) (hi : i ≠ 0) :
    (setOfOrbitsPointsFan x V E v u).ncard ≤ i := by
  have himg : setOfOrbitsPointsFan x V E v u =
      (fun j : ℕ => (sigmaFan x V E v)^[j] u) '' Set.Iio i := by
    rw [orbits_eq_series x V E v u i h hi]; ext y; simp
  rw [himg]; exact (Set.ncard_image_le (Set.finite_Iio i)).trans (Set.ncard_Iio_nat i).le

noncomputable def azim1 (x v u w : V3) : ℝ := 2 * Real.pi - azim x v u w

theorem exists_inverse_in_orbits (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (y : V3) (hy : y ∉ setOfOrbitsPointsFan x V E v u) :
    ∃ w ∈ setOfOrbitsPointsFan x V E v u, w ≠ y ∧
      ∀ w1 ∈ setOfOrbitsPointsFan x V E v u, w1 ≠ y →
        azim1 x v y w ≤ azim1 x v y w1 := by
  obtain ⟨w, hw, hmin⟩ := Set.exists_min_image _ (azim1 x v y)
    (finite_orbits_sigmaFan hfan hvu) ⟨u, mem_orbits_self x V E v u⟩
  exact ⟨w, hw, fun hwy => hy (hwy ▸ hw), fun w1 hw1 _ => hmin w1 hw1⟩

/-! ## Single-Cyclicity (`topology.hl:490-700`, `key_lemma_cyclic_fan`) -/

theorem iterates_mem_setOfEdge (hfan : FAN x V E) (v w : V3)
    (hw : w ∈ setOfEdge v V E) (m : ℕ) : (sigmaFan x V E v)^[m] w ∈ setOfEdge v V E := by
  induction m with
  | zero => exact hw
  | succ m ih => rw [Function.iterate_succ']; exact sigma_fan_in_setOfEdge hfan ih

theorem iterates_injOn_setOfEdge (hfan : FAN x V E) (v : V3) (m : ℕ) :
    Set.InjOn (sigmaFan x V E v)^[m] (setOfEdge v V E) := by
  induction m with
  | zero => intro _ _ _ _ h; exact h
  | succ m ih =>
    intro a ha b hb heq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
    exact ih ha hb (mono_sigma_fan hfan (iterates_mem_setOfEdge hfan v a ha m)
      (iterates_mem_setOfEdge hfan v b hb m) heq)

theorem orbit_eq_setOfEdge (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    setOfOrbitsPointsFan x V E v u = setOfEdge v V E := by
  refine Set.Subset.antisymm (orbits_subset_setOfEdge hfan hvu) fun a ha_soe => by_contra fun ha_not => ?_
  have h_a_edge := (properties_of_setOfEdge_fan x V E v a hfan).mpr ha_soe
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hcl : sigmaFan x V E v '' setOfOrbitsPointsFan x V E v u ⊆ setOfOrbitsPointsFan x V E v u :=
    fun _ ⟨b, hb, h⟩ => h ▸ sigma_mem_orbits x V E v u b hb
  have hinj_o : Set.InjOn (sigmaFan x V E v) (setOfOrbitsPointsFan x V E v u) := fun _ hb _ hc =>
    mono_sigma_fan hfan (orbits_subset_setOfEdge hfan hvu hb) (orbits_subset_setOfEdge hfan hvu hc)
  have himg_eq : sigmaFan x V E v '' setOfOrbitsPointsFan x V E v u = setOfOrbitsPointsFan x V E v u :=
    by_contra fun hne2 => by
      have hss := Set.ncard_lt_ncard (lt_of_le_of_ne hcl hne2) (finite_orbits_sigmaFan hfan hvu)
      rw [Set.InjOn.ncard_image hinj_o] at hss; omega
  have hnot_orbit : ∀ k : ℕ, (sigmaFan x V E v)^[k] a ∉ setOfOrbitsPointsFan x V E v u := fun k => by
    induction k with
    | zero => exact ha_not
    | succ k ih =>
      intro hk; rw [Function.iterate_succ_apply', ← himg_eq] at hk
      obtain ⟨b, hb, hb_eq⟩ := hk
      have hkey := mono_sigma_fan hfan (orbits_subset_setOfEdge hfan hvu hb)
        (iterates_mem_setOfEdge hfan v a ha_soe k) hb_eq
      exact ih (hkey ▸ hb)
  have hnot_u : ∀ k : ℕ, (sigmaFan x V E v)^[k] a ≠ u := fun k he =>
    hnot_orbit k (he ▸ mem_orbits_self x V E v u)
  have hstrict : ∀ k : ℕ,
      azim x v u ((sigmaFan x V E v)^[k] a) < azim x v u ((sigmaFan x V E v)^[k + 1] a) := fun k => by
    have h1 := iterates_mem_setOfEdge hfan v a ha_soe k
    have h1e := (properties_of_setOfEdge_fan x V E v _ hfan).mpr h1
    have h2e := (properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan v a ha_soe (k + 1))
    have hle := mono_azim_sigmaFan hfan hvu h1e fun he => hnot_u (k + 1) (by rwa [Function.iterate_succ_apply'])
    rw [← Function.iterate_succ_apply' (sigmaFan x V E v) k a] at hle
    refine hle.lt_of_ne fun heq => ?_
    have hpt := unique_azim_point_fan hfan hvu h1e h2e heq
    rw [Function.iterate_succ_apply'] at hpt
    have hne_soe : setOfEdge v V E ≠ {(sigmaFan x V E v)^[k] a} := fun h =>
      hnot_u k (Set.mem_singleton_iff.mp (h ▸ hu_soe)).symm
    exact (SIGMA_FAN hne_soe hfan h1).2.1 hpt.symm
  have hchain : ∀ i j : ℕ, i < j →
      azim x v u ((sigmaFan x V E v)^[i] a) < azim x v u ((sigmaFan x V E v)^[j] a) := fun i j hij => by
    induction j with
    | zero => omega
    | succ j ihj =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | heq
      · exact (ihj h).trans (hstrict j)
      · rw [heq]; exact hstrict j
  have hrep : ∃ i j : ℕ, i < j ∧ (sigmaFan x V E v)^[i] a = (sigmaFan x V E v)^[j] a := by
    by_contra hno; push Not at hno
    have hinj_seq : Function.Injective fun k : ℕ => (sigmaFan x V E v)^[k] a := fun i j hij => by
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (hno i j h)
      · exact h
      · exact absurd hij.symm (hno j i h)
    exact ((Set.infinite_range_iff hinj_seq).mpr inferInstance).not_finite
      (finite_orbits_sigmaFan hfan h_a_edge)
  obtain ⟨i, j, hij, heq⟩ := hrep
  exact lt_irrefl _ (heq ▸ hchain i j hij)

theorem card_orbits_eq_setOfEdge (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (setOfOrbitsPointsFan x V E v u).ncard = (setOfEdge v V E).ncard := by
  rw [orbit_eq_setOfEdge hfan hvu]

theorem key_lemma_cyclic (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E)
    (i : ℕ) (hi : 0 < i) (hin : i < (setOfEdge v V E).ncard) :
    (sigmaFan x V E v)^[i] u ≠ u := fun h0 => by
  have hcard := card_orbits_le_period x V E v u i h0 hi.ne'
  rw [orbit_eq_setOfEdge hfan hvu] at hcard; omega

theorem cyclic_power_sigmaFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E)
    (i j : ℕ) (hin : i < (setOfEdge v V E).ncard) (hij : j < i) :
    (sigmaFan x V E v)^[i] u ≠ (sigmaFan x V E v)^[j] u := fun heq => by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hstep : (sigmaFan x V E v)^[j] ((sigmaFan x V E v)^[i - j] u) = (sigmaFan x V E v)^[j] u := by
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq
  exact key_lemma_cyclic x V E hfan hvu (i - j) (by omega) (by omega)
    (iterates_injOn_setOfEdge hfan v j (iterates_mem_setOfEdge hfan v u hu_soe (i - j)) hu_soe hstep)

theorem order_power_sigmaFan {n : ℕ} (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E)
    (hn : n = (setOfEdge v V E).ncard) : (sigmaFan x V E v)^[n] u = u := by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hseg : (fun k : ℕ => (sigmaFan x V E v)^[k] u) '' Set.Iio n ⊆ setOfEdge v V E :=
    fun _ ⟨k, _, h⟩ => h ▸ iterates_mem_setOfEdge hfan v u hu_soe k
  have hinj_seg : Set.InjOn (fun k : ℕ => (sigmaFan x V E v)^[k] u) (Set.Iio n) := fun k hk l hl heq => by
    rcases lt_trichotomy k l with h | h | h
    · exact absurd heq.symm (cyclic_power_sigmaFan x V E hfan hvu l k (by rw [← hn]; exact hl) h)
    · exact h
    · exact absurd heq (cyclic_power_sigmaFan x V E hfan hvu k l (by rw [← hn]; exact hk) h)
  have hseg_eq : (fun k : ℕ => (sigmaFan x V E v)^[k] u) '' Set.Iio n = setOfEdge v V E :=
    by_contra fun hne => by
      have hss := Set.ncard_lt_ncard (lt_of_le_of_ne hseg hne) (remark_finite_fan1 v V E hfan.2.2.1.1)
      rw [Set.InjOn.ncard_image hinj_seg, Set.ncard_Iio_nat] at hss; omega
  obtain ⟨k, hk, hk_eq⟩ : (sigmaFan x V E v)^[n] u ∈
      (fun k : ℕ => (sigmaFan x V E v)^[k] u) '' Set.Iio n :=
    hseg_eq ▸ iterates_mem_setOfEdge hfan v u hu_soe n
  have hkn : k < n := hk
  rcases Nat.eq_zero_or_pos k with rfl | h0k
  · exact hk_eq.symm
  · have heq2 : (sigmaFan x V E v)^[k] u = (sigmaFan x V E v)^[k] ((sigmaFan x V E v)^[n - k] u) := by
      rw [← Function.iterate_add_apply, show k + (n - k) = n by omega]; exact hk_eq
    exact absurd (iterates_injOn_setOfEdge hfan v k hu_soe
      (iterates_mem_setOfEdge hfan v u hu_soe (n - k)) heq2).symm
      (key_lemma_cyclic x V E hfan hvu (n - k) (by omega) (by omega))

theorem iterates_mem_sigmaFan (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E)
    {w : V3} (hw : w ∈ setOfEdge v V E) :
    ∃ j, j < (setOfEdge v V E).ncard ∧ (sigmaFan x V E v)^[j] u = w := by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  obtain ⟨i, hi⟩ : w ∈ setOfOrbitsPointsFan x V E v u := (orbit_eq_setOfEdge hfan hvu).symm ▸ hw
  set n := (setOfEdge v V E).ncard
  have hn_pos : 0 < n := (Set.ncard_pos (remark_finite_fan1 v V E hfan.2.2.1.1)).mpr ⟨u, hu_soe⟩
  have hmod_eq : (sigmaFan x V E v)^[i] u = (sigmaFan x V E v)^[i % n] u := by
    conv_lhs => rw [← Nat.mod_add_div i n]
    rw [Function.iterate_add_apply, Nat.mul_comm n (i / n),
      fix_point_sigmaFan x V E v u (i / n) n (order_power_sigmaFan x V E hfan hvu rfl)]
  exact ⟨i % n, Nat.mod_lt _ hn_pos, hmod_eq ▸ hi⟩

/-! ## Winding-Angle Sum (`topology.hl:793-850`) -/

noncomputable def azimIfan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) (i : ℕ) : ℝ :=
  azim x v ((sigmaFan x V E v)^[i] u) ((sigmaFan x V E v)^[i + 1] u)

theorem mono_azim_power_sigmaFan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (i : ℕ) (hne : (sigmaFan x V E v)^[i + 1] u ≠ u) :
    azim x v u ((sigmaFan x V E v)^[i] u) ≤ azim x v u ((sigmaFan x V E v)^[i + 1] u) := by
  have h1 := (properties_of_setOfEdge_fan x V E v _ hfan).mpr
    (iterates_mem_setOfEdge hfan v u ((properties_of_setOfEdge_fan x V E v u hfan).mp hvu) i)
  rw [Function.iterate_succ_apply'] at hne ⊢
  exact mono_azim_sigmaFan hfan hvu h1 hne

theorem azim_lt_power_sigmaFan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u})
    (i j : ℕ) (hji : j < i) (hin : i < (setOfEdge v V E).ncard) :
    azim x v u ((sigmaFan x V E v)^[j] u) < azim x v u ((sigmaFan x V E v)^[i] u) := by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hstrict1 : ∀ k : ℕ, k + 1 < (setOfEdge v V E).ncard →
      azim x v u ((sigmaFan x V E v)^[k] u) < azim x v u ((sigmaFan x V E v)^[k + 1] u) := fun k hk => by
    have hle := mono_azim_power_sigmaFan hfan hvu k (key_lemma_cyclic x V E hfan hvu (k + 1) (by omega) hk)
    refine hle.lt_of_ne fun heq => ?_
    have h1e := (properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan v u hu_soe k)
    have h2e := (properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan v u hu_soe (k + 1))
    have hpt := unique_azim_point_fan hfan hvu h1e h2e heq
    rw [Function.iterate_succ_apply'] at hpt
    have hne_soe : setOfEdge v V E ≠ {(sigmaFan x V E v)^[k] u} := fun h => by
      rcases Nat.eq_zero_or_pos k with rfl | h0k
      · exact hne_u h
      · exact key_lemma_cyclic x V E hfan hvu k h0k (by omega) (Set.mem_singleton_iff.mp (h ▸ hu_soe)).symm
    exact (SIGMA_FAN hne_soe hfan (iterates_mem_setOfEdge hfan v u hu_soe k)).2.1 hpt.symm
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hji with h | heq
    · exact (ih h (by omega)).trans (hstrict1 i hin)
    · rw [heq]; exact hstrict1 i hin

theorem two_le_ncard_of_ne (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u}) : (2 : ℕ) ≤ (setOfEdge v V E).ncard := by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  obtain ⟨w, hw_soe, hwu⟩ : ∃ w ∈ setOfEdge v V E, w ≠ u := by
    by_contra hall; push Not at hall
    exact hne_u (Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨u, hu_soe⟩, hall⟩)
  have hle := Set.ncard_le_ncard (Set.pair_subset hu_soe hw_soe) (remark_finite_fan1 v V E hfan.2.2.1.1)
  rw [Set.ncard_pair hwu.symm] at hle; exact hle

theorem sum_if_azims (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (i : ℕ) (hi1 : 0 < i) (hin : i < (setOfEdge v V E).ncard) :
    ifAzimsFan x V E v u (i + 1) = ifAzimsFan x V E v u i + azimIfan x V E v u i := by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hpmi_edge := (properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan v u hu_soe i)
  simp only [ifAzimsFan, Nat.ne_of_lt hin, ↓reduceIte]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hin) with h1n | h1n
  · have hpm := order_power_sigmaFan x V E hfan hvu rfl
    have h0 : azim x v u ((sigmaFan x V E v)^[i] u) ≠ 0 := fun h0 =>
      key_lemma_cyclic x V E hfan hvu i hi1 hin (unique_azim0_point_fan hfan hvu hpmi_edge h0).symm
    have h1n' : i + 1 = (setOfEdge v V E).ncard := by omega
    simp only [h1n', ↓reduceIte, azimIfan, hpm,
      azim_compl (fan_not_collinear hfan hvu) (fan_not_collinear hfan hpmi_edge), h0]
    ring
  · have hpm1_edge := (properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan v u hu_soe (i + 1))
    have hle := mono_azim_power_sigmaFan hfan hvu i (key_lemma_cyclic x V E hfan hvu (i + 1) (by omega) h1n)
    simp only [show i + 1 ≠ (setOfEdge v V E).ncard by omega, ↓reduceIte, azimIfan]
    exact sum2_azim_fan hfan hvu hpmi_edge hpm1_edge hle

theorem sum_eq_if_azims (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u}) (i : ℕ) (hin : i < (setOfEdge v V E).ncard) :
    ∑ k ∈ Finset.range (i + 1), azimIfan x V E v u k = ifAzimsFan x V E v u (i + 1) := by
  induction i with
  | zero =>
    have h1n : (1 : ℕ) ≠ (setOfEdge v V E).ncard := by have := two_le_ncard_of_ne hfan hvu hne_u; omega
    simp [azimIfan, ifAzimsFan, h1n]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih (by omega), sum_if_azims hfan hvu (i + 1) (by omega) hin]

theorem sum_azims_eq_2pi (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u}) :
    ∑ k ∈ Finset.range (setOfEdge v V E).ncard, azimIfan x V E v u k = 2 * Real.pi := by
  have h1n := two_le_ncard_of_ne hfan hvu hne_u
  have h := sum_eq_if_azims hfan hvu hne_u ((setOfEdge v V E).ncard - 1) (by omega)
  rw [show (setOfEdge v V E).ncard - 1 + 1 = (setOfEdge v V E).ncard by omega] at h
  simp [h, ifAzimsFan]

theorem sum_azim_power_sigmaFan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u})
    (i j : ℕ) (hji : j < i) (hin : i < (setOfEdge v V E).ncard) :
    azim x v u ((sigmaFan x V E v)^[i] u) =
      azim x v u ((sigmaFan x V E v)^[j] u) +
        azim x v ((sigmaFan x V E v)^[j] u) ((sigmaFan x V E v)^[i] u) := by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  exact sum2_azim_fan hfan hvu
    ((properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan v u hu_soe j))
    ((properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan v u hu_soe i))
    (azim_lt_power_sigmaFan hfan hvu hne_u i j hji hin).le

theorem sum1_ifAzimsFan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u})
    (i j : ℕ) (hji : j < i) (hin : i < (setOfEdge v V E).ncard) :
    ifAzimsFan x V E v u i =
      ifAzimsFan x V E v u j +
        azim x v ((sigmaFan x V E v)^[j] u) ((sigmaFan x V E v)^[i] u) := by
  simp only [ifAzimsFan, show i ≠ (setOfEdge v V E).ncard by omega,
    show j ≠ (setOfEdge v V E).ncard by omega, ↓reduceIte]
  exact sum_azim_power_sigmaFan hfan hvu hne_u i j hji hin

theorem ulekuub (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u}) (_h1n : (1 : ℕ) < (setOfEdge v V E).ncard) :
    (∀ i j : ℕ, j < i → i < (setOfEdge v V E).ncard →
      ifAzimsFan x V E v u i =
        ifAzimsFan x V E v u j +
          azim x v ((sigmaFan x V E v)^[j] u) ((sigmaFan x V E v)^[i] u)) ∧
    (∑ k ∈ Finset.range (setOfEdge v V E).ncard, azimIfan x V E v u k = 2 * Real.pi) :=
  ⟨fun i j hji hin => sum1_ifAzimsFan hfan hvu hne_u i j hji hin, sum_azims_eq_2pi hfan hvu hne_u⟩

/-! ## Wedge Decomposition (`topology.hl:996-1234`) -/

noncomputable def wedge2Fan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) (i : ℕ) : Set V3 :=
  {y | ifAzimsFan x V E v u i = azim x v u y ∧ y ∈ complementSet x v}

theorem affine_hull_2_fan (x v : V3) :
    (affineSpan ℝ ({x, v} : Set V3) : Set V3) =
      {y | ∃ t1 t2 : ℝ, t1 + t2 = 1 ∧ y = t1 • x + t2 • v} := by
  ext y; constructor
  · intro hy
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
    refine ⟨1 - r, r, by ring, ?_⟩
    rw [← hr]; simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
  · rintro ⟨t1, t2, ht, rfl⟩
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t2, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, show t1 = 1 - t2 by linarith]; module

theorem collinear3_iff_mem_affineSpan {v0 v1 y : V3} (hv0v1 : v0 ≠ v1) :
    Collinear3 v0 v1 y ↔ y ∈ (affineSpan ℝ ({v0, v1} : Set V3) : Set V3) := by
  constructor
  · intro hc
    obtain ⟨c, hsmul⟩ := (collinear3_iff_smul (w := v1) (v := v0) hv0v1.symm).mp hc
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨c, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    exact (sub_eq_iff_eq_add.mp hsmul).symm
  · intro hy
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
    refine (collinear3_iff_smul (w := v1) (v := v0) hv0v1.symm).mpr ⟨r, ?_⟩
    rw [← hr]; simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]

theorem affGt_of_triple {x v w y : V3} (t1 t2 t3 : ℝ) (ht3 : 0 < t3)
    (ht : t1 + t2 + t3 = 1) (hy : y = t1 • x + t2 • v + t3 • w)
    (hxv : x ≠ v) (hxw : x ≠ w) (hvw : v ≠ w) : y ∈ affGt {x, v} {w} :=
  (affGt_pair_iff hxv hxw.symm hvw.symm).mpr
    ⟨t3, ht3, t2, by rw [hy, show t1 = 1 - t2 - t3 by linarith]; module⟩

theorem complementSet_noncollinear {x v y : V3} (hxv : x ≠ v)
    (hy : y ∈ complementSet x v) : ¬ Collinear3 x v y :=
  fun hc => hy ((collinear3_iff_mem_affineSpan hxv).mp hc)

theorem complementSet_of_combo {x v w y : V3} (t1 t2 t3 : ℝ)
    (hw : w ∉ (affineSpan ℝ ({x, v} : Set V3) : Set V3))
    (ht3 : t3 ≠ 0) (ht : t1 + t2 + t3 = 1) (hy : y = t1 • x + t2 • v + t3 • w) :
    y ∈ complementSet x v := fun hyaff => by
  rw [affine_hull_2_fan] at hyaff; obtain ⟨s1, s2, hs, hcombo⟩ := hyaff
  have hq : t3 • w = (s1 - t1) • x + (s2 - t2) • v := by rw [hy] at hcombo; linear_combination (norm := module) hcombo
  have hsub : w = ((s1 - t1) / t3) • x + ((s2 - t2) / t3) • v := by
    apply smul_right_injective V3 ht3
    simp only [hq, smul_add, smul_smul, mul_div_cancel₀ _ ht3]
  exact hw (by rw [affine_hull_2_fan]; exact ⟨(s1 - t1) / t3, (s2 - t2) / t3, by field_simp; linarith, hsub⟩)

theorem azim_of_affGt_combo {y : V3} (hu : ¬ Collinear3 x v u) (hw : ¬ Collinear3 x v w)
    (t1 t2 t3 : ℝ) (ht3 : 0 < t3) (ht : t1 + t2 + t3 = 1)
    (hy : y = t1 • x + t2 • v + t3 • w) : azim x v u w = azim x v u y := by
  have hxv : x ≠ v := fun he => hw (collinear3_of_eq he.symm)
  have hxw : x ≠ w := fun he => hw (collinear3_pair_left he.symm)
  have hvw : v ≠ w := fun he => hw (he ▸ collinear3_pair_right rfl)
  have hyncol : ¬ Collinear3 x v y := complementSet_noncollinear hxv <|
    complementSet_of_combo t1 t2 t3 (fun h => hw ((collinear3_iff_mem_affineSpan hxv).mpr h)) ht3.ne' ht hy
  exact (azim_eq_azim_iff hu hw hyncol).mpr (affGt_of_triple t1 t2 t3 ht3 ht hy hxv hxw hvw)

theorem affGt_subset_wedge2Fan (_hfan : FAN x V E) (_hvu : {v, u} ∈ E)
    (i : ℕ) (hin : i ≠ (setOfEdge v V E).ncard)
    (hncu : ¬ Collinear3 x v u) (hncw : ¬ Collinear3 x v ((sigmaFan x V E v)^[i] u)) :
    affGt {x, v} {(sigmaFan x V E v)^[i] u} ⊆ wedge2Fan x V E v u i := fun y hy => by
  have hxv : x ≠ v := fun he => hncw (collinear3_of_eq he.symm)
  have hxw : x ≠ (sigmaFan x V E v)^[i] u := fun he => hncw (collinear3_pair_left he.symm)
  have hvw : v ≠ (sigmaFan x V E v)^[i] u := fun he => hncw (collinear3_pair_right he.symm)
  obtain ⟨c, hc, hh, hcoeff⟩ := (affGt_pair_iff hxv hxw.symm hvw.symm).mp hy
  have hcombo : y = (1 - c - hh) • x + hh • v + c • (sigmaFan x V E v)^[i] u := by
    rw [sub_eq_iff_eq_add] at hcoeff; rw [hcoeff]; module
  refine ⟨?_, complementSet_of_combo (1 - c - hh) hh c
    (fun hwa => hncw ((collinear3_iff_mem_affineSpan hxv).mpr hwa)) hc.ne' (by ring) hcombo⟩
  simp only [ifAzimsFan, hin, ↓reduceIte]
  exact azim_of_affGt_combo hncu hncw (1 - c - hh) hh c hc (by ring) hcombo

theorem wedge2Fan_subset_affGt (_hfan : FAN x V E) (_hvu : {v, u} ∈ E)
    (i : ℕ) (hin : i ≠ (setOfEdge v V E).ncard)
    (hncu : ¬ Collinear3 x v u) (hncw : ¬ Collinear3 x v ((sigmaFan x V E v)^[i] u)) :
    wedge2Fan x V E v u i ⊆ affGt {x, v} {(sigmaFan x V E v)^[i] u} := fun y ⟨haz, hcomp⟩ => by
  have hxv : x ≠ v := fun he => hncu (collinear3_of_eq he.symm)
  simp only [ifAzimsFan, hin, ↓reduceIte] at haz
  exact (azim_eq_azim_iff hncu hncw (complementSet_noncollinear hxv hcomp)).mp haz

theorem wedge2Fan_eq_affGt (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (i : ℕ) (hin : i ≠ (setOfEdge v V E).ncard)
    (hncu : ¬ Collinear3 x v u) (hncw : ¬ Collinear3 x v ((sigmaFan x V E v)^[i] u)) :
    wedge2Fan x V E v u i = affGt {x, v} {(sigmaFan x V E v)^[i] u} :=
  Set.Subset.antisymm (wedge2Fan_subset_affGt hfan hvu i hin hncu hncw)
    (affGt_subset_wedge2Fan hfan hvu i hin hncu hncw)

theorem wedge2Fan_eq_affGt_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (i : ℕ) (hin : i ≠ (setOfEdge v V E).ncard) :
    wedge2Fan x V E v u i = affGt {x, v} {(sigmaFan x V E v)^[i] u} :=
  wedge2Fan_eq_affGt hfan hvu i hin (fan_not_collinear hfan hvu) <|
    fan_not_collinear hfan ((properties_of_setOfEdge_fan x V E v _ hfan).mpr
      (iterates_mem_setOfEdge hfan v u ((properties_of_setOfEdge_fan x V E v u hfan).mp hvu) i))

end Kepler.Text
