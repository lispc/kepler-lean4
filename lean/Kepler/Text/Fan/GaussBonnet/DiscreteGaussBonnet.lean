/-
Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
Local triangulation, Girard's formula (`sol_faceCone_eq_girard`),
`SUM_SOL = 4*pi`, node angle sum `2*pi`, Frankel connectivity (`C = 1`),
and Discrete Gauss-Bonnet (`planar_hypermapOfFan`, `fullySurrounded_gauss_bonnet_suite`).
-/
module

public import Kepler.Text.Fan.GaussBonnet.FaceBijectionB
public import Kepler.Geom.SolidAngle
public import Kepler.Geom.Volume
public import Kepler.Geom.LuneVolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

set_option autoImplicit false

namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan MeasureTheory Set Classical
open scoped Topology BigOperators

/-! ## Private Helpers -/

private lemma crossV_zero_left' (v : V3) : crossV 0 v = 0 := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]

private lemma not_collinear3_swap {u v : V3} (h : ¬ Collinear3 0 u v) : ¬ Collinear3 0 v u :=
  crossV_ne_zero_iff_not_collinear3.mp
    (by rw [crossV_anticomm]; exact neg_ne_zero.mpr (crossV_ne_zero_iff_not_collinear3.mpr h))

private lemma cramer_3d_div {v1 v2 v3 y : V3} (hdet : dotV (crossV v1 v2) v3 ≠ 0) :
    y = (dotV (crossV v2 v3) y / dotV (crossV v1 v2) v3) • v1 +
        (dotV (crossV v3 v1) y / dotV (crossV v1 v2) v3) • v2 +
        (dotV (crossV v1 v2) y / dotV (crossV v1 v2) v3) • v3 := by
  have h := congrArg ((dotV (crossV v1 v2) v3)⁻¹ • ·) (cramer_3d v1 v2 v3 y)
  simpa only [smul_smul, inv_mul_cancel₀ hdet, one_smul, smul_add, ← div_eq_inv_mul] using h

private lemma azim_lt_of_crossV_pos {v a b c : V3}
    (hnca : ¬ Collinear3 0 v a) (hncb : ¬ Collinear3 0 v b) (hncc : ¬ Collinear3 0 v c)
    (hb : azim 0 v a b < Real.pi) (hbc : 0 < dotV (crossV v b) c) :
    azim 0 v a b < azim 0 v a c := by
  have ⟨hpos, hlt⟩ := (crossV_dot_pos_iff_azim hncb hncc).mp hbc
  by_contra hge
  have hadd := azim_add_of_le hnca hncc hncb (not_lt.mp hge)
  have hcompl := azim_compl hncc hncb
  rcases eq_or_lt_of_le (azim_nonneg 0 v c b) with h0 | hp
  · linarith [(azim_eq_zero_symm hncc hncb).mp h0.symm]
  · simp only [hp.ne', ↓reduceIte] at hcompl; linarith [azim_nonneg 0 v a c]

private lemma mem_sphere_dotV_self {q : V3} (hq : q ∈ Metric.sphere (0 : V3) 1) :
    dotV q q = 1 := by
  rw [dotV_self_eq_norm_sq, show ‖q‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using hq]; norm_num

private lemma finsum_mem_of_img_Iio {α : Type*} {s : Set α} (hs : s.Finite) {k : ℕ} {D : ℕ → α}
    (himg : s = D '' Set.Iio k) (hinj : ∀ i < k, ∀ j < k, D i = D j → i = j) (g : α → ℝ) :
    (∑ᶠ d ∈ s, g d) = ∑ i ∈ Finset.range k, g (D i) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs,
    show hs.toFinset = (Finset.range k).image D by ext d; rw [hs.mem_toFinset, himg]; simp,
    Finset.sum_image (fun i hi j hj => hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))]

private lemma finsum_mem_orbits {α : Type*} {D : Finset α} {f : Equiv.Perm α}
    (hf : PermutesOn f D) (g : α → ℝ) :
    (∑ᶠ d ∈ (↑D : Set α), g d) = ∑ᶠ s ∈ setOfOrbits D f, ∑ᶠ d ∈ s, g d := by
  have hdisj : (setOfOrbits D f).PairwiseDisjoint id := by
    rintro a ⟨xa, -, rfl⟩ b ⟨xb, -, rfl⟩ hne
    exact Set.disjoint_iff_inter_eq_empty.mpr ((orbitMap_disjoint_or_eq hf xa xb).resolve_right hne)
  have hfin : (setOfOrbits D f).Finite :=
    (D.finite_toSet.image (orbitMap f)).subset fun _ ⟨x, hx, hs⟩ => ⟨x, hx, hs⟩
  rw [show (↑D : Set α) = ⋃₀ setOfOrbits D f from sUnion_setOfOrbits hf,
    finsum_mem_sUnion hdisj hfin (fun _ ⟨x, _, hx⟩ => hx ▸ orbitMap_finite hf x)]

private lemma sum_Icc_shift (a b : ℕ → ℝ) : ∀ n : ℕ,
    ∑ j ∈ Finset.Icc 1 (n + 1), (a j + b (j + 1)) =
      a 1 + b (n + 2) + ∑ j ∈ Finset.Icc 2 (n + 1), (a j + b j)
  | 0 => by simp
  | n + 1 => by
    rw [show Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) by ext x; simp; omega,
      Finset.sum_insert (by simp), sum_Icc_shift a b n,
      show Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) by ext x; simp; omega,
      Finset.sum_insert (by simp)]; ring

/-! ## Section 5: Local Triangulation & Girard's Formula (`sol_faceCone_eq_girard`) -/

/-- Any hyperplane `n^⊥` (`n ≠ 0`) in `V3` has Lebesgue measure `0`. -/
theorem volume_dotV_eq_zero {n : V3} (hn : n ≠ 0) :
    volume {y : V3 | dotV n y = 0} = 0 :=
  let L : V3 →ₗ[ℝ] ℝ :=
    { toFun := dotV n, map_add' := dotV_add_right n
      map_smul' := fun c x => by simpa using dotV_smul_right n c x }
  Measure.addHaar_submodule volume (LinearMap.ker L) fun htop =>
    (dotV_self_pos hn).ne' (htop.symm ▸ Submodule.mem_top : n ∈ LinearMap.ker L)

/-- Every open cone `C` (open + closed under `c > 0` scaling) satisfies `sol 0 C = 3 * volume.real (C ∩ ball 0 1)`. -/
theorem sol_zero_of_isOpen_cone {C : Set V3} (hopen : IsOpen C)
    (hcone : ∀ y ∈ C, ∀ t : ℝ, 0 < t → t • y ∈ C) :
    sol 0 C = 3 * volume.real (C ∩ Metric.ball 0 1) := by
  have hm : MeasurableSet (C ∩ Metric.ball 0 1) := hopen.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hrad : radialNorm 1 0 (C ∩ Metric.ball 0 1) :=
    ⟨Set.inter_subset_right, fun u hu t ht htn => by
      simp only [zero_add] at hu ⊢
      exact ⟨hcone u hu.1 t ht, by rwa [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]⟩⟩
  simpa using sol_spec (x := 0) (C := C) (r := 1) zero_lt_one hm hrad

private lemma sol_eq_sum_of_partition_null {ι : Type*} {C P : Set V3} {S : Finset ι} {A : ι → Set V3}
    (hCopen : IsOpen C) (hCcone : ∀ y ∈ C, ∀ t : ℝ, 0 < t → t • y ∈ C)
    (hAopen : ∀ i ∈ S, IsOpen (A i)) (hAcone : ∀ i ∈ S, ∀ y ∈ A i, ∀ t : ℝ, 0 < t → t • y ∈ A i)
    (hsub : ∀ i ∈ S, A i ⊆ C) (hdisj : (S : Set ι).PairwiseDisjoint A)
    (hcov : C ⊆ (⋃ i ∈ S, A i) ∪ P) (hP : volume P = 0) :
    sol 0 C = ∑ i ∈ S, sol 0 (A i) := by
  have hvol : volume (C ∩ Metric.ball 0 1) = ∑ i ∈ S, volume (A i ∩ Metric.ball 0 1) := by
    have h1 : (⋃ i ∈ S, (A i ∩ Metric.ball 0 1)) ⊆ C ∩ Metric.ball 0 1 := by
      rintro y hy; simp only [Set.mem_iUnion] at hy; obtain ⟨i, hi, hyA, hyB⟩ := hy; exact ⟨hsub i hi hyA, hyB⟩
    have h2 : C ∩ Metric.ball 0 1 ⊆ (⋃ i ∈ S, (A i ∩ Metric.ball 0 1)) ∪ P := by
      rintro y ⟨hyC, hyB⟩; rcases hcov hyC with hyU | hyP
      · simp only [Set.mem_iUnion] at hyU; obtain ⟨i, hi, hyA⟩ := hyU; exact Or.inl (Set.mem_biUnion hi ⟨hyA, hyB⟩)
      · exact Or.inr hyP
    rw [le_antisymm ((measure_mono h2).trans ((measure_union_le _ _).trans (by rw [hP, add_zero]))) (measure_mono h1),
      measure_biUnion_finset
        (fun i hi j hj hne => (hdisj hi hj hne).mono Set.inter_subset_left Set.inter_subset_left)
        (fun i hi => (hAopen i hi).measurableSet.inter Metric.isOpen_ball.measurableSet)]
  have hfin : ∀ i ∈ S, volume (A i ∩ Metric.ball 0 1) ≠ ⊤ := fun _ _ =>
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
  rw [sol_zero_of_isOpen_cone hCopen hCcone, Measure.real_def, hvol, ENNReal.toReal_sum hfin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [sol_zero_of_isOpen_cone (hAopen i hi) (hAcone i hi), Measure.real_def]

/-- If `dotV (crossV v1 v2) v3 ≠ 0`, then `{0, v1, v2, v3}` is not `Coplanar`. -/
theorem not_coplanar_of_triple_ne_zero {v1 v2 v3 : V3} (h : dotV (crossV v1 v2) v3 ≠ 0) :
    ¬ Coplanar ({0, v1, v2, v3} : Set V3) := by
  rintro ⟨a, b, c, hsub⟩
  have h0 : (0 : V3) ∈ affineSpan ℝ ({a, b, c} : Set V3) := hsub (by simp)
  have hle : vectorSpan ℝ ({a, b, c} : Set V3) ≤ Submodule.span ℝ ({b - a, c - a} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert a _)]
    refine Submodule.span_le.mpr ?_; rintro y ⟨w, h, rfl⟩
    rcases h with rfl | rfl | rfl <;> first | (simp; done) | exact Submodule.subset_span (by simp)
  have hsp : ∀ x ∈ ({0, v1, v2, v3} : Set V3), ∃ r s : ℝ, x = r • (b - a) + s • (c - a) := fun x hx =>
    let ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp (hle (by simpa using vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan (hsub hx) h0))
    ⟨r, s, hrs.symm⟩
  obtain ⟨r1, s1, h1⟩ := hsp v1 (by simp); obtain ⟨r2, s2, h2⟩ := hsp v2 (by simp); obtain ⟨r3, s3, h3⟩ := hsp v3 (by simp)
  apply h; rw [h1, h2, h3]; set u := b - a; set w := c - a
  simp only [crossV_add_left, crossV_add_right, crossV_smul_left, crossV_smul_right,
    crossV_self, smul_zero, add_zero, zero_add, dotV_add_left, dotV_add_right,
    dotV_smul_left, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right,
    crossV_anticomm w u, dotV_neg_left]; ring

/-- Explicit characterization of `affGt {0} {v1, v2, v3}` when `dotV (crossV v1 v2) v3 > 0`. -/
theorem mem_affGt_zero_triple_iff {v1 v2 v3 y : V3} (hdet : 0 < dotV (crossV v1 v2) v3) :
    y ∈ affGt ({0} : Set V3) {v1, v2, v3} ↔
      0 < dotV (crossV v2 v3) y ∧ 0 < dotV (crossV v3 v1) y ∧ 0 < dotV (crossV v1 v2) y := by
  have h10 : v1 ≠ 0 := fun h => hdet.ne' (by rw [h, crossV_zero_left', dotV_zero_left])
  have h20 : v2 ≠ 0 := fun h => hdet.ne' (by rw [h, crossV_anticomm, crossV_zero_left', neg_zero, dotV_zero_left])
  have h30 : v3 ≠ 0 := fun h => hdet.ne' (by rw [h, dotV_zero_right])
  have h12 : v1 ≠ v2 := fun h => hdet.ne' (by rw [h, crossV_self, dotV_zero_left])
  have h13 : v1 ≠ v3 := fun h => hdet.ne' (by rw [h, crossV_dot_cycle, crossV_dot_self_right])
  have h23 : v2 ≠ v3 := fun h => hdet.ne' (by rw [h, crossV_dot_self_right])
  have hfin : ({0} ∪ {v1, v2, v3} : Set V3).Finite := by simp
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : V3 → M) (h' : ({0} ∪ {v1, v2, v3} : Set V3).Finite),
      ∑ z ∈ h'.toFinset, g z = g 0 + (g v1 + (g v2 + g v3)) := fun g h' => by
    rw [show h'.toFinset = ({0, v1, v2, v3} : Finset V3) by ext z; simp; tauto,
      Finset.sum_insert (by simp [h10.symm, h20.symm, h30.symm]),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
  constructor
  · rintro ⟨f, h', hyeq, hpos, _⟩
    rw [hsum (fun z => f z • z) h', smul_zero, zero_add] at hyeq
    have hdot : dotV (crossV v2 v3) y = f v1 * dotV (crossV v1 v2) v3 ∧
        dotV (crossV v3 v1) y = f v2 * dotV (crossV v1 v2) v3 ∧
        dotV (crossV v1 v2) y = f v3 * dotV (crossV v1 v2) v3 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (rw [hyeq]; simp only [dotV_add_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_self_right, crossV_dot_cycle v2 v3 v1, crossV_dot_cycle v3 v1 v2]; ring)
    exact ⟨hdot.1.symm ▸ mul_pos (hpos v1 (by simp)) hdet,
      hdot.2.1.symm ▸ mul_pos (hpos v2 (by simp)) hdet, hdot.2.2.symm ▸ mul_pos (hpos v3 (by simp)) hdet⟩
  · rintro ⟨h1, h2, h3⟩; set D := dotV (crossV v1 v2) v3
    let a := dotV (crossV v2 v3) y / D; let b := dotV (crossV v3 v1) y / D; let c := dotV (crossV v1 v2) y / D
    let f : V3 → ℝ := fun z => if z = v1 then a else if z = v2 then b else if z = v3 then c else 1 - a - b - c
    refine ⟨f, hfin, ?_, ?_, ?_⟩
    · rw [hsum (fun z => f z • z) hfin, smul_zero, zero_add, ← add_assoc]
      simp only [f, ↓reduceIte, h12.symm, h13.symm, h23.symm]; exact cramer_3d_div hdet.ne'
    · rintro z (rfl | rfl | rfl)
      · simpa [f] using div_pos h1 hdet
      · simpa [f, h12.symm] using div_pos h2 hdet
      · simpa [f, h13.symm, h23.symm] using div_pos h3 hdet
    · rw [hsum f hfin]; simp only [f, h10.symm, h20.symm, h30.symm, h12.symm, h13.symm, h23.symm, ↓reduceIte]; ring

theorem isOpen_affGt_zero_triple {v1 v2 v3 : V3} (hdet : 0 < dotV (crossV v1 v2) v3) :
    IsOpen (affGt ({0} : Set V3) {v1, v2, v3}) := by
  rw [show affGt ({0} : Set V3) {v1, v2, v3} = halfSpace (v2, v3) ∩ halfSpace (v3, v1) ∩ halfSpace (v1, v2) by
    ext y; rw [mem_affGt_zero_triple_iff hdet]; simp [halfSpace, and_assoc]]
  exact ((isOpen_halfSpace _).inter (isOpen_halfSpace _)).inter (isOpen_halfSpace _)

private lemma smul_mem_affGt_zero_triple {v1 v2 v3 y : V3} (hdet : 0 < dotV (crossV v1 v2) v3)
    (hy : y ∈ affGt ({0} : Set V3) {v1, v2, v3}) {t : ℝ} (ht : 0 < t) :
    t • y ∈ affGt ({0} : Set V3) {v1, v2, v3} := by
  rw [mem_affGt_zero_triple_iff hdet] at hy ⊢
  simp only [dotV_smul_right]; exact ⟨mul_pos ht hy.1, mul_pos ht hy.2.1, mul_pos ht hy.2.2⟩

/-- Solid angle of an open solid triangle `affGt {0} {v1, v2, v3}` equals Girard's formula. -/
theorem sol_affGt_zero_triple {v1 v2 v3 : V3} (hdet : 0 < dotV (crossV v1 v2) v3) :
    sol 0 (affGt ({0} : Set V3) {v1, v2, v3}) =
      dihV 0 v1 v2 v3 + dihV 0 v2 v3 v1 + dihV 0 v3 v1 v2 - Real.pi := by
  have hopen := isOpen_affGt_zero_triple hdet
  rw [sol_zero_of_isOpen_cone hopen (fun _ hy _ ht => smul_mem_affGt_zero_triple hdet hy ht),
    Measure.real_def, Set.inter_comm]
  have hvol := volume_solid_triangle (v0 := 0) (v1 := v1) (v2 := v2) (v3 := v3) (r := 1)
    zero_lt_one (not_coplanar_of_triple_ne_zero hdet.ne')
  have hne : (Metric.ball (0 : V3) 1 ∩ affGt ({0} : Set V3) {v1, v2, v3}).Nonempty := by
    have hu_in : v1 + v2 + v3 ∈ affGt ({0} : Set V3) {v1, v2, v3} := (mem_affGt_zero_triple_iff hdet).mpr
      ⟨by simp only [dotV_add_right, crossV_dot_self_left, crossV_dot_self_right, add_zero,
          crossV_dot_cycle v2 v3 v1, crossV_dot_cycle v3 v1 v2]; exact hdet,
       by simp only [dotV_add_right, crossV_dot_self_left, crossV_dot_self_right, add_zero, zero_add,
          crossV_dot_cycle v3 v1 v2]; exact hdet,
       by simp only [dotV_add_right, crossV_dot_self_left, crossV_dot_self_right, add_zero, zero_add]; exact hdet⟩
    have hu0 : 0 < ‖v1 + v2 + v3‖ := norm_pos_iff.mpr fun h0 => by
      have := ((mem_affGt_zero_triple_iff hdet).mp hu_in).1; rw [h0, dotV_zero_right] at this; exact lt_irrefl 0 this
    refine ⟨(2 * ‖v1 + v2 + v3‖)⁻¹ • (v1 + v2 + v3), ?_, smul_mem_affGt_zero_triple hdet hu_in (by positivity)⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [show (2 * ‖v1 + v2 + v3‖)⁻¹ * ‖v1 + v2 + v3‖ = 1 / 2 by field_simp]
  have hvol_pos := (Metric.isOpen_ball.inter hopen).measure_pos volume hne
  rw [hvol] at hvol_pos ⊢; rw [ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp hvol_pos).le]; ring

/-- Cyclic enumeration of a finite orbit of `f : Equiv.Perm α` with `PermutesOn f D`. -/
theorem exists_orbit_enum {α : Type*} [DecidableEq α] {D : Finset α} {f : Equiv.Perm α}
    (hf : PermutesOn f D) {d0 : α} :
    let k := (orbitMap f d0).ncard
    0 < k ∧ (f ^ k) d0 = d0 ∧
    (∀ i < k, ∀ j < k, (f ^ i) d0 = (f ^ j) d0 → i = j) ∧
    orbitMap f d0 = (fun i : ℕ => (f ^ i) d0) '' (Set.Iio k) := by
  have : Finite (orbitMap f d0) := (orbitMap_finite hf d0).to_subtype
  have hdiff : ∀ {i j : ℕ}, i < j → (f ^ i) d0 = (f ^ j) d0 → (f ^ (j - i)) d0 = d0 := fun {i j} hlt hij => by
    rw [show j = i + (j - i) by omega, pow_add, Equiv.Perm.mul_apply] at hij; exact (f ^ i).injective hij.symm
  have hex_pos : ∃ n : ℕ, 0 < n ∧ (f ^ n) d0 = d0 := by
    obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (⟨(f ^ n) d0, pow_apply_mem_orbitMap f n d0⟩ : orbitMap f d0))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨j - i, by omega, hdiff hlt (congrArg Subtype.val hij)⟩
    · exact ⟨i - j, by omega, hdiff hlt (congrArg Subtype.val hij).symm⟩
  classical
  set m := Nat.find hex_pos; have hm_spec := Nat.find_spec hex_pos
  have hm_inj : ∀ i < m, ∀ j < m, (f ^ i) d0 = (f ^ j) d0 → i = j := fun i hi j hj hij => by
    by_contra hne; wlog hlt : i < j generalizing i j with H
    · exact H j hj i hi hij.symm (Ne.symm hne) (by omega)
    exact Nat.find_min hex_pos (by omega : j - i < m) ⟨by omega, hdiff hlt hij⟩
  have hmul : ∀ q : ℕ, (f ^ (m * q)) d0 = d0 := fun q => by
    induction q with | zero => simp | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hm_spec.2, ih]
  have horb : orbitMap f d0 = (fun i : ℕ => (f ^ i) d0) '' (Set.Iio m) := by
    ext x; constructor
    · rintro ⟨n, rfl⟩; refine ⟨n % m, Nat.mod_lt n hm_spec.1, ?_⟩
      conv_rhs => rw [show n = n % m + m * (n / m) by linarith [Nat.div_add_mod n m], pow_add, Equiv.Perm.mul_apply, hmul]
    · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have hcard_eq : (orbitMap f d0).ncard = m := by
    rw [horb, show (Set.Iio m : Set ℕ) = ↑(Finset.range m) by ext i; simp, ← Finset.coe_image, Set.ncard_coe_finset,
      Finset.card_image_of_injOn (fun i hi j hj => hm_inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)), Finset.card_range]
  simpa only [hcard_eq] using ⟨hm_spec.1, hm_spec.2, hm_inj, horb⟩

/-- Node orbit completeness AND `∑_{d ∈ node} azimFan d = 2π`! -/
theorem node_orbit_full_and_sum_azim_two_pi {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard)
    {d0 : V3 × V3} (hd0 : d0 ∈ (hypermapOfFan 0 V E hfan).darts) :
    ((hypermapOfFan 0 V E hfan).node d0 = {d : V3 × V3 | d.1 = d0.1 ∧ d.2 ∈ setOfEdge d0.1 V E}) ∧
    (∑ᶠ d ∈ (hypermapOfFan 0 V E hfan).node d0, azimFan 0 V E d.1 d.2) = 2 * Real.pi := by
  set H := hypermapOfFan 0 V E hfan; set v := d0.1; set n := H.node d0
  have hcard_v := hcard v (fan_mem_of_edge hfan ((finite_dart1_fan hfan).mem_toFinset.mp hd0)).1
  obtain ⟨hm_pos, hD_per, hD_inj, hn_img⟩ := exists_orbit_enum H.nodeMap_permutes (d0 := d0)
  set m := n.ncard; set D : ℕ → V3 × V3 := fun i => (H.nodeMap ^ i) d0; set w : ℕ → V3 := fun i => (D i).2
  have hm_pos' : 0 < m := hm_pos; have hn_img' : n = D '' Set.Iio m := hn_img
  have hD_inj' : ∀ i < m, ∀ j < m, D i = D j → i = j := hD_inj
  have hD_H : ∀ i, D i ∈ H.darts := fun i => H.nodeMap_permutes.pow_apply_mem i hd0
  have hD_fst : ∀ i, (D i).1 = v := fun i => by
    induction i with
    | zero => rfl
    | succ k ih => change ((H.nodeMap ^ (k + 1)) d0).1 = v; rw [pow_succ', Equiv.Perm.mul_apply, hypermapOfFan_nodeMap_apply hfan (hD_H k)]; exact ih
  have hD_succ : ∀ i, w (i + 1) = sigmaFan 0 V E v (w i) := fun i => by
    change ((H.nodeMap ^ (i + 1)) d0).2 = _
    rw [pow_succ', Equiv.Perm.mul_apply, hypermapOfFan_nodeMap_apply hfan (hD_H i), nFanPair, hD_fst i]
  have hw_edge : ∀ i, {v, w i} ∈ E := fun i => hD_fst i ▸ ((finite_dart1_fan hfan).mem_toFinset.mp (hD_H i))
  have hw_mem : ∀ i, w i ∈ setOfEdge v V E := fun i => (properties_of_setOfEdge_fan 0 V E v (w i) hfan).mp (hw_edge i)
  have hw_nc : ∀ i, ¬ Collinear3 0 v (w i) := fun i => hfan.2.2.2.2.1 _ (hw_edge i)
  have hw_inj : ∀ i < m, ∀ j < m, w i = w j → i = j := fun i hi j hj h => hD_inj' i hi j hj (Prod.ext ((hD_fst i).trans (hD_fst j).symm) h)
  have hw_per : w m = w 0 := congrArg Prod.snd hD_per
  have hne_sing : ∀ u ∈ setOfEdge v V E, setOfEdge v V E ≠ {u} := fun u _ hs => by rw [hs, Set.ncard_singleton] at hcard_v; omega
  have hm2 : 2 ≤ m := by
    by_contra hlt; have h01 : w 1 = w 0 := (show m = 1 by omega) ▸ hw_per
    rw [hD_succ 0] at h01; exact (SIGMA_FAN (hne_sing (w 0) (hw_mem 0)) hfan (hw_mem 0)).2.1 h01
  have haz_pos : ∀ {u1 u2 : V3}, {v, u1} ∈ E → {v, u2} ∈ E → u1 ≠ u2 → 0 < azim 0 v u1 u2 :=
    fun {u1 u2} he1 he2 hne => lt_of_le_of_ne (azim_nonneg 0 v u1 u2) fun h0 => hne (unique_azim0_point_fan hfan he1 he2 h0.symm)
  set θ : ℕ → ℝ := fun i => azim 0 v (w 0) (w i)
  have hstep : ∀ i, i + 1 < m → θ i < θ (i + 1) ∧ azim 0 v (w i) (w (i + 1)) = θ (i + 1) - θ i := fun i hi => by
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · have hpos := haz_pos (hw_edge 0) (hw_edge 1) (fun h => by have := hw_inj 0 hm_pos' 1 hi h; omega)
      exact ⟨by simpa [θ, azim_self] using hpos, by simp [θ, azim_self]⟩
    · have hne0 : w (i + 1) ≠ w 0 := fun h => by have := hw_inj (i + 1) hi 0 hm_pos' h; omega
      have hnei : w (i + 1) ≠ w i := fun h => by have := hw_inj (i + 1) hi i (by omega) h; omega
      have hne0i : w i ≠ w 0 := fun h => by have := hw_inj i (by omega) 0 hm_pos' h; omega
      have hlt : θ i < θ (i + 1) := by
        by_contra hge
        have hadd := azim_add_of_le (hw_nc 0) (hw_nc (i + 1)) (hw_nc i) (not_lt.mp hge)
        have hpos_i1 := haz_pos (hw_edge 0) (hw_edge (i + 1)) hne0.symm
        have hcompl1 := azim_compl (hw_nc (i + 1)) (hw_nc i); have hcompl2 := azim_compl (hw_nc 0) (hw_nc i)
        simp only [(haz_pos (hw_edge (i + 1)) (hw_edge i) hnei).ne',
          (haz_pos (hw_edge 0) (hw_edge i) hne0i.symm).ne', ↓reduceIte] at hcompl1 hcompl2
        have hmin := (SIGMA_FAN (hne_sing (w i) (hw_mem i)) hfan (hw_mem i)).2.2 (w 0) (hw_mem 0) hne0i.symm
        rw [← hD_succ i] at hmin; linarith
      exact ⟨hlt, by linarith [azim_add_of_le (hw_nc 0) (hw_nc i) (hw_nc (i + 1)) hlt.le]⟩
  have hlast : azim 0 v (w (m - 1)) (w m) = 2 * Real.pi - θ (m - 1) := by
    rw [hw_per]; have hpos := haz_pos (hw_edge 0) (hw_edge (m - 1)) (fun h => by have := hw_inj 0 hm_pos' (m - 1) (by omega) h; omega)
    simpa [hpos.ne'] using azim_compl (hw_nc 0) (hw_nc (m - 1))
  constructor
  · ext d; constructor
    · intro hd; rw [hn_img'] at hd; obtain ⟨i, _, rfl⟩ := hd; exact ⟨hD_fst i, hw_mem i⟩
    · rintro ⟨hd1, hd2⟩; by_contra hnot
      have heu := (properties_of_setOfEdge_fan 0 V E v d.2 hfan).mpr hd2
      have hne_all : ∀ i < m, d.2 ≠ w i := fun i hi heq => hnot <| by rw [hn_img']; exact ⟨i, hi, Prod.ext ((hD_fst i).trans hd1.symm) heq.symm⟩
      set S_lt := (Finset.range m).filter (fun i => θ i < azim 0 v (w 0) d.2)
      have h0_in : 0 ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos', by simpa [θ, azim_self] using haz_pos (hw_edge 0) heu (hne_all 0 hm_pos').symm⟩
      set i := S_lt.max' ⟨0, h0_in⟩
      obtain ⟨hi_r, hθi_lt⟩ := Finset.mem_filter.mp (Finset.max'_mem S_lt ⟨0, h0_in⟩)
      have hadd1 := azim_add_of_le (hw_nc 0) (hw_nc i) (hfan.2.2.2.2.1 _ heu) hθi_lt.le
      have hmin := (SIGMA_FAN (hne_sing (w i) (hw_mem i)) hfan (hw_mem i)).2.2 d.2 hd2 (hne_all i (Finset.mem_range.mp hi_r))
      rw [← hD_succ i] at hmin
      by_cases hi_last : i + 1 < m
      · have hnot_lt : ¬ (θ (i + 1) < azim 0 v (w 0) d.2) := fun hlt' => by
          have := Finset.le_max' S_lt (i + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_last, hlt'⟩); omega
        have hne_eq : azim 0 v (w 0) d.2 ≠ θ (i + 1) := fun heq => hne_all (i + 1) hi_last (unique_azim_point_fan hfan (hw_edge 0) heu (hw_edge (i + 1)) heq)
        linarith [lt_of_le_of_ne (not_lt.mp hnot_lt) hne_eq, (hstep i hi_last).2]
      · have hi_eq : i = m - 1 := by have := Finset.mem_range.mp hi_r; omega
        rw [hi_eq, show m - 1 + 1 = m by omega] at hmin; rw [hi_eq] at hadd1
        linarith [hlast, azim_lt_two_pi 0 v (w 0) d.2]
  · rw [finsum_mem_of_img_Iio (Hypermap.node_finite H d0) hn_img' hD_inj',
      Finset.sum_congr (g := fun i => azim 0 v (w i) (w (i + 1))) rfl fun i _ => by rw [hD_fst i]; simp only [azimFan, hcard_v, ↓reduceIte, hD_succ i, w]]
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_congr (g := fun i => θ (i + 1) - θ i) rfl fun i hi => (hstep i (by simp at hi; omega)).2,
      Finset.sum_range_sub θ (m - 1), show m - 1 + 1 = m by omega, hlast]; simp [θ, azim_self]

/-- **Girard's Formula for every convex face cone (`conformingSolidAngleFan`)**. -/
theorem sol_faceCone_eq_girard {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet) :
    sol 0 (faceCone f) = 2 * Real.pi + ∑ᶠ d ∈ f, (azimFan 0 V E d.1 d.2 - Real.pi) := by
  set H := hypermapOfFan 0 V E hfan; have ⟨d0, hd0, hfeq⟩ := hf
  have hf_fin : f.Finite := hfeq ▸ Hypermap.face_finite H d0
  set k := f.ncard; have hk3 : 3 ≤ k := face_ncard_ge_three hfan hcard h80 hf
  have hEnum := exists_orbit_enum H.faceMap_permutes (d0 := d0)
  rw [hfeq] at hEnum; obtain ⟨hk_pos, hD_per, hD_inj, hf_img⟩ := hEnum
  set D : ℕ → V3 × V3 := fun i => (H.faceMap ^ i) d0; set v : ℕ → V3 := fun i => (D i).1
  have hD_in_f : ∀ i, D i ∈ f := fun i => hfeq ▸ pow_apply_mem_orbitMap H.faceMap i d0
  have hD_in_H : ∀ i, D i ∈ H.darts := fun i => H.faceMap_permutes.pow_apply_mem i hd0
  have hD_in_1 : ∀ i, D i ∈ dart1OfFan V E := fun i => (finite_dart1_fan hfan).mem_toFinset.mp (hD_in_H i)
  have hD_succ : ∀ i, D (i + 1) = fFanPair 0 V E (D i) := fun i => by
    change (H.faceMap ^ (i + 1)) d0 = _; rw [pow_succ', Equiv.Perm.mul_apply]; exact hypermapOfFan_faceMap_apply hfan (hD_in_H i)
  have hD_snd : ∀ i, (D i).2 = v (i + 1) := fun i => by simp only [v, hD_succ i, fFanPair]
  have hD_pair : ∀ i, D i = (v i, v (i + 1)) := fun i => Prod.ext rfl (hD_snd i)
  have hD_per' : ∀ i, D (i + k) = D i := fun i => by
    change (H.faceMap ^ (i + k)) d0 = (H.faceMap ^ i) d0; rw [pow_add, Equiv.Perm.mul_apply, hD_per]
  have hv_per : ∀ i, v (i + k) = v i := fun i => congrArg Prod.fst (hD_per' i)
  have hv_edge : ∀ i, {v i, v (i + 1)} ∈ E := fun i => hD_snd i ▸ hD_in_1 i
  have hv_nc : ∀ i, ¬ Collinear3 0 (v i) (v (i + 1)) := fun i => hfan.2.2.2.2.1 _ (hv_edge i)
  have hσ_step : ∀ i, sigmaFan 0 V E (v (i + 1)) (v (i + 2)) = v i := fun i => by
    have he_sw : {(D i).2, (D i).1} ∈ E := Set.pair_comm _ _ ▸ hD_in_1 i
    have hinv : (D (i + 1)).2 = inverse1SigmaFan 0 V E (D i).2 (D i).1 := hD_succ i ▸ (inverse_sigma_fan_eq_inverse1 hfan he_sw).symm
    have hspec := (INVERSE1_SIGMA_FAN (v := (D i).2) hfan).2.1 (D i).1 he_sw
    rwa [← hinv, hD_snd i, hD_snd (i + 1)] at hspec
  have hv_inj : ∀ i < k, ∀ j < k, v i = v j → i = j := fun i hi j hj hvij => by
    have hnode : D j ∈ H.node (D i) := by
      rw [(node_orbit_full_and_sum_azim_two_pi hfan hcard (hD_in_H i)).1]
      exact ⟨hvij.symm, (properties_of_setOfEdge_fan 0 V E (D i).1 (D j).2 hfan).mp (by change {v i, (D j).2} ∈ E; rw [hvij]; exact hD_in_1 j)⟩
    have hface : D j ∈ H.face (D i) := ⟨j + k - i, by
      change (H.faceMap ^ (j + k - i)) ((H.faceMap ^ i) d0) = D j
      rw [← Equiv.Perm.mul_apply, ← pow_add, show j + k - i + i = j + k by omega]; exact hD_per' j⟩
    exact hD_inj i hi j hj (Set.mem_singleton_iff.mp <| (simple_hypermapOfFan hfan hcard h80 (D i) (hD_in_H i)) ▸ ⟨hnode, hface⟩).symm
  have hstrict : ∀ i < k, ∀ m < k, m ≠ i → v m ≠ v (i + 1) → 0 < dotV (crossV (v i) (v (i + 1))) (v m) := fun i hi m hm hmi hmi1 => by
    simpa only [hD_pair i] using face_vertex_strict_pos hfan hcard h80 hf (hD_in_f i) (hD_in_f m)
      (fun heq => hmi (hv_inj m hm i hi heq)) (by simpa [hD_snd i] using hmi1)
  have hdet_pos : ∀ j, 1 ≤ j → j ≤ k - 2 → 0 < dotV (crossV (v 0) (v j)) (v (j + 1)) := fun j hj1 hj2 => by
    rw [crossV_dot_cycle (v 0) (v j) (v (j + 1))]
    exact hstrict j (by omega) 0 (by omega) (by omega) (fun heq => by have := hv_inj 0 (by omega) (j + 1) (by omega) heq; omega)
  have hnc_v0 : ∀ j, 1 ≤ j → j ≤ k - 1 → ¬ Collinear3 0 (v 0) (v j) := fun j hj1 hj2 => by
    by_cases hlt : j ≤ k - 2
    · exact crossV_ne_zero_iff_not_collinear3.mp fun h0 => (hdet_pos j hj1 hlt).ne' (by rw [h0, dotV_zero_left])
    · rw [show j = k - 1 by omega]
      have hk_eq : v (k - 1 + 1) = v 0 := by rw [show k - 1 + 1 = 0 + k by omega, hv_per]
      have h1 : 0 < dotV (crossV (v (k - 1)) (v 0)) (v 1) := hk_eq ▸
        hstrict (k - 1) (by omega) 1 (by omega) (by omega) (fun heq => by rw [hk_eq] at heq; have := hv_inj 1 (by omega) 0 (by omega) heq; omega)
      exact crossV_ne_zero_iff_not_collinear3.mp fun h0 => h1.ne' (by rw [crossV_anticomm, h0, neg_zero, dotV_zero_left])
  set α : ℕ → ℝ := fun j => azim 0 (v 0) (v 1) (v j)
  have hα_lt_pi : ∀ j, 1 ≤ j → j ≤ k - 1 → α j < Real.pi := fun j hj1 hj2 => by
    rcases eq_or_lt_of_le hj1 with rfl | _
    · simpa [α, azim_self] using Real.pi_pos
    · exact ((crossV_dot_pos_iff_azim (hnc_v0 1 (by omega) (by omega)) (hnc_v0 j hj1 hj2)).mp
        (hstrict 0 (by omega) j (by omega) (by omega) (fun heq => by have := hv_inj j (by omega) 1 (by omega) heq; omega))).2
  have hα_strict : ∀ j, 1 ≤ j → j ≤ k - 2 → α j < α (j + 1) ∧ α (j + 1) = α j + azim 0 (v 0) (v j) (v (j + 1)) := fun j hj1 hj2 => by
    have hlt := azim_lt_of_crossV_pos (hnc_v0 1 (by omega) (by omega)) (hnc_v0 j hj1 (by omega))
      (hnc_v0 (j + 1) (by omega) (by omega)) (hα_lt_pi j hj1 (by omega)) (hdet_pos j hj1 hj2)
    exact ⟨hlt, azim_add_of_le (hnc_v0 1 (by omega) (by omega)) (hnc_v0 j hj1 (by omega)) (hnc_v0 (j + 1) (by omega) (by omega)) hlt.le⟩
  have hα_mono : ∀ {i j}, 1 ≤ i → i ≤ j → j ≤ k - 1 → α i ≤ α j := fun {i j} hi hij hj => by
    induction j with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hα_strict m (by omega) (by omega)).1.le
  set T : ℕ → Set V3 := fun j => affGt ({0} : Set V3) {v 0, v j, v (j + 1)}
  have hT_sub : ∀ j ∈ Finset.Icc 1 (k - 2), T j ⊆ faceCone f := fun j hj y hy => by
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; have hdet := hdet_pos j hj1 hj2
    have hmem := (mem_affGt_zero_triple_iff hdet).mp hy
    have ha := div_pos hmem.1 hdet; have hb := div_pos hmem.2.1 hdet; have hc := div_pos hmem.2.2 hdet
    simp only [faceCone, Set.mem_iInter]; intro d hd_f; rw [hf_img] at hd_f; obtain ⟨i, hi, rfl⟩ := hd_f
    have hi_lt : i < k := hi; change 0 < dotV (crossV (D i).1 (D i).2) y
    rw [hD_pair i, cramer_3d_div (y := y) hdet.ne', dotV_add_right, dotV_add_right, dotV_smul_right, dotV_smul_right, dotV_smul_right]
    have hnn : ∀ m < k, 0 ≤ dotV (crossV (v i) (v (i + 1))) (v m) := fun m hm => by
      by_cases h1 : m = i
      · subst h1; rw [crossV_dot_self_left]
      · by_cases h2 : v m = v (i + 1)
        · rw [h2, crossV_dot_self_right]
        · exact (hstrict i hi_lt m hm h1 h2).le
    have h0_nn := hnn 0 (by omega); have hj_nn := hnn j (by omega); have hj1_nn := hnn (j + 1) (by omega)
    have hbad : ∀ m < k, ¬ (0 < dotV (crossV (v i) (v (i + 1))) (v m)) → m = i ∨ v m = v (i + 1) := fun m hm h => by
      by_contra h'; push Not at h'; exact h (hstrict i hi_lt m hm h'.1 h'.2)
    by_contra hle
    have heq_v : ∀ a < k, ∀ b < k, v a = v (i + 1) → v b = v (i + 1) → a = b := fun a ha b hb h1 h2 => hv_inj a ha b hb (h1.trans h2.symm)
    rcases hbad 0 (by omega) (by nlinarith) with h0 | h0 <;> rcases hbad j (by omega) (by nlinarith) with hj' | hj' <;>
      rcases hbad (j + 1) (by omega) (by nlinarith) with hj1' | hj1' <;>
      first | omega | (have := heq_v _ (by omega) _ (by omega) h0 hj'; omega)
            | (have := heq_v _ (by omega) _ (by omega) h0 hj1'; omega) | (have := heq_v _ (by omega) _ (by omega) hj' hj1'; omega)
  have hy_fc_az : ∀ {y}, y ∈ faceCone f →
      ¬ Collinear3 0 (v 0) y ∧ 0 < azim 0 (v 0) (v 1) y ∧ azim 0 (v 0) (v 1) y < α (k - 1) ∧ azim 0 (v 0) (v 1) y < Real.pi := fun {y} hy => by
    have hnc1 := hnc_v0 1 (by omega) (by omega)
    have hy_d0 : 0 < dotV (crossV (v 0) (v 1)) y := by simpa [hD_pair 0, halfSpace] using Set.mem_iInter₂.mp hy (D 0) (hD_in_f 0)
    have hy_dlast : 0 < dotV (crossV (v (k - 1)) (v 0)) y := by
      have := Set.mem_iInter₂.mp hy (D (k - 1)) (hD_in_f (k - 1)); rwa [hD_pair (k - 1), show k - 1 + 1 = 0 + k by omega, hv_per] at this
    have hncy := not_collinear3_of_crossV_dot_ne_zero hy_d0.ne'
    have ⟨hy_pos, hy_pi⟩ := (crossV_dot_pos_iff_azim hnc1 hncy).mp hy_d0
    exact ⟨hncy, hy_pos, azim_lt_of_crossV_pos hnc1 hncy (hnc_v0 (k - 1) (by omega) (by omega)) hy_pi
      (by rw [crossV_dot_cycle (v 0) y (v (k - 1)), crossV_dot_cycle y (v (k - 1)) (v 0)]; exact hy_dlast), hy_pi⟩
  have hT_disj : (Finset.Icc 1 (k - 2) : Set ℕ).PairwiseDisjoint T := by
    intro j1 hj1 j2 hj2 hne; rw [Finset.mem_coe, Finset.mem_Icc] at hj1 hj2
    wlog hlt : j1 < j2 generalizing j1 j2 with H
    · exact (H hj2 hj1 hne.symm (by omega)).symm
    rw [Function.onFun, Set.disjoint_left]; intro y hy1 hy2
    have ⟨hncy, _, _, hy_pi⟩ := hy_fc_az (hT_sub j1 (Finset.mem_Icc.mpr hj1) hy1)
    have hm1 := (mem_affGt_zero_triple_iff (hdet_pos j1 hj1.1 hj1.2)).mp hy1
    have hm2 := (mem_affGt_zero_triple_iff (hdet_pos j2 hj2.1 hj2.2)).mp hy2
    have h_ub := azim_lt_of_crossV_pos (hnc_v0 1 (by omega) (by omega)) hncy (hnc_v0 (j1 + 1) (by omega) (by omega)) hy_pi
      (by rw [crossV_dot_cycle (v 0) y (v (j1 + 1)), crossV_dot_cycle y (v (j1 + 1)) (v 0)]; exact hm1.2.1)
    have h_lb := azim_lt_of_crossV_pos (hnc_v0 1 (by omega) (by omega)) (hnc_v0 j2 hj2.1 (by omega)) hncy (hα_lt_pi j2 hj2.1 (by omega)) hm2.2.2
    linarith [hα_mono (by omega : 1 ≤ j1 + 1) (Nat.succ_le_of_lt hlt) (by omega)]
  set P : Set V3 := ⋃ j ∈ Finset.Icc 2 (k - 2), {y : V3 | dotV (crossV (v 0) (v j)) y = 0}
  have hP_null : volume P = 0 := (measure_biUnion_null_iff (Finset.Icc 2 (k - 2)).countable_toSet).mpr fun j hj => by
    rw [Finset.mem_coe, Finset.mem_Icc] at hj; exact volume_dotV_eq_zero (crossV_ne_zero_iff_not_collinear3.mpr (hnc_v0 j (by omega) (by omega)))
  have hcover : faceCone f ⊆ (⋃ j ∈ Finset.Icc 1 (k - 2), T j) ∪ P := fun y hy => by
    by_cases hyP : y ∈ P
    · exact Or.inr hyP
    left
    have hnc1 := hnc_v0 1 (by omega) (by omega); have ⟨hncy, hy_pos, hy_lt_last, _⟩ := hy_fc_az hy
    set S_lt := (Finset.Icc 1 (k - 2)).filter (fun j => α j < azim 0 (v 0) (v 1) y)
    have h1_in : 1 ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simpa [α, azim_self] using hy_pos⟩
    set j := S_lt.max' ⟨1, h1_in⟩
    obtain ⟨hj_icc, hαj_lt⟩ := Finset.mem_filter.mp (Finset.max'_mem S_lt ⟨1, h1_in⟩)
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj_icc
    have hy_lt_j1 : azim 0 (v 0) (v 1) y < α (j + 1) := by
      by_cases hj_last : j + 1 = k - 1
      · rwa [hj_last]
      · have hnot_lt : ¬ (α (j + 1) < azim 0 (v 0) (v 1) y) := fun hlt' => by
          have := Finset.le_max' S_lt (j + 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt'⟩); omega
        refine lt_of_le_of_ne (not_lt.mp hnot_lt) fun heq => hyP <| Set.mem_biUnion (x := j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) <| by
          have hncj1 := hnc_v0 (j + 1) (by omega) (by omega); obtain ⟨_, _, hdot⟩ := crossV_dot_eq_mul_sin_azim hncj1 hncy
          have h0 : azim 0 (v 0) (v (j + 1)) y = 0 := by linarith [azim_add_of_le hnc1 hncj1 hncy heq.symm.le]
          change dotV (crossV (v 0) (v (j + 1))) y = 0; rw [hdot, h0, Real.sin_zero, mul_zero]
    refine Set.mem_biUnion hj_icc ((mem_affGt_zero_triple_iff (hdet_pos j hj1 hj2)).mpr ?_)
    have hncj := hnc_v0 j hj1 (by omega); have hncj1 := hnc_v0 (j + 1) (by omega) (by omega)
    have hadd1 := azim_add_of_le hnc1 hncj hncy hαj_lt.le; have hadd2 := azim_add_of_le hnc1 hncy hncj1 hy_lt_j1.le
    refine ⟨by simpa [hD_pair j, halfSpace] using Set.mem_iInter₂.mp hy (D j) (hD_in_f j), ?_,
      (crossV_dot_pos_iff_azim hncj hncy).mpr ⟨by linarith, by linarith [azim_nonneg 0 (v 0) (v 1) (v j)]⟩⟩
    rw [crossV_dot_cycle (v (j + 1)) (v 0) y]
    exact (crossV_dot_pos_iff_azim hncy hncj1).mpr ⟨by linarith, by linarith [hα_lt_pi (j + 1) (by omega) (by omega)]⟩
  have hsol_sum := sol_eq_sum_of_partition_null (isOpen_faceCone hf_fin) (fun _ hy _ ht => smul_mem_faceCone hy ht)
    (fun j hj => isOpen_affGt_zero_triple (hdet_pos j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2))
    (fun j hj _ hy _ ht => smul_mem_affGt_zero_triple (hdet_pos j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2) hy ht)
    hT_sub hT_disj hcover hP_null
  have hazim_eq_azimFan : ∀ i < k, azimFan 0 V E (v i) (v (i + 1)) = azim 0 (v i) (v (i + 1)) (v (i + k - 1)) := fun i _ => by
    simp only [azimFan, hcard (v i) (fan_mem_of_edge hfan (hv_edge i)).1, ↓reduceIte]
    have hσ := hσ_step (i + k - 1); rw [show i + k - 1 + 1 = i + k by omega, show i + k - 1 + 2 = (i + 1) + k by omega, hv_per i, hv_per (i + 1)] at hσ; rw [hσ]
  have hT_girard : ∀ j ∈ Finset.Icc 1 (k - 2),
      sol 0 (T j) = azim 0 (v 0) (v j) (v (j + 1)) + (azim 0 (v j) (v (j + 1)) (v 0) + azim 0 (v (j + 1)) (v 0) (v j)) - Real.pi := fun j hj => by
    rw [Finset.mem_Icc] at hj; have hdet := hdet_pos j hj.1 hj.2; rw [sol_affGt_zero_triple hdet]
    have hnc0j := hnc_v0 j hj.1 (by omega); have hnc0j1 := hnc_v0 (j + 1) (by omega) (by omega)
    have hncj0 := not_collinear3_swap hnc0j; have hncj10 := not_collinear3_swap hnc0j1
    rw [azim_dihv_same hnc0j hnc0j1 ((crossV_dot_pos_iff_azim hnc0j hnc0j1).mp hdet).2,
      azim_dihv_same (hv_nc j) hncj0 ((crossV_dot_pos_iff_azim (hv_nc j) hncj0).mp (by rwa [← crossV_dot_cycle (v 0) (v j) (v (j + 1))])).2,
      azim_dihv_same hncj10 (not_collinear3_swap (hv_nc j)) ((crossV_dot_pos_iff_azim hncj10 (not_collinear3_swap (hv_nc j))).mp
        (by rwa [crossV_dot_cycle (v (j + 1)) (v 0) (v j)])).2]; ring
  have hsplit_vj : ∀ j, 2 ≤ j → j ≤ k - 2 →
      azim 0 (v j) (v (j + 1)) (v 0) + azim 0 (v j) (v 0) (v (j - 1)) = azimFan 0 V E (v j) (v (j + 1)) := fun j hj2 hjk => by
    have hnc2 : ¬ Collinear3 0 (v j) (v (j - 1)) := by have := not_collinear3_swap (hv_nc (j - 1)); rwa [show j - 1 + 1 = j by omega] at this
    have ⟨hpos_f, hlt_f⟩ := h80 (v j) (v (j + 1)) (hv_edge j)
    have hσj : sigmaFan 0 V E (v j) (v (j + 1)) = v (j - 1) := by have := hσ_step (j - 1); rwa [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at this
    rw [hσj] at hpos_f hlt_f
    have h0_wedge : v 0 ∈ wedge 0 (v j) (v (j + 1)) (v (j - 1)) := by
      rw [wedge_eq_inter_halfSpaces (hv_nc j) hnc2 hpos_f hlt_f]
      refine ⟨by rw [← crossV_dot_cycle (v 0) (v j) (v (j + 1))]; exact hdet_pos j (by omega) hjk, ?_⟩
      have := hdet_pos (j - 1) (by omega) (by omega); rwa [show j - 1 + 1 = j by omega, crossV_dot_cycle (v 0) (v (j - 1)) (v j)] at this
    rw [hazim_eq_azimFan j (by omega), show j + k - 1 = (j - 1) + k by omega, hv_per]
    exact (azim_add_of_le (hv_nc j) (not_collinear3_swap (hnc_v0 j (by omega) (by omega))) hnc2 h0_wedge.2.2.le).symm
  have hsum_v0 : ∑ j ∈ Finset.Icc 1 (k - 2), azim 0 (v 0) (v j) (v (j + 1)) = α (k - 1) := by
    rw [show Finset.Icc 1 (k - 2) = Finset.Ico 1 (k - 1) by ext j; simp; omega,
      Finset.sum_congr (g := fun j => α (j + 1) - α j) rfl fun j hj => by rw [Finset.mem_Ico] at hj; linarith [(hα_strict j hj.1 (by omega)).2],
      Finset.sum_Ico_sub α (by omega : 1 ≤ k - 1)]; simp [α, azim_self]
  rw [hsol_sum, Finset.sum_congr rfl hT_girard, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Nat.card_Icc, show k - 2 + 1 - 1 = k - 2 by omega, nsmul_eq_mul, hsum_v0]
  have hshift := sum_Icc_shift (fun j => azim 0 (v j) (v (j + 1)) (v 0)) (fun m => azim 0 (v m) (v 0) (v (m - 1))) (k - 3)
  simp only [show k - 3 + 1 = k - 2 by omega, show k - 3 + 2 = k - 1 by omega, Nat.add_sub_cancel] at hshift
  rw [hshift, Finset.sum_congr rfl fun j hj => hsplit_vj j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2,
    finsum_mem_of_img_Iio hf_fin hf_img hD_inj, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show (∑ i ∈ Finset.range k, azimFan 0 V E (D i).1 (D i).2) = ∑ i ∈ Finset.range k, azimFan 0 V E (v i) (v (i + 1)) from
      Finset.sum_congr rfl fun i _ => by rw [hD_snd i],
    show Finset.range k = insert 0 (insert 1 (insert (k - 1) (Finset.Icc 2 (k - 2)))) by ext i; simp; omega,
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    show ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 by rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num,
    show α (k - 1) = azimFan 0 V E (v 0) (v 1) by rw [hazim_eq_azimFan 0 (by omega)]; simp [α],
    show azim 0 (v 1) (v 2) (v 0) = azimFan 0 V E (v 1) (v 2) by rw [hazim_eq_azimFan 1 (by omega), show 1 + k - 1 = 0 + k by omega, hv_per],
    show k - 1 - 1 = k - 2 by omega,
    show azim 0 (v (k - 1)) (v 0) (v (k - 2)) = azimFan 0 V E (v (k - 1)) (v (k - 1 + 1)) by
      rw [hazim_eq_azimFan (k - 1) (by omega), show k - 1 + 1 = 0 + k by omega, hv_per 0, show k - 1 + k - 1 = (k - 2) + k by omega, hv_per]]; ring

/-! ## Section 6: `SUM_SOL = 4π`, Frankel Connectivity (`C = 1`), and Discrete Gauss–Bonnet (`H.Planar`) -/

/-- `xfan 0 V E` is a finite union of 2D-plane subsets, hence has Lebesgue measure `0`. -/
theorem volume_xfan_eq_zero {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) :
    volume (xfan 0 V E) = 0 :=
  measure_mono_null (fun _ ⟨e, he, hye⟩ => Set.mem_biUnion he hye) <|
    (measure_biUnion_null_iff (setEdgesFiniteFan hfan).countable).mpr fun e he => by
      obtain ⟨v, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he
      have hnc := hfan.2.2.2.2.1 {v, w} he
      exact measure_mono_null (fun _ hy => ((mem_affGe_zero_pair_dot_iff hnc).mp hy).1)
        (volume_dotV_eq_zero (crossV_ne_zero_iff_not_collinear3.mpr hnc))

/-- `sol 0 (yfan 0 V E) = 4 * π`. -/
theorem sol_yfan_eq_four_pi {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) :
    sol 0 (yfan 0 V E) = 4 * Real.pi := by
  rw [sol_zero_of_isOpen_cone (isOpen_yfan hfan) (fun _ hy _ ht => smul_mem_yfan hfan hy ht), Measure.real_def,
    show yfan 0 V E ∩ Metric.ball 0 1 = Metric.ball (0 : V3) 1 \ xfan 0 V E by ext y; simp [yfan, and_comm],
    measure_sdiff_null (volume_xfan_eq_zero hfan), EuclideanSpace.volume_ball_fin_three (0 : V3) 1,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]; ring

/-- **`SUM_SOL_IN_FACE_SET_EQ_4PI`**: the solid angles of all face cones sum to `4π`. -/
theorem sum_sol_faceCone_eq_four_pi {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    (∑ᶠ f ∈ (hypermapOfFan 0 V E hfan).faceSet, sol 0 (faceCone f)) = 4 * Real.pi := by
  set H := hypermapOfFan 0 V E hfan
  obtain ⟨hdisj, hunion⟩ := faceCones_partition_yfan hfan hcard h80
  have hF_fin := H.faceSet_finite
  have hface_fin : ∀ f ∈ hF_fin.toFinset, f.Finite := fun f hf => by obtain ⟨d, _, rfl⟩ := hF_fin.mem_toFinset.mp hf; exact Hypermap.face_finite H d
  rw [finsum_mem_eq_finite_toFinset_sum _ hF_fin, ← sol_yfan_eq_four_pi hfan]
  exact (sol_eq_sum_of_partition_null (P := ∅) (isOpen_yfan hfan) (fun _ hy _ ht => smul_mem_yfan hfan hy ht)
    (fun f hf => isOpen_faceCone (hface_fin f hf)) (fun _ _ _ hy _ ht => smul_mem_faceCone hy ht)
    (fun f hf y hy => hunion ▸ Set.mem_biUnion (hF_fin.mem_toFinset.mp hf) hy)
    (fun f1 hf1 f2 hf2 hne => hdisj (hF_fin.mem_toFinset.mp hf1) (hF_fin.mem_toFinset.mp hf2) hne)
    (fun y hy => Or.inl (by rw [← hunion] at hy; simp only [Set.mem_iUnion] at hy ⊢; obtain ⟨f, hf, hyf⟩ := hy; exact ⟨f, hF_fin.mem_toFinset.mpr hf, hyf⟩))
    measure_empty).symm

/-- **Part A — Discrete Gauss–Bonnet Algebraic Identity (`N + E + F = D + 2`)**. -/
theorem euler_comb_hypermapOfFan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    let H := hypermapOfFan 0 V E hfan
    H.numberOfNodes + H.numberOfEdges + H.numberOfFaces = H.darts.card + 2 := by
  intro H
  have hfin_const : ∀ {α : Type} {s : Set α}, s.Finite → ∀ c : ℝ, (∑ᶠ _ ∈ s, c) = c * (s.ncard : ℝ) := fun hs c => by
    rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hs, mul_comm]
  let g : V3 × V3 → ℝ := fun d => azimFan 0 V E d.1 d.2
  have hdarts_g : (∑ᶠ d ∈ (↑H.darts : Set (V3 × V3)), g d) = 2 * Real.pi * (H.numberOfNodes : ℝ) := by
    rw [finsum_mem_orbits H.nodeMap_permutes]
    change (∑ᶠ n ∈ H.nodeSet, ∑ᶠ d ∈ n, g d) = 2 * Real.pi * (H.nodeSet.ncard : ℝ)
    rw [finsum_mem_congr (g := fun _ => 2 * Real.pi) rfl fun _ hn => by
        obtain ⟨_, hd0, rfl⟩ := hn; exact (node_orbit_full_and_sum_azim_two_pi hfan hcard hd0).2, hfin_const H.nodeSet_finite (2 * Real.pi)]
  have hcomb : 2 * Real.pi * (H.numberOfFaces : ℝ) + (2 * Real.pi * (H.numberOfNodes : ℝ) - Real.pi * (H.darts.card : ℝ)) = 4 * Real.pi := by
    change 2 * Real.pi * (H.faceSet.ncard : ℝ) + _ = _
    rw [← Set.ncard_coe_finset H.darts, ← hfin_const H.darts.finite_toSet Real.pi, ← hdarts_g,
      ← finsum_mem_sub_distrib g (fun _ => Real.pi) H.darts.finite_toSet,
      finsum_mem_orbits H.faceMap_permutes, ← hfin_const H.faceSet_finite (2 * Real.pi)]
    change (∑ᶠ _ ∈ H.faceSet, 2 * Real.pi) + (∑ᶠ f ∈ H.faceSet, ∑ᶠ d ∈ f, (g d - Real.pi)) = 4 * Real.pi
    rw [← finsum_mem_add_distrib H.faceSet_finite, ← sum_sol_faceCone_eq_four_pi hfan hcard h80]
    exact finsum_mem_congr rfl fun f hf => (sol_faceCone_eq_girard hfan hcard h80 hf).symm
  have hreal_id : 2 * (H.numberOfFaces : ℝ) + 2 * (H.numberOfNodes : ℝ) - (H.darts.card : ℝ) = 4 :=
    mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hnat_id : 2 * H.numberOfFaces + 2 * H.numberOfNodes = H.darts.card + 4 := by
    exact_mod_cast (show ((2 * H.numberOfFaces + 2 * H.numberOfNodes : ℕ) : ℝ) = ((H.darts.card + 4 : ℕ) : ℝ) by push_cast; linarith)
  have hD_eq_2E : H.darts.card = 2 * H.numberOfEdges := by
    have hedge_card2 : ∀ e ∈ H.edgeSet, (∑ᶠ _ ∈ e, (1 : ℝ)) = 2 := by
      rintro e ⟨d, hd, rfl⟩
      have hd1 := (finite_dart1_fan hfan).mem_toFinset.mp hd
      have h1 : H.edgeMap d = eFanPair V E d := hypermapOfFan_edgeMap_apply hfan hd
      have h2 : H.edgeMap (eFanPair V E d) = d := by rw [hypermapOfFan_edgeMap_apply hfan (h1 ▸ H.edgeMap_permutes.apply_mem hd), eFanPair_sq d hd1]
      have hpow : ∀ n, (H.edgeMap ^ n) d = d ∨ (H.edgeMap ^ n) d = eFanPair V E d := fun n => by
        induction n with
        | zero => exact Or.inl rfl
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; rcases ih with h | h <;> rw [h] <;> simp [h1, h2]
      have he_eq : H.edge d = {d, eFanPair V E d} := by
        ext x; exact ⟨fun ⟨n, hx⟩ => hx ▸ hpow n, fun h => h.elim (fun h => ⟨0, by simpa using h.symm⟩) (fun h => ⟨1, by simpa [h1] using h.symm⟩)⟩
      change (∑ᶠ _ ∈ H.edge d, (1 : ℝ)) = 2
      rw [hfin_const (Hypermap.edge_finite H d) 1, one_mul, he_eq, Set.ncard_pair (e_fan_no_fix hfan d hd1).symm]; norm_num
    have hsum : (H.darts.card : ℝ) = 2 * (H.numberOfEdges : ℝ) := by
      rw [← one_mul (H.darts.card : ℝ), ← Set.ncard_coe_finset H.darts, ← hfin_const H.darts.finite_toSet 1,
        finsum_mem_orbits H.edgeMap_permutes]
      change (∑ᶠ e ∈ H.edgeSet, ∑ᶠ _ ∈ e, (1 : ℝ)) = 2 * (H.edgeSet.ncard : ℝ)
      rw [finsum_mem_congr rfl hedge_card2, hfin_const H.edgeSet_finite 2]
    exact_mod_cast (show (H.darts.card : ℝ) = ((2 * H.numberOfEdges : ℕ) : ℝ) by push_cast; linarith)
  omega

private lemma exists_dotV_gt_of_tangent {q p t : V3} {K : Set V3} (htp : 0 < dotV t p)
    (harc : ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, (Real.sqrt (1 + s ^ 2))⁻¹ • (q + s • t) ∈ K) :
    ∃ q' ∈ K, dotV q p < dotV q' p := by
  obtain ⟨δ, hδ, hK⟩ := harc
  set a := dotV q p; set β := dotV t p; set s := min (δ / 2) (β / (2 * (|a| + 1)))
  have hs_pos : 0 < s := lt_min (half_pos hδ) (div_pos htp (by positivity))
  have hr_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr_ge : 1 ≤ Real.sqrt (1 + s ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg s])
  have hr_le : Real.sqrt (1 + s ^ 2) ≤ 1 + s ^ 2 := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_nonneg s])
  have hs_mul : s * |a| < β := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (δ / 2) (β / (2 * (|a| + 1)))) (by positivity : (0 : ℝ) ≤ |a| + 1)
    have hne : |a| + 1 ≠ 0 := by positivity
    nlinarith [abs_nonneg a, show β / (2 * (|a| + 1)) * (|a| + 1) = β / 2 by field_simp]
  refine ⟨(Real.sqrt (1 + s ^ 2))⁻¹ • (q + s • t), hK s ⟨hs_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)⟩, ?_⟩
  rw [dotV_smul_left, dotV_add_left, dotV_smul_left, ← div_eq_inv_mul, lt_div_iff₀ hr_pos]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self a) (sub_nonneg.mpr hr_ge),
    mul_le_mul_of_nonneg_left (show Real.sqrt (1 + s ^ 2) - 1 ≤ s ^ 2 by linarith) (abs_nonneg a),
    mul_lt_mul_of_pos_left hs_mul hs_pos]

private lemma norm_tangent_unit {q t : V3} {s : ℝ} (dq : dotV q q = 1) (dt : dotV t t = 1) (dqt : dotV q t = 0) :
    ‖(Real.sqrt (1 + s ^ 2))⁻¹ • (q + s • t)‖ = 1 := by
  have hr : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : ‖q + s • t‖ ^ 2 = 1 + s ^ 2 := by
    rw [← dotV_self_eq_norm_sq, dotV_add_left, dotV_add_right, dotV_add_right]
    simp only [dotV_smul_left, dotV_smul_right, dq, dt, dqt, dotV_comm t q]; ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    show ‖q + s • t‖ = Real.sqrt (1 + s ^ 2) by rw [← hsq, Real.sqrt_sq (norm_nonneg _)], inv_mul_cancel₀ hr.ne']

/-- **Frankel's Theorem on `S²` (`H.numberOfComponents = 1`)**. -/
theorem numberOfComponents_hypermapOfFan_eq_one {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    (hypermapOfFan 0 V E hfan).numberOfComponents = 1 := by
  set H := hypermapOfFan 0 V E hfan
  obtain ⟨v0, hv0⟩ := Set.ne_empty_iff_nonempty.mp hfan.2.2.1.2
  obtain ⟨w0, hw0⟩ := (Set.ncard_pos (remark_finite_fan1 v0 V E hfan.2.2.1.1)).mp (by have := hcard v0 hv0; omega)
  have he0 : {v0, w0} ∈ E := (properties_of_setOfEdge_fan 0 V E v0 w0 hfan).mpr hw0
  have hd0H : (v0, w0) ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr he0
  by_contra hne1
  set C1 : Set (V3 × V3) := H.combComponent (v0, w0)
  obtain ⟨d1, hd1H, hd1_notC1⟩ : ∃ d1 ∈ H.darts, d1 ∉ C1 := by
    by_contra hall; push Not at hall
    have hsing : H.setOfComponents = {C1} := by
      ext C; constructor
      · rintro ⟨d, hd, rfl⟩; exact (Hypermap.combComponent_eq_of_mem H (hall d hd)).symm
      · rintro rfl; exact ⟨(v0, w0), hd0H, rfl⟩
    exact hne1 (by change H.setOfComponents.ncard = 1; rw [hsing, Set.ncard_singleton])
  set C2 : Set (V3 × V3) := (↑H.darts : Set (V3 × V3)) \ C1
  have hd0_C1 : (v0, w0) ∈ C1 := Hypermap.mem_combComponent_self H (v0, w0)
  have hd1_C2 : d1 ∈ C2 := ⟨Finset.mem_coe.mpr hd1H, hd1_notC1⟩
  have hC1_sub : C1 ⊆ (↑H.darts : Set (V3 × V3)) := fun d ⟨p, n, hp0, hpn, hpath⟩ => by
    have hall : ∀ k ≤ n, p k ∈ H.darts := fun k => by
      induction k with
      | zero => intro _; rwa [hp0]
      | succ j ih =>
        intro hj; rcases (H.isPath_iff p n).mp hpath j hj with h | h | h <;> rw [h]
        · exact H.edgeMap_permutes.apply_mem (ih (by omega))
        · exact H.nodeMap_permutes.apply_mem (ih (by omega))
        · exact H.faceMap_permutes.apply_mem (ih (by omega))
    exact Finset.mem_coe.mpr (hpn ▸ hall n le_rfl)
  have hgo_mem : ∀ {x y : V3 × V3}, x ∈ C1 → H.goOneStep x y → y ∈ C1 := fun {x y} hx hgo => by
    change y ∈ H.combComponent (v0, w0); rw [Hypermap.combComponent_eq_of_mem H hx]
    exact ⟨fun i => if i = 0 then x else y, 1, rfl, rfl, (H.isPath_iff _ 1).mpr fun i hi => by simp [show i = 0 by omega]; exact hgo⟩
  have hC1_edge : ∀ d ∈ C1, H.edgeMap d ∈ C1 := fun d hd => hgo_mem hd (Or.inl rfl)
  have hC1_node : ∀ d ∈ C1, H.node d ⊆ C1 := fun d hd x ⟨k, hx⟩ => hx ▸
    (show ∀ n, (H.nodeMap ^ n) d ∈ C1 from fun n => by
      induction n with | zero => simpa using hd | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hgo_mem ih (Or.inr (Or.inl rfl))) k
  have hC2_edge : ∀ d ∈ C2, H.edgeMap d ∈ C2 := fun d hd =>
    have hdH := Finset.mem_coe.mp hd.1
    ⟨Finset.mem_coe.mpr (H.edgeMap_permutes.apply_mem hdH), fun hmem => hd.2 <| by
      have hback := hC1_edge _ hmem
      rwa [hypermapOfFan_edgeMap_apply hfan (H.edgeMap_permutes.apply_mem hdH),
        hypermapOfFan_edgeMap_apply hfan hdH, eFanPair_sq d ((finite_dart1_fan hfan).mem_toFinset.mp hdH)] at hback⟩
  have hC2_node : ∀ d ∈ C2, H.node d ⊆ C2 := fun d hd x ⟨k, hx⟩ => hx ▸
    ⟨Finset.mem_coe.mpr (H.nodeMap_permutes.pow_apply_mem k (Finset.mem_coe.mp hd.1)), fun hmem => hd.2 <| by
      have heq : H.node d = H.node ((H.nodeMap ^ k) d) :=
        (orbitMap_disjoint_or_eq H.nodeMap_permutes d ((H.nodeMap ^ k) d)).resolve_left fun hemp =>
          have hm : (H.nodeMap ^ k) d ∈ orbitMap H.nodeMap d ∩ orbitMap H.nodeMap ((H.nodeMap ^ k) d) := ⟨⟨k, rfl⟩, ⟨0, by simp⟩⟩
          Set.notMem_empty _ (hemp ▸ hm)
      exact hC1_node _ hmem (heq ▸ ⟨0, by simp⟩)⟩
  let mkE : Set (V3 × V3) → Set (Set V3) := fun C => {e ∈ E | ∃ d ∈ C, e = {d.1, d.2}}
  let mkK : Set (V3 × V3) → Set V3 := fun C => (⋃ e ∈ mkE C, affGe ({0} : Set V3) e) ∩ Metric.sphere (0 : V3) 1
  have hclosed_props : ∀ {C : Set (V3 × V3)}, C ⊆ (↑H.darts : Set (V3 × V3)) →
      (∀ d ∈ C, H.edgeMap d ∈ C) → (∀ d ∈ C, H.node d ⊆ C) →
      IsCompact (mkK C) ∧ (∀ v ∈ Prod.fst '' C, v ∈ V) ∧
      (∀ e ∈ mkE C, ∀ u ∈ e, u ∈ Prod.fst '' C) ∧ (∀ v ∈ Prod.fst '' C, ∀ w ∈ setOfEdge v V E, {v, w} ∈ mkE C) :=
    fun {C} hC_sub hCe hCn =>
      ⟨(isCompact_sphere (0 : V3) 1).inter_left <|
        ((setEdgesFiniteFan hfan).subset (fun _ (h : _ ∈ mkE C) => h.1)).isClosed_biUnion fun e he => by
          obtain ⟨u, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he.1; exact isClosed_affGe_zero_pair (hfan.2.2.2.2.1 _ he.1),
       fun _ ⟨d, hd, hdv⟩ => hdv ▸ (fan_mem_of_edge hfan ((finite_dart1_fan hfan).mem_toFinset.mp (Finset.mem_coe.mp (hC_sub hd)))).1,
       by rintro e ⟨_, d, hdC, rfl⟩ u (rfl | rfl)
          · exact ⟨d, hdC, rfl⟩
          · have h := hCe d hdC; rw [hypermapOfFan_edgeMap_apply hfan (Finset.mem_coe.mp (hC_sub hdC))] at h; exact ⟨eFanPair V E d, h, rfl⟩,
       by rintro v ⟨a, ha, rfl⟩ w hw
          exact ⟨(properties_of_setOfEdge_fan 0 V E a.1 w hfan).mpr hw, (a.1, w),
            hCn a ha (by rw [(node_orbit_full_and_sum_azim_two_pi hfan hcard (Finset.mem_coe.mp (hC_sub ha))).1]; exact ⟨rfl, hw⟩), rfl⟩⟩
  have ⟨hK1_cmp, hV1_V, hE1_V1, hE1_all⟩ := hclosed_props hC1_sub hC1_edge hC1_node
  have ⟨hK2_cmp, hV2_V, hE2_V2, hE2_all⟩ := hclosed_props Set.sdiff_subset hC2_edge hC2_node
  have hunit_mem : ∀ {C : Set (V3 × V3)} {u w : V3}, {u, w} ∈ mkE C → {u, w} ∈ E → (‖u‖)⁻¹ • u ∈ mkK C := fun {C u w} heC heE => by
    have hn_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h => hfan.2.2.2.1 (h ▸ (fan_mem_of_edge hfan heE).1)
    exact ⟨Set.mem_biUnion heC ((mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 _ heE)).mpr ⟨(‖u‖)⁻¹, 0, (inv_pos.mpr hn_pos).le, le_rfl, by simp⟩),
      by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_cancel₀ hn_pos.ne']⟩
  have hK1_ne : (mkK C1).Nonempty := ⟨_, hunit_mem ⟨he0, (v0, w0), hd0_C1, rfl⟩ he0⟩
  have hK2_ne : (mkK C2).Nonempty := have h1 := (finite_dart1_fan hfan).mem_toFinset.mp hd1H; ⟨_, hunit_mem ⟨h1, d1, hd1_C2, rfl⟩ h1⟩
  have hV_disj : Disjoint (Prod.fst '' C1) (Prod.fst '' C2) := by
    rw [Set.disjoint_left]; rintro v ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    exact hb.2 (hC1_node a ha (by
      rw [(node_orbit_full_and_sum_azim_two_pi hfan hcard (Finset.mem_coe.mp (hC1_sub ha))).1]
      exact ⟨hba, (properties_of_setOfEdge_fan 0 V E a.1 b.2 hfan).mp (hba ▸ (finite_dart1_fan hfan).mem_toFinset.mp (Finset.mem_coe.mp hb.1))⟩))
  have hK_disj : Disjoint (mkK C1) (mkK C2) := by
    rw [Set.disjoint_left]; rintro x ⟨hx1, hxs⟩ ⟨hx2, _⟩
    simp only [Set.mem_iUnion] at hx1 hx2; obtain ⟨e1, he1, hxe1⟩ := hx1; obtain ⟨e2, he2, hxe2⟩ := hx2
    have hemp : e1 ∩ e2 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u ⟨h1, h2⟩ => Set.disjoint_left.mp hV_disj (hE1_V1 e1 he1 u h1) (hE2_V2 e2 he2 u h2)
    obtain ⟨f, hfin, hsum, _, _⟩ : x ∈ affGe ({0} : Set V3) ∅ := hemp ▸ (hfan.2.2.2.2.2 e1 (Or.inl he1.1) e2 (Or.inl he2.1)) ▸ ⟨hxe1, hxe2⟩
    rw [show hfin.toFinset = {0} by ext z; simp, Finset.sum_singleton, smul_zero] at hsum
    rw [Metric.mem_sphere, dist_zero_right, hsum, norm_zero] at hxs; norm_num at hxs
  have hdot_cont : Continuous (fun p : V3 × V3 => dotV p.1 p.2) :=
    (show (fun p : V3 × V3 => dotV p.1 p.2) = fun p => inner ℝ p.1 p.2 from funext fun p => (inner_eq_dotV p.1 p.2).symm) ▸
      continuous_fst.inner continuous_snd
  obtain ⟨⟨q1, q2⟩, ⟨hq1, hq2⟩, hmax⟩ := (hK1_cmp.prod hK2_cmp).exists_isMaxOn (hK1_ne.prod hK2_ne) hdot_cont.continuousOn
  have dq1 := mem_sphere_dotV_self hq1.2; have dq2 := mem_sphere_dotV_self hq2.2
  have hnorm_pm : ∀ ε : ℝ, ε ^ 2 = 1 → ‖q1 + ε • q2‖ ^ 2 = 2 + 2 * ε * dotV q1 q2 := fun ε hε => by
    rw [← dotV_self_eq_norm_sq, dotV_add_left, dotV_add_right, dotV_add_right]
    simp only [dotV_smul_left, dotV_smul_right, dq1, dq2, dotV_comm q2 q1]; nlinarith
  have hlt1 : dotV q1 q2 < 1 := by
    have h := hnorm_pm (-1) (by norm_num)
    refine lt_of_le_of_ne (by nlinarith [sq_nonneg ‖q1 + (-1 : ℝ) • q2‖]) fun heq => ?_
    have h0 : q1 + (-1 : ℝ) • q2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    exact Set.disjoint_left.mp hK_disj hq1 ((sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)) ▸ hq2)
  have hgt_neg1 : -1 < dotV q1 q2 := by
    have h := hnorm_pm 1 (by norm_num)
    refine lt_of_le_of_ne (by nlinarith [sq_nonneg ‖q1 + (1 : ℝ) • q2‖]) fun heq => ?_
    have hq2_eq : q2 = -q1 := eq_neg_of_add_eq_zero_right (by simpa [one_smul] using norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖q1 + (1 : ℝ) • q2‖ ^ 2 = 0)))
    have hu1 : (‖v0‖)⁻¹ • v0 ∈ mkK C1 := hunit_mem ⟨he0, (v0, w0), hd0_C1, rfl⟩ he0
    have hu2 : (‖w0‖)⁻¹ • w0 ∈ mkK C1 := hunit_mem (Set.pair_comm v0 w0 ▸ ⟨he0, (v0, w0), hd0_C1, rfl⟩) (Set.pair_comm v0 w0 ▸ he0)
    have hu12 : (‖v0‖)⁻¹ • v0 ≠ (‖w0‖)⁻¹ • w0 := fun h => by
      have hcr := congrArg (crossV v0) h
      simp only [crossV_smul_right, crossV_self, smul_zero] at hcr
      exact (smul_eq_zero.mp hcr.symm).elim (inv_ne_zero (norm_pos_iff.mpr fun h0 => hfan.2.2.2.1 (h0 ▸ (fan_mem_of_edge hfan he0).2)).ne')
        (crossV_ne_zero_iff_not_collinear3.mpr (hfan.2.2.2.2.1 {v0, w0} he0))
    obtain ⟨q1', hq1'K, hq1'ne⟩ : ∃ q1' ∈ mkK C1, q1' ≠ q1 := if h : (‖v0‖)⁻¹ • v0 = q1 then ⟨_, hu2, h ▸ hu12.symm⟩ else ⟨_, hu1, h⟩
    have hpos_diff := dotV_self_pos (sub_ne_zero.mpr hq1'ne)
    rw [dotV_sub_left, dotV_sub_right, dotV_sub_right, mem_sphere_dotV_self hq1'K.2, dq1, dotV_comm q1 q1'] at hpos_diff
    have hle' : dotV q1' q2 ≤ dotV q1 q2 := hmax (Set.mk_mem_prod hq1'K hq2)
    rw [hq2_eq, dotV_neg_right, dotV_neg_right, dq1] at hle'; linarith
  have hlin_bd : ∀ {s c B : ℝ}, 0 < B → |s| < B / (|c| + 1) → 0 ≤ B - s * c := fun {s c B} _ hs => by
    have h1 : |s| * (|c| + 1) < B := (lt_div_iff₀ (by positivity : 0 < |c| + 1)).mp hs
    have h2 : s * c ≤ |s| * |c| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [abs_nonneg s]
  have hex_tangent : ∀ {q p : V3} {C : Set (V3 × V3)},
      (∀ e ∈ mkE C, ∀ u ∈ e, u ∈ Prod.fst '' C) → (∀ v ∈ Prod.fst '' C, v ∈ V) →
      (∀ v ∈ Prod.fst '' C, ∀ w ∈ setOfEdge v V E, {v, w} ∈ mkE C) →
      q ∈ mkK C → dotV q q = 1 → dotV p p = 1 → -1 < dotV q p → dotV q p < 1 →
      (∀ q' ∈ mkK C, dotV q' p ≤ dotV q p) →
      ∃ t : V3, dotV t t = 1 ∧ dotV q t = 0 ∧ dotV t p = 0 ∧
        ∃ δ > 0, ∀ s : ℝ, |s| < δ → (Real.sqrt (1 + s ^ 2))⁻¹ • (q + s • t) ∈ mkK C := by
    intro q p C hEV hVV hVAll hqK dq dp hgt1 hlt1 hqmax
    have hq_mem := hqK.1; simp only [Set.mem_iUnion] at hq_mem; obtain ⟨e, heC, hqe⟩ := hq_mem
    obtain ⟨u, w, _, rfl⟩ := edge_eq_pair hfan.2.1 heC.1
    have hnc : ¬ Collinear3 0 u w := hfan.2.2.2.2.1 _ heC.1
    obtain ⟨a, b, ha, hb, hqeq⟩ := (mem_affGe_zero_pair_iff hnc).mp hqe
    have hray_in : ∀ {u' w' : V3} {a' b' s : ℝ}, {u', w'} ∈ mkE C → 0 < a' → 0 ≤ b' →
        q = a' • u' + b' • w' → w' - dotV w' q • q ≠ 0 →
        0 ≤ 1 - s * (dotV w' q / ‖w' - dotV w' q • q‖) →
        0 ≤ (1 - s * (dotV w' q / ‖w' - dotV w' q • q‖)) * b' + s / ‖w' - dotV w' q • q‖ →
        let t := (‖w' - dotV w' q • q‖)⁻¹ • (w' - dotV w' q • q)
        dotV t t = 1 ∧ dotV q t = 0 ∧ (Real.sqrt (1 + s ^ 2))⁻¹ • (q + s • t) ∈ mkK C := fun {u' w' a' b' s} he' ha' _ hq' hne h1s h2s => by
      set tp := w' - dotV w' q • q; have htp : 0 < ‖tp‖ := norm_pos_iff.mpr hne
      have dt : dotV ((‖tp‖)⁻¹ • tp) ((‖tp‖)⁻¹ • tp) = 1 := by rw [dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]; field_simp
      have dqt : dotV q ((‖tp‖)⁻¹ • tp) = 0 := by simp only [tp, dotV_smul_right, dotV_sub_right, dq, dotV_comm q w']; ring
      refine ⟨dt, dqt, Set.mem_biUnion he' ((mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 _ he'.1)).mpr
        ⟨(Real.sqrt (1 + s ^ 2))⁻¹ * ((1 - s * (dotV w' q / ‖tp‖)) * a'),
          (Real.sqrt (1 + s ^ 2))⁻¹ * ((1 - s * (dotV w' q / ‖tp‖)) * b' + s / ‖tp‖), by positivity, by positivity, ?_⟩),
        by rw [Metric.mem_sphere, dist_zero_right]; exact norm_tangent_unit dq dt dqt⟩
      have hrew : q + s • ((‖tp‖)⁻¹ • tp) = (1 - s * (dotV w' q / ‖tp‖)) • q + (s / ‖tp‖) • w' := by
        dsimp only [tp]; rw [smul_smul, smul_sub, smul_smul, sub_smul, one_smul, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm, mul_assoc]; abel
      have hq_sc : ∀ c0 : ℝ, c0 • q = (c0 * a') • u' + (c0 * b') • w' := fun c0 => by rw [hq', smul_add, smul_smul, smul_smul]
      rw [hrew, smul_add, smul_smul, smul_smul, hq_sc]; simp only [add_assoc, mul_assoc, ← add_smul, ← mul_add]
    have hno_vtx : ∀ {v : V3} {c : ℝ}, v ∈ Prod.fst '' C → 0 < c → q = c • v → False := fun {v c} hvC hc hqvc => by
      set n := p - dotV p q • q
      have hnq : dotV n q = 0 := by simp only [n, dotV_sub_left, dotV_smul_left, dq]; ring
      have hn_ne : n ≠ 0 := fun h0 => by
        have hpq : p = dotV p q • q := sub_eq_zero.mp h0
        have h1 : dotV p p = dotV (dotV p q • q) (dotV p q • q) := by conv_lhs => rw [hpq]
        rw [dp, dotV_smul_left, dotV_smul_right, dq, dotV_comm] at h1; nlinarith
      have hnv : dotV n v = 0 := (mul_eq_zero.mp (by rwa [hqvc, dotV_smul_right] at hnq)).resolve_left hc.ne'
      obtain ⟨w', hw'_mem, hnw'⟩ := exists_edge_dot_pos hfan hcard h80 (hVV v hvC) hn_ne hnv
      have he' := hVAll v hvC w' hw'_mem; set tperp := w' - dotV w' q • q
      have htperp_ne : tperp ≠ 0 := fun h0 => hnw'.ne' (by have h := congrArg (dotV n) (sub_eq_zero.mp h0); rwa [dotV_smul_right, hnq, mul_zero] at h)
      have htp_pos : 0 < dotV ((‖tperp‖)⁻¹ • tperp) p := by
        have h1 : dotV tperp p = dotV n w' := by simp only [tperp, n, dotV_sub_left, dotV_smul_left, dotV_comm w' p, dotV_comm p q, dotV_comm q w']; ring
        rw [dotV_smul_left, h1]; exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr htperp_ne)) hnw'
      obtain ⟨q', hq'K, hlt'⟩ := exists_dotV_gt_of_tangent (q := q) (K := mkK C) htp_pos
        ⟨1 / (|dotV w' q / ‖tperp‖| + 1), by positivity, fun s ⟨hs0, hsk⟩ =>
          (hray_in he' hc le_rfl (by simpa using hqvc) htperp_ne
            (hlin_bd zero_lt_one (by rwa [abs_of_pos hs0]))
            (by rw [mul_zero, zero_add]; exact div_nonneg hs0.le (norm_nonneg _))).2.2⟩
      linarith [hqmax q' hq'K]
    have ha_pos : 0 < a := lt_of_le_of_ne ha fun h0 => by
      subst h0
      have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0' => by subst h0'; simp only [zero_smul, add_zero] at hqeq; rw [hqeq, dotV_zero_left] at dq; norm_num at dq
      exact hno_vtx (hEV _ heC w (by simp)) hb_pos (by simpa using hqeq)
    have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 => hno_vtx (hEV _ heC u (by simp)) ha_pos (by simpa [← h0] using hqeq)
    set tperp := w - dotV w q • q
    have htperp_ne : tperp ≠ 0 := fun h0 => by
      have hwq : w = dotV w q • q := sub_eq_zero.mp h0
      have hcw := congrArg (crossV · w) (hwq.trans (congrArg (dotV w q • ·) hqeq))
      simp only [crossV_self, crossV_smul_left, crossV_add_left, smul_zero, add_zero, smul_smul] at hcw
      have hdw0 : dotV w q = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp hcw.symm).resolve_right (crossV_ne_zero_iff_not_collinear3.mpr hnc))).resolve_right ha_pos.ne'
      rw [hdw0, zero_smul] at hwq; exact hnc (hwq ▸ collinear3_pair_left rfl)
    set t := (‖tperp‖)⁻¹ • tperp; set k1 := dotV w q / ‖tperp‖; set k2 := b * k1 - (‖tperp‖)⁻¹
    set δ := min (1 / (|k1| + 1)) (b / (|k2| + 1)); have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hray0 := hray_in (s := 0) heC ha_pos hb_pos.le hqeq htperp_ne (by norm_num) (by simpa using hb_pos.le)
    have hK_two : ∀ s : ℝ, |s| < δ → (Real.sqrt (1 + s ^ 2))⁻¹ • (q + s • t) ∈ mkK C := fun s hs =>
      (hray_in heC ha_pos hb_pos.le hqeq htperp_ne
        (hlin_bd zero_lt_one (lt_of_lt_of_le hs (min_le_left _ _)))
        (by rw [show (1 - s * k1) * b + s / ‖tperp‖ = b - s * k2 by simp only [k2, div_eq_mul_inv]; ring]
            exact hlin_bd hb_pos (lt_of_lt_of_le hs (min_le_right _ _)))).2.2
    have htp0 : dotV t p = 0 := by
      have hbad : ∀ {t'}, 0 < dotV t' p → (∀ s ∈ Ioo (0 : ℝ) δ, (Real.sqrt (1 + s ^ 2))⁻¹ • (q + s • t') ∈ mkK C) → False :=
        fun hpos harc => by obtain ⟨q', hq'K, hlt'⟩ := exists_dotV_gt_of_tangent hpos ⟨δ, hδ_pos, harc⟩; linarith [hqmax q' hq'K]
      by_contra hne; rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact hbad (t' := -t) (by rw [dotV_neg_left]; linarith) fun s hs => by
          simpa only [neg_sq, smul_neg, neg_smul] using hK_two (-s) (by rw [abs_neg, abs_of_pos hs.1]; exact hs.2)
      · exact hbad hpos fun s hs => hK_two s (by rw [abs_of_pos hs.1]; exact hs.2)
    exact ⟨t, hray0.1, hray0.2.1, htp0, δ, hδ_pos, hK_two⟩
  obtain ⟨t1, dt1, dq1t1, dt1q2, δ1, hδ1, hK1_arc⟩ := hex_tangent hE1_V1 hV1_V hE1_all hq1 dq1 dq2 hgt_neg1 hlt1 (fun q' hq' => hmax (Set.mk_mem_prod hq' hq2))
  obtain ⟨t2, dt2, dq2t2, dt2q1, δ2, hδ2, hK2_arc⟩ := hex_tangent hE2_V2 hV2_V hE2_all hq2 dq2 dq1 (by rwa [dotV_comm]) (by rwa [dotV_comm])
    (fun q' hq' => by rw [dotV_comm q' q1, dotV_comm q2 q1]; exact hmax (Set.mk_mem_prod hq1 hq'))
  have hcr_ne : crossV q1 q2 ≠ 0 := fun h0 => by
    have hsq : dotV (crossV q1 q2) (crossV q1 q2) = 0 := by rw [h0, dotV_zero_left]
    rw [crossV_dot_lagrange, dq1, dq2, dotV_comm q2 q1] at hsq; nlinarith
  have hpar : ∀ t : V3, dotV q1 t = 0 → dotV q2 t = 0 →
      t = (dotV (crossV q1 q2) t / dotV (crossV q1 q2) (crossV q1 q2)) • crossV q1 q2 := fun t h1 h2 => by
    have ha : dotV (crossV q2 (crossV q1 q2)) t = 0 := by rw [crossV_anticomm q2, dotV_neg_left, crossV_crossV_left, dotV_sub_left, dotV_smul_left, dotV_smul_left, h1, h2]; ring
    have hb : dotV (crossV (crossV q1 q2) q1) t = 0 := by rw [crossV_crossV_left, dotV_sub_left, dotV_smul_left, dotV_smul_left, h1, h2]; ring
    simpa [ha, hb] using cramer_3d_div (v1 := q1) (v2 := q2) (v3 := crossV q1 q2) (y := t) (dotV_self_pos hcr_ne).ne'
  have ht1_par := hpar t1 dq1t1 (by rwa [dotV_comm]); have ht2_par := hpar t2 (by rwa [dotV_comm]) dq2t2
  have hcsq : ∀ {t c}, dotV t t = 1 → t = c • crossV q1 q2 → c ^ 2 * dotV (crossV q1 q2) (crossV q1 q2) = 1 :=
    fun dt ht => by rw [ht, dotV_smul_left, dotV_smul_right] at dt; linarith
  have hc_eq := sq_eq_sq_iff_eq_or_eq_neg.mp <| mul_right_cancel₀ (dotV_self_pos hcr_ne).ne' ((hcsq dt1 ht1_par).trans (hcsq dt2 ht2_par).symm)
  set s := min (δ1 / 2) (δ2 / 2); have hs_pos : 0 < s := lt_min (half_pos hδ1) (half_pos hδ2)
  have hs1 : |s| < δ1 := by rw [abs_of_pos hs_pos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ1)
  have hs2 : |s| < δ2 := by rw [abs_of_pos hs_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ2)
  have hq2s : (Real.sqrt (1 + s ^ 2))⁻¹ • (q2 + s • t1) ∈ mkK C2 := by
    rcases hc_eq with h | h
    · rw [show t1 = t2 by rw [ht1_par, ht2_par, h]]; exact hK2_arc s hs2
    · rw [show t1 = -t2 by rw [ht1_par, ht2_par, h, neg_smul]]; simpa only [neg_sq, smul_neg, neg_smul] using hK2_arc (-s) (by rwa [abs_neg])
  have hle_max : dotV ((Real.sqrt (1 + s ^ 2))⁻¹ • (q1 + s • t1)) ((Real.sqrt (1 + s ^ 2))⁻¹ • (q2 + s • t1)) ≤ dotV q1 q2 :=
    hmax (Set.mk_mem_prod (hK1_arc s hs1) hq2s)
  rw [dotV_smul_left, dotV_smul_right, dotV_add_left, dotV_add_right, dotV_add_right] at hle_max
  simp only [dotV_smul_left, dotV_smul_right, dq1t1, dt1q2, dt1] at hle_max
  have hinv_sq : (Real.sqrt (1 + s ^ 2))⁻¹ * (Real.sqrt (1 + s ^ 2))⁻¹ = (1 + s ^ 2)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [← mul_assoc, hinv_sq, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at hle_max
  nlinarith [sq_pos_of_pos hs_pos]

/-- **FINAL PILOT THEOREM (`PIIJBJK` → `planar_hypermap` via Discrete Gauss–Bonnet)**. -/
theorem planar_hypermapOfFan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    (hypermapOfFan 0 V E hfan).Planar := by
  obtain ⟨hcard, h80⟩ := (fullySurrounded_iff_card_fan80 hfan).mp hfs
  unfold Hypermap.Planar
  rw [euler_comb_hypermapOfFan hfan hcard h80, numberOfComponents_hypermapOfFan_eq_one hfan hcard h80]

/-- Combined Pilot B5 Summary Theorem exporting ALL live contracts of `Planarity*` + `Conforming*`. -/
theorem fullySurrounded_gauss_bonnet_suite {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    let H := hypermapOfFan 0 V E hfan
    H.Planar ∧
    H.Simple ∧
    (∀ f ∈ H.faceSet, 3 ≤ f.ncard ∧
      sol 0 (faceCone f) = 2 * Real.pi + ∑ᶠ d ∈ f, (azimFan 0 V E d.1 d.2 - Real.pi)) ∧
    (∑ᶠ f ∈ H.faceSet, sol 0 (faceCone f)) = 4 * Real.pi ∧
    (∀ U ∈ topologicalComponentYfan 0 V E, ∃! f, f ∈ H.faceSet ∧ U = faceCone f) := by
  obtain ⟨hcard, h80⟩ := (fullySurrounded_iff_card_fan80 hfan).mp hfs
  exact ⟨planar_hypermapOfFan hfan hfs, simple_hypermapOfFan hfan hcard h80,
    fun f hf => ⟨face_ncard_ge_three hfan hcard h80 hf, sol_faceCone_eq_girard hfan hcard h80 hf⟩,
    sum_sol_faceCone_eq_four_pi hfan hcard h80, (faceCone_bijection_components hfan hcard h80).2⟩

end Kepler.Text.Fan.GaussBonnet
