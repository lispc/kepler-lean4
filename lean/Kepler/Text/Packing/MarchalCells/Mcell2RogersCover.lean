module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Packing.MarchalCells.QzksykgPerm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-Rogers Cover of `mcell 2` and `QZKSYKG1` (`QZKSYKG.hl`, Part 2)
-/

namespace Kepler.Text

open Kepler.Geom Set Classical

private theorem dist_eq_of_voronoiList {V : Set V3} {wl : List V3} {p u0 u1 : V3}
    (hp : p ∈ voronoiList V wl) (h0 : u0 ∈ setOfList wl) (h1 : u1 ∈ setOfList wl)
    (hu0V : u0 ∈ V) (hu1V : u1 ∈ V) : dist p u0 = dist p u1 := by
  have h0' : p ∈ voronoiClosed V u0 := Set.mem_sInter.1 hp _ ⟨u0, h0, rfl⟩
  have h1' : p ∈ voronoiClosed V u1 := Set.mem_sInter.1 hp _ ⟨u1, h1, rfl⟩
  exact le_antisymm (h0' u1 hu1V) (h1' u0 hu0V)

private theorem closestPoint_inner_le {K : Set V3} {x : V3} (hconv : Convex ℝ K)
    (hne : K.Nonempty) (hc : IsClosed K) :
    ∀ z ∈ K, (x - closestPoint K x) ⬝ᵥ (z - closestPoint K x) ≤ 0 := by
  have hne0 := hne
  obtain ⟨k0, hk0⟩ := hne0
  have hcomp : IsCompact (K ∩ Metric.closedBall x (dist k0 x)) :=
    (isCompact_closedBall x (dist k0 x)).inter_left hc
  obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn ⟨k0, hk0, Metric.mem_closedBall.2 le_rfl⟩
    (continuous_const.dist continuous_id).continuousOn
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal] at hmin
  have hmin' : ∀ z ∈ K, dist x y ≤ dist x z := fun z hz => by
    by_cases hz' : z ∈ Metric.closedBall x (dist k0 x)
    · exact hmin z ⟨hz, hz'⟩
    · have hgt : dist k0 x < dist x z := lt_of_not_ge fun h =>
        hz' (Metric.mem_closedBall.2 (by rwa [dist_comm]))
      have h2 : dist x y ≤ dist k0 x := by
        have h' : dist x y ≤ dist x k0 := hmin k0 ⟨hk0, Metric.mem_closedBall.2 le_rfl⟩
        rwa [dist_comm x k0] at h'
      exact h2.trans hgt.le
  have hmem : closestPoint K x ∈ K := p14_closestPoint_mem hne hc
  have hle : ∀ z ∈ K, dist x (closestPoint K x) ≤ dist x z :=
    (Classical.epsilon_spec (p := fun w : V3 => w ∈ K ∧ ∀ z ∈ K, dist x w ≤ dist x z) ⟨y, hy.1, hmin'⟩).2
  set p := closestPoint K x
  intro z hz
  rw [← inner_eq_dot]
  by_contra hpos; push Not at hpos
  have hpos' : 0 < inner ℝ (x - p) (z - p) := by simpa using hpos
  set t : ℝ := min 1 (inner ℝ (x - p) (z - p) / (‖z - p‖ ^ 2 + 1))
  have ht0 : 0 < t := lt_min one_pos (div_pos hpos' (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htmul : t * (‖z - p‖ ^ 2 + 1) ≤ inner ℝ (x - p) (z - p) := by
    have h1 : t ≤ inner ℝ (x - p) (z - p) / (‖z - p‖ ^ 2 + 1) := min_le_right _ _
    exact (le_div_iff₀ (by positivity)).1 h1
  have hwt : (1 - t) • p + t • z ∈ K := hconv hmem hz (by linarith) ht0.le (by ring)
  have hdist : ‖x - p‖ ≤ ‖x - ((1 - t) • p + t • z)‖ := by
    simpa only [dist_eq_norm] using hle _ hwt
  have hsq : ‖x - p‖ ^ 2 ≤ ‖(x - p) - t • (z - p)‖ ^ 2 := by
    rw [show (x - p) - t • (z - p) = x - ((1 - t) • p + t • z) by module]
    exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [norm_sub_sq_real (x - p), real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hsq
  nlinarith [sq_nonneg ‖z - p‖]

private theorem median_ge {u0 u1 m s1 : V3} {h : ℝ} (hs1 : s1 = midpoint ℝ u0 u1)
    (h0 : Real.sqrt 2 ≤ dist m u0) (h1 : Real.sqrt 2 ≤ dist m u1) (hd : dist u0 u1 = 2 * h) :
    2 - h ^ 2 ≤ ‖m - s1‖ ^ 2 := by
  have hpar := parallelogram_law_with_norm ℝ (m - u0) (m - u1)
  have ha : (m - u0) + (m - u1) = (2 : ℝ) • (m - s1) := by rw [hs1, midpoint_eq_smul_add]; norm_num; module
  have hb : (m - u0) - (m - u1) = u1 - u0 := by abel
  have hdu : ‖u1 - u0‖ = 2 * h := by rw [← dist_eq_norm, dist_comm]; exact hd
  rw [ha, hb, hdu, norm_smul, Real.norm_ofNat] at hpar
  have h0' : 2 ≤ ‖m - u0‖ ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg 2) (dist_eq_norm m u0 ▸ h0)
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h1' : 2 ≤ ‖m - u1‖ ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg 2) (dist_eq_norm m u1 ▸ h1)
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

private theorem norm_mono_segment {x s2 s3 : V3}
    (hvar : (x - s2) ⬝ᵥ (s3 - s2) ≤ 0) {μ ν : ℝ} (hμ0 : 0 ≤ μ) (hμν : μ ≤ ν) :
    ‖x - (s2 + μ • (s3 - s2))‖ ≤ ‖x - (s2 + ν • (s3 - s2))‖ := by
  have hsq : ‖(x - s2) - μ • (s3 - s2)‖ ^ 2 ≤ ‖(x - s2) - ν • (s3 - s2)‖ ^ 2 := by
    rw [norm_sub_sq_real (x - s2), norm_sub_sq_real (x - s2), real_inner_smul_right, real_inner_smul_right,
        inner_eq_dot, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    simp only [WithLp.ofLp_sub] at hvar ⊢
    nlinarith [sq_nonneg ‖s3 - s2‖, mul_nonneg (sub_nonneg.2 hμν) (show 0 ≤ -2 * ((x.ofLp - s2.ofLp) ⬝ᵥ (s3.ofLp - s2.ofLp)) by linarith),
               mul_nonneg (mul_nonneg (sub_nonneg.2 hμν) (show 0 ≤ ν + μ by linarith)) (sq_nonneg ‖s3 - s2‖)]
  rw [show x - (s2 + μ • (s3 - s2)) = (x - s2) - μ • (s3 - s2) by abel,
      show x - (s2 + ν • (s3 - s2)) = (x - s2) - ν • (s3 - s2) by abel]
  nlinarith [norm_nonneg ((x - s2) - μ • (s3 - s2)), norm_nonneg ((x - s2) - ν • (s3 - s2))]

private theorem rcone_coeff {u0 u1 s1 z x : V3} {t1 t2 t5 h : ℝ}
    (hs1 : s1 = midpoint ℝ u0 u1) (hh : h = ‖s1 - u0‖) (hhpos : 0 < h) (hhlt : h ^ 2 < 2)
    (horth : (z - s1) ⬝ᵥ (u1 - u0) = 0) (hsum : t1 + t2 + t5 = 1) (_ht5 : 0 ≤ t5)
    (hx : x = t1 • u0 + t2 • u1 + t5 • z)
    (hcone : (x - u0) ⬝ᵥ (u1 - u0) ≥ ‖x - u0‖ * ‖u1 - u0‖ * (h / Real.sqrt 2))
    (hw : 2 - h ^ 2 ≤ ‖z - s1‖ ^ 2) : 0 ≤ t2 := by
  have hmid : s1 = (1 / 2 : ℝ) • (u0 + u1) := by rw [hs1, midpoint_eq_smul_add]; norm_num
  have hen : ‖u1 - u0‖ = 2 * h := by
    rw [show u1 - u0 = (2 : ℝ) • (s1 - u0) by rw [hmid]; module, norm_smul, hh, Real.norm_ofNat]
  set B : ℝ := 2 * t2 + t5
  have hxde : x - u0 = (B / 2) • (u1 - u0) + t5 • (z - s1) := by
    rw [hx, show t1 = 1 - t2 - t5 by linarith, hmid]; simp only [B]; module
  have hdot : (x - u0) ⬝ᵥ (u1 - u0) = (B / 2) * ‖u1 - u0‖ ^ 2 := by
    rw [hxde]; simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, horth]
    simp only [smul_eq_mul, mul_zero, add_zero, p14_norm_sq_dot, WithLp.ofLp_sub]
  rw [hdot, hen] at hcone
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hB0 : 0 ≤ B := by
    have : 0 ≤ ‖x - u0‖ * (2 * h) * (h / Real.sqrt 2) := by positivity
    nlinarith [sq_pos_of_pos hhpos]
  have hxub : ‖x - u0‖ ≤ Real.sqrt 2 * B := by
    have hmul : ‖x - u0‖ * (2 * h ^ 2) ≤ (Real.sqrt 2 * B) * (2 * h ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hcone hsqrt2pos.le
      have : ‖x - u0‖ * (2 * h) * (h / Real.sqrt 2) * Real.sqrt 2 = ‖x - u0‖ * (2 * h ^ 2) := by field_simp
      nlinarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hzero : inner ℝ ((B / 2) • (u1 - u0)) (t5 • (z - s1)) = 0 := by
    rw [inner_eq_dot]; simp only [WithLp.ofLp_smul, WithLp.ofLp_sub]
    rw [smul_dotProduct, dotProduct_smul, dotProduct_comm]
    simp only [WithLp.ofLp_sub] at horth; rw [horth]; simp
  have hnsq : ‖x - u0‖ ^ 2 = B ^ 2 * h ^ 2 + t5 ^ 2 * ‖z - s1‖ ^ 2 := by
    rw [hxde, norm_add_sq_real, hzero, norm_smul, norm_smul, hen,
        mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have hupper : ‖x - u0‖ ^ 2 ≤ 2 * B ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hxub
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hkey : t5 ^ 2 * (2 - h ^ 2) ≤ B ^ 2 * (2 - h ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg t5)]
  have hsq : t5 ^ 2 ≤ B ^ 2 := le_of_mul_le_mul_right hkey (by linarith)
  nlinarith

private theorem orth_of_voronoi {V : Set V3} {u0 u1 z s1 : V3}
    (hs1 : s1 = midpoint ℝ u0 u1) (hb1 : barV V 1 [u0, u1]) (hp : Packing V)
    (hz : z ∈ voronoiList V [u0, u1]) : (z - s1) ⬝ᵥ (u1 - u0) = 0 := by
  have hcc := MHFTTZN4 V [u0, u1] 1 z u0 hp hb1 (subset_affineSpan ℝ _ hz)
    (subset_affineSpan ℝ _ (by simp [setOfList]))
  have hsetpair : setOfList [u0, u1] = ({u0, u1} : Set V3) := by ext; simp [setOfList]
  rw [hsetpair, CIRCUMCENTER_2, ← hs1] at hcc
  have hmid : (u0 - s1 : V3) = (1 / 2 : ℝ) • (u0 - u1) := by rw [hs1, midpoint_eq_smul_add]; norm_num; module
  have hmidc : (u0 : Fin 3 → ℝ) - s1.ofLp = (1 / 2 : ℝ) • ((u0 : Fin 3 → ℝ) - u1.ofLp) := by
    simpa only [WithLp.ofLp_sub, WithLp.ofLp_smul] using congrArg (fun v : V3 => (v : Fin 3 → ℝ)) hmid
  rw [hmidc, dotProduct_smul] at hcc
  have h3 : (z - s1).ofLp ⬝ᵥ ((u0 : Fin 3 → ℝ) - u1.ofLp) = 0 :=
    (smul_eq_zero.mp hcc).resolve_left (by norm_num)
  rw [show (u1 : Fin 3 → ℝ) - u0.ofLp = -((u0 : Fin 3 → ℝ) - u1.ofLp) by abel, dotProduct_neg, h3, neg_zero]

theorem mcell2_subset_rogers_pair {V : Set V3}
    {u0 u1 u2 u3 s1 s2 s3 m : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u0, u1, u2, u3])
    (hs1eq : s1 = omegaListN V [u0, u1, u2, u3] 1)
    (hs2eq : s2 = omegaListN V [u0, u1, u2, u3] 2)
    (hs3eq : s3 = omegaListN V [u0, u1, u2, u3] 3)
    (hmeq : m = mxi V [u0, u1, u2, u3]) :
    mcell2 V [u0, u1, u2, u3] ⊆
      rogers V [u0, u1, u2, u3] ∪ rogers V [u1, u0, u2, u3] := by
  intro x hx
  have htr1 : truncateSimplex 1 [u0, u1, u2, u3] = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2
  have htr2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hhl : hl [u0, u1] < Real.sqrt 2 := htr1 ▸ hcond.1
  have hsq : Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := hcond.2
  obtain ⟨hu0V, hu1V, _, _⟩ := p14_mem_V_of_barV hb
  have hb1 : barV V 1 [u0, u1] := htr1 ▸ TRUNCATE_SIMPLEX_BARV V 1 3 [u0, u1, u2, u3] hb (by omega)
  have hb2 : barV V 2 [u0, u1, u2] := htr2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by omega)
  have hhpos : 0 < hl [u0, u1] := htr1 ▸ BARV_IMP_HL_1_POS_LT V [u0, u1, u2, u3] hs hp hb
  have hhlt : (hl [u0, u1]) ^ 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  have hs1m : s1 = midpoint ℝ u0 u1 := by
    rw [hs1eq, OMEGA_LIST_1_EXPLICIT_NEW u0 u1 u2 u3 V [u0, u1, u2, u3] hs hp hb rfl hhl, CIRCUMCENTER_2]
  have hh : hl [u0, u1] = ‖s1 - u0‖ := by
    have hd := HL_EQ_DIST0 V 1 [u0, u1] hp hb1
    rw [show setOfList [u0, u1] = ({u0, u1} : Set V3) by ext; simp [setOfList], CIRCUMCENTER_2, ← hs1m] at hd
    simpa [hdV, dist_eq_norm] using hd
  have hd2 : dist u0 u1 = 2 * hl [u0, u1] := by
    have h := dist_midpoint_left (𝕜 := ℝ) u0 u1
    rw [← hs1m, Real.norm_ofNat, dist_eq_norm, ← hh] at h; norm_num at h; linarith
  have hs2K : s2 ∈ voronoiList V [u0, u1, u2] :=
    hs2eq ▸ htr2 ▸ OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 2 2 hp hs hb le_rfl (by norm_num)
  have hs3K : s3 ∈ voronoiList V [u0, u1, u2] :=
    hs3eq ▸ htr2 ▸ OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 2 3 hp hs hb (by norm_num) (by norm_num)
  have hs2K1 : s2 ∈ voronoiList V [u0, u1] :=
    hs2eq ▸ htr1 ▸ OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 1 2 hp hs hb (by norm_num) (by norm_num)
  have hs3K1 : s3 ∈ voronoiList V [u0, u1] :=
    hs3eq ▸ htr1 ▸ OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 1 3 hp hs hb (by norm_num) (by norm_num)
  have hmsegS23 : m ∈ segment ℝ s2 s3 := by
    by_cases h2 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2
    · obtain ⟨s, hseg, _, hms⟩ := MXI_EXPLICIT V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl h2 hsq
      rw [hmeq, ← hms]; simpa only [← hs2eq, ← hs3eq] using hseg
    · rw [hmeq, mxi, ite_eq_left (not_lt.mp h2), ← hs2eq]; exact left_mem_segment ℝ s2 s3
  have hmK1 : m ∈ voronoiList V [u0, u1] := (CONVEX_VORONOI_LIST V [u0, u1]).segment_subset hs2K1 hs3K1 hmsegS23
  have heqdist : ∀ w ∈ voronoiList V [u0, u1], dist w u1 = dist w u0 := fun w hw =>
    (dist_eq_of_voronoiList hw (by simp [setOfList]) (by simp [setOfList]) hu0V hu1V).symm
  have hw_m : 2 - (hl [u0, u1]) ^ 2 ≤ ‖m - s1‖ ^ 2 := by
    by_cases h2 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2
    · obtain ⟨s, _, hdist, hms⟩ := MXI_EXPLICIT V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl h2 hsq
      have hmd : dist m u0 = Real.sqrt 2 := by rw [hmeq, ← hms, dist_comm]; exact hdist
      exact median_ge hs1m hmd.ge ((heqdist m hmK1).trans hmd).ge hd2
    · have hge : Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3]) := not_lt.mp h2
      have hm : m = s2 := by rw [hmeq, mxi, ite_eq_left hge, ← hs2eq]
      have hw1 := WAUFCHE1 V [u0, u1, u2] 2 hp hb2
      rw [← OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3, ← hs2eq] at hw1
      have hdu0 : Real.sqrt 2 ≤ dist s2 u0 := (htr2 ▸ hge).trans hw1
      exact hm ▸ median_ge hs1m hdu0 (heqdist s2 hs2K1 ▸ hdu0) hd2
  have hs2cp : s2 = closestPoint (voronoiList V [u0, u1, u2]) s1 := by
    rw [hs2eq, hs1eq]; change closestPoint (voronoiList V (truncateSimplex 2 _)) _ = _; rw [htr2]
  have hvar : (s1 - s2) ⬝ᵥ (s3 - s2) ≤ 0 :=
    hs2cp ▸ closestPoint_inner_le (CONVEX_VORONOI_LIST V _) ⟨s2, hs2K⟩ (CLOSED_VORONOI_LIST V _) s3 hs3K
  rw [mcell2, ite_eq_left hcond] at hx
  obtain ⟨⟨hxr0, hxr1⟩, hxaff⟩ := hx
  have hne_u : ∀ w ∈ voronoiList V [u0, u1], w ≠ u0 ∧ w ≠ u1 := fun w hw => by
    have h := heqdist w hw
    exact ⟨fun e => by rw [e, dist_self] at h; linarith,
           fun e => by rw [e, dist_self, dist_comm] at h; linarith⟩
  have hdis : Disjoint ({u0, u1} : Set V3) ({m, s3} : Set V3) := Set.disjoint_left.2 fun a ha hb' => by
    rcases ha with rfl | rfl <;> rcases hb' with h | h
    · exact (hne_u m hmK1).1 h.symm
    · exact (hne_u s3 hs3K1).1 h.symm
    · exact (hne_u m hmK1).2 h.symm
    · exact (hne_u s3 hs3K1).2 h.symm
  have hxaff' : x ∈ affGe ({u0, u1} : Set V3) ({m, s3} : Set V3) := by
    simpa [hdV, ← hmeq, ← hs3eq] using hxaff
  rw [AFF_GE_2_2 u0 u1 m s3 hdis] at hxaff'
  obtain ⟨t1, t2, t3, t4, ht3, ht4, hsum, hxrep⟩ := hxaff'
  have hsum5 : t1 + t2 + (t3 + t4) = 1 := by linarith
  have ht5nn : 0 ≤ t3 + t4 := add_nonneg ht3 ht4
  obtain ⟨z, hxrep_z, hzsegS23, hw_z⟩ : ∃ z : V3,
      x = t1 • u0 + t2 • u1 + (t3 + t4) • z ∧ z ∈ segment ℝ s2 s3 ∧ 2 - (hl [u0, u1]) ^ 2 ≤ ‖z - s1‖ ^ 2 := by
    by_cases ht5z : t3 + t4 = 0
    · refine ⟨m, ?_, hmsegS23, hw_m⟩
      rw [hxrep, show t3 = 0 by linarith, show t4 = 0 by linarith]; simp
    · have ht5pos : 0 < t3 + t4 := lt_of_le_of_ne ht5nn (Ne.symm ht5z)
      set a := t3 / (t3 + t4); set b := t4 / (t3 + t4)
      have ha : 0 ≤ a := div_nonneg ht3 ht5pos.le
      have hb' : 0 ≤ b := div_nonneg ht4 ht5pos.le
      have hab : a + b = 1 := by simp only [a, b]; field_simp
      obtain ⟨c, d, hc, hd, hcd, hmexp⟩ := hmsegS23
      set z := a • m + b • s3
      have hmv : m = s2 + d • (s3 - s2) := by rw [← hmexp, show c = 1 - d by linarith]; module
      have hzv : z = s2 + (a * d + b) • (s3 - s2) := by
        simp only [z]; rw [hmv, show a = 1 - b by linarith]; module
      have hzseg : z ∈ segment ℝ s2 s3 := ⟨a * c, a * d + b, mul_nonneg ha hc,
        add_nonneg (mul_nonneg ha hd) hb', by nlinarith, by
          simp only [z]; rw [← hmexp]; module⟩
      have hmono := norm_mono_segment hvar hd (by nlinarith : d ≤ a * d + b)
      rw [← hmv, ← hzv, norm_sub_rev s1 m, norm_sub_rev s1 z] at hmono
      have hwz : 2 - (hl [u0, u1]) ^ 2 ≤ ‖z - s1‖ ^ 2 :=
        hw_m.trans (by nlinarith [mul_self_le_mul_self (norm_nonneg (m - s1)) hmono])
      refine ⟨z, ?_, hzseg, hwz⟩
      rw [hxrep]; simp only [z, a, b, smul_add, smul_smul]; field_simp; module
  have horth_z : (z - s1) ⬝ᵥ (u1 - u0) = 0 :=
    orth_of_voronoi hs1m hb1 hp ((CONVEX_VORONOI_LIST V [u0, u1]).segment_subset hs2K1 hs3K1 hzsegS23)
  have hcone0 : (x - u0) ⬝ᵥ (u1 - u0) ≥ ‖x - u0‖ * ‖u1 - u0‖ * (hl [u0, u1] / Real.sqrt 2) := by
    simpa [rconeGe, hdV, htr1, dist_eq_norm] using hxr0
  have hcone1 : (x - u1) ⬝ᵥ (u0 - u1) ≥ ‖x - u1‖ * ‖u0 - u1‖ * (hl [u0, u1] / Real.sqrt 2) := by
    simpa [rconeGe, hdV, htr1, dist_eq_norm] using hxr1
  have ht2 : 0 ≤ t2 := rcone_coeff hs1m hh hhpos hhlt horth_z hsum5 ht5nn hxrep_z hcone0 hw_z
  have horth_z1 : (z - s1) ⬝ᵥ (u0 - u1) = 0 := by
    rw [show (u0 : Fin 3 → ℝ) - u1.ofLp = -((u1 : Fin 3 → ℝ) - u0.ofLp) by abel, dotProduct_neg, horth_z, neg_zero]
  have hh1 : hl [u0, u1] = ‖s1 - u1‖ := by
    rw [hh, show s1 - u1 = -(s1 - u0) by rw [hs1m, midpoint_eq_smul_add]; norm_num; module, norm_neg]
  have ht1 : 0 ≤ t1 := rcone_coeff (t1 := t2) (t2 := t1) (hs1m.trans (midpoint_comm _ _)) hh1 hhpos hhlt horth_z1
    (by linarith) ht5nn (by rw [hxrep_z]; module) hcone1 hw_z
  have hrog : rogers V [u0, u1, u2, u3] = convexHull ℝ ({u0, s1, s2, s3} : Set V3) := by
    rw [ROGERS_EXPLICIT V [u0, u1, u2, u3] hs hp hb]; simp [hdV, hs1eq, hs2eq, hs3eq]
  obtain ⟨hbswap, hsw1, hsw2, hsw3, -⟩ := p14_swap_pack hs hp hb hhl hsq
  have hrogswap : rogers V [u1, u0, u2, u3] = convexHull ℝ ({u1, s1, s2, s3} : Set V3) := by
    rw [ROGERS_EXPLICIT V [u1, u0, u2, u3] hs hp hbswap]; simp [hdV, hsw1, hsw2, hsw3, hs1eq, hs2eq, hs3eq]
  have hzconv : z ∈ convexHull ℝ ({s2, s3} : Set V3) := segment_subset_convexHull (by simp) (by simp) hzsegS23
  have hcvx : ∀ (u : V3) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b + (t3 + t4) = 1 →
      x = a • u + b • s1 + (t3 + t4) • z → x ∈ convexHull ℝ ({u, s1, s2, s3} : Set V3) :=
    fun u a b ha hb' hab hxeq => by
      rw [hxeq]
      simpa [Fin.sum_univ_three] using (convex_convexHull (𝕜 := ℝ) ({u, s1, s2, s3} : Set V3)).sum_mem
        (t := Finset.univ) (w := fun i : Fin 3 => ![a, b, t3 + t4] i) (z := fun i : Fin 3 => ![u, s1, z] i)
        (fun i _ => by fin_cases i <;> simpa) (by simp [Fin.sum_univ_three]; linarith)
        (fun i _ => by
          fin_cases i
          · exact subset_convexHull ℝ _ (by simp)
          · exact subset_convexHull ℝ _ (by simp)
          · exact convexHull_mono (fun _ hy => by simp at hy ⊢; tauto) hzconv)
  rcases le_total t2 t1 with hle | hle
  · left; rw [hrog]
    exact hcvx u0 (t1 - t2) (2 * t2) (by linarith) (by linarith) (by linarith)
      (by rw [hxrep_z, hs1m, midpoint_eq_smul_add]; norm_num; module)
  · right; rw [hrogswap]
    exact hcvx u1 (t2 - t1) (2 * t1) (by linarith) (by linarith) (by linarith)
      (by rw [hxrep_z, hs1m, midpoint_eq_smul_add]; norm_num; module)

theorem QZKSYKG1 {V : Set V3} {ul vl : List V3} {k : ℕ} {p : Equiv.Perm ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hk : k ∈ ({0, 1, 2, 3, 4} : Set ℕ)) (hne : mcell k V ul ≠ ∅)
    (hperm : permutes p (Set.Icc 0 (k - 1)))
    (hfix : ∀ j : ℕ, k ≤ j → p j = j) (hvl : vl = leftActionList p ul) :
    barV V 3 vl := by
  subst hvl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · have : p = Equiv.refl ℕ := Equiv.ext fun j => hfix j (Nat.zero_le j)
    subst this; rwa [p14_leftActionList_refl]
  · have h0 : p 0 = 0 := by simpa [Set.mem_Icc] using (hperm 0).mp ⟨Nat.zero_le _, le_rfl⟩
    have : p = Equiv.refl ℕ := p14_eqRefl_of_fix h0 fun j hj => hfix j (by omega)
    subst this; rwa [p14_leftActionList_refl]
  · rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2] at hne
    have hcond : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
      by_contra hc; rw [ite_eq_right hc] at hne; exact hne rfl
    have hperm' : permutes p ({0, 1} : Set ℕ) := fun x => by
      have := hperm x; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢; omega
    exact (LEFT_ACTION_LIST_1_PROPERTIES_ALT V ul (leftActionList p ul) p hpack hsat
      hbar hperm' hfix hcond.1 hcond.2 rfl).1
  · rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3] at hne
    have hcond : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
      by_contra hc; rw [ite_eq_right hc] at hne; exact hne rfl
    exact (LEFT_ACTION_LIST_PROPERTIES hpack hsat hbar hcond.1 hcond.2 (by simpa using hperm) hfix rfl).1
  · rw [(MCELL_EXPLICIT 4 V ul).2.2.2.2 (by norm_num), mcell4] at hne
    have hhl : hl ul < Real.sqrt 2 := by by_contra hc; rw [ite_eq_right hc] at hne; exact hne rfl
    exact YIFVQDV_1 V ul 3 p hpack hbar hhl (by simpa using hperm)

end Kepler.Text
