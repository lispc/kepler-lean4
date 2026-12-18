module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.ClosestPointCapstones
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Packing.MarchalCells.CellCovering
public import Kepler.Text.Packing.MarchalCells.NullBoundaryKit

@[expose] public section

/-!
# Marchal Cells: Null-Boundary Overlap `SLTSTLO2` and Cell Rigidity `DDZUPHJ` (`SLTSTLO.hl`, Part 3 & `DDZUPHJ.hl`)

Port of Flyspeck `packing/SLTSTLO.hl` (Part 3) and `packing/DDZUPHJ.hl`:
* Proof that `mcell 1 ∩ mcell 3 ⊆ sltZ` (`p13t_mcell1_mcell3_subset_Z`) and
  cell uniqueness off the null set `sltZ` (`p13_cell_unique_off_Z`).
* `SLTSTLO2`: pairwise overlaps of distinct Marchal cells on `ul` lie in a
  single null set `Z`.
* `DDZUPHJ`: cell rigidity for `mcell k V ul` and `mcell k V vl`.
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

private theorem p13t_omega3_dist (V : Set V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3]) :
    dist u0 (omegaListN V [u0, u1, u2, u3] 3) = hl [u0, u1, u2, u3] := by
  obtain ⟨a, hsing, hacc, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V [u0, u1, u2, u3] hp hs hb
  have hs3cc : omegaListN V [u0, u1, u2, u3] 3 = circumcenter (setOfList [u0, u1, u2, u3]) := by
    change closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3])) _ = _
    rw [TRUNCATE_SIMPLEX_REFL 3 _ hb.1, hsing, CLOSEST_POINT_SING, hacc]
  rw [hs3cc, dist_comm]
  exact (HL_EQ_DIST0 V 3 [u0, u1, u2, u3] hp hb).symm

private theorem p13t_omega1_mid (V : Set V3) (u0 u1 u2 u3 : V3)
    (hp : Packing V) (hbar1 : barV V 1 [u0, u1]) (hhh : hl [u0, u1] < Real.sqrt 2) :
    omegaListN V [u0, u1, u2, u3] 1 = midpoint ℝ u0 u1 := by
  rw [OMEGA_LIST_TRUNCATE_1, XNHPWAB1 V [u0, u1] 1 hp hbar1 hhh,
    show setOfList [u0, u1] = ({u0, u1} : Set V3) by ext x; simp [setOfList], CIRCUMCENTER_2]

private theorem p13t_mcell1_mcell3_subset_Z (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hm1 : p ∈ mcell 1 V ul) (hm3 : p ∈ mcell 3 V ul) : p ∈ sltZ V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  set L := [u0, u1, u2, u3]
  rw [(MCELL_EXPLICIT 1 V L).2.1] at hm1
  rw [(MCELL_EXPLICIT 3 V L).2.2.2.1] at hm3
  have hH : Real.sqrt 2 ≤ hl L := by by_contra hc; rw [mcell1, ite_eq_right hc] at hm1; exact hm1
  rw [mcell1, ite_eq_left hH] at hm1
  have hcond3 : hl (truncateSimplex 2 L) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl L := by
    by_contra h; rw [mcell3, ite_eq_right h] at hm3; exact hm3
  rw [mcell3, ite_eq_left hcond3] at hm3
  have hTR2 : truncateSimplex 2 L = [u0, u1, u2] := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hbar2 : barV V 2 [u0, u1, u2] := hTR2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 L hb (by omega)
  have h2lt : hl [u0, u1, u2] < Real.sqrt 2 := hTR2 ▸ hcond3.1
  set s1 : V3 := omegaListN V L 1
  set s2 : V3 := omegaListN V L 2
  set s3 : V3 := omegaListN V L 3
  set s : V3 := mxi V L
  obtain ⟨s', hseg0, hdist0, hsm⟩ := MXI_EXPLICIT_OLD V L u0 u1 u2 u3 hs hp hb rfl hcond3.1 hH
  have hseg : s ∈ segment ℝ s2 s3 := by simpa [s, s2, s3, ← hsm] using hseg0
  have hdist : dist u0 s = Real.sqrt 2 := by simpa [s, ← hsm] using hdist0
  have h3h : p ∈ convexHull ℝ ({u0, u1, u2, s} : Set V3) := by
    rw [hTR2, show setOfList [u0, u1, u2] ∪ {s} = ({u0, u1, u2, s} : Set V3) by
      ext x; simp [setOfList]; tauto] at hm3
    exact hm3
  have hrog4 : p ∈ convexHull ℝ ({u0, s1, s2, s3} : Set V3) := by
    have h := hm1.1.1; rwa [ROGERS_EXPLICIT V L hs hp hb] at h
  have hnotgt : p ∉ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2) := by
    have hh := hm1.2
    rwa [show hdV L = u0 from rfl, show hdV L.tail = u1 from rfl,
      (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2] at hh
  have hdec : hl [u0, u1] ≤ hl [u0, u1, u2] := by
    simpa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u0).2.1] using
      HL_DECREASE V [u0, u1, u2] 2 1 hp hbar2 (by omega)
  have hhh : hl [u0, u1] < Real.sqrt 2 := lt_of_le_of_lt hdec h2lt
  have hbar1 : barV V 1 [u0, u1] := by
    have := TRUNCATE_SIMPLEX_BARV V 1 2 [u0, u1, u2] hbar2 (by omega)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1] at this
  have hs1mid : s1 = midpoint ℝ u0 u1 := p13t_omega1_mid V u0 u1 u2 u3 hp hbar1 hhh
  have hs1' : s1 = (1 / 2 : ℝ) • (u0 + u1) := by
    rw [hs1mid, midpoint_eq_smul_add]; norm_num
  have hs2cc : s2 = circumcenter (setOfList [u0, u1, u2]) :=
    p13t_omega2_cc V u0 u1 u2 u3 hp hbar2 h2lt
  have hs2dist : dist u0 s2 = hl [u0, u1, u2] := p13t_omega2_dist V u0 u1 u2 u3 hp hbar2 h2lt
  have hset3 : setOfList [u0, u1, u2] = ({u0, u1, u2} : Set V3) := by ext x; simp [setOfList]
  have hs2hull : s2 ∈ convexHull ℝ ({u0, u1, u2} : Set V3) := by
    have h := XNHPWAB2 V [u0, u1, u2] 2 hp hbar2 h2lt
    rwa [← OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3, hset3] at h
  obtain ⟨hu01, hu02, hu12⟩ := p13t_barV2_ne V u0 u1 u2 hbar2
  have hdim3 : affDim ({u0, u1, u2} : Set V3) = 2 := hset3 ▸ MHFTTZN1 V [u0, u1, u2] 2 hp hbar2
  have hs2notab : s2 ∉ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) :=
    hs2cc ▸ p13t_circ2_notMem_aff_pair V u0 u1 u2 hp hbar2 h2lt hu01
  have hs2vor : s2 ∈ voronoiList V [u0, u1, u2] :=
    hTR2 ▸ OMEGA_LIST_N_IN_VORONOI_LIST V L 3 2 hb (by omega)
  have hs3vor : s3 ∈ voronoiList V [u0, u1, u2] := by
    have h := OMEGA_LIST_N_IN_VORONOI_LIST V L 3 3 hb le_rfl
    rw [TRUNCATE_SIMPLEX_REFL 3 _ hb.1] at h
    exact p13t_voronoiList_mono (fun x hx => by simp [L, setOfList] at hx ⊢; tauto) h
  have hsvor : s ∈ voronoiList V [u0, u1, u2] :=
    (CONVEX_VORONOI_LIST V [u0, u1, u2]).segment_subset hs2vor hs3vor hseg
  have hsnot : s ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    p13t_notMem_aff_of_vor V u0 u1 u2 s hp hbar2 hsvor (hdist.symm ▸ h2lt)
  have hs3not : s3 ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    p13t_notMem_aff_of_vor V u0 u1 u2 s3 hp hbar2 hs3vor
      (by rw [p13t_omega3_dist V u0 u1 u2 u3 hs hp hb]; linarith [hcond3.2, h2lt])
  have hli_ky : LinearIndependent ℝ ![u0 - s, u1 - s, u2 - s] :=
    p13t_li_base_swap (p13t_li_triple u0 u1 u2 s hdim3 hsnot hu02 hu12
      (fun h => hsnot (h ▸ subset_affineSpan ℝ _ (by simp))) hu01
      (fun h => hsnot (h ▸ subset_affineSpan ℝ _ (by simp)))
      (fun h => hsnot (h ▸ subset_affineSpan ℝ _ (by simp))))
  have hli4 : LinearIndependent ℝ ![u0 - u2, u1 - u2, s3 - u2] :=
    p13t_li_triple u0 u1 u2 s3 hdim3 hs3not hu02 hu12
      (fun h => hs3not (h ▸ subset_affineSpan ℝ _ (by simp))) hu01
      (fun h => hs3not (h ▸ subset_affineSpan ℝ _ (by simp)))
      (fun h => hs3not (h ▸ subset_affineSpan ℝ _ (by simp)))
  have hss2 : s ≠ s2 := fun h => by linarith [h ▸ hdist, hs2dist]
  have hrog4u : p ∈ convexHull ℝ ({u0, u1, s2, s3} : Set V3) := by
    have hr := hrog4; rw [CONVEX_HULL_4] at hr ⊢
    obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hbsum, hbeq⟩ := hr
    exact ⟨b0 + b1 * (1 / 2), b1 * (1 / 2), b2, b3, by linarith, by positivity, hb2, hb3,
      by linarith, by rw [hbeq, hs1']; module⟩
  have hky := p13t_hull_ky5 u0 u1 u2 s s2 s3 p hli_ky hss2 hs2hull hs2notab hseg h3h hrog4u
  obtain ⟨m, n, hpmn, hmab, hncd⟩ := CONVEX_HULL_4_IMP_2_2 u0 u1 s2 s p hky
  have segP : ∀ {a b z : V3}, z ∈ segment ℝ a b → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1 - t) • a + t • b :=
    fun hz => by rw [segment_eq_image] at hz; obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hz; exact ⟨t, h0, h1, rfl⟩
  obtain ⟨θ, hθ0, hθ1, hpw⟩ := segP hpmn
  obtain ⟨τm, hτm0, hτm1, hmw⟩ := segP hmab
  obtain ⟨ν, hν0, hν1, hnw⟩ := segP hncd
  obtain ⟨B, hB0, hB1, hsw⟩ := segP hseg
  have hnw23 : n = (1 - ν * B) • s2 + (ν * B) • s3 := by rw [hnw, hsw]; module
  by_cases hτhalf : (1 / 2 : ℝ) ≤ τm
  · set lam : ℝ := 2 * τm - 1
    have hmw' : m = (1 + lam) • s1 - lam • u0 := by
      have : u1 = (2 : ℝ) • s1 - u0 := by rw [hs1']; module
      rw [hmw, this]; module
    have hpsegA : p = (-(1 - θ) * lam) • u0 + ((1 - θ) * (1 + lam)) • s1
        + (θ * (1 - ν * B)) • s2 + (θ * (ν * B)) • s3 := by rw [hpw, hmw', hnw23]; module
    rw [CONVEX_HULL_4] at hrog4
    obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hasum, haeq⟩ := hrog4
    have hs2hull4 : s2 ∈ convexHull ℝ ({u0, u1, u2, u2} : Set V3) := by
      rwa [show ({u0, u1, u2, u2} : Set V3) = {u0, u1, u2} by ext z; simp]
    rw [CONVEX_HULL_4] at hs2hull4
    obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hksum, hkeq⟩ := hs2hull4
    have hs2repr : s2 = k0 • u0 + k1 • u1 + (k2 + k3) • u2 := by rw [hkeq]; module
    have hk23ne : k2 + k3 ≠ 0 := fun hz => hs2notab <| convexHull_subset_affineSpan _ <|
      convexHull_pair (𝕜 := ℝ) u0 u1 ▸ ⟨k0, k1, hk0, hk1, by linarith, by rw [hs2repr, hz]; simp⟩
    have huniq := p13t_omega_coords_unique (m0 := k0) (m1 := k1) (m2 := k2 + k3)
      hli4 hs1mid hk23ne (by linarith) hs2repr (by ring) hasum hpsegA haeq
    have ha0z : a0 = 0 := le_antisymm (by nlinarith [huniq.1]) ha0
    have hB7 : p ∈ (affineSpan ℝ ({s1, s2, s3} : Set V3) : Set V3) := by
      refine convexHull_subset_affineSpan _ ?_
      rw [show ({s1, s2, s3} : Set V3) = {s1, s2, s3, s3} by ext z; simp, CONVEX_HULL_4]
      exact ⟨a1, a2, a3, 0, ha1, ha2, ha3, le_rfl, by linarith, by rw [haeq, ha0z]; simp⟩
    simp only [sltZ, Set.mem_union]; tauto
  · set μ : ℝ := 2 * τm
    have hμ0 : 0 ≤ μ := by linarith
    have hμ1 : μ ≤ 1 := by linarith
    have hmw' : m = (1 - μ) • u0 + μ • s1 := by rw [hmw, hs1']; module
    set τq : ℝ := (1 - θ) * μ + θ
    have hτq0 : 0 ≤ τq := by positivity
    have hτq1 : τq ≤ 1 := by nlinarith only [hθ0, hθ1, hμ0, hμ1]
    by_cases hden : τq = 0
    · have hθz : θ = 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) hμ0]
      have hpm : p = m := by rw [hpw, hθz]; simp
      have hmaff : m ∈ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) :=
        convexHull_subset_affineSpan _ (convexHull_pair (𝕜 := ℝ) u0 u1 ▸ hmab)
      have hB6 : p ∈ (affineSpan ℝ ({hdV L, hdV L.tail, hdV L.tail.tail} : Set V3) : Set V3) := by
        rw [hpm]; exact affineSpan_mono ℝ (by intro z hz; simp [L, hdV] at hz ⊢; tauto) hmaff
      simp only [sltZ, Set.mem_union]; tauto
    · have hτqpos : 0 < τq := lt_of_le_of_ne hτq0 (Ne.symm hden)
      set q : V3 := (θ / τq) • n + ((1 - θ) * μ / τq) • s1
      have hpq : p = (1 - τq) • u0 + τq • q := by
        have hqsmul : τq • q = θ • n + ((1 - θ) * μ) • s1 := by
          simp only [q, smul_add, smul_smul, mul_div_cancel₀ _ hτqpos.ne']
        have hcoef : 1 - τq = (1 - θ) * (1 - μ) := by simp only [τq]; ring
        rw [hpw, hmw', hqsmul, hcoef]; module
      have hqseg : q ∈ segment ℝ n s1 :=
        ⟨θ / τq, (1 - θ) * μ / τq, div_nonneg hθ0 hτq0, div_nonneg (mul_nonneg (by linarith) hμ0) hτq0,
          by field_simp [hτqpos.ne']; ring, rfl⟩
      have hs1vor : s1 ∈ voronoiList V [u0, u1] := by
        have h := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1] 1 1 hbar1 le_rfl
        rw [TRUNCATE_SIMPLEX_REFL 1 [u0, u1] hbar1.1] at h
        change omegaListN V [u0, u1, u2, u3] 1 ∈ _
        rw [OMEGA_LIST_TRUNCATE_1]; exact h
      have hsub12 : setOfList [u0, u1] ⊆ setOfList [u0, u1, u2] := fun z hz => by
        simp [setOfList] at hz ⊢; tauto
      have hnvor : n ∈ voronoiList V [u0, u1] :=
        (CONVEX_VORONOI_LIST V [u0, u1]).segment_subset
          (p13t_voronoiList_mono hsub12 hs2vor) (p13t_voronoiList_mono hsub12 hs3vor)
          ⟨1 - ν * B, ν * B, by nlinarith, by positivity, by ring, hnw23.symm⟩
      have hqvor : q ∈ voronoiList V [u0, u1] :=
        (CONVEX_VORONOI_LIST V [u0, u1]).segment_subset hnvor hs1vor hqseg
      have hs1ball : dist s1 u0 ≤ Real.sqrt 2 := by
        rw [hs1mid, dist_midpoint_left, show dist u0 u1 = 2 * hl [u0, u1] by rw [p13_hl_pair]; ring]
        norm_num; linarith
      have hnball : dist n u0 ≤ Real.sqrt 2 :=
        ((convexOn_univ_dist u0).le_on_segment (mem_univ s2) (mem_univ s) hncd).trans
          (max_le (by rw [dist_comm, hs2dist]; exact h2lt.le) (by rw [dist_comm, hdist]))
      have hqdist : dist q u0 ≤ Real.sqrt 2 :=
        ((convexOn_univ_dist u0).le_on_segment (mem_univ n) (mem_univ s1) hqseg).trans
          (max_le hnball hs1ball)
      have horth1 : inner ℝ (q - s1) (u1 - s1) = 0 := by
        have h := MHFTTZN4 V [u0, u1] 1 q u1 hp hbar1 (subset_affineSpan ℝ _ hqvor)
          (subset_affineSpan ℝ _ (by simp [setOfList]))
        rw [← inner_eq_dot, show setOfList [u0, u1] = {u0, u1} by ext z; simp [setOfList],
          CIRCUMCENTER_2, ← hs1mid] at h
        exact h
      have hinner_q : inner ℝ (q - u0) (u1 - u0) = (1 / 2) * ‖u1 - u0‖ ^ 2 := by
        rw [show q - u0 = (q - s1) + (s1 - u0) by abel, inner_add_left,
          show inner ℝ (q - s1) (u1 - u0) = 0 by
            rw [show u1 - u0 = (2 : ℝ) • (u1 - s1) by rw [hs1']; module,
              real_inner_smul_right, horth1, mul_zero],
          zero_add, show s1 - u0 = (1 / 2 : ℝ) • (u1 - u0) by rw [hs1']; module,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hqineq : dist q u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2) ≤ inner ℝ (q - u0) (u1 - u0) := by
        rw [hinner_q, p13_hl_pair, show dist u1 u0 = ‖u1 - u0‖ from dist_eq_norm u1 u0,
          show dist u0 u1 = ‖u1 - u0‖ from by rw [dist_eq_norm, norm_sub_rev]]
        have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
        have hAs : dist q u0 / Real.sqrt 2 ≤ 1 := (div_le_one hs2pos).mpr hqdist
        have hring : dist q u0 * ‖u1 - u0‖ * (‖u1 - u0‖ / 2 / Real.sqrt 2) =
            (dist q u0 / Real.sqrt 2) * ((1 / 2) * ‖u1 - u0‖ ^ 2) := by ring
        rw [hring]
        nlinarith [sq_nonneg ‖u1 - u0‖]
      have hpineq : dist p u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2) ≤ inner ℝ (p - u0) (u1 - u0) := by
        have hpd : p - u0 = τq • (q - u0) := by rw [hpq]; module
        rw [dist_eq_norm p u0, hpd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτq0, ← dist_eq_norm,
          real_inner_smul_left]
        have hmul := mul_le_mul_of_nonneg_left hqineq hτq0
        linarith only [hmul]
      have hB3 : p ∈ rconeEq (hdV L) (hdV L.tail) (hl (truncateSimplex 1 L) / Real.sqrt 2) := by
        change inner ℝ (p - u0) (u1 - u0) = dist p u0 * dist u1 u0 * (hl (truncateSimplex 1 L) / Real.sqrt 2)
        rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2]
        have hle : inner ℝ (p - u0) (u1 - u0) ≤ dist p u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2) := by
          rw [inner_eq_dot]; exact le_of_not_gt hnotgt
        exact le_antisymm hle hpineq
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hB3))))

private theorem p13t_mcell0_subset_B2 (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hlt : hl ul < Real.sqrt 2) (h0 : p ∈ mcell 0 V ul) :
    p ∈ ({w : V3 | ‖w - hdV ul‖ = Real.sqrt 2}) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  set L := [u0, u1, u2, u3]
  rw [(MCELL_EXPLICIT 0 V L).1, mcell0] at h0
  have hfar : Real.sqrt 2 ≤ dist p u0 := not_lt.mp (Metric.mem_ball.not.mp h0.2)
  have hbar2 : barV V 2 [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 L hb (by omega)
  have h2lt : hl [u0, u1, u2] < Real.sqrt 2 :=
    lt_of_le_of_lt ((TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2 ▸ HL_DECREASE V L 3 2 hp hb (by omega)) hlt
  have hbar1 : barV V 1 [u0, u1] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1 ▸ TRUNCATE_SIMPLEX_BARV V 1 2 [u0, u1, u2] hbar2 (by omega)
  have h1lt : hl [u0, u1] < Real.sqrt 2 :=
    lt_of_le_of_lt ((TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1 ▸ HL_DECREASE V [u0, u1, u2] 2 1 hp hbar2 (by omega)) h2lt
  have hrog : p ∈ convexHull ℝ ({u0, omegaListN V L 1, omegaListN V L 2, omegaListN V L 3} : Set V3) := by
    have h := h0.1; rwa [ROGERS_EXPLICIT V L hs hp hb] at h
  have hbound : dist p u0 ≤ Real.sqrt 2 := by
    refine Metric.mem_closedBall.mp (convexHull_min ?_ (convex_closedBall u0 (Real.sqrt 2)) hrog)
    rintro z (rfl | rfl | rfl | rfl)
    · simp [Metric.mem_closedBall]
    · rw [Metric.mem_closedBall, p13t_omega1_mid V u0 u1 u2 u3 hp hbar1 h1lt, dist_midpoint_left,
        show dist u0 u1 = 2 * hl [u0, u1] by rw [p13_hl_pair]; ring]; norm_num; linarith
    · rw [Metric.mem_closedBall, dist_comm, p13t_omega2_dist V u0 u1 u2 u3 hp hbar2 h2lt]; linarith
    · rw [Metric.mem_closedBall, dist_comm, p13t_omega3_dist V u0 u1 u2 u3 hs hp hb]; linarith
  change ‖p - u0‖ = Real.sqrt 2
  rw [← dist_eq_norm]; exact le_antisymm hbound hfar

private theorem p13_cell_unique_off_Z (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hpZ : p ∈ rogers V ul \ sltZ V ul)
    {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4)
    (hpi : p ∈ mcell i V ul) (hpj : p ∈ mcell j V ul) : i = j := by
  by_cases h4 : p ∈ mcell 4 V ul
  · have hlt : hl ul < Real.sqrt 2 := by
      by_contra hc; rw [(MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl, mcell4, ite_eq_right hc] at h4; exact h4
    have hall : ∀ k ≤ 4, p ∈ mcell k V ul → k = 4 := fun k hk hpk => by
      interval_cases k
      · exfalso; have hB2 := p13t_mcell0_subset_B2 V ul p hs hp hb hlt hpk
        exact hpZ.2 (by simp only [sltZ, Set.mem_union]; tauto)
      · rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1, ite_eq_right (not_le.mpr hlt)] at hpk; exact hpk.elim
      · rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2, ite_eq_right (fun h => not_le.mpr hlt h.2)] at hpk; exact hpk.elim
      · rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3, ite_eq_right (fun h => not_le.mpr hlt h.2)] at hpk; exact hpk.elim
      · rfl
    rw [hall i hi hpi, hall j hj hpj]
  · have hlt4 : ∀ {k}, k ≤ 4 → p ∈ mcell k V ul → k ≤ 3 := fun {k} hk hpk => by
      by_contra h; exact h4 (show k = 4 by omega ▸ hpk)
    have hi3 := hlt4 hi hpi; have hj3 := hlt4 hj hpj
    have hdisj : ∀ {a b : ℕ}, a < b → b ≤ 3 → p ∈ mcell a V ul → p ∈ mcell b V ul → False := by
      intro a b hab hb3 ha hb'
      rcases (by omega : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
          (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact p13_disjoint_mcell0_mcell1 V ul p hpZ ha hb'
      · exact p13_disjoint_mcell0_mcell2 V ul p hs hp hb hpZ ha hb'
      · exact hpZ.2 (p13t_mcell0_mcell3_subset_Z V ul p hs hp hb ha hb')
      · exact p13_disjoint_mcell1_mcell2 V ul p hpZ ha hb'
      · exact hpZ.2 (p13t_mcell1_mcell3_subset_Z V ul p hs hp hb ha hb')
      · exact hpZ.2 (p13t_mcell2_mcell3_subset_Z V ul p hs hp hb ha hb')
    rcases lt_trichotomy i j with h | h | h
    · exact (hdisj h hj3 hpi hpj).elim
    · exact h
    · exact (hdisj h hi3 hpj hpi).elim

/-- GIANT — HOL `SLTSTLO2` (SLTSTLO.hl:582-3692): away from an explicit null
set `Z` the covering of the Rogers simplex by `mcell 0..4` is unique. -/
theorem SLTSTLO2 (V : Set V3) (ul : List V3) :
    ∃ Z : Set V3, ∀ p : V3, saturated V → Packing V → barV V 3 ul →
      nullSet Z ∧ (p ∈ rogers V ul \ Z → ∃! i : ℕ, i ≤ 4 ∧ p ∈ mcell i V ul) := by
  refine ⟨sltZ V ul, fun p hs hp hb => ⟨p13_sltZ_null V ul hs hp hb, fun hpZ => ?_⟩⟩
  obtain ⟨i, hi4, hpi⟩ := p13_sltstlo2_exists V ul p hs hp hb hpZ
  exact ⟨i, ⟨hi4, hpi⟩, fun j ⟨hj4, hpj⟩ =>
    (p13_cell_unique_off_Z V ul p hs hp hb hpZ hi4 hj4 hpi hpj).symm⟩

/-! ## `DDZUPHJ.hl` -/

private theorem p13_dd_hl_trunc_ge (V : Set V3) (ul vl : List V3) (m : ℕ) (hm : m ≤ 3)
    (hp : Packing V) (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (homega : ∀ i : ℕ, i ≤ 3 → omegaListN V ul i = omegaListN V vl i)
    (hge : Real.sqrt 2 ≤ hl (truncateSimplex m ul)) :
    Real.sqrt 2 ≤ hl (truncateSimplex m vl) := by
  by_contra hcon
  have hlt : hl (truncateSimplex m vl) < Real.sqrt 2 := lt_of_not_ge hcon
  have hw2 := WAUFCHE2 V (truncateSimplex m vl) m hp (TRUNCATE_SIMPLEX_BARV V m 3 vl hb2 hm) hlt
  have hw1 := WAUFCHE1 V (truncateSimplex m ul) m hp (TRUNCATE_SIMPLEX_BARV V m 3 ul hb1 hm)
  have hlen1 : m < ul.length := by rw [hb1.1]; omega
  have hlen2 : m < vl.length := by rw [hb2.1]; omega
  rw [OMEGA_LIST_LEMMA V ul m hlen1, HD_TRUNCATE_SIMPLEX ul m hlen1] at hw1
  rw [OMEGA_LIST_LEMMA V vl m hlen2, HD_TRUNCATE_SIMPLEX vl m hlen2] at hw2
  have hHD : hdV ul = hdV vl := homega 0 (by omega)
  rw [homega m hm, hHD] at hw1
  linarith

private theorem p13_dd_mxi_eq_of_omega (V : Set V3) (ul vl : List V3)
    (hp : Packing V) (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (homega : ∀ i : ℕ, i ≤ 3 → omegaListN V ul i = omegaListN V vl i) :
    mxi V ul = mxi V vl := by
  by_cases h2 : Real.sqrt 2 ≤ hl (truncateSimplex 2 ul)
  · have h2v := p13_dd_hl_trunc_ge V ul vl 2 (by omega) hp hb1 hb2 homega h2
    simp only [mxi, ite_eq_left h2, ite_eq_left h2v, homega 2 (by omega)]
  · have h2v : ¬ Real.sqrt 2 ≤ hl (truncateSimplex 2 vl) := fun hc =>
      h2 (p13_dd_hl_trunc_ge V vl ul 2 (by omega) hp hb2 hb1 (fun i hi => (homega i hi).symm) hc)
    have hHD : hdV ul = hdV vl := homega 0 (by omega)
    simp only [mxi, ite_eq_right h2, ite_eq_right h2v]
    exact congrArg Classical.epsilon (funext fun p => by
      rw [homega 2 (by omega), homega 3 (by omega), hHD])

/-- GIANT — HOL `DDZUPHJ` (DDZUPHJ.hl:59-608): two `barV V 3` lists with the
same full-dimensional Rogers simplex carry the same Marchal cell of every index
`k ≤ 4` with nonempty `mcell k V ul`. -/
theorem DDZUPHJ (V : Set V3) (ul vl : List V3) (k : ℕ)
    (hs : saturated V) (hp : Packing V) (hk : k ≤ 4)
    (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (hrogers : rogers V ul = rogers V vl) (hdim : affDim (rogers V ul) = 3)
    (hne : mcell k V ul ≠ ∅) :
    mcell k V ul = mcell k V vl := by
  have homega := NJIUTIU V ul vl hs hp hb1 hb2 hrogers hdim
  have hHD : hdV ul = hdV vl := homega 0 (by omega)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hge3 : Real.sqrt 2 ≤ hl ul → Real.sqrt 2 ≤ hl vl := fun h => by
    have := p13_dd_hl_trunc_ge V ul vl 3 le_rfl hp hb1 hb2 homega
      (by rwa [TRUNCATE_SIMPLEX_REFL 3 ul hb1.1])
    rwa [TRUNCATE_SIMPLEX_REFL 3 vl hb2.1] at this
  have hpairEq : ∀ u0 u1 u2 u3 v0 v1 v2 v3 : V3,
      truncateSimplex 1 [u0, u1, u2, u3] = truncateSimplex 1 [v0, v1, v2, v3] →
      u0 = v0 ∧ u1 = v1 := fun _ _ _ _ _ _ _ _ h => by
    simpa [(TRUNCATE_SIMPLEX_EXPLICIT_1 ..).2.2] using h
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [(MCELL_EXPLICIT 0 V ul).1, (MCELL_EXPLICIT 0 V vl).1, mcell0, mcell0, hrogers, hHD]
  · have hH : Real.sqrt 2 ≤ hl ul := by
      by_contra h; exact hne (by rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1, ite_eq_right h])
    have hHv := hge3 hH
    rw [(MCELL_EXPLICIT 1 V ul).2.1, (MCELL_EXPLICIT 1 V vl).2.1, mcell1, mcell1,
      ite_eq_left hH, ite_eq_left hHv]
    by_cases hlt1 : hl (truncateSimplex 1 ul) < Real.sqrt 2
    · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb1
      obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hb2
      have htr1 := TEZFFSK V [u0, u1, u2, u3] [v0, v1, v2, v3] 1 hs hp hb1 hb2 hrogers hdim (by omega) hlt1
      obtain ⟨rfl, rfl⟩ := hpairEq _ _ _ _ _ _ _ _ htr1
      rw [hrogers, htr1]; rfl
    · have hge1v : Real.sqrt 2 ≤ hl (truncateSimplex 1 vl) := by
        by_contra h
        have hltv := lt_of_not_ge h
        have htr := TEZFFSK V vl ul 1 hs hp hb2 hb1 hrogers.symm (hrogers ▸ hdim) (by omega) hltv
        exact hlt1 (htr ▸ hltv)
      rw [RCONE_GT_EQ_EMPTY_LEMMA _ _ _ ((le_div_iff₀ h2pos).mpr (by linarith [not_lt.mp hlt1])),
          RCONE_GT_EQ_EMPTY_LEMMA _ _ _ ((le_div_iff₀ h2pos).mpr (by linarith)),
          Set.sdiff_empty, Set.sdiff_empty, hrogers, hHD]
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb1
    obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hb2
    have hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
      by_contra h; exact hne (by rw [(MCELL_EXPLICIT 2 V _).2.2.1, mcell2, ite_eq_right h])
    have htr1 := TEZFFSK V [u0, u1, u2, u3] [v0, v1, v2, v3] 1 hs hp hb1 hb2 hrogers hdim (by omega) hcond.1
    have hcondv : hl (truncateSimplex 1 [v0, v1, v2, v3]) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl [v0, v1, v2, v3] :=
      ⟨htr1 ▸ hcond.1, hge3 hcond.2⟩
    have hmxi := p13_dd_mxi_eq_of_omega V _ _ hp hb1 hb2 homega
    obtain ⟨rfl, rfl⟩ := hpairEq _ _ _ _ _ _ _ _ htr1
    rw [(MCELL_EXPLICIT 2 V _).2.2.1, (MCELL_EXPLICIT 2 V _).2.2.1, mcell2, mcell2,
      ite_eq_left hcond, ite_eq_left hcondv]
    dsimp only
    rw [htr1, hmxi, homega 3 (by omega)]; rfl
  · have hcond : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
      by_contra h; exact hne (by rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3, ite_eq_right h])
    have htr2 := TEZFFSK V ul vl 2 hs hp hb1 hb2 hrogers hdim (by omega) hcond.1
    have hcondv : hl (truncateSimplex 2 vl) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl vl :=
      ⟨htr2 ▸ hcond.1, hge3 hcond.2⟩
    rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, (MCELL_EXPLICIT 3 V vl).2.2.2.1, mcell3, mcell3,
      ite_eq_left hcond, ite_eq_left hcondv, htr2, p13_dd_mxi_eq_of_omega V ul vl hp hb1 hb2 homega]
  · have hlt : hl ul < Real.sqrt 2 := by
      by_contra h; exact hne (by rw [(MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl, mcell4, ite_eq_right h])
    have htr := TEZFFSK V ul vl 3 hs hp hb1 hb2 hrogers hdim le_rfl
      (by rwa [TRUNCATE_SIMPLEX_REFL 3 ul hb1.1])
    rw [TRUNCATE_SIMPLEX_REFL 3 ul hb1.1, TRUNCATE_SIMPLEX_REFL 3 vl hb2.1] at htr
    rw [htr]

end Kepler.Text
