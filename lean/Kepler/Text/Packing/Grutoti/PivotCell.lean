module

/-
Kepler.Text.Packing.Grutoti.PivotCell — Per-cell non-nullness, wedge-volume identity,
and reversed-edge k ∈ {3,4} exclusion for `GRUTOTI`.
-/

public import Kepler.Text.Packing.Grutoti.CapWedgeVol

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

private theorem p23_pivot_mid_dist (a b : V3) :
    dist (a + (1 / 2 : ℝ) • (b - a)) a = hl [a, b] := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num), HL_2, dist_eq_norm, norm_sub_rev]; ring

private theorem p23_pivot_mid_dist' (a b : V3) :
    dist (a + (1 / 2 : ℝ) • (b - a)) b = hl [a, b] := by
  rw [dist_eq_norm, show a + (1 / 2 : ℝ) • (b - a) - b = (1 / 2 : ℝ) • (a - b) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), HL_2, dist_eq_norm]; ring

private theorem p23_pivot_mid_dot_fwd (a b : V3) :
    (a + (1 / 2 : ℝ) • (b - a) - a) ⬝ᵥ (b - a) = dist a b * dist a b / 2 := by
  have h1 : inner ℝ (a + (1 / 2 : ℝ) • (b - a) - a) (b - a) = dist a b * dist a b / 2 := by
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm,
      dist_eq_norm, norm_sub_rev]; ring
  rw [← inner_eq_dot]; exact h1

private theorem p23_pivot_mid_dot_rev (a b : V3) :
    (a + (1 / 2 : ℝ) • (b - a) - b) ⬝ᵥ (a - b) = dist a b * dist a b / 2 := by
  have h1 : inner ℝ (a + (1 / 2 : ℝ) • (b - a) - b) (a - b) = dist a b * dist a b / 2 := by
    rw [show a + (1 / 2 : ℝ) • (b - a) - b = (1 / 2 : ℝ) • (a - b) by module,
      real_inner_smul_left, real_inner_self_eq_norm_mul_norm, dist_eq_norm]; ring
  rw [← inner_eq_dot]; exact h1

private theorem p23_pivot_mid_rconeGt (a b : V3) {t : ℝ} (hab : a ≠ b) (ht1 : t < 1) :
    a + (1 / 2 : ℝ) • (b - a) ∈ rconeGt a b t := by
  show _ < _
  have hL : (0 : ℝ) < dist a b := dist_pos.mpr hab
  rw [p23_pivot_mid_dot_fwd, p23_pivot_mid_dist, HL_2, dist_comm b a]
  nlinarith [mul_pos hL hL]

private theorem p23_pivot_mid_hull2 (a b : V3) :
    a + (1 / 2 : ℝ) • (b - a) ∈ convexHull ℝ ({a, b} : Set V3) := by
  rw [convexHull_pair, mem_segment_iff_div]
  exact ⟨1, 1, zero_le_one, zero_le_one, by norm_num, by field_simp; module⟩

private theorem p23_pivot_mid_mem_mcell2shape {x y c1 c2 : V3} {t : ℝ} (ht1 : t ≤ 1) :
    x + (1 / 2 : ℝ) • (y - x) ∈
      (rconeGe x y t ∩ rconeGe y x t ∩ affGe {x, y} {c1, c2} : Set V3) := by
  refine ⟨⟨?_, ?_⟩, CONVEX_HULL_4_SUBSET_AFF_GE_2_2 x y c1 c2
    (convexHull_mono (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
      (p23_pivot_mid_hull2 x y))⟩
  · show _ ≤ _
    rw [p23_pivot_mid_dot_fwd, p23_pivot_mid_dist, HL_2, dist_comm y x]
    nlinarith [dist_nonneg (x := x) (y := y)]
  · show _ ≤ _
    rw [p23_pivot_mid_dot_rev, p23_pivot_mid_dist', HL_2]
    nlinarith [dist_nonneg (x := x) (y := y)]

theorem p23_pivot_perm_pack {V : Set V3} {a b : V3} {vl : List V3}
    (hb : barV V 3 vl) (htr : truncateSimplex 1 vl = [a, b]) :
    initialSublist [a, b] vl ∧ elV vl 0 = a ∧ elV vl 1 = b := by
  obtain ⟨hinit, -⟩ := p23_trunc_init_len 1 vl (by have := hb.1; omega)
  rw [htr] at hinit
  obtain ⟨v0, v1, v2, v3, hv⟩ := BARV_3_EXPLICIT V vl hb
  have h1 : [v0, v1] = [a, b] := ((TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2.symm.trans (hv ▸ htr))
  injection h1 with ha hb'; injection hb' with hb2
  exact ⟨hinit, by simp [hv, elV, ha], by simp [hv, elV, hb2]⟩

private theorem p23_pivot_trunc2_form {V : Set V3} {u0 u1 : V3} {ul : List V3}
    (hb : barV V 3 ul) (htr1 : truncateSimplex 1 ul = [u0, u1]) :
    truncateSimplex 2 ul = [u0, u1, elV ul 2] := by
  obtain ⟨v0, v1, v2, v3, hvul⟩ := BARV_3_EXPLICIT V ul hb
  have h1 : [v0, v1] = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2.symm.trans (hvul ▸ htr1)
  injection h1 with ha hb; injection hb with hc _
  rw [hvul, (TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2, ha, hc]; simp [elV]

private theorem p23_pivot_setOfList4_form {V : Set V3} {u0 u1 : V3} {ul : List V3}
    (hb : barV V 3 ul) (htr1 : truncateSimplex 1 ul = [u0, u1]) :
    (ul.toFinset : Set V3) = ({u0, u1, elV ul 2, elV ul 3} : Set V3) := by
  obtain ⟨v0, v1, v2, v3, hvul⟩ := BARV_3_EXPLICIT V ul hb
  have h1 : [v0, v1] = [u0, u1] := (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2.symm.trans (hvul ▸ htr1)
  injection h1 with ha hb; injection hb with hc _
  ext w; simp [hvul, elV, ha, hc]

private theorem not_nullSet_empty_elim {X : Set V3} (hnnX : ¬ nullSet X) (h : X = ∅) : False :=
  hnnX (h ▸ measure_empty)

private theorem cellParams_spec {V : Set V3} {X : Set V3} (hm : X ∈ mcellSet V) :
    (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧
      X = mcell (cellParams V X).1 V (cellParams V X).2 := by
  obtain ⟨j, wl, hXw, hbarw⟩ := hm
  exact Classical.epsilon_spec
    (p := fun p : ℕ × List V3 => p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2)
    ⟨(min j 4, wl), by omega, hbarw, by rw [hXw, p23_mcell_reduce]⟩

private theorem cellParamsD_spec {V : Set V3} {X : Set V3} {u0 u1 : V3}
    (hwit : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧
      initialSublist [u0, u1] p.2) :
    (cellParamsD V X [u0, u1]).1 ≤ 4 ∧ barV V 3 (cellParamsD V X [u0, u1]).2 ∧
      X = mcell (cellParamsD V X [u0, u1]).1 V (cellParamsD V X [u0, u1]).2 ∧
      initialSublist [u0, u1] (cellParamsD V X [u0, u1]).2 :=
  Classical.epsilon_spec hwit

private theorem mcell2_cap_eq {V : Set V3} {u0 u1 : V3} {r d : ℝ} {X : Set V3} {ul : List V3}
    (hr1 : r ≤ 1) (hd : 0 < d) (hd1 : d < 1) (hne : u0 ≠ u1) (hnnX : ¬ nullSet X)
    (hp : Packing V) (hw1 : hl [u0, u1] / Real.sqrt 2 ≤ d)
    (hqbar : barV V 3 ul) (hinit : initialSublist [u0, u1] ul) (hXm : X = mcell 2 V ul) :
    X ⊆ (affineSpan ℝ ({u0, u1, mxi V ul, omegaListN V ul 3} : Set V3)) ∧
    X ∩ grutotiConicCap u0 u1 r d =
      (affGe {u0, u1} {mxi V ul, omegaListN V ul 3} : Set V3) ∩ grutotiConicCap u0 u1 r d := by
  have htr1 : truncateSimplex 1 ul = [u0, u1] := p23_trunc1_of_init hinit
  have hfam : ul ∈ p23Fam V u0 u1 := ⟨hqbar, htr1⟩
  have hd0 : hdV ul = u0 := p23_hdV_eq_u0 hfam
  have hd1v : hdV ul.tail = u1 := p23_hdTail_eq_u1 hfam
  rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2] at hXm
  by_cases hcond : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
  · simp only [hcond, and_self, ↓reduceIte] at hXm
    rw [htr1, hd0, hd1v] at hXm
    obtain ⟨yl, hyl⟩ := hinit
    have hu0V : u0 ∈ V := BARV_SUBSET V 3 ul hqbar (by rw [hyl]; simp)
    have hu1V : u1 ∈ V := BARV_SUBSET V 3 ul hqbar (by rw [hyl]; simp)
    have hcapcone := p23_cap_sub_rconeGe2 (Packing.dist_ge_two hp hu0V hu1V hne) hr1 hd hw1
      (by rw [HL_2]; positivity) (lt_of_le_of_lt hw1 hd1)
    refine ⟨fun z hz => p23_affGe_mem_affineSpan2 (hXm ▸ hz).2, Set.Subset.antisymm ?_ ?_⟩
    · rintro z ⟨hzX, hzD⟩; exact ⟨(hXm ▸ hzX).2, hzD⟩
    · rintro z ⟨hzL, hzD⟩; exact ⟨hXm.symm ▸ ⟨⟨(hcapcone hzD).1, (hcapcone hzD).2⟩, hzL⟩, hzD⟩
  · exact False.elim (not_nullSet_empty_elim hnnX (by simpa [hcond] using hXm))

private theorem mcell3_hull_eq {V : Set V3} {u0 u1 : V3} {X : Set V3} {ul : List V3}
    (hnnX : ¬ nullSet X) (hqbar : barV V 3 ul) (htr1 : truncateSimplex 1 ul = [u0, u1])
    (hXm : X = mcell 3 V ul) :
    X = convexHull ℝ ({u0, u1, elV ul 2, mxi V ul} : Set V3) := by
  rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3] at hXm
  by_cases hcond : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
  · simp only [hcond, and_self, ↓reduceIte] at hXm
    rw [p23_pivot_trunc2_form hqbar htr1] at hXm
    have hsets : ([u0, u1, elV ul 2].toFinset : Set V3) ∪ {mxi V ul} = ({u0, u1, elV ul 2, mxi V ul} : Set V3) := by
      ext w; simp; tauto
    rwa [hsets] at hXm
  · exact False.elim (not_nullSet_empty_elim hnnX (by simpa [hcond] using hXm))

private theorem mcell4_hull_eq {V : Set V3} {u0 u1 : V3} {X : Set V3} {ul : List V3}
    (hnnX : ¬ nullSet X) (hqbar : barV V 3 ul) (htr1 : truncateSimplex 1 ul = [u0, u1])
    (hXm : X = mcell 4 V ul) :
    X = convexHull ℝ ({u0, u1, elV ul 2, elV ul 3} : Set V3) := by
  rw [(MCELL_EXPLICIT 4 V ul).2.2.2.2 (Nat.le_refl 4), mcell4] at hXm
  by_cases hcond : hl ul < Real.sqrt 2
  · simpa [hcond, p23_pivot_setOfList4_form hqbar htr1] using hXm
  · exact False.elim (not_nullSet_empty_elim hnnX (by simpa [hcond] using hXm))

private theorem not_coplanar_of_hull {X : Set V3} {a b c d : V3} (hnnX : ¬ nullSet X)
    (hX : X = convexHull ℝ ({a, b, c, d} : Set V3)) :
    ¬ Coplanar ℝ ({a, b, c, d} : Set V3) := fun hcop =>
  hnnX (p23_coplanar_affineSpan_null hcop
    (hX ▸ convexHull_min (subset_affineSpan ℝ _) (AffineSubspace.convex _)))

private theorem not_nullSet_of_vol_pos {S : Set V3} (hpos : 0 < volume.real S) : ¬ nullSet S := by
  intro hn; rw [Measure.real_def, show volume S = 0 from hn] at hpos; simp at hpos

theorem p23_pivot_cell_nn (V : Set V3) (u0 u1 : V3) (r d : ℝ) (X : Set V3)
    (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < d) (hd1 : d < 1)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) (hnnX : ¬ nullSet X)
    (hp : Packing V) (hw1 : hl [u0, u1] / Real.sqrt 2 ≤ d)
    (hm : X ∈ mcellSet V) (hu0 : u0 ∈ VX V X) (hu1 : u1 ∈ VX V X)
    (hwit : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧
      initialSublist [u0, u1] p.2) :
    ¬ nullSet (X ∩ grutotiConicCap u0 u1 r d) := by
  set m : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0)
  have hmball : m ∈ Metric.ball u0 (Real.sqrt 2) := by
    rw [Metric.mem_ball, p23_pivot_mid_dist]; exact hhl
  have hkge2 : 2 ≤ (cellParams V X).1 := p23_edge_cell_k_ge_two V X u0 u1 hm hu0 hu1 hne
  obtain ⟨hcple, hcpbar, hcpX⟩ := cellParams_spec hm
  have hcp0 : (cellParams V X).1 ≠ 0 := by omega
  have hu0L : u0 ∈ ((truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset : Set V3) := by
    simpa [VX, hnnX, hcp0] using hu0
  have hu1L : u1 ∈ ((truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset : Set V3) := by
    simpa [VX, hnnX, hcp0] using hu1
  have hmhull : m ∈ convexHull ℝ ({u0, u1} : Set V3) := p23_pivot_mid_hull2 u0 u1
  have hmX : m ∈ X := by
    have hcp_cases : (cellParams V X).1 = 2 ∨ (cellParams V X).1 = 3 ∨ (cellParams V X).1 = 4 := by omega
    rcases hcp_cases with hcp2 | hcp3 | hcp4
    · rw [hcp2] at hu0L hu1L
      obtain ⟨w0, w1, w2, w3, hwv⟩ := BARV_3_EXPLICIT V (cellParams V X).2 hcpbar
      have htr1f : truncateSimplex 1 (cellParams V X).2 = [w0, w1] :=
        hwv ▸ (TRUNCATE_SIMPLEX_EXPLICIT_1 w0 w1 w2 w3).2.2
      have hhd0 : hdV (cellParams V X).2 = w0 := by rw [hwv]; simp [hdV]
      have hhd1 : hdV (cellParams V X).2.tail = w1 := by rw [hwv]; simp [hdV]
      have hsu : u0 = w0 ∨ u0 = w1 := by simpa [htr1f] using hu0L
      have hsu1 : u1 = w0 ∨ u1 = w1 := by simpa [htr1f] using hu1L
      rw [hcpX, hcp2, (MCELL_EXPLICIT 2 V _).2.2.1, mcell2]
      by_cases hcond : hl (truncateSimplex 1 (cellParams V X).2) < Real.sqrt 2 ∧
          Real.sqrt 2 ≤ hl (cellParams V X).2
      · have ht1' : hl (truncateSimplex 1 (cellParams V X).2) / Real.sqrt 2 ≤ 1 :=
          le_of_lt ((div_lt_iff₀ (by positivity)).mpr (by simpa using hcond.1))
        simp only [hcond, and_self, ↓reduceIte]
        rw [hhd0, hhd1]
        rcases hsu with rfl | rfl <;> rcases hsu1 with rfl | rfl
        · exact absurd rfl hne
        · exact p23_pivot_mid_mem_mcell2shape ht1'
        · rw [show m = u1 + (1 / 2 : ℝ) • (u0 - u1) by dsimp [m]; module]
          exact p23_pivot_mid_mem_mcell2shape ht1'
        · exact absurd rfl hne
      · exact False.elim (not_nullSet_empty_elim hnnX (by
          rw [hcpX, hcp2, (MCELL_EXPLICIT 2 V _).2.2.1, mcell2]; simp [hcond]))
    · rw [hcp3] at hu0L hu1L
      rw [hcpX, hcp3, (MCELL_EXPLICIT 3 V _).2.2.2.1, mcell3]
      by_cases hcond : hl (truncateSimplex 2 (cellParams V X).2) < Real.sqrt 2 ∧
          Real.sqrt 2 ≤ hl (cellParams V X).2
      · simp only [hcond, and_self, ↓reduceIte]
        refine convexHull_mono (fun z hz => Set.mem_union_left _ ?_) hmhull
        rcases hz with rfl | rfl <;> assumption
      · exact False.elim (not_nullSet_empty_elim hnnX (by
          rw [hcpX, hcp3, (MCELL_EXPLICIT 3 V _).2.2.2.1, mcell3]; simp [hcond]))
    · rw [hcp4] at hu0L hu1L
      rw [hcpX, hcp4, (MCELL_EXPLICIT 4 V _).2.2.2.2 (Nat.le_refl 4), mcell4]
      by_cases hcond : hl (cellParams V X).2 < Real.sqrt 2
      · simp only [hcond, ↓reduceIte]
        obtain ⟨⟨tl4, htl4⟩, -⟩ := p23_trunc_init_len 3 (cellParams V X).2 (by have := hcpbar.1; omega)
        refine convexHull_mono (fun z hz => ?_) hmhull
        rcases hz with rfl | rfl
        · simp only [Finset.mem_coe, List.mem_toFinset] at hu0L ⊢; rw [htl4]; exact List.mem_append.mpr (Or.inl hu0L)
        · simp only [Finset.mem_coe, List.mem_toFinset] at hu1L ⊢; rw [htl4]; exact List.mem_append.mpr (Or.inl hu1L)
      · exact False.elim (not_nullSet_empty_elim hnnX (by
          rw [hcpX, hcp4, (MCELL_EXPLICIT 4 V _).2.2.2.2 (Nat.le_refl 4), mcell4]; simp [hcond]))
  obtain ⟨hq4le, hqbar, hqXm, hqinit⟩ := cellParamsD_spec hwit
  set ul := (cellParamsD V X [u0, u1]).2
  have htr1 : truncateSimplex 1 ul = [u0, u1] := p23_trunc1_of_init hqinit
  have hq_cases : (cellParamsD V X [u0, u1]).1 = 0 ∨ (cellParamsD V X [u0, u1]).1 = 1 ∨
      (cellParamsD V X [u0, u1]).1 = 2 ∨ (cellParamsD V X [u0, u1]).1 = 3 ∨
      (cellParamsD V X [u0, u1]).1 = 4 := by omega
  rcases hq_cases with hq0 | hq1 | hq2 | hq3 | hq4
  · rw [hq0, (MCELL_EXPLICIT 0 V ul).1, mcell0] at hqXm
    obtain ⟨yl, hyl⟩ := hqinit
    have hhd : hdV ul = u0 := by rw [hyl]; simp [hdV]
    exact absurd hmball (hhd ▸ (hqXm ▸ hmX).2)
  · rw [hq1, (MCELL_EXPLICIT 1 V ul).2.1, mcell1] at hqXm
    by_cases hcond1 : Real.sqrt 2 ≤ hl ul
    · obtain ⟨yl, hyl⟩ := hqinit
      have hhd0 : hdV ul = u0 := by rw [hyl]; simp [hdV]
      have hhd1 : hdV ul.tail = u1 := by rw [hyl]; simp [hdV]
      simp only [hcond1, ↓reduceIte] at hqXm
      rw [hhd0, hhd1, htr1] at hqXm
      exact absurd (p23_pivot_mid_rconeGt u0 u1 hne (lt_of_le_of_lt hw1 hd1)) (hqXm ▸ hmX).2
    · exact False.elim (not_nullSet_empty_elim hnnX (by simpa [hcond1] using hqXm))
  · obtain ⟨hXspan, heq⟩ := mcell2_cap_eq hr1 hd hd1 hne hnnX hp hw1 hqbar hqinit (hq2 ▸ hqXm)
    have hpos := CONIC_CAP_INTER_CONVEX_HULL_4_GT_0 u0 u1 (mxi V ul) (omegaListN V ul 3) r d
      hr hd1 hd.le (fun hcp' => hnnX (p23_coplanar_affineSpan_null hcp' hXspan))
    have hsub : grutotiConicCap u0 u1 r d ∩
        convexHull ℝ ({u0, u1, mxi V ul, omegaListN V ul 3} : Set V3) ⊆
        X ∩ grutotiConicCap u0 u1 r d := fun _ ⟨hzD, hzh⟩ =>
      heq ▸ ⟨CONVEX_HULL_4_SUBSET_AFF_GE_2_2 u0 u1 (mxi V ul) (omegaListN V ul 3) hzh, hzD⟩
    exact fun hnull => not_nullSet_of_vol_pos hpos (measure_mono_null hsub hnull)
  · have hXhull := mcell3_hull_eq hnnX hqbar htr1 (hq3 ▸ hqXm)
    have hpos := CONIC_CAP_INTER_CONVEX_HULL_4_GT_0 u0 u1 (elV ul 2) (mxi V ul) r d
      hr hd1 hd.le (not_coplanar_of_hull hnnX hXhull)
    rw [← hXhull, Set.inter_comm] at hpos
    exact not_nullSet_of_vol_pos hpos
  · have hXhull := mcell4_hull_eq hnnX hqbar htr1 (hq4 ▸ hqXm)
    have hpos := CONIC_CAP_INTER_CONVEX_HULL_4_GT_0 u0 u1 (elV ul 2) (elV ul 3) r d
      hr hd1 hd.le (not_coplanar_of_hull hnnX hXhull)
    rw [← hXhull, Set.inter_comm] at hpos
    exact not_nullSet_of_vol_pos hpos

theorem p23_pivot_cell_eq (V : Set V3) (u0 u1 : V3) (r d : ℝ) (X : Set V3)
    (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < d) (hd1 : d < 1)
    (hne : u0 ≠ u1) (hnnX : ¬ nullSet X)
    (hn : ¬ nullSet (X ∩ grutotiConicCap u0 u1 r d))
    (hp : Packing V)
    (hw1 : hl [u0, u1] / Real.sqrt 2 ≤ d)
    (hw3 : ∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
      ¬nullSet (mcell 3 V vl ∩ grutotiConicCap u0 u1 r d) →
      (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, mxi V vl} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, mxi V vl} : Set V3), z ∉ rconeGt u0 u1 d)
    (hw4 : ∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
      ¬nullSet (mcell 4 V vl ∩ grutotiConicCap u0 u1 r d) →
      (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, elV vl 3} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, elV vl 3} : Set V3), z ∉ rconeGt u0 u1 d)
    (hwit : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧
      initialSublist [u0, u1] p.2) :
    volume.real (X ∩ grutotiConicCap u0 u1 r d) =
      volume.real (grutotiConicCap u0 u1 r d) * dihX V X (u0, u1) / (2 * Real.pi) := by
  obtain ⟨hq4le, hqbar, hXm, hinit⟩ := cellParamsD_spec hwit
  set ul := (cellParamsD V X [u0, u1]).2 with huldef
  have htr1 : truncateSimplex 1 ul = [u0, u1] := p23_trunc1_of_init hinit
  have hfam : ul ∈ p23Fam V u0 u1 := ⟨hqbar, htr1⟩
  have hq_cases : (cellParamsD V X [u0, u1]).1 = 0 ∨ (cellParamsD V X [u0, u1]).1 = 1 ∨
      (cellParamsD V X [u0, u1]).1 = 2 ∨ (cellParamsD V X [u0, u1]).1 = 3 ∨
      (cellParamsD V X [u0, u1]).1 = 4 := by omega
  rcases hq_cases with hq0 | hq1 | hq2 | hq3 | hq4
  · refine False.elim (not_nullSet_empty_elim hn (Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzX, hzD⟩ => ?_))
    rw [hq0, (MCELL_EXPLICIT 0 V ul).1, mcell0] at hXm
    have hzm : z ∈ rogers V ul \ Metric.ball (hdV ul) (Real.sqrt 2) := hXm ▸ hzX
    rw [p23_hdV_eq_u0 hfam] at hzm
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    exact hzm.2 (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hzD.1) (lt_of_le_of_lt hr1 h1)))
  · refine False.elim (not_nullSet_empty_elim hn ?_)
    rw [hq1, (MCELL_EXPLICIT 1 V ul).2.1, mcell1] at hXm
    by_cases hhl2 : Real.sqrt 2 ≤ hl ul
    · simp only [hhl2, ↓reduceIte] at hXm
      rw [p23_hdV_eq_u0 hfam, p23_hdTail_eq_u1 hfam, htr1] at hXm
      exact Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzX, hzD⟩ =>
        (hXm ▸ hzX).2 (grutoti_cap_rcone_mono u0 u1 r (hl [u0, u1] / Real.sqrt 2) d hw1 hzD)
    · simp [hXm, hhl2]
  · obtain ⟨hXspan, heq⟩ := mcell2_cap_eq hr1 hd hd1 hne hnnX hp hw1 hqbar hinit (hq2 ▸ hXm)
    obtain ⟨hc1, hc2, -, hpl⟩ := p23_quartet_nondeg hne hXspan hnnX
    have hdihX : dihX V X (u0, u1) = dihV u0 u1 (mxi V ul) (omegaListN V ul 3) := by
      simp only [dihX, hnnX, hq2, ↓reduceIte, ← huldef, dihu2, p23_elV0 hfam, p23_elV1 hfam]
    rw [heq, p23_vol_D_inter_affGe u0 u1 (mxi V ul) (omegaListN V ul 3) r d hr hd hd1 hc1 hc2 hpl, hdihX]
  · have hXhull := mcell3_hull_eq hnnX hqbar htr1 (hq3 ▸ hXm)
    obtain ⟨hface3, hcone3⟩ := hw3 ul hqbar htr1 ((hq3 ▸ hXm) ▸ hn)
    have hdihX : dihX V X (u0, u1) = dihV u0 u1 (elV ul 2) (mxi V ul) := by
      simp only [dihX, hnnX, hq3, show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte, ← huldef, dihu3,
        p23_elV0 hfam, p23_elV1 hfam]
    rw [p23_hull_arm_eq hr hd hd1 hne hXhull hn hface3 hcone3, hdihX]
  · have hXhull := mcell4_hull_eq hnnX hqbar htr1 (hq4 ▸ hXm)
    obtain ⟨hface4, hcone4⟩ := hw4 ul hqbar htr1 ((hq4 ▸ hXm) ▸ hn)
    have hdihX : dihX V X (u0, u1) = dihV u0 u1 (elV ul 2) (elV ul 3) := by
      simp only [dihX, hnnX, hq4, show ¬ (4 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 3 by decide,
        ↓reduceIte, ← huldef, dihu4, p23_elV0 hfam, p23_elV1 hfam]
    rw [p23_hull_arm_eq hr hd hd1 hne hXhull hn hface4 hcone4, hdihX]

private theorem p23_rev34_hull_form {X S : Set V3} {u0 u1 a b c d : V3} (hu01 : u0 ≠ u1)
    (hXeq : X = convexHull ℝ S) (hsub : S ⊆ ({a, b, c, d} : Set V3))
    (hu0 : u0 ∈ S) (hu1 : u1 ∈ S) (hnnX : ¬ nullSet X) :
    ∃ v w : V3, X = convexHull ℝ ({u0, u1, v, w} : Set V3) ∧
      ¬ Coplanar ℝ ({u0, u1, v, w} : Set V3) := by
  have hSfin : S.Finite := (by simp : ({a, b, c, d} : Set V3).Finite).subset hsub
  have hW4 : hSfin.toFinset.card ≤ 4 := by
    have : hSfin.toFinset ⊆ ({a, b, c, d} : Finset V3) := fun z hz => by
      simpa using hsub (hSfin.mem_toFinset.mp hz)
    exact (Finset.card_le_card this).trans Finset.card_le_four
  have h2sub : ({u0, u1} : Finset V3) ⊆ hSfin.toFinset := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    exact hSfin.mem_toFinset.mpr (hz.elim (· ▸ hu0) (· ▸ hu1))
  have hcard2 : ({u0, u1} : Finset V3).card = 2 := Finset.card_pair hu01
  have hrem_le : (hSfin.toFinset \ {u0, u1}).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset h2sub, hcard2]; omega
  have hkill3 : ∀ p q r : V3, S ⊆ {p, q, r} → False := fun p q r hS3 =>
    hnnX (p23_coplanar_affineSpan_null (p23_coplanar_triple p q r)
      (hXeq ▸ convexHull_min (hS3.trans (subset_affineSpan ℝ _)) (AffineSubspace.convex _)))
  have hrem_eq2 : (hSfin.toFinset \ {u0, u1}).card = 2 := by
    by_contra hne2
    have hle1 : (hSfin.toFinset \ {u0, u1}).card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hem := Finset.card_eq_zero.mp h0
      exact hkill3 u0 u1 u0 fun z hz => by
        by_contra hnot
        have hmem : z ∈ hSfin.toFinset \ {u0, u1} :=
          Finset.mem_sdiff.mpr ⟨hSfin.mem_toFinset.mpr hz, by simp_all⟩
        simp [hem] at hmem
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      exact hkill3 u0 u1 v fun z hz => by
        by_contra hnot
        have hmem : z ∈ hSfin.toFinset \ {u0, u1} :=
          Finset.mem_sdiff.mpr ⟨hSfin.mem_toFinset.mpr hz, by simp_all⟩
        rw [hv] at hmem; simp_all
  obtain ⟨v, w, -, hvw⟩ := Finset.card_eq_two.mp hrem_eq2
  have hS : S = {u0, u1, v, w} := by
    ext z
    have hmem : z ∈ S ↔ z ∈ hSfin.toFinset := hSfin.mem_toFinset.symm
    rw [hmem]
    constructor
    · intro hz
      by_cases h01 : z ∈ ({u0, u1} : Finset V3)
      · rcases Finset.mem_insert.mp h01 with rfl | h1
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp h1))
      · have hvwz : z ∈ ({v, w} : Finset V3) := hvw ▸ Finset.mem_sdiff.mpr ⟨hz, h01⟩
        rcases Finset.mem_insert.mp hvwz with rfl | h1
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h1)))
    · rintro (rfl | rfl | hz | hz)
      · exact hSfin.mem_toFinset.mpr hu0
      · exact hSfin.mem_toFinset.mpr hu1
      · exact hz ▸ (Finset.mem_sdiff.mp (hvw.symm ▸ Finset.mem_insert_self v {w})).1
      · exact hz ▸ (Finset.mem_sdiff.mp (hvw.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).1
  exact ⟨v, w, hS ▸ hXeq, not_coplanar_of_hull hnnX (hS ▸ hXeq)⟩

theorem p23_grutoti_pivot_rev_k34 (V : Set V3) (u0 u1 : V3) (r d : ℝ)
    (X : Set V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (_hr : 0 < r) (_hr1 : r ≤ 1) (_hd : 0 < d) (_hd1 : d < 1)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2)
    (_hw1 : hl [u0, u1] / Real.sqrt 2 ≤ d)
    (_hw3 : ∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
      ¬nullSet (mcell 3 V vl ∩ grutotiConicCap u0 u1 r d) →
      (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, mxi V vl} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, mxi V vl} : Set V3), z ∉ rconeGt u0 u1 d)
    (_hw4 : ∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
      ¬nullSet (mcell 4 V vl ∩ grutotiConicCap u0 u1 r d) →
      (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, elV vl 3} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, elV vl 3} : Set V3), z ∉ rconeGt u0 u1 d)
    (hm : X ∈ mcellSet V) (hu0v : u0 ∈ VX V X) (hu1v : u1 ∈ VX V X)
    (hnnX : ¬ nullSet X)
    (hk34 : (cellParams V X).1 = 3 ∨ (cellParams V X).1 = 4)
    (hwit : ¬ ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧
      X = mcell p.1 V p.2 ∧ initialSublist [u0, u1] p.2) :
    volume.real (X ∩ grutotiConicCap u0 u1 r d) =
      volume.real (grutotiConicCap u0 u1 r d) * dihX V X (u0, u1) / (2 * Real.pi) := by
  obtain ⟨-, hbarul, hcpX⟩ := cellParams_spec hm
  have hcp0 : (cellParams V X).1 ≠ 0 := by omega
  have hu0L : u0 ∈ ((truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset : Set V3) := by
    simpa [VX, hnnX, hcp0] using hu0v
  have hu1L : u1 ∈ ((truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset : Set V3) := by
    simpa [VX, hnnX, hcp0] using hu1v
  set ulc := (cellParams V X).2
  obtain ⟨c, hc0, hc1, hcW, hcHl⟩ := p23_region_exists_c V u0 u1 hs hp hu0 hu1 hne hhl
  have hfinish : ∀ v w : V3, X = convexHull ℝ ({u0, u1, v, w} : Set V3) →
      ¬ Coplanar ℝ ({u0, u1, v, w} : Set V3) → False := fun v w hXhull hcop => by
    have hpos := CONIC_CAP_INTER_CONVEX_HULL_4_GT_0 u0 u1 v w 1 c one_pos hc1 hc0.le hcop
    rw [conicCap, ← hXhull] at hpos
    have hun : (Metric.closedBall u0 1 ∩ rconeGt u0 u1 c : Set V3) ∩ X =
        (X ∩ (Metric.ball u0 1 ∩ rconeGt u0 u1 c)) ∪
        (X ∩ (Metric.sphere u0 1 ∩ rconeGt u0 u1 c)) := by
      rw [← Metric.ball_union_sphere]; ext z; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
    have hBnull : volume (X ∩ (Metric.sphere u0 1 ∩ rconeGt u0 u1 c)) = 0 :=
      measure_mono_null (F := Measure V3) (fun _ hz => hz.2.1) (Measure.addHaar_sphere (volume : Measure V3) u0 1)
    have hA' : ¬ nullSet (X ∩ (Metric.ball u0 1 ∩ rconeGt u0 u1 c)) := fun h0 => by
      have hle : volume ((X ∩ (Metric.ball u0 1 ∩ rconeGt u0 u1 c)) ∪
          (X ∩ (Metric.sphere u0 1 ∩ rconeGt u0 u1 c))) ≤
          volume (X ∩ (Metric.ball u0 1 ∩ rconeGt u0 u1 c)) +
          volume (X ∩ (Metric.sphere u0 1 ∩ rconeGt u0 u1 c)) := measure_union_le _ _
      rw [← hun, show volume (X ∩ (Metric.ball u0 1 ∩ rconeGt u0 u1 c)) = 0 from h0,
        hBnull, add_zero] at hle
      exact not_nullSet_of_vol_pos hpos (le_antisymm hle zero_le)
    have hcover := p23_C_sub_rogers V u0 u1 hp hu0 hu1 hne hhl hs
      (grutoti_barV V u0 u1 hs hp hu0 hu1 hne hhl) c hcW
    obtain ⟨k, vl, -, hbarvl, hXkvl, htrvl⟩ := p23_cover_C V u0 u1 hs hp hu0 hu1 hne c hcHl hcover X hm hA'
    exact hwit ⟨(min k 4, vl), by omega, hbarvl, by rw [hXkvl, p23_mcell_reduce],
      (p23_pivot_perm_pack hbarvl htrvl).1⟩
  obtain ⟨v0, v1, v2, v3, hvul⟩ := BARV_3_EXPLICIT V ulc hbarul
  rcases hk34 with hk3 | hk4
  · rw [show (cellParams V X).1 - 1 = 2 by omega] at hu0L hu1L
    rw [hk3, (MCELL_EXPLICIT 3 V ulc).2.2.2.1, mcell3] at hcpX
    by_cases hcond : hl (truncateSimplex 2 ulc) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ulc
    · simp only [hcond, and_self, ↓reduceIte] at hcpX
      have hS3 : ((truncateSimplex 2 ulc).toFinset : Set V3) ∪ {mxi V ulc} ⊆ ({v0, v1, v2, mxi V ulc} : Set V3) := by
        have htr2 : truncateSimplex 2 ulc = [v0, v1, v2] :=
          hvul ▸ (TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2
        intro z hz; rw [htr2] at hz
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
          Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
      obtain ⟨v, w, hXhull, hcop⟩ := p23_rev34_hull_form hne hcpX hS3
        (Set.mem_union_left _ hu0L) (Set.mem_union_left _ hu1L) hnnX
      exact False.elim (hfinish v w hXhull hcop)
    · exact False.elim (not_nullSet_empty_elim hnnX (by simpa [hcond] using hcpX))
  · rw [show (cellParams V X).1 - 1 = 3 by omega] at hu0L hu1L
    have htr3 : truncateSimplex 3 ulc = ulc := by
      obtain ⟨⟨yl, hy⟩, hlen3⟩ := p23_trunc_init_len 3 ulc (by have := hbarul.1; omega)
      have hlen4 : ulc.length = 4 := hbarul.1
      rw [hy, List.length_append, hlen3] at hlen4
      rw [List.length_eq_zero_iff.mp (by omega : yl.length = 0), List.append_nil] at hy
      exact hy.symm
    rw [hk4, (MCELL_EXPLICIT 4 V ulc).2.2.2.2 (Nat.le_refl 4), mcell4] at hcpX
    by_cases hcond : hl ulc < Real.sqrt 2
    · simp only [hcond, ↓reduceIte] at hcpX
      have hS4 : (ulc.toFinset : Set V3) ⊆ ({v0, v1, v2, v3} : Set V3) := fun z hz => by
        simpa [hvul] using hz
      obtain ⟨v, w, hXhull, hcop⟩ := p23_rev34_hull_form hne hcpX hS4
        (htr3 ▸ hu0L) (htr3 ▸ hu1L) hnnX
      exact False.elim (hfinish v w hXhull hcop)
    · exact False.elim (not_nullSet_empty_elim hnnX (by simpa [hcond] using hcpX))

end Kepler.Text
