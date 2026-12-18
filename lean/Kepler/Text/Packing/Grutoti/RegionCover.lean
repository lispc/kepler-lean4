/-
Kepler.Text.Packing.Grutoti.RegionCover — Truncation finiteness, Rogers/mcell cover,
and P1-P4 extremal bounds (`p23_region_data_full`) for `GRUTOTI`.
-/

module

public import Kepler.Text.Packing.Grutoti.BisectorRegion

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ### B5 kit: the truncation family is finite -/

/-- the `barV V 3` lists truncating to `[u0, u1]` (HL `Ss`) -/
def p23Fam (V : Set V3) (u0 u1 : V3) : Set (List V3) :=
  {vl | barV V 3 vl ∧ truncateSimplex 1 vl = [u0, u1]}

private theorem p23_fam_eq {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hb : barV V 3 vl) (htr : truncateSimplex 1 vl = [u0, u1]) :
    ∃ v2 v3 : V3, vl = [u0, u1, v2, v3] := by
  obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hb
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2] at htr
  simp only [List.cons.injEq, and_true] at htr
  exact ⟨v2, v3, by rw [htr.1, htr.2]⟩

private theorem p23_barV3ImpFinite1 {V : Set V3} {ul : List V3} {u v : V3}
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (huv : {u, v} ⊆ setOfList ul) : dist u v < 4 := by
  obtain ⟨a, ha1, -, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V ul hp hs hb
  have hamem : a ∈ voronoiList V ul := ha1.symm ▸ rfl
  have key : ∀ s ∈ setOfList ul, dist a s < 2 := fun s hsmem => by
    obtain ⟨y, hyV, hyd⟩ := hs a
    have has : a ∈ voronoiClosed V s := Set.mem_sInter.mp hamem _ ⟨s, hsmem, rfl⟩
    exact lt_of_le_of_lt (has y hyV) hyd
  calc dist u v ≤ dist u a + dist a v := dist_triangle u a v
    _ < 4 := by rw [dist_comm u a]; linarith [key u (huv (by simp)), key v (huv (by simp))]

private theorem p23_barV3ImpFinite2 {V : Set V3} {ul : List V3} {v : V3}
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hv : v ∈ setOfList ul) :
    setOfList ul ⊆ Metric.ball v 4 := fun s hsmem =>
  p23_barV3ImpFinite1 hp hs hb fun x hx => by
    rcases (by simpa using hx : x = s ∨ x = v) with rfl | rfl <;> assumption

/-- HL B5 (GRUTOTI.hl:1334-1402): the truncation family is finite. -/
theorem p23_family_finite (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hs : saturated V) : (p23Fam V u0 u1).Finite := by
  have hf := p23_finite_inter_ball V hp u0 4
  have himg := (hf.prod (hf.prod (hf.prod hf))).image
    (fun p : V3 × (V3 × (V3 × V3)) => [p.1, p.2.1, p.2.2.1, p.2.2.2])
  refine himg.subset fun vl ⟨hb, htr⟩ => ?_
  obtain ⟨v2, v3, rfl⟩ := p23_fam_eq hb htr
  have hsub := p23_barV3ImpFinite2 hp hs hb (v := u0) (by simp [setOfList])
  have hVsub := BARV_SUBSET V 3 _ hb
  have hmem : ∀ i ∈ setOfList [u0, u1, v2, v3], i ∈ V ∩ Metric.ball u0 4 :=
    fun i hi => ⟨hVsub hi, hsub hi⟩
  exact ⟨(u0, (u1, (v2, v3))), ⟨hmem u0 (by simp [setOfList]), hmem u1 (by simp [setOfList]),
    hmem v2 (by simp [setOfList]), hmem v3 (by simp [setOfList])⟩, rfl⟩

/-- the head of a family list is `u0` -/
theorem p23_hdV_eq_u0 {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : hdV vl = u0 := by
  obtain ⟨_, _, rfl⟩ := p23_fam_eq hvl.1 hvl.2; rfl

/-- the second entry of a family list is `u1` -/
theorem p23_hdTail_eq_u1 {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : hdV vl.tail = u1 := by
  obtain ⟨_, _, rfl⟩ := p23_fam_eq hvl.1 hvl.2; rfl

/-- the `mcell` dispatch folds into the `≤ 4` range -/
theorem p23_mcell_reduce (i : ℕ) (V : Set V3) (ul : List V3) :
    mcell i V ul = mcell (min i 4) V ul := by
  rcases Nat.lt_or_ge i 4 with hlt | hle
  · rw [min_eq_left hlt.le]
  · rw [min_eq_right hle, (MCELL_EXPLICIT i V ul).2.2.2.2 hle,
      (MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl]

/-! ### B5 kit: the interface is convex and the `affGeAlt` witness is a segment point -/

private theorem p23_voronoiClosed_convex (V : Set V3) (w : V3) :
    Convex ℝ (voronoiClosed V w) := by
  intro x hx y hy a b ha0 hb0 hab z hz
  have key : ∀ p : V3, dist p w ≤ dist p z ↔ 2 * inner ℝ p (z - w) ≤ ‖z‖ ^ 2 - ‖w‖ ^ 2 := fun p => by
    rw [← pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero, dist_eq_norm, dist_eq_norm,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm w p, real_inner_comm z p]
    constructor <;> intro h <;> linarith
  rw [key, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hx' := (key x).mp (hx z hz); have hy' := (key y).mp (hy z hz)
  have h1 := mul_le_mul_of_nonneg_left hx' ha0
  have h2 := mul_le_mul_of_nonneg_left hy' hb0
  have hD : a * (‖z‖ ^ 2 - ‖w‖ ^ 2) + b * (‖z‖ ^ 2 - ‖w‖ ^ 2) = ‖z‖ ^ 2 - ‖w‖ ^ 2 := by
    rw [← add_mul, hab, one_mul]
  linarith

private theorem p23_convex_interface (V : Set V3) (u0 u1 : V3) :
    Convex ℝ (voronoiList V [u0, u1]) :=
  p23_voronoiList_pair V u0 u1 ▸
    (p23_voronoiClosed_convex V u0).inter (p23_voronoiClosed_convex V u1)

private theorem p23_bis_lower (u0 u1 : V3) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) {w : V3}
    (hw : w ∈ voronoiList V [u0, u1]) : dist u0 u1 / 2 ≤ dist u0 w := by
  have hpyth := p23_bis_pythagoras u0 u1 w (p23_voronoiList_sub_bis V u0 u1 hu0 hu1 hw)
  exact (pow_le_pow_iff_left₀ (by positivity) dist_nonneg two_ne_zero).mp (by rw [hpyth]; nlinarith)

private theorem p23_seg_of_affGeAlt (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hneS : (voronoiList V [u0, u1]).Nonempty) (x : V3)
    (hxW : affGeAlt {u0} (voronoiList V [u0, u1]) x) (hball : dist x u0 < 1) :
    ∃ w : V3, w ∈ voronoiList V [u0, u1] ∧ x ∈ convexHull ℝ ({u0, w} : Set V3) := by
  obtain ⟨f, q, qfin, qsub, hxeq, hqnn, hsum⟩ := hxW
  have hTfin : (({u0} ∪ q : Set V3)).Finite := Set.Finite.insert u0 qfin
  set Q := hTfin.toFinset
  have hu0Q : u0 ∈ Q := hTfin.mem_toFinset.mpr (Set.mem_union_left q (Set.mem_singleton u0))
  have hxsum : x = ∑ v ∈ Q, f v • v := by simp only [hxeq, linCombo, hTfin, ↓reduceDIte, Q]
  have hsum1 : ∑ v ∈ Q, f v = 1 := by simpa only [setSum, hTfin, ↓reduceDIte, Q] using hsum
  have hsumsplit : f u0 + ∑ v ∈ Q.erase u0, f v = 1 :=
    (Finset.add_sum_erase Q f hu0Q).trans hsum1
  have hxsplit : x = f u0 • u0 + ∑ v ∈ Q.erase u0, f v • v :=
    hxsum.trans (Finset.add_sum_erase Q (fun v => f v • v) hu0Q).symm
  have hqmem : ∀ v ∈ Q.erase u0, v ∈ q := fun v hv => by
    rcases hTfin.mem_toFinset.mp (Finset.mem_of_mem_erase hv) with h | h
    · exact absurd h (Finset.ne_of_mem_erase hv)
    · exact h
  set t := ∑ v ∈ Q.erase u0, f v
  have htnonneg : 0 ≤ t := Finset.sum_nonneg fun v hv => hqnn v (hqmem v hv)
  have hconv_w : ∀ htpos : 0 < t,
      (∑ v ∈ Q.erase u0, (f v / t) • v) ∈ voronoiList V [u0, u1] ∧
      t • (∑ v ∈ Q.erase u0, (f v / t) • v) = ∑ v ∈ Q.erase u0, f v • v := fun htpos =>
    ⟨Convex.sum_mem (p23_convex_interface V u0 u1)
       (fun v hv => div_nonneg (hqnn v (hqmem v hv)) htpos.le)
       (by rw [← Finset.sum_div, div_self htpos.ne'])
       (fun v hv => qsub (hqmem v hv)),
     (by rw [Finset.smul_sum]
         exact Finset.sum_congr rfl fun v _ => by rw [smul_smul, mul_div_cancel₀ _ htpos.ne'])⟩
  have hf0pos : 0 ≤ f u0 := by
    by_contra hf0; push Not at hf0
    have htpos : 0 < t := by linarith
    obtain ⟨hyS, hyexp⟩ := hconv_w htpos
    set y := ∑ v ∈ Q.erase u0, (f v / t) • v
    have hxx : x - u0 = t • (y - u0) := by
      rw [hxsplit, ← hyexp, show f u0 = 1 - t by linarith]; module
    have hnorm : dist x u0 = t * dist u0 y := by
      rw [dist_eq_norm, hxx, norm_smul, Real.norm_eq_abs, abs_of_pos htpos,
        dist_eq_norm, norm_sub_rev]
    have hlow := p23_bis_lower u0 u1 hu0 hu1 hyS
    have hd2 := Packing.dist_ge_two hp hu0 hu1 hne
    nlinarith
  rcases eq_or_lt_of_le htnonneg with ht0 | htpos
  · have hzero : ∀ v ∈ Q.erase u0, f v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v hv => hqnn v (hqmem v hv)).mp ht0.symm
    have hxu0 : x = u0 := by
      rw [hxsplit, Finset.sum_eq_zero fun v hv => by rw [hzero v hv, zero_smul],
        show f u0 = 1 by linarith, one_smul, add_zero]
    exact ⟨hneS.choose, hneS.choose_spec, hxu0 ▸ subset_convexHull ℝ _ (by simp)⟩
  · obtain ⟨hyS, hyexp⟩ := hconv_w htpos
    refine ⟨_, hyS, ?_⟩
    rw [convexHull_pair]
    exact ⟨1 - t, t, by linarith, htpos.le, by ring,
      by rw [hyexp, show 1 - t = f u0 by linarith, ← hxsplit]⟩

/-! ### B5 kit: the cover C ⊆ ⋃₀ rogers-family and the mcell cover -/

private theorem p23_u0_mem_rogers (V : Set V3) (u0 u1 : V3) {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : u0 ∈ rogers V vl := by
  have hlen : vl.length = 4 := hvl.1.1
  have h0 : omegaListN V vl 0 = u0 := p23_hdV_eq_u0 hvl
  exact h0 ▸ subset_convexHull ℝ _ ⟨0, Set.mem_ofPred_eq.mpr (by omega), rfl⟩

private theorem p23_S_sub_rogers (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hs : saturated V) (hbar : barV V 1 [u0, u1]) :
    voronoiList V [u0, u1] ⊆ ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1} := by
  rw [grutoti_vor_cover V u0 u1 hp hs hbar]
  rintro w ⟨_, ⟨vl, hvl, rfl⟩, hw⟩
  have hlen : vl.length = 4 := hvl.1.1
  refine ⟨rogers V vl, ⟨vl, hvl, rfl⟩, convexHull_mono (𝕜 := ℝ) (fun z hz => ?_) hw⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> exact ⟨_, Set.mem_ofPred_eq.mpr (by omega), rfl⟩

/-- HL B5 (GRUTOTI.hl:1103-1290): the region `C` is covered by the rogers simplices of the family. -/
theorem p23_C_sub_rogers (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2)
    (hs : saturated V) (hbar : barV V 1 [u0, u1]) (c : ℝ)
    (hcovW : ∀ x, x ∈ rconeGt u0 u1 c → affGeAlt {u0} (voronoiList V [u0, u1]) x) :
    Metric.ball u0 1 ∩ rconeGt u0 u1 c ⊆ ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1} := by
  have hneS : (voronoiList V [u0, u1]).Nonempty :=
    ⟨u0 + (1 / 2 : ℝ) • (u1 - u0), p23_midpoint_mem_voronoiList V u0 u1 hp hu0 hu1 hne hhl⟩
  rintro z ⟨hball, hrcone⟩
  obtain ⟨w, hwS, zhull⟩ := p23_seg_of_affGeAlt V u0 u1 hp hu0 hu1 hne hneS z (hcovW z hrcone) hball
  obtain ⟨_, ⟨vl, hvl, rfl⟩, hwR⟩ := p23_S_sub_rogers V u0 u1 hp hs hbar hwS
  exact ⟨rogers V vl, ⟨vl, hvl, rfl⟩, convexHull_min
    (Set.pair_subset (p23_u0_mem_rogers V u0 u1 hvl) hwR) (convex_convexHull ℝ _) zhull⟩

/-- HL B5 (GRUTOTI.hl:1295-1537): the mcell cover over `C`. -/
theorem p23_cover_C (V : Set V3) (u0 u1 : V3)
    (hs : saturated V) (hp : Packing V) (_hu0 : u0 ∈ V) (_hu1 : u1 ∈ V) (_hne : u0 ≠ u1)
    (c : ℝ)
    (hcovHl : ∀ x, x ∈ rconeGt u0 u1 c → x ∈ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2))
    (hcover : Metric.ball u0 1 ∩ rconeGt u0 u1 c ⊆
      ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1}) (X : Set V3)
    (hX : X ∈ mcellSet V) (hnull : ¬ nullSet (X ∩ (Metric.ball u0 1 ∩ rconeGt u0 u1 c))) :
    ∃ k vl, 2 ≤ k ∧ barV V 3 vl ∧ X = mcell k V vl ∧ truncateSimplex 1 vl = [u0, u1] := by
  obtain ⟨i', ul, hXeq, hbarul⟩ := hX
  set C : Set V3 := Metric.ball u0 1 ∩ rconeGt u0 u1 c
  have hsub1 : X ∩ C ⊆ ⋃ vl ∈ p23Fam V u0 u1, X ∩ rogers V vl := by
    rintro z ⟨hzX, hzC⟩
    obtain ⟨_, ⟨vl, hvl, rfl⟩, hzr⟩ := hcover hzC
    exact Set.mem_biUnion hvl ⟨hzX, hzr⟩
  have ⟨vl0, ⟨hbarvl0, htrvl0⟩, hvol⟩ : ∃ vl ∈ p23Fam V u0 u1, volume (X ∩ rogers V vl) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hnull (measure_mono_null hsub1
      ((measure_biUnion_null_iff (p23_family_finite V u0 u1 hp hs).countable).mpr hall))
  have hsub2 : X ∩ rogers V vl0 ⊆ ⋃ i ∈ (Set.Iic 4 : Set ℕ), X ∩ mcell i V vl0 := by
    rintro z ⟨hzX, hzr⟩
    obtain ⟨i, hi, hzr2⟩ := SLTSTLO1 V vl0 z hs hp hbarvl0 hzr
    exact Set.mem_biUnion hi ⟨hzX, hzr2⟩
  have ⟨i, hi4, hvol2⟩ : ∃ i ∈ (Set.Iic 4 : Set ℕ), volume (X ∩ mcell i V vl0) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hvol (measure_mono_null hsub2
      ((measure_biUnion_null_iff (Set.finite_Iic 4).countable).mpr hall))
  have hmem45 : ∀ n : ℕ, n ≤ 4 → n ∈ ({0, 1, 2, 3, 4} : Set ℕ) := fun n hn => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hred : X = mcell (min i' 4) V ul := hXeq.trans (p23_mcell_reduce i' V ul)
  obtain ⟨hieq, hcell⟩ := AJRIPQN V vl0 ul i (min i' 4) hs hp hbarvl0 hbarul
    (hmem45 i hi4) (hmem45 _ (min_le_right _ _)) (by rwa [hred, Set.inter_comm] at hvol2)
  have hXvl0 : X = mcell i V vl0 := by rw [hred, ← hcell, hieq]
  have hi2 : 2 ≤ i := by
    by_contra hlt; push Not at hlt
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · apply hnull
      rw [hXvl0, (MCELL_EXPLICIT 0 V vl0).1, mcell0, p23_hdV_eq_u0 ⟨hbarvl0, htrvl0⟩]
      refine measure_mono_null (Set.subset_empty_iff.mpr (Set.eq_empty_iff_forall_notMem.mpr ?_)) measure_empty
      rintro z ⟨⟨_, hzball⟩, hzC⟩
      have h1s2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
      exact hzball (lt_trans (Metric.mem_ball.mp hzC.1) h1s2)
    · apply hnull
      rw [hXvl0, (MCELL_EXPLICIT 1 V vl0).2.1, mcell1,
        p23_hdTail_eq_u1 ⟨hbarvl0, htrvl0⟩, p23_hdV_eq_u0 ⟨hbarvl0, htrvl0⟩, htrvl0]
      split_ifs
      · exact measure_mono_null (Set.subset_empty_iff.mpr (Set.eq_empty_iff_forall_notMem.mpr
          fun z ⟨⟨_, hzcone⟩, hzC⟩ => hzcone (hcovHl z hzC.2))) measure_empty
      · simp [nullSet]
  exact ⟨i, vl0, hi2, hbarvl0, hXvl0, htrvl0⟩

/-! ### B6 kit: the P1-P4 extremal bounds (HL 1538-2610) -/

theorem p23_coplanar_triple (a b c : V3) : Coplanar ℝ ({a, b, c} : Set V3) :=
  _root_.coplanar_triple (k := ℝ) a b c

private theorem p23_mcell3_sub_span {V : Set V3} {ul : List V3} {u0 u1 : V3}
    (hb : barV V 3 ul) (htr : truncateSimplex 1 ul = [u0, u1]) :
    ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      elV ul 2 ∈ (affineSpan ℝ S : Set V3) → mxi V ul ∈ (affineSpan ℝ S : Set V3) →
      mcell 3 V ul ⊆ (affineSpan ℝ S : Set V3) := by
  obtain ⟨v2, v3, rfl⟩ := p23_fam_eq hb htr
  intro S h0 h1 h2 hm
  rw [(MCELL_EXPLICIT 3 V [u0, u1, v2, v3]).2.2.2.1]; unfold mcell3; split
  · refine convexHull_min (𝕜 := ℝ) (fun z hz => ?_) (AffineSubspace.convex _)
    rcases hz with hz | hz
    · rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 v2 v3).2] at hz
      rcases (by simpa [setOfList] using hz : z = u0 ∨ z = u1 ∨ z = v2) with rfl | rfl | rfl <;> assumption
    · rw [Set.mem_singleton_iff] at hz; exact hz ▸ hm
  · exact Set.empty_subset _

private theorem p23_mcell4_sub_span {V : Set V3} {ul : List V3} {u0 u1 : V3}
    (hb : barV V 3 ul) (htr : truncateSimplex 1 ul = [u0, u1]) :
    ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      elV ul 2 ∈ (affineSpan ℝ S : Set V3) → elV ul 3 ∈ (affineSpan ℝ S : Set V3) →
      mcell 4 V ul ⊆ (affineSpan ℝ S : Set V3) := by
  obtain ⟨v2, v3, rfl⟩ := p23_fam_eq hb htr
  intro S h0 h1 h2 h3
  rw [(MCELL_EXPLICIT 4 V [u0, u1, v2, v3]).2.2.2.2 le_rfl]; unfold mcell4; split
  · refine convexHull_min (𝕜 := ℝ) (fun z hz => ?_) (AffineSubspace.convex _)
    rcases (by simpa [setOfList] using hz : z = u0 ∨ z = u1 ∨ z = v2 ∨ z = v3) with
      rfl | rfl | rfl | rfl <;> assumption
  · exact Set.empty_subset _

private theorem p23_hull4_notIn_plane {X Cst : Set V3} {u0 u1 a b : V3}
    (hspan : ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      a ∈ (affineSpan ℝ S : Set V3) → b ∈ (affineSpan ℝ S : Set V3) →
      X ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ¬ nullSet (X ∩ Cst)) : u0 ∉ (affineSpan ℝ ({u1, a, b} : Set V3)) := fun hu0 =>
  hnn (measure_mono_null Set.inter_subset_left (p23_coplanar_affineSpan_null
    (p23_coplanar_triple u1 a b) (hspan _ hu0 (mem_affineSpan (k := ℝ) (by simp))
      (mem_affineSpan (k := ℝ) (by simp)) (mem_affineSpan (k := ℝ) (by simp)))))

private theorem p23_hull4_notIn_seg {X Cst : Set V3} {u0 u1 a b : V3}
    (hspan : ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      a ∈ (affineSpan ℝ S : Set V3) → b ∈ (affineSpan ℝ S : Set V3) →
      X ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ¬ nullSet (X ∩ Cst)) : u0 ∉ convexHull ℝ ({a, b} : Set V3) := fun hu0 =>
  p23_hull4_notIn_plane hspan hnn (convexHull_min (𝕜 := ℝ)
    (Set.pair_subset (mem_affineSpan (k := ℝ) (by simp)) (mem_affineSpan (k := ℝ) (by simp)))
    (AffineSubspace.convex _) hu0)

private theorem p23_collinear_core (u0 u1 a b : V3) (hne : u0 ≠ u1) (xx : V3)
    (hxx : xx ∈ convexHull ℝ ({a, b} : Set V3)) (_hk1 : ‖xx - u0‖ ≠ 0)
    (hcs : inner ℝ (xx - u0) (u1 - u0) = ‖xx - u0‖ * ‖u1 - u0‖) :
    b ∈ (affineSpan ℝ ({u0, u1, a} : Set V3) : Set V3) ∨
      a ∈ (affineSpan ℝ ({u0, u1, b} : Set V3) : Set V3) := by
  have hk2 : ‖u1 - u0‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  set k1 := ‖xx - u0‖; set k2 := ‖u1 - u0‖
  have hlin : k2 • (xx - u0) = k1 • (u1 - u0) := inner_eq_norm_mul_iff_real.mp hcs
  obtain ⟨u, v, -, -, huv, hxuv⟩ := convexHull_pair (𝕜 := ℝ) a b ▸ hxx
  have hE : (k2 * u) • a + (k2 * v) • b = k1 • (u1 - u0) + k2 • u0 := by
    rw [← smul_smul, ← smul_smul, ← smul_add, hxuv, ← hlin]; module
  by_cases hv : v = 0
  · right
    have hu1 : u = 1 := by linarith
    refine p23_mem_affineSpan_triple u0 u1 b a (k1 / k2) 0 (smul_right_injective V3 hk2 ?_)
    simp only [smul_add, smul_smul, zero_smul, add_zero, mul_div_cancel₀ _ hk2]
    rw [hu1, hv, mul_one, mul_zero, zero_smul, add_zero] at hE
    rw [hE, add_comm]
  · left
    have hvne : k2 * v ≠ 0 := mul_ne_zero hk2 hv
    refine p23_mem_affineSpan_triple u0 u1 a b (k1 / (k2 * v)) (-(k2 * u) / (k2 * v))
      (smul_right_injective V3 hvne ?_)
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hvne]
    have hadd : (k2 * v) • u0 + (k2 * u) • u0 = k2 • u0 := by
      rw [← add_smul, show k2 * v + k2 * u = k2 * (u + v) by ring, huv, mul_one]
    have hbexp : (k2 * v) • b = k1 • (u1 - u0) + k2 • u0 - (k2 * u) • a := by rw [← hE]; module
    rw [hbexp, neg_smul, smul_sub]
    linear_combination (norm := module) -hadd

private theorem p23_hull4_f_lt_one {X Cst : Set V3} {u0 u1 a b : V3} (hne : u0 ≠ u1)
    (hspan : ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      a ∈ (affineSpan ℝ S : Set V3) → b ∈ (affineSpan ℝ S : Set V3) →
      X ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ¬ nullSet (X ∩ Cst)) :
    inner ℝ (smallestAngleLine a b u0 u1 - u0) (u1 - u0) /
      (‖smallestAngleLine a b u0 u1 - u0‖ * ‖u1 - u0‖) < 1 := by
  have hu0K := p23_hull4_notIn_seg hspan hnn
  have hxmem := SMALLEST_ANGLE_IN_CONVEX_HULL a b u0 u1 (smallestAngleLine a b u0 u1) hne hu0K rfl
  have hk1p : 0 < ‖smallestAngleLine a b u0 u1 - u0‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hu0K (h ▸ hxmem))
  have hk2p : 0 < ‖u1 - u0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [div_lt_one (mul_pos hk1p hk2p)]
  refine (real_inner_le_norm _ _).lt_of_ne fun hcs => ?_
  rcases p23_collinear_core u0 u1 a b hne _ hxmem hk1p.ne' hcs with horr | horr
  · exact hnn (measure_mono_null Set.inter_subset_left (p23_coplanar_affineSpan_null
      (p23_coplanar_triple u0 u1 a) (hspan _ (mem_affineSpan (k := ℝ) (by simp))
        (mem_affineSpan (k := ℝ) (by simp)) (mem_affineSpan (k := ℝ) (by simp)) horr)))
  · exact hnn (measure_mono_null Set.inter_subset_left (p23_coplanar_affineSpan_null
      (p23_coplanar_triple u0 u1 b) (hspan _ (mem_affineSpan (k := ℝ) (by simp))
        (mem_affineSpan (k := ℝ) (by simp)) horr (mem_affineSpan (k := ℝ) (by simp)))))

private theorem p23_hull4_plane_dist_pos {X Cst : Set V3} {u0 u1 a b : V3}
    (hspan : ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      a ∈ (affineSpan ℝ S : Set V3) → b ∈ (affineSpan ℝ S : Set V3) →
      X ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ¬ nullSet (X ∩ Cst)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ (affineSpan ℝ ({u1, a, b} : Set V3)), ε ≤ dist u0 z := by
  have hclosed : IsClosed (affineSpan ℝ ({u1, a, b} : Set V3) : Set V3) :=
    (AffineSubspace.isClosed_direction_iff _).mp (Submodule.isClosed_of_finiteDimensional (𝕜 := ℝ) _)
  by_contra h0; push Not at h0
  have hmem : u0 ∈ closure (affineSpan ℝ ({u1, a, b} : Set V3) : Set V3) := Metric.mem_closure_iff.mpr h0
  rw [hclosed.closure_eq] at hmem
  exact p23_hull4_notIn_plane hspan hnn hmem

/-! ## GT-4 wave: the `grutoti_region` B5-B7 extreme-data export kit -/

private theorem p23_rconeGt_cos_lt {u0 u1 z : V3} {d : ℝ} (hne : u0 ≠ u1)
    (hmem : z ∈ rconeGt u0 u1 d) :
    d < inner ℝ (z - u0) (u1 - u0) / (‖z - u0‖ * ‖u1 - u0‖) := by
  simp only [rconeGt, Set.mem_ofPred_eq, dist_eq_norm] at hmem
  rw [← inner_eq_dot] at hmem
  have hmem' : ‖z - u0‖ * ‖u1 - u0‖ * d < inner ℝ (z - u0) (u1 - u0) := hmem
  have hza : 0 < ‖z - u0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => by simp [h] at hmem')
  have hdb : 0 < ‖u1 - u0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  exact (lt_div_iff₀ (mul_pos hza hdb)).mpr (by linarith)

private theorem p23_smallestAngle_cos {u0 u1 a b z : V3} (hne : u0 ≠ u1)
    (hu0K : u0 ∉ convexHull ℝ ({a, b} : Set V3)) (hzmem : z ∈ convexHull ℝ ({a, b} : Set V3)) :
    inner ℝ (z - u0) (u1 - u0) / (‖z - u0‖ * ‖u1 - u0‖) ≤
      inner ℝ (smallestAngleLine a b u0 u1 - u0) (u1 - u0) /
        (‖smallestAngleLine a b u0 u1 - u0‖ * ‖u1 - u0‖) := by
  rw [inner_eq_dot, inner_eq_dot]
  exact SMALLEST_ANGLE_LINE_PROPERTY a b u0 u1 (smallestAngleLine a b u0 u1) z hne hu0K rfl hzmem

/-- Unified finite-family extremal bounds for P1-P4 (`mcell 3` and `mcell 4`). -/
private theorem p23_hull4_fam_bounds {u0 u1 : V3} {C : Set V3}
    (hne : u0 ≠ u1) {c : ℝ} (hc1 : c < 1) {fam : Set (List V3)} (hfam : fam.Finite)
    (X : List V3 → Set V3) (a b : List V3 → V3)
    (hspan : ∀ ul ∈ fam, ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) →
      u1 ∈ (affineSpan ℝ S : Set V3) → a ul ∈ (affineSpan ℝ S : Set V3) →
      b ul ∈ (affineSpan ℝ S : Set V3) → X ul ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ∀ ul ∈ fam, ¬ nullSet (X ul ∩ C)) :
    (∃ d1 : ℝ, d1 < 1 ∧ ∀ ul ∈ fam,
      inner ℝ (smallestAngleLine (a ul) (b ul) u0 u1 - u0) (u1 - u0) /
        (‖smallestAngleLine (a ul) (b ul) u0 u1 - u0‖ * ‖u1 - u0‖) ≤ d1) ∧
    (∃ r1 : ℝ, 0 < r1 ∧ ∀ ul ∈ fam, ∀ z ∈ (affineSpan ℝ ({u1, a ul, b ul} : Set V3)),
      r1 ≤ dist u0 z) := by
  set f : List V3 → ℝ := fun ul =>
    inner ℝ (smallestAngleLine (a ul) (b ul) u0 u1 - u0) (u1 - u0) /
      (‖smallestAngleLine (a ul) (b ul) u0 u1 - u0‖ * ‖u1 - u0‖)
  constructor
  · by_cases hemp : fam = ∅
    · exact ⟨c, hc1, fun _ h => absurd h (hemp ▸ Set.notMem_empty _)⟩
    · obtain ⟨ul0, hul0, hmax⟩ := Set.exists_max_image fam f hfam (Set.ne_empty_iff_nonempty.mp hemp)
      exact ⟨f ul0, p23_hull4_f_lt_one hne (hspan ul0 hul0) (hnn ul0 hul0), hmax⟩
  · by_cases hemp : fam = ∅
    · exact ⟨1 / 2, by norm_num, fun _ h => absurd h (hemp ▸ Set.notMem_empty _)⟩
    · have hex : ∀ ul : List V3, ∃ ε : ℝ, ul ∈ fam →
          0 < ε ∧ ∀ z ∈ (affineSpan ℝ ({u1, a ul, b ul} : Set V3)), ε ≤ dist u0 z := fun ul => by
        by_cases h : ul ∈ fam
        · obtain ⟨ε, hε0, hεle⟩ := p23_hull4_plane_dist_pos (hspan ul h) (hnn ul h)
          exact ⟨ε, fun _ => ⟨hε0, hεle⟩⟩
        · exact ⟨1 / 2, fun h' => absurd h' h⟩
      choose ε hε using hex
      obtain ⟨ul1, hul1, hmin⟩ := Set.exists_min_image fam ε hfam (Set.ne_empty_iff_nonempty.mp hemp)
      exact ⟨ε ul1, (hε ul1 hul1).1, fun ul hul z hz => (hmin ul hul).trans ((hε ul hul).2 z hz)⟩

theorem p23_region_data_full (V : Set V3) (u0 u1 : V3) (e : Set V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) (_he : e = {u0, u1}) :
    ∃ c r d : ℝ, 0 < c ∧ c < 1 ∧ 0 < r ∧ r ≤ 1 ∧ 0 < d ∧ d < 1 ∧ c ≤ d ∧
      (∀ X : Set V3, X ∈ mcellSet V ∧ ¬nullSet (X ∩ grutotiConicCap u0 u1 r d) →
        ∃ k : ℕ, ∃ vl : List V3, 2 ≤ k ∧ barV V 3 vl ∧ X = mcell k V vl ∧
          truncateSimplex 1 vl = [u0, u1]) ∧
      hl [u0, u1] / Real.sqrt 2 ≤ d ∧
      (∀ x : V3, x ∈ rconeGt u0 u1 c → affGeAlt {u0} (voronoiList V [u0, u1]) x) ∧
      (∀ x : V3, x ∈ rconeGt u0 u1 c →
        x ∈ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2)) ∧
      (∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
        ¬nullSet (mcell 3 V vl ∩ grutotiConicCap u0 u1 r d) →
        (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, mxi V vl} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, mxi V vl} : Set V3), z ∉ rconeGt u0 u1 d) ∧
      (∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
        ¬nullSet (mcell 4 V vl ∩ grutotiConicCap u0 u1 r d) →
        (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, elV vl 3} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, elV vl 3} : Set V3), z ∉ rconeGt u0 u1 d) := by
  obtain ⟨c, hc0, hc1, hcW, hcHl⟩ := p23_region_exists_c V u0 u1 hs hp hu0 hu1 hne hhl
  have hbar := grutoti_barV V u0 u1 hs hp hu0 hu1 hne hhl
  set C : Set V3 := Metric.ball u0 1 ∩ rconeGt u0 u1 c
  have hB5 := p23_cover_C V u0 u1 hs hp hu0 hu1 hne c hcHl
    (p23_C_sub_rogers V u0 u1 hp hu0 hu1 hne hhl hs hbar c hcW)
  have hfam_fin := p23_family_finite V u0 u1 hp hs
  set famP3 : Set (List V3) := {vl | barV V 3 vl ∧ ¬ nullSet (mcell 3 V vl ∩ C) ∧ truncateSimplex 1 vl = [u0, u1]}
  set famP4 : Set (List V3) := {vl | barV V 3 vl ∧ ¬ nullSet (mcell 4 V vl ∩ C) ∧ truncateSimplex 1 vl = [u0, u1]}
  obtain ⟨⟨d1, hd1lt, hd1ub⟩, ⟨r3, hr3pos, hr3le⟩⟩ :=
    p23_hull4_fam_bounds (C := C) (fam := famP3) hne hc1 (hfam_fin.subset fun _ ⟨hb, _, htr⟩ => ⟨hb, htr⟩)
      (mcell 3 V) (fun ul => elV ul 2) (mxi V)
      (fun _ ⟨hb, _, htr⟩ => p23_mcell3_sub_span hb htr) (fun _ h => h.2.1)
  obtain ⟨⟨d2, hd2lt, hd2ub⟩, ⟨r4, hr4pos, hr4le⟩⟩ :=
    p23_hull4_fam_bounds (C := C) (fam := famP4) hne hc1 (hfam_fin.subset fun _ ⟨hb, _, htr⟩ => ⟨hb, htr⟩)
      (mcell 4 V) (fun ul => elV ul 2) (fun ul => elV ul 3)
      (fun _ ⟨hb, _, htr⟩ => p23_mcell4_sub_span hb htr) (fun _ h => h.2.1)
  set d := max c (max (hl [u0, u1] / Real.sqrt 2) (max d1 d2))
  set r := min (1 / 2) (min r3 r4)
  have hdd1 : d1 ≤ d := (le_max_left d1 d2).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hdd2 : d2 ≤ d := (le_max_right d1 d2).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hhl1 : hl [u0, u1] / Real.sqrt 2 < 1 := (div_lt_one (Real.sqrt_pos.mpr two_pos)).mpr hhl
  have hrLt1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hDC : grutotiConicCap u0 u1 r d ⊆ C := fun z ⟨hzball, hzr⟩ =>
    ⟨Metric.closedBall_subset_ball hrLt1 hzball, grutoti_rconeGt_subset u0 u1 c d (le_max_left _ _) hzr⟩
  have hgateC : ∀ (k : ℕ) (vl : List V3),
      ¬ nullSet (mcell k V vl ∩ grutotiConicCap u0 u1 r d) → ¬ nullSet (mcell k V vl ∩ C) :=
    fun _ _ hnnD h0 => hnnD (measure_mono_null (Set.inter_subset_inter_right _ hDC) h0)
  refine ⟨c, r, d, hc0, hc1, lt_min (by norm_num) (lt_min hr3pos hr4pos), hrLt1.le,
    hc0.trans_le (le_max_left _ _), max_lt hc1 (max_lt hhl1 (max_lt hd1lt hd2lt)),
    le_max_left _ _, fun X ⟨hX, hn⟩ => hB5 X hX fun h0 => hn (measure_mono_null
      (Set.inter_subset_inter_right _ hDC) h0),
    (le_max_left _ _).trans (le_max_right _ _), hcW, hcHl, ?_, ?_⟩
  · intro vl hb htr hnnD
    refine ⟨fun z hz => (min_le_right _ _).trans ((min_le_left _ _).trans
      (hr3le vl ⟨hb, hgateC 3 vl hnnD, htr⟩ z hz)), fun z hzhull hzrcone => ?_⟩
    have hprop := p23_smallestAngle_cos hne
      (p23_hull4_notIn_seg (p23_mcell3_sub_span hb htr) hnnD) hzhull
    linarith [p23_rconeGt_cos_lt hne hzrcone,
      (hd1ub vl ⟨hb, hgateC 3 vl hnnD, htr⟩).trans hdd1]
  · intro vl hb htr hnnD
    refine ⟨fun z hz => (min_le_right _ _).trans ((min_le_right _ _).trans
      (hr4le vl ⟨hb, hgateC 4 vl hnnD, htr⟩ z hz)), fun z hzhull hzrcone => ?_⟩
    have hprop := p23_smallestAngle_cos hne
      (p23_hull4_notIn_seg (p23_mcell4_sub_span hb htr) hnnD) hzhull
    linarith [p23_rconeGt_cos_lt hne hzrcone,
      (hd2ub vl ⟨hb, hgateC 4 vl hnnD, htr⟩).trans hdd2]

end Kepler.Text
