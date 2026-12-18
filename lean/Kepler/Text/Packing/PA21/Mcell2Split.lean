/-
Cohesive submodule `Kepler.Text.Packing.PA21.Mcell2Split` (split from `PackingAuto21`).
-/
module

public import Kepler.Text.Packing.PA21.ConvexBisector
public import Kepler.Geom.WedgeVolume
public import Kepler.Geom.LuneVolume

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Matrix

/-! ## Cell Parameters & Dihedral Identities -/

theorem INITIAL_SUBLIST_2 (ul : List V3) (h : ul.length = 4) :
    initialSublist [elV ul 0, elV ul 1] ul := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp_all [initialSublist, elV]

theorem MCELL2_CELL_PARAMETERS_EXIST (V : Set V3) (ul : List V3) (X : Set V3)
    (hp : Packing V) (hs : saturated V) (hX : X = mcell2 V ul) (hb : barV V 3 ul)
    (hn : ¬nullSet X) : (cellParamsD V X [elV ul 0, elV ul 1]).1 = 2 :=
  MCELL_CELL_PARAMETERS_D_EXIST V ul [elV ul 0, elV ul 1] 2 X (by norm_num) hp hs
    (hX.trans (BumpP4.MCELL2 V ul)) hb (INITIAL_SUBLIST_2 ul (by simpa using hb.1)) hn

theorem MCELL2_PARAM_D_UL (V : Set V3) (ul ul' vl : List V3) (X : Set V3)
    (hp : Packing V) (hs : saturated V) (hX : X = mcell2 V ul) (hb : barV V 3 ul)
    (hn : ¬nullSet X) (his : initialSublist ul' ul) (hvl : vl = (cellParamsD V X ul').2) :
    X = mcell2 V vl ∧ barV V 3 vl ∧ initialSublist ul' vl :=
  BumpP4.MCELL2 V vl ▸ MCELL_PARAM_D_UL V ul ul' vl X 2 (by norm_num) hp hs hX hb hn his hvl

theorem MCELL2_DIHX (V X : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    dihX V X (elV ul 0, elV ul 1) =
      dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) := by
  have hq1 := MCELL2_CELL_PARAMETERS_EXIST V ul X hp hs hX hb hn
  set vl := (cellParamsD V X [elV ul 0, elV ul 1]).2
  obtain ⟨hXv, hbv, his⟩ := MCELL2_PARAM_D_UL V ul [elV ul 0, elV ul 1] vl X hp hs hX hb hn
    (INITIAL_SUBLIST_2 ul (by simpa using hb.1)) rfl
  have hpre : elV vl 0 = elV ul 0 ∧ elV vl 1 = elV ul 1 := by
    obtain ⟨yl, hy⟩ := his; rw [hy]; simp [elV]
  have hXe : mcell 2 V vl = mcell 2 V ul :=
    (BumpP4.MCELL2 V vl).symm.trans (hXv.symm.trans (hX.trans (BumpP4.MCELL2 V ul)))
  have hd : ¬nullSet (mcell 2 V vl) := fun hc => hn (hXv ▸ (BumpP4.MCELL2 V vl ▸ hc))
  have hI := (MCELL_ID_OMEGA_LIST_N V 2 2 vl ul hp hs hbv hb hXe hd (by simp) (by simp)).2 3 (by omega)
  have hM := MCELL_ID_MXI_2 V 2 2 vl ul hp hs hbv hb hXe hd (by simp) (by simp)
  simp only [dihX, hn, ↓reduceIte, hq1, dihu2]
  show dihV (elV vl 0) (elV vl 1) (mxi V vl) (omegaListN V vl 3) = _
  rw [hpre.1, hpre.2, hM, hI]

/-! ## Bisectors, Cones, and Trigonometric Identities -/

theorem BIS_LE_INTER (u0 u1 : V3) : bisLe u0 u1 ∩ bisLe u1 u0 = bis u0 u1 := by
  ext x; exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.symm.le⟩⟩

theorem BIS_LE_UNION (u0 u1 : V3) : bisLe u0 u1 ∪ bisLe u1 u0 = Set.univ := by
  ext x; simp [bisLe, le_total]

theorem BIS_HYPERPLANE (u0 u1 : V3) :
    bis u0 u1 = {p : V3 | ((2:ℝ) • (u0 - u1)) ⬝ᵥ p = (u0 - u1) ⬝ᵥ (u0 + u1)} := by
  ext p
  change dist p u0 = dist p u1 ↔ ((2:ℝ) • (u0 - u1)) ⬝ᵥ p = (u0 - u1) ⬝ᵥ (u0 + u1)
  have h1 : (((2:ℝ) • (u0 - u1)) ⬝ᵥ p : ℝ) = inner ℝ ((2:ℝ) • (u0 - u1)) p := (inner_eq_dot _ _).symm
  have h2 : ((u0 - u1) ⬝ᵥ (u0 + u1) : ℝ) = inner ℝ (u0 - u1) (u0 + u1) := (inner_eq_dot _ _).symm
  rw [h1, h2, dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, inner_sub_left, inner_sub_left,
    inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm p u0, real_inner_comm p u1, real_inner_comm u1 u0]
  constructor <;> intro h <;> linarith

theorem MCELL2_INTER_BIS_LE_MEASURABLE (u0 u1 : V3) (V : Set V3) (X : Set V3)
    (ul : List V3) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hX : X = mcell2 V ul) : MeasurableSet (X ∩ bisLe u0 u1) :=
  ((hX.trans (BumpP4.MCELL2 V ul)) ▸ MEASURABLE_MCELL V ul 2 hs hp hb).inter
    (isClosed_le (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet

theorem RCONE_GT_SCALE (u0 u1 u : V3) (a t : ℝ) (ht : 0 < t)
    (h : u0 + u ∈ rconeGt u0 u1 a) : u0 + t • u ∈ rconeGt u0 u1 a := by
  change (u0 + u - u0) ⬝ᵥ (u1 - u0) > dist (u0 + u) u0 * dist u1 u0 * a at h
  change (u0 + t • u - u0) ⬝ᵥ (u1 - u0) > dist (u0 + t • u) u0 * dist u1 u0 * a
  rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left, ← inner_eq_dot] at h
  rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left, ← inner_eq_dot,
    real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  nlinarith

private theorem p21_cos_arcV (u v x : V3) :
    Real.cos (arcV u v x) = ((v - u) ⬝ᵥ (x - u)) / (dist v u * dist x u) := by
  have hcs : |((v - u) ⬝ᵥ (x - u) : ℝ)| ≤ dist v u * dist x u := by
    simpa [inner_eq_dot, dist_eq_norm] using abs_real_inner_le_norm (v - u) (x - u)
  unfold arcV
  rcases eq_or_ne (dist v u * dist x u) 0 with h0 | h0
  · have hnum : ((v - u) ⬝ᵥ (x - u) : ℝ) = 0 := by
      rw [← inner_eq_dot]
      rcases mul_eq_zero.1 h0 with h | h <;> simp [dist_eq_zero.1 h]
    rw [h0, hnum, div_zero]; exact Real.cos_arccos (by norm_num) (by norm_num)
  · have hpos : 0 < dist v u * dist x u :=
      lt_of_le_of_ne (mul_nonneg dist_nonneg dist_nonneg) h0.symm
    have hbd : |(v - u) ⬝ᵥ (x - u) / (dist v u * dist x u)| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos]; exact (div_le_one hpos).2 hcs
    exact Real.cos_arccos (abs_le.1 hbd).1 (abs_le.1 hbd).2

theorem RCONE_GE_COS (u v : V3) (a : ℝ) (huv : u ≠ v) :
    rconeGe u v a = {u} ∪ {x : V3 | a ≤ Real.cos (arcV u v x)} := by
  ext x
  by_cases hx : x = u
  · subst hx; simp [rconeGe, ← inner_eq_dot]
  · have hden : 0 < dist v u * dist x u := mul_pos (dist_pos.2 huv.symm) (dist_pos.2 hx)
    simp only [rconeGe, Set.mem_union, Set.mem_singleton_iff, hx, false_or, Set.mem_ofPred_eq,
      p21_cos_arcV, le_div_iff₀ hden]
    have hcomm : ((v - u) ⬝ᵥ (x - u) : ℝ) = (x - u) ⬝ᵥ (v - u) := dotProduct_comm _ _
    rw [show a * (dist v u * dist x u) = dist x u * dist v u * a by ring, hcomm]

theorem DIST_LAW_OF_COS_ALT (u v w : V3) :
    dist v w ^ 2 =
      dist u v ^ 2 + dist u w ^ 2 - 2 * dist u v * dist u w * Real.cos (arcV u v w) := by
  have hmul : dist v u * dist w u * Real.cos (arcV u v w) = inner ℝ (v - u) (w - u) := by
    rw [p21_cos_arcV, inner_eq_dot]
    rcases eq_or_ne (dist v u * dist w u) 0 with h0 | h0
    · rw [h0, zero_mul, ← inner_eq_dot]
      rcases mul_eq_zero.1 h0 with h | h <;> simp [dist_eq_zero.1 h]
    · exact mul_div_cancel₀ _ h0
  have h1 := norm_sub_sq_real (v - u) (w - u)
  rw [show (v - u) - (w - u) = v - w by abel, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    ← hmul, dist_comm v u, dist_comm w u] at h1
  linarith

theorem ATN_DIV (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.arctan (x / y) = Real.pi / 2 - Real.arctan (y / x) := by
  rw [show x / y = (y / x)⁻¹ by field_simp, Real.arctan_inv_of_pos (div_pos hy hx)]

theorem REAL_DIV_NEG (x y : ℝ) : x / -y = -(x / y) := div_neg x

theorem ATN2_Y_NEG (x y : ℝ) (hy : y < 0) :
    atn2 x y = -(Real.pi / 2) - Real.arctan (x / y) := by
  rw [atn2]; split_ifs with h1 h2
  · have hinv := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hy (by linarith [abs_nonneg y]))
    rw [inv_div] at hinv; linarith
  · linarith
  · rfl

private theorem p21_hyperplane_null (c : V3) (hc : c ≠ 0) (d : ℝ) :
    volume {p : V3 | c ⬝ᵥ p = d} = 0 := by
  have hcc : (inner ℝ c c : ℝ) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  set p0 : V3 := (d / inner ℝ c c) • c
  have hp0 : inner ℝ c p0 = d := by
    simp only [p0, real_inner_smul_right, div_mul_cancel₀ d hcc]
  set H : AffineSubspace ℝ V3 := AffineSubspace.mk' p0 (Submodule.span ℝ {c})ᗮ
  have hcoe : (H : Set V3) = {p : V3 | c ⬝ᵥ p = d} := by
    ext p; simp only [H, SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_orthogonal,
      vsub_eq_sub, Set.mem_ofPred_eq, ← inner_eq_dot]
    constructor
    · intro hp; have := hp c (Submodule.subset_span rfl)
      rw [inner_sub_right, hp0] at this; linarith
    · intro hp u hu; obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [real_inner_smul_left, inner_sub_right, hp, hp0, sub_self, mul_zero]
  have hne : H ≠ ⊤ := fun h => by
    have : p0 + c ∈ (H : Set V3) := h ▸ trivial
    rw [hcoe, Set.mem_ofPred_eq, ← inner_eq_dot, inner_add_right, hp0] at this; exact hcc (by linarith)
  exact hcoe ▸ Measure.addHaar_affineSubspace volume H hne

theorem RCONE_PAIR (u v : V3) (t : ℝ) (huv : u ≠ v) (ht : 0 < t) (ht1 : t ≤ 1) :
    rconeGe u v t ∩ bisLe u v ⊆ rconeGe v u t := by
  have _ := huv
  rintro x ⟨hcone, hbis⟩
  have hcone' : dist x u * dist v u * t ≤ inner ℝ (x - u) (v - u) := by
    rwa [inner_eq_dot]
  have hbis' : ‖x - u‖ ≤ ‖x - v‖ := by simpa [bisLe, dist_eq_norm] using hbis
  rw [dist_eq_norm, dist_eq_norm] at hcone'
  set A := inner ℝ (x - u) (v - u)
  set B := inner ℝ (x - v) (u - v)
  set D := ‖v - u‖ ^ 2
  have hAB : A + B = D := by
    simp only [A, B, D, show u - v = -(v - u) by abel, inner_neg_right, ← sub_eq_add_neg,
      ← inner_sub_left, show (x - u) - (x - v) = v - u by abel, real_inner_self_eq_norm_sq]
  have hxv : ‖x - v‖ ^ 2 = ‖x - u‖ ^ 2 + D - 2 * A := by
    have := norm_sub_sq_real (x - u) (v - u)
    rw [show (x - u) - (v - u) = x - v by abel] at this; linarith
  have h2A : 2 * A ≤ D := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hbis' 2]
  have hA0 : 0 ≤ A := (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht.le).trans hcone'
  have hB0 : 0 ≤ B := by linarith
  have ht2D : t ^ 2 * D ≤ D := by
    have : t ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖v - u‖]
  have hL : ‖x - u‖ ^ 2 * (t ^ 2 * D) ≤ A ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht.le) hcone' 2
    nlinarith
  have hP : (D - 2 * A) * (t ^ 2 * D) ≤ B ^ 2 - A ^ 2 := by
    have : (D - 2 * A) * (t ^ 2 * D) ≤ (D - 2 * A) * D := mul_le_mul_of_nonneg_left ht2D (by linarith)
    nlinarith [hAB]
  have hsq : (‖x - v‖ * ‖u - v‖ * t) ^ 2 ≤ B ^ 2 := by
    rw [norm_sub_rev u v]
    have : (‖x - v‖ * ‖v - u‖ * t) ^ 2 = ‖x - v‖ ^ 2 * (t ^ 2 * D) := by simp only [D]; ring
    nlinarith [hxv, hL, hP]
  have hres := (sq_le_sq₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht.le) hB0).1 hsq
  change (x - v) ⬝ᵥ (u - v) ≥ dist x v * dist u v * t
  rw [dist_eq_norm, dist_eq_norm]
  exact (inner_eq_dot (x - v) (u - v)) ▸ hres

/-! ## `MCELL2` Split & Volume Split -/

theorem MCELL2_HL_LT_SQRT2 (V : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hn : ¬nullSet (mcell2 V ul)) :
    hl (truncateSimplex 1 ul) < Real.sqrt 2 := by
  have _ := hs; have _ := hp; have _ := hb
  by_contra hge
  exact hn (by simp only [mcell2, show ¬(hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧
    Real.sqrt 2 ≤ hl ul) from fun hc => hge hc.1, ↓reduceIte]; exact measure_empty)

private theorem p21_hd_eq {V : Set V3} {ul : List V3} (hb : barV V 3 ul) :
    hdV ul = elV ul 0 ∧ hdV ul.tail = elV ul 1 := by
  rcases ul with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact absurd hb.1 (by simp)
  · exact absurd hb.1 (by simp)
  · exact ⟨rfl, rfl⟩

theorem MCELL2_SPLIT (V X : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    X ∩ bisLe (elV ul 0) (elV ul 1) =
      rconeGe (elV ul 0) (elV ul 1) (hl (truncateSimplex 1 ul) / Real.sqrt 2) ∩
        affGe {elV ul 0, elV ul 1} {mxi V ul, omegaListN V ul 3} ∩
          bisLe (elV ul 0) (elV ul 1) := by
  have huv : elV ul 0 ≠ elV ul 1 := fun heq => hn (hX ▸ p21_mcell2_uv_null V ul heq)
  have hlt := MCELL2_HL_LT_SQRT2 V ul hs hp hb (hX ▸ hn)
  have hcond : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul :=
    ⟨hlt, by_contra fun hge => hn (by
      rw [hX]; simp only [mcell2, show ¬(hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl ul) from fun hc => hge hc.2, ↓reduceIte]; exact measure_empty)⟩
  have h1 : 0 < hl (truncateSimplex 1 ul) / Real.sqrt 2 :=
    div_pos (BARV_IMP_HL_1_POS_LT V ul hs hp hb) (Real.sqrt_pos.mpr two_pos)
  have h2 : hl (truncateSimplex 1 ul) / Real.sqrt 2 ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr two_pos)).mpr hlt.le
  have hcent := p21_hd_eq hb
  ext x; simp only [hX, mcell2, hcond, hcent.1, hcent.2, Set.mem_inter_iff]
  exact ⟨fun ⟨⟨⟨hc1, _⟩, hxw⟩, hxb⟩ => ⟨⟨hc1, hxw⟩, hxb⟩,
    fun ⟨⟨hc1, hxw⟩, hxb⟩ => ⟨⟨⟨hc1, RCONE_PAIR _ _ _ huv h1 h2 ⟨hc1, hxb⟩⟩, hxw⟩, hxb⟩⟩

theorem MCELL2_VOL_SPLIT (V X : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    volume.real X = volume.real (X ∩ bisLe (elV ul 0) (elV ul 1)) +
      volume.real (X ∩ bisLe (elV ul 1) (elV ul 0)) := by
  have huv : elV ul 0 ≠ elV ul 1 := fun heq => hn (hX ▸ p21_mcell2_uv_null V ul heq)
  have hc : (2:ℝ) • (elV ul 0 - elV ul 1) ≠ 0 :=
    smul_ne_zero two_ne_zero (sub_ne_zero.mpr huv)
  have hnullbis : volume (bis (elV ul 0) (elV ul 1)) = 0 :=
    BIS_HYPERPLANE _ _ ▸ p21_hyperplane_null _ hc _
  have hXlt : volume X < ⊤ := ((hX.trans (BumpP4.MCELL2 V ul)) ▸ BOUNDED_MCELL V ul 2 hs hp hb).measure_lt_top
  have hAne : volume (X ∩ bisLe (elV ul 0) (elV ul 1)) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt hXlt).ne
  have hBne : volume (X ∩ bisLe (elV ul 1) (elV ul 0)) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt hXlt).ne
  have hB : MeasurableSet (X ∩ bisLe (elV ul 1) (elV ul 0)) :=
    MCELL2_INTER_BIS_LE_MEASURABLE _ _ V X ul hp hs hb hX
  have hadd := measure_union_add_inter (μ := volume) (X ∩ bisLe (elV ul 0) (elV ul 1)) hB
  rw [show (X ∩ bisLe (elV ul 0) (elV ul 1)) ∪ (X ∩ bisLe (elV ul 1) (elV ul 0)) = X by
      rw [← Set.inter_union_distrib_left, BIS_LE_UNION, Set.inter_univ],
    show (X ∩ bisLe (elV ul 0) (elV ul 1)) ∩ (X ∩ bisLe (elV ul 1) (elV ul 0)) =
      X ∩ bis (elV ul 0) (elV ul 1) by
      rw [← BIS_LE_INTER]; ext x; simp; tauto,
    measure_mono_null Set.inter_subset_right hnullbis, add_zero] at hadd
  rw [Measure.real_def, Measure.real_def, Measure.real_def, hadd, ENNReal.toReal_add hAne hBne]

/-! ## Symmetric Differences & `FRUSTT_RCONE_GE` -/

theorem SDIFF_SUBSET (X Y Z : Set V3) : symmDiff (X ∩ Z) (Y ∩ Z) ⊆ symmDiff X Y :=
  fun _ hx => by simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hx ⊢; tauto

theorem SDIFF_TRANS (X Y Z : Set V3) : symmDiff X Z ⊆ symmDiff X Y ∪ symmDiff Y Z :=
  fun _ hx => by simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢; tauto

theorem NULL_SDIFF_TRANS (X Y Z : Set V3) (h1 : nullSet (symmDiff X Y))
    (h2 : nullSet (symmDiff Y Z)) : nullSet (symmDiff X Z) :=
  measure_mono_null (SDIFF_TRANS X Y Z) (measure_union_null h1 h2)

private theorem p21_cone_surf_null (w : V3) (hw : w ≠ 0) (a : ℝ) (ha : 0 < a) :
    volume {x : V3 | x ⬝ᵥ w = ‖x‖ * ‖w‖ * a} = 0 := by
  obtain ⟨e1, e2, e3, he, hax⟩ := exists_on3_eq_smul w hw
  have hw0 : (0:ℝ) < ‖w‖ := norm_pos_iff.2 hw
  have hNx : ∀ x : V3, ‖x‖ ^ 2 = (x ⬝ᵥ e3) ^ 2 + ‖zOf e1 e2 x‖ ^ 2 := fun x => by
    have hz : ‖zOf e1 e2 x‖ ^ 2 = (x ⬝ᵥ e1) ^ 2 + (x ⬝ᵥ e2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [zOf]; ring
    rw [hz, norm_sq_eq_dot, on3_expand he x]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, he.1, he.2.1, he.2.2.1,
      he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
      p21_dot_comm e2 e1, p21_dot_comm e3 e1, p21_dot_comm e3 e2]; ring
  set T : Set (ℝ × ℂ) := {p | p.1 * ‖w‖ = Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) * ‖w‖ * a}
  have hsub : {x : V3 | x ⬝ᵥ w = ‖x‖ * ‖w‖ * a} ⊆ (fun x => (x ⬝ᵥ e3, zOf e1 e2 x)) ⁻¹' T := by
    intro x hx
    simp only [T, Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    rw [← hNx x, Real.sqrt_sq (norm_nonneg x), ← hx]
    have hxw : (x ⬝ᵥ w : ℝ) = ‖w‖ * (x ⬝ᵥ e3) := by
      rw [← inner_eq_dot, ← inner_eq_dot]; nth_rw 1 [hax]; rw [real_inner_smul_right]
    linarith
  have hmeas : MeasurableSet T :=
    (isClosed_eq (continuous_fst.mul continuous_const)
      (((Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2))).mul
        continuous_const).mul continuous_const)).measurableSet
  have hv2 : (volume.prod volume) T = 0 := by
    refine Measure.measure_prod_null_of_ae_null hmeas (Filter.Eventually.of_forall fun t => ?_)
    refine measure_mono_null (fun ζ hζ => ?_)
      (Measure.addHaar_sphere volume (0:ℂ) (t * Real.sqrt (1 - a ^ 2) / a))
    rw [Metric.mem_sphere, dist_zero_right]
    simp only [T, Set.mem_preimage, Set.mem_ofPred_eq] at hζ
    have hts : t = a * Real.sqrt (t ^ 2 + ‖ζ‖ ^ 2) := mul_right_cancel₀ hw0.ne' (by linarith)
    have htnn : 0 ≤ t := hts ▸ mul_nonneg ha.le (Real.sqrt_nonneg _)
    have hs2 : Real.sqrt (t ^ 2 + ‖ζ‖ ^ 2) ^ 2 = t ^ 2 + ‖ζ‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hzsq : a ^ 2 * ‖ζ‖ ^ 2 = t ^ 2 * (1 - a ^ 2) := by
      have : t ^ 2 = a ^ 2 * Real.sqrt (t ^ 2 + ‖ζ‖ ^ 2) ^ 2 := by nth_rw 1 [hts]; ring
      nlinarith
    rcases lt_or_ge a 1 with ha1 | ha1
    · have h4 : ‖ζ‖ ^ 2 = (t * Real.sqrt (1 - a ^ 2) / a) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by nlinarith), eq_div_iff (by positivity)]
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (mul_nonneg htnn (Real.sqrt_nonneg _)) ha.le)).1 h4
    · have hz0 : ‖ζ‖ = 0 := by
        have h1a : 1 ≤ a ^ 2 := by nlinarith
        have h0 : a ^ 2 * ‖ζ‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg t]) (by positivity)
        exact sq_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left (by positivity))
      rw [hz0, Real.sqrt_eq_zero_of_nonpos (by nlinarith)]; ring
  have hle := (measure_mono hsub).trans_eq
    ((measurePreserving_proj e1 e2 e3 he).measure_preimage hmeas.nullMeasurableSet)
  exact le_antisymm (hle.trans hv2.le) zero_le

theorem FRUSTT_RCONE_GE (u v : V3) (h a : ℝ) (ha : 0 < a) (huv : u ≠ v) :
    nullSet (symmDiff (frustt u v h a)
      (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖})) := by
  have hB : volume {x : V3 | (x - u) ⬝ᵥ (v - u) = dist x u * dist v u * a} = 0 := by
    have hT := p21_cone_surf_null (v - u) (sub_ne_zero.2 huv.symm) a ha
    have hsub : {x : V3 | (x - u) ⬝ᵥ (v - u) = dist x u * dist v u * a} ⊆
        (u + ·) '' {y : V3 | y ⬝ᵥ (v - u) = ‖y‖ * ‖v - u‖ * a} :=
      fun x hx => ⟨x - u, by simpa [dist_eq_norm] using hx, add_sub_cancel u x⟩
    exact measure_mono_null hsub (by rw [volume_image_add_left]; exact hT)
  refine measure_mono_null (fun x hx => ?_) hB
  rcases Set.mem_symmDiff.1 hx with ⟨⟨⟨_, hf2⟩, hgt⟩, hxB⟩ | ⟨⟨hge, hH⟩, hxB⟩
  · exact (hxB ⟨show (x - u) ⬝ᵥ (v - u) ≥ dist x u * dist v u * a from hgt.le, hf2⟩).elim
  · exact le_antisymm (not_lt.1 fun hgt => hxB ⟨⟨(mul_nonneg (mul_nonneg dist_nonneg dist_nonneg)
      ha.le).trans hgt.le, hH⟩, hgt⟩) hge

/-! ## Plane Nullity, Coplanarity, and `MCELL2` Dihedral Angle -/

private theorem p21_affSpan3_null (a b c : V3) :
    volume ((affineSpan ℝ ({a, b, c} : Set V3) : Set V3)) = 0 := by
  refine Measure.addHaar_affineSubspace volume _ fun htop => ?_
  have hvs : vectorSpan ℝ ({a, b, c} : Set V3) ≤ Submodule.span ℝ ({b - a, c - a} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ ({a, b, c} : Set V3) by simp), Submodule.span_le]
    rintro _ ⟨q, rfl | rfl | rfl, rfl⟩
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have hcard : Module.finrank ℝ (Submodule.span ℝ ({b - a, c - a} : Set V3)) ≤ 2 := by
    have h := finrank_span_finset_le_card (R := ℝ) ({b - a, c - a} : Finset V3)
    unfold Set.finrank at h; rw [Finset.coe_pair] at h
    exact h.trans (Finset.card_le_two)
  have hle : Module.finrank ℝ (affineSpan ℝ ({a, b, c} : Set V3)).direction ≤ 2 := by
    rw [direction_affineSpan]; exact (Submodule.finrank_mono hvs).trans hcard
  rw [htop, AffineSubspace.direction_top, finrank_top] at hle
  have h3 : Module.finrank ℝ V3 = 3 := by simp [V3]
  omega

private theorem p21_affineCombo_mem_of_mem {S : AffineSubspace ℝ V3} {F : Finset V3}
    {f : V3 → ℝ} {b : V3} (hS : ∀ z ∈ F, (z : V3) ∈ (S : Set V3)) (hb : b ∈ S)
    (hsum : ∑ z ∈ F, f z = 1) {x : V3} (hx : x = ∑ z ∈ F, f z • z) : x ∈ (S : Set V3) := by
  have hdir : ∑ z ∈ F, f z • (z - b) ∈ S.direction :=
    Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction (hS z hz) hb)
  have hx' : x = ∑ z ∈ F, f z • (z - b) + b := by
    calc x = ∑ z ∈ F, f z • z := hx
      _ = ∑ z ∈ F, (f z • (z - b) + f z • b) :=
          Finset.sum_congr rfl fun z _ => by rw [← smul_add, sub_add_cancel]
      _ = ∑ z ∈ F, f z • (z - b) + ∑ z ∈ F, f z • b := Finset.sum_add_distrib
      _ = ∑ z ∈ F, f z • (z - b) + b := by rw [← Finset.sum_smul, hsum, one_smul]
  rw [hx']; exact AffineSubspace.vadd_mem_of_mem_direction hdir hb

private theorem p21_affGe_null (u v w : V3) :
    volume (affGe ({u, v} : Set V3) ({w} : Set V3)) = 0 := by
  refine measure_mono_null (fun x ⟨f, hfin, hx, _, hsum⟩ => ?_) (p21_affSpan3_null u v w)
  exact p21_affineCombo_mem_of_mem (S := affineSpan ℝ {u, v, w}) (b := w)
    (fun z hz => by
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      exact subset_affineSpan ℝ _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
    (subset_affineSpan ℝ _ (by simp)) hsum hx

private theorem p21_coplanar_affGe_null {a b c d : V3} (hcp : Coplanar ({a, b, c, d} : Set V3)) :
    volume (affGe ({a, b} : Set V3) ({c, d} : Set V3)) = 0 := by
  obtain ⟨p, q, r, hsub⟩ := hcp
  refine measure_mono_null (fun x ⟨f, hfin, hx, _, hsum⟩ => ?_) (p21_affSpan3_null p q r)
  exact p21_affineCombo_mem_of_mem (S := affineSpan ℝ {p, q, r}) (b := r)
    (fun z hz => by
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      exact hsub (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
    (subset_affineSpan ℝ _ (by simp)) hsum hx

theorem p21_collinear3_coplanar4 (a b c d : V3) (h : Collinear3 a b c) :
    Coplanar ({a, b, c, d} : Set V3) := by
  by_cases hab : a = b
  · subst hab
    exact ⟨a, c, d, fun z hz => by rcases hz with rfl | rfl | rfl | rfl <;> exact subset_affineSpan ℝ _ (by simp)⟩
  · refine ⟨a, b, d, fun z hz => ?_⟩
    rcases hz with rfl | rfl | rfl | rfl
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
    · exact affineSpan_mono ℝ (fun _ hx => by simp at hx ⊢; tauto)
        (Collinear.mem_affineSpan_of_mem_of_ne h (by simp) (by simp) (by simp) hab)
    · exact subset_affineSpan ℝ _ (by simp)

theorem p21_collinear3_coplanar4_last (a b c d : V3) (h : Collinear3 a b d) :
    Coplanar ({a, b, c, d} : Set V3) := by
  rw [show ({a, b, c, d} : Set V3) = {a, b, d, c} by ext; simp; tauto]
  exact p21_collinear3_coplanar4 a b d c h

private theorem p21_dihV_eq_pi_span {w0 w1 w2 w3 : V3} (hvc : w1 - w0 ≠ 0)
    (hpi : dihV w0 w1 w2 w3 = Real.pi) :
    ∃ s t : ℝ, (w2 - w0 : V3) = s • (w3 - w0) + t • (w1 - w0) := by
  set A := (w1 - w0).ofLp ⬝ᵥ (w1 - w0).ofLp
  have hAne : A ≠ 0 := by
    have h1 : A = inner ℝ (w1 - w0) (w1 - w0) := (inner_eq_dot _ _).symm
    rw [h1, real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hvc)
  set vap := A • (w2 - w0) - ((w2 - w0).ofLp ⬝ᵥ (w1 - w0).ofLp) • (w1 - w0)
  set vbp := A • (w3 - w0) - ((w3 - w0).ofLp ⬝ᵥ (w1 - w0).ofLp) • (w1 - w0)
  have hpi' : Real.arccos ((vap ⬝ᵥ vbp) / (‖vap‖ * ‖vbp‖)) = Real.arccos (-1) := by
    rw [Real.arccos_neg_one, ← hpi]; unfold dihV arcV
    simp only [sub_zero, dist_zero_right, WithLp.ofLp_zero]; rfl
  have hRabs : |(vap ⬝ᵥ vbp : ℝ) / (‖vap‖ * ‖vbp‖)| ≤ 1 := by
    rcases eq_or_ne (‖vap‖ * ‖vbp‖) 0 with h0 | h0
    · simp [h0]
    · have hpos : 0 < ‖vap‖ * ‖vbp‖ := lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h0.symm
      rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← inner_eq_dot]
      exact abs_real_inner_le_norm vap vbp
  have hrat : (vap ⬝ᵥ vbp : ℝ) / (‖vap‖ * ‖vbp‖) = -1 :=
    (Real.arccos_inj (abs_le.1 hRabs).1 (abs_le.1 hRabs).2 (by norm_num) (by norm_num)).1 hpi'
  have hden : ‖vap‖ * ‖vbp‖ ≠ 0 := fun h0 => by simp [h0] at hrat
  have hbpne : ‖vbp‖ ≠ 0 := right_ne_zero_of_mul hden
  have hdot : inner ℝ vap vbp = -‖vap‖ * ‖vbp‖ := by
    rw [inner_eq_dot, ← mul_div_cancel₀ (vap ⬝ᵥ vbp) hden, hrat]; ring
  have hzero : vap + (‖vap‖ / ‖vbp‖) • vbp = 0 := by
    refine norm_eq_zero.1 (sq_eq_zero_iff.1 ?_)
    rw [norm_add_sq_real, real_inner_smul_right, hdot, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖vap‖ / ‖vbp‖)]
    field_simp [hbpne]; ring
  refine ⟨-(‖vap‖ / ‖vbp‖),
    (((w2 - w0).ofLp ⬝ᵥ (w1 - w0).ofLp) + (‖vap‖ / ‖vbp‖) * ((w3 - w0).ofLp ⬝ᵥ (w1 - w0).ofLp)) / A, ?_⟩
  refine smul_right_injective V3 hAne ?_
  dsimp only
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hAne]
  simp only [vap, vbp] at hzero
  linear_combination (norm := module) hzero

theorem FRUSTT_WEDGE_RCONE_GE (u v w1 w2 : V3) (h a : ℝ) (ha : 0 < a) (huv : u ≠ v)
    (ha1 : a ≤ 1) (hnn : 0 ≤ h) (hc1 : ¬Collinear3 u v w1) (hc2 : ¬Collinear3 u v w2) :
    nullSet (symmDiff (frustt u v h a ∩ wedge u v w1 w2)
      (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖} ∩
        wedgeGe u v w1 w2)) := by
  have _ := ha1; have _ := hnn
  refine measure_mono_null (fun x hx => ?_)
    (measure_union_null (measure_union_null (FRUSTT_RCONE_GE u v h a ha huv) (p21_affGe_null u v w1))
      (p21_affGe_null u v w2))
  rcases Set.mem_symmDiff.1 hx with ⟨⟨hxA, hxW⟩, hxN⟩ | ⟨⟨⟨hxB, hxH⟩, hxWg⟩, hxN⟩
  · by_cases h2 : x ∈ rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖}
    · exact (hxN ⟨h2, WEDGE_SUBSET_WEDGE_GE u v w1 w2 hxW⟩).elim
    · exact Or.inl (Or.inl (Set.mem_symmDiff.2 (Or.inl ⟨hxA, h2⟩)))
  · by_cases hxA : x ∈ frustt u v h a
    · rcases WEDGE_WEDGE_GE u v w1 w2 hc1 hc2 hxWg with (hy | hy) | hy
      · exact (hxN ⟨hxA, hy⟩).elim
      · exact Or.inl (Or.inr hy)
      · exact Or.inr hy
    · exact Or.inl (Or.inl (Set.mem_symmDiff.2 (Or.inr ⟨⟨hxB, hxH⟩, hxA⟩)))

theorem MCELL2_SUBSET_AFF_GE_p21 (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) :
    mcell2 V ul ⊆ affGe {elV ul 0, elV ul 1} ({mxi V ul, omegaListN V ul 3} : Set V3) := by
  have _ := hp; have _ := hs
  intro x hx; rw [mcell2] at hx
  split_ifs at hx with hcond
  · exact (p21_hd_eq hb).1 ▸ (p21_hd_eq hb).2 ▸ hx.2
  · exact hx.elim

theorem NOT_COPLANAR_EXTREME_MCELL2 (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hn : ¬nullSet (mcell2 V ul)) :
    ¬Coplanar ({elV ul 0, elV ul 1, mxi V ul, omegaListN V ul 3} : Set V3) := fun hcp =>
  hn (measure_mono_null (MCELL2_SUBSET_AFF_GE_p21 V ul hp hs hb) (p21_coplanar_affGe_null hcp))

theorem MCELL2_DIHV_LT_PI (V X : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) < Real.pi := by
  by_contra hge
  have hncp := NOT_COPLANAR_EXTREME_MCELL2 V ul hp hs hb (hX ▸ hn)
  have he1 : elV ul 1 - elV ul 0 ≠ 0 := fun h0 =>
    hncp (p21_collinear3_coplanar4 _ _ _ _ (collinear3_of_eq (sub_eq_zero.1 h0)))
  obtain ⟨s, t, hspan⟩ := p21_dihV_eq_pi_span he1 (le_antisymm (Real.arccos_le_pi _) (not_lt.1 hge))
  refine hncp ⟨elV ul 0, elV ul 1, omegaListN V ul 3, fun z hz => ?_⟩
  rcases hz with rfl | rfl | rfl | rfl
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)
  · exact p21_mem_affineSpan_of_sum (c0 := 1 - s - t) (c1 := t) (c2 := s)
      (by ring) (by linear_combination (norm := module) hspan)
  · exact subset_affineSpan ℝ _ (by simp)

theorem MCELL2_DIHV_AZIM (V X : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    ∃ w1 w2 : V3, {w1, w2} = ({mxi V ul, omegaListN V ul 3} : Set V3) ∧
      dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) =
        azim (elV ul 0) (elV ul 1) w1 w2 := by
  have hncp := NOT_COPLANAR_EXTREME_MCELL2 V ul hp hs hb (hX ▸ hn)
  have h1 : ¬Collinear3 (elV ul 0) (elV ul 1) (mxi V ul) := fun hc =>
    hncp (p21_collinear3_coplanar4 _ _ _ _ hc)
  have h2 : ¬Collinear3 (elV ul 0) (elV ul 1) (omegaListN V ul 3) := fun hc =>
    hncp (p21_collinear3_coplanar4_last _ _ _ _ hc)
  by_cases hlt : azim (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) < Real.pi
  · exact ⟨mxi V ul, omegaListN V ul 3, rfl, (azim_dihv_same h1 h2 hlt).symm⟩
  · have hge := not_lt.1 hlt
    have hne0 : azim (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) ≠ 0 := by
      linarith [Real.pi_pos]
    refine ⟨omegaListN V ul 3, mxi V ul, Set.pair_comm _ _, ?_⟩
    simp only [azim_compl h1 h2, hne0, ↓reduceIte]
    linarith [azim_dihv_compl h1 h2 hge]

/-! ## Coordinate-free Bisector Norm Characterizations -/

theorem BIS_LE_NORM (u v : V3) :
    bisLe u v = {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ ‖v - u‖ ^ 2 / 2} := by
  ext y; change dist y u ≤ dist y v ↔ (y - u) ⬝ᵥ (v - u) ≤ ‖v - u‖ ^ 2 / 2
  have hd : ((y - u) ⬝ᵥ (v - u) : ℝ) = inner ℝ (y - u) (v - u) := (inner_eq_dot _ _).symm
  rw [hd, dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h := norm_sub_sq_real (y - u) (v - u)
  rw [show (y - u) - (v - u) = y - v by abel] at h
  constructor <;> intro h1 <;> linarith

theorem BIS_LT_NORM (u v x : V3) :
    dist x u < dist x v ↔ (x - u) ⬝ᵥ (v - u) < ‖v - u‖ ^ 2 / 2 := by
  have hd : ((x - u) ⬝ᵥ (v - u) : ℝ) = inner ℝ (x - u) (v - u) := (inner_eq_dot _ _).symm
  rw [hd, dist_eq_norm, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h := norm_sub_sq_real (x - u) (v - u)
  rw [show (x - u) - (v - u) = x - v by abel] at h
  constructor <;> intro h1 <;> linarith

theorem SDIFF_SYM (X Y : Set V3) : symmDiff X Y = symmDiff Y X := symmDiff_comm X Y

end Kepler.Text
