module

public import Kepler.Text.Defs

@[expose] public section

/-!
# Annulus `scriptL` Maximizers and `ECTC` Surroundedness (`FNJLBXS` Preliminaries)

Provides the geometric and compactness preliminaries for `fcdjdot`:
1. `localAnnulusInequalityScriptL`: `localAnnulusInequality V ↔ scriptL V ≤ 12`.
2. `scriptLAttainsMaxInBallAnnulus`: attainment of the global maximum of `scriptL` in `ballAnnulus`.
3. `notSurroundedImpOnOneSideOfPlane`: separating half-space for any non-surrounded node.
4. `isolatedNodeNormECTC` / `notSurroundedNodeNormECTC`: isolated/non-surrounded `ECTC` nodes
   in a `scriptL`-maximizer satisfy `‖v‖ = 2`.
-/

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

namespace Kepler.Assembly

/-! ## 1. Equivalence Between `localAnnulusInequality` and `scriptL V ≤ 12` -/

theorem localAnnulusInequalityScriptL (V : Set V3) :
    localAnnulusInequality V ↔ scriptL V ≤ 12 := by
  have hhl : ∀ v : V3, hl [0, v] = ‖v‖ / 2 := fun v => by
    change radV (([0, v] : List V3).toFinset : Set V3) = ‖v‖ / 2
    rw [show (([0, v] : List V3).toFinset : Set V3) = ({0, v} : Set V3) by ext x; simp,
      RADV2 0 v, dist_zero_left]; ring
  by_cases hV : V.Finite
  · simp only [localAnnulusInequality, setSum, scriptL, hV, ↓reduceDIte, hhl]
  · simp only [localAnnulusInequality, setSum, scriptL, hV, ↓reduceDIte]

theorem packingFiniteOfBallAnnulus {V : Set V3} (hV : Packing V)
    (hsub : V ⊆ ballAnnulus) : V.Finite := by
  have hVb : V ⊆ Metric.ball 0 3 := fun v hv => by
    rw [Metric.mem_ball, dist_zero_right]
    have hmem : ‖v‖ ≤ 2 * h0 := (ContraFan.inBallAnnulus (hsub hv)).2
    have hh0 : (2 : ℝ) * h0 < 3 := by norm_num [h0]
    linarith
  exact (Set.inter_eq_left.mpr hVb) ▸ hV.finite_inter_ball 3

theorem bijScriptL {V W : Set V3} (hV : V.Finite) (f : V3 → V3)
    (hbij : Set.BijOn f V W) (hnorm : ∀ u ∈ V, ‖u‖ = ‖f u‖) :
    scriptL V = scriptL W := by
  have hW : W.Finite := hbij.image_eq ▸ hV.image f
  simp only [scriptL, hV, hW, ↓reduceDIte]
  have himgEq : hW.toFinset = hV.toFinset.image f := by
    ext x; simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    exact ⟨fun hx => hbij.2.2 hx, fun ⟨v, hv, hfx⟩ => hfx ▸ hbij.1 hv⟩
  rw [himgEq, Finset.sum_image fun x hx y hy hxy =>
    hbij.2.1 (hV.mem_toFinset.mp hx) (hV.mem_toFinset.mp hy) hxy]
  exact Finset.sum_congr rfl fun v hv => by rw [hnorm v (hV.mem_toFinset.mp hv)]

/-! ## 2. Compactness and Attainment of Maximum `scriptL` in `ballAnnulus` -/

private noncomputable def configScriptL (k : ℕ) (f : Fin k → V3) : ℝ :=
  ∑ i, lmfun (‖f i‖ / 2)

private theorem configScriptLContinuous (k : ℕ) : Continuous (configScriptL k) := by
  have hlm : Continuous lmfun := by
    have hfun : lmfun = fun h : ℝ => max ((h0 - h) / (h0 - 1)) 0 := funext fun h => by
      unfold lmfun; split_ifs with hh
      · exact (max_eq_left (div_nonneg (sub_nonneg.mpr hh) (by norm_num [h0]))).symm
      · exact (max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp hh).le)
          (by norm_num [h0]))).symm
    rw [hfun]
    exact ((continuous_const.sub continuous_id).div_const (h0 - 1)).max continuous_const
  exact continuous_finsetSum _ fun i _ =>
    hlm.comp ((continuous_norm.comp (continuous_apply i)).div_const 2)

def packingConfig (k : ℕ) : Set (Fin k → V3) :=
  {f | (∀ i, f i ∈ ballAnnulus) ∧ ∀ i j, i ≠ j → 2 ≤ dist (f i) (f j)}

theorem packingConfigCompact (k : ℕ) : IsCompact (packingConfig k) := by
  have hAnnClosed : IsClosed ballAnnulus := Metric.isClosed_closedBall.sdiff Metric.isOpen_ball
  have h1 : IsClosed {f : Fin k → V3 | ∀ i, f i ∈ ballAnnulus} := by
    rw [show {f : Fin k → V3 | ∀ i, f i ∈ ballAnnulus} = ⋂ i, (fun f => f i) ⁻¹' ballAnnulus by
      ext f; simp]
    exact isClosed_iInter fun i => hAnnClosed.preimage (continuous_apply i)
  have h2 : IsClosed {f : Fin k → V3 | ∀ i j, i ≠ j → 2 ≤ dist (f i) (f j)} := by
    rw [show {f : Fin k → V3 | ∀ i j, i ≠ j → 2 ≤ dist (f i) (f j)} =
      ⋂ p : Fin k × Fin k, ⋂ _ : p.1 ≠ p.2, (fun f => dist (f p.1) (f p.2)) ⁻¹' Set.Ici 2 by
        ext f; simp]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_Ici.preimage ((continuous_apply p.1).dist (continuous_apply p.2))
  exact (isCompact_univ_pi fun _ : Fin k => isCompact_closedBall (0 : V3) (2 * h0)).of_isClosed_subset
    (h1.inter h2) fun f hf i _ => (hf.1 i).1

theorem packingConfigEnumerate {V : Set V3} (hV : Packing V) (hsub : V ⊆ ballAnnulus)
    {k : ℕ} (hk : V.ncard = k) :
    ∃ f : Fin k → V3, Set.range f = V ∧ Function.Injective f ∧ f ∈ packingConfig k := by
  have hfin : V.Finite := packingFiniteOfBallAnnulus hV hsub
  rw [Set.ncard_eq_toFinset_card V hfin] at hk
  have he : ↥hfin.toFinset ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hk)
  refine ⟨fun i => (he.symm i : V3), ?_, fun i j hij => he.symm.injective (Subtype.ext hij),
    fun i => hsub (hfin.mem_toFinset.mp (he.symm i).2), fun i j hij =>
      hV.dist_ge_two (hfin.mem_toFinset.mp (he.symm i).2) (hfin.mem_toFinset.mp (he.symm j).2)
        fun hc => hij (he.symm.injective (Subtype.ext hc))⟩
  ext x; simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ hfin.mem_toFinset.mp (he.symm i).2,
    fun hx => ⟨he ⟨x, hfin.mem_toFinset.mpr hx⟩, by simp⟩⟩

private theorem packingCardLe64 {V : Set V3} (hV : Packing V) (hsub : V ⊆ ballAnnulus) :
    V.ncard ≤ 64 := by
  have hfin : V.Finite := packingFiniteOfBallAnnulus hV hsub
  set T : Finset V3 := hfin.toFinset
  have hmem : ∀ v ∈ T, v ∈ V := fun v hv => hfin.mem_toFinset.mp hv
  have hdisj : (T : Set V3).PairwiseDisjoint (fun v => Metric.ball v 1) := by
    intro u hu v hv hne
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne'
    obtain ⟨w, hwu, hwv⟩ := Set.ne_empty_iff_nonempty.mp hne'
    have hdist := hV.dist_ge_two (hmem u hu) (hmem v hv) hne
    rw [Metric.mem_ball] at hwu hwv
    linarith [dist_triangle u w v, dist_comm u w]
  have hvolBall : ∀ (c : V3) (r : ℝ), 0 ≤ r →
      MeasureTheory.volume.real (Metric.ball c r) = r ^ 3 * (Real.pi * 4 / 3) := fun c r hr => by
    rw [MeasureTheory.Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  have hballFin : ∀ (c : V3) (r : ℝ), MeasureTheory.volume (Metric.ball c r) ≠ ⊤ := fun c r => by
    rw [EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hcount : MeasureTheory.volume.real (⋃ v ∈ T, Metric.ball v 1) =
      (T.card : ℝ) * (Real.pi * 4 / 3) := by
    rw [MeasureTheory.Measure.real_def,
      MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball),
      ENNReal.toReal_sum (fun v _ => hballFin v 1)]
    simp only [← MeasureTheory.Measure.real_def, hvolBall _ 1 zero_le_one, one_pow, one_mul,
      Finset.sum_const, nsmul_eq_mul]
  have hsub4 : (⋃ v ∈ T, Metric.ball v 1) ⊆ Metric.ball (0 : V3) 4 := by
    intro w hw; simp only [mem_iUnion, exists_prop, Metric.mem_ball] at hw ⊢
    obtain ⟨v, hvT, hwv⟩ := hw
    have hv3 : dist v 0 < 3 := by
      rw [dist_zero_right]; have := (ContraFan.inBallAnnulus (hsub (hmem v hvT))).2
      have : (2 : ℝ) * h0 < 3 := by norm_num [h0]
      linarith
    linarith [dist_triangle w v 0]
  have hmono : MeasureTheory.volume.real (⋃ v ∈ T, Metric.ball v 1) ≤
      MeasureTheory.volume.real (Metric.ball (0 : V3) 4) :=
    MeasureTheory.measureReal_mono hsub4 (hballFin 0 4)
  rw [hcount, hvolBall 0 4 (by norm_num)] at hmono
  have hcard : (T.card : ℝ) ≤ 64 := by nlinarith [Real.pi_pos]
  rw [Set.ncard_eq_toFinset_card V hfin]; exact_mod_cast hcard

private theorem scriptLMaxOfCard (k : ℕ) :
    ∃ W : Set V3, Packing W ∧ W ⊆ ballAnnulus ∧
      ∀ V : Set V3, Packing V → V ⊆ ballAnnulus → V.ncard = k → scriptL V ≤ scriptL W := by
  by_cases hne : (packingConfig k).Nonempty
  · obtain ⟨z, ⟨hzann, hzdist⟩, hzmax⟩ :=
      (packingConfigCompact k).exists_isMaxOn hne (configScriptLContinuous k).continuousOn
    have hzinj : Function.Injective z := fun i j hij => by
      by_contra hne'; have := hzdist i j hne'; rw [hij, dist_self] at this; norm_num at this
    have hscriptRange : ∀ (f : Fin k → V3), Function.Injective f →
        scriptL (Set.range f) = configScriptL k f := fun f hf => by
      have hfin := Set.finite_range f
      simp only [scriptL, hfin, ↓reduceDIte, configScriptL]
      rw [show hfin.toFinset = Finset.univ.image f by ext x; simp,
        Finset.sum_image fun _ _ _ _ h => hf h]
    refine ⟨Set.range z, fun u ⟨i, hi⟩ v ⟨j, hj⟩ hd => ?_, fun _ ⟨i, hi⟩ => hi ▸ hzann i,
      fun V hpack hsub hk => ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · exact hi.symm.trans hj
      · exact absurd (hi ▸ hj ▸ hd) (not_lt.2 (hzdist i j hij))
    · obtain ⟨f, hfr, hfinj, hfcfg⟩ := packingConfigEnumerate hpack hsub hk
      rw [← hfr, hscriptRange f hfinj, hscriptRange z hzinj]
      exact isMaxOn_iff.mp hzmax f hfcfg
  · exact ⟨∅, fun _ hu => hu.elim, Set.empty_subset _, fun V hpack hsub hk =>
      let ⟨f, _, _, hfcfg⟩ := packingConfigEnumerate hpack hsub hk; (hne ⟨f, hfcfg⟩).elim⟩

theorem scriptLAttainsMaxInBallAnnulus :
    ∃ W : Set V3, Packing W ∧ W ⊆ ballAnnulus ∧
      ∀ V : Set V3, Packing V → V ⊆ ballAnnulus → scriptL V ≤ scriptL W := by
  choose Wf hWp hWs hWd using scriptLMaxOfCard
  obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image (Finset.range 65) (fun j => scriptL (Wf j))
    ⟨0, by simp⟩
  exact ⟨Wf k, hWp k, hWs k, fun V hpack hsub =>
    (hWd V.ncard V hpack hsub rfl).trans (hkmax V.ncard (Finset.mem_range.mpr (by
      have := packingCardLe64 hpack hsub; omega)))⟩

/-! ## 3. Sphere Perturbation Lemma (`perturbation_lemma`) -/

theorem perturbationLemma (d : ℝ) (hd : 0 < d) {n : Kepler.Geom.V3} (hn : n ≠ 0)
    {v : Kepler.Geom.V3} (hvn : inner ℝ v n = 0) (S : Set Kepler.Geom.V3)
    (hS : ∀ w ∈ S, inner ℝ w n ≤ 0 ∧ 0 < inner ℝ w v) :
    ∃ v2 : Kepler.Geom.V3, ‖v2‖ = ‖v‖ ∧ (∀ w ∈ S, dist v w < dist v2 w) ∧ dist v v2 < d := by
  by_cases hS0 : S = ∅
  · exact ⟨v, rfl, fun _ hw => (hS0 ▸ hw).elim, by rwa [dist_self]⟩
  have hv0 : v ≠ 0 := by
    rintro rfl; obtain ⟨w, hwS⟩ := Set.ne_empty_iff_nonempty.mp hS0
    have := (hS w hwS).2; rw [inner_zero_right] at this; exact lt_irrefl 0 this
  have hvv : 0 < inner ℝ v v := by rw [real_inner_self_eq_norm_sq]; exact sq_pos_iff.2 (norm_ne_zero_iff.2 hv0)
  have hnn : 0 < inner ℝ n n := by rw [real_inner_self_eq_norm_sq]; exact sq_pos_iff.2 (norm_ne_zero_iff.2 hn)
  have hvn' : inner ℝ n v = 0 := by rwa [real_inner_comm]
  set a : ℝ := max 0 (1 - d ^ 2 / (4 * inner ℝ v v))
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha1 : a < 1 := max_lt one_pos (sub_lt_self 1 (by positivity))
  set b : ℝ := Real.sqrt (inner ℝ v v * (1 - a * a) / inner ℝ n n)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hbdef : b * b * inner ℝ n n = (1 - a * a) * inner ℝ v v := by
    rw [show b * b = inner ℝ v v * (1 - a * a) / inner ℝ n n from
      Real.mul_self_sqrt (div_nonneg (mul_nonneg hvv.le (by nlinarith)) hnn.le)]
    field_simp [hnn.ne']
  have hnorm_v2 : inner ℝ (a • v + b • n) (a • v + b • n) = inner ℝ v v := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hvn, hvn']; linarith [hbdef]
  refine ⟨a • v + b • n, ?_, ?_, ?_⟩
  · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hnorm_v2])
  · intro w hw
    obtain ⟨hwn, hwv⟩ := hS w hw
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev, norm_sub_rev (a • v + b • n) w]
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, ← real_inner_self_eq_norm_sq (a • v + b • n), hnorm_v2,
      real_inner_self_eq_norm_sq]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hb0 hwn]
  · rw [dist_eq_norm]
    refine (sq_lt_sq₀ (norm_nonneg _) hd.le).mp ?_
    have hdd : ‖v - (a • v + b • n)‖ ^ 2 = 2 * ((1 - a) * inner ℝ v v) := by
      rw [norm_sub_sq_real, inner_add_right, real_inner_smul_right, real_inner_smul_right, hvn,
        ← real_inner_self_eq_norm_sq (a • v + b • n), hnorm_v2, real_inner_self_eq_norm_sq]; ring
    have hsub : 1 - a ≤ d ^ 2 / (4 * inner ℝ v v) := by linarith [le_max_right (0 : ℝ) (1 - d ^ 2 / (4 * inner ℝ v v))]
    have hmul : (1 - a) * inner ℝ v v ≤ d ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right hsub hvv.le
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hvv.ne'] at this
    rw [hdd]; nlinarith [pow_pos hd 2]

/-! ## 4. Non-Surrounded Node Separating Plane (`notSurroundedImpOnOneSideOfPlane`) -/

private theorem fnCrossNeZero {v w : V3} (h : ¬ Collinear3 0 v w) :
    (WithLp.toLp 2 (crossProduct (v : Fin 3 → ℝ) (w : Fin 3 → ℝ)) : V3) ≠ 0 := by
  have hv0 : v ≠ 0 := fun he => h (he ▸ collinear3_of_eq rfl)
  have hw0 : w ≠ 0 := fun he => h (by
    rw [he]; show Collinear ℝ ({0, v, 0} : Set V3)
    rw [show ({0, v, 0} : Set V3) = {0, v} by ext z; simp; tauto]; exact collinear_pair ℝ 0 v)
  have hindep : LinearIndependent ℝ ![(v : Fin 3 → ℝ), (w : Fin 3 → ℝ)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hv3 : s • v + t • w = 0 := by
      rw [← WithLp.toLp_ofLp 2 (s • v + t • w), ← WithLp.toLp_ofLp 2 (0 : V3)]
      exact congrArg (WithLp.toLp 2) (by simpa using hst)
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [zero_smul, add_zero, smul_eq_zero] at hv3; exact ⟨hv3.resolve_right hv0, rfl⟩
    · exfalso
      have hcol : w - 0 = (-(s / t)) • (v - 0) := by
        rw [sub_zero, sub_zero]
        refine smul_right_injective V3 ht0 ?_
        dsimp only; rw [smul_smul, mul_neg, mul_div_cancel₀ _ ht0, neg_smul]
        exact eq_neg_of_add_eq_zero_right hv3
      exact h ((collinear3_iff_smul hv0).mpr ⟨-(s / t), hcol⟩)
  intro hzero
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr hindep) (by
    have := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hzero; simpa using this)

private theorem sinAzimCrossSign (u v w : V3) (hu : u ≠ 0) (hnc : ¬ Collinear3 0 u v)
    (hge : Real.pi ≤ azim 0 u v w) :
    (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ) ≤ 0 := by
  by_cases hcolw : Collinear3 0 u w
  · obtain ⟨k, hk⟩ := (collinear3_iff_smul hu).mp hcolw
    have hkw : (w : Fin 3 → ℝ) = k • (u : Fin 3 → ℝ) := by
      have := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hk; simpa using this
    rw [hkw, dotProduct_smul, dotProduct_comm, dot_self_cross, smul_zero]
  · obtain ⟨g1, g2, g3, hf, halign⟩ := exists_on3_eq_smul u hu
    have huc : (u : Fin 3 → ℝ) = ‖u‖ • (g3 : Fin 3 → ℝ) := by
      have := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) halign; simpa using this
    have hax : (u - 0 : V3) = dist u 0 • g3 := by rw [dist_eq_norm]; simpa using halign
    obtain ⟨-, hθ2, k1, k2, hframe⟩ := azim_master 0 u v w
    obtain ⟨ψ, r1, r2, hv, hw, hr1, hr2⟩ := hframe g1 g2 g3 hf hax hu
    have hc31 : crossProduct (g3 : Fin 3 → ℝ) (g1 : Fin 3 → ℝ) = (g2 : Fin 3 → ℝ) := by
      have h1 := on3_expand hf (WithLp.toLp 2 (crossProduct (g3 : Fin 3 → ℝ) (g1 : Fin 3 → ℝ)) : V3)
      rw [show (WithLp.toLp 2 (crossProduct (g3 : Fin 3 → ℝ) (g1 : Fin 3 → ℝ)) : V3) ⬝ᵥ g1 = 0 by
            rw [dot_toLp, dotProduct_comm]; exact dot_cross_self _ _,
          show (WithLp.toLp 2 (crossProduct (g3 : Fin 3 → ℝ) (g1 : Fin 3 → ℝ)) : V3) ⬝ᵥ g2 = 1 by
            rw [dot_toLp, dotProduct_comm, triple_product_permutation, on3_cross hf]; exact hf.2.2.1,
          show (WithLp.toLp 2 (crossProduct (g3 : Fin 3 → ℝ) (g1 : Fin 3 → ℝ)) : V3) ⬝ᵥ g3 = 0 by
            rw [dot_toLp, dotProduct_comm]; exact dot_self_cross _ _] at h1
      simpa using congrArg (fun z : V3 => (z : Fin 3 → ℝ)) h1
    have hc32 : crossProduct (g3 : Fin 3 → ℝ) (g2 : Fin 3 → ℝ) = -(g1 : Fin 3 → ℝ) := by
      have h1 := on3_expand hf (WithLp.toLp 2 (crossProduct (g3 : Fin 3 → ℝ) (g2 : Fin 3 → ℝ)) : V3)
      rw [show (WithLp.toLp 2 (crossProduct (g3 : Fin 3 → ℝ) (g2 : Fin 3 → ℝ)) : V3) ⬝ᵥ g1 = -1 by
            rw [dot_toLp, dotProduct_comm, triple_product_permutation,
              ← cross_anticomm (g1 : Fin 3 → ℝ) (g2 : Fin 3 → ℝ), dotProduct_comm, neg_dotProduct,
              on3_cross hf, hf.2.2.1],
          show (WithLp.toLp 2 (crossProduct (g3 : Fin 3 → ℝ) (g2 : Fin 3 → ℝ)) : V3) ⬝ᵥ g2 = 0 by
            rw [dot_toLp, dotProduct_comm]; exact dot_cross_self _ _,
          show (WithLp.toLp 2 (crossProduct (g3 : Fin 3 → ℝ) (g2 : Fin 3 → ℝ)) : V3) ⬝ᵥ g3 = 0 by
            rw [dot_toLp, dotProduct_comm]; exact dot_self_cross _ _] at h1
      simpa using congrArg (fun z : V3 => (z : Fin 3 → ℝ)) h1
    have hv' : (v : Fin 3 → ℝ) = (r1 * Real.cos ψ) • (g1 : Fin 3 → ℝ)
        + (r1 * Real.sin ψ) • (g2 : Fin 3 → ℝ) + k1 • (u : Fin 3 → ℝ) := by
      simpa using congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hv
    have hw' : (w : Fin 3 → ℝ) = (r2 * Real.cos (ψ + azim 0 u v w)) • (g1 : Fin 3 → ℝ)
        + (r2 * Real.sin (ψ + azim 0 u v w)) • (g2 : Fin 3 → ℝ) + k2 • (u : Fin 3 → ℝ) := by
      simpa using congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hw
    have hcross : crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ) =
        (‖u‖ * (r1 * Real.cos ψ)) • (g2 : Fin 3 → ℝ) - (‖u‖ * (r1 * Real.sin ψ)) • (g1 : Fin 3 → ℝ) := by
      simp only [hv', huc, map_add, map_smul, LinearMap.smul_apply, hc31, hc32, cross_self,
        smul_zero, add_zero, smul_neg, smul_smul, sub_eq_add_neg]
      rw [mul_comm (r1 * Real.cos ψ), mul_comm (r1 * Real.sin ψ)]
    have hdot : (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ) =
        (‖u‖ * r1 * r2) * Real.sin (azim 0 u v w) := by
      have o21 : (g2 : Fin 3 → ℝ) ⬝ᵥ (g1 : Fin 3 → ℝ) = 0 := by rw [dotProduct_comm]; exact hf.2.2.2.1
      rw [hcross, hw', huc, sub_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        hf.1, hf.2.1, hf.2.2.2.1, o21, hf.2.2.2.2.1, hf.2.2.2.2.2.1]
      have hsub := Real.sin_sub (ψ + azim 0 u v w) ψ
      rw [add_sub_cancel_left] at hsub; rw [hsub]; simp only [smul_eq_mul]; ring
    have hs : Real.sin (azim 0 u v w) ≤ 0 := by
      have h1 : 0 ≤ azim 0 u v w - Real.pi := by linarith
      have h2 : azim 0 u v w - Real.pi ≤ Real.pi := by linarith
      rw [show azim 0 u v w = (azim 0 u v w - Real.pi) + Real.pi by ring, Real.sin_add_pi]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi h1 h2]
    rw [hdot]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (norm_nonneg _) (hr1 hnc).le) (hr2 hcolw).le) hs

private theorem azimGeAzimDart {V : Set V3} {E : Set (Set V3)} {w u v2 : V3}
    (hfan : FAN 0 V E) (hu : u ∈ setOfEdge w V E) (hv2 : v2 ∈ setOfEdge w V E)
    (hwu : w ≠ u) (hvu : v2 ≠ u) : azim 0 w u v2 ≥ azimDart V E (w, u) := by
  have hne : setOfEdge w V E ≠ {u} := fun he => hvu (Set.mem_singleton_iff.mp (he ▸ hv2))
  have hgt1 : 1 < (setOfEdge w V E).ncard := by
    have hsub : ({u, v2} : Set V3) ⊆ setOfEdge w V E := fun x hx => by
      rcases hx with rfl | rfl <;> assumption
    have hle := Set.ncard_le_ncard hsub (remark_finite_fan1 w V E hfan.2.2.1.1)
    rw [Set.ncard_pair hvu.symm] at hle; omega
  simp only [azimDart, hwu, ↓reduceIte, Fan.azimFan, hgt1]
  exact (SIGMA_FAN hne hfan hu).2.2 v2 hv2 hvu

theorem notSurroundedImpOnOneSideOfPlane {V : Set V3} {E : Set (Set V3)} {v : V3}
    (hfan : FAN 0 V E) (hv : v ∈ V) (hiso : setOfEdge v V E ≠ ∅)
    (hns : ¬ surroundedNode V E v) :
    ∃ n : V3, n ≠ 0 ∧ inner ℝ v n = 0 ∧ ∀ w ∈ setOfEdge v V E, inner ℝ w n ≤ 0 := by
  unfold surroundedNode at hns; push Not at hns
  obtain ⟨d, hdD, hd1v, hdge⟩ := hns
  have hd1 : (v, d.2) ∈ dart1OfFan V E := by
    rcases (show (v, d.2) ∈ dartOfFan V E from hd1v ▸ hdD) with h0 | h1
    · exact absurd h0.2.2 hiso
    · exact h1
  have hvw : v ≠ d.2 := edge_ne_of_fan hfan hd1
  have hncol : ¬ Collinear3 0 v d.2 := fan_not_collinear hfan hd1
  have hv0 : v ≠ 0 := fun hzero => hfan.2.2.2.1 (hzero ▸ hv)
  have hmem2 : d.2 ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v d.2 hfan).mp hd1
  have h2dart : azimDart V E d = Fan.azimFan 0 V E v d.2 := by
    simp only [azimDart, hd1v, hvw, ↓reduceIte]
  rw [h2dart] at hdge
  refine ⟨WithLp.toLp 2 (crossProduct (v : Fin 3 → ℝ) (d.2 : Fin 3 → ℝ)),
    fnCrossNeZero hncol, ?_, fun w2 hw2 => ?_⟩
  · rw [inner_eq_dot, dotProduct_comm, dot_toLp, dotProduct_comm]; exact dot_self_cross _ _
  · by_cases hw2d2 : w2 = d.2
    · rw [hw2d2, inner_eq_dot, dotProduct_comm, dot_toLp, dotProduct_comm]
      exact (dot_cross_self _ _).le
    · have h1 := azimGeAzimDart hfan hmem2 hw2 hvw hw2d2
      rw [show (v, d.2) = d from Prod.ext hd1v.symm rfl, h2dart] at h1
      rw [inner_eq_dot, dotProduct_comm, dot_toLp]
      exact sinAzimCrossSign v d.2 w2 hv0 hncol (hdge.trans h1)

/-! ## 5. Contact-Graph (`ECTC`) Normalization Lemmas -/

private theorem ectrPairMem {V : Set V3} {v w : V3} :
    ({v, w} : Set V3) ∈ ECTC V ↔ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w = 2 := by
  constructor
  · rintro ⟨a, b, hab, haV, hbV, hne, hd⟩
    have hv' : v = a ∨ v = b := by simpa using (hab ▸ Set.mem_insert v {w} : v ∈ ({a, b} : Set V3))
    have hw' : w = a ∨ w = b := by simpa using (hab ▸ Set.mem_insert_of_mem v rfl : w ∈ ({a, b} : Set V3))
    have ha' : a = v ∨ a = w := by simpa using (hab.symm ▸ Set.mem_insert a {b} : a ∈ ({v, w} : Set V3))
    have hb' : b = v ∨ b = w := by simpa using (hab.symm ▸ Set.mem_insert_of_mem a rfl : b ∈ ({v, w} : Set V3))
    rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact (hne (by rcases hb' with h | h <;> exact h.symm)).elim
    · exact ⟨haV, hbV, hne, hd⟩
    · exact ⟨hbV, haV, hne.symm, dist_comm w v ▸ hd⟩
    · exact (hne (by rcases ha' with h | h <;> exact h)).elim
  · rintro ⟨hvV, hwV, hne, hd⟩; exact ⟨v, w, rfl, hvV, hwV, hne, hd⟩

private theorem notSurroundedECTC {V : Set V3} (hpack : Packing V) (hsub : V ⊆ ballAnnulus)
    {v : V3} (hv : v ∈ V) (hns : ¬ surroundedNode V (ECTC V) v) :
    ∃ W : Set V3, ∃ f : V3 → V3, Set.BijOn f V W ∧ Packing W ∧ W ⊆ ballAnnulus ∧
      (∀ u ∈ V, ‖u‖ = ‖f u‖) ∧ setOfEdge (f v) W (ECTC W) = ∅ := by
  have hfin : V.Finite := packingFiniteOfBallAnnulus hpack hsub
  have hVne : V ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨v, hv⟩
  have hvb : v ∈ ballAnnulus := hsub hv
  have hECTCsub : ECTC V ⊆ ESTD V := fun _ ⟨a, b, he, ha, hb, hne, hd⟩ =>
    ⟨a, b, he, ha, hb, hne, by rw [hd]; norm_num [ContraFan.two_h0]⟩
  have hfan : FAN 0 V (ECTC V) := CTVTAQA (ContraFan.contraveningFanTl V hpack hsub hVne) hECTCsub
  by_cases hX0 : setOfEdge v V (ECTC V) = ∅
  · exact ⟨V, id, Set.bijOn_id V, hpack, hsub, fun _ _ => rfl, hX0⟩
  obtain ⟨n, hn0, hvn, hwn⟩ := notSurroundedImpOnOneSideOfPlane hfan hv hX0 hns
  have inX : ∀ x : V3, x ∈ setOfEdge v V (ECTC V) ↔ (x ∈ V ∧ x ≠ v ∧ dist x v = 2) := fun x => by
    simp only [setOfEdge, Set.mem_ofPred_eq, ectrPairMem, dist_comm x v]
    exact ⟨fun ⟨⟨_, hxV, hvx, hd⟩, _⟩ => ⟨hxV, hvx.symm, hd⟩,
      fun ⟨hxV, hxv, hd⟩ => ⟨⟨hv, hxV, hxv.symm, hd⟩, hxV⟩⟩
  set Y : Set V3 := (V \ {v}) \ setOfEdge v V (ECTC V)
  have finY : Y.Finite := (hfin.subset Set.sdiff_subset).subset Set.sdiff_subset
  have inY : ∀ y : V3, y ∈ Y → 2 < dist y v := fun y hy =>
    lt_of_le_of_ne (hpack.dist_ge_two hy.1.1 hv hy.1.2) fun heq =>
      hy.2 ((inX y).mpr ⟨hy.1.1, hy.1.2, heq.symm⟩)
  obtain ⟨e, he0, he1, hYbound⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ y ∈ Y, e + 2 ≤ dist y v := by
    by_cases hY0 : Y = ∅
    · exact ⟨1, one_pos, le_rfl, fun _ hy => (hY0 ▸ hy).elim⟩
    · obtain ⟨y0, hy0⟩ := Set.ne_empty_iff_nonempty.mp hY0
      set S := finY.toFinset.image fun y : V3 => dist y v - 2
      have hSne : S.Nonempty := ⟨dist y0 v - 2, Finset.mem_image.mpr ⟨y0, finY.mem_toFinset.mpr hy0, rfl⟩⟩
      obtain ⟨y1, hy1, hy1v⟩ := Finset.mem_image.mp (S.min'_mem hSne)
      have hmpos : 0 < S.min' hSne := by rw [← hy1v]; linarith [inY y1 (finY.mem_toFinset.mp hy1)]
      exact ⟨min (S.min' hSne) 1, lt_min hmpos one_pos, min_le_right _ _, fun y hy => by
        have hle : min (S.min' hSne) 1 ≤ dist y v - 2 :=
          (min_le_left _ _).trans (S.min'_le _ (Finset.mem_image.mpr ⟨y, finY.mem_toFinset.mpr hy, rfl⟩))
        linarith⟩
  have hXv : ∀ w ∈ setOfEdge v V (ECTC V), 0 < inner ℝ w v := fun w hw => by
    obtain ⟨hwV, _, hd⟩ := (inX w).mp hw
    exact ContraFan.dot_pos_lemma (hsub hwV) hvb (by rw [hd]; norm_num [h0])
  obtain ⟨u, hunorm, hdlt, hduv⟩ :=
    perturbationLemma e he0 hn0 hvn (setOfEdge v V (ECTC V)) fun w hw => ⟨hwn w hw, hXv w hw⟩
  have hvu : v ≠ u := fun hcon => by
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hX0
    exact lt_irrefl _ (hcon ▸ hdlt x hx)
  have huV : u ∉ V := fun hu => by
    have := hpack.dist_ge_two hu hv hvu.symm; rw [dist_comm] at hduv; linarith
  have hgt : ∀ z ∈ V, z ≠ v → 2 < dist u z := fun z hz hzv => by
    by_cases hzX : z ∈ setOfEdge v V (ECTC V)
    · have h2 := ((inX z).mp hzX).2.2; rw [dist_comm] at h2; linarith [hdlt z hzX]
    · have hb := hYbound z ⟨⟨hz, hzv⟩, hzX⟩
      have htri := dist_triangle z u v; rw [dist_comm u z, dist_comm u v] at *; linarith
  refine ⟨insert u (V \ {v}), fun x => if x = v then u else x, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx; by_cases hxv : x = v <;> simp [hxv, hx]
  · intro x hx y hy hxy
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · exact hxv.trans hyv.symm
    · simp only [hxv, hyv, ↓reduceIte] at hxy; exact absurd (hxy ▸ hy) huV
    · simp only [hxv, hyv, ↓reduceIte] at hxy; exact absurd (hxy.symm ▸ hx) huV
    · simpa [hxv, hyv] using hxy
  · intro z hz
    by_cases hzu : z = u
    · exact ⟨v, hv, by simp [hzu]⟩
    · rcases Set.mem_insert_iff.mp hz with rfl | ⟨hzV, hzv⟩
      · exact absurd rfl hzu
      · exact ⟨z, hzV, by simp [show z ≠ v from hzv]⟩
  · intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨haV, hav⟩ <;>
      rcases Set.mem_insert_iff.mp hb with rfl | ⟨hbV, hbv⟩
    · rfl
    · exact absurd hab (not_lt.mpr (hgt b hbV hbv).le)
    · exact absurd (dist_comm a b ▸ hab) (not_lt.mpr (hgt a haV hav).le)
    · exact hpack a haV b hbV hab
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨hxV, _⟩
    · simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
        dist_zero_right, hunorm]
      exact ⟨(ContraFan.inBallAnnulus hvb).2, not_lt.mpr (ContraFan.inBallAnnulus hvb).1⟩
    · exact hsub hxV
  · intro x _; by_cases hxv : x = v <;> simp [hxv, hunorm]
  · simp only [↓reduceIte, setOfEdge, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq]
    rintro z ⟨he, hzW⟩
    obtain ⟨-, -, huz, hduz⟩ := ectrPairMem.mp he
    rcases Set.mem_insert_iff.mp hzW with rfl | ⟨hzV, hzv⟩
    · exact huz rfl
    · linarith [hgt z hzV hzv]

theorem isolatedNodeNormECTC {V : Set V3} (hpack : Packing V) (hsub : V ⊆ ballAnnulus)
    (hmax : ∀ W : Set V3, Packing W → W ⊆ ballAnnulus → scriptL W ≤ scriptL V)
    {v : V3} (hv : v ∈ V) (hedges : setOfEdge v V (ECTC V) = ∅) : ‖v‖ = 2 := by
  obtain ⟨hvh2, hvh0⟩ := ContraFan.inBallAnnulus (hsub hv)
  by_contra hne2
  have hgt2 : 2 < ‖v‖ := lt_of_le_of_ne hvh2 (Ne.symm hne2)
  have hfin : V.Finite := packingFiniteOfBallAnnulus hpack hsub
  have hnormpos : (0 : ℝ) < ‖v‖ := by linarith
  by_cases hV0 : V = {v}
  · set w : V3 := (2 / ‖v‖) • v
    have hwnorm : ‖w‖ = 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hnormpos), div_mul_cancel₀ _ hnormpos.ne']
    have h4 : dist w (-w) = 4 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_eq_abs,
        abs_of_pos two_pos, hwnorm]; norm_num
    have hwne : w ≠ -w := fun h => by rw [← h, dist_self] at h4; norm_num at h4
    have hWpack : Packing ({w, -w} : Set V3) := fun a ha b hb hab => by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · linarith
      · rw [dist_comm] at hab; linarith
      · rfl
    have hWsub : ({w, -w} : Set V3) ⊆ ballAnnulus := fun x hx => by
      simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right]
      rcases hx with rfl | rfl
      · rw [hwnorm]; exact ⟨by norm_num [h0], by norm_num⟩
      · rw [norm_neg, hwnorm]; exact ⟨by norm_num [h0], by norm_num⟩
    have hWfin : ({w, -w} : Set V3).Finite := by simp
    have hWscript : scriptL ({w, -w} : Set V3) = 2 := by
      simp only [scriptL, hWfin, ↓reduceDIte]
      rw [show hWfin.toFinset = {w, -w} by ext x; simp, Finset.sum_pair hwne, norm_neg, hwnorm]
      norm_num [lmfun, h0]
    have hVscript : scriptL V = lmfun (‖v‖ / 2) := by
      have hV1 : ({v} : Set V3).Finite := Set.finite_singleton v
      rw [hV0]; simp only [scriptL, hV1, ↓reduceDIte]
      rw [show hV1.toFinset = {v} by ext x; simp, Finset.sum_singleton]
    have hcon := hmax ({w, -w} : Set V3) hWpack hWsub
    rw [hWscript, hVscript] at hcon
    simp only [lmfun, show ‖v‖ / 2 ≤ h0 by linarith, ↓reduceIte] at hcon
    have : (h0 - ‖v‖ / 2) / (h0 - 1) < 1 := (div_lt_one (by norm_num [h0])).mpr (by linarith)
    linarith
  · obtain ⟨u0, hu0V, hu0v⟩ : ∃ u : V3, u ∈ V ∧ u ≠ v := by
      by_contra hc; push Not at hc
      exact hV0 (Set.eq_singleton_iff_unique_mem.mpr ⟨hv, hc⟩)
    set S := (hfin.toFinset.erase v).image fun z : V3 => dist z v - 2
    have hmemS : ∀ y ∈ V, y ≠ v → dist y v - 2 ∈ S := fun y hy hyv =>
      Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyv, hfin.mem_toFinset.mpr hy⟩, rfl⟩
    have hSne : S.Nonempty := ⟨dist u0 v - 2, hmemS u0 hu0V hu0v⟩
    set m : ℝ := S.min' hSne
    have hmpos : 0 < m := by
      obtain ⟨y1, hy1, hy1v⟩ := Finset.mem_image.mp (S.min'_mem hSne)
      obtain ⟨hy1v', hy1D⟩ := Finset.mem_erase.mp hy1
      have hy1V := hfin.mem_toFinset.mp hy1D
      have hge := hpack.dist_ge_two hy1V hv hy1v'
      by_contra hle; push Not at hle
      have h2 : dist v y1 = 2 := by rw [dist_comm]; linarith
      exact Set.eq_empty_iff_forall_notMem.mp hedges y1
        ⟨ectrPairMem.mpr ⟨hv, hy1V, hy1v'.symm, h2⟩, hy1V⟩
    have hminle : ∀ y ∈ V, y ≠ v → m ≤ dist y v - 2 := fun y hy hyv => S.min'_le _ (hmemS y hy hyv)
    set δ : ℝ := min m (‖v‖ - 2)
    have hδ0 : 0 < δ := lt_min hmpos (by linarith)
    set e : ℝ := δ / ‖v‖
    have he0 : 0 < e := div_pos hδ0 hnormpos
    have he1 : e < 1 := (div_lt_one hnormpos).mpr (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    set w : V3 := (1 - e) • v
    have hdvw : dist v w = δ := by
      rw [dist_eq_norm, show v - (1 - e) • v = e • v by module, norm_smul, Real.norm_eq_abs,
        abs_of_pos he0, div_mul_cancel₀ _ hnormpos.ne']
    have hwnorm : ‖w‖ = ‖v‖ - δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - e), sub_mul, one_mul,
        div_mul_cancel₀ _ hnormpos.ne']
    have hwge2 : 2 ≤ ‖w‖ := by linarith [min_le_right m (‖v‖ - 2)]
    have hwVd : w ∉ V \ {v} := fun ⟨hwV, hwv⟩ => by
      have := (min_le_left m (‖v‖ - 2)).trans (hminle w hwV hwv)
      rw [dist_comm, hdvw] at this; linarith
    have hdgw : ∀ z ∈ V, z ≠ v → 2 ≤ dist z w := fun z hz hzv => by
      have h1 := (min_le_left m (‖v‖ - 2)).trans (hminle z hz hzv)
      have h2 := dist_triangle z w v; rw [dist_comm w v, hdvw] at h2; linarith
    have hWpack : Packing (insert w (V \ {v})) := fun a ha b hb hab => by
      rcases ha with rfl | ⟨haV, hav⟩ <;> rcases hb with rfl | ⟨hbV, hbv⟩
      · rfl
      · exact absurd (dist_comm w b ▸ hab) (not_lt.mpr (hdgw b hbV hbv))
      · exact absurd hab (not_lt.mpr (hdgw a haV hav))
      · exact hpack a haV b hbV hab
    have hWsub : insert w (V \ {v}) ⊆ ballAnnulus := fun x hx => by
      rcases hx with rfl | ⟨hxV, _⟩
      · simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right]
        exact ⟨by linarith, not_lt.mpr hwge2⟩
      · exact hsub hxV
    have hWfin : (insert w (V \ {v})).Finite := (hfin.subset Set.sdiff_subset).insert w
    have hVsum : scriptL V = lmfun (‖v‖ / 2) + ∑ x ∈ hfin.toFinset.erase v, lmfun (‖x‖ / 2) := by
      simp only [scriptL, hfin, ↓reduceDIte]
      rw [← Finset.add_sum_erase _ _ (hfin.mem_toFinset.mpr hv)]
    have hWsum : scriptL (insert w (V \ {v})) =
        lmfun (‖w‖ / 2) + ∑ x ∈ hfin.toFinset.erase v, lmfun (‖x‖ / 2) := by
      simp only [scriptL, hWfin, ↓reduceDIte]
      rw [show hWfin.toFinset = insert w (hfin.toFinset.erase v) by
            ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Set.mem_insert_iff,
              Finset.mem_erase, Set.mem_sdiff, Set.mem_singleton_iff]; tauto,
        Finset.sum_insert fun hc => hwVd ⟨hfin.mem_toFinset.mp (Finset.mem_erase.mp hc).2,
          (Finset.mem_erase.mp hc).1⟩]
    have hcon := hmax (insert w (V \ {v})) hWpack hWsub
    rw [hWsum, hVsum] at hcon
    have hlm : lmfun (‖v‖ / 2) < lmfun (‖w‖ / 2) := by
      simp only [lmfun, show ‖v‖ / 2 ≤ h0 by linarith, show ‖w‖ / 2 ≤ h0 by linarith, ↓reduceIte]
      exact (div_lt_div_iff_of_pos_right (by norm_num [h0])).mpr (by linarith)
    linarith

theorem notSurroundedNodeNormECTC {V : Set V3} (hpack : Packing V)
    (hsub : V ⊆ ballAnnulus)
    (hmax : ∀ W : Set V3, Packing W → W ⊆ ballAnnulus → scriptL W ≤ scriptL V)
    {v : V3} (hv : v ∈ V) (hns : ¬ surroundedNode V (ECTC V) v) : ‖v‖ = 2 := by
  have hfin : V.Finite := packingFiniteOfBallAnnulus hpack hsub
  obtain ⟨W, f, hbij, hWp, hWs, hnorm, hiso⟩ := notSurroundedECTC hpack hsub hv hns
  rw [hnorm v hv]
  exact isolatedNodeNormECTC hWp hWs
    (fun U hUp hUs => bijScriptL hfin f hbij hnorm ▸ hmax U hUp hUs) (hbij.1 hv) hiso

end Kepler.Assembly
