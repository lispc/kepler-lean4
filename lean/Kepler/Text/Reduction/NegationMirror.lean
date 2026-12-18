module

public import Kepler.Text.Defs

@[expose] public section

/-!
# Spatial Negation Symmetry (`hypermapOfFanNeg` & `contraveningNegative`)

Proves Flyspeck `ASFUTBF` (`ASFUTBF.hl:182-1007`): spatial reflection
`v ↦ -v` in `ℝ³` preserves `Contravening` (`contraveningNegative`) and
conjugates `hypermapOfFan` to `oppositeHypermap` (`hypermapOfFanNeg`).
-/

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

namespace Kepler.Assembly

private abbrev negV (V : Set V3) : Set V3 := (fun v : V3 => -v) '' V
private abbrev negE (E : Set (Set V3)) : Set (Set V3) :=
  (fun e : Set V3 => (fun u : V3 => -u) '' e) '' E

private theorem negInj3 {a b : V3} (h : -a = -b) : a = b := neg_injective h

private theorem image_neg_eq_iff {s t : Set V3} :
    negV s = t ↔ s = negV t := by
  constructor <;> rintro rfl <;> ext x <;> simp [negV]

private theorem mem_negE_pair_iff {v w : V3} {E : Set (Set V3)} :
    ({-v, -w} : Set V3) ∈ negE E ↔ ({v, w} : Set V3) ∈ E := by
  constructor
  · rintro ⟨e, he, hEq⟩
    have : e = {v, w} := by rw [image_neg_eq_iff.mp hEq]; simp [negV]
    rwa [← this]
  · exact fun he => ⟨{v, w}, he, by simp⟩

private theorem packingNegative {V : Set V3} (h : Packing V) : Packing (negV V) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hlt
  rw [h v hv u hu (by simpa [dist_comm] using hlt)]

private theorem ballAnnulusNegative {V : Set V3} (h : V ⊆ ballAnnulus) :
    negV V ⊆ ballAnnulus := by
  rintro _ ⟨v, hv, rfl⟩
  have := h hv
  simpa only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
    dist_zero_right, norm_neg] using this

private theorem edgeSetNegative {V : Set V3} {P : ℝ → Prop} :
    {e : Set V3 | ∃ u w, e = {u, w} ∧ u ∈ negV V ∧ w ∈ negV V ∧ u ≠ w ∧ P (dist u w)} =
      negE {e : Set V3 | ∃ u w, e = {u, w} ∧ u ∈ V ∧ w ∈ V ∧ u ≠ w ∧ P (dist u w)} := by
  ext e; constructor
  · rintro ⟨_, _, rfl, ⟨u, hu, rfl⟩, ⟨w, hw, rfl⟩, hne, hp⟩
    exact ⟨{u, w}, ⟨u, w, rfl, hu, hw, by simpa using hne, by simpa using hp⟩, by simp⟩
  · rintro ⟨_, ⟨u, w, rfl, hu, hw, hne, hp⟩, rfl⟩
    exact ⟨-u, -w, by simp, ⟨u, hu, rfl⟩, ⟨w, hw, rfl⟩, by simpa using hne, by simpa using hp⟩

private theorem estdNegative (V : Set V3) : ESTD (negV V) = negE (ESTD V) :=
  edgeSetNegative (P := fun r => r ≤ 2 * h0)

private theorem ectcNegative (V : Set V3) : ECTC (negV V) = negE (ECTC V) :=
  edgeSetNegative (P := fun r => r = 2)

private theorem scriptLNegative (V : Set V3) : scriptL (negV V) = scriptL V := by
  by_cases hV : V.Finite
  · have him : (negV V).Finite := hV.image _
    simp only [scriptL, him, hV, ↓reduceDIte]
    rw [Set.Finite.toFinset_image _ hV him,
      Finset.sum_image (f := fun v : V3 => lmfun (‖v‖ / 2)) (fun _ _ _ _ h => neg_injective h)]
    exact Finset.sum_congr rfl fun _ _ => by simp only [norm_neg]
  · have hnot : ¬ (negV V).Finite := fun him =>
      hV ((him.preimage fun _ _ _ _ h => neg_injective h).subset (Set.subset_preimage_image _ V))
    simp only [scriptL, hnot, hV, ↓reduceDIte]

private theorem on3Mirror {e1 e2 e3 : V3} (he : Orthonormal3 e1 e2 e3) :
    Orthonormal3 (-e1) e2 (-e3) := by
  obtain ⟨h11, h22, h33, h12, h13, h23, hc⟩ := he
  refine ⟨by simpa [neg_dotProduct, dotProduct_neg] using h11, h22,
    by simpa [neg_dotProduct, dotProduct_neg] using h33,
    by simpa [neg_dotProduct] using h12,
    by simpa [neg_dotProduct, dotProduct_neg] using h13,
    by simpa [dotProduct_neg] using h23, ?_⟩
  have hcr : crossProduct ((-e1 : V3) : Fin 3 → ℝ) (e2 : Fin 3 → ℝ) =
      -(crossProduct (e1 : Fin 3 → ℝ) (e2 : Fin 3 → ℝ)) := by
    funext i; fin_cases i <;> simp [cross_apply]
  rw [hcr, show ((-e3 : V3) : Fin 3 → ℝ) = -(e3 : Fin 3 → ℝ) from rfl,
    neg_dotProduct, dotProduct_neg, neg_neg]
  exact hc

private theorem collinear3_zero_neg {a b : V3} :
    Collinear3 0 a b ↔ Collinear3 0 (-a) (-b) := by
  by_cases ha : a = 0
  · subst ha; simp only [neg_zero]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
  · rw [collinear3_iff_smul ha, collinear3_iff_smul (neg_ne_zero.mpr ha)]
    exact exists_congr fun c => by simp [smul_neg]

private theorem mirrorRep (e1 e2 u t : V3) (α β h : ℝ)
    (hrep : u - 0 = (α * Real.cos β) • (-e1) + (α * Real.sin β) • e2 + h • (t - 0)) :
    -u - 0 = (α * Real.cos (-β)) • e1 + (α * Real.sin (-β)) • e2 + h • (-t - 0) := by
  have key : (-u : V3) - 0 = -((α * Real.cos β) • (-e1) + (α * Real.sin β) • e2 + h • (t - 0)) := by
    simpa using congrArg Neg.neg hrep
  rw [Real.cos_neg, Real.sin_neg, key]; simp [neg_smul, smul_neg, mul_neg]; abel

private theorem azimSpecNeg {v w1 w2 : V3} {θ : ℝ}
    (hsp : AzimSpec 0 v w2 w1 θ) : AzimSpec 0 (-v) (-w1) (-w2) θ := by
  obtain ⟨hb1, hb2, hh1, hh2, hbody⟩ := hsp
  refine ⟨hb1, hb2, hh2, hh1, fun e1 e2 e3 he hax hvn => ?_⟩
  have haxv : (v - 0 : V3) = dist v 0 • (-e3) := by
    have := congrArg Neg.neg hax
    simpa [dist_eq_norm, smul_neg] using this
  obtain ⟨ψ, rA, rB, hw2rep, hw1rep, hposA', hposB'⟩ :=
    hbody (-e1) e2 (-e3) (on3Mirror he) haxv (fun h => hvn (by simp [h]))
  refine ⟨-(ψ + θ), rB, rA, mirrorRep e1 e2 w1 v rB (ψ + θ) hh2 hw1rep, ?_, hposB', hposA'⟩
  have hring : -(ψ + θ) + θ = -ψ := by ring
  rw [hring]; exact mirrorRep e1 e2 w2 v rA ψ hh1 hw2rep

private theorem azimMirror {v w1 w2 : V3} (h1 : ¬ Collinear3 0 v w1) (h2 : ¬ Collinear3 0 v w2) :
    azim 0 (-v) (-w1) (-w2) = azim 0 v w2 w1 := by
  have hn1 : ¬ Collinear3 0 (-v) (-w1) := fun hc => h1 (collinear3_zero_neg.mpr hc)
  have hn2 : ¬ Collinear3 0 (-v) (-w2) := fun hc => h2 (collinear3_zero_neg.mpr hc)
  obtain ⟨θ₀, hθ₀spec⟩ := azimSpec_exists h2 h1
  rw [azim_eq_of_spec h2 h1 hθ₀spec]
  exact azim_eq_of_spec hn1 hn2 (azimSpecNeg hθ₀spec)

private theorem setOfEdgeNegEq (v : V3) (V : Set V3) (E : Set (Set V3)) :
    setOfEdge (-v) (negV V) (negE E) = negV (setOfEdge v V E) := by
  ext u; constructor
  · rintro ⟨hE, ⟨z, hzV, rfl⟩⟩
    exact ⟨z, ⟨mem_negE_pair_iff.mp hE, hzV⟩, rfl⟩
  · rintro ⟨z, ⟨hzE, hzV⟩, rfl⟩
    exact ⟨mem_negE_pair_iff.mpr hzE, ⟨z, hzV, rfl⟩⟩

private theorem dartOfFanNegMem {V : Set V3} {E : Set (Set V3)}
    {d : V3 × V3} (hd : d ∈ dartOfFan (negV V) (negE E)) :
    ∃ a b : V3, d = (-a, -b) ∧ (a, b) ∈ dartOfFan V E := by
  simp only [dartOfFan, dart1OfFan, Set.mem_union, Set.mem_ofPred_eq] at hd
  rcases hd with ⟨hab, ⟨v₀, hv₀V, hv₀d⟩, hsoe⟩ | hd1
  · refine ⟨v₀, v₀, Prod.ext hv₀d.symm (hab.symm.trans hv₀d.symm), Or.inl ⟨rfl, hv₀V, ?_⟩⟩
    rw [← hv₀d, setOfEdgeNegEq] at hsoe
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have : -x ∈ (∅ : Set V3) := hsoe ▸ ⟨x, hx, rfl⟩; exact this
  · refine ⟨-d.1, -d.2, by simp, Or.inr ?_⟩
    exact mem_negE_pair_iff.mp (by simpa only [neg_neg] using hd1)

private theorem azimDartNegLt {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hfan : FAN 0 V E) (hfan' : FAN 0 (negV V) (negE E))
    (hsur : surroundedNode V E v) (hd : (v, w) ∈ dart1OfFan V E) :
    azimDart (negV V) (negE E) (-v, -w) < Real.pi := by
  have he : {v, w} ∈ E := hd
  have hwv : v ≠ w := edge_ne_of_fan hfan he
  have hwE : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp he
  have hbound : azimDart V E (v, w) < Real.pi := hsur (v, w) (Or.inr hd) rfl
  simp only [azimDart, Fan.azimFan, hwv, ↓reduceIte] at hbound
  by_cases hnc : 1 < (setOfEdge v V E).ncard
  · have hivs := INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := E) (v := v) hfan
    set z₀ := inverse1SigmaFan 0 V E v w
    have hz₀edge : {v, z₀} ∈ E := hivs.1 w he
    have hz₀mem : z₀ ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v _ hfan).mp hz₀edge
    have hz₀sig : sigmaFan 0 V E v z₀ = w := hivs.2.1 w he
    have hz₀w : z₀ ≠ w := fun hz => (SIGMA_FAN (by intro h; simp [h] at hnc) hfan hwE).2.1 (hz ▸ hz₀sig)
    have hboundz : azimDart V E (v, z₀) < Real.pi := hsur _ (Or.inr hz₀edge) rfl
    simp only [azimDart, Fan.azimFan, edge_ne_of_fan hfan hz₀edge, hnc, ↓reduceIte, hz₀sig] at hboundz
    have hnc' : 1 < (setOfEdge (-v) (negV V) (negE E)).ncard := by
      rw [setOfEdgeNegEq, Set.InjOn.ncard_image (fun _ _ _ _ h => negInj3 h)]; exact hnc
    have hW' : -w ∈ setOfEdge (-v) (negV V) (negE E) := setOfEdgeNegEq v V E ▸ ⟨w, hwE, rfl⟩
    have hZ' : -z₀ ∈ setOfEdge (-v) (negV V) (negE E) := setOfEdgeNegEq v V E ▸ ⟨z₀, hz₀mem, rfl⟩
    obtain ⟨-, -, hψ₃⟩ := SIGMA_FAN (by intro h; rw [h] at hnc'; simp at hnc') hfan' hW'
    have hne' : (-v : V3) ≠ -w := fun h => hwv (negInj3 h)
    simp only [azimDart, Fan.azimFan, hne', hnc', gt_iff_lt, ↓reduceIte]
    have hmin := hψ₃ (-z₀) hZ' (fun h => hz₀w (negInj3 h))
    rw [azimMirror (fan_not_collinear hfan he) (fan_not_collinear hfan hz₀edge)] at hmin
    exact lt_of_le_of_lt hmin hboundz
  · simp only [hnc, ↓reduceIte] at hbound; linarith [Real.pi_pos]

private theorem surroundedNodeImageNeg {V : Set V3} {E : Set (Set V3)} {v : V3}
    (hfan : FAN 0 V E) (hfan' : FAN 0 (negV V) (negE E)) (hsur : surroundedNode V E v) :
    surroundedNode (negV V) (negE E) (-v) := by
  intro d hd hdu
  obtain ⟨a, b, rfl, hd₀⟩ := dartOfFanNegMem hd
  obtain rfl : v = a := (negInj3 hdu).symm
  rcases hd₀ with ⟨hab, hvb, hsoe⟩ | hd1
  · obtain rfl : b = v := hab.symm
    have hcontra : azimDart V E (b, b) < Real.pi := hsur (b, b) (Or.inl ⟨rfl, hvb, hsoe⟩) rfl
    simp only [azimDart, ↓reduceIte] at hcontra; linarith [Real.pi_pos]
  · exact azimDartNegLt hfan hfan' hsur hd1

private theorem memDartsHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    d ∈ (hypermapOfFan x V E hfan).darts ↔ d ∈ dart1OfFan V E := by
  rw [← Finset.mem_coe, show (↑(hypermapOfFan x V E hfan).darts : Set (V3 × V3)) = dart1OfFan V E from
    (finite_dart1_fan hfan).coe_toFinset]

private theorem evalEdgeHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).edgeMap d = (d.2, d.1) := by
  have hmem : d ∈ (↑(finite_dart1_fan hfan).toFinset : Set (V3 × V3)) := by
    rwa [(finite_dart1_fan hfan).coe_toFinset]
  unfold hypermapOfFan; dsimp only; rw [apply_extendPerm_of_mem hmem]; rfl

private theorem evalNodeHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).nodeMap d = (d.1, sigmaFan x V E d.1 d.2) := by
  have hmem : d ∈ (↑(finite_dart1_fan hfan).toFinset : Set (V3 × V3)) := by
    rwa [(finite_dart1_fan hfan).coe_toFinset]
  unfold hypermapOfFan; dsimp only; rw [apply_extendPerm_of_mem hmem]; rfl

private theorem evalFaceHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).faceMap d = (d.2, inverse1SigmaFan x V E d.2 d.1) := by
  have hmem : d ∈ (↑(finite_dart1_fan hfan).toFinset : Set (V3 × V3)) := by
    rwa [(finite_dart1_fan hfan).coe_toFinset]
  unfold hypermapOfFan; dsimp only; rw [apply_extendPerm_of_mem hmem]
  show (d.2, inverseSigmaFan x V E d.2 d.1) = _
  rw [inverse_sigma_fan_eq_inverse1 hfan (Set.pair_comm d.1 d.2 ▸ hd)]

private theorem evalNodeSymmHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).nodeMap.symm d = (d.1, inverse1SigmaFan x V E d.1 d.2) := by
  rw [Equiv.symm_apply_eq,
    evalNodeHypermapOfFan hfan ((INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := d.1) hfan).1 d.2 hd)]
  exact Prod.ext rfl ((INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := d.1) hfan).2.1 d.2 hd).symm

private theorem evalFaceSymmHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).faceMap.symm d = (sigmaFan x V E d.1 d.2, d.1) := by
  rw [Equiv.symm_apply_eq]
  have hsoe2 := sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan x V E d.1 d.2 hfan).mp hd)
  have hmem : (sigmaFan x V E d.1 d.2, d.1) ∈ dart1OfFan V E := by
    show ({sigmaFan x V E d.1 d.2, d.1} : Set V3) ∈ E
    rw [Set.pair_comm]
    exact (properties_of_setOfEdge_fan x V E d.1 _ hfan).mpr hsoe2
  rw [evalFaceHypermapOfFan hfan hmem]
  exact Prod.ext rfl ((INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := d.1) hfan).2.2 d.2 hd).symm

private theorem azimPredLe {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hw : ({v, w} : Set V3) ∈ E) :
    ∀ z ∈ setOfEdge v V E, z ≠ w →
      azim 0 v (inverse1SigmaFan 0 V E v w) w ≤ azim 0 v z w := by
  set p := inverse1SigmaFan 0 V E v w
  have hSw : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp hw
  have hinv := INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := E) (v := v) hfan
  have hpE : {v, p} ∈ E := hinv.1 w hw
  have hSp : p ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v _ hfan).mp hpE
  have hσp : sigmaFan 0 V E v p = w := hinv.2.1 w hw
  by_cases hpw : p = w
  · intro z _ _; rw [hpw, azim_self]; exact azim_nonneg 0 v z w
  · have hSne : ∀ y : V3, setOfEdge v V E ≠ {y} := fun y hEq =>
      hpw ((Set.mem_singleton_iff.mp (hEq ▸ hSp)).trans (Set.mem_singleton_iff.mp (hEq ▸ hSw)).symm)
    have hδ : ∀ y ∈ setOfEdge v V E, 0 < azim 0 v y (sigmaFan 0 V E v y) := fun y hy => by
      have hyE := (properties_of_setOfEdge_fan 0 V E v y hfan).mpr hy
      have hσyE := (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr (sigma_fan_in_setOfEdge hfan hy)
      exact lt_of_le_of_ne (azim_nonneg _ _ _ _) fun h0 =>
        (SIGMA_FAN (hSne y) hfan hy).2.1 (unique_azim0_point_fan hfan hyE hσyE h0.symm).symm
    have hstep : ∀ y ∈ setOfEdge v V E, y ≠ w →
        azim 0 v y w = azim 0 v y (sigmaFan 0 V E v y) + azim 0 v (sigmaFan 0 V E v y) w :=
      fun y hy hyw => sum2_azim_fan hfan
        ((properties_of_setOfEdge_fan 0 V E v y hfan).mpr hy)
        ((properties_of_setOfEdge_fan 0 V E v _ hfan).mpr (sigma_fan_in_setOfEdge hfan hy))
        hw ((SIGMA_FAN (hSne y) hfan hy).2.2 w hSw hyw.symm)
    intro z₀ hz₀S hz₀w; by_contra hcon; rw [not_le] at hcon
    set T : Set V3 := {z | z ∈ setOfEdge v V E ∧ z ≠ w ∧ azim 0 v z w < azim 0 v p w}
    have hσT : ∀ z ∈ T, sigmaFan 0 V E v z ∈ T := fun z hz => by
      refine ⟨sigma_fan_in_setOfEdge hfan hz.1, fun he => ?_, ?_⟩
      · have hzp : z = p := mono_sigma_fan hfan hz.1 hSp (he.trans hσp.symm)
        exact lt_irrefl _ (hzp ▸ hz.2.2)
      · linarith [hstep z hz.1 hz.2.1, hδ z hz.1, hz.2.2]
    have hchainT : ∀ k : ℕ, (sigmaFan 0 V E v)^[k] z₀ ∈ T := fun k => by
      induction k with
      | zero => exact ⟨hz₀S, hz₀w, hcon⟩
      | succ m ih => rw [Function.iterate_succ_apply']; exact hσT _ ih
    have hanti : StrictAnti (fun k : ℕ => azim 0 v ((sigmaFan 0 V E v)^[k] z₀) w) :=
      strictAnti_nat_of_succ_lt fun k => by
        rw [Function.iterate_succ_apply']
        linarith [hstep _ (hchainT k).1 (hchainT k).2.1, hδ _ (hchainT k).1]
    have hinj : Function.Injective (fun k : ℕ => (sigmaFan 0 V E v)^[k] z₀) :=
      fun _ _ h => hanti.injective (congrArg (fun x => azim 0 v x w) h)
    have hTsub : T ⊆ setOfEdge v V E := fun _ hz => hz.1
    exact (Set.infinite_range_of_injective hinj)
      (((remark_finite_fan1 v V E hfan.2.2.1.1).subset hTsub).subset
        (Set.range_subset_iff.mpr hchainT))

private theorem sigmaFanNeg {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hfan : FAN 0 V E) (hfan' : FAN 0 (negV V) (negE E)) (hw : ({v, w} : Set V3) ∈ E) :
    sigmaFan 0 (negV V) (negE E) (-v) (-w) = -(inverse1SigmaFan 0 V E v w) := by
  set σ' := sigmaFan 0 (negV V) (negE E) (-v) (-w) with hσ'def
  have hSw : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp hw
  have hinv := INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := E) (v := v) hfan
  have hpE : {v, inverse1SigmaFan 0 V E v w} ∈ E := hinv.1 w hw
  have hSp : inverse1SigmaFan 0 V E v w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan 0 V E v _ hfan).mp hpE
  have hS'mem : ∀ z ∈ setOfEdge v V E, -z ∈ setOfEdge (-v) (negV V) (negE E) :=
    fun z hz => setOfEdgeNegEq v V E ▸ ⟨z, hz, rfl⟩
  by_cases hSing : setOfEdge v V E = {w}
  · have hpw : inverse1SigmaFan 0 V E v w = w := Set.mem_singleton_iff.mp (hSing ▸ hSp)
    have hS'eq : setOfEdge (-v) (negV V) (negE E) = {-w} := by
      rw [setOfEdgeNegEq, hSing]; simp [negV]
    rw [hpw, show σ' = -w by simp only [hσ'def, sigmaFan, hS'eq, ↓reduceIte]]
  · have hwp : w ≠ inverse1SigmaFan 0 V E v w := fun he =>
      (SIGMA_FAN hSing hfan hSw).2.1 (by rw [he, hinv.2.1 w hw]; exact he)
    have hne' : setOfEdge (-v) (negV V) (negE E) ≠ {-w} := fun heq =>
      hSing (Set.eq_singleton_iff_unique_mem.mpr ⟨hSw, fun u hu =>
        negInj3 (Set.mem_singleton_iff.mp (heq ▸ hS'mem u hu))⟩)
    obtain ⟨h₁, h₂, h₃⟩ := SIGMA_FAN hne' hfan' (hS'mem w hSw)
    have hz'S : -σ' ∈ setOfEdge v V E := by
      rw [setOfEdgeNegEq] at h₁
      obtain ⟨z, hz, hzq⟩ := h₁
      have : -σ' = z := by rw [hσ'def, ← hzq, neg_neg]
      rwa [this]
    have hz'w : -σ' ≠ w := fun he => h₂ (by rw [← hσ'def]; simpa using congrArg Neg.neg he)
    have hz'E : {v, -σ'} ∈ E := (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hz'S
    have hncw := fan_not_collinear hfan hw
    have hncz' := fan_not_collinear hfan hz'E
    have hncp := fan_not_collinear hfan hpE
    have hminz' : azim 0 v (-σ') w ≤ azim 0 v (inverse1SigmaFan 0 V E v w) w := by
      have hmin := h₃ (-(inverse1SigmaFan 0 V E v w)) (hS'mem _ hSp) (fun h => hwp (negInj3 h).symm)
      rw [← hσ'def, show σ' = -(-σ') from (neg_neg σ').symm, azimMirror hncw hncz', azimMirror hncw hncp] at hmin
      exact hmin
    have hEq : azim 0 v (-σ') w = azim 0 v (inverse1SigmaFan 0 V E v w) w :=
      le_antisymm hminz' (azimPredLe hfan hw _ hz'S hz'w)
    have hnp : azim 0 v (inverse1SigmaFan 0 V E v w) w ≠ 0 :=
      fun h0 => hwp (unique_azim0_point_fan hfan hpE hw h0).symm
    have hkey : azim 0 v w (-σ') = azim 0 v w (inverse1SigmaFan 0 V E v w) := by
      simp only [azim_compl hncz' hncw, azim_compl hncp hncw, hnp, ↓reduceIte, hEq]
    simpa only [neg_neg] using congrArg Neg.neg (unique_azim_point_fan hfan hw hz'E hpE hkey)

private theorem inv1FanNeg {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hfan : FAN 0 V E) (hfan' : FAN 0 (negV V) (negE E)) (hw : ({v, w} : Set V3) ∈ E) :
    inverse1SigmaFan 0 (negV V) (negE E) (-v) (-w) = -(sigmaFan 0 V E v w) := by
  have hσS := sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hw)
  have hσE : {v, sigmaFan 0 V E v w} ∈ E := (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hσS
  have hE'vw : ({-v, -w} : Set V3) ∈ negE E := mem_negE_pair_iff.mpr hw
  have hmem : -(sigmaFan 0 V E v w) ∈ setOfEdge (-v) (negV V) (negE E) :=
    setOfEdgeNegEq v V E ▸ ⟨_, hσS, rfl⟩
  have hmem2 : inverse1SigmaFan 0 (negV V) (negE E) (-v) (-w) ∈ setOfEdge (-v) (negV V) (negE E) :=
    (properties_of_setOfEdge_fan 0 _ _ (-v) _ hfan').mp
      ((INVERSE1_SIGMA_FAN (x := 0) (V := _) (E := _) (v := -v) hfan').1 (-w) hE'vw)
  have hB : sigmaFan 0 (negV V) (negE E) (-v) (-(sigmaFan 0 V E v w)) = -w := by
    rw [sigmaFanNeg hfan hfan' hσE,
      (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := E) (v := v) hfan).2.2 w hw]
  exact mono_sigma_fan hfan' hmem2 hmem
    (((INVERSE1_SIGMA_FAN (x := 0) (V := negV V) (E := negE E) (v := -v) hfan').2.1 (-w) hE'vw).trans
      hB.symm)

noncomputable def isoMapFanNeg (V : Set V3) (E : Set (Set V3)) :
    V3 × V3 → V3 × V3 :=
  fun d => (-d.1, inverse1SigmaFan 0 V E (-d.1) (-d.2))

private theorem isoMapFanNeg_neg {V : Set V3} {E : Set (Set V3)} {v w : V3} :
    isoMapFanNeg V E (-v, -w) = (v, inverse1SigmaFan 0 V E v w) := by
  simp only [isoMapFanNeg, neg_neg]

theorem hypermapOfFanNeg (V : Set V3) (_hc : Contravening V) (hfan : FAN 0 V (ESTD V))
    (hfan' : FAN 0 ((fun v => -v) '' V) (ESTD ((fun v => -v) '' V))) :
    HypermapIso
      (hypermapOfFan 0 ((fun v => -v) '' V) (ESTD ((fun v => -v) '' V)) hfan')
      (oppositeHypermap (hypermapOfFan 0 V (ESTD V) hfan)) := by
  have hE'img : ESTD (negV V) = negE (ESTD V) := estdNegative V
  have hfanI : FAN 0 (negV V) (negE (ESTD V)) := hE'img ▸ hfan'
  have hcorr : ∀ d ∈ (hypermapOfFan 0 (negV V) (ESTD (negV V)) hfan').darts,
      ∃ v w : V3, d = (-v, -w) ∧ ({v, w} : Set V3) ∈ ESTD V := fun d hd => by
    have hd1 : ({d.1, d.2} : Set V3) ∈ negE (ESTD V) := hE'img ▸ (memDartsHypermapOfFan hfan' d).mp hd
    exact ⟨-d.1, -d.2, by simp, mem_negE_pair_iff.mp (by simpa only [neg_neg] using hd1)⟩
  refine ⟨isoMapFanNeg V (ESTD V), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro d hd
    obtain ⟨v, w, rfl, hwE⟩ := hcorr d hd
    refine (memDartsHypermapOfFan hfan _).mpr ?_
    rw [isoMapFanNeg_neg]
    exact (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v) hfan).1 w hwE
  · intro a ha b hb heq
    obtain ⟨v₁, w₁, rfl, hwE₁⟩ := hcorr a ha
    obtain ⟨v₂, w₂, rfl, hwE₂⟩ := hcorr b hb
    rw [isoMapFanNeg_neg, isoMapFanNeg_neg] at heq
    obtain rfl : v₁ = v₂ := congrArg Prod.fst heq
    have h22 : inverse1SigmaFan 0 V (ESTD V) v₁ w₁ = inverse1SigmaFan 0 V (ESTD V) v₁ w₂ :=
      congrArg Prod.snd heq
    have hw : w₁ = w₂ := by
      rw [← (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v₁) hfan).2.1 w₁ hwE₁, h22,
        (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v₁) hfan).2.1 w₂ hwE₂]
    rw [hw]
  · intro y hy
    have hy1 := (memDartsHypermapOfFan hfan y).mp hy
    refine ⟨(-y.1, -(sigmaFan 0 V (ESTD V) y.1 y.2)), ?_, ?_⟩
    · have hσE : {y.1, sigmaFan 0 V (ESTD V) y.1 y.2} ∈ ESTD V :=
        (properties_of_setOfEdge_fan 0 V (ESTD V) y.1 _ hfan).mpr
          (sigma_fan_in_setOfEdge hfan ((properties_of_setOfEdge_fan 0 V (ESTD V) y.1 y.2 hfan).mp hy1))
      exact (memDartsHypermapOfFan hfan' _).mpr (hE'img.symm ▸ mem_negE_pair_iff.mpr hσE)
    · simp only [isoMapFanNeg, neg_neg]
      exact Prod.ext rfl
        ((INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := y.1) hfan).2.2 y.2 hy1)
  · intro x hx
    have hd1 := (memDartsHypermapOfFan hfan' x).mp hx
    obtain ⟨v, w, rfl, hwE⟩ := hcorr x hx
    have hpE : {v, inverse1SigmaFan 0 V (ESTD V) v w} ∈ ESTD V :=
      (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v) hfan).1 w hwE
    have hσp : sigmaFan 0 V (ESTD V) v (inverse1SigmaFan 0 V (ESTD V) v w) = w :=
      (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v) hfan).2.1 w hwE
    have hwE' : ({w, v} : Set V3) ∈ ESTD V := Set.pair_comm _ _ ▸ hwE
    refine ⟨?_, ?_, ?_⟩
    · rw [evalEdgeHypermapOfFan hfan' hd1, isoMapFanNeg_neg,
        show isoMapFanNeg V (ESTD V) ((-v, -w).2, (-v, -w).1) = (w, inverse1SigmaFan 0 V (ESTD V) w v) from
          isoMapFanNeg_neg]
      change (hypermapOfFan 0 V (ESTD V) hfan).faceMap ((hypermapOfFan 0 V (ESTD V) hfan).nodeMap _) = _
      rw [evalNodeHypermapOfFan hfan hpE, hσp, evalFaceHypermapOfFan hfan hwE]
    · rw [isoMapFanNeg_neg, evalNodeHypermapOfFan hfan' hd1,
        show sigmaFan 0 (negV V) (ESTD (negV V)) (-v) (-w) = -(inverse1SigmaFan 0 V (ESTD V) v w) by
          rw [hE'img]; exact sigmaFanNeg hfan hfanI hwE, isoMapFanNeg_neg]
      change (hypermapOfFan 0 V (ESTD V) hfan).nodeMap.symm _ = _
      rw [evalNodeSymmHypermapOfFan hfan hpE]
    · rw [isoMapFanNeg_neg, evalFaceHypermapOfFan hfan' hd1,
        show inverse1SigmaFan 0 (negV V) (ESTD (negV V)) (-w) (-v) = -(sigmaFan 0 V (ESTD V) w v) by
          rw [hE'img]; exact inv1FanNeg hfan hfanI hwE', isoMapFanNeg_neg]
      change (hypermapOfFan 0 V (ESTD V) hfan).faceMap.symm _ = _
      rw [evalFaceSymmHypermapOfFan hfan hpE, hσp,
        (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := w) hfan).2.2 v hwE']

theorem contraveningNegative (V : Set V3) (hc : Contravening V) :
    Contravening ((fun v => -v) '' V) := by
  have hfanE : FAN 0 V (ESTD V) := contraveningFan V hc
  have hVne : V ≠ ∅ := by rintro rfl; have := hc.2.2.2.2.1; simp at this
  have hV'ne : negV V ≠ ∅ := fun h => hVne (Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
    have : -x ∈ negV V := ⟨x, hx, rfl⟩; rw [h] at this; exact this)
  have hESTD' : ESTD (negV V) = negE (ESTD V) := estdNegative V
  have hECTC' : ECTC (negV V) = negE (ECTC V) := ectcNegative V
  have hfanE'' : FAN 0 (negV V) (negE (ESTD V)) :=
    hESTD' ▸ ContraFan.contraveningFanTl _ (packingNegative hc.1) (ballAnnulusNegative hc.2.1) hV'ne
  have hECTCsub : ECTC V ⊆ ESTD V := by
    rintro _ ⟨u, w, rfl, hu, hw, hne, hdist⟩
    exact ⟨u, w, rfl, hu, hw, hne, by rw [hdist]; norm_num [ContraFan.two_h0]⟩
  have hfanC : FAN 0 V (ECTC V) := CTVTAQA hfanE hECTCsub
  have hfanC' : FAN 0 (negV V) (negE (ECTC V)) :=
    CTVTAQA hfanE'' (Set.image_mono hECTCsub)
  refine ⟨packingNegative hc.1, ballAnnulusNegative hc.2.1,
    scriptLNegative V ▸ hc.2.2.1,
    fun W hW hsub => scriptLNegative V ▸ hc.2.2.2.1 W hW hsub,
    by rw [Set.InjOn.ncard_image (f := fun v : V3 => -v) (fun _ _ _ _ h => negInj3 h)]; exact hc.2.2.2.2.1, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [hESTD']; exact surroundedNodeImageNeg hfanE hfanE'' (hc.2.2.2.2.2.1 v hv)
  · rintro _ ⟨v, hv, rfl⟩
    rcases hc.2.2.2.2.2.2 v hv with hs | hn2
    · exact Or.inl (hECTC' ▸ surroundedNodeImageNeg hfanC hfanC' hs)
    · exact Or.inr (by simpa [norm_neg] using hn2)

end Kepler.Assembly
