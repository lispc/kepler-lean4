module

public import Kepler.Text.Local.LocalFan.Localization
public import Kepler.Text.Local.LocalFan.WrgcvdrCizmrrh
public import Kepler.Text.Fan.TopologyFan

@[expose] public section

/-!
# Local Fan Orbit Kit and Plane Orientation (`local_lemmas.hl` Part 1)

Port of the foundational local-fan orbit, collinearity, coplanarity, and
cyclic-set orientation lemmas from Flyspeck `local/local_lemmas.hl`.
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-! ## Port support -/

theorem epsilonFixed {α : Type*} [Nonempty α] {p : α → Prop} {a : α} (hpa : p a)
    (huniq : ∀ y, p y → y = a) : Classical.epsilon p = a :=
  huniq _ (Classical.epsilon_spec ⟨a, hpa⟩)

theorem Affsign_convex {s t : Set V3} :
    Convex ℝ {v : V3 | Affsign (fun x : ℝ => 0 ≤ x) s t v} := by
  intro a ⟨f1, h1, hv1, hs1, hsum1⟩ b ⟨f2, h2, hv2, hs2, hsum2⟩ m n hm hn hmn
  have hEq : h1.toFinset = h2.toFinset := by ext w; simp
  refine ⟨fun w => m * f1 w + n * f2 w, h1, ?_, fun w hw => by nlinarith [hs1 w hw, hs2 w hw], ?_⟩
  · rw [hv1, hv2, ← hEq, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [smul_smul, smul_smul, ← add_smul]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, hEq, hsum2]; simpa

theorem collinear_triple_iff {x v u : V3} :
    Collinear ℝ ({x, v, u} : Set V3) ↔ u ∈ affineSpan ℝ ({x, v} : Set V3) ∨ x = v := by
  constructor
  · intro hcol
    rcases eq_or_ne x v with rfl | hxv
    · exact Or.inr rfl
    · obtain ⟨p₀, r, hr⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
      obtain ⟨a, ha⟩ := hr x (by simp)
      obtain ⟨b, hb⟩ := hr v (by simp)
      obtain ⟨c, hc⟩ := hr u (by simp)
      simp only [vadd_eq_add] at ha hb hc
      have hba : b - a ≠ 0 := fun h0 => hxv (by rw [ha, hb, sub_eq_zero.mp h0])
      refine Or.inl (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(c - a) / (b - a), ?_⟩)
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        show v - x = (b - a) • r by rw [hb, ha]; module, smul_smul, div_mul_cancel₀ _ hba, ha, hc]
      module
  · rintro (hmem | rfl)
    · exact (collinear_insert_of_mem_affineSpan_pair (p₁ := u) (p₂ := x) (p₃ := v) hmem).subset
        (by intro z hz; simp at hz ⊢; tauto)
    · simpa using collinear_pair ℝ x u

/-! ## Local-fan structure kit and FAN darts -/

theorem la5_FAN_of_localFan (h : localFan_p2 V E FF) : FAN 0 V E := by
  obtain ⟨-, -, -, -, -, hfan, -, -⟩ := h; exact hfan

theorem la5_FF_subset_darts (h : localFan_p2 V E FF) : FF ⊆ dartsOfHyp_p2 E V := by
  obtain ⟨HS, hd, -, -, -, -, ⟨x, hx, hFx⟩, -⟩ := h
  exact hFx ▸ hd ▸ HS.face_subset_darts hx

theorem la5_dart_mem_V (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dartsOfHyp_p2 E V) :
    d.1 ∈ V ∧ d.2 ∈ V := by
  rcases hd with ho | hs
  · have hsub : ({d.1, d.2} : Set V3) ⊆ V := (Set.subset_sUnion_of_mem ho).trans hfan.1
    exact ⟨hsub (by simp), hsub (by simp)⟩
  · exact ⟨hs.2.1, hs.1 ▸ hs.2.1⟩

theorem LOCAL_FAN_IMP_IN_V (h : localFan_p2 V E FF) {d1 d2 : V3 × V3}
    (hd1 : d1 ∈ FF) (hd2 : d2 ∈ FF) :
    d1.1 ∈ V ∧ d1.2 ∈ V ∧ d2.1 ∈ V ∧ d2.2 ∈ V :=
  let e1 := la5_dart_mem_V (la5_FAN_of_localFan h) (la5_FF_subset_darts h hd1)
  let e2 := la5_dart_mem_V (la5_FAN_of_localFan h) (la5_FF_subset_darts h hd2)
  ⟨e1.1, e1.2, e2.1, e2.2⟩

theorem LOCAL_FAN_RHO_NODE_PROS (h : localFan_p2 V E FF) :
    (∀ x ∈ V, (x, rhoNode1_p2 FF x) ∈ FF) ∧ ∀ x ∈ FF, x = (x.1, rhoNode1_p2 FF x.1) := by
  obtain ⟨hmap, hinj, hsurj⟩ := WRGCVDR_BIJ h
  have hleft : ∀ x ∈ V, (x, rhoNode1_p2 FF x) ∈ FF := fun x hx => by
    obtain ⟨d, hd, hfd⟩ := hsurj hx
    have hdeq : (x, d.2) = d := Prod.ext hfd.symm rfl
    exact Classical.epsilon_spec (p := fun w => (x, w) ∈ FF) ⟨d.2, hdeq.symm ▸ hd⟩
  exact ⟨hleft, fun d hd => (hinj (hleft d.1 (hmap hd)) hd rfl).symm⟩

theorem ORTHONORMAL_CYCLIC {x y : V3} {U : Set V3} (hxy : ¬(x = y)) (hfin : U.Finite)
    (hdot : ∀ u1 ∈ U, ∀ u2 ∈ U, (u1 - u2) ⬝ᵥ (x - y) = 0)
    (hinter : U ∩ affineSpan ℝ ({x, y} : Set V3) = ∅) :
    cyclicSet_p3 U x y := by
  refine ⟨hxy, hfin, fun p hp q hq h hpq => ?_, hinter⟩
  have hnorm : ((x - y : V3) : Fin 3 → ℝ) ⬝ᵥ ((x - y : V3) : Fin 3 → ℝ) ≠ 0 := fun h0 =>
    hxy (sub_eq_zero.mp (WithLp.ofLp_injective 2 (dotProduct_self_eq_zero.mp h0)))
  have h1 : (p - q) ⬝ᵥ (x - y) = 0 := hdot p hp q hq
  rw [hpq, WithLp.ofLp_smul 2, dotProduct_comm, dotProduct_smul, smul_eq_mul] at h1
  have h0 : h = 0 := (mul_eq_zero.mp h1).resolve_right hnorm
  simpa [h0, sub_eq_zero] using hpq

private theorem graph_not_singleton {z : V3} (hgraph : Graph E) : ({z} : Set V3) ∉ E := by
  intro hz
  obtain ⟨hf, hc⟩ := hgraph _ hz
  have h1 : hf.toFinset = {z} := by ext; simp
  rw [h1] at hc; simp at hc

theorem FAN_SINGLETON_V_DARTS {v : V3} (hfan : FAN 0 V E) (hV : V = {v}) :
    dartsOfHyp_p2 E V = ({(v, v)} : Set (V3 × V3)) := by
  have hEE : EE_p2 v E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw => by
    have hwV : w ∈ V := (Set.subset_sUnion_of_mem hw).trans hfan.1 (by simp)
    have hwv : w = v := by simpa [hV] using hwV
    have hw' : ({v, w} : Set V3) ∈ E := hw
    exact graph_not_singleton hfan.2.1 (by simpa [hwv] using hw')
  ext d; constructor
  · intro hd
    have ⟨h1, h2⟩ := la5_dart_mem_V hfan hd
    rw [hV] at h1 h2
    exact Prod.ext h1 h2
  · rintro rfl; exact Or.inr ⟨rfl, by simp [hV], hEE⟩

theorem FAN_IN_DARTS_FST_EQ_SND_SELF_PAIRS (hfan : FAN 0 V E) {y : V3 × V3}
    (hy : y ∈ dartsOfHyp_p2 E V) : (y.1 = y.2 ↔ y ∈ selfPairs_p2 E V) :=
  ⟨fun h => hy.elim (fun ho =>
    let ho' : ({y.1, y.2} : Set V3) ∈ E := ho
    (graph_not_singleton hfan.2.1 (by simpa [h] using ho')).elim) id,
   fun h => h.1⟩

theorem FAN_FST_EQ_SND_SUPPER_EQ (hfan : FAN 0 V E) {y : V3 × V3} (hy : y.1 = y.2) :
    eeOfHyp_p2 0 V E y = y ∧ nnOfHyp_p2 0 V E y = y ∧ ffOfHyp_p2 0 V E y = y := by
  obtain ⟨y1, y2⟩ := y; dsimp at hy; subst hy
  by_cases hd : (y1, y1) ∈ dartsOfHyp_p2 E V
  · have h1 : EE_p2 y1 E = ∅ := ((FAN_IN_DARTS_FST_EQ_SND_SELF_PAIRS hfan hd).mp rfl).2.2
    simp [eeOfHyp_p2, nnOfHyp_p2, ffOfHyp_p2, hd, h1, azimCycle_p2, ivsAzimCycle_p2]
  · simp [eeOfHyp_p2, nnOfHyp_p2, ffOfHyp_p2, hd]

private theorem la5_not_face_card_one (h : localFan_p2 V E FF) (h1 : FF.ncard = 1) : False := by
  have hsub0 := la5_FF_subset_darts h
  obtain ⟨HS, hd, -, h3, h4, hfan, ⟨x, hx, hFx⟩, hdih⟩ := h
  have hsub : FF ⊆ (↑HS.darts : Set (V3 × V3)) := hd ▸ hsub0
  obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp h1
  have hcard2 : HS.darts.card = 2 := by rw [hdih.1]; simp
  have heD : e ∈ (↑HS.darts : Set (V3 × V3)) := hsub rfl
  have hmem : e ∈ dartsOfHyp_p2 E V := hd ▸ heD
  obtain ⟨m, hm⟩ : e ∈ HS.face x := hFx ▸ Set.mem_singleton e
  rcases eq_or_ne e.1 e.2 with hself | hne2
  · have hfixF : (HS.faceMap : V3 × V3 → V3 × V3) e = e :=
      h4 ▸ (FAN_FST_EQ_SND_SUPPER_EQ hfan hself).2.2
    have hfixN : (HS.nodeMap : V3 × V3 → V3 × V3) e = e :=
      h3 ▸ (FAN_FST_EQ_SND_SUPPER_EQ hfan hself).2.1
    have hfaceE1 : HS.face e = {e} := orbitMap_eq_singleton hfixF
    have hunion := hdih.2.1 e heD
    rw [hfaceE1, Set.image_singleton, hfixN, Set.union_self] at hunion
    rw [← Set.ncard_coe_finset, hunion] at hcard2; simp at hcard2
  · have hfixed : (HS.faceMap : V3 × V3 → V3 × V3) e = e := by
      have : (HS.faceMap : V3 × V3 → V3 × V3) e ∈ HS.face x :=
        ⟨m + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hm]⟩
      simpa [← hFx] using this
    rw [h4] at hfixed
    have hff := congrArg Prod.fst hfixed
    simp only [ffOfHyp_p2, hd ▸ heD, ↓reduceIte] at hff
    exact hne2 hff.symm

private theorem la5_face_singleton_of_mem_self {d : V3 × V3} (h : localFan_p2 V E FF)
    (hdF : d ∈ FF) (hself : d.1 = d.2) : FF = {d} := by
  obtain ⟨HS, -, -, -, h4, hfan, ⟨x, -, hFx⟩, -⟩ := h
  have hfixD : (HS.faceMap : V3 × V3 → V3 × V3) d = d :=
    h4 ▸ (FAN_FST_EQ_SND_SUPPER_EQ hfan hself).2.2
  have hpow : ∀ n : ℕ, ((HS.faceMap : Equiv.Perm (V3 × V3)) ^ n) d = d := fun n => by
    induction n with
    | zero => rfl
    | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, hfixD, ih]
  obtain ⟨m, hm⟩ : d ∈ HS.face x := hFx ▸ hdF
  have hxd : x = d := Equiv.injective (HS.faceMap ^ m) (hm.trans (hpow m).symm)
  rw [hFx, hxd]
  exact orbitMap_eq_singleton hfixD

theorem la5_toLp_eq_zero {f : Fin 3 → ℝ} : (WithLp.toLp 2 f : V3) = 0 ↔ f = 0 :=
  ⟨fun h => by simpa using congrArg (fun w : V3 => (w : Fin 3 → ℝ)) h, fun h => h ▸ rfl⟩

theorem la5_coe_smul (t : ℝ) (a : V3) :
    ((t • a : V3) : Fin 3 → ℝ) = t • ((a : V3) : Fin 3 → ℝ) := rfl

private theorem la5_range3 {p q r : V3} :
    (Set.range ![p, q, r] : Set V3) = ({p, q, r} : Set V3) := by
  ext w; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

theorem COLLINEAR_CROSS_0 {x y z : V3} :
    Collinear ℝ ({x, y, z} : Set V3) ↔
      (WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
        ((z - x : V3) : Fin 3 → ℝ)) : V3) = 0 := by
  constructor
  · intro hcol
    rcases collinear_triple_iff.mp hcol with hmem | rfl
    · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
      have hz : ((z - x : V3) : Fin 3 → ℝ) = t • ((y - x : V3) : Fin 3 → ℝ) :=
        congrArg (fun w : V3 => (w : Fin 3 → ℝ)) (by rw [← ht]; simp [AffineMap.lineMap_apply])
      rw [hz, map_smul, cross_self, smul_zero]; exact la5_toLp_eq_zero.mpr rfl
    · simp
  · intro h0
    rcases eq_or_ne x y with rfl | hxy
    · exact collinear_triple_iff.mpr (Or.inr rfl)
    · refine collinear_triple_iff.mpr (Or.inl (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ?_))
      have hvy : ((y - x : V3) : Fin 3 → ℝ) ≠ 0 := fun h =>
        hxy (sub_eq_zero.mp (WithLp.ofLp_injective 2 h)).symm
      have hLI : ¬ LinearIndependent ℝ ![((y - x : V3) : Fin 3 → ℝ), ((z - x : V3) : Fin 3 → ℝ)] :=
        crossProduct_ne_zero_iff_linearIndependent.not.mp (not_not.mpr (la5_toLp_eq_zero.mp h0))
      have hdep : ∃ a : ℝ, ((z - x : V3) : Fin 3 → ℝ) = a • ((y - x : V3) : Fin 3 → ℝ) := by
        by_contra hdep; push Not at hdep
        exact hLI ((LinearIndependent.pair_iff' hvy).mpr fun a hne => hdep a hne.symm)
      obtain ⟨a, ha⟩ := hdep
      refine ⟨a, ?_⟩
      have hz2 : (z : V3) - x = a • ((y : V3) - x) := WithLp.ofLp_injective 2 ha
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← hz2]; abel

theorem DET_CROSS (x y z : V3) :
    Matrix.det (Matrix.of fun i j => (![x, y, z] : Fin 3 → V3) i j) =
      (crossProduct ((x : V3) : Fin 3 → ℝ) ((y : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((z : V3) : Fin 3 → ℝ) := by
  rw [dotProduct_comm, triple_product_permutation]
  exact (triple_product_eq_det _ _ _).symm

private theorem la5_notcollinear_li {x y z : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3)) :
    LinearIndependent ℝ ![((y - x : V3) : Fin 3 → ℝ), ((z - x : V3) : Fin 3 → ℝ)] :=
  crossProduct_ne_zero_iff_linearIndependent.mp fun h =>
    hcol (COLLINEAR_CROSS_0.mpr (la5_toLp_eq_zero.mpr h))

theorem la5_coplanar_diff_span {x y z t : V3}
    (hcop : Coplanar ({x, y, z, t} : Set V3)) (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3)) :
    (t - x : V3) ∈ Submodule.span ℝ ({y - x, z - x} : Set V3) := by
  have hLI := la5_notcollinear_li hcol
  obtain ⟨u, v, w, hsub⟩ := hcop
  have hxK : x ∈ (affineSpan ℝ ({u, v, w} : Set V3) : Set V3) := hsub (by simp)
  have hLIV3 : LinearIndependent ℝ ![(y - x : V3), (z - x : V3)] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    exact Fintype.linearIndependent_iff.mp hLI g
      (by simpa using congrArg (fun q : V3 => (q : Fin 3 → ℝ)) hg) i
  have hset : (Set.range ![y - x, z - x] : Set V3) = ({y - x, z - x} : Set V3) := by
    ext s; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hf2 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![y - x, z - x] : Set V3)) = 2 := by
    simpa using finrank_span_eq_card (R := ℝ) (M := V3) hLIV3
  have hfrK : Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction ≤ 2 := by
    rw [direction_affineSpan, ← la5_range3]; exact finrank_vectorSpan_range_le ℝ ![u, v, w] (by norm_num)
  have : FiniteDimensional ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction :=
    finite_direction_affineSpan_of_finite ℝ (Set.toFinite _)
  have hle : Submodule.span ℝ (Set.range ![y - x, z - x] : Set V3) ≤
      (affineSpan ℝ ({u, v, w} : Set V3)).direction := by
    rw [Submodule.span_le, hset]; rintro s (rfl | rfl) <;>
      exact AffineSubspace.vsub_mem_direction (hsub (by simp)) hxK
  have hEq : Submodule.span ℝ ({y - x, z - x} : Set V3) =
      (affineSpan ℝ ({u, v, w} : Set V3)).direction := by
    rw [← hset]
    exact Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (hfrK.trans hf2.ge))
  exact hEq ▸ AffineSubspace.vsub_mem_direction (hsub (by simp)) hxK

theorem COPLANAR_IFF_CROSS_DOT {x y z t : V3} :
    Coplanar ({x, y, z, t} : Set V3) ↔
      (WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
        ((z - x : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (t - x) = 0 := by
  set u : Fin 3 → ℝ := ((y - x : V3) : Fin 3 → ℝ)
  set v : Fin 3 → ℝ := ((z - x : V3) : Fin 3 → ℝ)
  set n : Fin 3 → ℝ := crossProduct u v
  constructor
  · intro hcop
    by_cases hcol : Collinear ℝ ({x, y, z} : Set V3)
    · rw [COLLINEAR_CROSS_0.mp hcol]; simp
    · obtain ⟨a, b, hrab⟩ := Submodule.mem_span_pair.mp (la5_coplanar_diff_span hcop hcol)
      have hrabPi : ((t - x : V3) : Fin 3 → ℝ) = a • u + b • v :=
        (congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hrab).symm
      change n ⬝ᵥ ((t - x : V3) : Fin 3 → ℝ) = 0
      rw [hrabPi, dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_comm n u, dot_self_cross, dotProduct_comm n v, dot_cross_self]
      simp
  · intro h0
    by_cases hcol : Collinear ℝ ({x, y, z} : Set V3)
    · rcases eq_or_ne x y with rfl | hxy
      · exact ⟨x, z, t, fun s hs => by rcases hs with rfl | rfl | rfl | rfl <;> exact mem_affineSpan _ (by simp)⟩
      · have hzmem := (collinear_triple_iff.mp hcol).resolve_right hxy
        refine ⟨x, y, t, fun s hs => ?_⟩
        rcases hs with rfl | rfl | rfl | rfl
        · exact mem_affineSpan _ (by simp)
        · exact mem_affineSpan _ (by simp)
        · exact affineSpan_mono ℝ (by intro p hp; simp at hp ⊢; tauto) hzmem
        · exact mem_affineSpan _ (by simp)
    · have hLI2 := la5_notcollinear_li hcol
      have hncross : n ≠ 0 := fun hc => hcol (COLLINEAR_CROSS_0.mpr (la5_toLp_eq_zero.mpr hc))
      have hnnpos : 0 < n ⬝ᵥ n := (dot_self_pos_iff _).mpr hncross
      have hLI3 : LinearIndependent ℝ ![u, v, n] := by
        rw [Fintype.linearIndependent_iff]; intro g hg i
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
        have hd : (g 0 • u + g 1 • v + g 2 • n) ⬝ᵥ n = 0 := by rw [hg, zero_dotProduct]
        simp only [add_dotProduct, smul_dotProduct, n, dot_self_cross, dot_cross_self,
          smul_eq_mul, mul_zero, add_zero, zero_add] at hd
        have hgn : g 2 = 0 := (mul_eq_zero.mp hd).resolve_right hnnpos.ne'
        rw [hgn, zero_smul, add_zero] at hg
        have hsum2 : (∑ j : Fin 2, g j.castSucc • (![u, v] : Fin 2 → (Fin 3 → ℝ)) j) = 0 := by
          simpa using hg
        fin_cases i
        · exact Fintype.linearIndependent_iff.mp hLI2 _ hsum2 0
        · exact Fintype.linearIndependent_iff.mp hLI2 _ hsum2 1
        · exact hgn
      let b := basisOfLinearIndependentOfCardEqFinrank hLI3 (by simp)
      have hcoe : ⇑b = ![u, v, n] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
      have hdecomp : ((t - x : V3) : Fin 3 → ℝ) =
          b.repr ((t - x : V3) : Fin 3 → ℝ) 0 • u + b.repr ((t - x : V3) : Fin 3 → ℝ) 1 • v +
          b.repr ((t - x : V3) : Fin 3 → ℝ) 2 • n := by
        have := (b.sum_repr ((t - x : V3) : Fin 3 → ℝ)).symm
        rw [hcoe] at this; simpa [Fin.sum_univ_three] using this
      have hc0 : b.repr ((t - x : V3) : Fin 3 → ℝ) 2 = 0 := by
        have h1 : n ⬝ᵥ ((t - x : V3) : Fin 3 → ℝ) = 0 := h0
        rw [hdecomp, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
          dotProduct_smul, dotProduct_comm n u, dot_self_cross, dotProduct_comm n v,
          dot_cross_self] at h1
        exact (mul_eq_zero.mp (by simpa using h1)).resolve_right hnnpos.ne'
      rw [hc0, zero_smul, add_zero] at hdecomp
      refine ⟨x, y, z, fun s hs => ?_⟩
      rcases hs with rfl | rfl | rfl | hs
      · exact mem_affineSpan _ (by simp)
      · exact mem_affineSpan _ (by simp)
      · exact mem_affineSpan _ (by simp)
      · rw [Set.mem_singleton_iff.mp hs]
        have htx : (t : V3) - x =
            b.repr ((t - x : V3) : Fin 3 → ℝ) 0 • (y - x) +
            b.repr ((t - x : V3) : Fin 3 → ℝ) 1 • (z - x) := WithLp.ofLp_injective 2 hdecomp
        rw [show t = (b.repr ((t - x : V3) : Fin 3 → ℝ) 0 • (y - x) +
            b.repr ((t - x : V3) : Fin 3 → ℝ) 1 • (z - x)) + x by rw [← htx]; abel]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.add_mem _
            (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
              (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp))))
            (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
              (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp)))))
          (mem_affineSpan _ (by simp))

theorem CROSS_DOT_COPLANAR {x y z : V3} :
    (WithLp.toLp 2 (crossProduct ((x : V3) : Fin 3 → ℝ)
      ((y : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ z = 0 ↔
      Coplanar ({0, x, y, z} : Set V3) := by
  simpa [sub_zero] using (COPLANAR_IFF_CROSS_DOT (x := (0:V3)) (y := x) (z := y) (t := z)).symm

theorem SUBSET_NOT_COLLINEAR_AFFINE_HULL_EQ {a b c x y z : V3}
    (hsub : ({a, b, c} : Set V3) ⊆ affineSpan ℝ ({x, y, z} : Set V3))
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set V3)) :
    affineSpan ℝ ({x, y, z} : Set V3) = affineSpan ℝ ({a, b, c} : Set V3) := by
  have hAK : affineSpan ℝ ({a, b, c} : Set V3) ≤ affineSpan ℝ ({x, y, z} : Set V3) :=
    affineSpan_le.mpr hsub
  have : FiniteDimensional ℝ (affineSpan ℝ ({a, b, c} : Set V3)).direction :=
    finite_direction_affineSpan_of_finite ℝ (Set.toFinite _)
  have : FiniteDimensional ℝ (affineSpan ℝ ({x, y, z} : Set V3)).direction :=
    finite_direction_affineSpan_of_finite ℝ (Set.toFinite _)
  have hfdA2 : Module.finrank ℝ (affineSpan ℝ ({a, b, c} : Set V3)).direction = 2 := by
    rw [direction_affineSpan, ← la5_range3]
    exact (affineIndependent_iff_not_collinear_set.mpr hcol).finrank_vectorSpan (by norm_num)
  have hfdK2 : Module.finrank ℝ (affineSpan ℝ ({x, y, z} : Set V3)).direction ≤ 2 := by
    rw [direction_affineSpan, ← la5_range3]
    exact finrank_vectorSpan_range_le ℝ ![x, y, z] (by norm_num)
  have hdirEq := Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hAK)
    (le_antisymm (Submodule.finrank_mono (AffineSubspace.direction_le hAK)) (hfdK2.trans hfdA2.ge))
  exact (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdirEq
    (by rw [affineSpan_nonempty]; exact ⟨a, by simp⟩) hAK).symm

theorem THREE_NOT_COLL_DETER_PLANE {P : Set V3} {a b c : V3} (hP : plane_p2 P)
    (hsub : ({a, b, c} : Set V3) ⊆ P) (hcol : ¬ Collinear ℝ ({a, b, c} : Set V3)) :
    affineSpan ℝ ({a, b, c} : Set V3) = P := by
  obtain ⟨u, v, w, -, hPdef⟩ := hP
  rw [hPdef]
  exact congrArg (fun S : AffineSubspace ℝ V3 => (S : Set V3))
    (SUBSET_NOT_COLLINEAR_AFFINE_HULL_EQ (by rwa [← hPdef]) hcol).symm

theorem LOCAL_FAN_NOT_V_SING (h : localFan_p2 V E FF) : ¬ ∃ v : V3, V = {v} := by
  rintro ⟨v, rfl⟩
  obtain ⟨HS, hd, -, -, -, hfan, -, hdih⟩ := h
  have hcard : HS.darts.card = 1 := by
    rw [← Set.ncard_coe_finset, hd, FAN_SINGLETON_V_DARTS hfan rfl]; simp
  rw [hdih.1] at hcard; omega

theorem LOCAL_FAN_NOT_SING_FF (h : localFan_p2 V E FF) : ¬ ∃ x : V3 × V3, FF = {x} := by
  rintro ⟨d, rfl⟩; exact la5_not_face_card_one h (by simp)

theorem LOCAL_FAN_IN_FF_DISTINCT (h : localFan_p2 V E FF) {d : V3 × V3} (hd : d ∈ FF) :
    d.1 ≠ d.2 := fun hself =>
  la5_not_face_card_one h (by rw [la5_face_singleton_of_mem_self h hd hself]; simp)

theorem LOCAL_FAN_IN_FF_IN_ORD_PAIRS (h : localFan_p2 V E FF) {d : V3 × V3} (hd : d ∈ FF) :
    d ∈ ordPairs_p2 E :=
  (la5_FF_subset_darts h hd).elim id fun hs =>
    absurd ((FAN_IN_DARTS_FST_EQ_SND_SELF_PAIRS (la5_FAN_of_localFan h)
      (la5_FF_subset_darts h hd)).mpr hs) (LOCAL_FAN_IN_FF_DISTINCT h hd)

theorem LOCAL_FAN_IN_FF_NOT_COLLINEAR (h : localFan_p2 V E FF) {d : V3 × V3} (hd : d ∈ FF) :
    ¬ Collinear ℝ ({0, d.1, d.2} : Set V3) :=
  (la5_FAN_of_localFan h).2.2.2.2.1 _ (LOCAL_FAN_IN_FF_IN_ORD_PAIRS h hd)

theorem LOCAL_FAN_CHARACTER_OF_RHO_NODE (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    rhoNode1_p2 FF v ≠ v ∧ (v, rhoNode1_p2 FF v) ∈ ordPairs_p2 E ∧
      ¬ Collinear ℝ ({0, v, rhoNode1_p2 FF v} : Set V3) := by
  have hdart : (v, rhoNode1_p2 FF v) ∈ FF := (LOCAL_FAN_RHO_NODE_PROS h).1 v hv
  refine ⟨fun hcon => LOCAL_FAN_IN_FF_DISTINCT h hdart hcon.symm,
    LOCAL_FAN_IN_FF_IN_ORD_PAIRS h hdart, ?_⟩
  have hnc : ¬ Collinear ℝ ({0, (v, rhoNode1_p2 FF v).1, (v, rhoNode1_p2 FF v).2} : Set V3) :=
    LOCAL_FAN_IN_FF_NOT_COLLINEAR h hdart
  exact hnc

theorem graph2 (E : Set (Set V3)) : Graph E ↔ ∀ e ∈ E, e.Finite ∧ e.ncard = 2 :=
  ⟨fun h e he => let ⟨hf, hc⟩ := h e he; ⟨hf, by rwa [Set.ncard_eq_toFinset_card e hf]⟩,
   fun h e he => let ⟨hf, hc⟩ := h e he; ⟨hf, by rwa [← Set.ncard_eq_toFinset_card e hf]⟩⟩

theorem GRAPH_WITH_SET2 (h : Graph E) : ∀ a b : V3, ({a, b} : Set V3) ∈ E → a ≠ b :=
  fun a b he h0 => graph_not_singleton h (by simpa [h0] using he)

theorem FAN_V_TWO_ELMS_IN_E_DARTS2 {v1 v2 : V3} (hfan : FAN 0 V E)
    (hV : V = {v1, v2}) (he : ({v1, v2} : Set V3) ∈ E) :
    dartsOfHyp_p2 E V = ({(v1, v2), (v2, v1)} : Set (V3 × V3)) := by
  have hv2EE : v2 ∈ EE_p2 v1 E := he
  have hv1EE : v1 ∈ EE_p2 v2 E := by show ({v2, v1} : Set V3) ∈ E; rwa [Set.pair_comm]
  have hselfE : selfPairs_p2 E V = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp => by
    have hpE := hp.2.2
    rcases (by simpa [hV] using hp.2.1 : p.1 = v1 ∨ p.1 = v2) with h1 | h1
    · rw [h1] at hpE; rw [hpE] at hv2EE; exact hv2EE
    · rw [h1] at hpE; rw [hpE] at hv1EE; exact hv1EE
  have hord : ordPairs_p2 E = ({(v1, v2), (v2, v1)} : Set (V3 × V3)) := by
    ext ⟨a, b⟩; constructor
    · intro ho
      have hsub : ({a, b} : Set V3) ⊆ {v1, v2} := hV ▸ (Set.subset_sUnion_of_mem ho).trans hfan.1
      have hne : a ≠ b := GRAPH_WITH_SET2 hfan.2.1 a b ho
      have ha : a = v1 ∨ a = v2 := hsub (by simp)
      have hb : b = v1 ∨ b = v2 := hsub (by simp)
      rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp_all
    · rintro (h | h)
      · rw [Prod.mk.injEq] at h; rw [h.1, h.2]; exact he
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        rw [h.1, h.2]; show ({v2, v1} : Set V3) ∈ E; rwa [Set.pair_comm]
  change ordPairs_p2 E ∪ selfPairs_p2 E V = _
  rw [hselfE, Set.union_empty, hord]

theorem FAN_IN_E_DIFF (hfan : FAN 0 V E) : ∀ x y : V3, ({x, y} : Set V3) ∈ E → (x, y) ≠ (y, x) :=
  fun x y he h0 => GRAPH_WITH_SET2 hfan.2.1 x y he (Prod.mk.injEq .. ▸ h0).1

theorem LOCAL_FAN_NOT_TWO_V_IN_E (h : localFan_p2 V E FF) :
    ¬ ∃ v1 v2 : V3, V = {v1, v2} ∧ ({v1, v2} : Set V3) ∈ E := by
  have hkeep := h
  rintro ⟨v1, v2, rfl, he⟩
  obtain ⟨HS, hd, -, -, -, hfan, -, hdih⟩ := h
  have hne : v1 ≠ v2 := GRAPH_WITH_SET2 hfan.2.1 v1 v2 he
  have hcard : HS.darts.card = 2 := by
    rw [← Set.ncard_coe_finset, hd, FAN_V_TWO_ELMS_IN_E_DARTS2 hfan rfl he]; simp [hne]
  rw [hdih.1] at hcard; exact la5_not_face_card_one hkeep (by omega)

theorem LOCAL_FAN_ORBIT_MAP_V (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    orbitF_p2 (rhoNode1_p2 FF) v = V := WRGCVDR_ORBIT h v hv

theorem LOCAL_FAN_RHO_NODE_PROS2 (h : localFan_p2 V E FF) :
    (∀ x ∈ FF, x = (x.1, rhoNode1_p2 FF x.1)) ∧ ∀ x ∈ V, (x, rhoNode1_p2 FF x) ∈ FF :=
  ⟨(LOCAL_FAN_RHO_NODE_PROS h).2, (LOCAL_FAN_RHO_NODE_PROS h).1⟩

theorem FINTE_OF_N_FIRST_ELMS2 {α : Type*} (f : α → α) (x : α) (i : ℕ) :
    ({f^[n] x | n < i} : Set α).Finite :=
  (Set.finite_Iio i).image (fun n => f^[n] x)

theorem PLANE_AFFINE_HUL_INTER_P {P : Set V3} {x y z : V3} (hP : plane_p2 P)
    (hsub : ({x, y, z} : Set V3) ⊆ P) :
    ((affineSpan ℝ ({x, (WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
      ((z - x : V3) : Fin 3 → ℝ)) : V3) + x} : Set V3) : Set V3) ∩ P) = {x} := by
  obtain ⟨u0, v0, w0, -, hPdef⟩ := hP
  set c : V3 := WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ) ((z - x : V3) : Fin 3 → ℝ))
  ext q; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨haff, hqP⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (SetLike.mem_coe.mp haff)
    have hu : q - x = r • c := by
      rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
        add_sub_cancel_right]
    have hcop : Coplanar ({x, y, z, q} : Set V3) :=
      ⟨u0, v0, w0, fun a ha => hPdef.subset (by
        rcases ha with rfl | rfl | rfl | rfl
        · exact hsub (by simp)
        · exact hsub (by simp)
        · exact hsub (by simp)
        · exact hqP)⟩
    have hd0 : c ⬝ᵥ (q - x) = 0 := COPLANAR_IFF_CROSS_DOT.mp hcop
    have hd1 : r * ((c : Fin 3 → ℝ) ⬝ᵥ (c : Fin 3 → ℝ)) = 0 := by
      have huPi : ((q - x : V3) : Fin 3 → ℝ) = r • (c : Fin 3 → ℝ) :=
        congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hu
      change (c : Fin 3 → ℝ) ⬝ᵥ ((q - x : V3) : Fin 3 → ℝ) = 0 at hd0
      rw [huPi, dotProduct_smul, smul_eq_mul] at hd0; exact hd0
    rcases mul_eq_zero.mp hd1 with rfl | hcc
    · exact sub_eq_zero.mp (by simpa using hu)
    · have hc0 : c = 0 := WithLp.ofLp_injective 2 (dotProduct_self_eq_zero.mp hcc)
      exact sub_eq_zero.mp (by simpa [hc0] using hu)
  · rintro rfl
    exact ⟨mem_affineSpan _ (by simp), hsub (by simp)⟩

theorem FAN_IMP_V_DIFF {x : V3} (hfan : FAN x V E) : ∀ v ∈ V, v ≠ x :=
  fun _ hv he => hfan.2.2.2.1 (he ▸ hv)

theorem LOCAL_FAN_IMP_CYCLIC_SET (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3}
    (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U) {P : Set V3} (hP : plane_p2 P)
    (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    cyclicSet_p3 U 0 e := by
  have hchar := LOCAL_FAN_CHARACTER_OF_RHO_NODE h hv
  have horbit := LOCAL_FAN_ORBIT_MAP_V h hv
  have hfan := la5_FAN_of_localFan h
  have he0 : e ≠ 0 := fun hz =>
    hchar.2.2 (COLLINEAR_CROSS_0.mpr (by simpa [sub_zero, he] using hz))
  have hfin : U.Finite := hU ▸ (Set.finite_Iic l).image _
  have hdot : ∀ u ∈ U, (u : Fin 3 → ℝ) ⬝ᵥ (e : Fin 3 → ℝ) = 0 := by
    by_cases hl : l = 0
    · intro u hu
      obtain ⟨n, hn, rfl⟩ := hU.symm ▸ hu
      have : n = 0 := by omega
      subst this; rw [← he]; exact dot_self_cross _ _
    · intro u hu
      obtain ⟨a, b, c, -, hPdef⟩ := hP
      have hcop : Coplanar ({(0:V3), v, rhoNode1_p2 FF v, u} : Set V3) :=
        ⟨a, b, c, fun y hy => hPdef.subset (by
          rcases hy with rfl | rfl | rfl | rfl
          · exact h0
          · exact hsub (hU ▸ ⟨0, by omega, rfl⟩)
          · exact hsub (hU ▸ ⟨1, by omega, rfl⟩)
          · exact hsub hu)⟩
      have h2 := COPLANAR_IFF_CROSS_DOT.mp hcop
      rw [← he]; simpa [sub_zero, dotProduct_comm] using h2
  have hse : (e : Fin 3 → ℝ) ⬝ᵥ (e : Fin 3 → ℝ) ≠ 0 := fun hz =>
    he0 (WithLp.ofLp_injective 2 (dotProduct_self_eq_zero.mp hz))
  refine ORTHONORMAL_CYCLIC he0.symm hfin (fun u1 hu1 u2 hu2 => ?_) ?_
  · rw [WithLp.ofLp_zero 2, zero_sub, dotProduct_neg, WithLp.ofLp_sub 2, sub_dotProduct,
      hdot u1 hu1, hdot u2 hu2]
    ring
  · refine Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyU, hyA⟩ => ?_
    obtain ⟨n, -, rfl⟩ := hU.symm ▸ hyU
    have hyne : (rhoNode1_p2 FF)^[n] v ≠ 0 :=
      FAN_IMP_V_DIFF hfan _ (horbit ▸ ⟨n, rfl⟩)
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hyA
    have hye : (rhoNode1_p2 FF)^[n] v = t • e := by rw [← ht, AffineMap.lineMap_apply]; simp
    have h5 := hdot _ hyU
    rw [hye] at h5
    have ht0 : t = 0 := (mul_eq_zero.mp (by simpa [dotProduct_smul] using h5)).resolve_right hse
    exact hyne (by simpa [ht0] using hye)

theorem LOCAL_FAN_ITER_RHO_NODE_IN_V (h : localFan_p2 V E FF) {v : V3}
    (hv : v ∈ V) : ∀ i : ℕ, (rhoNode1_p2 FF)^[i] v ∈ V :=
  fun i => LOCAL_FAN_ORBIT_MAP_V h hv ▸ ⟨i, rfl⟩

theorem ORD2_ORBIT_MAP {α : Type*} {f : α → α} {x : α} (h : f (f x) = x) :
    orbitF_p2 f x = ({x, f x} : Set α) := by
  have hiter : ∀ n : ℕ, f^[n] x = x ∨ f^[n] x = f x := fun n => by
    induction n with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rcases ih with h1 | h1
      · exact Or.inr (by rw [Function.iterate_succ_apply', h1])
      · exact Or.inl (by rw [Function.iterate_succ_apply', h1, h])
  ext y; constructor
  · rintro ⟨n, rfl⟩; exact hiter n
  · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

theorem LOCAL_FAN_IMP_NOT_SEMI_IDE (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    rhoNode1_p2 FF (rhoNode1_p2 FF v) ≠ v := fun hcon =>
  LOCAL_FAN_NOT_TWO_V_IN_E h ⟨v, rhoNode1_p2 FF v,
    (ORD2_ORBIT_MAP hcon ▸ LOCAL_FAN_ORBIT_MAP_V h hv).symm,
    LOCAL_FAN_IN_FF_IN_ORD_PAIRS h ((LOCAL_FAN_RHO_NODE_PROS h).1 v hv)⟩

private theorem la5_pos_affSpan_origin {a b z : V3}
    (hz : z ∈ (affineSpan ℝ ({(0:V3), a, b} : Set V3) : Set V3)) :
    ∃ s t : ℝ, z = s • a + t • b := by
  have hle : affineSpan ℝ ({(0:V3), a, b} : Set V3) ≤
      (Submodule.span ℝ ({a, b} : Set V3)).toAffineSubspace :=
    affineSpan_le.mpr fun x hx => by
      rcases hx with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
  obtain ⟨s, t, hs⟩ := Submodule.mem_span_pair.mp (hle hz)
  exact ⟨s, t, hs.symm⟩

private theorem affGe_origin_empty_eq_zero {z : V3} (hz : z ∈ affGe ({(0:V3)} : Set V3) ∅) :
    z = 0 := by
  obtain ⟨f, hfin, hval, -, hsum⟩ := hz
  have hTs : hfin.toFinset = {0} := by ext; simp
  rw [hTs, Finset.sum_singleton] at hval hsum
  simpa [hsum] using hval

theorem RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ i : ℕ, i < l →
      0 < ((WithLp.toLp 2 (crossProduct
          (((rhoNode1_p2 FF)^[i] v : V3) : Fin 3 → ℝ)
          (((rhoNode1_p2 FF)^[i + 1] v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (e : V3)) := by
  have hmemV := LOCAL_FAN_ITER_RHO_NODE_IN_V h hv
  have hfan := la5_FAN_of_localFan h
  have hVne0 := FAN_IMP_V_DIFF hfan
  have hne0 : e ≠ 0 := fun hz => (LOCAL_FAN_CHARACTER_OF_RHO_NODE h hv).2.2
    (COLLINEAR_CROSS_0.mpr (by simpa [sub_zero, he] using hz))
  have hdotpos : 0 < (e : Fin 3 → ℝ) ⬝ᵥ (e : Fin 3 → ℝ) := (dot_self_pos_iff _).mpr
    (fun hz => hne0 (WithLp.ofLp_injective 2 hz))
  intro i
  induction i with
  | zero =>
    intro _
    show 0 < ((WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (e : V3))
    rw [he]; exact hdotpos
  | succ k ih =>
    intro hil
    set px : V3 := (rhoNode1_p2 FF)^[k] v
    set py : V3 := (rhoNode1_p2 FF)^[k + 1] v
    set pz : V3 := (rhoNode1_p2 FF)^[k + 2] v
    have hpyeq : rhoNode1_p2 FF px = py := (Function.iterate_succ_apply' _ k v).symm
    have hpzeq : rhoNode1_p2 FF py = pz := (Function.iterate_succ_apply' _ (k + 1) v).symm
    have hpx0 : px ≠ 0 := hVne0 px (hmemV k)
    have hpy0 : py ≠ 0 := hVne0 py (hmemV (k + 1))
    have hpz0 : pz ≠ 0 := hVne0 pz (hmemV (k + 2))
    have hch1 := LOCAL_FAN_CHARACTER_OF_RHO_NODE h (hmemV k)
    have hch2 := LOCAL_FAN_CHARACTER_OF_RHO_NODE h (hmemV (k + 1))
    rw [hpyeq] at hch1; rw [hpzeq] at hch2
    have hpxne2 : px ≠ pz := fun hcon =>
      LOCAL_FAN_IMP_NOT_SEMI_IDE h (hmemV k) (by rw [hpyeq, hpzeq]; exact hcon.symm)
    have hspan : affineSpan ℝ ({(0:V3), px, py} : Set V3) = P :=
      THREE_NOT_COLL_DETER_PLANE hP (fun z hz => by
        rcases hz with rfl | rfl | rfl
        · exact h0
        · exact hsub (hU ▸ ⟨k, by omega, rfl⟩)
        · exact hsub (hU ▸ ⟨k + 1, by omega, rfl⟩)) hch1.2.2
    have hpzP : pz ∈ (affineSpan ℝ ({(0:V3), px, py} : Set V3) : Set V3) := by
      rw [hspan]; exact hsub (by rw [← hU]; exact ⟨k + 2, by omega, rfl⟩)
    obtain ⟨s, w, hpzcombo⟩ := la5_pos_affSpan_origin hpzP
    have ihk : 0 < (crossProduct (px : Fin 3 → ℝ) (py : Fin 3 → ℝ)) ⬝ᵥ (e : Fin 3 → ℝ) :=
      ih (by omega)
    have hcross_eq : (crossProduct (py : Fin 3 → ℝ) (pz : Fin 3 → ℝ)) ⬝ᵥ (e : Fin 3 → ℝ) =
        (-s) * ((crossProduct (px : Fin 3 → ℝ) (py : Fin 3 → ℝ)) ⬝ᵥ (e : Fin 3 → ℝ)) := by
      rw [hpzcombo, WithLp.ofLp_add 2, WithLp.ofLp_smul 2, WithLp.ofLp_smul 2,
        map_add, map_smul, map_smul, add_dotProduct, smul_dotProduct, cross_self,
        smul_zero, zero_dotProduct, ← cross_anticomm (px : Fin 3 → ℝ) (py : Fin 3 → ℝ),
        neg_dotProduct]
      ring
    change 0 < (crossProduct (py : Fin 3 → ℝ) (pz : Fin 3 → ℝ)) ⬝ᵥ (e : Fin 3 → ℝ)
    rw [hcross_eq]
    have hsneg : s < 0 := by
      by_contra hsw; push Not at hsw
      by_cases hw : 0 ≤ w
      · have hdisj : Disjoint ({(0:V3)} : Set V3) {px, py} :=
          Set.disjoint_singleton_left.mpr (by simp [hpx0.symm, hpy0.symm])
        have hpzw : pz ∈ affGe {(0:V3)} {px, py} :=
          (mem_affGe_singleton_pair hdisj hch1.1.symm).mpr
            ⟨1 - s - w, s, w, hsw, hw, by ring, by simp [hpzcombo]⟩
        have hpzself : pz ∈ affGe {(0:V3)} {pz} :=
          (mem_affGe_singleton hpz0.symm).mpr ⟨0, 1, zero_le_one, by norm_num, by simp⟩
        have h7 := hfan.2.2.2.2.2 {px, py} (Set.mem_union_left _ hch1.2.1)
          {pz} (Set.mem_union_right _ ⟨pz, hmemV (k + 2), rfl⟩)
        have hemp : ({px, py} ∩ {pz} : Set V3) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun z ⟨h1, h2⟩ => by
            rcases h1 with rfl | rfl
            · exact hpxne2 h2
            · exact hch2.1 h2.symm
        exact hpz0 (affGe_origin_empty_eq_zero (hemp ▸ h7 ▸ ⟨hpzw, hpzself⟩))
      · have hdisj : Disjoint ({(0:V3)} : Set V3) {py, pz} :=
          Set.disjoint_singleton_left.mpr (by simp [hpy0.symm, hpz0.symm])
        have hspx1 : s • px ∈ affGe {(0:V3)} {py, pz} :=
          (mem_affGe_singleton_pair hdisj hch2.1.symm).mpr
            ⟨w, -w, 1, by linarith, zero_le_one, by ring, by simp [hpzcombo]⟩
        have hspx2 : s • px ∈ affGe {(0:V3)} {px} :=
          (mem_affGe_singleton hpx0.symm).mpr ⟨1 - s, s, hsw, by ring, by simp⟩
        have h7 := hfan.2.2.2.2.2 {py, pz} (Set.mem_union_left _ hch2.2.1)
          {px} (Set.mem_union_right _ ⟨px, hmemV k, rfl⟩)
        have hemp : ({py, pz} ∩ {px} : Set V3) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun z ⟨h1, h2⟩ => by
            rcases h1 with rfl | rfl
            · exact hch1.1 h2
            · exact hpxne2 h2.symm
        have hs0 : s = 0 := (smul_eq_zero.mp (affGe_origin_empty_eq_zero
          (hemp ▸ h7 ▸ ⟨hspx1, hspx2⟩))).resolve_right hpx0
        exact hch2.2.2 (collinear_triple_iff.mpr (Or.inl (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
          ⟨w, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, sub_zero, add_zero,
            hpzcombo, hs0, zero_smul, zero_add]⟩)))
    exact mul_pos (neg_pos.mpr hsneg) ihk

theorem AZIM_RANGE (v w w1 w2 : V3) :
    0 ≤ azim v w w1 w2 ∧ azim v w w1 w2 < 2 * Real.pi :=
  ⟨azim_nonneg v w w1 w2, azim_lt_two_pi v w w1 w2⟩

theorem PI_TO_TWO_PI_NEG_SIN : ∀ x : ℝ, Real.pi < x → x < 2 * Real.pi → Real.sin x < 0 := by
  intro x h1 h2
  have h3 := Real.sin_pos_of_pos_of_lt_pi (x := x - Real.pi) (by linarith) (by linarith)
  rw [show Real.sin x = -Real.sin (x - Real.pi) by rw [Real.sin_sub]; simp]
  linarith

theorem MIXED_PROD_POS_IMP_RANGE_AZIM {u v w : V3}
    (h1 : ¬ Collinear ℝ ({0, u, v} : Set V3))
    (h2 : ¬ Collinear ℝ ({0, u, w} : Set V3))
    (h3 : 0 < (WithLp.toLp 2 (crossProduct ((u : V3) : Fin 3 → ℝ)
      ((v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (w : V3)) :
    0 < azim 0 u v w ∧ azim 0 u v w < Real.pi := by
  obtain ⟨t, ht, hsin⟩ := JBDNJJB h1 h2
  have hpos : 0 < Real.sin (azim 0 u v w) := hsin ▸ mul_pos ht h3
  have hr := AZIM_RANGE 0 u v w
  have hne0 : azim 0 u v w ≠ 0 := fun h0 => by simp [h0] at hpos
  have hnepi : azim 0 u v w ≠ Real.pi := fun h0 => by simp [h0] at hpos
  refine ⟨lt_of_le_of_ne hr.1 hne0.symm, lt_of_not_ge fun hle => ?_⟩
  linarith [PI_TO_TWO_PI_NEG_SIN _ (lt_of_le_of_ne hle hnepi.symm) hr.2]

end Kepler.Text
