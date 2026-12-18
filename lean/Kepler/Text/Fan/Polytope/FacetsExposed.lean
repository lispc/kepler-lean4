module

public import Kepler.Text.Fan.Polytope.Polyhedron

/-!
# Kepler.Text.Fan.Polytope.FacetsExposed

Minimal halfspace slicing, explicit facet and face characterizations for
polyhedra, finiteness of faces/facets/extreme points, exposed faces, polytope
basics, collinear faces, and cones `affGe {z} s` over convex hulls.

HOL provenance: Flyspeck HOL Light Multivariate `polytope.ml` and `polyhedron.hl`.
-/

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Set Classical PolytopeInternal

/-! ## #12a Slice kit for the minimal halfspace representation -/

private theorem convex_of_minrep {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h}) :
    Convex ℝ s :=
  POLYHEDRON_IMP_CONVEX (POLYHEDRON_INTER_AFFINE.2 ⟨F, hF, hs,
    fun k hk => ⟨a k, b k, (hFprop k hk).1, (hFprop k hk).2⟩⟩)

private theorem isOpen_lt_dot_or (v : V3) (c : ℝ) (P : Prop) :
    IsOpen {y : V3 | v ⬝ᵥ y < c ∨ P} := by
  by_cases hP : P
  · rw [show {y : V3 | v ⬝ᵥ y < c ∨ P} = univ by ext y; simp [hP]]
    exact isOpen_univ
  · rw [show {y : V3 | v ⬝ᵥ y < c ∨ P} = {y : V3 | v ⬝ᵥ y < c} by ext y; simp [hP]]
    exact isOpen_lt (continuous_const.dotProduct (PiLp.continuous_ofLp 2 _)) continuous_const

private theorem mem_hF_le {F : Set (Set V3)} {a : Set V3 → V3} {b : Set V3 → ℝ}
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    {j : Set V3} (hjF : j ∈ F) {x : V3} (hx : x ∈ j) : a j ⬝ᵥ x ≤ b j := by
  rwa [(hFprop j hjF).2] at hx

private theorem tight_constraint_of_face {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    {c : Set V3} (hcf : FaceOf c s) (hcne : c ≠ ∅) (hcs : c ≠ s) :
    ∃ x ∈ intrinsicInterior ℝ c, ∃ j ∈ F,
      x ∈ c ∧ x ∈ s ∧ a j ⬝ᵥ x = b j := by
  have hrie := RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hcf.2.1 (Set.ne_empty_iff_nonempty.1 hcne)
  have hxc : x ∈ c := (mem_rint_iff.1 hx).1
  have hxs : x ∈ s := hcf.1 hxc
  have hxnot : x ∉ intrinsicInterior ℝ s :=
    Set.disjoint_left.1 (faceOf_disjoint_rinterior hcf hcs) hxc
  obtain ⟨j, hjF, hj⟩ : ∃ i ∈ F, ¬a i ⬝ᵥ x < b i := by
    by_contra hcon; push Not at hcon; exact hxnot (hrie ▸ ⟨hxs, hcon⟩)
  have hxj : a j ⬝ᵥ x ≤ b j := mem_hF_le hFprop hjF (Set.mem_sInter.1 (hs ▸ hxs).2 j hjF)
  exact ⟨x, hx, j, hjF, hxc, hxs, le_antisymm hxj (not_lt.1 hj)⟩

/-- For each constraint `h` of an irredundant representation there are points
of `s` strictly on both sides of the hyperplane `{a h ⬝ᵥ x = b h}`. -/
private theorem slice_sides {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    (hsne : s ≠ ∅) (h : Set V3) (hh : h ∈ F) :
    ∃ x z : V3, x ∈ s ∧ (∀ i ∈ F, a i ⬝ᵥ x < b i) ∧
      z ∈ (affineSpan ℝ s : Set V3) ∩ ⋂₀ (F \ {h}) ∧
      a h ⬝ᵥ x < b h ∧ b h < a h ⬝ᵥ z := by
  have hrie := RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior
    (convex_of_minrep a b hF hs hFprop) (Set.ne_empty_iff_nonempty.1 hsne)
  rw [hrie] at hx
  have hsdiff : F \ {h} ⊂ F :=
    Set.ssubset_iff_subset_ne.2 ⟨Set.sdiff_subset, fun hEq => (hEq ▸ hh).2 rfl⟩
  obtain ⟨-, z, hzT, hzs⟩ := Set.ssubset_iff_exists.1 (hmin _ hsdiff)
  have hzF : z ∉ ⋂₀ F := fun hz' => hzs (hs.symm ▸ ⟨hzT.1, hz'⟩)
  obtain ⟨i, hiF, hzi⟩ : ∃ i ∈ F, z ∉ i := by
    by_contra hcon; push Not at hcon; exact hzF (Set.mem_sInter.2 hcon)
  have hih : i = h := by
    by_contra hne; exact hzi (Set.mem_sInter.1 hzT.2 i ⟨hiF, hne⟩)
  have hzA : b h < a h ⬝ᵥ z := by
    have hkz : z ∉ h := hih ▸ hzi
    rw [(hFprop h hh).2] at hkz; exact not_le.1 hkz
  exact ⟨x, z, hx.1, hx.2, hzT, hx.2 h hh, hzA⟩

/-- The crossing point: `h` is tight and all other constraints are strict. -/
private theorem slice_cross {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    (hsne : s ≠ ∅) (h : Set V3) (hh : h ∈ F) :
    ∃ x : V3, x ∈ s ∧ a h ⬝ᵥ x = b h ∧
      (∀ i ∈ F, i ≠ h → a i ⬝ᵥ x < b i) ∧ x ∈ (affineSpan ℝ s : Set V3) := by
  obtain ⟨p, z, hps, hpstrict, hzs, hpl, hzg⟩ :=
    slice_sides a b hF hs hFprop hmin hsne h hh
  have hpaff : p ∈ (affineSpan ℝ s : Set V3) := subset_affineSpan ℝ s hps
  set t := (b h - a h ⬝ᵥ p) / (a h ⬝ᵥ z - a h ⬝ᵥ p)
  have htp : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have htden : t * (a h ⬝ᵥ z - a h ⬝ᵥ p) = b h - a h ⬝ᵥ p := div_mul_cancel₀ _ (by linarith)
  have hqdot : ∀ w : V3, w ⬝ᵥ (p + t • (z - p)) = w ⬝ᵥ p + t * (w ⬝ᵥ z - w ⬝ᵥ p) := fun w => by
    rw [dot_add, dot_smul, dot_sub]
  have hqeq : a h ⬝ᵥ (p + t • (z - p)) = b h := by
    rw [hqdot]; linarith
  have hqlt : ∀ i ∈ F, i ≠ h → a i ⬝ᵥ (p + t • (z - p)) < b i := fun i hi hih => by
    have hiz : a i ⬝ᵥ z ≤ b i := mem_hF_le hFprop hi (Set.mem_sInter.1 hzs.2 i ⟨hi, hih⟩)
    rw [hqdot]
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hiz (a i ⬝ᵥ p)) htp.le
    have := mul_lt_mul_of_pos_right ht1 (sub_pos.2 (hpstrict i hi))
    linarith
  have hqaff : p + t • (z - p) ∈ (affineSpan ℝ s : Set V3) := affineSpan_lineq hpaff hpaff hzs.1 t
  refine ⟨p + t • (z - p), ?_, hqeq, hqlt, hqaff⟩
  rw [hs]; refine ⟨hqaff, fun i hi => ?_⟩
  rw [(hFprop i hi).2]
  by_cases hih : i = h
  · exact le_of_eq (hih ▸ hqeq)
  · exact le_of_lt (hqlt i hi hih)

/-- The span of a nonempty hyperplane slice of `s` is the direction of `s`
killed by the slice's normal vector. -/
private theorem vectorSpan_slice {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    (hsne : s ≠ ∅) (h : Set V3) (hh : h ∈ F) :
    vectorSpan ℝ (s ∩ {x : V3 | a h ⬝ᵥ x = b h})
      = vectorSpan ℝ s ⊓ LinearMap.ker (dotRight (a h)) := by
  classical
  obtain ⟨x0, hx0s, hx0eq, hx0st, hx0aff⟩ := slice_cross a b hF hs hFprop hmin hsne h hh
  have : Finite F := hF
  refine le_antisymm (le_inf (vectorSpan_mono ℝ Set.inter_subset_left) ?_) ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro w ⟨p, hp, q, hq, rfl⟩
    change dotRight (a h) (p - q) = 0
    rw [LinearMap.map_sub]; exact sub_eq_zero.2 (hp.2.trans hq.2.symm)
  · intro w hw
    obtain ⟨hwW, hwK⟩ := Submodule.mem_inf.1 hw
    have hwK'' : a h ⬝ᵥ w = 0 := LinearMap.mem_ker.1 hwK
    set O : Set V3 := ⋂ i : F, {y : V3 | a i.1 ⬝ᵥ y < b i.1 ∨ i.1 = h}
    have hOopen : IsOpen O := isOpen_iInter_of_finite fun i => isOpen_lt_dot_or _ _ _
    have hx0O : x0 ∈ O := Set.mem_iInter.2 fun i =>
      if hih : i.1 = h then Or.inr hih else Or.inl (hx0st i.1 i.2 hih)
    obtain ⟨ε, hε0, hballO⟩ := Metric.isOpen_iff.1 hOopen x0 hx0O
    set t := ε / (2 * (‖w‖ + 1))
    have ht0 : 0 < t := div_pos hε0 (by positivity)
    have htball : dist (x0 + t • w) x0 < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have h1 : t * ‖w‖ ≤ t * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      have h2 : t * (‖w‖ + 1) = ε / 2 := by dsimp only [t]; field_simp
      linarith
    have hqA : x0 + t • w ∈ (affineSpan ℝ s : Set V3) := by
      rw [add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ t (direction_affineSpan ℝ s ▸ hwW)) hx0aff
    have hqH : a h ⬝ᵥ (x0 + t • w) = b h := by
      rw [dot_add, dot_smul, hx0eq, hwK'', mul_zero, add_zero]
    have hqs : x0 + t • w ∈ s := by
      rw [hs]; refine ⟨hqA, Set.mem_sInter.2 fun i hi => ?_⟩
      rw [(hFprop i hi).2]
      by_cases hih : i = h
      · exact le_of_eq (hih ▸ hqH)
      · exact le_of_lt ((Set.mem_iInter.1 (hballO htball) ⟨i, hi⟩).resolve_right hih)
    have hgen : (x0 + t • w - x0 : V3) ∈ vectorSpan ℝ (s ∩ {y : V3 | a h ⬝ᵥ y = b h}) :=
      Submodule.subset_span (Set.mem_vsub.2 ⟨x0 + t • w, ⟨hqs, hqH⟩, x0, ⟨hx0s, hx0eq⟩, rfl⟩)
    have hscale : w = t⁻¹ • (x0 + t • w - x0) := by
      rw [add_sub_cancel_left, inv_smul_smul₀ ht0.ne']
    rw [hscale]; exact Submodule.smul_mem _ _ hgen

/-- Codimension-one property: the hyperplane slice has affine dimension `affDim s - 1`. -/
private theorem affDim_slice {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    (hsne : s ≠ ∅) (h : Set V3) (hh : h ∈ F) :
    affDim (s ∩ {x : V3 | a h ⬝ᵥ x = b h}) = affDim s - 1 := by
  classical
  obtain ⟨x0, hx0s, hx0eq, -, -⟩ := slice_cross a b hF hs hFprop hmin hsne h hh
  have hune : s ∩ {x : V3 | a h ⬝ᵥ x = b h} ≠ ∅ :=
    Set.ne_empty_iff_nonempty.2 ⟨x0, hx0s, hx0eq⟩
  obtain ⟨p, z, hps, -, hzs, hpl, hzg⟩ := slice_sides a b hF hs hFprop hmin hsne h hh
  have hwW : z - p ∈ vectorSpan ℝ s :=
    direction_affineSpan ℝ s ▸ AffineSubspace.vsub_mem_direction hzs.1 (subset_affineSpan ℝ s hps)
  have hwne : dotRight (a h) (z - p) ≠ 0 := by
    show a h ⬝ᵥ (z - p) ≠ 0; rw [dot_sub]; linarith
  have hzp : (z - p : V3) ≠ 0 := fun hc => hwne (by simp [hc])
  have hsup : (vectorSpan ℝ s ⊓ LinearMap.ker (dotRight (a h))) ⊔ (ℝ ∙ (z - p)) =
      vectorSpan ℝ s := by
    refine le_antisymm (sup_le inf_le_left (Submodule.span_le.2 (Set.singleton_subset_iff.2 hwW))) ?_
    intro v hv
    set c := dotRight (a h) v / dotRight (a h) (z - p)
    refine Submodule.mem_sup.2 ⟨v - c • (z - p), ⟨Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hwW), ?_⟩,
      c • (z - p), Submodule.mem_span_singleton.2 ⟨c, rfl⟩, sub_add_cancel _ _⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.map_sub, LinearMap.map_smul, smul_eq_mul]
    dsimp only [c]; field_simp; ring
  have hinf : (vectorSpan ℝ s ⊓ LinearMap.ker (dotRight (a h))) ⊓ (ℝ ∙ (z - p)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨⟨-, hvK⟩, hvS⟩ := hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hvS
    have hker : c * dotRight (a h) (z - p) = 0 := by simpa using LinearMap.mem_ker.1 hvK
    rw [(mul_eq_zero.1 hker).resolve_right hwne, zero_smul]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ s ⊓ LinearMap.ker (dotRight (a h))) (ℝ ∙ (z - p))
  rw [hsup, hinf, finrank_bot, finrank_span_singleton hzp] at h1
  simp only [affDim, ite_eq_right hune, ite_eq_right hsne]
  rw [vectorSpan_slice a b hF hs hFprop hmin hsne h hh]
  omega

/-! ## #13 FACET_OF_POLYHEDRON_EXPLICIT (HOL polytope.ml:4718) -/

/-- HOL `FACET_OF_POLYHEDRON_EXPLICIT`: for a polyhedron given by an
irredundant halfspace representation, the facets are exactly the hyperplane
slices cut out by single constraints of the representation. -/
theorem FACET_OF_POLYHEDRON_EXPLICIT {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    (c : Set V3) :
    FacetOf c s ↔ ∃ h, h ∈ F ∧ c = s ∩ {x : V3 | a h ⬝ᵥ x = b h} := by
  classical
  constructor
  · rintro ⟨hface, hcne, hcdim⟩
    by_cases hse : s = ∅
    · exact absurd (faceOf_empty.1 (hse ▸ hface)) hcne
    have hconv := convex_of_minrep a b hF hs hFprop
    have hcs : c ≠ s := fun heq => by rw [heq] at hcdim; omega
    obtain ⟨x, hx, j, hjF, hxc, hxs, hjeq⟩ :=
      tight_constraint_of_face a b hF hs hFprop hmin hface hcne hcs
    have hcu : c ⊆ s ∩ {y : V3 | a j ⬝ᵥ y = b j} :=
      subset_of_faceOf (FACE_OF_POLYHEDRON_SLICE a b hF hs hFprop hmin j hjF)
        hface.1 (Set.not_disjoint_iff.2 ⟨x, ⟨hxs, hjeq⟩, hx⟩)
    have hun : s ∩ {y : V3 | a j ⬝ᵥ y = b j} ≠ ∅ :=
      Set.ne_empty_iff_nonempty.2 ⟨x, hxs, hjeq⟩
    have hfeq2 : Module.finrank ℝ (vectorSpan ℝ c) =
        Module.finrank ℝ (vectorSpan ℝ (s ∩ {y : V3 | a j ⬝ᵥ y = b j})) := by
      have h1 : affDim c = affDim (s ∩ {y : V3 | a j ⬝ᵥ y = b j}) :=
        hcdim.trans (affDim_slice a b hF hs hFprop hmin hse j hjF).symm
      simp only [affDim, ite_eq_right hcne, ite_eq_right hun] at h1
      exact_mod_cast h1
    have hveq : vectorSpan ℝ c = vectorSpan ℝ (s ∩ {y : V3 | a j ⬝ᵥ y = b j}) :=
      Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ hcu) hfeq2.symm.le
    have heq2 : affineSpan ℝ c = affineSpan ℝ (s ∩ {y : V3 | a j ⬝ᵥ y = b j}) :=
      AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
        (by rw [direction_affineSpan, direction_affineSpan, hveq])
        ⟨x, subset_affineSpan ℝ _ hxc⟩ (affineSpan_mono ℝ hcu)
    exact ⟨j, hjF, subset_antisymm hcu fun y hy =>
      faceOf_eq_affineInter hconv hface ⟨heq2 ▸ subset_affineSpan ℝ _ hy, hy.1⟩⟩
  · rintro ⟨j, hjF, rfl⟩
    by_cases hse : s = ∅
    · exfalso
      have hne0 : (∅ : Set (Set V3)) ⊂ F :=
        Set.ssubset_iff_subset_ne.2 ⟨Set.empty_subset _, fun h => Set.notMem_empty j (h ▸ hjF)⟩
      obtain ⟨-, w, hwT, -⟩ := Set.ssubset_iff_exists.1 (hmin _ hne0)
      rw [hse, AffineSubspace.span_empty, AffineSubspace.bot_coe] at hwT
      exact hwT.1
    obtain ⟨x0, hx0s, hx0eq, -, -⟩ := slice_cross a b hF hs hFprop hmin hse j hjF
    exact ⟨FACE_OF_POLYHEDRON_SLICE a b hF hs hFprop hmin j hjF,
      Set.ne_empty_iff_nonempty.2 ⟨x0, hx0s, hx0eq⟩,
      affDim_slice a b hF hs hFprop hmin hse j hjF⟩

/-! ## #14 FACE_OF_POLYHEDRON_SUBSET_EXPLICIT kit -/

/-- The intrinsic interior of a nonempty affine set is the set itself. -/
private theorem rint_affine {s : Set V3} (haff : (affineSpan ℝ s : Set V3) = s) :
    intrinsicInterior ℝ s = s :=
  Set.ext fun _ => ⟨fun h => (mem_rint_iff.1 h).1,
    fun hx => mem_rint_iff.2 ⟨hx, 1, one_pos, haff.symm ▸ Set.inter_subset_right⟩⟩

/-- The affine span of a set inside a hyperplane stays inside the hyperplane. -/
private theorem affineSpan_subset_hyperplane {t : Set V3} {a : V3} {b : ℝ}
    (hsub : t ⊆ {x : V3 | a ⬝ᵥ x = b}) (p : V3) (hp : a ⬝ᵥ p = b) :
    (affineSpan ℝ t : Set V3) ⊆ {x : V3 | a ⬝ᵥ x = b} := by
  have hT : affineSpan ℝ t ≤ AffineSubspace.mk' p (LinearMap.ker (dotRight a)) :=
    affineSpan_le.2 fun q hq => by
      refine SetLike.mem_coe.2 (AffineSubspace.mem_mk'.2 ?_)
      rw [vsub_eq_sub, LinearMap.mem_ker, LinearMap.map_sub]
      exact sub_eq_zero.2 ((hsub hq).trans hp.symm)
  intro q hq
  have h1 : a ⬝ᵥ (q - p) = 0 := AffineSubspace.mem_mk'.1 (hT hq)
  rw [dot_sub] at h1; show a ⬝ᵥ q = b; linarith

/-- The intersection of a finite nonempty family of faces of `s` is a face. -/
private theorem faceOf_sInter {s : Set V3} :
    ∀ G : Set (Set V3), G.Finite → (∀ u ∈ G, FaceOf u s) → G.Nonempty →
      FaceOf (⋂₀ G) s := by
  intro G hG
  refine Set.Finite.induction_on (motive := fun G _ => (∀ u ∈ G, FaceOf u s) → G.Nonempty →
      FaceOf (⋂₀ G) s) G hG (fun _ hne => absurd hne (by simp)) ?_
  intro u G' _ _ ih hmem _
  rw [Set.sInter_insert]
  by_cases hG'e : G' = ∅
  · subst hG'e; rw [Set.sInter_empty, Set.inter_univ]; exact hmem u (Set.mem_insert u ∅)
  · exact faceOf_inter (hmem u (Set.mem_insert u G'))
      (ih (fun v hv => hmem v (Set.mem_insert_of_mem _ hv)) (Set.ne_empty_iff_nonempty.1 hG'e))

/-- HOL `FACE_OF_POLYHEDRON_SUBSET_EXPLICIT` (polytope.ml:4986): every
nonempty proper face of `s` is contained in a hyperplane slice determined by
a single constraint of the irredundant representation. -/
theorem FACE_OF_POLYHEDRON_SUBSET_EXPLICIT {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    {c : Set V3} (hcf : FaceOf c s) (hcne : c ≠ ∅) (hcs : c ≠ s) :
    ∃ h, h ∈ F ∧ c ⊆ s ∩ {x : V3 | a h ⬝ᵥ x = b h} := by
  classical
  obtain ⟨x, hx, j, hjF, -, hxs, hjeq⟩ :=
    tight_constraint_of_face a b hF hs hFprop hmin hcf hcne hcs
  exact ⟨j, hjF, subset_of_faceOf (FACE_OF_POLYHEDRON_SLICE a b hF hs hFprop hmin j hjF)
    hcf.1 (Set.not_disjoint_iff.2 ⟨x, ⟨hxs, hjeq⟩, hx⟩)⟩

/-- HOL `FACE_OF_POLYHEDRON_EXPLICIT` (polytope.ml:5065): every nonempty
proper face of `s` is the intersection of the hyperplane slices (from the
irredundant representation) that contain it. -/
theorem FACE_OF_POLYHEDRON_EXPLICIT {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    {c : Set V3} (hcf : FaceOf c s) (hcne : c ≠ ∅) (hcs : c ≠ s) :
    c = ⋂₀ {u | ∃ h ∈ F, u = s ∩ {y : V3 | a h ⬝ᵥ y = b h} ∧
      c ⊆ s ∩ {y : V3 | a h ⬝ᵥ y = b h}} := by
  classical
  have : Finite F := hF
  obtain ⟨x, hx, j, hjF, hxc, hxs, hjeq⟩ :=
    tight_constraint_of_face a b hF hs hFprop hmin hcf hcne hcs
  set I : Set (Set V3) := {u | ∃ h ∈ F, u = s ∩ {y : V3 | a h ⬝ᵥ y = b h} ∧
    c ⊆ s ∩ {y : V3 | a h ⬝ᵥ y = b h}}
  set I' : Set (Set V3) := {u | ∃ h ∈ F, u = s ∩ {y : V3 | a h ⬝ᵥ y = b h} ∧
    x ∈ s ∩ {y : V3 | a h ⬝ᵥ y = b h}}
  have hIne : I'.Nonempty := ⟨_, j, hjF, rfl, hxs, hjeq⟩
  have hII' : I = I' := Set.ext fun u => by
    constructor
    · rintro ⟨h, hHF, rfl, hcsub⟩; exact ⟨h, hHF, rfl, hcsub hxc⟩
    · rintro ⟨h, hHF, rfl, hxT⟩
      exact ⟨h, hHF, rfl,
        subset_of_faceOf (FACE_OF_POLYHEDRON_SLICE a b hF hs hFprop hmin h hHF)
          hcf.1 (Set.not_disjoint_iff.2 ⟨x, hxT, hx⟩)⟩
  have hIfin : I'.Finite :=
    (hF.image fun h => s ∩ {y : V3 | a h ⬝ᵥ y = b h}).subset
      (by rintro _ ⟨h, hHF, rfl, -⟩; exact ⟨h, hHF, rfl⟩)
  have hfaceI : FaceOf (⋂₀ I') s := faceOf_sInter I' hIfin
    (by rintro _ ⟨h, hHF, rfl, -⟩; exact FACE_OF_POLYHEDRON_SLICE a b hF hs hFprop hmin h hHF) hIne
  have hxmI' : x ∈ ⋂₀ I' := by rintro _ ⟨_, _, rfl, hxT⟩; exact hxT
  set O : Set V3 := ⋂ i : F, {p : V3 | a i.1 ⬝ᵥ p < b i.1 ∨ a i.1 ⬝ᵥ x = b i.1}
  have hOopen : IsOpen O := isOpen_iInter_of_finite fun i => isOpen_lt_dot_or _ _ _
  have hxO : x ∈ O := Set.mem_iInter.2 fun i =>
    if hih : a i.1 ⬝ᵥ x = b i.1 then Or.inr hih
    else Or.inl (lt_of_le_of_ne (mem_hF_le hFprop i.2 (Set.mem_sInter.1 (hs ▸ hxs).2 i.1 i.2)) hih)
  obtain ⟨ε', hε0', hballO⟩ := Metric.isOpen_iff.1 hOopen x hxO
  have hxmI'rint : x ∈ intrinsicInterior ℝ (⋂₀ I') := by
    refine mem_rint_iff.2 ⟨hxmI', ε', hε0', fun y ⟨hyb, hyaff⟩ => ?_⟩
    have hyH : ∀ i ∈ F, a i ⬝ᵥ x = b i → a i ⬝ᵥ y = b i := fun i hiF hiEq =>
      affineSpan_subset_hyperplane Set.inter_subset_right x hiEq
        (affineSpan_mono ℝ (Set.sInter_subset_of_mem (S := I') ⟨i, hiF, rfl, hxs, hiEq⟩) hyaff)
    obtain ⟨v, hvI'⟩ := hIne
    have hvs : v ⊆ s := by obtain ⟨_, _, rfl, -⟩ := hvI'; exact Set.inter_subset_left
    have hyA : y ∈ (affineSpan ℝ s : Set V3) :=
      affineSpan_mono ℝ ((Set.sInter_subset_of_mem hvI').trans hvs) hyaff
    have hyF : y ∈ ⋂₀ F := Set.mem_sInter.2 fun i hiF => by
      rw [(hFprop i hiF).2]
      rcases Set.mem_iInter.1 (hballO hyb) ⟨i, hiF⟩ with h1 | h2
      · exact h1.le
      · exact (hyH i hiF h2).le
    rintro u ⟨h, hHF, rfl, hxT⟩
    exact ⟨hs.symm ▸ ⟨hyA, hyF⟩, hyH h hHF hxT.2⟩
  refine subset_antisymm (by rintro y hy _ ⟨_, _, rfl, hcsub⟩; exact hcsub hy) ?_
  rw [hII']
  exact (faceOf_eq hcf hfaceI (Set.not_disjoint_iff.2 ⟨x, hx, hxmI'rint⟩)).symm.subset

/-- Skolemized minimal halfspace representation of a polyhedron. -/
private theorem minrep_skolem {s : Set V3} (hsp : polyhedron s) :
    ∃ F : Set (Set V3), F.Finite ∧ s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F ∧
      ∃ a : Set V3 → V3, ∃ b : Set V3 → ℝ,
        (∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h}) ∧
        ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F' := by
  classical
  obtain ⟨F, hF, hs, hFprop, hmin⟩ := POLYHEDRON_INTER_AFFINE_MINIMAL.1 hsp
  have hsk : ∀ h : Set V3, ∃ a : V3, ∃ b : ℝ,
      h ∈ F → a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b} := fun h => by
    by_cases hh : h ∈ F
    · obtain ⟨a, b, ha, hb⟩ := hFprop h hh; exact ⟨a, b, fun _ => ⟨ha, hb⟩⟩
    · exact ⟨0, 0, fun hF0 => absurd hF0 hh⟩
  choose a b ha hb using hsk
  exact ⟨F, hF, hs, a, b, fun h hh => ⟨ha h hh, hb h hh⟩, hmin⟩

/-- HOL `FACET_OF_POLYHEDRON` (polytope.ml:5190): every facet of a polyhedron
is cut out by a single supporting halfspace. -/
theorem FACET_OF_POLYHEDRON {s : Set V3} (hsp : polyhedron s) {c : Set V3}
    (hcf : FacetOf c s) :
    ∃ a : V3, ∃ b : ℝ, a ≠ 0 ∧ s ⊆ {x : V3 | a ⬝ᵥ x ≤ b} ∧
      c = s ∩ {x : V3 | a ⬝ᵥ x = b} := by
  obtain ⟨F, hF, hs, a, b, hFprop, hmin⟩ := minrep_skolem hsp
  obtain ⟨j, hjF, rfl⟩ := (FACET_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin c).1 hcf
  exact ⟨a j, b j, (hFprop j hjF).1,
    fun x hx => mem_hF_le hFprop hjF (Set.mem_sInter.1 (hs ▸ hx).2 j hjF), rfl⟩

/-- HOL `FACE_OF_POLYHEDRON` (polytope.ml:5217): every nonempty proper face of
a polyhedron is the intersection of the facets containing it. -/
theorem FACE_OF_POLYHEDRON {s : Set V3} (hsp : polyhedron s) {c : Set V3}
    (hcf : FaceOf c s) (hcne : c ≠ ∅) (hcs : c ≠ s) :
    c = ⋂₀ {f : Set V3 | FacetOf f s ∧ c ⊆ f} := by
  obtain ⟨F, hF, hs, a, b, hFprop, hmin⟩ := minrep_skolem hsp
  have hIeq : {f : Set V3 | FacetOf f s ∧ c ⊆ f} =
      {u | ∃ h ∈ F, u = s ∩ {y : V3 | a h ⬝ᵥ y = b h} ∧
        c ⊆ s ∩ {y : V3 | a h ⬝ᵥ y = b h}} := Set.ext fun f => by
    constructor
    · rintro ⟨hfac, hcsub⟩
      obtain ⟨h, hHF, hfeq⟩ := (FACET_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin f).1 hfac
      exact ⟨h, hHF, hfeq, hfeq ▸ hcsub⟩
    · rintro ⟨h, hHF, rfl, hcsub⟩
      exact ⟨(FACET_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin _).2 ⟨h, hHF, rfl⟩, hcsub⟩
  rw [hIeq]
  exact FACE_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin hcf hcne hcs

/-- HOL `RELATIVE_INTERIOR_OF_POLYHEDRON` (polytope.ml:5359): the relative
interior of a polyhedron is the polyhedron minus its facets. -/
theorem RELATIVE_INTERIOR_OF_POLYHEDRON {s : Set V3} (hsp : polyhedron s) :
    intrinsicInterior ℝ s = s \ ⋃₀ {f : Set V3 | FacetOf f s} := by
  classical
  obtain ⟨F, hF, hs, a, b, hFprop, hmin⟩ := minrep_skolem hsp
  have hrie := RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin
  refine Set.ext fun x => ⟨fun hxmem => ?_, fun ⟨hxS, hxnof⟩ => ?_⟩
  · rw [hrie] at hxmem
    refine ⟨hxmem.1, fun hcon => ?_⟩
    obtain ⟨f, hf, hxf⟩ := Set.mem_sUnion.1 hcon
    obtain ⟨j, hjF, rfl⟩ := (FACET_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin f).1 hf
    exact (hxmem.2 j hjF).ne hxf.2
  · rw [hrie]
    refine ⟨hxS, fun i hiF => ?_⟩
    by_contra hcon
    have hxle : a i ⬝ᵥ x ≤ b i := mem_hF_le hFprop hiF (Set.mem_sInter.1 (hs ▸ hxS).2 i hiF)
    have hfacet := (FACET_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin _).2 ⟨i, hiF, rfl⟩
    exact hxnof (Set.mem_sUnion.2 ⟨_, hfacet, hxS, le_antisymm hxle (not_lt.1 hcon)⟩)

/-! ## #9-ALT RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT_ALT -/

/-- HOL `RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT_ALT` (counting_spheres.hl:5518):
`p` is tight only at the constraint `v0` and strictly inside all the other
constraints of the finite family `h`; then `p` lies in the relative interior of
`P ∩ {x | a v0 ⬝ᵥ x = b v0}`. -/
theorem RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT_ALT {V : Set V3} {P : Set V3}
    (h : V3 → Set V3) (a : V3 → V3) (b : V3 → ℝ) (p v0 : V3)
    (hV : V.Finite)
    (hh : ∀ v ∈ V, h v = {x : V3 | a v ⬝ᵥ x ≤ b v})
    (hP : P = ⋂ v ∈ V, h v)
    (hv0 : v0 ∈ V)
    (hpv : a v0 ⬝ᵥ p = b v0)
    (hrest : ∀ w ∈ V, w ≠ v0 → a w ⬝ᵥ p < b w) :
    p ∈ intrinsicInterior ℝ (P ∩ {x : V3 | a v0 ⬝ᵥ x = b v0}) := by
  classical
  have _ := hv0
  have : Finite V := hV
  set S : Set V3 := P ∩ {x : V3 | a v0 ⬝ᵥ x = b v0}
  have hpP : p ∈ P := hP ▸ Set.mem_iInter₂.2 fun w hw => by
    rw [hh w hw]; exact if hwv : w = v0 then le_of_eq (hwv ▸ hpv) else (hrest w hw hwv).le
  set O : Set V3 := ⋂ w : {w : V // w.1 ≠ v0}, {x : V3 | a w.1.1 ⬝ᵥ x < b w.1.1}
  have hOopen : IsOpen O := isOpen_iInter_of_finite fun w =>
    isOpen_lt (continuous_const.dotProduct (PiLp.continuous_ofLp 2 _)) continuous_const
  have hpO : p ∈ O := Set.mem_iInter.2 fun w => hrest w.1.1 w.1.2 w.2
  obtain ⟨δ, hδ0, hballδ⟩ := Metric.isOpen_iff.1 hOopen p hpO
  refine mem_rint_iff.2 ⟨⟨hpP, hpv⟩, δ, hδ0, fun x ⟨hxball, hxaff⟩ => ?_⟩
  have hxH : a v0 ⬝ᵥ x = b v0 :=
    affineSpan_subset_hyperplane (t := S) (fun _ hy => hy.2) p hpv hxaff
  refine ⟨hP ▸ Set.mem_iInter₂.2 fun w hw => ?_, hxH⟩
  rw [hh w hw]
  by_cases hwv : w = v0
  · exact le_of_eq (hwv ▸ hxH)
  · have hlt : a w ⬝ᵥ x < b w := Set.mem_iInter.1 (hballδ hxball) ⟨⟨w, hw⟩, hwv⟩
    exact hlt.le

/-! ## #18 FACE_OF_POLYHEDRON_SUBSET_FACET (S3) -/

/-- HOL `FACE_OF_POLYHEDRON_SUBSET_FACET` (polytope.ml:70): every nonempty
proper face of a polyhedron is contained in a facet. -/
theorem FACE_OF_POLYHEDRON_SUBSET_FACET {s : Set V3} (hsp : polyhedron s) {c : Set V3}
    (hcf : FaceOf c s) (hcne : c ≠ ∅) (hcs : c ≠ s) :
    ∃ f : Set V3, FacetOf f s ∧ c ⊆ f := by
  by_contra hcon; push Not at hcon
  have hF : {f : Set V3 | FacetOf f s ∧ c ⊆ f} = ∅ :=
    Set.ext fun f => ⟨fun h => hcon f h.1 h.2, False.elim⟩
  have hce : c = univ := by rw [FACE_OF_POLYHEDRON hsp hcf hcne hcs, hF, Set.sInter_empty]
  exact hcs (hce.trans (subset_antisymm (subset_univ s) (hce ▸ hcf.1)).symm)

/-! ## #19 Finiteness of faces, facets and extreme points (S3) -/

/-- HOL `FINITE_POLYHEDRON_FACETS` (polytope.ml:157): a polyhedron has finitely many facets. -/
theorem FINITE_POLYHEDRON_FACETS {s : Set V3} (hsp : polyhedron s) :
    {f : Set V3 | FacetOf f s}.Finite := by
  obtain ⟨F, hF, hs, a, b, hFprop, hmin⟩ := minrep_skolem hsp
  refine (hF.image fun h => s ∩ {y : V3 | a h ⬝ᵥ y = b h}).subset fun f hf => ?_
  obtain ⟨j, hjF, rfl⟩ := (FACET_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin f).1 hf
  exact ⟨j, hjF, rfl⟩

/-- HOL `FINITE_POLYHEDRON_FACES` (polytope.ml:121): a polyhedron has finitely many faces. -/
theorem FINITE_POLYHEDRON_FACES {s : Set V3} (hsp : polyhedron s) :
    {f : Set V3 | FaceOf f s}.Finite := by
  classical
  obtain ⟨F, hF, hs, a, b, hFprop, hmin⟩ := minrep_skolem hsp
  have hfin : ((fun T => ⋂₀ {u : Set V3 | ∃ h ∈ T, u = s ∩ {y : V3 | a h ⬝ᵥ y = b h}}) ''
      {T | T ⊆ F}).Finite := hF.powerset.image _
  refine ((hfin.insert ∅).insert s).subset fun c hc => ?_
  by_cases hc0 : c = ∅; · exact Or.inr (Or.inl hc0)
  by_cases hcs : c = s; · exact Or.inl hcs
  refine Or.inr (Or.inr ⟨{h ∈ F | c ⊆ s ∩ {y : V3 | a h ⬝ᵥ y = b h}}, fun _ hh => hh.1, ?_⟩)
  exact (congrArg Set.sInter (Set.ext fun _ => by
      constructor
      · rintro ⟨h, ⟨hFh, hcsub⟩, rfl⟩; exact ⟨h, hFh, rfl, hcsub⟩
      · rintro ⟨h, hFh, rfl, hcsub⟩; exact ⟨h, ⟨hFh, hcsub⟩, rfl⟩)).trans
    (FACE_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin hc hc0 hcs).symm

/-- HOL `FINITE_POLYHEDRON_EXTREME_POINTS` (polytope.ml:170): a polyhedron has
finitely many extreme points — they are the singleton faces. -/
theorem FINITE_POLYHEDRON_EXTREME_POINTS {s : Set V3} (hsp : polyhedron s) :
    {v : V3 | v ∈ Set.extremePoints ℝ s}.Finite := by
  have h2 : {v : V3 | v ∈ Set.extremePoints ℝ s} =
      (fun v : V3 => ({v} : Set V3)) ⁻¹' {f : Set V3 | FaceOf f s} :=
    Set.ext fun _ => faceOf_sing.symm
  rw [h2]
  exact (FINITE_POLYHEDRON_FACES hsp).preimage fun _ _ _ _ h => by simpa using h

/-! ## #20 Exposed faces (S3) -/

/-- HOL `exposed_face_of` (polytope1.ml:980). -/
def exposedFaceOf (t s : Set V3) : Prop :=
  FaceOf t s ∧ ∃ a : V3, ∃ b : ℝ, s ⊆ {x : V3 | a ⬝ᵥ x ≤ b} ∧
    t = s ∩ {x : V3 | a ⬝ᵥ x = b}

private theorem dot_lzero (x : V3) : (0 : V3) ⬝ᵥ x = 0 := zero_dotProduct _

private theorem dot_smul_left (r : ℝ) (a x : V3) : (r • a) ⬝ᵥ x = r * (a ⬝ᵥ x) :=
  smul_dotProduct r _ _

private theorem dot_sum_left (K : Finset (Set V3)) (g : Set V3 → V3) (x : V3) :
    WithLp.ofLp (∑ u ∈ K, g u) ⬝ᵥ x.ofLp = ∑ u ∈ K, g u ⬝ᵥ x := by
  rw [dotProduct_comm, WithLp.ofLp_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun _ _ => dotProduct_comm _ _

/-- HOL `EMPTY_EXPOSED_FACE_OF` (polytope1.ml:982). -/
theorem EMPTY_EXPOSED_FACE_OF (s : Set V3) : exposedFaceOf ∅ s :=
  ⟨empty_faceOf s, 0, 1, fun x _ => by show (0 : V3) ⬝ᵥ x ≤ 1; rw [dot_lzero]; norm_num,
    Set.ext fun _ => by simp⟩

/-- HOL `EXPOSED_FACE_OF_REFL` (polytope1.ml:994). -/
theorem EXPOSED_FACE_OF_REFL {s : Set V3} (hs : Convex ℝ s) : exposedFaceOf s s :=
  ⟨FaceOf.refl hs, 0, 0, fun x _ => by show (0 : V3) ⬝ᵥ x ≤ 0; rw [dot_lzero],
    Set.ext fun _ => by simp⟩

/-- HOL `EXPOSED_FACE_OF` (polytope1.ml:998). -/
theorem EXPOSED_FACE_OF {s t : Set V3} :
    exposedFaceOf t s ↔ FaceOf t s ∧ (t = ∅ ∨ t = s ∨
      ∃ a : V3, ∃ b : ℝ, a ≠ 0 ∧ s ⊆ {x : V3 | a ⬝ᵥ x ≤ b} ∧
        t = s ∩ {x : V3 | a ⬝ᵥ x = b}) := by
  constructor
  · rintro ⟨hface, a, b, hsub, hte⟩
    refine ⟨hface, ?_⟩
    by_cases ha : a = 0
    · subst ha
      rcases eq_or_ne b 0 with rfl | hb
      · exact Or.inr (Or.inl (hte.trans (Set.ext fun _ => by simp)))
      · exact Or.inl (hte.trans (Set.ext fun x => by
          simpa using fun (_ : x ∈ s) => hb.symm))
    · exact Or.inr (Or.inr ⟨a, b, ha, hsub, hte⟩)
  · rintro ⟨hface, rfl | rfl | ⟨a, b, -, hsub, hte⟩⟩
    · exact EMPTY_EXPOSED_FACE_OF s
    · exact EXPOSED_FACE_OF_REFL hface.2.1
    · exact ⟨hface, a, b, hsub, hte⟩

/-- HOL `EXPOSED_FACE_OF_POLYHEDRON` (polytope.ml:95): in a polyhedron every face is exposed. -/
theorem EXPOSED_FACE_OF_POLYHEDRON {s : Set V3} (hsp : polyhedron s) {t : Set V3} :
    exposedFaceOf t s ↔ FaceOf t s := by
  refine ⟨fun h => h.1, fun hface => ?_⟩
  by_cases ht0 : t = ∅; · exact ht0 ▸ EMPTY_EXPOSED_FACE_OF s
  by_cases hts : t = s; · exact hts ▸ EXPOSED_FACE_OF_REFL hface.2.1
  classical
  obtain ⟨f₀, hf₀, hf₀t⟩ := FACE_OF_POLYHEDRON_SUBSET_FACET hsp hface ht0 hts
  have hFfin : {f : Set V3 | FacetOf f s ∧ t ⊆ f}.Finite :=
    (FINITE_POLYHEDRON_FACETS hsp).subset fun _ hf => hf.1
  have hFI := FACE_OF_POLYHEDRON hsp hface ht0 hts
  have hFBtot : ∀ f : Set V3, ∃ a : V3, ∃ c : ℝ, FacetOf f s →
      (∀ x ∈ s, a ⬝ᵥ x ≤ c) ∧ f = s ∩ {x : V3 | a ⬝ᵥ x = c} := fun f => by
    by_cases hf : FacetOf f s
    · obtain ⟨a, c, -, h1, h2⟩ := FACET_OF_POLYHEDRON hsp hf; exact ⟨a, c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun hf' => absurd hf' hf⟩
  choose af cf haf using hFBtot
  set K := hFfin.toFinset
  have hKne : K.Nonempty := ⟨f₀, hFfin.mem_toFinset.2 ⟨hf₀, hf₀t⟩⟩
  set w : ℝ := (K.card : ℝ)⁻¹
  have hwn : 0 < w := inv_pos.2 (Nat.cast_pos.2 hKne.card_pos)
  set g : V3 := ∑ u ∈ K, w • af u
  set d : ℝ := ∑ u ∈ K, w * cf u
  have hmem : ∀ u ∈ K, FacetOf u s ∧ t ⊆ u := fun _ hu => hFfin.mem_toFinset.1 hu
  have hgsum : ∀ x : V3, g ⬝ᵥ x = ∑ v ∈ K, w * (af v ⬝ᵥ x) := fun x =>
    (dot_sum_left K _ x).trans (Finset.sum_congr rfl fun v _ => dot_smul_left w (af v) x)
  refine ⟨hface, g, d, fun x hx => ?_, Set.ext fun x => ⟨fun hx => ?_, fun ⟨hxs, hgx⟩ => ?_⟩⟩
  · show g ⬝ᵥ x ≤ d
    rw [hgsum]; exact Finset.sum_le_sum fun u hu =>
      mul_le_mul_of_nonneg_left ((haf u (hmem u hu).1).1 x hx) hwn.le
  · refine ⟨hface.1 hx, ?_⟩
    show g ⬝ᵥ x = d
    refine (hgsum x).trans (Finset.sum_congr rfl fun u hu => ?_)
    have hxu : x ∈ s ∩ {y : V3 | af u ⬝ᵥ y = cf u} := by
      have h1 := (hmem u hu).2 hx; rwa [(haf u (hmem u hu).1).2] at h1
    have hxeq : af u ⬝ᵥ x = cf u := hxu.2
    rw [hxeq]
  · rw [hFI]; refine Set.mem_sInter.2 fun u hu => ?_
    have hgx' : g ⬝ᵥ x = d := hgx
    have hnonneg : ∀ v ∈ K, 0 ≤ w * (cf v - af v ⬝ᵥ x) := fun v hv =>
      mul_nonneg hwn.le (sub_nonneg.2 ((haf v (hmem v hv).1).1 x hxs))
    have hsum0 : ∑ v ∈ K, w * (cf v - af v ⬝ᵥ x) = 0 := by
      have : ∑ v ∈ K, w * (cf v - af v ⬝ᵥ x) = d - g ⬝ᵥ x := by
        rw [hgsum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum0 u (hFfin.mem_toFinset.2 hu)
    have hcfv : af u ⬝ᵥ x = cf u := (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hwn.ne')).symm
    rw [(haf u hu.1).2]; exact ⟨hxs, hcfv⟩

/-- HOL `FACE_OF_POLYHEDRON_POLYHEDRON` (polytope.ml:103): a face of a polyhedron is a polyhedron. -/
theorem FACE_OF_POLYHEDRON_POLYHEDRON {s : Set V3} (hsp : polyhedron s) {c : Set V3}
    (hcf : FaceOf c s) : polyhedron c := by
  by_cases hc0 : c = ∅; · exact hc0 ▸ POLYHEDRON_EMPTY
  by_cases hcs : c = s; · exact hcs ▸ hsp
  obtain ⟨F, hF, hs, a, b, hFprop, hmin⟩ := minrep_skolem hsp
  rw [FACE_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin hcf hc0 hcs]
  exact POLYHEDRON_INTERS
    ((hF.image fun h => s ∩ {y : V3 | a h ⬝ᵥ y = b h}).subset
      (by rintro _ ⟨h, hFh, rfl, -⟩; exact ⟨h, hFh, rfl⟩))
    (by rintro _ ⟨h, hFh, rfl, -⟩; exact POLYHEDRON_INTER hsp (POLYHEDRON_HYPERPLANE (hFprop h hFh).1 (b h)))

/-! ## #21 Existence of extreme points (S3) -/

/-- HOL `EXTREME_POINT_EXISTS_CONVEX` (polytope1.ml:1636). -/
theorem EXTREME_POINT_EXISTS_CONVEX {s : Set V3} (hcomp : IsCompact s)
    (_hcvx : Convex ℝ s) (hne : s.Nonempty) :
    ∃ x : V3, x ∈ Set.extremePoints ℝ s :=
  hcomp.extremePoints_nonempty hne

/-! ## #22 Segment family (S3) -/

private theorem leftEndpoint_extreme (a b : V3) :
    a ∈ Set.extremePoints ℝ (segment ℝ a b) := by
  rw [mem_extremePoints_iff_forall_segment]
  refine ⟨left_mem_segment ℝ a b, fun y ⟨l₁, m₁, hl₁, hm₁, hlm₁, hye⟩
      z ⟨l₂, m₂, hl₂, hm₂, hlm₂, hze⟩ ⟨l, m, hl, hm, hlm, hxe⟩ => ?_⟩
  by_cases hab : a = b
  · left; rw [hab] at hye ⊢; rw [← add_smul, hlm₁, one_smul] at hye; exact hye.symm
  rcases hl.eq_or_lt with rfl | hl0
  · right; rw [zero_smul, zero_add] at hxe; rw [show m = 1 by linarith, one_smul] at hxe; exact hxe
  have hB : (l * m₁ + m * m₂) • (b - a) = 0 := by
    have hxeq : (l * l₁ + m * l₂) • a + (l * m₁ + m * m₂) • b = a := by
      linear_combination (norm := module) hxe + l • hye + m • hze
    have hA' : l * l₁ + m * l₂ = 1 - (l * m₁ + m * m₂) := by nlinarith
    rw [hA'] at hxeq; linear_combination (norm := module) hxeq
  have hB0 : l * m₁ + m * m₂ = 0 :=
    (smul_eq_zero.1 hB).resolve_right (sub_ne_zero.2 (Ne.symm hab))
  have hm₁0 : m₁ = 0 := (mul_eq_zero.1 (by nlinarith [mul_nonneg hl0.le hm₁, mul_nonneg hm hm₂])).resolve_left hl0.ne'
  left; rw [← hye, hm₁0, zero_smul, add_zero, show l₁ = 1 by linarith, one_smul]

/-- HOL `EXTREME_POINT_OF_SEGMENT` (polytope1.ml:1865). -/
theorem EXTREME_POINT_OF_SEGMENT (a b x : V3) :
    x ∈ Set.extremePoints ℝ (segment ℝ a b) ↔ x = a ∨ x = b := by
  constructor
  · intro hx
    obtain ⟨⟨l, m, hl, hm, hlm, hxe⟩, hcond⟩ := mem_extremePoints_iff_forall_segment.1 hx
    rcases hl.eq_or_lt with rfl | hl0
    · right; rw [← hxe, zero_smul, zero_add, show m = 1 by linarith, one_smul]
    rcases hm.eq_or_lt with rfl | hm0
    · left; rw [← hxe, zero_smul, add_zero, show l = 1 by linarith, one_smul]
    exact (hcond a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b)
      ⟨l, m, hl0.le, hm0.le, hlm, hxe⟩).imp Eq.symm Eq.symm
  · rintro (h | h)
    · rw [h]; exact leftEndpoint_extreme a b
    · rw [h, segment_symm]; exact leftEndpoint_extreme b a

/-- HOL `SEGMENT_FACE_OF` (polytope1.ml:1966). -/
theorem SEGMENT_FACE_OF {s : Set V3} {a b : V3} (h : FaceOf (segment ℝ a b) s) :
    a ∈ Set.extremePoints ℝ s ∧ b ∈ Set.extremePoints ℝ s :=
  ⟨faceOf_sing.1 ((faceOf_sing.2 ((EXTREME_POINT_OF_SEGMENT a b a).2 (Or.inl rfl))).trans h),
   faceOf_sing.1 ((faceOf_sing.2 ((EXTREME_POINT_OF_SEGMENT a b b).2 (Or.inr rfl))).trans h)⟩

/-- HOL `SEGMENT_EDGE_OF` (polytope1.ml:1973). -/
theorem SEGMENT_EDGE_OF {s : Set V3} {a b : V3} (h : edgeOf (segment ℝ a b) s) :
    a ≠ b ∧ a ∈ Set.extremePoints ℝ s ∧ b ∈ Set.extremePoints ℝ s :=
  ⟨fun hab => by subst hab; have := h.2; rw [segment_same, affDim_singleton] at this; norm_num at this,
    SEGMENT_FACE_OF h.1⟩

/-- Bridge: the closed segment `[a, b]` carries an edge exactly when `a ≠ b` and it is a face. -/
theorem edgeOf_segment_iff {s : Set V3} {a b : V3} :
    edgeOf (segment ℝ a b) s ↔ a ≠ b ∧ FaceOf (segment ℝ a b) s :=
  ⟨fun ⟨hf, hdim⟩ => ⟨fun hab => by subst hab; rw [segment_same, affDim_singleton] at hdim; norm_num at hdim, hf⟩,
   fun ⟨hne, hf⟩ => ⟨hf, (affDim_segment a b).2 hne⟩⟩

/-! ## #23 Polytope basics (S3) -/

/-- HOL `polytope` (polytope1.ml): a polytope is the convex hull of a finite set. -/
def polytope (s : Set V3) : Prop :=
  ∃ F : Set V3, F.Finite ∧ convexHull ℝ F = s

/-- HOL `POLYTOPE_IMP_CONVEX`. -/
theorem POLYTOPE_IMP_CONVEX {s : Set V3} (h : polytope s) : Convex ℝ s := by
  obtain ⟨F, -, rfl⟩ := h; exact convex_convexHull ℝ F

/-- HOL `POLYTOPE_IMP_BOUNDED`. -/
theorem POLYTOPE_IMP_BOUNDED {s : Set V3} (h : polytope s) : Bornology.IsBounded s := by
  obtain ⟨F, hF, rfl⟩ := h; exact isBounded_convexHull.2 hF.isBounded

/-- HOL `POLYTOPE_IMP_CLOSED`. -/
theorem POLYTOPE_IMP_CLOSED {s : Set V3} (h : polytope s) : IsClosed s := by
  obtain ⟨F, hF, rfl⟩ := h; exact hF.isClosed_convexHull ℝ

/-- HOL `POLYTOPE_IMP_COMPACT`. -/
theorem POLYTOPE_IMP_COMPACT {s : Set V3} (h : polytope s) : IsCompact s := by
  obtain ⟨F, hF, rfl⟩ := h; exact hF.isCompact_convexHull ℝ

/-! ## #24 Collinear faces of a polyhedron (S3) -/

private theorem collinear_faces_aux {P f f' : Set V3} (hsp : polyhedron P)
    (h0 : (0 : V3) ∈ intrinsicInterior ℝ P) (hf : FaceOf f P)
    (hf' : FaceOf f' P) (hfn' : f' ≠ P) {p q : V3} (hpf : p ∈ f) (hqf : q ∈ f')
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hle : s ≤ t) (hst : s • p = t • q) :
    s = t := by
  by_contra hne
  have hlt : s < t := lt_of_le_of_ne hle hne
  obtain ⟨g, ⟨hface, -, hdim⟩, hsub⟩ :=
    FACE_OF_POLYHEDRON_SUBSET_FACET hsp hf' (Set.ne_empty_iff_nonempty.2 ⟨q, hqf⟩) hfn'
  have h0g : (0 : V3) ∉ g := fun h0g => by
    have hge : g = P := subset_antisymm hface.1
      (subset_of_faceOf hface Subset.rfl (Set.not_disjoint_iff.2 ⟨0, h0g, h0⟩))
    rw [hge] at hdim; omega
  have hqseg : q ∈ openSegment ℝ 0 p :=
    ⟨1 - s / t, s / t, by linarith [(div_lt_one ht).2 hlt], by positivity, by ring, by
      rw [smul_zero, zero_add, div_eq_inv_mul, ← smul_smul, hst, inv_smul_smul₀ ht.ne']⟩
  exact h0g (hface.2.2 0 p q (intrinsicInterior_subset h0) (hf.1 hpf) (hsub hqf) hqseg).1

/-- HOL `POLYHEDRON_COLLINEAR_FACES_STRONG` (flyspeck_multivariate.ml:6820). -/
theorem POLYHEDRON_COLLINEAR_FACES_STRONG {P f f' : Set V3} (hsp : polyhedron P)
    (h0 : (0 : V3) ∈ intrinsicInterior ℝ P) (hf : FaceOf f P) (hfn : f ≠ P)
    (hf' : FaceOf f' P) (hfn' : f' ≠ P) {p q : V3} (hpf : p ∈ f) (hqf : q ∈ f')
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s • p = t • q) : s = t :=
  (le_total s t).elim
    (fun hle => collinear_faces_aux hsp h0 hf hf' hfn' hpf hqf hs ht hle hst)
    (fun hle => (collinear_faces_aux hsp h0 hf' hf hfn hqf hpf ht hs hle hst.symm).symm)

/-- HOL `POLYHEDRON_COLLINEAR_FACES` (flyspeck_multivariate.ml:6875). -/
theorem POLYHEDRON_COLLINEAR_FACES {P f f' : Set V3} (hsp : polyhedron P)
    (h0 : (0 : V3) ∈ interior P) (hf : FaceOf f P) (hfn : f ≠ P)
    (hf' : FaceOf f' P) (hfn' : f' ≠ P) {p q : V3} (hpf : p ∈ f) (hqf : q ∈ f')
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s • p = t • q) : s = t :=
  POLYHEDRON_COLLINEAR_FACES_STRONG hsp (interior_subset_intrinsicInterior h0)
    hf hfn hf' hfn' hpf hqf hs ht hst

/-! ## #25 Cones `aff_ge {z} s` over a convex hull (S3) -/

private theorem affGe_convex {z : V3} {s : Set V3} :
    Convex ℝ (affGe {z} s) := by
  classical
  rintro u ⟨f, hK, hfsum, hfsign, hone⟩ v ⟨g, hK', hgsum, hgsign, hone'⟩ c d hc hd hcd
  have hKK : hK.toFinset = hK'.toFinset := by rw [proof_irrel hK hK']
  refine ⟨fun w => c * f w + d * g w, hK, ?_,
    fun w hw => add_nonneg (mul_nonneg hc (hfsign w hw)) (mul_nonneg hd (hgsign w hw)), ?_⟩
  · rw [hfsum, hgsum, ← hKK, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul, smul_smul, ← add_smul]
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hone, hone', mul_one, hcd]

private theorem mem_affGe_point {z y : V3} {s : Set V3} (hs : s.Finite)
    (hy : y ∈ ({z} ∪ s : Set V3)) : y ∈ affGe {z} s := by
  classical
  have hK : ({z} ∪ s).Finite := (Set.finite_singleton z).union hs
  have hyK : y ∈ hK.toFinset := hK.mem_toFinset.2 hy
  refine ⟨fun w => if w = y then 1 else 0, hK, ?_, fun w _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
  · rw [Finset.sum_eq_single_of_mem y hyK fun _ _ hne => by simp [hne]]; simp
  · rw [Finset.sum_eq_single_of_mem y hyK fun _ _ hne => by simp [hne]]; simp

/-- The cone over a convex hull from an exterior apex `z`. -/
theorem AFF_GE_SING_CONVEX_HULL_ALT {z : V3} {s : Set V3} (hfin : s.Finite)
    (hzs : z ∉ s) :
    affGe {z} s =
      insert z {v : V3 | ∃ t : ℝ, 0 < t ∧ ∃ y, y ∈ convexHull ℝ s ∧
        v = z + t • (y - z)} := by
  classical
  refine Set.ext fun v => ⟨?_, ?_⟩
  · rintro ⟨f, hK, hvsum, hsign, hone⟩
    have hzK : z ∈ hK.toFinset := hK.mem_toFinset.2 (Or.inl rfl)
    have hKe : ∀ w ∈ hK.toFinset.erase z, w ∈ s := fun w hw =>
      (hK.mem_toFinset.1 (Finset.mem_erase.1 hw).2).resolve_left (Finset.mem_erase.1 hw).1
    have hsumE : f z + ∑ w ∈ hK.toFinset.erase z, f w = 1 :=
      (Finset.add_sum_erase _ _ hzK).trans hone
    set S : ℝ := ∑ w ∈ hK.toFinset.erase z, f w
    have hSn : 0 ≤ S := Finset.sum_nonneg fun w hw => hsign w (hKe w hw)
    by_cases hS0 : S = 0
    · left
      have hfw := (Finset.sum_eq_zero_iff_of_nonneg fun w hw => hsign w (hKe w hw)).1 hS0
      have hzero : ∑ w ∈ hK.toFinset.erase z, f w • w = 0 :=
        Finset.sum_eq_zero fun w hw => by rw [hfw w hw, zero_smul]
      rw [hvsum, ← Finset.add_sum_erase _ (fun w => f w • w) hzK, hzero, add_zero,
        show f z = 1 by linarith, one_smul]
    · right
      have hSpos : 0 < S := lt_of_le_of_ne hSn (Ne.symm hS0)
      refine ⟨S, hSpos, ∑ w ∈ hK.toFinset.erase z, (f w / S) • w, ?_, ?_⟩
      · rw [convexHull_eq]
        have hsum1 : ∑ i ∈ hK.toFinset.erase z, f i / S = 1 := by
          rw [← Finset.sum_div, div_self hS0]
        refine ⟨V3, hK.toFinset.erase z, fun i => f i / S, id,
          fun i hi => div_nonneg (hsign i (hKe i hi)) hSpos.le, hsum1, hKe, ?_⟩
        rw [Finset.centerMass, hsum1, inv_one, one_smul]; rfl
      · rw [hvsum, ← Finset.add_sum_erase _ (fun w => f w • w) hzK, show f z = 1 - S by linarith]
        have hyexp : S • ∑ w ∈ hK.toFinset.erase z, (f w / S) • w =
            ∑ w ∈ hK.toFinset.erase z, f w • w := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun w _ => by rw [smul_smul, mul_div_cancel₀ _ hS0]
        linear_combination (norm := module) -hyexp
  · rintro (rfl | ⟨t, ht, y, hym, rfl⟩)
    · exact mem_affGe_point hfin (Or.inl rfl)
    · obtain ⟨f, hK, hfsum, hsign, hone⟩ :=
        convexHull_min (fun _ hw => mem_affGe_point hfin (Or.inr hw)) affGe_convex hym
      have hzK : z ∈ hK.toFinset := hK.mem_toFinset.2 (Or.inl rfl)
      refine ⟨fun u => (if u = z then (1 : ℝ) - t else 0) + t * f u, hK, ?_, ?_, ?_⟩
      · calc z + t • (y - z)
            = (1 - t) • z + t • ∑ u ∈ hK.toFinset, f u • u := by rw [← hfsum]; module
          _ = ∑ u ∈ hK.toFinset, (if u = z then (1 : ℝ) - t else 0) • u +
              ∑ u ∈ hK.toFinset, (t * f u) • u := by
                congr 1
                · rw [Finset.sum_eq_single_of_mem z hzK (fun _ _ hne => by simp [hne]),
                    ite_eq_left rfl]
                · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => smul_smul t _ _
          _ = ∑ u ∈ hK.toFinset, ((if u = z then (1 : ℝ) - t else 0) + t * f u) • u := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun _ _ => (add_smul _ _ _).symm
      · intro w hw
        have hne : w ≠ z := fun h => hzs (h ▸ hw)
        simp only [ite_eq_right hne, zero_add]
        exact mul_nonneg ht.le (hsign w hw)
      · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq_of_mem' hK.toFinset z _ hzK,
          ← Finset.mul_sum, hone]
        ring

/-- HOL `AFF_GE_0_CONVEX_HULL_ALT` (flyspeck_multivariate.ml:1531). -/
theorem AFF_GE_0_CONVEX_HULL_ALT {s : Set V3} (hfin : s.Finite)
    (h0s : (0 : V3) ∉ s) :
    affGe {(0 : V3)} s =
      insert (0 : V3) {v : V3 | ∃ t : ℝ, 0 < t ∧ ∃ y, y ∈ convexHull ℝ s ∧
        v = t • y} := by
  rw [AFF_GE_SING_CONVEX_HULL_ALT hfin h0s]
  exact congrArg (insert (0 : V3)) (Set.ext fun _ => by simp only [Set.mem_ofPred_eq, zero_add, sub_zero])

end Kepler.Text
