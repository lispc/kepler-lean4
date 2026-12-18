module

public import Kepler.Text.Packing.MarchalCells.EventuallyRadial
public import Kepler.Text.Packing.MarchalCells.NullBoundary
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Packing.MarchalCells.AnnulusBoundary
public import Kepler.Text.Packing.MarchalCells.SmallestAngle
public import Kepler.Text.Packing.MarchalCells.CellRigidity
public import Kepler.Text.Packing.MarchalCells.ConicCapPositivity
public import Kepler.Text.Packing.MarchalCells.DihedralSymmetry
public import Kepler.Text.Packing.MarchalCells.GammaXBounds
public import Kepler.Text.Packing.MarchalCells.BetaBump
public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.TopologyFan
public import Kepler.Text.Fan.PolytopeEdges
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Leaf Cells: Core Definitions and Cell-Cluster Parameters

Defines `leaf`, `stem`, `reEqvl`, `conv0`, the leaf-cell parameter choice functions
(`ccPe1`, `ccPe2`, `ccUh`, `ccKe`, `ccA0`, `ccCell`), `FACET_OF_SEGMENT`,
`CC_PE_FACET_OF`, `NWVRFMF`, `arcLength`, `selectd`, `complexDot`, `normalize`,
and `SUM_GAMMAX_LMFUN_ESTIMATE_concl`.
-/

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

theorem det3_of (a b c : Fin 3 → ℝ) :
    Matrix.det ![a, b, c] = Matrix.det (Matrix.of ![a, b, c]) := rfl

def leaf (V : Set V3) (ul : List V3) : Prop := barV V 2 ul ∧ hl ul < Real.sqrt 2

def stem (ul : List V3) : Set V3 := setOfList (truncateSimplex 1 ul)

def reEqvl (a b : ℝ) : Prop := ∃ t : ℝ, 0 < t ∧ a = t * b

def conv0 (S : Set V3) : Set V3 := affGt ∅ S

theorem FACET_OF_SEGMENT (a b : V3) (h : a ≠ b) :
    FacetOf {a} (segment ℝ a b) := by
  refine ⟨faceOf_sing.2 ((EXTREME_POINT_OF_SEGMENT a b a).2 (Or.inl rfl)), by simp, ?_⟩
  rw [affDim_singleton, (affDim_segment a b).2 h]
  norm_num

theorem NWVRFMF {V : Set V3} {ul : List V3} {p : V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul)
    (hf : FacetOf {p} (voronoiList V ul)) :
    ∃ vl, barV V 3 vl ∧ truncateSimplex 2 vl = ul ∧ omegaList V vl = p := by
  obtain ⟨vl, hF, hbar3, htr⟩ := (IDBEZAL V ul 2 {p} hs hp hl'.1 (by norm_num)).1 hf
  have hom : omegaList V vl ∈ voronoiList V vl := OMEGA_LIST_IN_VORONOI_LIST V vl 3 hbar3
  exact ⟨vl, hbar3, htr, Set.mem_singleton_iff.1 (hF ▸ hom)⟩

/-! ## Private helpers for `cc_pe_exists` -/

private theorem p18cc_vectorSpan_triple_le (a b c : V3) :
    vectorSpan ℝ ({a, b, c} : Set V3) ≤ Submodule.span ℝ ({a - b, a - c} : Set V3) := by
  rw [vectorSpan_eq_span_vsub_set_left (k := ℝ) (Set.mem_insert a _), Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with rfl | rfl | rfl
  · simp
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

private theorem p18cc_COPLANAR_IMP_AFF_DIM {s : Set V3} (h : Coplanar s) : affDim s ≤ 2 := by
  obtain ⟨u, v, w, hsub⟩ := h
  by_cases hse : s = ∅
  · rw [hse, affDim_empty]; norm_num
  · have hspanne : (affineSpan ℝ ({u, v, w} : Set V3) : Set V3) ≠ ∅ :=
      Set.ne_empty_iff_nonempty.mpr ⟨u, mem_affineSpan ℝ (by simp)⟩
    have hmono := affDim_mono hsub (Set.ne_empty_iff_nonempty.mp hse)
    rw [affDim, ite_eq_right hse, affDim, ite_eq_right hspanne,
      ← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan] at hmono
    have hcard : Module.finrank ℝ (Submodule.span ℝ ({u - v, u - w} : Set V3)) ≤ 2 := by
      refine (finrank_span_le_card (R := ℝ) (M := V3) (s := {u - v, u - w})).trans ?_
      have := Set.ncard_insert_le (u - v) ({u - w} : Set V3)
      rw [Set.ncard_singleton, Set.ncard_eq_toFinset_card'] at this
      omega
    have hfin : Module.finrank ℝ (vectorSpan ℝ ({u, v, w} : Set V3)) ≤ 2 :=
      (Submodule.finrank_mono (p18cc_vectorSpan_triple_le u v w)).trans hcard
    rw [affDim, ite_eq_right hse]
    exact hmono.trans (by exact_mod_cast hfin)

private theorem p18cc_affDim_insert (S : Set V3) (y : V3) (hne : S.Nonempty)
    (hy : y ∉ (affineSpan ℝ S : Set V3)) :
    affDim (insert y S) = affDim S + 1 := by
  obtain ⟨y0, hy0⟩ := hne
  set D := vectorSpan ℝ S
  have hvec : vectorSpan ℝ (insert y S) = D ⊔ Submodule.span ℝ {y - y0} := by
    refine le_antisymm ?_ (sup_le (vectorSpan_mono (k := ℝ) (Set.subset_insert y S)) ?_)
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have mD : ∀ p ∈ S, ∀ q ∈ S, p - q ∈ D := fun p hp q hq =>
        Submodule.subset_span (Set.mem_vsub.2 ⟨p, hp, q, hq, rfl⟩)
      have hy0' : y - y0 ∈ D ⊔ Submodule.span ℝ {y - y0} :=
        Submodule.mem_sup_right (Submodule.subset_span rfl)
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · simp
      · change a - b ∈ D ⊔ Submodule.span ℝ {a - y0}
        rw [show a - b = (a - y0) - (b - y0) by abel]
        exact Submodule.sub_mem _ hy0' (Submodule.mem_sup_left (mD b hb y0 hy0))
      · change a - b ∈ D ⊔ Submodule.span ℝ {b - y0}
        rw [show a - b = (a - y0) - (b - y0) by abel]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left (mD a ha y0 hy0)) hy0'
      · exact Submodule.mem_sup_left (mD a ha b hb)
    · rw [Submodule.span_singleton_le_iff_mem, vectorSpan_def]
      exact Submodule.subset_span (Set.mem_vsub.2 ⟨y, Set.mem_insert _ _, y0,
        Set.mem_insert_of_mem _ hy0, rfl⟩)
  have hvD : y - y0 ∉ D := fun h => hy <| by
    have hm := AffineSubspace.vadd_mem_of_mem_direction
      (by rw [direction_affineSpan]; exact h) (subset_affineSpan ℝ S hy0)
    rwa [vadd_eq_add, sub_add_cancel] at hm
  have hinf : D ⊓ Submodule.span ℝ {y - y0} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro w ⟨hwD, hwS⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hwS
    by_cases hs : s = 0
    · simp [hs]
    · exfalso; apply hvD
      simpa [smul_smul, inv_mul_cancel₀ hs] using Submodule.smul_mem D s⁻¹ hwD
  have hvyne : (y - y0 : V3) ≠ 0 := fun h0 => hvD (h0 ▸ Submodule.zero_mem D)
  have hfr : Module.finrank ℝ (vectorSpan ℝ (insert y S)) = Module.finrank ℝ D + 1 := by
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq D (Submodule.span ℝ {y - y0})
    rw [← hvec, hinf, finrank_bot, finrank_span_singleton hvyne] at h2; omega
  rw [affDim, ite_eq_right (Set.ne_empty_iff_nonempty.mpr ⟨y, Set.mem_insert _ _⟩),
    affDim, ite_eq_right (Set.ne_empty_iff_nonempty.mpr ⟨y0, hy0⟩), hfr]
  push_cast; rfl

private theorem p18cc_affDim_zero_sing {S : Set V3} (h : affDim S = 0) : ∃ a : V3, S = {a} := by
  have hne : S ≠ ∅ := fun he => by rw [he, affDim_empty] at h; norm_num at h
  obtain ⟨a, ha⟩ := Set.ne_empty_iff_nonempty.mp hne
  rw [affDim, ite_eq_right hne] at h
  have hbot : vectorSpan ℝ S = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  refine ⟨a, Set.ext fun b => ⟨fun hb => ?_, fun hb => hb.symm ▸ ha⟩⟩
  have hdir : (b - a : V3) ∈ vectorSpan ℝ S :=
    Submodule.subset_span (Set.mem_vsub.2 ⟨b, hb, a, ha, rfl⟩)
  rw [hbot, Submodule.mem_bot] at hdir
  exact sub_eq_zero.mp hdir

private theorem p18cc_YBZFUPO {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V ul) :
    ∃ p1 p2 : V3, voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3) ∧ p1 ≠ p2 ∧
      ∀ f, FacetOf f (voronoiList V ul) → f = {p1} ∨ f = {p2} := by
  have hdim : affDim (voronoiList V ul) = 1 := by
    have := AFF_DIM_VORONOI_LIST V ul 2 hl'.1; omega
  obtain ⟨F, hFfin, hFconv⟩ := POLYTOPE_VORONOI_LIST_BARV V ul 2 hp hs hl'.1
  have hface := FaceOf.refl (CONVEX_VORONOI_LIST V ul)
  obtain ⟨a, b, hab⟩ := EXPAND_EDGE_POLYTOPE ⟨F, hFfin, hFconv.symm⟩
    ⟨hface.1, hface.2.1, hface.2.2⟩ (by simpa only [affDim_p7, affDim] using hdim)
  have hne : a ≠ b := fun he => by
    subst he; rw [hab, segment_same, affDim_singleton] at hdim; norm_num at hdim
  refine ⟨a, b, hab.trans (convexHull_pair a b).symm, hne, fun f hf => ?_⟩
  rw [hab] at hf
  obtain ⟨x, rfl⟩ := p18cc_affDim_zero_sing (show affDim f = 0 by
    have := hf.2.2; rw [(affDim_segment a b).2 hne] at this; omega)
  rcases (EXTREME_POINT_OF_SEGMENT a b x).1 (faceOf_sing.1 hf.1) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem p18cc_dist_sq_diff (x a b : V3) :
    (a - b) ⬝ᵥ (2 • x - (a + b)) = ‖x - b‖ ^ 2 - ‖x - a‖ ^ 2 := by
  rw [Kepler.Geom.norm_sq_eq_dot (x - b), Kepler.Geom.norm_sq_eq_dot (x - a)]
  simp only [WithLp.ofLp_sub, dotProduct_sub, dotProduct_smul, dotProduct_add, dotProduct_comm]
  ring

private theorem p18cc_dist_half_plane (x a b : V3) :
    (dist x a ≤ dist x b ↔ 0 ≤ (a - b) ⬝ᵥ (2 • x - (a + b))) ∧
    (dist x a = dist x b ↔ (a - b) ⬝ᵥ (2 • x - (a + b)) = 0) ∧
    (dist x a < dist x b ↔ 0 < (a - b) ⬝ᵥ (2 • x - (a + b))) := by
  rw [dist_eq_norm, dist_eq_norm, p18cc_dist_sq_diff]
  have h1 := norm_nonneg (x - a)
  have h2 := norm_nonneg (x - b)
  refine ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩

private theorem p18cc_FUZBZGI_0 {V : Set V3} {ul : List V3} {p1 p2 : V3} {t1 t2 : ℝ}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hv : voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3)) (hne : p1 ≠ p2)
    (hc : circumcenter (setOfList ul) = t1 • p1 + t2 • p2) (hts : t1 + t2 = 1) :
    0 < t2 := by
  have hlen : ul.length = 3 := hl'.1.1
  have hfac1 : FacetOf {p1} (voronoiList V ul) := by
    rw [hv, convexHull_pair]; exact FACET_OF_SEGMENT p1 p2 hne
  obtain ⟨vl, hbar3, htr, hom⟩ := NWVRFMF hp hs hl' hfac1
  have hvl4 : vl.length = 4 := hbar3.1
  have hsub : setOfList ul ⊆ setOfList vl := htr ▸ SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET vl 2 (by omega)
  have hhdvmem : hdV vl ∈ setOfList vl := HD_IN_SET_OF_LIST vl (by omega)
  have helV3mem : elV vl 3 ∈ setOfList vl := by
    rw [show elV vl 3 = vl[3] from List.getD_eq_getElem (l := vl) (0 : V3) (by omega)]
    exact List.getElem_mem (by omega)
  have helV3V : elV vl 3 ∈ V := BARV_SUBSET V 3 vl hbar3 helV3mem
  have helV3notin : elV vl 3 ∉ setOfList ul := by
    intro hmem
    have hspec : (truncateSimplex 2 vl).length = 3 ∧ initialSublist (truncateSimplex 2 vl) vl :=
      Classical.epsilon_spec (p := fun xl : List V3 => xl.length = 3 ∧ initialSublist xl vl)
        ⟨vl.take 3, List.length_take_of_le (by omega),
          ⟨vl.drop 3, (List.take_append_drop 3 vl).symm⟩⟩
    obtain ⟨yl, hyl⟩ := hspec.2
    have hyl1 : yl.length = 1 := by have := congrArg List.length hyl; simp at this; omega
    obtain ⟨y, rfl⟩ : ∃ y, yl = [y] := by
      rcases yl with _ | ⟨y, _ | _⟩
      · simp at hyl1
      · exact ⟨y, rfl⟩
      · simp at hyl1
    have hy3 : elV vl 3 = y := by
      change vl.getD 3 0 = y
      rw [hyl, List.getD_append_right _ _ _ _ (by omega), hspec.1]; simp
    have hsub' : setOfList vl ⊆ setOfList ul := fun x hx => by
      rw [setOfList, Set.mem_ofPred_eq, hyl, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact htr ▸ hx
      · exact hy3 ▸ hmem
    have h1 := MHFTTZN1 V vl 3 hp hbar3
    have h2 := MHFTTZN1 V ul 2 hp hl'.1
    rw [Set.Subset.antisymm hsub' hsub] at h1; omega
  have hcirc : circumcenter (setOfList vl) = p1 := by
    obtain ⟨a, hcell, hca, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V vl hp hs hbar3
    have hmem : omegaList V vl ∈ voronoiList V vl := OMEGA_LIST_IN_VORONOI_LIST V vl 3 hbar3
    rw [hcell, Set.mem_singleton_iff] at hmem
    rw [← hca, ← hmem, hom]
  have hd1 : (hdV ul - elV vl 3) ⬝ᵥ (2 • p1 - (hdV ul + elV vl 3)) = 0 := by
    refine (p18cc_dist_half_plane p1 (hdV ul) (elV vl 3)).2.1.mp ?_
    have hhdveq : hdV vl = hdV ul := by
      have := HD_TRUNCATE_SIMPLEX vl 2 (by omega); rw [htr] at this; exact this.symm
    rw [← hcirc, ← hhdveq]
    exact (HL_PROPERTIES V vl 3 hp hbar3 (hdV vl) hhdvmem).trans
      (HL_PROPERTIES V vl 3 hp hbar3 (elV vl 3) helV3mem).symm
  have hd2 : 0 ≤ (hdV ul - elV vl 3) ⬝ᵥ (2 • p2 - (hdV ul + elV vl 3)) := by
    refine (p18cc_dist_half_plane p2 (hdV ul) (elV vl 3)).1.mp ?_
    have hp2mem : p2 ∈ voronoiList V ul := hv ▸ IN_SET_IMP_IN_CONVEX_HULL_SET p2 {p1, p2} (by simp)
    exact VORONOI_LIST_SUBSET_VORONOI_CLOSED V ul (by omega) hp2mem (elV vl 3) helV3V
  have hXY := XYOFCGX V (setOfList ul) (circumcenter (setOfList ul)) hp
    (BARV_SUBSET V 2 ul hl'.1) (BARV_AFFINE_INDEPENDENT V ul 2 hp hl'.1) rfl hl'.2
    (hdV ul) (elV vl 3) (HD_IN_SET_OF_LIST ul (by omega)) ⟨helV3V, helV3notin⟩
  have hposdot : 0 < (hdV ul - elV vl 3) ⬝ᵥ (2 • circumcenter (setOfList ul) - (hdV ul + elV vl 3)) :=
    (p18cc_dist_half_plane _ _ _).2.2.mp (by rwa [dist_comm _ (hdV ul), dist_comm _ (elV vl 3)])
  have hvec : 2 • circumcenter (setOfList ul) - (hdV ul + elV vl 3) =
      t1 • (2 • p1 - (hdV ul + elV vl 3)) + t2 • (2 • p2 - (hdV ul + elV vl 3)) := by
    rw [hc, show t1 = 1 - t2 by linarith]; module
  have hvecPi : (2 • (circumcenter (setOfList ul)).ofLp - ((hdV ul).ofLp + (elV vl 3).ofLp)) =
      t1 • (2 • p1.ofLp - ((hdV ul).ofLp + (elV vl 3).ofLp)) +
      t2 • (2 • p2.ofLp - ((hdV ul).ofLp + (elV vl 3).ofLp)) := by
    simpa using congrArg WithLp.ofLp hvec
  have hdot : (hdV ul - elV vl 3) ⬝ᵥ (2 • circumcenter (setOfList ul) - (hdV ul + elV vl 3)) =
      t1 * ((hdV ul - elV vl 3) ⬝ᵥ (2 • p1 - (hdV ul + elV vl 3))) +
      t2 * ((hdV ul - elV vl 3) ⬝ᵥ (2 • p2 - (hdV ul + elV vl 3))) := by
    rw [hvecPi, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hdot, hd1, mul_zero, zero_add] at hposdot
  nlinarith

private theorem p18cc_CHI_MSB_ADDITIVE (ul : List V3) (p1 p2 : V3) (t1 t2 : ℝ) (ht : t1 + t2 = 1) :
    chiMsb ul (t1 • p1 + t2 • p2) = t1 * chiMsb ul p1 + t2 * chiMsb ul p2 := by
  have key : t1 • p1 + t2 • p2 - ul[0]! = t1 • (p1 - ul[0]!) + t2 • (p2 - ul[0]!) := by
    rw [show t1 = 1 - t2 by linarith]; module
  simp only [chiMsb]
  rw [key, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

private theorem p18cc_AFFINE_IMP_CHI_MSB_0 (ul : List V3) (p : V3) (hlen : ul.length = 3)
    (hp : p ∈ affineSpan ℝ (setOfList ul)) : chiMsb ul p = 0 := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
  have hset : setOfList [a, b, c] = ({a, b, c} : Set V3) := by ext; simp [setOfList]
  rw [hset] at hp
  have hdir : (p -ᵥ a : V3) ∈ vectorSpan ℝ ({a, b, c} : Set V3) :=
    direction_affineSpan ℝ ({a, b, c} : Set V3) ▸
      AffineSubspace.vsub_mem_direction hp (mem_affineSpan ℝ (by simp))
  obtain ⟨r2, r3, hv2⟩ := Submodule.mem_span_pair.1 (p18cc_vectorSpan_triple_le a b c hdir)
  have hrow : ((p - a : V3) : Fin 3 → ℝ) =
      (-r2) • ((b - a : V3) : Fin 3 → ℝ) + (-r3) • ((c - a : V3) : Fin 3 → ℝ) := by
    change WithLp.ofLp (p -ᵥ a) = _
    rw [← hv2]; ext i; simp [Pi.sub_apply]; ring
  have hdet : chiMsb [a, b, c] p =
      Matrix.det ![((p - a : V3) : Fin 3 → ℝ), ((b - a : V3) : Fin 3 → ℝ),
        ((c - a : V3) : Fin 3 → ℝ)] := by
    simp only [chiMsb, List.getElem!_cons_succ, List.getElem!_cons_zero]
    rw [dotProduct_comm, triple_product_eq_det]
  rw [hdet, hrow]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem p18cc_JDHAWAY_0 {V : Set V3} {ul : List V3} {p1 p2 : V3} {t1 t2 : ℝ}
    (hp : Packing V) (hl' : leaf V ul)
    (hv : voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3)) (hne : p1 ≠ p2)
    (hc : circumcenter (setOfList ul) = t1 • p1 + t2 • p2) (hts : t1 + t2 = 1)
    (ht2 : 0 < t2) : chiMsb ul p1 ≠ 0 := by
  intro hchi
  have hlen : ul.length = 3 := hl'.1.1
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
  have hcop : Coplanar (insert p1 (setOfList [a, b, c])) := by
    have hins : insert p1 (setOfList [a, b, c]) = ({a, b, c, p1} : Set V3) := by
      ext; simp [setOfList]; tauto
    rw [hins]; by_contra hnc
    exact coplanar_cross_dot a b c p1 hnc (by simpa [chiMsb] using hchi)
  have haff : p1 ∈ (affineSpan ℝ (setOfList [a, b, c]) : Set V3) := by
    by_contra hcon
    have hdim := MHFTTZN1 V [a, b, c] 2 hp hl'.1
    have hins := p18cc_affDim_insert (setOfList [a, b, c]) p1 ⟨a, by simp [setOfList]⟩ hcon
    have hle := p18cc_COPLANAR_IMP_AFF_DIM hcop
    omega
  have hv2 : p1 ∈ (affineSpan ℝ (voronoiList V [a, b, c]) : Set V3) := by
    rw [hv, affineSpan_convexHull]; exact mem_affineSpan ℝ (by simp)
  have hmem : p1 ∈ (affineSpan ℝ (voronoiList V [a, b, c]) : Set V3) ∩
      (affineSpan ℝ (setOfList [a, b, c]) : Set V3) := ⟨hv2, haff⟩
  rw [MHFTTZN3 V [a, b, c] 2 hp hl'.1, Set.mem_singleton_iff] at hmem
  have hz2 : t2 • p1 = t2 • p2 := by
    have h1 : t1 • p1 + t2 • p1 = t1 • p1 + t2 • p2 := by rw [← add_smul, hts, one_smul, ← hc, ← hmem]
    exact add_left_cancel h1
  exact hne (smul_right_injective V3 ht2.ne' hz2)

/-! ## Leaf-cell parameter existence and definitions -/

theorem cc_pe_exists (V : Set V3) (ul : List V3) :
    ∃ p1 p2 : V3, Packing V → saturated V → leaf V ul →
      voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3) ∧ p1 ≠ p2 ∧
        0 < chiMsb ul p1 := by
  by_cases hcond : Packing V ∧ saturated V ∧ leaf V ul
  · obtain ⟨hp, hs, hhl⟩ := hcond
    obtain ⟨q1, q2, hv, hne, -⟩ := p18cc_YBZFUPO hp hs hhl
    have hspan : circumcenter (setOfList ul) ∈ (affineSpan ℝ (voronoiList V ul) : Set V3) := by
      have h0 : circumcenter (setOfList ul) ∈ ({circumcenter (setOfList ul)} : Set V3) := rfl
      rw [← MHFTTZN3 V ul 2 hp hhl.1] at h0; exact h0.1
    rw [hv, affineSpan_convexHull] at hspan
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hspan
    have hcc : circumcenter (setOfList ul) = (1 - r) • q1 + r • q2 := by
      rw [← hr, AffineMap.lineMap_apply_module]
    have ht2 : 0 < r := p18cc_FUZBZGI_0 hp hs hhl hv hne hcc (by ring)
    have hv' : voronoiList V ul = convexHull ℝ ({q2, q1} : Set V3) := by rw [hv, Set.pair_comm]
    have ht1 : 0 < 1 - r := p18cc_FUZBZGI_0 hp hs hhl hv' hne.symm (by rw [hcc]; abel) (by ring)
    by_cases hchi : 0 < chiMsb ul q1
    · exact ⟨q1, q2, fun _ _ _ => ⟨hv, hne, hchi⟩⟩
    · have hn0 := p18cc_JDHAWAY_0 hp hhl hv hne hcc (by ring) ht2
      have hlt : chiMsb ul q1 < 0 := lt_of_le_of_ne (le_of_not_gt hchi) hn0
      have hz := p18cc_AFFINE_IMP_CHI_MSB_0 ul (circumcenter (setOfList ul)) hhl.1.1
        (BARV_CIRCUMCENTER_EXISTS V ul 2 hp hhl.1)
      have hadd := p18cc_CHI_MSB_ADDITIVE ul q1 q2 (1 - r) r (by ring)
      rw [← hcc, hz] at hadd
      exact ⟨q2, q1, fun _ _ _ => ⟨hv', hne.symm, by nlinarith⟩⟩
  · exact ⟨0, 0, fun hp hs hl' => absurd ⟨hp, hs, hl'⟩ hcond⟩

noncomputable def ccPe1 (V : Set V3) (ul : List V3) : V3 :=
  Classical.choose (cc_pe_exists V ul)

noncomputable def ccPe2 (V : Set V3) (ul : List V3) : V3 :=
  Classical.choose (Classical.choose_spec (cc_pe_exists V ul))

theorem CC_PE_FACET_OF {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    FacetOf {ccPe1 V ul} (voronoiList V ul) := by
  obtain ⟨hhull, hne, -⟩ := Classical.choose_spec (Classical.choose_spec (cc_pe_exists V ul)) hp hs hl'
  rw [hhull, convexHull_pair]
  exact FACET_OF_SEGMENT _ _ hne

theorem cc_uh_exists (V : Set V3) (ul : List V3) :
    ∃ vl : List V3, Packing V → saturated V → leaf V ul →
      barV V 3 vl ∧ truncateSimplex 2 vl = ul ∧ omegaList V vl = ccPe1 V ul := by
  by_cases hx : Packing V ∧ saturated V ∧ leaf V ul
  · obtain ⟨hp, hs, hl'⟩ := hx
    obtain ⟨vl, hbar, htr, hom⟩ := NWVRFMF hp hs hl' (CC_PE_FACET_OF hp hs hl')
    exact ⟨vl, fun _ _ _ => ⟨hbar, htr, hom⟩⟩
  · exact ⟨[0, 0, 0, 0], fun hp hs hl' => absurd ⟨hp, hs, hl'⟩ hx⟩

noncomputable def ccUh (V : Set V3) (ul : List V3) : List V3 :=
  Classical.choose (cc_uh_exists V ul)

def ccKe (V : Set V3) (ul : List V3) : ℕ :=
  if hl (ccUh V ul) < Real.sqrt 2 then 4 else 3

def ccA0 (ul : List V3) : Set V3 := affGt {ul[0]!, ul[1]!} {ul[2]!}

def ccCell (V : Set V3) (ul : List V3) : Set V3 := mcell (ccKe V ul) V (ccUh V ul)

noncomputable def arcLength (a b c : ℝ) : ℝ :=
  Real.pi / 2 +
    atn2 (Real.sqrt (upsX (a * a) (b * b) (c * c))) (c * c - a * a - b * b)

def selectd {α : Type*} [Nonempty α] (P : α → Prop) (d : α) : α :=
  if ∃ r, P r then Classical.epsilon P else d

def complexDot (z1 z2 : ℂ) : ℝ := z1.re * z2.re + z1.im * z2.im

noncomputable def normalize (v : V3) : V3 := (‖v‖ : ℝ)⁻¹ • v

def SUM_GAMMAX_LMFUN_ESTIMATE_concl : Prop :=
  ∀ V : Set V3, ∃ c : ℝ, ∀ r : ℝ, saturated V → Packing V → 1 ≤ r →
    cellClusterInequality V → TSKAJXY_statement →
    c * r ^ 2 ≤ setSum {X | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
      (fun X => gammaX V X lmfun)

end

end Kepler.Text
