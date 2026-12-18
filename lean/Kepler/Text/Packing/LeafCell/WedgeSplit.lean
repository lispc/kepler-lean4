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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Kepler.Text.Packing.LeafCell.Defs
public import Kepler.Text.Packing.LeafCell.ArclengthMono
public import Kepler.Text.Packing.LeafCell.CellConvexity
public import Kepler.Text.Packing.LeafCell.Compatibility

@[expose] public section

/-!
# Leaf Cells: Azimuth Base-Shift and Wedge Decomposition

Flyspeck source: `packing/leaf_cell.hl` (lines 3529–3950).

Proves azimuth base-shift monotonicity (`AZIM_BASE_SHIFT_LE`), closed-wedge
splitting (`WEDGE_GE_SPLIT`), open-segment midpoint and affine-wedge inclusions
(`AFF_GT_0_2`, `MIDPOINT_IN_CONV0`, `WEDGE_INTER_AFF_GE`, `AFF_GE_SUBSET_WEDGE_GE`,
`BDXKHTW_PREP_LEMMA`, `WEDGE_SUBSET_WEDGE_GE`, `AFF_INTER_IMP_COPLANAR`, `ADD_NN_ZERO`).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical

noncomputable section

/-- HOL `AZIM_BASE_SHIFT_LE` (leaf_cell.hl:3529-3547), via two applications of
fan.hl:1698 `sum4_azim_fan` (the three-point azimuth addition) and linear
arithmetic. -/
theorem AZIM_BASE_SHIFT_LE (x y b1 b2 w1 w2 : V3)
    (h1 : ¬Collinear3 x y b1) (h2 : ¬Collinear3 x y b2) (h3 : ¬Collinear3 x y w1)
    (h4 : ¬Collinear3 x y w2)
    (h5 : azim x y b1 b2 ≤ azim x y b1 w1) (h6 : azim x y b1 b2 ≤ azim x y b1 w2) :
    azim x y b1 w2 - azim x y b1 w1 = azim x y b2 w2 - azim x y b2 w1 := by
  have hyx : y ≠ x := fun he => h1 (collinear3_of_eq he)
  have e1 := sum4_azim_fan hyx h1 h2 h4 h6
  have e2 := sum4_azim_fan hyx h1 h2 h3 h5
  linarith

/-- HOL `WEDGE_GE_SPLIT` (leaf_cell.hl:3548-3611): inserting an interior ray
splits the closed wedge into two closed wedges (`AZIM_BASE_SHIFT_LE`). -/
theorem WEDGE_GE_SPLIT (u0 u1 u2 u3 w : V3)
    (h2 : ¬Collinear3 u0 u1 u2) (h3 : ¬Collinear3 u0 u1 u3)
    (hw : w ∈ wedge u0 u1 u2 u3) :
    ¬Collinear3 u0 u1 w ∧
      wedgeGe u0 u1 u2 u3 = wedgeGe u0 u1 u2 w ∪ wedgeGe u0 u1 w u3 := by
  rw [wedge, Set.mem_ofPred_eq] at hw
  refine ⟨hw.1, Set.ext fun x => ?_⟩
  simp only [wedgeGe, Set.mem_union, Set.mem_ofPred_eq]
  by_cases hcol : Collinear3 u0 u1 x
  · have hx0 : azim u0 u1 u2 x = 0 := by simp only [azim, hcol, or_true, ↓reduceIte]
    rw [hx0]
    exact ⟨fun _ => Or.inl ⟨le_rfl, hw.2.1.le⟩, fun _ => ⟨le_rfl, azim_nonneg u0 u1 u2 u3⟩⟩
  · rcases le_or_gt (azim u0 u1 u2 x) (azim u0 u1 u2 w) with hle | hgt
    · exact ⟨fun _ => Or.inl ⟨azim_nonneg u0 u1 u2 x, hle⟩,
        fun hx => ⟨azim_nonneg u0 u1 u2 x,
          hx.elim (fun h => h.2.trans hw.2.2.le) (fun _ => hle.trans hw.2.2.le)⟩⟩
    · have hshift := AZIM_BASE_SHIFT_LE u0 u1 u2 w x u3 h2 hw.1 hcol h3 hgt.le hw.2.2.le
      constructor
      · intro hx; exact Or.inr ⟨azim_nonneg u0 u1 w x, by linarith⟩
      · rintro (hx | hx)
        · exact ⟨hx.1, hx.2.trans hw.2.2.le⟩
        · exact ⟨azim_nonneg u0 u1 u2 x, by linarith⟩

/-- HOL `AFF_GT_0_2` (leaf_cell.hl:3589-3602, proved unconditionally by
`AFF_TAC`). -/
theorem AFF_GT_0_2 (v w : V3) :
    conv0 {v, w} = {y | ∃ t2 t3 : ℝ, 0 < t2 ∧ 0 < t3 ∧ t2 + t3 = 1 ∧
      y = t2 • v + t3 • w} := by
  refine Set.ext fun y => ?_
  rw [conv0, affGt, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hvec, hpos, hone⟩
    by_cases hvw : v = w
    · subst hvw
      have h1 : hfin.toFinset = ({v} : Finset V3) := by ext z; simp
      rw [h1, Finset.sum_singleton] at hvec hone
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hvec, hone]; module⟩
    · have h1 : hfin.toFinset = ({v, w} : Finset V3) := by ext z; simp
      rw [h1, Finset.sum_insert (by simp [hvw]), Finset.sum_singleton] at hvec hone
      exact ⟨f v, f w, hpos v (Set.mem_insert _ _),
        hpos w (Set.mem_insert_of_mem _ (Set.mem_singleton _)), hone, hvec⟩
  · rintro ⟨t2, t3, h2, h3, h4, h5⟩
    have hfin : (∅ ∪ {v, w} : Set V3).Finite :=
      Set.finite_empty.union ((Set.finite_singleton w).insert v)
    by_cases hvw : v = w
    · subst hvw
      have h1 : hfin.toFinset = ({v} : Finset V3) := by ext z; simp
      refine ⟨fun _ => 1, hfin, ?_, fun _ _ => zero_lt_one, by rw [h1, Finset.sum_singleton]⟩
      rw [h1, Finset.sum_singleton, h5, ← add_smul, h4, one_smul]
    · have h1 : hfin.toFinset = ({v, w} : Finset V3) := by ext z; simp
      refine ⟨fun z => if z = v then t2 else if z = w then t3 else 0, hfin, ?_, ?_, ?_⟩
      · rw [h1, Finset.sum_insert (by simp [hvw]), Finset.sum_singleton, h5]
        simp [Ne.symm hvw]
      · intro z hz
        rcases hz with rfl | rfl <;> simp [Ne.symm hvw, h2, h3]
      · rw [h1, Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
        simp [Ne.symm hvw, h4]

/-- HOL `MIDPOINT_IN_CONV0` (leaf_cell.hl:3659-?). -/
theorem MIDPOINT_IN_CONV0 (p q : V3) :
    ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) ∈ conv0 {p, q} := by
  rw [AFF_GT_0_2]
  exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩

/-- HOL `WEDGE_INTER_AFF_GE` (leaf_cell.hl:3710-3743): the open wedge is
disjoint from both bounding half-planes of the axis. -/
theorem WEDGE_INTER_AFF_GE (u0 u1 v1 v2 : V3) :
    wedge u0 u1 v1 v2 ∩ affGe {u0, u1} {v1} = ∅ ∧
      wedge u0 u1 v1 v2 ∩ affGe {u0, u1} {v2} = ∅ := by
  constructor
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Set.mem_inter_iff, wedge, Set.mem_ofPred_eq] at hx
    by_cases h1 : Collinear3 u0 u1 v1
    · simp only [azim, h1, true_or, ↓reduceIte] at hx; norm_num at hx
    · have h0 := (pa18_azim_zero_affGe h1).2 hx.2
      rw [h0] at hx; norm_num at hx
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Set.mem_inter_iff, wedge, Set.mem_ofPred_eq] at hx
    by_cases hcolx : Collinear3 u0 u1 x
    · simp only [azim, hcolx, or_true, ↓reduceIte] at hx; norm_num at hx
    · have hv2n : ¬Collinear3 u0 u1 v2 := fun hc => by
        have h0 : azim u0 u1 v1 v2 = 0 := by simp only [azim, hc, or_true, ↓reduceIte]
        linarith [hx.1.2.2, azim_nonneg u0 u1 v1 x]
      have hv1n : ¬Collinear3 u0 u1 v1 := fun hc => by
        simp only [azim, hc, true_or, ↓reduceIte] at hx; norm_num at hx
      have hgt := pa18_affGe_affGt_of_ncol hv2n hcolx hx.2
      rw [(azim_eq_azim_iff hv1n hv2n hcolx).2 hgt] at hx
      norm_num at hx

/-- HOL `AFF_GE_SUBSET_WEDGE_GE` (leaf_cell.hl:3744-3766): each bounding
half-plane lies in the closed wedge. -/
theorem AFF_GE_SUBSET_WEDGE_GE (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1)
    (h2 : ¬Collinear3 u0 u1 v2) :
    affGe {u0, u1} {v1} ⊆ wedgeGe u0 u1 v1 v2 ∧ affGe {u0, u1} {v2} ⊆ wedgeGe u0 u1 v1 v2 := by
  constructor
  · intro x hx
    rw [wedgeGe, Set.mem_ofPred_eq]
    exact ⟨azim_nonneg u0 u1 v1 x,
      ((pa18_azim_zero_affGe h1).2 hx).symm ▸ azim_nonneg u0 u1 v1 v2⟩
  · intro x hx
    have h0 : azim u0 u1 v2 x = 0 := (pa18_azim_zero_affGe h2).2 hx
    rw [wedgeGe, Set.mem_ofPred_eq]
    refine ⟨azim_nonneg u0 u1 v1 x, ?_⟩
    by_cases hcolx : Collinear3 u0 u1 x
    · simp only [azim, hcolx, or_true, ↓reduceIte]; exact azim_nonneg u0 u1 v1 v2
    · have hgt := (azim_eq_zero_iff_alt h2 hcolx).1 h0
      rw [(azim_eq_azim_iff h1 h2 hcolx).2 hgt]

private theorem pa18w3_ne {a b c : V3} (h : ¬Collinear3 a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨fun h0 => h ?_, fun h0 => h ?_, fun h0 => h ?_⟩
  · subst h0; exact (collinear_pair ℝ a c).subset (by intro w; simp)
  · subst h0; exact (collinear_pair ℝ a b).subset (by intro w; simp [or_comm])
  · subst h0; exact (collinear_pair ℝ a b).subset (by intro w; simp)

private theorem pa18w3_affsign_mem_affSpan {s t : Set V3} {sgn : ℝ → Prop} {v : V3}
    (hv : Affsign sgn s t v) : v ∈ (affineSpan ℝ (s ∪ t) : Set V3) := by
  obtain ⟨f, hfin, hvec, -, hone⟩ := hv
  by_cases hF : hfin.toFinset = ∅
  · rw [hF, Finset.sum_empty] at hone
    norm_num at hone
  · obtain ⟨w₀, hw₀F⟩ := Finset.ne_empty_iff_nonempty.mp hF
    have hw₀S : w₀ ∈ (s ∪ t : Set V3) := (Set.Finite.mem_toFinset hfin).1 hw₀F
    have key : v - w₀ = ∑ w ∈ hfin.toFinset, f w • (w - w₀) := by
      have h1 : (∑ w ∈ hfin.toFinset, f w • (w - w₀) : V3)
          = (∑ w ∈ hfin.toFinset, f w • w) - (∑ w ∈ hfin.toFinset, f w) • w₀ := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => smul_sub _ _ _
      rw [h1, hvec, hone, one_smul]
    have hd : (v - w₀ : V3) ∈ vectorSpan ℝ (s ∪ t : Set V3) := by
      rw [vectorSpan_def, key]
      exact Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_vsub.2 ⟨w, (Set.Finite.mem_toFinset hfin).1 hw, w₀, hw₀S, rfl⟩))
    have hvv : v = (v -ᵥ w₀) +ᵥ w₀ := (vsub_vadd v w₀).symm
    rw [SetLike.mem_coe, hvv,
      AffineSubspace.vadd_mem_iff_mem_direction (v -ᵥ w₀) (subset_affineSpan ℝ (s ∪ t : Set V3) hw₀S),
      direction_affineSpan]
    exact hd

private theorem pa18w3_nullSet_affGe2 (u0 u1 v : V3) :
    nullSet (affGe ({u0, u1} : Set V3) ({v} : Set V3)) := by
  refine pa18_coplanar_measure_null ⟨u0, u1, v, fun x hx => ?_⟩ subset_rfl
  rw [← show (({u0, u1} : Set V3) ∪ {v}) = ({u0, u1, v} : Set V3) from by
    ext w; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
  exact pa18w3_affsign_mem_affSpan hx

/-- HOL `BDXKHTW_PREP_LEMMA` (leaf_cell.hl:3767-3903). -/
theorem BDXKHTW_PREP_LEMMA {V : Set V3} {X : Set V3} {u0 u1 v1 v2 : V3}
    (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V [u0, u1, v1]) (hl2 : leaf V [u0, u1, v2])
    (hX : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (_haz : azim u0 u1 v1 v2 ≠ 0)
    (hy : ∃ y, y ∈ X ∩ wedge u0 u1 v1 v2)
    (hx : ∃ x, x ∈ X ∧ x ∉ wedgeGe u0 u1 v1 v2) :
    Convex ℝ X ∧ u0 ≠ u1 ∧ ¬Collinear3 u0 u1 v1 ∧ ¬Collinear3 u0 u1 v2 ∧
      ∃ p q, p ∈ X ∩ wedge u0 u1 v1 v2 ∧ q ∈ X \ wedgeGe u0 u1 v1 v2 ∧
        ¬Coplanar ({p, q, u0, u1} : Set V3) ∧
        p ∉ affGe {u0, u1} {v1} ∪ affGe {u0, u1} {v2} ∧
        q ∉ affGe {u0, u1} {v1} ∪ affGe {u0, u1} {v2} := by
  simp only [mcellSet, Set.mem_ofPred_eq] at hX
  obtain ⟨k, ul, hXk, hbar⟩ := hX
  have hnullX : ¬nullSet X := fun hn => by
    rw [hXk] at hn he; rw [BumpP4.RIJRIED V ul k hn] at he; exact he
  have hk2 : 2 ≤ k := by
    by_contra hc
    rw [hXk] at he; rw [BumpP4.EDGE_IMP_K2 V ul k hs hp hbar (by omega)] at he; exact he
  have hconv : Convex ℝ X := hXk ▸ MCELL_CONVEX hs hp hbar hk2
  have hn1 : ¬Collinear3 u0 u1 v1 := by simpa using GBEWYFX hp hs hl1
  have hn2 : ¬Collinear3 u0 u1 v2 := by simpa using GBEWYFX hp hs hl2
  have h01 : u0 ≠ u1 := (pa18w3_ne hn1).1
  obtain ⟨y, hy⟩ := hy
  obtain ⟨x, hx⟩ := hx
  let s : Set V3 := affGe {u0, u1} {v1} ∪ affGe {u0, u1} {v2}
  have hnulls : nullSet s :=
    MeasureTheory.measure_union_null (pa18w3_nullSet_affGe2 u0 u1 v1) (pa18w3_nullSet_affGe2 u0 u1 v2)
  have hWIA := WEDGE_INTER_AFF_GE u0 u1 v1 v2
  have hys : y ∉ s := fun hc => hc.elim
    (fun h => Set.notMem_empty y (hWIA.1 ▸ ⟨hy.2, h⟩))
    (fun h => Set.notMem_empty y (hWIA.2 ▸ ⟨hy.2, h⟩))
  have hxs : x ∉ s := fun hc => hc.elim
    (fun h => hx.2 ((AFF_GE_SUBSET_WEDGE_GE u0 u1 v1 v2 hn1 hn2).1 h))
    (fun h => hx.2 ((AFF_GE_SUBSET_WEDGE_GE u0 u1 v1 v2 hn1 hn2).2 h))
  have hyX' : y ∈ (X \ s) ∩ wedge u0 u1 v1 v2 := ⟨⟨hy.1, hys⟩, hy.2⟩
  have hxX' : x ∈ (X \ s) \ wedgeGe u0 u1 v1 v2 := ⟨⟨hx.1, hxs⟩, hx.2⟩
  have hkey : ∀ z ∈ X, Collinear3 z u0 u1 → z ∈ s := fun z _ hcol => by
    have hcolz : Collinear3 u0 u1 z := by
      show Collinear ℝ ({u0, u1, z} : Set V3)
      rwa [show ({u0, u1, z} : Set V3) = {z, u0, u1} from by ext w; simp; tauto]
    have haz0 : azim u0 u1 v1 z = 0 := by simp only [azim, hcolz, or_true, ↓reduceIte]
    exact Or.inl ((pa18_azim_zero_affGe hn1).1 haz0)
  have hXsub : X ⊆ (X \ s) ∪ s := fun z hz => by by_cases hzs : z ∈ s <;> [exact Or.inr hzs; exact Or.inl ⟨hz, hzs⟩]
  have hsub : (X \ s) ⊆ ((X \ s) ∩ wedge u0 u1 v1 v2) ∪
      ((X \ s) \ wedgeGe u0 u1 v1 v2) ∪ ({u0, u1} : Set V3) := fun z hz => by
    by_cases hzw : z ∈ wedge u0 u1 v1 v2
    · exact Or.inl (Or.inl ⟨hz, hzw⟩)
    · by_cases hzwg : z ∈ wedgeGe u0 u1 v1 v2
      · rcases WEDGE_WEDGE_GE u0 u1 v1 v2 hn1 hn2 hzwg with (h | h) | h
        · exact absurd h hzw
        · exact absurd (Or.inl h) hz.2
        · exact absurd (Or.inr h) hz.2
      · exact Or.inl (Or.inr ⟨hz, hzwg⟩)
  have hncX'' : ¬Coplanar (((X \ s) ∩ wedge u0 u1 v1 v2) ∪
      ((X \ s) \ wedgeGe u0 u1 v1 v2) ∪ ({u0, u1} : Set V3)) := fun hcop =>
    hnullX (MeasureTheory.measure_mono_null hXsub
      (MeasureTheory.measure_union_null
        (pa18_coplanar_measure_null (Geom.Coplanar.subset hsub hcop) subset_rfl) hnulls))
  refine ⟨hconv, h01, hn1, hn2, ?_⟩
  by_contra hcon
  exact hncX'' (COPLANAR_UNION
    (Set.ne_empty_iff_nonempty.mpr ⟨_, hyX'⟩)
    (Set.ne_empty_iff_nonempty.mpr ⟨_, hxX'⟩)
    (fun p hp hcol => hp.1.2 (hkey p hp.1.1 hcol))
    (fun q hq hcol => hq.1.2 (hkey q hq.1.1 hcol))
    fun p hp q hq => by
      by_contra hc
      exact hcon ⟨p, q, ⟨hp.1.1, hp.2⟩, ⟨hq.1.1, hq.2⟩, hc, hp.1.2, hq.1.2⟩)

/-- HOL `WEDGE_SUBSET_WEDGE_GE` (leaf_cell.hl:3904-3912). -/
theorem WEDGE_SUBSET_WEDGE_GE (u0 u1 u2 u3 : V3) :
    wedge u0 u1 u2 u3 ⊆ wedgeGe u0 u1 u2 u3 :=
  fun _ hy => ⟨hy.2.1.le, hy.2.2.le⟩

/-- HOL `AFF_INTER_IMP_COPLANAR` (leaf_cell.hl:3913-3963). -/
theorem AFF_INTER_IMP_COPLANAR (a b c d : V3)
    (h : (affineSpan ℝ {a, b} : Set V3) ∩ (affineSpan ℝ {c, d} : Set V3) ≠ ∅) :
    Coplanar ({a, b, c, d} : Set V3) := by
  obtain ⟨x, hx1, hx2⟩ := Set.ne_empty_iff_nonempty.mp h
  refine AFF_DIM_LE_2_IMP_COPLANAR _ ?_
  have hne : ({a, b, c, d} : Set V3).Nonempty := ⟨a, by simp⟩
  rw [affDim_of_nonempty hne]
  have hdir_le : ∀ p q : V3, (affineSpan ℝ ({p, q} : Set V3)).direction ≤ Submodule.span ℝ ({q - p} : Set V3) := by
    intro p q
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert p {q}), Submodule.span_le]
    rintro z ⟨u, hu, rfl⟩
    rcases hu with hu | hu
    · rw [hu]; dsimp only; rw [vsub_self]; exact Submodule.zero_mem _
    · rw [hu]; dsimp only; rw [vsub_eq_sub]; exact Submodule.subset_span (Set.mem_singleton _)
  have hmem1 : ∀ p ∈ ({a, b} : Set V3), p - x ∈ Submodule.span ℝ ({b - a} : Set V3) := fun p hp =>
    hdir_le a b (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hp) hx1)
  have hmem2 : ∀ p ∈ ({c, d} : Set V3), p - x ∈ Submodule.span ℝ ({d - c} : Set V3) := fun p hp =>
    hdir_le c d (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hp) hx2)
  have hkey : vectorSpan ℝ ({a, b, c, d} : Set V3) ≤ Submodule.span ℝ ({b - a, d - c} : Set V3) := by
    have hle1 : Submodule.span ℝ ({b - a} : Set V3) ≤ Submodule.span ℝ ({b - a, d - c} : Set V3) :=
      Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
    have hle2 : Submodule.span ℝ ({d - c} : Set V3) ≤ Submodule.span ℝ ({b - a, d - c} : Set V3) :=
      Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert a {b, c, d}), Submodule.span_le]
    rintro z ⟨u, hu, rfl⟩
    have hmemu : u - x ∈ Submodule.span ℝ ({b - a, d - c} : Set V3) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with hu | hu | hu | hu <;> rw [hu]
      · exact hle1 (hmem1 a (by simp))
      · exact hle1 (hmem1 b (by simp))
      · exact hle2 (hmem2 c (by simp))
      · exact hle2 (hmem2 d (by simp))
    have hmemx : a - x ∈ Submodule.span ℝ ({b - a, d - c} : Set V3) := hle1 (hmem1 a (by simp))
    change (u - a : V3) ∈ Submodule.span ℝ ({b - a, d - c} : Set V3)
    rw [show (u - a : V3) = (u - x) - (a - x) from by abel_nf]
    exact Submodule.sub_mem _ hmemu hmemx
  have hfr2 : Module.finrank ℝ (Submodule.span ℝ ({b - a, d - c} : Set V3)) ≤ 2 := by
    have hle := finrank_span_finset_le_card (R := ℝ) ({b - a, d - c} : Finset V3)
    unfold Set.finrank at hle
    rw [show (({b - a, d - c} : Finset V3) : Set V3) = ({b - a, d - c} : Set V3) from by simp] at hle
    exact hle.trans (Finset.card_insert_le _ _ |>.trans (by simp))
  exact_mod_cast (Submodule.finrank_mono hkey).trans hfr2

/-- HOL `NOT_COLLINEAR_AFF_DIM2` is proved above; `ADD_NN_ZERO` here. -/
theorem ADD_NN_ZERO (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : a * x + b * y = 0) : x = 0 ∧ y = 0 := by
  have hax : a * x = 0 := by linarith [mul_nonneg ha.le hx, mul_nonneg hb.le hy]
  have hby : b * y = 0 := by linarith [mul_nonneg ha.le hx, mul_nonneg hb.le hy]
  exact ⟨(mul_eq_zero.1 hax).resolve_left ha.ne', (mul_eq_zero.1 hby).resolve_left hb.ne'⟩


end

end Kepler.Text
