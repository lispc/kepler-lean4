module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Fan.Polytope

@[expose] public section

/-!
# Rogers-Cell Permutations and `mcell 2` Swap Invariance (`QZKSYKG.hl`, Part 1)

Port of Flyspeck `packing/QZKSYKG.hl` supporting kit:
* Convex-hull decomposition (`convexHull4Imp31`) and closest-point membership.
* `{0, 1}`-swap and tail-fixed permutation invariance (`LEFT_ACTION_LIST_1_PROPERTIES_ALT`,
  `MCELL2_PERMUTE_01`, `RVFXZBU_p14`, `ynhyjit_p14`, `ynhyjit_i3_p14`).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ## Convex hull 4 -> (3, 1) split -/

/-- HOL `CONVEX_HULL_4_IMP_3_1` (QZKSYKG.hl:26-75). -/
theorem convexHull4Imp31 {a b c d x : V3}
    (hx : x ∈ convexHull ℝ ({a, b, c, d} : Set V3)) :
    ∃ x1 : V3, ∃ t1 t2 : ℝ, x1 ∈ convexHull ℝ ({a, b, c} : Set V3) ∧
      0 ≤ t1 ∧ 0 ≤ t2 ∧ t1 + t2 = 1 ∧ x = t1 • x1 + t2 • d := by
  by_cases hd : d ∈ ({a, b, c} : Set V3)
  · refine ⟨x, 1, 0, convexHull_mono ?_ hx, by norm_num, by norm_num, by norm_num, by simp⟩
    rintro y (rfl | rfl | rfl | rfl) <;> first | exact hd | simp
  · have h4 : x ∈ convexHull ℝ ((insert d ({a, b, c} : Finset V3) : Finset V3) : Set V3) :=
      convexHull_mono (by rintro y (rfl | rfl | rfl | rfl) <;> simp) hx
    rw [Finset.convexHull_eq] at h4
    obtain ⟨w, hwpos, hwsum, hwx⟩ := h4
    rw [Finset.centerMass_eq_of_sum_1 _ id hwsum] at hwx
    simp only [id_eq] at hwx
    have hnd : d ∉ ({a, b, c} : Finset V3) := by simpa using hd
    rw [Finset.sum_insert hnd] at hwx hwsum
    have hwd0 : 0 ≤ w d := hwpos d (Finset.mem_insert_self _ _)
    have h3 : ∑ y ∈ ({a, b, c} : Finset V3), w y = 1 - w d := by linarith
    by_cases hpos1 : 0 < 1 - w d
    · have hw' : ∀ y ∈ ({a, b, c} : Finset V3), 0 ≤ (1 - w d)⁻¹ * w y := fun y hy =>
        mul_nonneg (inv_nonneg.2 hpos1.le) (hwpos y (Finset.mem_insert_of_mem hy))
      have hsum1 : ∑ y ∈ ({a, b, c} : Finset V3), (1 - w d)⁻¹ * w y = 1 := by
        rw [← Finset.mul_sum, h3, inv_mul_cancel₀ hpos1.ne']
      have hx1 : (1 - w d)⁻¹ • ∑ y ∈ ({a, b, c} : Finset V3), w y • y ∈
          convexHull ℝ ({a, b, c} : Set V3) := by
        rw [show ({a, b, c} : Set V3) = (({a, b, c} : Finset V3) : Set V3) by simp,
          Finset.convexHull_eq]
        refine ⟨fun y => (1 - w d)⁻¹ * w y, hw', hsum1, ?_⟩
        rw [Finset.centerMass_eq_of_sum_1 _ id hsum1, Finset.smul_sum]
        simp only [id_eq, smul_smul]
      refine ⟨_, 1 - w d, w d, hx1, hpos1.le, hwd0, by linarith, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ hpos1.ne', one_smul, ← hwx]; abel
    · have hpos : ∀ y ∈ ({a, b, c} : Finset V3), 0 ≤ w y := fun y hy =>
        hwpos y (Finset.mem_insert_of_mem hy)
      have hwd1 : w d = 1 := by linarith [Finset.sum_nonneg hpos]
      have hwz := (Finset.sum_eq_zero_iff_of_nonneg hpos).mp (by linarith)
      have hsum0 : ∑ y ∈ ({a, b, c} : Finset V3), w y • y = 0 :=
        Finset.sum_eq_zero fun y hy => by rw [hwz y hy, zero_smul]
      rw [hwd1, hsum0, one_smul, add_zero] at hwx
      exact ⟨a, 0, 1, subset_convexHull ℝ _ (by simp), by norm_num, by norm_num, by norm_num,
        by simp [hwx]⟩

/-! ## Closest-point, Voronoi, and `{0,1}`-swap kit -/

/-- The selected closest point of a nonempty closed set belongs to it. -/
theorem p14_closestPoint_mem {K : Set V3} {x : V3} (hne : K.Nonempty)
    (hc : IsClosed K) : closestPoint K x ∈ K := by
  obtain ⟨k0, hk0⟩ := hne
  have hcomp : IsCompact (K ∩ Metric.closedBall x (dist k0 x)) :=
    (isCompact_closedBall x (dist k0 x)).inter_left hc
  obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn ⟨k0, hk0, Metric.mem_closedBall.2 le_rfl⟩
    (continuous_const.dist continuous_id).continuousOn
  have hmin' : ∀ z ∈ K, dist x y ≤ dist x z := fun z hz => by
    by_cases hz' : z ∈ Metric.closedBall x (dist k0 x)
    · exact hmin ⟨hz, hz'⟩
    · have h2 : dist x y ≤ dist k0 x := by
        rw [dist_comm k0 x]; exact hmin ⟨hk0, Metric.mem_closedBall.2 le_rfl⟩
      have hgt : dist k0 x < dist x z := by
        rw [Metric.mem_closedBall, dist_comm] at hz'; exact lt_of_not_ge hz'
      exact h2.trans hgt.le
  exact (Classical.epsilon_spec (p := fun w : V3 => w ∈ K ∧ ∀ z ∈ K, dist x w ≤ dist x z)
    ⟨y, hy.1, hmin'⟩).1

/-- The squared norm is the self dot product. -/
theorem p14_norm_sq_dot (v : V3) :
    ‖v‖ ^ 2 = (v : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) := by
  rw [← real_inner_self_eq_norm_sq v, EuclideanSpace.inner_eq_star_dotProduct]; simp

private theorem p14_affDim_voronoiClosed {V : Set V3} {u : V3} (hp : Packing V)
    (hu : u ∈ V) : affDim (voronoiClosed V u) = 3 := by
  have hne : (voronoiClosed V u).Nonempty := ⟨u, fun _ _ => by simp⟩
  have h1 : (⊤ : Submodule ℝ V3) ≤ vectorSpan ℝ (voronoiClosed V u) := by
    rw [vectorSpan_def, ← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span (Set.mem_vsub.2 ⟨u + EuclideanSpace.basisFun (Fin 3) ℝ i, ?_, u,
      fun _ _ => by simp, by simp [vsub_eq_sub]⟩)
    intro w hw
    rcases eq_or_ne w u with rfl | hne
    · exact le_rfl
    · have hsep := Packing.dist_ge_two hp hu hw hne.symm
      have hnorm1 : dist (u + EuclideanSpace.basisFun (Fin 3) ℝ i) u = 1 := by
        rw [dist_eq_norm, add_sub_cancel_left, EuclideanSpace.basisFun_apply, PiLp.norm_single]; simp
      have htri := dist_triangle u (u + EuclideanSpace.basisFun (Fin 3) ℝ i) w
      rw [dist_comm u (u + _), hnorm1] at htri
      show dist (u + EuclideanSpace.basisFun (Fin 3) ℝ i) u ≤ _
      rw [hnorm1]; linarith
  have h2 : vectorSpan ℝ (voronoiClosed V u) = ⊤ := (le_antisymm h1 le_top).symm
  rw [affDim, ite_eq_right hne.ne_empty, h2, finrank_top]
  exact_mod_cast finrank_euclideanSpace_fin

/-- Left action of a permutation swapping `0` and `1` and fixing the tail. -/
theorem p14_leftActionList_swap01 (u0 u1 u2 u3 : V3) (p : Equiv.Perm ℕ)
    (h0 : p 0 = 1) (h1 : p 1 = 0) (hfix : ∀ j : ℕ, 2 ≤ j → p j = j) :
    leftActionList p [u0, u1, u2, u3] = [u1, u0, u2, u3] := by
  have e0 : p.symm 0 = 1 := (Equiv.symm_apply_eq p).2 h1.symm
  have e1 : p.symm 1 = 0 := (Equiv.symm_apply_eq p).2 h0.symm
  have e2 : p.symm 2 = 2 := (Equiv.symm_apply_eq p).2 (hfix 2 le_rfl).symm
  have e3 : p.symm 3 = 3 := (Equiv.symm_apply_eq p).2 (hfix 3 (by omega)).symm
  simp [leftActionList, List.range_succ, e0, e1, e2, e3]

private theorem p14_leftActionList_refl01 (u0 u1 u2 u3 : V3) (p : Equiv.Perm ℕ)
    (h0 : p 0 = 0) (h1 : p 1 = 1) (hfix : ∀ j : ℕ, 2 ≤ j → p j = j) :
    leftActionList p [u0, u1, u2, u3] = [u0, u1, u2, u3] := by
  have e0 : p.symm 0 = 0 := (Equiv.symm_apply_eq p).2 h0.symm
  have e1 : p.symm 1 = 1 := (Equiv.symm_apply_eq p).2 h1.symm
  have e2 : p.symm 2 = 2 := (Equiv.symm_apply_eq p).2 (hfix 2 le_rfl).symm
  have e3 : p.symm 3 = 3 := (Equiv.symm_apply_eq p).2 (hfix 3 (by omega)).symm
  simp [leftActionList, List.range_succ, e0, e1, e2, e3]

private theorem p14_seg_dist_eq {a b x y : V3} (h1 : dist a x = dist a y)
    (h2 : dist b x = dist b y) {p : V3} (hp : p ∈ segment ℝ a b) : dist p x = dist p y := by
  obtain ⟨α, β, -, -, hαβ, rfl⟩ := hp
  have key : ∀ z : V3, dist z x ^ 2 - dist z y ^ 2 =
      2 * inner ℝ z (y - x) + (‖x‖ ^ 2 - ‖y‖ ^ 2) := fun z => by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]; ring
  have hsq : dist (α • a + β • b) x ^ 2 = dist (α • a + β • b) y ^ 2 := by
    have φa : 2 * inner ℝ a (y - x) + (‖x‖ ^ 2 - ‖y‖ ^ 2) = 0 := by rw [← key a, h1, sub_self]
    have φb : 2 * inner ℝ b (y - x) + (‖x‖ ^ 2 - ‖y‖ ^ 2) = 0 := by rw [← key b, h2, sub_self]
    have hdiff := key (α • a + β • b)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hdiff
    linear_combination hdiff + α * φa + β * φb - (‖x‖ ^ 2 - ‖y‖ ^ 2) * hαβ
  rw [sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at hsq
  exact hsq

/-- The packing points of a `barV V 3` list lie in `V`. -/
theorem p14_mem_V_of_barV {V : Set V3} {u0 u1 u2 u3 : V3}
    (hb : barV V 3 [u0, u1, u2, u3]) :
    u0 ∈ V ∧ u1 ∈ V ∧ u2 ∈ V ∧ u3 ∈ V := by
  have hsub := BARV_SUBSET V 3 [u0, u1, u2, u3] hb
  exact ⟨hsub (by simp [setOfList]), hsub (by simp [setOfList]),
         hsub (by simp [setOfList]), hsub (by simp [setOfList])⟩

private theorem p14_barV_swap01 {V : Set V3} {u0 u1 u2 u3 : V3} (hp : Packing V)
    (hb : barV V 3 [u0, u1, u2, u3]) : barV V 3 [u1, u0, u2, u3] := by
  have hV := p14_mem_V_of_barV hb
  refine ⟨rfl, fun w ⟨⟨yl, hy⟩, hwne⟩ => ?_⟩
  have hcongr : ∀ {a b : List V3}, setOfList a = setOfList b → a.length = b.length →
      voronoiNondg V b → voronoiNondg V a := fun hs hl h => by
    simpa only [voronoiNondg, voronoiList, hs, hl] using h
  match w with
  | [] => simp at hwne
  | [x] =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hy
    rcases hy with ⟨rfl, -⟩
    refine ⟨by norm_num, fun q hq => by simp [setOfList] at hq; rw [hq]; exact hV.2.1, ?_⟩
    have hv : voronoiList V [u1] = voronoiClosed V u1 := by ext z; simp [voronoiList, voronoiSet, setOfList]
    rw [hv, p14_affDim_voronoiClosed hp hV.2.1]; norm_num
  | [x, y] =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hy
    rcases hy with ⟨rfl, rfl, -⟩
    exact hcongr (a := [u1, u0]) (b := [u0, u1]) (by ext z; simp [setOfList]; tauto) rfl
      (hb.2 [u0, u1] ⟨INITIAL_SUBLIST_APPEND [u0, u1] [u2, u3], by simp⟩)
  | [x, y, z] =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hy
    rcases hy with ⟨rfl, rfl, rfl, -⟩
    exact hcongr (a := [u1, u0, u2]) (b := [u0, u1, u2]) (by ext q; simp [setOfList]; tauto) rfl
      (hb.2 [u0, u1, u2] ⟨INITIAL_SUBLIST_APPEND [u0, u1, u2] [u3], by simp⟩)
  | [x, y, z, w'] =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hy
    rcases hy with ⟨rfl, rfl, rfl, rfl, -⟩
    exact hcongr (a := [u1, u0, u2, u3]) (b := [u0, u1, u2, u3]) (by ext q; simp [setOfList]; tauto) rfl
      (hb.2 [u0, u1, u2, u3] ⟨⟨[], by simp⟩, by simp⟩)
  | _ :: _ :: _ :: _ :: _ :: _ =>
    have := congrArg List.length hy; simp at this

private theorem p14_mxi_swap {V : Set V3} {u0 u1 u2 u3 : V3}
    (hb : barV V 3 [u0, u1, u2, u3])
    (hω2 : omegaListN V [u1, u0, u2, u3] 2 = omegaListN V [u0, u1, u2, u3] 2)
    (hω3 : omegaListN V [u1, u0, u2, u3] 3 = omegaListN V [u0, u1, u2, u3] 3) :
    mxi V [u1, u0, u2, u3] = mxi V [u0, u1, u2, u3] := by
  have hV := p14_mem_V_of_barV hb
  have hT1 := (TRUNCATE_SIMPLEX_EXPLICIT_2 u1 u0 u2 u3).2
  have hT2 := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hhl : hl (truncateSimplex 2 [u1, u0, u2, u3]) = hl (truncateSimplex 2 [u0, u1, u2, u3]) := by
    rw [hl, hl, hT1, hT2]; congr 1; ext x; simp [setOfList]; tauto
  unfold mxi
  rw [hhl, hω2, hω3]
  by_cases hc : Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3])
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    have hωDist : ∀ j ∈ ({2, 3} : Set ℕ),
        dist (omegaListN V [u0, u1, u2, u3] j) u0 = dist (omegaListN V [u0, u1, u2, u3] j) u1 := by
      rintro j (rfl | rfl)
      · have hmem := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 2 hb (by omega)
        rw [hT2, voronoiList, voronoiSet, Set.mem_sInter] at hmem
        exact le_antisymm
          ((hmem _ ⟨u0, by simp [setOfList], rfl⟩) u1 hV.2.1)
          ((hmem _ ⟨u1, by simp [setOfList], rfl⟩) u0 hV.1)
      · have hmem := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 3 hb le_rfl
        rw [TRUNCATE_SIMPLEX_EXPLICIT_3, voronoiList, voronoiSet, Set.mem_sInter] at hmem
        exact le_antisymm
          ((hmem _ ⟨u0, by simp [setOfList], rfl⟩) u1 hV.2.1)
          ((hmem _ ⟨u1, by simp [setOfList], rfl⟩) u0 hV.1)
    have hseg : ∀ q ∈ convexHull ℝ {omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3},
        dist q u0 = dist q u1 := fun q hq =>
      p14_seg_dist_eq (hωDist 2 (by simp)) (hωDist 3 (by simp))
        (convexHull_pair (𝕜 := ℝ) (omegaListN V [u0, u1, u2, u3] 2) (omegaListN V [u0, u1, u2, u3] 3) ▸ hq)
    exact congrArg Classical.epsilon <| funext fun q => propext
      ⟨fun ⟨hm, hd⟩ => ⟨hm, by change dist q u1 = Real.sqrt 2 at hd; change dist q u0 = Real.sqrt 2; rwa [hseg q hm]⟩,
       fun ⟨hm, hd⟩ => ⟨hm, by change dist q u0 = Real.sqrt 2 at hd; change dist q u1 = Real.sqrt 2; rwa [← hseg q hm]⟩⟩

/-- The full `{0,1}`-swap invariance pack (`barV`, `omega 1..3`, `mxi`). -/
theorem p14_swap_pack {V : Set V3} {u0 u1 u2 u3 : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hhl : hl [u0, u1] < Real.sqrt 2) (_hsq : Real.sqrt 2 ≤ hl [u0, u1, u2, u3]) :
    barV V 3 [u1, u0, u2, u3] ∧
      omegaListN V [u1, u0, u2, u3] 1 = omegaListN V [u0, u1, u2, u3] 1 ∧
      omegaListN V [u1, u0, u2, u3] 2 = omegaListN V [u0, u1, u2, u3] 2 ∧
      omegaListN V [u1, u0, u2, u3] 3 = omegaListN V [u0, u1, u2, u3] 3 ∧
      mxi V [u1, u0, u2, u3] = mxi V [u0, u1, u2, u3] := by
  have hbV := p14_barV_swap01 hp hb
  have hhl1 : hl [u1, u0] = hl [u0, u1] := by rw [hl, hl]; congr 1; ext x; simp [setOfList]; tauto
  have hw1 : omegaListN V [u1, u0, u2, u3] 1 = omegaListN V [u0, u1, u2, u3] 1 := by
    rw [OMEGA_LIST_1_EXPLICIT_NEW u1 u0 u2 u3 V _ hs hp hbV rfl (hhl1 ▸ hhl),
        OMEGA_LIST_1_EXPLICIT_NEW u0 u1 u2 u3 V _ hs hp hb rfl hhl]
    exact congrArg circumcenter (Set.pair_comm u1 u0)
  have hw2 : omegaListN V [u1, u0, u2, u3] 2 = omegaListN V [u0, u1, u2, u3] 2 := by
    show closestPoint (voronoiList V (truncateSimplex 2 [u1, u0, u2, u3])) (omegaListN V _ 1) =
         closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2, u3])) (omegaListN V _ 1)
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u1 u0 u2 u3).2, (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2,
      voronoiList, voronoiList, show setOfList [u1, u0, u2] = setOfList [u0, u1, u2] by
        ext x; simp [setOfList]; tauto, hw1]
  have hw3 : omegaListN V [u1, u0, u2, u3] 3 = omegaListN V [u0, u1, u2, u3] 3 := by
    show closestPoint (voronoiList V (truncateSimplex 3 [u1, u0, u2, u3])) (omegaListN V _ 2) =
         closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3])) (omegaListN V _ 2)
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3, TRUNCATE_SIMPLEX_EXPLICIT_3, voronoiList, voronoiList,
      show setOfList [u1, u0, u2, u3] = setOfList [u0, u1, u2, u3] by
        ext x; simp [setOfList]; tauto, hw2]
  exact ⟨hbV, hw1, hw2, hw3, p14_mxi_swap hb hw2 hw3⟩

/-! ## Permutation kit & invariance theorems -/

/-- A typed permutation fixing `0` and every `j ≥ 1` is the identity. -/
theorem p14_eqRefl_of_fix {p : Equiv.Perm ℕ}
    (h0 : p 0 = 0) (hfix : ∀ j, 1 ≤ j → p j = j) : p = Equiv.refl ℕ :=
  Equiv.ext fun j => by cases j with | zero => exact h0 | succ k => exact hfix _ (Nat.succ_pos k)

/-- The identity permutation acts trivially. -/
theorem p14_leftActionList_refl {α : Type*} [Inhabited α] (ul : List α) :
    leftActionList (Equiv.refl ℕ) ul = ul := by
  refine List.ext_get (by simp [leftActionList]) fun n _ h2 => ?_
  simp [leftActionList, Equiv.refl_symm, h2]

/-- Explicit shape of the left action on a four-element list. -/
theorem p14_leftActionList_four_explicit (p : Equiv.Perm ℕ) (u0 u1 u2 u3 : V3) :
    leftActionList p [u0, u1, u2, u3]
      = [[u0, u1, u2, u3].getD (p.symm 0) default, [u0, u1, u2, u3].getD (p.symm 1) default,
         [u0, u1, u2, u3].getD (p.symm 2) default, [u0, u1, u2, u3].getD (p.symm 3) default] := by
  simp only [leftActionList]; norm_num [List.range_succ, List.range_zero]

private theorem p14_perm01_dichotomy {p : Equiv.Perm ℕ}
    (hperm : permutes p ({0, 1} : Set ℕ)) :
    (p 0 = 0 ∧ p 1 = 1) ∨ (p 0 = 1 ∧ p 1 = 0) := by
  have h0 : p 0 = 0 ∨ p 0 = 1 := by simpa using (hperm 0).1 (by simp)
  have h1 : p 1 = 0 ∨ p 1 = 1 := by simpa using (hperm 1).1 (by simp)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (p.injective (h0.trans h1.symm)) (by decide)
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (p.injective (h0.trans h1.symm)) (by decide)

private theorem p14_Icc01_eq_pair : (Set.Icc 0 1 : Set ℕ) = {0, 1} := by
  ext n; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private theorem p14_mcell2_swap {V : Set V3} {u0 u1 u2 u3 : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3]) :
    mcell 2 V [u1, u0, u2, u3] = mcell 2 V [u0, u1, u2, u3] := by
  rw [(MCELL_EXPLICIT 2 V _).2.2.1, (MCELL_EXPLICIT 2 V _).2.2.1]
  have hhl1 : hl (truncateSimplex 1 [u1, u0, u2, u3]) = hl (truncateSimplex 1 [u0, u1, u2, u3]) := by
    rw [hl, hl, (TRUNCATE_SIMPLEX_EXPLICIT_1 u1 u0 u2 u3).2.2,
      (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2]
    congr 1; ext x; simp [setOfList]; tauto
  have hhlfull : hl [u1, u0, u2, u3] = hl [u0, u1, u2, u3] := by
    rw [hl, hl]; congr 1; ext x; simp [setOfList]; tauto
  unfold mcell2
  rw [hhl1, hhlfull]
  by_cases hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u0, u1, u2, u3]
  · have hhl : hl [u0, u1] < Real.sqrt 2 := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2 ▸ hcond.1
    obtain ⟨-, -, -, hw3, hmxi⟩ := p14_swap_pack hs hp hb hhl hcond.2
    rw [ite_eq_left hcond, ite_eq_left hcond, hmxi, hw3]
    change (rconeGe u1 u0 _ ∩ rconeGe u0 u1 _) ∩ affGe {u1, u0} _ =
           (rconeGe u0 u1 _ ∩ rconeGe u1 u0 _) ∩ affGe {u0, u1} _
    rw [Set.inter_comm (rconeGe u1 u0 _), Set.pair_comm u1 u0]
  · simp [hcond]

/-- HOL `YNHYJIT` (YNHYJIT.hl:33-103), PA14 copy. -/
theorem ynhyjit_p14 {V : Set V3} {ul vl : List V3} {i : ℕ} {p : Equiv.Perm ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hi : i ∈ ({2, 3, 4} : Set ℕ))
    (h1 : hl (truncateSimplex (i - 1) ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 (i - 1)))
    (hfix : ∀ j : ℕ, i ≤ j → p j = j)
    (hvl : vl = leftActionList p ul) :
    barV V 3 vl ∧
      ∀ j : ℕ, i - 1 ≤ j → j ≤ 3 → omegaListN V vl j = omegaListN V ul j := by
  subst hvl
  rcases hi with rfl | rfl | rfl
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2] at h1
    rcases p14_perm01_dichotomy (p14_Icc01_eq_pair ▸ hperm) with ⟨h0, hp1⟩ | ⟨h0, hp1⟩
    · rw [p14_leftActionList_refl01 u0 u1 u2 u3 p h0 hp1 hfix]
      exact ⟨hbar, fun _ _ _ => rfl⟩
    · rw [p14_leftActionList_swap01 u0 u1 u2 u3 p h0 hp1 hfix]
      obtain ⟨hbarV, hw1, hw2, hw3, -⟩ := p14_swap_pack hsat hpack hbar h1 h2
      exact ⟨hbarV, fun j hj1 hj2 => by interval_cases j <;> assumption⟩
  · obtain ⟨hbarV, hω2, hω3, -⟩ :=
      LEFT_ACTION_LIST_PROPERTIES hpack hsat hbar h1 h2 hperm hfix rfl
    exact ⟨hbarV, fun j hj1 hj2 => by interval_cases j <;> assumption⟩
  · exfalso
    obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3] at h1; linarith

/-- HOL `LEFT_ACTION_LIST_1_PROPERTIES_ALT` (TSKAJXY3.hl:1694). -/
theorem LEFT_ACTION_LIST_1_PROPERTIES_ALT (V : Set V3) (ul : List V3) (xl : List V3)
    (p : Equiv.Perm ℕ) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hperm : permutes p {0, 1}) (hfix : ∀ j : ℕ, 2 ≤ j → p j = j)
    (hhl : hl (truncateSimplex 1 ul) < Real.sqrt 2)
    (hsq : Real.sqrt 2 ≤ hl ul) (hxl : xl = leftActionList p ul) :
    barV V 3 xl ∧
      omegaListN V xl 1 = omegaListN V ul 1 ∧
      omegaListN V xl 2 = omegaListN V ul 2 ∧
      omegaListN V xl 3 = omegaListN V ul 3 ∧
      mxi V xl = mxi V ul := by
  subst hxl
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2] at hhl
  rcases p14_perm01_dichotomy hperm with ⟨h0, hp1⟩ | ⟨h0, hp1⟩
  · rw [p14_leftActionList_refl01 u0 u1 u2 u3 p h0 hp1 hfix]
    exact ⟨hb, rfl, rfl, rfl, rfl⟩
  · rw [p14_leftActionList_swap01 u0 u1 u2 u3 p h0 hp1 hfix]
    exact p14_swap_pack hs hp hb hhl hsq

/-- HOL `MCELL2_PERMUTE_01` (TSKAJXY3.hl:1714). -/
theorem MCELL2_PERMUTE_01 (V : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hn : ¬nullSet (mcell2 V ul)) :
    ∃ vl : List V3, elV ul 0 = elV vl 1 ∧ elV ul 1 = elV vl 0 ∧
      mxi V ul = mxi V vl ∧ omegaListN V ul 3 = omegaListN V vl 3 ∧
      hl (truncateSimplex 1 ul) = hl (truncateSimplex 1 vl) ∧
      mcell2 V ul = mcell2 V vl ∧ barV V 3 vl := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  have hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
    by_contra hc; rw [mcell2, ite_eq_right hc] at hn; exact hn (by simp [nullSet])
  have hhl' : hl [u0, u1] < Real.sqrt 2 := (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2 ▸ hcond.1
  obtain ⟨hbV, -, -, hw3, hmxi⟩ := p14_swap_pack hs hp hb hhl' hcond.2
  have hhlv : hl (truncateSimplex 1 [u0, u1, u2, u3]) = hl (truncateSimplex 1 [u1, u0, u2, u3]) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2,
      (TRUNCATE_SIMPLEX_EXPLICIT_1 u1 u0 u2 u3).2.2, hl, hl]
    congr 1; ext x; simp [setOfList]; tauto
  have hm2 : mcell2 V [u0, u1, u2, u3] = mcell2 V [u1, u0, u2, u3] := by
    rw [← (MCELL_EXPLICIT 2 V _).2.2.1, ← (MCELL_EXPLICIT 2 V _).2.2.1]
    exact (p14_mcell2_swap hs hp hb).symm
  exact ⟨[u1, u0, u2, u3], rfl, rfl, hmxi.symm, hw3.symm, hhlv, hm2, hbV⟩

/-- HOL `RVFXZBU_concl` (RVFXZBU.hl:32-36), PA14 copy. -/
theorem RVFXZBU_p14 {V : Set V3} {ul : List V3} {i : ℕ} {p : Equiv.Perm ℕ}
    (hi : i ∈ ({0, 1, 2, 3, 4} : Set ℕ))
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hperm : permutes p (Set.Icc 0 (i - 1)))
    (hfix : ∀ j, i ≤ j → p j = j) :
    mcell i V (leftActionList p ul) = mcell i V ul := by
  have hpermLt : ∀ {k : ℕ}, permutes p (Set.Icc 0 (k - 1)) → (∀ j, k ≤ j → p j = j) →
      permutes p {j : ℕ | j < k} := fun {k} hp hf m => by
    constructor
    · intro hm
      change m < k at hm
      have h1 := (hp m).mp ⟨Nat.zero_le _, by omega⟩
      simp only [Set.mem_Icc] at h1
      change p m < k; omega
    · intro hpm
      change p m < k at hpm
      change m < k
      by_contra hlt
      rw [hf m (Nat.le_of_not_lt hlt)] at hpm; exact hlt hpm
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · rw [p14_eqRefl_of_fix (hfix 0 (Nat.zero_le 0)) (fun j _ => hfix j (Nat.zero_le j)),
      p14_leftActionList_refl]
  · have h0 : p 0 = 0 := by have := (hperm 0).mp (by simp); simp only [Set.mem_Icc] at this; omega
    rw [p14_eqRefl_of_fix h0 hfix, p14_leftActionList_refl]
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rcases p14_perm01_dichotomy (p14_Icc01_eq_pair ▸ hperm) with ⟨h0, hp1⟩ | ⟨h0, hp1⟩
    · rw [p14_leftActionList_refl01 u0 u1 u2 u3 p h0 hp1 hfix]
    · rw [p14_leftActionList_swap01 u0 u1 u2 u3 p h0 hp1 hfix]
      exact p14_mcell2_swap hsat hpack hbar
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    have hperm4 : permutes p {j : ℕ | j < 4} := fun x => by
      constructor
      · intro hx; change x < 4 at hx; change p x < 4
        by_cases hx3 : x < 3
        · have := (hperm x).1 ⟨Nat.zero_le _, by omega⟩; simp only [Set.mem_Icc] at this; omega
        · rw [show x = 3 by omega, hfix 3 le_rfl]; omega
      · intro hpx; change p x < 4 at hpx; change x < 4
        by_contra hx; rw [hfix x (by omega)] at hpx; exact hx hpx
    have hsetFull : setOfList (leftActionList p [u0, u1, u2, u3]) = setOfList [u0, u1, u2, u3] :=
      SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p hperm4
    have hsetTr2 : setOfList (truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])) =
        setOfList (truncateSimplex 2 [u0, u1, u2, u3]) := by
      rw [p14_leftActionList_four_explicit, (TRUNCATE_SIMPLEX_EXPLICIT_2 ..).2,
        (TRUNCATE_SIMPLEX_EXPLICIT_2 ..).2]
      have hsymm : ∀ j < 3, p.symm j < 3 := fun j hj => by
        by_contra h; have := hfix (p.symm j) (Nat.le_of_not_lt h)
        rw [Equiv.apply_symm_apply] at this; omega
      ext x
      simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl)
        · have := hsymm 0 (by omega); interval_cases p.symm 0 <;> simp
        · have := hsymm 1 (by omega); interval_cases p.symm 1 <;> simp
        · have := hsymm 2 (by omega); interval_cases p.symm 2 <;> simp
      · have hback : ∀ t < 3, [u0, u1, u2, u3].getD t default =
            [u0, u1, u2, u3].getD (p.symm 0) default ∨
            [u0, u1, u2, u3].getD t default = [u0, u1, u2, u3].getD (p.symm 1) default ∨
            [u0, u1, u2, u3].getD t default = [u0, u1, u2, u3].getD (p.symm 2) default :=
          fun t ht => by
            have hpt : p t < 3 := (hpermLt hperm hfix t).1 ht
            have e : [u0, u1, u2, u3].getD (p.symm (p t)) default = [u0, u1, u2, u3].getD t default := by
              rw [Equiv.symm_apply_apply]
            interval_cases h : p t <;> simp only [e.symm, true_or, or_true]
        rintro (rfl | rfl | rfl)
        · exact hback 0 (by omega)
        · exact hback 1 (by omega)
        · exact hback 2 (by omega)
    have hhl2 : hl (truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])) =
        hl (truncateSimplex 2 [u0, u1, u2, u3]) := by rw [hl, hl, hsetTr2]
    have hhlfull : hl (leftActionList p [u0, u1, u2, u3]) = hl [u0, u1, u2, u3] := by
      rw [hl, hl, hsetFull]
    rw [(MCELL_EXPLICIT 3 V _).2.2.2.1, (MCELL_EXPLICIT 3 V _).2.2.2.1]
    unfold mcell3
    rw [hhl2, hhlfull]
    by_cases hcond : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl [u0, u1, u2, u3]
    · obtain ⟨-, -, -, hmxi⟩ :=
        LEFT_ACTION_LIST_PROPERTIES hpack hsat hbar hcond.1 hcond.2 hperm hfix rfl
      rw [ite_eq_left hcond, ite_eq_left hcond, hsetTr2, hmxi]
    · simp [hcond]
  · have hset : setOfList (leftActionList p ul) = setOfList ul :=
      SET_OF_LIST_LEFT_ACTION_LIST ul p (hbar.1 ▸ hpermLt hperm hfix)
    rw [(MCELL_EXPLICIT 4 V _).2.2.2.2 le_rfl, (MCELL_EXPLICIT 4 V _).2.2.2.2 le_rfl,
      mcell4, mcell4, show hl (leftActionList p ul) = hl ul by rw [hl, hl, hset], hset]

/-- HOL `YNHYJIT_concl` (YNHYJIT.hl:33-40), `i = 3` specialization. -/
theorem ynhyjit_i3_p14 {V : Set V3} {ul vl : List V3} {p : Equiv.Perm ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j)
    (hvl : vl = leftActionList p ul) :
    barV V 3 vl ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ 3 → omegaListN V vl j = omegaListN V ul j :=
  ynhyjit_p14 hsat hpack hbar (by simp) h1 h2 hperm hfix hvl

end Kepler.Text
