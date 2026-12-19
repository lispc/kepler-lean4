module

public import Kepler.Text.Local.LocalFan.LunarHalfCircle
public import Mathlib.Geometry.Euclidean.Inversion.Basic

@[expose] public section

/-!
# Lunar Interior Angle Equality and Fan Determination (`local_lemmas.hl` Part 7, `HKIRPEP`)
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

private theorem affsign_insert {sgn : ℝ → Prop} {s t : Set V3} {p q : V3}
    (h : Affsign sgn s t p) : Affsign sgn (insert q s) t p := by
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := h
  have hfin2 : (insert q s ∪ t : Set V3).Finite := by rw [Set.insert_union]; exact hfin.insert q
  have hT2 : hfin2.toFinset = insert q hfin.toFinset := by ext; simp; tauto
  by_cases hq : q ∈ s ∪ t
  · refine ⟨f, hfin2, ?_, hpos, ?_⟩
    · rwa [hT2, Finset.insert_eq_of_mem (hfin.mem_toFinset.mpr hq)]
    · rwa [hT2, Finset.insert_eq_of_mem (hfin.mem_toFinset.mpr hq)]
  · have hqT : q ∉ hfin.toFinset := hfin.mem_toFinset.not.mpr hq
    have hpt : ∀ w ∈ hfin.toFinset, (if w = q then (0 : ℝ) else f w) = f w := fun w hw =>
      ite_eq_right fun (he : w = q) => hq (he ▸ hfin.mem_toFinset.mp hw)
    refine ⟨fun w => if w = q then (0 : ℝ) else f w, hfin2, ?_, ?_, ?_⟩
    · rw [hT2, Finset.sum_insert hqT]; dsimp only
      rw [ite_eq_left rfl, zero_smul, zero_add,
          Finset.sum_congr rfl fun w hw => by rw [hpt w hw]]; exact hvec
    · intro w hw; dsimp only; rw [ite_eq_right fun (he : w = q) => hq (Or.inr (he ▸ hw))]; exact hpos w hw
    · rw [hT2, Finset.sum_insert hqT, ite_eq_left rfl, zero_add,
          Finset.sum_congr rfl fun w hw => hpt w hw]; exact hone

private theorem solve_third {x y z a : V3} {fx fy fz : ℝ} (hfz : fz ≠ 0)
    (hvec : a = fx • x + fy • y + fz • z) :
    z = (1 / fz) • a + (-(fx / fz)) • x + (-(fy / fz)) • y := by
  have h1 : (1 / fz) • (fx • x) = (fx / fz) • x := by rw [smul_smul]; field_simp
  have h2 : (1 / fz) • (fy • y) = (fy / fz) • y := by rw [smul_smul]; field_simp
  rw [hvec, smul_add, smul_add, h1, h2, neg_smul, neg_smul, smul_smul, div_mul_cancel₀ _ hfz, one_smul]
  abel

private theorem affGt212_intro {x y z u : V3} {gx gy gz : ℝ} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hgz : 0 < gz) (hsum : gx + gy + gz = 1)
    (hu : u = gx • x + gy • y + gz • z) :
    u ∈ affGt ({x, y} : Set V3) ({z} : Set V3) := by
  have hfin : (({x, y} : Set V3) ∪ {z}).Finite := by simp
  have hEq : hfin.toFinset = ({x, y, z} : Finset V3) := by ext; simp; tauto
  refine ⟨fun w => if w = x then gx else if w = y then gy else gz, hfin, ?_, ?_, ?_⟩
  · rw [hEq, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    simp only [ite_true, ite_eq_right hxy.symm, ite_eq_right hxz.symm, ite_eq_right hyz.symm]
    rw [hu, add_assoc]
  · rintro _ rfl; simp only [ite_eq_right hxz.symm, ite_eq_right hyz.symm]; exact hgz
  · rw [hEq, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    simp only [ite_true, ite_eq_right hxy.symm, ite_eq_right hxz.symm, ite_eq_right hyz.symm]
    rw [← hsum, add_assoc]

theorem CONV0_AFF_GT_EQ {a b x v : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3))
    (hcol : ¬ Collinear ℝ ({a, x, v} : Set V3)) :
    affGt ({x, a} : Set V3) ({v} : Set V3) = affGt ({x, a, b} : Set V3) ({v} : Set V3) := by
  rw [show ({x, a, b} : Set V3) = insert b ({x, a} : Set V3) by ext; simp; tauto]
  ext u; refine ⟨affsign_insert, fun hu => ?_⟩
  by_cases hbx : b = x
  · rwa [hbx, Set.insert_eq_of_mem (by simp)] at hu
  by_cases hba : b = a
  · rwa [hba, Set.insert_eq_of_mem (by simp)] at hu
  obtain ⟨α, β, _, hβ, hsum, hxab⟩ := la5_conv02_extract hx
  have hβ0 : β ≠ 0 := hβ.ne'
  have hbdec : b = (1 / β) • x + (-(α / β)) • a := by
    have h1 : (1 / β) • (α • a) = (α / β) • a := by rw [smul_smul]; field_simp
    rw [hxab, smul_add, h1, neg_smul, smul_smul, div_mul_cancel₀ _ hβ0, one_smul]; abel
  have hxa : x ≠ a := fun h => hcol (collinear_triple_iff.mpr (Or.inr h.symm))
  have hxv : x ≠ v := fun h => hcol (collinear_triple_iff.mpr (Or.inl (h ▸ mem_affineSpan _ (by simp))))
  have hav : a ≠ v := fun h => hcol (collinear_triple_iff.mpr (Or.inl (h ▸ mem_affineSpan _ (by simp))))
  have hsum2 : -(α / β) + 1 / β = 1 := by field_simp; linarith
  have hbv : b ≠ v := fun h => hcol (collinear_triple_iff.mpr (Or.inl
    (la5_affComb_mem_affSpan hsum2 (by rw [← h, hbdec]; abel))))
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := hu
  have hT1 : hfin.toFinset = ({x, a, b, v} : Finset V3) := by ext; simp; tauto
  have hfin2 : (({x, a} : Set V3) ∪ {v}).Finite := by simp
  have hT2 : hfin2.toFinset = ({x, a, v} : Finset V3) := by ext; simp; tauto
  rw [hT1, Finset.sum_insert (by simp [hxa, Ne.symm hbx, hxv]),
      Finset.sum_insert (by simp [Ne.symm hba, hav]),
      Finset.sum_insert (by simp [hbv]), Finset.sum_singleton] at hvec hone
  let g : V3 → ℝ := fun w => if w = x then f w + f b / β
    else if w = a then f w + -(f b * α / β) else f w
  have gx : g x = f x + f b / β := by simp [g]
  have ga : g a = f a + -(f b * α / β) := by simp [g, hxa.symm]
  have gv : g v = f v := by simp [g, hxv.symm, hav.symm]
  have key : ∀ r : ℝ, r • b = (r / β) • x + (-(r * α / β)) • a := fun r => by
    rw [hbdec, smul_add, smul_smul, smul_smul,
        show r * (1 / β) = r / β by field_simp, show r * (-(α / β)) = -(r * α / β) by field_simp]
  refine ⟨g, hfin2, ?_, ?_, ?_⟩
  · rw [hT2, Finset.sum_insert (by simp [hxa, hxv]), Finset.sum_insert (by simp [hav]),
        Finset.sum_singleton, gx, ga, gv, hvec, key (f b)]; module
  · intro w hw; rw [Set.mem_singleton_iff.1 hw, gv]; exact hpos v (by simp)
  · rw [hT2, Finset.sum_insert (by simp [hxa, hxv]), Finset.sum_insert (by simp [hav]),
        Finset.sum_singleton, gx, ga, gv]
    have : f b / β + -(f b * α / β) = f b := by
      rw [show f b / β + -(f b * α / β) = f b * (1 - α) / β by ring,
          show 1 - α = β by linarith, mul_div_cancel_right₀ _ hβ0]
    linarith

theorem AFF_GT_SAME_WITH_ENDS {v w : V3} (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E) :
    affGt ({0, v} : Set V3) ({rhoNode1_p2 FF w} : Set V3) =
      affGt ({0, w} : Set V3) ({rhoNode1_p2 FF w} : Set V3) := by
  have h0c : (0 : V3) ∈ conv0_p2 ({v, w} : Set V3) := (LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl).1
  have hnc1 : ¬ Collinear ℝ ({v, (0 : V3), rhoNode1_p2 FF w} : Set V3) := by
    rw [show ({v, (0 : V3), rhoNode1_p2 FF w} : Set V3) = {0, v, rhoNode1_p2 FF w} by ext; simp; tauto]
    exact NOT_COLL_RHONODE_SND_POINT h hl
  have hnc2 : ¬ Collinear ℝ ({w, (0 : V3), rhoNode1_p2 FF w} : Set V3) := by
    rw [show ({w, (0 : V3), rhoNode1_p2 FF w} : Set V3) = {0, w, rhoNode1_p2 FF w} by ext; simp; tauto]
    exact LOCAL_FAN_CHARACTER_OF_RHO_NODE2 (CVLF_LF_F h).1 (hl.2.1 (by simp))
  have e_a := CONV0_AFF_GT_EQ h0c hnc1
  have e_b := CONV0_AFF_GT_EQ (show (0 : V3) ∈ conv0_p2 ({w, v} : Set V3) by
    rwa [Set.pair_comm]) hnc2
  rw [e_a, e_b, show ({(0 : V3), v, w} : Set V3) = {0, w, v} by ext; simp; tauto]

theorem USEFULL_THHM {b c z w : V3} (h1 : z ∈ affineSpan ℝ ({b, c} : Set V3))
    (h2 : z ∈ affGt ({b, c} : Set V3) ({w} : Set V3)) :
    w ∈ affineSpan ℝ ({b, c} : Set V3) := by
  obtain ⟨gx, gy, gw, hgw, hsum, hvec⟩ := la5_affGt212_extract h2
  have hgw0 : gw ≠ 0 := hgw.ne'
  exact la5_affComb3_in_span (by field_simp; linarith) (solve_third hgw0 hvec)
    h1 (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp))

theorem COLL_IN_AFF_GT_TOO {x y z a : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (ha : a ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    ¬ Collinear ℝ ({x, y, a} : Set V3) := fun hcol2 =>
  (collinear_triple_iff.mp hcol2).elim
    (fun hmem => hcol (collinear_triple_iff.mpr (Or.inl (USEFULL_THHM hmem ha))))
    (fun hxy => hcol (collinear_triple_iff.mpr (Or.inr hxy)))

theorem AFF_GT_IN_IMP_SUBSET {x y z a : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (ha : a ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    affGt ({x, y} : Set V3) ({a} : Set V3) ⊆ affGt ({x, y} : Set V3) ({z} : Set V3) := by
  have hxy : x ≠ y := fun h => hcol (collinear_triple_iff.mpr (Or.inr h))
  have hxz : x ≠ z := fun h => hcol (collinear_triple_iff.mpr (Or.inl (h ▸ mem_affineSpan _ (by simp))))
  have hyz : y ≠ z := fun h => hcol (collinear_triple_iff.mpr (Or.inl (h ▸ mem_affineSpan _ (by simp))))
  intro u hu
  obtain ⟨fx, fy, fz, hfz, hf, hfa⟩ := la5_affGt212_extract ha
  obtain ⟨gx, gy, ga, hga, hg, hua⟩ := la5_affGt212_extract hu
  exact affGt212_intro hxy hxz hyz (gx := gx + ga * fx) (gy := gy + ga * fy) (gz := ga * fz)
    (mul_pos hga hfz) (by nlinarith) (by rw [hua, hfa]; module)

theorem FOR_AFF_GT_NOT_INTERSECTION2 {x y u v : V3} {a1 b1 t : ℝ}
    (h : a1 • x + b1 • y + t • u = v) (ht : 0 < t) (hs : a1 + b1 + t = 1) :
    u = ((0 - a1) / t) • x + ((0 - b1) / t) • y + (1 / t) • v ∧
      (0 - a1) / t + (0 - b1) / t + 1 / t = 1 ∧ 0 < 1 / t :=
  FOR_AFF_GT_NOT_INTERSECTION (a2 := 0) (b2 := 0) (tt := 1)
    (by simpa [mul_zero, zero_add] using h) ht (by norm_num) hs (by norm_num)

theorem INVS_IN_AFF_GT {x y z a : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (ha : a ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    z ∈ affGt ({x, y} : Set V3) ({a} : Set V3) := by
  have hcol2 := COLL_IN_AFF_GT_TOO hcol ha
  have hxy : x ≠ y := fun h => hcol (collinear_triple_iff.mpr (Or.inr h))
  have hxa : x ≠ a := fun h => hcol2 (collinear_triple_iff.mpr (Or.inl (h ▸ mem_affineSpan _ (by simp))))
  have hya : y ≠ a := fun h => hcol2 (collinear_triple_iff.mpr (Or.inl (h ▸ mem_affineSpan _ (by simp))))
  obtain ⟨fx, fy, fz, hfz, hf, hfa⟩ := la5_affGt212_extract ha
  have hfz0 : fz ≠ 0 := hfz.ne'
  exact affGt212_intro hxy hxa hya (gx := -(fx / fz)) (gy := -(fy / fz)) (gz := 1 / fz)
    (by positivity) (by field_simp; linarith) (by rw [solve_third hfz0 hfa]; abel)

theorem COLL_IN_AFF_GT_AFF_GT_EQ {x y z a : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (ha : a ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    affGt ({x, y} : Set V3) ({z} : Set V3) = affGt ({x, y} : Set V3) ({a} : Set V3) :=
  subset_antisymm
    (AFF_GT_IN_IMP_SUBSET (COLL_IN_AFF_GT_TOO hcol ha) (INVS_IN_AFF_GT hcol ha))
    (AFF_GT_IN_IMP_SUBSET hcol ha)

private theorem lunar_idx_ne_zero_one {v w : V3} (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E)
    {i : ℕ} (hiw : w = (rhoNode1_p2 FF)^[i] v) : ¬(i = 0) ∧ ¬(i = 1) :=
  ⟨fun h0 => hl.2.2.1 (by simpa [h0] using hiw.symm),
   fun h1 => (LOCAL_FAN_CHARACTER_OF_RHO_NODE (CVLF_LF_F h).1 (hl.2.1 (Set.mem_insert v {w}))).2.2
     (by rw [show rhoNode1_p2 FF v = w by simpa [h1] using hiw.symm]; exact hl.2.2.2)⟩

theorem NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT2 {v w : V3} (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    ∃ i : ℕ, w = (rhoNode1_p2 FF)^[i] v ∧ i + 1 < V.ncard ∧ ¬(i = 0) ∧ ¬(i = 1) ∧
      ¬((rhoNode1_p2 FF)^[i + 1] v ∈ affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3)) := by
  obtain ⟨i, hiV, hi1, hnmem⟩ := NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT h hl
  have ⟨h0, h1⟩ := lunar_idx_ne_zero_one h hl hiV
  exact ⟨i, hiV, hi1, h0, h1, hnmem⟩

theorem LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100 {v w : V3} (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    ∃ i : ℕ, i < V.ncard ∧ ¬(i = 0) ∧ ¬(i = 1) ∧ w = (rhoNode1_p2 FF)^[i] v ∧
      ((fun l => (rhoNode1_p2 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < i}) ⊆
        affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) := by
  obtain ⟨i, hiV, hiw, harc⟩ := LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT h hl
  have ⟨h0, h1⟩ := lunar_idx_ne_zero_one h hl hiw
  exact ⟨i, hiV, h0, h1, hiw, harc⟩

theorem IVS_RHO_IDD (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ivsRhoNode1_p2 FF (rhoNode1_p2 FF v) = v :=
  RHO_NODE_INVERSE_POINT ((LOCAL_FAN_RHO_NODE_PROS h).1 v hv) fun _ww hww =>
    (LOFA_IMP_BIJ_VV h).2.1 (LOCAL_FAN_IMP_IN_V h hww hww).1 hv
      (congrArg Prod.snd ((LOCAL_FAN_RHO_NODE_PROS h).2 _ hww)).symm

theorem ITER_CARD_MINUS1_EQ_IVS_RN1 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    (rhoNode1_p2 FF)^[V.ncard - 1] v = ivsRhoNode1_p2 FF v := by
  have h1 : 0 < V.ncard := Nat.pos_of_ne_zero fun h0 =>
    Set.notMem_empty v ((Set.ncard_eq_zero (hs := (la5_FAN_of_localFan h).2.2.1.1)).mp h0 ▸ hv)
  have hvv := LOCAL_FAN_ORBIT_MAP_VITER h hv (V.ncard - 1)
  have hrv : rhoNode1_p2 FF ((rhoNode1_p2 FF)^[V.ncard - 1] v) = v := by
    rw [← Function.iterate_succ_apply' (rhoNode1_p2 FF), show (V.ncard - 1).succ = V.ncard by omega]
    exact LOFA_IMP_ITER_RHO_NODE_ID h hv
  exact (hrv ▸ IVS_RHO_IDD h hvv).symm

theorem AFF_IVS_RHO_NODE_EQQ {v w : V3} (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E) :
    affGt ({0, w} : Set V3) ({rhoNode1_p2 FF w} : Set V3) =
      affGt ({0, v} : Set V3) ({ivsRhoNode1_p2 FF v} : Set V3) := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  obtain ⟨i, -, hi0, hi1, hiw, harc⟩ :=
    LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100 h ((LUNAR_COMM v w V E).mp hl)
  have hrho : rhoNode1_p2 FF ((rhoNode1_p2 FF)^[i - 1] w) = v := by
    rw [← Function.iterate_succ_apply' (rhoNode1_p2 FF), show (i - 1).succ = i by omega]; exact hiw.symm
  have hivs : ivsRhoNode1_p2 FF v = (rhoNode1_p2 FF)^[i - 1] w :=
    hrho ▸ IVS_RHO_IDD hlo (LOCAL_FAN_ORBIT_MAP_VITER hlo (hl.2.1 (by simp)) (i - 1))
  have hmem : ivsRhoNode1_p2 FF v ∈ affGt ({0, w} : Set V3) ({rhoNode1_p2 FF w} : Set V3) :=
    hivs ▸ harc ⟨i - 1, ⟨by omega, by omega⟩, rfl⟩
  rw [← AFF_GT_SAME_WITH_ENDS h hl]
  exact COLL_IN_AFF_GT_AFF_GT_EQ (NOT_COLL_RHONODE_SND_POINT h hl)
    (by rw [AFF_GT_SAME_WITH_ENDS h hl]; exact hmem)

theorem LOFA_IMP_LT_CARD_SET_V (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    {(rhoNode1_p2 FF)^[n] v | n < V.ncard} = V :=
  LOOP_SET_DETER_FIRTS_ELMS (fun _u hu => LOCAL_FAN_ORBIT_MAP_V h hu) v hv

theorem NOT_COLL_IMP_NOT_AFF_SUB {x y z v : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (hv : v ∈ affineSpan ℝ ({x, y} : Set V3)) :
    ¬(v ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) := fun hmem =>
  hcol (collinear_triple_iff.mpr (Or.inl (USEFULL_THHM hv hmem)))

theorem HALP_CIRCLE_IS_INTERSECTION {v w : V3} (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    ∃ i : ℕ, i < V.ncard ∧ ¬(i = 0) ∧ ¬(i = 1) ∧ w = (rhoNode1_p2 FF)^[i] v ∧
      ((fun l => (rhoNode1_p2 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < i}) =
        affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) ∩ V := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hlswap := (LUNAR_COMM v w V E).mp hl
  have hvV : v ∈ V := hl.2.1 (by simp)
  obtain ⟨i', hiV', hi0', hi1', hiw', harc'⟩ := LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100 h hl
  obtain ⟨i, hiV, hi0, hi1, hiw, harc⟩ := LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100 h hlswap
  refine ⟨i', hiV', hi0', hi1', hiw', subset_antisymm
    (fun x ⟨l, hl', hx⟩ => ⟨harc' ⟨l, hl', hx⟩, hx ▸ LOCAL_FAN_ORBIT_MAP_VITER hlo hvV l⟩)
    (fun x ⟨hxgt, hxV⟩ => ?_)⟩
  have hxmem : x ∈ ({(rhoNode1_p2 FF)^[n] v | n < V.ncard} : Set V3) := by
    rw [LOFA_IMP_LT_CARD_SET_V hlo hvV]; exact hxV
  obtain ⟨n, hnV, hnx⟩ := hxmem
  by_cases hn0 : n = 0
  · have hvx : x = v := by rw [hn0] at hnx; simpa using hnx.symm
    rw [hvx] at hxgt
    exact absurd hxgt
      (NOT_COLL_IMP_NOT_AFF_SUB (LOCAL_FAN_CHARACTER_OF_RHO_NODE2 hlo hvV) (mem_affineSpan _ (by simp)))
  by_cases hni : n = i'
  · have hxw : x = w := hnx.symm.trans (hni ▸ hiw'.symm)
    rw [hxw, ← AFF_GT_SAME_WITH_ENDS h hlswap] at hxgt
    exact absurd hxgt (NOT_COLL_IMP_NOT_AFF_SUB (NOT_COLL_RHONODE_SND_POINT h hlswap) (mem_affineSpan _ (by simp)))
  by_cases hbig : i' < n
  · exfalso
    have hstep : (rhoNode1_p2 FF)^[n - i'] w = x := by
      rw [hiw', ← Function.iterate_add_apply, Nat.sub_add_cancel hbig.le]; exact hnx
    by_cases hlt : n - i' < i
    · have hcap : x ∈ affGt ({0, v} : Set V3) ({rhoNode1_p2 FF w} : Set V3) ∩
          affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) :=
        ⟨(AFF_GT_SAME_WITH_ENDS h hl).symm ▸ harc ⟨n - i', ⟨by omega, hlt⟩, hstep⟩, hxgt⟩
      exact Set.notMem_empty x (NOT_INTERSECTION_BWT_AFF_GTS h hl ▸ hcap)
    · exact LOFA_IMP_DIS_ELMS23 hlo hvV 0 (i + i') (by omega) (by omega)
        (by rw [Function.iterate_add_apply, ← hiw']; exact hiw.symm)
  · exact ⟨n, ⟨by omega, by omega⟩, hnx⟩

theorem CONVEX_LOFA_IMP_INANGLE_LE_PI (h : convexLocalFan_p2 V E FF) {v : V3}
    (hv : v ∈ V) : interiorAngle1_p2 0 FF v ≤ Real.pi := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have haf := (h.2 _ ((LOCAL_FAN_RHO_NODE_PROS hlo).1 v hv)).1
  have hcard := LOFA_CARD_EE_V_1 hlo hv
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V hlo hv
  have hivs : ivsRhoNode1_p2 FF v = vv :=
    PRE_IVS_RHO_NODE1_DETE hlo (hrv ▸ (LOCAL_FAN_RHO_NODE_PROS hlo).1 vv hvv)
  rw [azimInFan_p2, ite_eq_left (by omega : 1 < (EE_p2 v E).ncard),
      LOFA_IMP_EE_TWO_ELMS hlo hvv hrv, ← hivs, AZIM_CYCLE_TWO_POINT_SET] at haf
  exact haf

theorem X_IN_AFF_GT_X {S : Set V3} (hS : S.Finite) (x : V3) :
    x ∈ affGt S ({x} : Set V3) := by
  have hfin : (S ∪ {x} : Set V3).Finite := by simp [hS]
  have hmem : x ∈ hfin.toFinset := by simp
  refine ⟨fun w => if w = x then 1 else 0, hfin, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single_of_mem x hmem fun _ _ hu => by simp [hu]]; simp
  · rintro _ rfl; simp
  · rw [Finset.sum_eq_single_of_mem x hmem fun _ _ hu => by simp [hu]]; simp

theorem IVS_RNODE_IN_AFF_V {v w : V3} (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E) :
    ivsRhoNode1_p2 FF w ∈ affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) :=
  AFF_IVS_RHO_NODE_EQQ h ((LUNAR_COMM v w V E).mp hl) ▸ X_IN_AFF_GT_X (by simp) _

theorem AZIM_LE_PI_EQ_DIHV {a b x y : V3} (h1 : ¬ Collinear ℝ ({a, b, x} : Set V3))
    (h2 : ¬ Collinear ℝ ({a, b, y} : Set V3)) (h : azim a b x y ≤ Real.pi) :
    azim a b x y = dihV a b x y :=
  (lt_or_eq_of_le h).elim (azim_dihv_same h1 h2) fun heq => by
    linarith [azim_dihv_compl h1 h2 heq.ge]

theorem LOFA_IMP_NOT_COLL_IVS (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ¬ Collinear ℝ ({0, v, ivsRhoNode1_p2 FF v} : Set V3) := by
  have h1 : 0 < V.ncard := Nat.pos_of_ne_zero fun h0 =>
    Set.notMem_empty v ((Set.ncard_eq_zero (hs := (la5_FAN_of_localFan h).2.2.1.1)).mp h0 ▸ hv)
  have hvv := LOCAL_FAN_ORBIT_MAP_VITER h hv (V.ncard - 1)
  have hrv : rhoNode1_p2 FF ((rhoNode1_p2 FF)^[V.ncard - 1] v) = v := by
    rw [← Function.iterate_succ_apply' (rhoNode1_p2 FF), show (V.ncard - 1).succ = V.ncard by omega]
    exact LOFA_IMP_ITER_RHO_NODE_ID h hv
  intro hcol
  refine LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h hvv ?_
  rw [hrv, show ({(0 : V3), (rhoNode1_p2 FF)^[V.ncard - 1] v, v} : Set V3) =
      {0, v, (rhoNode1_p2 FF)^[V.ncard - 1] v} by ext; simp; tauto, ITER_CARD_MINUS1_EQ_IVS_RN1 h hv]
  exact hcol

theorem DIHV_NOT_CHANGE {x y v w : V3} {a b c : ℝ} (hc : 0 < c) (hsum : a + b + c = 1) :
    dihV x y (a • x + b • y + c • v) w = dihV x y v w := by
  have hsumv : (a + b + c) • x = (1 : ℝ) • x := by rw [hsum, one_smul]
  have hva : (a • x + b • y + c • v - x : V3) = b • (y - x) + c • (v - x) := by
    linear_combination (norm := module) hsumv
  set VA : V3 := ((y - x : V3).ofLp ⬝ᵥ (y - x : V3).ofLp) • (v - x) -
    ((v - x : V3).ofLp ⬝ᵥ (y - x : V3).ofLp) • (y - x)
  set VBP : V3 := ((y - x : V3).ofLp ⬝ᵥ (y - x : V3).ofLp) • (w - x) -
    ((w - x : V3).ofLp ⬝ᵥ (y - x : V3).ofLp) • (y - x)
  have hvap : ((y - x : V3).ofLp ⬝ᵥ (y - x : V3).ofLp) • (a • x + b • y + c • v - x) -
      ((a • x + b • y + c • v - x : V3).ofLp ⬝ᵥ (y - x : V3).ofLp) • (y - x) = c • VA := by
    rw [hva, show VA = _ from rfl]; simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct]; simp only [smul_eq_mul]; module
  show arcV 0 _ VBP = arcV 0 VA VBP
  rw [hvap, arcV, arcV]
  have hdl : (c • VA).ofLp ⬝ᵥ VBP.ofLp = c * (VA.ofLp ⬝ᵥ VBP.ofLp) := smul_dotProduct c _ _
  simp only [show ((0 : V3) : Fin 3 → ℝ) = 0 from rfl, sub_zero, dist_eq_norm, hdl, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc]
  field_simp

private theorem dihv_swap23 (w0 w1 w2 w3 : V3) : dihV w0 w1 w2 w3 = dihV w0 w1 w3 w2 := by
  simp only [dihV, arcV, dist_zero_right]; congr 1; simp [dotProduct_comm, mul_comm]

private theorem dihv_special_scale {x z w : V3} {t : ℝ} (ht : t ≠ 0) :
    dihV 0 (t • x) z w = dihV 0 x z w := by
  have hsq : 0 < t * t := by nlinarith [sq_pos_of_ne_zero ht]
  have dsl : ∀ (r : ℝ) (a b : V3), (r • a).ofLp ⬝ᵥ b.ofLp = r * (a.ofLp ⬝ᵥ b.ofLp) :=
    fun r a b => smul_dotProduct r _ _
  have dsr : ∀ (a : Fin 3 → ℝ) (r : ℝ) (b : Fin 3 → ℝ), a ⬝ᵥ (r • b) = r * (a ⬝ᵥ b) :=
    fun a r b => by rw [dotProduct_smul, smul_eq_mul]
  have key : ∀ u : V3,
      ((t • x - (0 : V3) : V3).ofLp ⬝ᵥ (t • x - (0 : V3) : V3).ofLp) • (u - (0 : V3)) -
        ((u - (0 : V3)).ofLp ⬝ᵥ (t • x - (0 : V3) : V3).ofLp) • (t • x - (0 : V3)) =
      (t * t) • (((x - (0 : V3) : V3).ofLp ⬝ᵥ (x - (0 : V3) : V3).ofLp) • (u - (0 : V3)) -
        ((u - (0 : V3)).ofLp ⬝ᵥ (x - (0 : V3) : V3).ofLp) • (x - (0 : V3))) := fun u => by
    simp only [sub_zero, WithLp.ofLp_smul, smul_dotProduct, dsr, smul_eq_mul]; module
  show arcV 0 _ _ = arcV 0 _ _
  rw [key z, key w, arcV, arcV]
  simp only [show ((0 : V3) : Fin 3 → ℝ) = 0 from rfl, sub_zero, dist_eq_norm, dsl,
    show ∀ (a : V3) (r : ℝ) (b : V3), a.ofLp ⬝ᵥ (r • b).ofLp = r * (a.ofLp ⬝ᵥ b.ofLp) from
      fun a r b => dsr a.ofLp r b.ofLp,
    norm_smul, Real.norm_eq_abs, abs_of_pos hsq]
  field_simp

theorem LUNAR_IMP_INTERIOR_ANGLE_EQQ {v w : V3} (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) : interiorAngle1_p2 0 FF v = interiorAngle1_p2 0 FF w := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  obtain ⟨fv, fw, hfv, hfw, -, hfzero⟩ := la5_conv02_extract (LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl).1
  have hstep : ∀ {a b : V3} {fa fb : ℝ}, lunar_p2 a b V E → 0 < fa → 0 < fb → fa • a + fb • b = 0 →
      interiorAngle1_p2 0 FF b = dihV 0 a (rhoNode1_p2 FF a) (rhoNode1_p2 FF b) :=
    fun {a b fa fb} hlab hfa hfb h0 => by
      have hbV : b ∈ V := hlab.2.1 (by simp)
      obtain ⟨gx, gy, gz, hgz, hsum, hib⟩ := la5_affGt212_extract (IVS_RNODE_IN_AFF_V h hlab)
      have hba : fb • b = (-fa) • a := by rw [neg_smul, eq_neg_iff_add_eq_zero]; rw [add_comm]; exact h0
      change azim 0 b (rhoNode1_p2 FF b) (ivsRhoNode1_p2 FF b) = _
      rw [AZIM_LE_PI_EQ_DIHV (LOCAL_FAN_CHARACTER_OF_RHO_NODE2 hlo hbV)
            (LOFA_IMP_NOT_COLL_IVS hlo hbV) (CONVEX_LOFA_IMP_INANGLE_LE_PI h hbV),
          dihv_swap23, ← dihv_special_scale hfb.ne', hba,
          dihv_special_scale (neg_ne_zero.mpr hfa.ne'), hib]
      exact DIHV_NOT_CHANGE hgz hsum
  rw [hstep ((LUNAR_COMM v w V E).mp hl) hfw hfv (by rw [add_comm]; exact hfzero.symm),
      hstep hl hfv hfw hfzero.symm]
  have hv1 : v = (1 / fv) • (fv • v) := by rw [smul_smul, show (1 : ℝ) / fv * fv = 1 by field_simp, one_smul]
  have hvw : fv • v = (-fw) • w := by rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hfzero.symm
  nth_rewrite 2 [hv1]
  rw [hvw, smul_smul, dihv_special_scale (mul_ne_zero (div_ne_zero one_ne_zero hfv.ne') (neg_ne_zero.mpr hfw.ne')),
      dihv_swap23]

theorem HKIRPEP {v w : V3} (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E) :
    (∀ u ∈ V \ {v, w}, interiorAngle1_p2 0 FF u = Real.pi) ∧
      0 < interiorAngle1_p2 0 FF v ∧
      interiorAngle1_p2 0 FF v ≤ Real.pi ∧
      interiorAngle1_p2 0 FF v = interiorAngle1_p2 0 FF w ∧
      (∃ i : ℕ, i < V.ncard ∧ ¬(i = 0) ∧ ¬(i = 1) ∧ w = (rhoNode1_p2 FF)^[i] v ∧
        ((fun l => (rhoNode1_p2 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < i}) =
          affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) ∩ V) ∧
      (∃ j : ℕ, j < V.ncard ∧ ¬(j = 0) ∧ ¬(j = 1) ∧ v = (rhoNode1_p2 FF)^[j] w ∧
        ((fun l => (rhoNode1_p2 FF)^[l] w) '' {l : ℕ | 0 < l ∧ l < j}) =
          affGt ({0, v} : Set V3) ({ivsRhoNode1_p2 FF v} : Set V3) ∩ V) := by
  have hvV : v ∈ V := hl.2.1 (by simp)
  obtain ⟨j, hjV, hj0, hj1, hjw, hjarc⟩ := HALP_CIRCLE_IS_INTERSECTION h ((LUNAR_COMM v w V E).mp hl)
  exact ⟨fun u hu => ((LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl).2 u hu).1,
    INTERIOR_ANGLE1_POS (CVLF_LF_F h).1 hvV, CONVEX_LOFA_IMP_INANGLE_LE_PI h hvV,
    LUNAR_IMP_INTERIOR_ANGLE_EQQ h hl, HALP_CIRCLE_IS_INTERSECTION h hl,
    ⟨j, hjV, hj0, hj1, hjw, (AFF_IVS_RHO_NODE_EQQ h hl) ▸ hjarc⟩⟩

theorem FINITE_CARD1_IMP_SINGLETON {α : Type*} {S : Set α} (hS : S.Finite)
    (h1 : S.ncard = 1) : ∃ x, S = {x} := by
  rw [← Set.encard_eq_one, hS.encard_eq_coe_toFinset_card]
  rw [Set.ncard_eq_toFinset_card S hS] at h1; exact_mod_cast h1

theorem SURJ_IMP_FINITE {α β : Type*} (f : α → β) {A : Set α} {B : Set β}
    (hsurj : ∀ b ∈ B, ∃ a ∈ A, f a = b) (hA : A.Finite) : B.Finite :=
  (hA.image f).subset fun b hb => hsurj b hb

theorem LOFA_V_NOT_EMP (h : localFan_p2 V E FF) : V ≠ ∅ := (la5_FAN_of_localFan h).2.2.1.2

theorem LOCAL_FAN_FINITE_V (h : localFan_p2 V E FF) : V.Finite := (la5_FAN_of_localFan h).2.2.1.1

theorem FIRST_EQ0_LAST_LT_PI (h : convexLocalFan_p2 V E FF) {v0 : V3} (hv0 : v0 ∈ V)
    {k : ℕ} (hk : V.ncard = k) {vv : ℕ → V3} (hvv : ∀ i : ℕ, (rhoNode1_p2 FF)^[i] v0 = vv i)
    {bta : ℕ → ℝ} (hbta : ∀ i : ℕ, azim 0 v0 (vv 1) (vv i) = bta i) :
    bta 1 = 0 ∧ bta (k - 1) ≤ Real.pi := by
  refine ⟨(hbta 1).symm.trans (azim_self 0 v0 (vv 1)), ?_⟩
  have h1 : vv (k - 1) = ivsRhoNode1_p2 FF v0 := by
    rw [← hvv (k - 1), ← hk]; exact ITER_CARD_MINUS1_EQ_IVS_RN1 (CVX_LO_IMP_LO h) hv0
  have h2 : vv 1 = rhoNode1_p2 FF v0 := by simpa using (hvv 1).symm
  rw [← hbta (k - 1), h1, h2]; exact CONVEX_LOFA_IMP_INANGLE_LE_PI h hv0

theorem DETERMINE_WEDGE_IN_FAN (h : localFan_p2 V E FF) {x : V3 × V3} (hx : x ∈ FF) :
    wedgeInFanGe_p2 x E = wedgeGe_p2 0 x.1 x.2
      (azimCycle_p2 (EE_p2 x.1 E) 0 x.1 x.2) := by
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V h (LOCAL_FAN_IMP_IN_V h hx hx).1
  have := LOFA_CARD_EE_V_2 h hvv hrv
  rw [wedgeInFanGe_p2, ite_eq_left (by omega)]

theorem LOCAL_FAN_IMP_IN_V2 (h : localFan_p2 V E FF) {d : V3 × V3} (hd : d ∈ FF) :
    d.1 ∈ V ∧ d.2 ∈ V :=
  la5_dart_mem_V h.choose_spec.2.2.2.2.1 (la5_FF_subset_darts h hd)

theorem LOFA_DETERMINE_AZIM_IN_FA (h : localFan_p2 V E FF) {x : V3 × V3} (hx : x ∈ FF) :
    azimInFan_p2 x E = azim 0 x.1 x.2 (azimCycle_p2 (EE_p2 x.1 E) 0 x.1 x.2) := by
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V h (LOCAL_FAN_IMP_IN_V h hx hx).1
  have := LOFA_CARD_EE_V_2 h hvv hrv
  rw [azimInFan_p2, ite_eq_left (by omega)]

end Kepler.Text
