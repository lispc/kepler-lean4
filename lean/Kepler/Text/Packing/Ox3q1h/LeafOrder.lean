module

public import Kepler.Text.Packing.Ox3q1h.LeafRank

@[expose] public section

/-!
# Leaf Cyclic Ordering and 4-Cell Wedge Matching (`Kepler.Text.Packing.Ox3q1h.LeafOrder`)

Proves surjectivity and cardinality properties of the azimuth-ranked leaf sequence
(`LEAF_RANK_ONTO`, `LEAF_RANK_HAS_SIZE`), shows non-null 4-cells around the spine
span full consecutive leaf wedges with dihedral angle `< π` (`MCELL4_FULL_WEDGE`,
`MCELL4_DIHX_AZIM`), and identifies the unique cell-cluster cell in each wedge
(`CC_CELL_SUBSET_WEDGE`, `WEDGE_UNIQUE_CC_CELL`).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

private theorem p25_el2_ne_el3 {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hb : barV V 3 ul) (hnn : ¬ nullSet (mcell4 V ul)) : (elV ul 2 : V3) ≠ elV ul 3 := by
  intro he
  have hcard := MCELL4_CARD4 V ul hp hs hb hnn
  have hle : ({elV ul 0, elV ul 1, elV ul 2} : Set V3).ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (by simp)) 1)
  rw [show ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3) = {elV ul 0, elV ul 1, elV ul 2} by
    ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, he]; tauto] at hcard
  omega

private theorem p25_elV_mem {ul : List V3} {j : ℕ} (hj : j < ul.length) :
    elV ul j ∈ (ul.toFinset : Set V3) := by
  rw [Finset.mem_coe, List.mem_toFinset]
  show ul.getD j 0 ∈ ul
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

theorem LEAF_RANK_ONTO (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (u : V3) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hn : n ≠ 0)
    (hnn : ¬ nullSet (mcell4 V ul)) (hu : u ∈ ({elV ul 2, elV ul 3} : Set V3)) :
    ∃ i, i < n ∧ u = f i := by
  have hleaf : leaf V [elV ul 0, elV ul 1, u] := by
    rcases hu with rfl | rfl
    · exact MCELL4_LEAF2 V ul hp hs hb hnn
    · exact MCELL4_LEAF3 V ul hp hs hb hnn
  have hmem := MCELL4_LEAF_S_LEAF V ul u hp hs hb hnn hleaf hu
  rw [← hr.1] at hmem
  obtain ⟨j, -, rfl⟩ := hmem
  exact ⟨j % n, Nat.mod_lt j (by omega), (p25_f_mod (LEAF_RANK_PERIODIC _ _ _ _ _ hr) j).symm⟩

theorem S_LEAF_IN_WEDGE_GE (V : Set V3) (ul : List V3) (u w0 : V3) (n : ℕ)
    (f : ℕ → V3) (j i' : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (_hl' : leaf V [elV ul 0, elV ul 1, u])
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hu : u = f i') (hi' : i' < n)
    (hw : u ∈ wedgeGe (elV ul 0) (elV ul 1) (f j) (f (j + 1))) :
    u = f j ∨ u = f (j + 1) := by
  obtain ⟨k, hk, hjk, hjk1⟩ := PERIODIC_REDUCE_MOD (by omega) hr.2.1 j
  rw [hjk, hjk1] at hw ⊢
  have hcol : ∀ m, ¬ Collinear3 (elV ul 0) (elV ul 1) (f m) :=
    fun m => LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f m hp hs hr
  have hlt_az : ∀ p q, p < n → q < n → p < q →
      azim (elV ul 0) (elV ul 1) w0 (f p) < azim (elV ul 0) (elV ul 1) w0 (f q) := hr.2.2
  have key : ∀ p q, p < q → q < n →
      azim (elV ul 0) (elV ul 1) (f p) (f q) =
        azim (elV ul 0) (elV ul 1) w0 (f q) - azim (elV ul 0) (elV ul 1) w0 (f p) := fun p q hpq hqn => by
    have h := AZIM_BASE_SHIFT_LE (elV ul 0) (elV ul 1) w0 (f p) (f p) (f q)
      hnc (hcol p) (hcol p) (hcol q) le_rfl (hlt_az p q (by omega) hqn hpq).le
    rw [azim_self] at h; linarith
  have comp : ∀ p q, p < q → q < n →
      azim (elV ul 0) (elV ul 1) (f q) (f p) =
        2 * Real.pi - (azim (elV ul 0) (elV ul 1) w0 (f q) - azim (elV ul 0) (elV ul 1) w0 (f p)) :=
    fun p q hpq hqn => by
      have hpos : 0 < azim (elV ul 0) (elV ul 1) (f p) (f q) := by
        rw [key p q hpq hqn]; linarith [hlt_az p q (by omega) hqn hpq]
      have hc := azim_compl (hcol p) (hcol q)
      simp only [hpos.ne', ↓reduceIte] at hc
      rwa [key p q hpq hqn] at hc
  simp only [wedgeGe, Set.mem_ofPred_eq, hu] at hw
  rcases Nat.lt_or_ge k (n - 1) with hklt | hkge
  · have hk1 : k + 1 < n := by omega
    rcases Nat.lt_trichotomy i' k with hlt | rfl | hgt
    · exfalso
      have hw2 := hw.2
      rw [comp i' k hlt hk, key k (k + 1) (Nat.lt_succ_self k) hk1] at hw2
      linarith [hlt_az k (k + 1) hk hk1 (Nat.lt_succ_self k),
        azim_lt_two_pi (elV ul 0) (elV ul 1) w0 (f (k + 1)),
        azim_nonneg (elV ul 0) (elV ul 1) w0 (f i')]
    · exact Or.inl hu
    · by_cases heq1 : i' = k + 1
      · exact Or.inr (heq1 ▸ hu)
      · exfalso
        have hw2 := hw.2
        rw [key k i' (by omega) hi', key k (k + 1) (Nat.lt_succ_self k) hk1] at hw2
        linarith [hlt_az (k + 1) i' hk1 hi' (by omega)]
  · have hk_eq : k = n - 1 := by omega
    have hfn0 : f (k + 1) = f 0 := by rw [show k + 1 = n by omega]; simpa using hr.2.1 0
    by_cases hi0 : i' = 0
    · exact Or.inr (by rw [hu, hi0, hfn0])
    · by_cases hin1 : i' = n - 1
      · exact Or.inl (by rw [hu, hin1, hk_eq])
      · exfalso
        have hw2 := hw.2
        rw [hfn0, hk_eq, comp i' (n - 1) (by omega) (by omega),
          comp 0 (n - 1) (by omega) (by omega)] at hw2
        linarith [hlt_az 0 i' (by omega) hi' (by omega)]

theorem LEAF_IN_WEDGE_GE (V : Set V3) (ul : List V3) (u w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hl' : leaf V [elV ul 0, elV ul 1, u]) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul)) (hu : u ∈ ({elV ul 2, elV ul 3} : Set V3))
    (hw : u ∈ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    u = f i ∨ u = f (i + 1) := by
  obtain ⟨i', hi', rfl⟩ := LEAF_RANK_ONTO V ul w0 n f u hp hs hb hr (by omega) hnn hu
  exact S_LEAF_IN_WEDGE_GE V ul (f i') w0 n f i i' hp hs hr hl' hnc hn rfl hi' hw

theorem MCELL4_FI_EL (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    ({elV ul 2, elV ul 3} : Set V3) = {f i, f (i + 1)} := by
  have hcv := MCELL4_CONVEX_HULL V ul hp hs hb hnn
  have hne23 := p25_el2_ne_el3 hp hs hb hnn
  have hmem : ∀ x ∈ ({elV ul 2, elV ul 3} : Set V3), x = f i ∨ x = f (i + 1) := fun x hx => by
    have hxleaf : leaf V [elV ul 0, elV ul 1, x] := by
      rcases hx with rfl | rfl; exact MCELL4_LEAF2 V ul hp hs hb hnn; exact MCELL4_LEAF3 V ul hp hs hb hnn
    have hxin : x ∈ mcell4 V ul := hcv ▸ subset_convexHull ℝ _ (by rcases hx with rfl | rfl <;> simp)
    exact LEAF_IN_WEDGE_GE V ul x w0 n f i hp hs hr hxleaf hb hnc hn hnn hx (hw hxin)
  rcases hmem (elV ul 2) (by simp) with h2 | h2 <;> rcases hmem (elV ul 3) (by simp) with h3 | h3
  · exact absurd (h2.trans h3.symm) hne23
  · rw [h2, h3]
  · rw [h2, h3, Set.pair_comm]
  · exact absurd (h2.trans h3.symm) hne23

theorem MCELL4_FI (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    mcell4 V ul = convexHull ℝ ({elV ul 0, elV ul 1, f i, f (i + 1)} : Set V3) := by
  rw [MCELL4_CONVEX_HULL V ul hp hs hb hnn,
    show ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3) = {elV ul 0, elV ul 1} ∪ {elV ul 2, elV ul 3} by
      ext; simp; tauto,
    MCELL4_FI_EL V ul w0 n f i hp hs hr hb hnc hn hnn hw,
    show ({elV ul 0, elV ul 1} ∪ {f i, f (i + 1)} : Set V3) = {elV ul 0, elV ul 1, f i, f (i + 1)} by
      ext; simp; tauto]

private theorem p25_list4_eq (ul : List V3) (h : ul.length = 4) :
    ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, ul.getD 3 0] := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp_all

theorem MCELL4_BARV_FI (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    barV V 3 [elV ul 0, elV ul 1, f i, f (i + 1)] ∧
      mcell4 V ul = mcell4 V [elV ul 0, elV ul 1, f i, f (i + 1)] := by
  have hfe := MCELL4_FI_EL V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hlt : hl ul < Real.sqrt 2 := by
    by_contra hcon; exact hnn (by simp only [mcell4, hcon, ↓reduceIte]; exact measure_empty)
  rcases Set.pair_eq_pair_iff.mp hfe with ⟨e2, e3⟩ | ⟨e2, e3⟩
  · have hul : ul = [elV ul 0, elV ul 1, f i, f (i + 1)] := by
      rw [← e2, ← e3]; exact p25_list4_eq ul hb.1
    exact hul ▸ ⟨hb, rfl⟩
  · have hwl : leftActionList (Equiv.swap (2 : ℕ) 3) ul = [elV ul 0, elV ul 1, f i, f (i + 1)] := by
      rw [leftActionList, hb.1, show List.range 4 = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil, Equiv.symm_swap, Equiv.swap_apply_def]
      change [elV ul 0, elV ul 1, elV ul 3, elV ul 2] = _
      rw [e2, e3]
    have hperm : permutes (Equiv.swap (2 : ℕ) 3) (Set.Icc 0 3) := fun x => by
      simp only [Set.mem_Icc, Equiv.swap_apply_def]; split_ifs <;> omega
    have hfix : ∀ j, 4 ≤ j → Equiv.swap (2 : ℕ) 3 j = j := fun j hj => by
      simp only [Equiv.swap_apply_def]; split_ifs <;> omega
    rw [← hwl]
    exact ⟨YIFVQDV_1 V ul 3 (Equiv.swap 2 3) hp hb hlt hperm,
      (RVFXZBU_p14 (i := 4) (by simp) hs hp hb hperm hfix).symm⟩

private theorem p25h4_azim0_of_affGe {v0 v1 w z : V3} (hw : ¬ Collinear3 v0 v1 w)
    (hv0v1 : v0 ≠ v1) (hw0 : w ≠ v0) (hw1 : w ≠ v1) (t1 t2 t3 : ℝ) (ht3 : 0 ≤ t3)
    (hsum : t1 + t2 + t3 = 1) (hz : z = t1 • v0 + t2 • v1 + t3 • w) :
    azim v0 v1 w z = 0 := by
  by_cases hcolz : Collinear3 v0 v1 z
  · simp only [azim, Or.inr hcolz, ↓reduceIte]
  · have ht3pos : 0 < t3 := lt_of_le_of_ne ht3 fun ht3z => hcolz <|
      (collinear3_iff_smul hv0v1.symm).mpr ⟨t2, by
        rw [hz, ← ht3z, zero_smul, add_zero, show t1 = 1 - t2 by linarith]; module⟩
    exact (azim_eq_zero_iff_alt hw hcolz).mpr <| (affGt_pair_iff hv0v1 hw0 hw1).mpr
      ⟨t3, ht3pos, t2, by rw [hz, show t1 = 1 - t2 - t3 by linarith]; module⟩

private theorem p25h4_affGe22_coeffs {a b x y z : V3}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hz : z ∈ affGe ({a, b} : Set V3) ({x, y} : Set V3)) :
    ∃ aa bb xx yy : ℝ, 0 ≤ xx ∧ 0 ≤ yy ∧ aa + bb + xx + yy = 1 ∧
      z = aa • a + bb • b + xx • x + yy • y := by
  obtain ⟨f, hfin, hval, hpos, hone⟩ := hz
  have hT : hfin.toFinset = {a, b, x, y} := by ext; simp; tauto
  rw [hT, Finset.sum_insert (by simp [hax, hay, hab]), Finset.sum_insert (by simp [hbx, hby]),
    Finset.sum_insert (by simp [hxy]), Finset.sum_singleton] at hval hone
  exact ⟨f a, f b, f x, f y, hpos x (by simp), hpos y (by simp), by linarith, by rw [hval]; abel⟩

private theorem p25h4_mem_affGt22 {a b x y z : V3}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (aa bb xx yy : ℝ) (hxx : 0 < xx) (hyy : 0 < yy) (hsum : aa + bb + xx + yy = 1)
    (hz : z = aa • a + bb • b + xx • x + yy • y) :
    z ∈ affGt ({a, b} : Set V3) ({x, y} : Set V3) := by
  have hfin : (({a, b} : Set V3) ∪ {x, y}).Finite := by simp
  have hT : hfin.toFinset = {a, b, x, y} := by ext; simp; tauto
  refine ⟨fun w => if w = x then xx else if w = y then yy else if w = b then bb else aa,
    hfin, ?_, ?_, ?_⟩
  · rw [hT, hz, Finset.sum_insert (by simp [hax, hay, hab]), Finset.sum_insert (by simp [hbx, hby]),
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
    simp only [hax, hay, hab, hbx, hby, hxy.symm, ↓reduceIte]; abel
  · rintro _ (rfl | rfl) <;> simp [hxy.symm, hxx, hyy]
  · rw [hT, Finset.sum_insert (by simp [hax, hay, hab]), Finset.sum_insert (by simp [hbx, hby]),
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
    simp only [hax, hay, hab, hbx, hby, hxy.symm, ↓reduceIte]; linarith

private theorem p25h4_affGe22_subset_wedgeGe (u0 u1 w1 w2 : V3)
    (hw1 : ¬ Collinear3 u0 u1 w1) (hw2 : ¬ Collinear3 u0 u1 w2)
    (hpos : 0 < azim u0 u1 w1 w2) (hpi : azim u0 u1 w1 w2 < Real.pi) :
    affGe ({u0, u1} : Set V3) ({w1, w2} : Set V3) ⊆ wedgeGe u0 u1 w1 w2 := by
  have hu0u1 : u0 ≠ u1 := fun he => hw1 (collinear3_of_eq he.symm)
  have hw1v0 : w1 ≠ u0 := fun he => hw1 (collinear3_pair_left he)
  have hw1v1 : w1 ≠ u1 := fun he => hw1 (collinear3_pair_right he)
  have hw2v0 : w2 ≠ u0 := fun he => hw2 (collinear3_pair_left he)
  have hw2v1 : w2 ≠ u1 := fun he => hw2 (collinear3_pair_right he)
  have hw1w2 : w1 ≠ w2 := fun he => by subst he; rw [azim_self] at hpos; exact lt_irrefl 0 hpos
  intro z hz
  obtain ⟨aa, bb, xx, yy, hxx0, hyy0, hone, hzy⟩ :=
    p25h4_affGe22_coeffs hu0u1 hw1w2 hw1v0.symm hw2v0.symm hw1v1.symm hw2v1.symm hz
  rw [wedgeGe, Set.mem_ofPred_eq]
  by_cases hyyz : yy = 0
  · have hz0 := p25h4_azim0_of_affGe hw1 hu0u1 hw1v0 hw1v1 aa bb xx hxx0
      (by linarith) (by simpa [hyyz] using hzy)
    exact ⟨azim_nonneg _ _ _ _, hz0 ▸ azim_nonneg _ _ _ _⟩
  · have hyypos : 0 < yy := lt_of_le_of_ne hyy0 (Ne.symm hyyz)
    by_cases hxxz : xx = 0
    · have hzy2 : z - u0 = yy • (w2 - u0) + bb • (u1 - u0) := by
        rw [hzy, hxxz, show aa = 1 - bb - yy by linarith]; module
      have hzGt : z ∈ affGt ({u0, u1} : Set V3) {w2} :=
        (affGt_pair_iff hu0u1 hw2v0 hw2v1).mpr ⟨yy, hyypos, bb, hzy2⟩
      have hncz : ¬ Collinear3 u0 u1 z := fun hcol => by
        obtain ⟨t, ht⟩ := (collinear3_iff_smul hu0u1.symm).mp hcol
        have hstep : yy • (w2 - u0) = ((t - bb) • (u1 - u0) : V3) := by
          rw [hzy2] at ht; rw [sub_smul]; linear_combination (norm := module) ht
        exact hw2 ((collinear3_iff_smul hu0u1.symm).mpr ⟨(t - bb) / yy,
          smul_right_injective _ hyypos.ne' (by
            dsimp only; rw [smul_smul, mul_div_cancel₀ _ hyypos.ne']; exact hstep)⟩)
      exact ⟨azim_nonneg _ _ _ _, le_of_eq ((azim_eq_azim_iff_alt hw1 hncz hw2).mpr hzGt)⟩
    · exact WEDGE_SUBSET_WEDGE_GE u0 u1 w1 w2 (by
        change z ∈ Kepler.Geom.wedge u0 u1 w1 w2
        rw [wedge_eq_affGt hw1 hw2 hpos hpi]
        exact p25h4_mem_affGt22 hu0u1 hw1w2 hw1v0.symm hw2v0.symm hw1v1.symm hw2v1.symm
          aa bb xx yy (lt_of_le_of_ne hxx0 (Ne.symm hxxz)) hyypos hone hzy)

theorem p25h4_coplanar_hull_null {t : Set V3} (hcop : Coplanar t) :
    nullSet (convexHull ℝ t) := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  exact measure_mono_null ((convexHull_subset_affineSpan (s := t)).trans (affineSpan_le_of_subset_coe hsp))
    (Measure.addHaar_affineSubspace volume _ (p25_affineSpan_three_ne_top u v w))

private theorem p25h4_wedge_ge_almost_disjoint (u0 u1 v1 v2 : V3)
    (h1 : ¬ Collinear3 u0 u1 v1) (h2 : ¬ Collinear3 u0 u1 v2) :
    wedgeGe u0 u1 v1 v2 ∩ wedgeGe u0 u1 v2 v1 ⊆
      affGe ({u0, u1} : Set V3) {v1} ∪ affGe ({u0, u1} : Set V3) {v2} := by
  have hu1u0 : u1 ≠ u0 := fun he => h1 (collinear3_of_eq he)
  rintro z ⟨ha1, ha2⟩
  simp only [wedgeGe, Set.mem_ofPred_eq] at ha1 ha2
  have hzero : ∀ v, ¬ Collinear3 u0 u1 v → azim u0 u1 v z = 0 →
      z ∈ affGe ({u0, u1} : Set V3) {v} := fun v hv h0 => by
    by_cases hcolz : Collinear3 u0 u1 z
    · exact p25w5_collinear3_line_affGe hcolz hv
    · exact p25w5_affGt_le_affGe _ _ ((azim_eq_zero_iff_alt hv hcolz).mp h0)
  by_cases hcolz : Collinear3 u0 u1 z
  · exact Or.inl (hzero v1 h1 (by simp only [azim, Or.inr hcolz, ↓reduceIte]))
  by_cases hθ0 : azim u0 u1 v1 v2 = 0
  · exact Or.inl (hzero v1 h1 (le_antisymm (ha1.2.trans hθ0.le) (azim_nonneg _ _ _ _)))
  by_cases hφ0 : azim u0 u1 v1 z = 0
  · exact Or.inl (hzero v1 h1 hφ0)
  by_cases hψ0 : azim u0 u1 v2 z = 0
  · exact Or.inr (hzero v2 h2 hψ0)
  have hcomplC : azim u0 u1 z v1 = 2 * Real.pi - azim u0 u1 v1 z := by
    simp only [azim_compl h1 hcolz, hφ0, ↓reduceIte]
  have hcomplD : azim u0 u1 z v2 = 2 * Real.pi - azim u0 u1 v2 z := by
    simp only [azim_compl h2 hcolz, hψ0, ↓reduceIte]
  have hcomplDC : azim u0 u1 v2 v1 = 2 * Real.pi - azim u0 u1 v1 v2 := by
    simp only [azim_compl h1 h2, hθ0, ↓reduceIte]
  by_cases hle : azim u0 u1 z v2 ≤ azim u0 u1 z v1
  · have hfan := sum4_azim_fan hu1u0 hcolz h2 h1 hle
    rw [hcomplC, hcomplD, hcomplDC] at hfan; exact absurd (by linarith) hφ0
  · have hfan := sum4_azim_fan hu1u0 hcolz h1 h2 (not_le.mp hle).le
    rw [hcomplD, hcomplC] at hfan; exact absurd (by linarith) hψ0

theorem MCELL4_AZIM_LT_PI (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) < Real.pi := by
  have hfi := MCELL4_FI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hnc1 : ¬ Collinear3 (elV ul 0) (elV ul 1) (f i) :=
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f i hp hs hr
  have hnc2 : ¬ Collinear3 (elV ul 0) (elV ul 1) (f (i + 1)) :=
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f (i + 1) hp hs hr
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hpi
  · exact hnn (hfi ▸ p25h4_coplanar_hull_null (AZIM_EQ_0_PI_IMP_COPLANAR _ _ _ _ (Or.inr heq.symm)))
  · have hA0 : 0 < azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := lt_trans Real.pi_pos hpi
    have hsum := AZIM_POS_IMP_SUM_2PI_ALT _ _ _ _ hA0
    have hrevpos : 0 < azim (elV ul 0) (elV ul 1) (f (i + 1)) (f i) := by
      linarith [azim_lt_two_pi (elV ul 0) (elV ul 1) (f i) (f (i + 1))]
    have hrevpi : azim (elV ul 0) (elV ul 1) (f (i + 1)) (f i) < Real.pi := by linarith
    have hsub2 : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f (i + 1)) (f i) := by
      have h4' : convexHull ℝ ({elV ul 0, elV ul 1, f i, f (i + 1)} : Set V3) ⊆
          affGe ({elV ul 0, elV ul 1} : Set V3) {f (i + 1), f i} := by
        rw [Set.pair_comm (f (i + 1)) (f i)]
        exact CONVEX_HULL_4_SUBSET_AFF_GE_2_2 (elV ul 0) (elV ul 1) (f i) (f (i + 1))
      rw [hfi]
      exact h4'.trans (p25h4_affGe22_subset_wedgeGe _ _ _ _ hnc2 hnc1 hrevpos hrevpi)
    exact hnn (measure_mono_null (fun z hz => p25h4_wedge_ge_almost_disjoint _ _ _ _ hnc1 hnc2
      ⟨hw hz, hsub2 hz⟩) (measure_union_null (NULLSET_AFF_2_1 _ _ _) (NULLSET_AFF_2_1 _ _ _)))

theorem MCELL4_DIHX_AZIM (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    dihX V (mcell4 V ul) (elV ul 0, elV ul 1) = azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
  have hnc1 : ¬ Collinear3 (elV ul 0) (elV ul 1) (f i) :=
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f i hp hs hr
  have hnc2 : ¬ Collinear3 (elV ul 0) (elV ul 1) (f (i + 1)) :=
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f (i + 1) hp hs hr
  have hlt := MCELL4_AZIM_LT_PI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hbarFI := MCELL4_BARV_FI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hD1 := (DIHX_DIH_Y_lemma V (mcell4 V ul) [elV ul 0, elV ul 1, f i, f (i + 1)]
      (elV ul 0) (elV ul 1) (f i) (f (i + 1)) 4
      (dist (elV ul 0) (elV ul 1)) (dist (elV ul 0) (f i)) (dist (elV ul 0) (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist (elV ul 1) (f (i + 1))) (dist (elV ul 1) (f i))
      hs hp hbarFI.1 (by norm_num) (hbarFI.2.trans (BumpP4.MCELL4 V _)) hnn
      rfl rfl rfl rfl rfl rfl rfl).1
  rw [hD1, ← DIHV_EQ_DIH_Y_4PT_B _ _ _ _ hnc1 hnc2, ← azim_dihv_same hnc1 hnc2 hlt]

theorem LEAF_RANK_HAS_SIZE (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hn : n ≠ 0) (_hp : Packing V) (_hs : saturated V) (hr : leaf_rank V ul w0 n f)
    (_hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) :
    HasSizeP25 (s_leaf V ul) n := by
  have himg : f '' {i : ℕ | i < n} = s_leaf V ul :=
    (PERIODIC_IMAGE hn (LEAF_RANK_PERIODIC V ul w0 n f hr)).trans hr.1
  have hinj : Set.InjOn f {i : ℕ | i < n} := fun i hi j hj hij => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (hr.2.2 i j hi hj hlt) (by rw [hij]; exact lt_irrefl _)
    · rfl
    · exact absurd (hr.2.2 j i hj hi hgt) (by rw [hij]; exact lt_irrefl _)
  exact ⟨himg ▸ (Set.finite_Iio n).image f, by rw [← himg, hinj.ncard_image]; exact Set.ncard_Iio_nat n⟩

private theorem p25_sum_le_of_subset {α : Type*} {s t : Set α} (hs : s.Finite)
    (ht : t.Finite) (hsub : s ⊆ t) (f : α → ℝ)
    (hnn : ∀ a ∈ t, 0 ≤ f a) : setSum s f ≤ setSum t f := by
  simp only [setSum, hs, ht, ↓reduceDIte]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ht.mem_toFinset.mpr (hsub (hs.mem_toFinset.mp ha)))
    fun a ha _ => hnn a (ht.mem_toFinset.mp ha)

private theorem p25_setSum_pair {α : Type*} {a b : α} (hab : a ≠ b) (f : α → ℝ) :
    setSum {a, b} f = f a + f b := by
  have hfin : ({a, b} : Set α).Finite := by simp
  simp only [setSum, hfin, ↓reduceDIte, show hfin.toFinset = {a, b} by ext; simp]
  rw [Finset.sum_pair hab]

theorem MCELL4_FULL_WEDGE (V : Set V3) (X : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul)) (hm : X ∈ mcellSet V)
    (hX : X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)))
    (he : {elV ul 0, elV ul 1} ∈ edgeX V X)
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    X = mcell4 V ul := by
  obtain ⟨k, ul', hXk, hbul'⟩ := hm
  by_contra hne
  rcases Nat.lt_or_ge k 2 with hkle | _
  · rw [hXk, BumpP4.EDGE_IMP_K2 V ul' k hs hp hbul' (by omega)] at he; exact he
  have hreu : setSum
      {Y | Y ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V Y ∧
        Y ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))}
      (fun Y => dihX V Y (elV ul 0, elV ul 1)) =
      azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) :=
    LEAF_RANK_REUHADY V [elV ul 0, elV ul 1] w0 n f i hn hp hs
      (LEAF_RANK_HAS_SIZE V _ w0 n f (by omega) hp hs hr hnc) hnc hr
  have hM4in : mcell4 V ul ∈ {Y | Y ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V Y ∧
      Y ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))} :=
    ⟨⟨4, ul, BumpP4.MCELL4 V ul, hb⟩,
      (BumpP4.MCELL4_EDGE V ul (elV ul 0) (elV ul 1) hp hs hnn hb).2
        ⟨ne₁₂_of_not_collinear hnc, by
          rintro _ (rfl | rfl)
          · exact p25_elV_mem (by have := hb.1; omega)
          · exact p25_elV_mem (by have := hb.1; omega)⟩, hw⟩
  have hAfin : ({Y | Y ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V Y ∧
      Y ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))} : Set (Set V3)).Finite :=
    (FINITE_EDGE_X2 V {elV ul 0, elV ul 1} (elV ul 0) (elV ul 1) hp hs rfl).subset fun _ hz => ⟨hz.1, hz.2.1⟩
  have hle0 : dihX V X (elV ul 0, elV ul 1) ≤ 0 := by
    have hchain := p25_sum_le_of_subset (Set.toFinite {X, mcell4 V ul}) hAfin
      (by rintro _ (rfl | rfl); exact ⟨⟨k, ul', hXk, hbul'⟩, he, hX⟩; exact hM4in)
      (fun Y => dihX V Y (elV ul 0, elV ul 1)) (fun z _ => (DIHX_RANGE V z _ _).1)
    rw [p25_setSum_pair hne, hreu, MCELL4_DIHX_AZIM V ul w0 n f i hp hs hr hb hnc hn hnn hw] at hchain
    linarith
  rcases Nat.lt_or_ge k 3 with hk3 | _
  · have hX2 : X = mcell2 V ul' := by
      rw [show k = 2 by omega] at hXk; exact hXk.trans (BumpP4.MCELL2 V ul').symm
    obtain ⟨vl, hbv, hu0, hu1, hxv⟩ := MCELL2_EDGE_FIRST hs hp hbul' (hX2 ▸ he)
    have e0 : elV vl 0 = elV ul 0 := hu0.symm; have e1 : elV vl 1 = elV ul 1 := hu1.symm
    have hpos : 0 < dihX V X (elV ul 0, elV ul 1) := by
      rw [hX2, hxv, ← e0, ← e1]
      exact MCELL2_DIHX_POS V (mcell2 V vl) vl hs hp hbv rfl (by rw [e0, e1, ← hxv, ← hX2]; exact he)
    linarith
  rcases Nat.lt_or_ge k 4 with hk4 | _
  · have hX3 : X = mcell3 V ul' := by
      rw [show k = 3 by omega] at hXk; exact hXk.trans (BumpP4.MCELL3 V ul').symm
    obtain ⟨vl, hbv, hu0, hu1, hxv⟩ := MCELL3_EDGE_FIRST hs hp hbul' (hX3 ▸ he)
    have e0 : elV vl 0 = elV ul 0 := hu0.symm; have e1 : elV vl 1 = elV ul 1 := hu1.symm
    have hpos : 0 < dihX V X (elV ul 0, elV ul 1) := by
      rw [hX3, hxv, ← e0, ← e1]
      exact MCELL3_DIHX_POS V (mcell3 V vl) vl hs hp hbv rfl (by rw [e0, e1, ← hxv, ← hX3]; exact he)
    linarith
  have hX4 : X = mcell4 V ul' := hXk.trans (by unfold mcell; split_ifs <;> first | omega | rfl)
  have he4 : {elV ul 0, elV ul 1} ∈ edgeX V (mcell4 V ul') := hX4 ▸ he
  have hnn4 : ¬ nullSet (mcell4 V ul') := fun hnull => by
    have hempt := BumpP4.RIJRIED V ul' 4 (BumpP4.MCELL4 V ul' ▸ hnull)
    rw [← BumpP4.MCELL4] at hempt; rw [hempt] at he4; exact he4
  obtain ⟨vl, hbv, hu0, hu1, hxv⟩ := MCELL4_EDGE_FIRST hs hp hbul' he4
  have e0 : elV vl 0 = elV ul 0 := hu0.symm; have e1 : elV vl 1 = elV ul 1 := hu1.symm
  have hfiul := MCELL4_FI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hfivl := MCELL4_FI V vl w0 n f i hp hs (by rw [e0, e1]; exact hr) hbv
    (by rw [e0, e1]; exact hnc) hn (hxv ▸ hnn4) (by rw [e0, e1, ← hxv, ← hX4]; exact hX)
  exact hne (hX4.trans (hxv.trans (by rw [hfivl, hfiul, e0, e1])))

private theorem p25r_list4_nodup {ul : List V3} (hlen : ul.length = 4)
    (hc : Set.ncard (ul.toFinset : Set V3) = 4) : ul.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hdist := CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT ul
    (by rw [Nat.card_coe_set_eq, hc, hlen]) i.1 j.1 i.2 j.2 (fun h => hne (Fin.ext h))
  exact hdist (by simp only [elV, List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2]; exact hij)

private theorem p25r_getD_idxOf {l : List V3} {x : V3} (hx : x ∈ l) :
    l.getD (l.idxOf x) 0 = x := by
  have hlt := List.idxOf_lt_length_iff.mpr hx
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]

private theorem p25r_idxOf_getD {l : List V3} (hn : l.Nodup) {j : ℕ} (hj : j < l.length) :
    l.idxOf (l.getD j 0) = j := by
  have hlt := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (Finset.mem_coe.mp (p25_elV_mem hj)))
  exact (hn.getElem_inj_iff (hi := hlt) (hj := hj)).mp (by
    rw [List.getElem_idxOf hlt]; exact List.getD_eq_getElem _ _ hj)

private noncomputable def p25r_idxMap (ul vl : List V3) (j : ℕ) : ℕ :=
  if j < 4 then vl.idxOf (ul.getD j 0) else j

private theorem p25r_idxMap_comp {ul vl : List V3} (hul : ul.length = 4) (hvl : vl.length = 4)
    (hset : (ul.toFinset : Set V3) = (vl.toFinset : Set V3)) (hnu : ul.Nodup) (j : ℕ) :
    p25r_idxMap vl ul (p25r_idxMap ul vl j) = j := by
  by_cases hj : j < 4
  · have hmem : ul.getD j 0 ∈ vl := List.mem_toFinset.mp (Finset.mem_coe.mp (hset ▸ p25_elV_mem (hul ▸ hj)))
    have hlt : vl.idxOf (ul.getD j 0) < 4 := hvl ▸ List.idxOf_lt_length_iff.mpr hmem
    simp only [p25r_idxMap, hj, hlt, ↓reduceIte, p25r_getD_idxOf hmem]
    exact p25r_idxOf_getD hnu (hul ▸ hj)
  · simp only [p25r_idxMap, hj, ↓reduceIte]

theorem MCELL4_REPARAM (V : Set V3) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hc : Set.ncard (ul.toFinset : Set V3) = 4)
    (hs' : (ul.toFinset : Set V3) = (vl.toFinset : Set V3)) (hl : vl.length = 4)
    (hnn : ¬ nullSet (mcell4 V ul)) (hb : barV V 3 ul) :
    mcell4 V ul = mcell4 V vl ∧ barV V 3 vl := by
  have hnu := p25r_list4_nodup hb.1 hc
  have hnv := p25r_list4_nodup hl (hs' ▸ hc)
  have hgf := p25r_idxMap_comp hb.1 hl hs' hnu
  have hfg := p25r_idxMap_comp hl hb.1 hs'.symm hnv
  let p : Equiv.Perm ℕ := Equiv.ofBijective (p25r_idxMap ul vl)
    ⟨fun a b hab => by rw [← hgf a, hab, hgf b], fun b => ⟨p25r_idxMap vl ul b, hfg b⟩⟩
  have hperm : permutes p (Set.Icc 0 3) := fun x => by
    change x ∈ Set.Icc 0 3 ↔ p25r_idxMap ul vl x ∈ Set.Icc 0 3
    by_cases hx : x < 4
    · have hm : ul.getD x 0 ∈ vl := List.mem_toFinset.mp (Finset.mem_coe.mp (hs' ▸ p25_elV_mem (hb.1 ▸ hx)))
      have hlt : vl.idxOf (ul.getD x 0) < 4 := hl ▸ List.idxOf_lt_length_iff.mpr hm
      simp only [p25r_idxMap, hx, ↓reduceIte, Set.mem_Icc]; omega
    · simp only [p25r_idxMap, hx, ↓reduceIte]
  have hfix : ∀ j, 4 ≤ j → p j = j := fun j hj => by
    change p25r_idxMap ul vl j = j; simp only [p25r_idxMap, show ¬(j < 4) by omega, ↓reduceIte]
  have hqget : ∀ i, i < 4 → ul.getD (p.symm i) 0 = vl.getD i 0 := fun i hi => by
    rw [(Equiv.symm_apply_eq p).mpr (hfg i).symm]
    simp only [p25r_idxMap, hi, ↓reduceIte]
    have hm : vl.getD i 0 ∈ ul := List.mem_toFinset.mp (Finset.mem_coe.mp (hs'.symm ▸ p25_elV_mem (hl ▸ hi)))
    exact p25r_getD_idxOf hm
  have hleft : leftActionList p ul = vl := by
    rw [leftActionList, hb.1, show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil]
    change [ul.getD (p.symm 0) 0, ul.getD (p.symm 1) 0, ul.getD (p.symm 2) 0, ul.getD (p.symm 3) 0] = vl
    rw [hqget 0 (by omega), hqget 1 (by omega), hqget 2 (by omega), hqget 3 (by omega)]
    exact (p25_list4_eq vl hl).symm
  have hlt : Kepler.Text.hl ul < Real.sqrt 2 := by
    by_contra hcon; exact hnn (by simp only [mcell4, hcon, ↓reduceIte]; exact measure_empty)
  have hmc : mcell4 V ul = mcell4 V vl := by
    have hhl : Kepler.Text.hl vl = Kepler.Text.hl ul := by unfold Kepler.Text.hl; rw [hs']
    simp only [mcell4, hlt, hhl, hs', ↓reduceIte]
  have hne4 : mcell 4 V ul ≠ ∅ := fun h0 =>
    hnn (by change nullSet (mcell 4 V ul); rw [h0]; exact measure_empty)
  exact ⟨hmc, QZKSYKG1 (k := 4) hs hp hb (by norm_num) hne4 hperm hfix hleft.symm⟩

theorem p25w3_setSum_congr {α : Type*} {s t : Set α} {g : α → ℝ} (h : s = t) :
    setSum s g = setSum t g := by rw [h]

theorem p25w3_dist_of_pair {a b c d : V3}
    (h : ({a, b} : Set V3) = {c, d}) : dist a b = dist c d := by
  rcases Set.pair_eq_pair_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact dist_comm _ _

theorem MCELL4_GG (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (_hX : mcell4 V ul = mcell4 V ul) (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    gg_mcell V f (elV ul 0) (elV ul 1) i =
      gammaX V (mcell4 V ul) lmfun * criticalWeight V (mcell4 V ul) +
        betaBumpV1 V {elV ul 0, elV ul 1} (mcell4 V ul) := by
  have he4 : ({elV ul 0, elV ul 1} : Set V3) ∈ edgeX V (mcell4 V ul) :=
    (BumpP4.MCELL4_EDGE V ul (elV ul 0) (elV ul 1) hp hs hnn hb).2
      ⟨ne₁₂_of_not_collinear hnc, by
        rintro _ (rfl | rfl)
        · exact p25_elV_mem (by have := hb.1; omega)
        · exact p25_elV_mem (by have := hb.1; omega)⟩
  have hset : ({Y | Y ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V Y ∧
      Y ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))} : Set (Set V3)) = {mcell4 V ul} := by
    ext Y; exact ⟨fun ⟨hm, he, hsub⟩ => MCELL4_FULL_WEDGE V Y ul w0 n f i hp hs hr hb hnc hn hnn hm hsub he hw,
      fun h => h ▸ ⟨⟨4, ul, BumpP4.MCELL4 V ul, hb⟩, he4, hw⟩⟩
  unfold gg_mcell
  rw [hset]
  have hfin := Set.finite_singleton (mcell4 V ul)
  simp [setSum, hfin]

theorem LEAF_RANK_S_LEAF (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hr : leaf_rank V ul w0 n f) : f i ∈ s_leaf V ul :=
  hr.1 ▸ ⟨i, Set.mem_univ _, rfl⟩

theorem CC_CELL_SUBSET_WEDGE (V : Set V3) (ul : List V3) (u0 u1 w0 : V3) (n : ℕ)
    (f : ℕ → V3) (j : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hn : 1 < n)
    (he : ({u0, u1} : Set V3) = {elV ul 0, elV ul 1})
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) :
    ccCell V [u0, u1, f j] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f j) (f (j + 1)) ∨
      ccCell V [u0, u1, f j] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f (j + (n - 1))) (f j) := by
  have hn0 : n ≠ 0 := by omega
  have feq : ∀ a b, a % n = b % n → f a = f b := fun a b hab => by
    rw [← p25_f_mod hr.2.1 a, ← p25_f_mod hr.2.1 b, hab]
  set i := j % n
  have hi : i < n := Nat.mod_lt j (by omega)
  rw [feq j i (Nat.mod_mod j n).symm,
    feq (j + 1) (i + 1) (by simp only [i, Nat.add_mod, Nat.mod_mod]),
    feq (j + (n - 1)) (i + (n - 1)) (by simp only [i, Nat.add_mod, Nat.mod_mod])]
  have core : ∀ b b' : V3, leaf V [b, b', f i] → ({b, b'} : Set V3) = {elV ul 0, elV ul 1} →
      ccCell V [b, b', f i] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ∨
        ccCell V [b, b', f i] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f (i + (n - 1))) (f i) :=
    fun b b' hlL hbset => by
      have hel := EL_CC_UH (V := V) (ul := [b, b', f i]) hp hs hlL
      have hstem : ({elV ul 0, elV ul 1} : Set V3) ∈ edgeX V (ccCell V [b, b', f i]) := by
        have hsE := STEM_EDGEX (V := V) (ul := [b, b', f i]) hp hs hlL
        rw [hel.1, hel.2.1] at hsE; exact hbset ▸ hsE
      obtain ⟨i', hi'', hsub⟩ := MCELL_IN_WEDGE V [elV ul 0, elV ul 1] w0 n f (ccCell V [b, b', f i])
        hn hp hs (LEAF_RANK_HAS_SIZE V _ w0 n f hn0 hp hs hr hnc) hnc hr
        (CC_CELL_IN_MCELL_SET hs hp hlL) (CC_CELL_NOT_NULLSET hp hs hlL) hstem
      have hu2 : f i ∈ ccCell V [b, b', f i] := by
        have h2u := U2_IN_CC_CELL (V := V) (ul := [b, b', f i]) hp hs hlL
        rwa [hel.2.2] at h2u
      rcases S_LEAF_IN_WEDGE_GE V [elV ul 0, elV ul 1] (f i) w0 n f i' i hp hs hr
          (s_leaf_leaf V _ _ (LEAF_RANK_S_LEAF V _ w0 n f i hr)) hnc hn rfl hi (hsub hu2) with hc | hc
      · left
        have hem := (LEAF_RANK_AZIM_INJ V [elV ul 0, elV ul 1] w0 n f i i' hs hp hn0 hnc hr).1
          (by rw [hc]; exact azim_self _ _ _)
        rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi''] at hem
        exact hem ▸ hsub
      · right
        have hem := (LEAF_RANK_AZIM_INJ V [elV ul 0, elV ul 1] w0 n f i (i' + 1) hs hp hn0 hnc hr).1
          (by rw [hc]; exact azim_self _ _ _)
        have hmod2 : i' % n = (i + (n - 1)) % n := by
          rcases Nat.lt_or_ge (i' + 1) n with hlt | _
          · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hlt] at hem
            rw [hem, show i' + 1 + (n - 1) = i' + n by omega, Nat.add_mod_right]
          · have hi1 : i' + 1 = n := by omega
            rw [Nat.mod_eq_of_lt hi, hi1, Nat.mod_self] at hem
            rw [hem, Nat.zero_add, show i' = n - 1 by omega]
        rw [← hc] at hsub; exact feq (i + (n - 1)) i' hmod2.symm ▸ hsub
  have hlA := s_leaf_leaf V [elV ul 0, elV ul 1] (f i) (LEAF_RANK_S_LEAF V _ w0 n f i hr)
  rcases Set.pair_eq_pair_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact core _ _ hlA rfl
  · exact core _ _ (ZASUVOR hp hs hlA).1 (Set.pair_comm _ _)

theorem WEDGE_UNIQUE_CC_CELL (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i j : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hn : 1 < n)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) :
    ¬ (ccCell V [elV ul 0, elV ul 1, f j] ⊆
          wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ∧
        ccCell V [elV ul 1, elV ul 0, f j] ⊆
          wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) := by
  rintro ⟨hA, hB⟩
  have h01 : elV ul 0 ≠ elV ul 1 := fun h => hnc (collinear3_of_eq h.symm)
  have core : ∀ u0 u1 : V3, ({u0, u1} : Set V3) = {elV ul 0, elV ul 1} →
      leaf V [u0, u1, f j] → ccKe V [u0, u1, f j] = 4 →
      ccCell V [u0, u1, f j] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) →
      ccCell V [u1, u0, f j] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) → False :=
    fun u0 u1 hpair hlf hke4 hsub1 hsub2 => by
      have hu01 : u0 ≠ u1 := fun h => by
        subst h
        rcases Set.pair_eq_pair_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h01 (h1.symm.trans h2)
        · exact h01 (h2.symm.trans h1)
      have hleafB := (ZASUVOR hp hs hlf).1
      obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, f j]) hp hs hlf
      have hbaruh : barV V 3 (ccUh V [u0, u1, f j]) :=
        (Classical.choose_spec (cc_uh_exists V [u0, u1, f j]) hp hs hlf).1
      have hccA : ccCell V [u0, u1, f j] = mcell4 V (ccUh V [u0, u1, f j]) := by
        show mcell (ccKe V [u0, u1, f j]) V _ = _; simp [hke4, mcell]
      have hnn : ¬ nullSet (mcell4 V (ccUh V [u0, u1, f j])) :=
        hccA ▸ CC_CELL_NOT_NULLSET hp hs hlf
      have hstemE : ({u0, u1} : Set V3) ∈ edgeX V (mcell4 V (ccUh V [u0, u1, f j])) := by
        have hsE := STEM_EDGEX (V := V) (ul := [u0, u1, f j]) hp hs hlf
        rw [hccA, e0, e1] at hsE; exact hsE
      obtain ⟨vl, hbv, he0, he1, heq4⟩ := MCELL4_EDGE_FIRST hs hp hbaruh (hpair ▸ hstemE)
      have c0 : elV vl 0 = elV ul 0 := he0.symm; have c1 : elV vl 1 = elV ul 1 := he1.symm
      have hEv : ({elV vl 0, elV vl 1} : Set V3) ∈ edgeX V (ccCell V [u1, u0, f j]) := by
        have hEB := STEM_EDGEX (V := V) (ul := [u1, u0, f j]) hp hs hleafB
        obtain ⟨f0, f1, -⟩ := EL_CC_UH (V := V) (ul := [u1, u0, f j]) hp hs hleafB
        rw [f0, f1] at hEB
        rwa [c0, c1, ← hpair, Set.pair_comm]
      have hBW := MCELL4_FULL_WEDGE V (ccCell V [u1, u0, f j]) vl w0 n f i hp hs
        (by rw [c0, c1]; exact hr) hbv (by rw [c0, c1]; exact hnc) hn (heq4 ▸ hnn)
        (CC_CELL_IN_MCELL_SET hs hp hleafB) (by rw [c0, c1]; exact hsub2) hEv
        (by rw [c0, c1, ← heq4, ← hccA]; exact hsub1)
      have hfue := FUEIMOV_4 hs hp hlf hleafB (hccA.trans (heq4.trans hBW.symm))
        (ZASUVOR hp hs hlf).2 hke4 (fun h => hu01 (List.cons.inj h).1)
      have hB2 := EL_CC_UH (V := V) (ul := [u1, u0, f j]) hp hs hleafB
      rw [hfue] at hB2
      have hcard := CC_CELL_EXTREME_CARD (pp := (ccUh V [u0, u1, f j]).getD 3 0) hp hs hlf
        (by simp [hke4])
      have hdist := CARD4_ALL_DISTINCT hcard
      have h2c : (ccUh V [u0, u1, f j]).getD 2 0 = f j := by simpa using e2
      have h3c : (ccUh V [u0, u1, f j]).getD 3 0 = f j := by simpa using hB2.2.2
      exact hdist.2.2.2.2.2 (h2c.trans h3c.symm)
  have hmem := LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f j hr
  have hlA := s_leaf_leaf V [elV ul 0, elV ul 1] (f j) hmem
  rw [S_LEAF_SET, Set.mem_ofPred_eq] at hmem
  rcases hmem.2 with hd | hd
  · exact core (elV ul 0) (elV ul 1) rfl hlA hd hA hB
  · exact core (elV ul 1) (elV ul 0) (Set.pair_comm _ _) (ZASUVOR hp hs hlA).1 hd hB hA

theorem p25h4_collinear3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases ha : a = x
  · subst ha; simp only [sub_self]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
  · rw [collinear3_iff_smul ha, collinear3_iff_smul (sub_ne_zero.mpr ha)]; simp only [sub_zero]

end Kepler.Text
