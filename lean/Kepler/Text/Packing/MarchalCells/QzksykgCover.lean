module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Packing.MarchalCells.Mcell2RogersCover

@[expose] public section

/-!
# Barycentric Face Decomposition and Rogers Cover `QZKSYKG2` (`QZKSYKG.hl`, Part 3)

Port of Flyspeck `packing/QZKSYKG.hl` (`QZKSYKG2`):
* Barycentric face decomposition and 2D/3D affine simplex covers (`p14_face_decomp`,
  `p14_affine_tri_cover`, `p14_affine_tetra_cover`) and `k = 3, 4` cell-cover branches.
* `QZKSYKG2`: every Marchal cell `mcell k V ul` (`k ∈ {0, 1, 2, 3, 4}`) is covered by
  the union of Rogers simplices over all tail-fixed permutations of `0..k-1`.
-/

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ## Barycentric coordinates & abstract face decomposition -/

private theorem p14_bary {n : ℕ} {v : Fin n → V3} (hinj : Function.Injective v)
    {x : V3} (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∑ i, lam i • v i = x) := by
  have hx' : x ∈ convexHull ℝ ((Finset.univ.image v : Finset V3) : Set V3) := by
    rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx'
  have h1 : ∑ y ∈ Finset.univ.image v, w y = ∑ i, w (v i) := Finset.sum_image fun _ _ _ _ h => hinj h
  have h2 : ∑ y ∈ Finset.univ.image v, w y • y = ∑ i, w (v i) • v i := Finset.sum_image fun _ _ _ _ h => hinj h
  exact ⟨fun i => w (v i), fun i => hw0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
    h1.symm.trans hw1, h2.symm.trans hwx⟩

private theorem p14_face_decomp {n : ℕ} {v : Fin n → V3} {x c : V3} {lam mu : Fin n → ℝ}
    (hlam0 : ∀ i, 0 ≤ lam i) (hmu0 : ∀ i, 0 ≤ mu i)
    (hlam1 : ∑ i, lam i = 1) (hmu1 : ∑ i, mu i = 1)
    (hx : ∑ i, lam i • v i = x) (hc : ∑ i, mu i • v i = c)
    (hne : x ≠ c) :
    ∃ (i0 : Fin n) (t : ℝ) (y : V3) (nu : Fin n → ℝ), 0 ≤ t ∧ t < 1 ∧
      x = t • c + (1 - t) • y ∧
      (∀ i, 0 ≤ nu i) ∧ (∑ i, nu i = 1) ∧ y = ∑ i, nu i • v i ∧ nu i0 = 0 ∧
      y ∈ convexHull ℝ (v '' {i | i ≠ i0}) := by
  set S : Finset (Fin n) := Finset.univ.filter fun i => 0 < mu i
  have hSne : S.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hz : ∀ i, mu i = 0 := fun i => by
      have hi : i ∉ S := by rw [hcon]; exact Finset.notMem_empty i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hmu0 i)
    exact one_ne_zero (hmu1 ▸ Finset.sum_eq_zero fun i _ => hz i)
  obtain ⟨i0, hi0S, hi0min⟩ := Finset.exists_min_image S (fun i => lam i / mu i) hSne
  have hi0pos : 0 < mu i0 := (Finset.mem_filter.mp hi0S).2
  set t : ℝ := lam i0 / mu i0
  have ht0 : 0 ≤ t := div_nonneg (hlam0 i0) hi0pos.le
  have hex : ∃ j, lam j < mu j := by
    by_contra hcon
    push Not at hcon
    have hsumz : ∑ i, (lam i - mu i) = 0 := by rw [Finset.sum_sub_distrib, hlam1, hmu1, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hcon i)).mp hsumz
    exact hne (by rw [← hx, ← hc]; exact Finset.sum_congr rfl fun i _ => by rw [sub_eq_zero.mp (hzero i (Finset.mem_univ i))])
  obtain ⟨j, hj⟩ := hex
  have hjpos : 0 < mu j := lt_of_le_of_lt (hlam0 j) hj
  have ht1 : t < 1 := (hi0min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjpos⟩)).trans_lt
    ((div_lt_one hjpos).mpr hj)
  have h1t : (1 : ℝ) - t ≠ 0 := by linarith
  set nu : Fin n → ℝ := fun i => (1 - t)⁻¹ * (lam i - t * mu i)
  have hnu0 : ∀ i, 0 ≤ nu i := fun i => by
    by_cases hi : 0 < mu i
    · have hti : t * mu i ≤ lam i :=
        (le_div_iff₀ hi).mp (hi0min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      exact mul_nonneg (inv_nonneg.mpr (by linarith)) (by linarith)
    · have hz : mu i = 0 := le_antisymm (le_of_not_gt hi) (hmu0 i)
      simpa only [nu, hz, mul_zero, sub_zero] using mul_nonneg (inv_nonneg.mpr (by linarith)) (hlam0 i)
  have hnu_i0 : nu i0 = 0 := by
    simp only [nu, t, div_mul_cancel₀ _ hi0pos.ne', sub_self, mul_zero]
  have hnu1 : ∑ i, nu i = 1 := by
    simp only [nu, ← Finset.mul_sum, Finset.sum_sub_distrib, hlam1, hmu1, mul_one,
      inv_mul_cancel₀ h1t]
  refine ⟨i0, t, ∑ i, nu i • v i, nu, ht0, ht1, ?_, hnu0, hnu1, rfl, hnu_i0, ?_⟩
  · have hyx : (1 - t) • (∑ i, nu i • v i) = x - t • c := by
      rw [Finset.smul_sum, ← hx, ← hc, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul, ← sub_smul]
      simp only [nu, mul_inv_cancel_left₀ h1t]
    rw [hyx]; module
  · have hsum' : ∑ i, nu i • v i = ∑ i ∈ Finset.univ.erase i0, nu i • v i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i0), hnu_i0, zero_smul, add_zero]
    have hcoef1 : ∑ i ∈ Finset.univ.erase i0, nu i = 1 := by
      have h := Finset.sum_erase_add Finset.univ nu (Finset.mem_univ i0)
      rw [hnu_i0, add_zero, hnu1] at h; exact h
    rw [hsum']
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hnu0 i) hcoef1
      fun i hi => subset_convexHull ℝ _ ⟨i, Finset.ne_of_mem_erase hi, rfl⟩

/-! ## 2D and 3D affine covers -/

private theorem p14_in_tri_pair {A B M cc x y : V3} {t s : ℝ}
    (hM : M = midpoint ℝ A B)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hy : y = (1 - s) • A + s • B) (hx : x = t • cc + (1 - t) • y) :
    x ∈ convexHull ℝ ({A, M, cc} : Set V3) ∨ x ∈ convexHull ℝ ({B, M, cc} : Set V3) := by
  have hmid : M = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B := by
    rw [hM, midpoint_eq_smul_add]; norm_num
  have hcomb : ∀ P : V3, y ∈ segment ℝ P M → x ∈ convexHull ℝ ({P, M, cc} : Set V3) := fun P hyseg => by
    rw [hx]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (segment_subset_convexHull (by simp) (by simp) hyseg) ht0 (sub_nonneg.mpr ht1) (by linarith)
  rcases le_or_gt s (1 / 2) with hle | hgt
  · refine Or.inl (hcomb A ?_)
    rw [segment_eq_image]
    exact ⟨2 * s, ⟨by linarith, by linarith⟩, by rw [hmid, hy]; module⟩
  · refine Or.inr (hcomb B ?_)
    rw [segment_eq_image]
    exact ⟨2 - 2 * s, ⟨by linarith, by linarith⟩, by rw [hmid, hy]; module⟩

private theorem p14_affine_tri_cover {v : Fin 3 → V3} {x cc : V3}
    (hinj : Function.Injective v)
    (hx : x ∈ convexHull ℝ (Set.range v))
    (hc : cc ∈ convexHull ℝ (Set.range v)) :
    ∃ i j : Fin 3, i ≠ j ∧
      x ∈ convexHull ℝ ({v i, midpoint ℝ (v i) (v j), cc} : Set V3) := by
  by_cases hxc : x = cc
  · exact ⟨0, 1, by decide, hxc ▸ subset_convexHull ℝ _ (by simp)⟩
  obtain ⟨lam, hlam0, hlam1, hx'⟩ := p14_bary hinj hx
  obtain ⟨mu, hmu0, hmu1, hc'⟩ := p14_bary hinj hc
  obtain ⟨i0, t, y, nu, ht0, ht1, hxdec, hnu0, hnu1, hy, hnu_i0, -⟩ :=
    p14_face_decomp hlam0 hmu0 hlam1 hmu1 hx' hc' hxc
  have hstep : ∀ a b : Fin 3, a ≠ b → (y = (1 - nu b) • v a + nu b • v b) → nu b ≤ 1 →
      ∃ i j : Fin 3, i ≠ j ∧ x ∈ convexHull ℝ ({v i, midpoint ℝ (v i) (v j), cc} : Set V3) :=
    fun a b hab hy' hb1 => by
      rcases p14_in_tri_pair rfl ht0 ht1.le (hnu0 b) hb1 hy' hxdec with h | h
      · exact ⟨a, b, hab, h⟩
      · exact ⟨b, a, hab.symm, by simpa [midpoint_comm] using h⟩
  rw [Fin.sum_univ_three] at hnu1 hy
  fin_cases i0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hnu_i0
  · exact hstep 1 2 (by decide) (by rw [hy, hnu_i0, zero_smul, zero_add, show nu 1 = 1 - nu 2 by linarith]) (by linarith [hnu0 1])
  · exact hstep 0 2 (by decide) (by rw [hy, hnu_i0, zero_smul, show nu 0 = 1 - nu 2 by linarith]; abel) (by linarith [hnu0 0])
  · exact hstep 0 1 (by decide) (by rw [hy, hnu_i0, zero_smul, add_zero, show nu 0 = 1 - nu 1 by linarith]) (by linarith [hnu0 0])

private theorem p14_affine_tetra_cover {v : Fin 4 → V3} {x cc : V3} (cf : Fin 4 → V3)
    (hinj : Function.Injective v)
    (hx : x ∈ convexHull ℝ (Set.range v))
    (hc : cc ∈ convexHull ℝ (Set.range v))
    (hcf : ∀ l : Fin 4, cf l ∈ convexHull ℝ (v '' {i | i ≠ l})) :
    ∃ i j l : Fin 4, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      x ∈ convexHull ℝ ({v i, midpoint ℝ (v i) (v j), cf l, cc} : Set V3) := by
  by_cases hxc : x = cc
  · exact ⟨0, 1, 2, by decide, by decide, by decide, hxc ▸ subset_convexHull ℝ _ (by simp)⟩
  obtain ⟨lam, hlam0, hlam1, hx'⟩ := p14_bary hinj hx
  obtain ⟨mu, hmu0, hmu1, hc'⟩ := p14_bary hinj hc
  obtain ⟨l, t, y, -, ht0, ht1, hxdec, -, -, -, -, hyface⟩ :=
    p14_face_decomp hlam0 hmu0 hlam1 hmu1 hx' hc' hxc
  have hinj' : Function.Injective (fun i : Fin 3 => v (l.succAbove i)) :=
    fun _ _ h => l.succAbove_right_injective (hinj h)
  have hrange : Set.range (fun i : Fin 3 => v (l.succAbove i)) = v '' {i | i ≠ l} := by
    change Set.range (v ∘ l.succAbove) = _; rw [Set.range_comp, Fin.range_succAbove]; rfl
  obtain ⟨i', j', hne, hmem⟩ := p14_affine_tri_cover hinj' (hrange ▸ hyface) (hrange ▸ hcf l)
  refine ⟨l.succAbove i', l.succAbove j', l,
    fun h => hne (l.succAbove_right_injective h), l.succAbove_ne i', l.succAbove_ne j', ?_⟩
  rw [hxdec]
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
    (convexHull_mono (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto) hmem)
    ht0 (sub_nonneg.mpr ht1.le) (by linarith)

/-! ## Finite permutation & index helpers -/

private def p14_natPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm ℕ where
  toFun m := if h : m < n then (σ ⟨m, h⟩ : ℕ) else m
  invFun m := if h : m < n then (σ.symm ⟨m, h⟩ : ℕ) else m
  left_inv m := by by_cases h : m < n <;> simp [h]
  right_inv m := by by_cases h : m < n <;> simp [h]

private theorem p14_natPerm_permutes {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permutes (p14_natPerm σ) {j : ℕ | j < n} := fun j => by
  by_cases h : j < n <;> simp [p14_natPerm, h]

private theorem p14_natPerm_ge {n : ℕ} (σ : Equiv.Perm (Fin n)) {j : ℕ} (hj : n ≤ j) :
    p14_natPerm σ j = j := by
  simp [p14_natPerm, Nat.not_lt.mpr hj]

private theorem p14_natPerm_symm_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (p14_natPerm σ).symm (i : ℕ) = (σ.symm i : ℕ) := by
  simp [p14_natPerm, i.isLt]

private theorem p14_fin3_complete {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ Function.Bijective ![i, j, k] := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (first | exact ⟨0, by decide, by decide, by decide⟩
           | exact ⟨1, by decide, by decide, by decide⟩
           | exact ⟨2, by decide, by decide, by decide⟩)

private theorem p14_fin4_complete {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ k : Fin 4, k ≠ i ∧ k ≠ j ∧ k ≠ l ∧ Function.Bijective ![i, j, k, l] := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first | exact absurd rfl hij | exact absurd rfl hil | exact absurd rfl hjl |
      (first | exact ⟨0, by decide, by decide, by decide, by decide⟩
             | exact ⟨1, by decide, by decide, by decide, by decide⟩
             | exact ⟨2, by decide, by decide, by decide, by decide⟩
             | exact ⟨3, by decide, by decide, by decide, by decide⟩)

private theorem p14_barV3_inj {V : Set V3} {u0 u1 u2 u3 : V3}
    (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3]) :
    Function.Injective ![u0, u1, u2, u3] := by
  have hcard := (BARV_IMP_LENGTH_EQ_CARD V [u0, u1, u2, u3] 3 hp hb).2
  have hdist := CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT [u0, u1, u2, u3] (by rw [hcard]; rfl)
  intro a b h
  by_contra hab
  exact absurd h (by
    have := hdist a b a.isLt b.isLt (Fin.val_ne_of_ne hab)
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simpa [elV] using this)

private theorem p14_three_set {v : Fin 3 → V3} {i j k : Fin 3}
    (hbij : Function.Bijective ![i, j, k]) :
    ({v i, v j, v k} : Set V3) = Set.range v := by
  ext z
  constructor
  · rintro (rfl | rfl | rfl) <;> exact Set.mem_range_self _
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := hbij.2 t
    fin_cases s <;> simp

private theorem p14_four_set {v : Fin 4 → V3} {i j k l : Fin 4}
    (hbij : Function.Bijective ![i, j, k, l]) :
    ({v i, v j, v k, v l} : Set V3) = Set.range v := by
  ext z
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> exact Set.mem_range_self _
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := hbij.2 t
    fin_cases s <;> simp

private theorem p14_range_three (a b c : V3) : Set.range ![a, b, c] = ({a, b, c} : Set V3) := by
  ext z
  exact ⟨fun ⟨t, ht⟩ => by subst ht; fin_cases t <;> simp,
    fun hz => by rcases hz with rfl | rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩⟩

private theorem p14_range_four (a b c d : V3) : Set.range ![a, b, c, d] = ({a, b, c, d} : Set V3) := by
  ext z
  exact ⟨fun ⟨t, ht⟩ => by subst ht; fin_cases t <;> simp,
    fun hz => by
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩⟩

private theorem p14_face_set3 {v : Fin 4 → V3} {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ({v i, v j, v k} : Set V3) = Set.range (fun s : Fin 3 => v (l.succAbove s)) := by
  have heq : ({i, j, k} : Finset (Fin 4)) = Finset.univ.erase l := by
    refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by assumption, Finset.mem_univ _⟩
    · rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
        Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton,
        Finset.card_erase_of_mem (Finset.mem_univ l)]
      simp
  have hind : ({i, j, k} : Set (Fin 4)) = {t | t ≠ l} := by
    rw [show ({i, j, k} : Set (Fin 4)) = (({i, j, k} : Finset (Fin 4)) : Set (Fin 4)) by simp, heq]
    ext t; simp
  have h1 : ({v i, v j, v k} : Set V3) = v '' ({i, j, k} : Set (Fin 4)) := by ext z; simp
  rw [h1, hind]
  change _ = Set.range (v ∘ l.succAbove)
  rw [Set.range_comp, Fin.range_succAbove]; rfl

/-! ## `k = 3` and `k = 4` cover branches -/

private theorem p14_k3_branch {V : Set V3} {u0 u1 u2 u3 x : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (h1 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl [u0, u1, u2, u3])
    (hx : x ∈ mcell3 V [u0, u1, u2, u3]) :
    x ∈ ⋃₀ ((fun p : Equiv.Perm ℕ => rogers V (leftActionList p [u0, u1, u2, u3])) ''
      {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 2) ∧ ∀ n : ℕ, 3 ≤ n → p n = n}) := by
  set L := [u0, u1, u2, u3]
  have htr2 : truncateSimplex 2 L = [u0, u1, u2] := (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  rw [mcell3, ite_eq_left ⟨h1, h2⟩, htr2,
    show ([u0, u1, u2].toFinset : Set V3) ∪ {mxi V L} = ({u0, u1, u2, mxi V L} : Set V3) by
      ext z; simp; tauto] at hx
  obtain ⟨x1, t1, t2, hx1, ht1, ht2, hsum, hxdec⟩ := convexHull4Imp31 hx
  have hinj4 := p14_barV3_inj hp hb
  have hinj3 : Function.Injective ![u0, u1, u2] := fun a b h => by
    have := hinj4 (show ![u0, u1, u2, u3] a.castSucc = ![u0, u1, u2, u3] b.castSucc by
      fin_cases a <;> fin_cases b <;> first | rfl | exact h)
    exact Fin.castSucc_injective 3 this
  have hbar2 : barV V 2 [u0, u1, u2] := htr2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 L hb (by omega)
  have hlt2 : hl [u0, u1, u2] < Real.sqrt 2 := htr2 ▸ h1
  have hset3 : ([u0, u1, u2].toFinset : Set V3) = ({u0, u1, u2} : Set V3) := by simp
  have hcc2mem : circumcenter ({u0, u1, u2} : Set V3) ∈ convexHull ℝ ({u0, u1, u2} : Set V3) := by
    have := XNHPWAB2 V [u0, u1, u2] 2 hp hbar2 hlt2
    rwa [XNHPWAB1 V [u0, u1, u2] 2 hp hbar2 hlt2, hset3] at this
  obtain ⟨i, j, hij, hx1mem⟩ := p14_affine_tri_cover hinj3
    (by rw [p14_range_three]; exact hx1) (by rw [p14_range_three]; exact hcc2mem)
  obtain ⟨k, -, -, hbij⟩ := p14_fin3_complete hij
  let σ : Equiv.Perm (Fin 3) := (Equiv.ofBijective ![i, j, k] hbij).symm
  let p : Equiv.Perm ℕ := p14_natPerm σ
  have hperm : permutes p (Set.Icc 0 2) := fun m => by
    simpa [Set.Icc, Nat.lt_succ_iff] using p14_natPerm_permutes σ m
  have hfix : ∀ n : ℕ, 3 ≤ n → p n = n := fun _ hn => p14_natPerm_ge σ hn
  set vl : List V3 := leftActionList p L
  have hvl_eq : vl = [![u0, u1, u2] i, ![u0, u1, u2] j, ![u0, u1, u2] k, u3] := by
    rw [show vl = leftActionList p L from rfl, p14_leftActionList_four_explicit]
    have hp0 : p.symm 0 = (i : ℕ) := by simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 0
    have hp1 : p.symm 1 = (j : ℕ) := by simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 1
    have hp2 : p.symm 2 = (k : ℕ) := by simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 2
    have hp3 : p.symm 3 = 3 := by simpa [p] using (Equiv.symm_apply_eq p).mpr (hfix 3 le_rfl).symm
    have hgd : ∀ t : Fin 3, [u0, u1, u2, u3].getD (t : ℕ) default = ![u0, u1, u2] t := fun t => by fin_cases t <;> simp
    rw [hp0, hp1, hp2, hp3]; simp only [hgd]; rfl
  obtain ⟨hbvl, hω2, hω3, -⟩ :=
    LEFT_ACTION_LIST_PROPERTIES (V := V) (ul := L) (xl := vl) (p := p) hp hs hb h1 h2 hperm hfix rfl
  have hhlpair : hl [![u0, u1, u2] i, ![u0, u1, u2] j] < Real.sqrt 2 := by
    have hvl2eq : truncateSimplex 2 vl = [![u0, u1, u2] i, ![u0, u1, u2] j, ![u0, u1, u2] k] := by
      rw [hvl_eq]; exact (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2
    have hvl1eq : truncateSimplex 1 vl = [![u0, u1, u2] i, ![u0, u1, u2] j] := by
      rw [hvl_eq]; exact (TRUNCATE_SIMPLEX_EXPLICIT_1 _ _ _ _).2.2
    have hsetvl2 : ((truncateSimplex 2 vl).toFinset : Set V3) = ([u0, u1, u2].toFinset : Set V3) := by
      rw [hvl2eq, show ([![u0, u1, u2] i, ![u0, u1, u2] j, ![u0, u1, u2] k].toFinset : Set V3) =
        {![u0, u1, u2] i, ![u0, u1, u2] j, ![u0, u1, u2] k} by simp,
        p14_three_set (v := ![u0, u1, u2]) hbij, p14_range_three, hset3]
    have hhlvl2 : hl (truncateSimplex 2 vl) < Real.sqrt 2 := by rwa [hl, hsetvl2]
    have hle := RADV_MONO (((truncateSimplex 2 vl).toFinset : Set V3)) (((truncateSimplex 1 vl).toFinset : Set V3))
      (BARV_AFFINE_INDEPENDENT V _ 2 hp (TRUNCATE_SIMPLEX_BARV V 2 3 vl hbvl (by omega)))
      (by rw [hvl1eq, hvl2eq]; intro z hz; simp at hz ⊢; tauto)
      (by rw [hvl1eq]; exact Set.ne_empty_iff_nonempty.mpr ⟨![u0, u1, u2] i, by simp⟩)
    rw [hvl1eq] at hle
    exact lt_of_le_of_lt hle hhlvl2
  have hω1vl : omegaListN V vl 1 = midpoint ℝ (![u0, u1, u2] i) (![u0, u1, u2] j) := by
    have hb1 : barV V 1 [![u0, u1, u2] i, ![u0, u1, u2] j] := by
      have := TRUNCATE_SIMPLEX_BARV V 1 3 vl hbvl (by omega)
      rwa [hvl_eq, (TRUNCATE_SIMPLEX_EXPLICIT_1 _ _ _ _).2.2] at this
    rw [hvl_eq, OMEGA_LIST_TRUNCATE_1, XNHPWAB1 V _ 1 hp hb1 hhlpair,
      show ([![u0, u1, u2] i, ![u0, u1, u2] j].toFinset : Set V3) =
        {![u0, u1, u2] i, ![u0, u1, u2] j} by simp, CIRCUMCENTER_2]
  have hω2vl : omegaListN V vl 2 = circumcenter ({u0, u1, u2} : Set V3) := by
    rw [hω2, OMEGA_LIST_TRUNCATE_2, XNHPWAB1 V [u0, u1, u2] 2 hp hbar2 hlt2, hset3]
  have hhdvl : hdV vl = ![u0, u1, u2] i := by rw [hvl_eq]; rfl
  have hrog := ROGERS_EXPLICIT V vl hs hp hbvl
  have hx1rog : x1 ∈ rogers V vl := by
    rw [hrog]
    refine convexHull_mono (fun z hz => ?_) hx1mem
    rcases hz with rfl | rfl | rfl <;> simp [hhdvl, hω1vl, hω2vl]
  have hmrog : mxi V L ∈ rogers V vl := by
    obtain ⟨s, hseg, -, hms⟩ := MXI_EXPLICIT V L u0 u1 u2 u3 hs hp hb rfl h1 h2
    rw [hrog]
    have hseg' : mxi V L ∈ segment ℝ (omegaListN V vl 2) (omegaListN V vl 3) := by
      rwa [← hms, hω2, hω3]
    exact segment_subset_convexHull (by simp) (by simp) hseg'
  have hxrog : x ∈ rogers V vl := by
    rw [hxdec, rogers]
    exact (convex_convexHull ℝ _) hx1rog hmrog ht1 ht2 hsum
  exact Set.mem_sUnion.mpr ⟨rogers V vl, Set.mem_image_of_mem _ ⟨hperm, hfix⟩, hxrog⟩

private theorem p14_k4_branch {V : Set V3} {u0 u1 u2 u3 x : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hhl : hl [u0, u1, u2, u3] < Real.sqrt 2)
    (hx : x ∈ mcell4 V [u0, u1, u2, u3]) :
    x ∈ ⋃₀ ((fun p : Equiv.Perm ℕ => rogers V (leftActionList p [u0, u1, u2, u3])) ''
      {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 3) ∧ ∀ n : ℕ, 4 ≤ n → p n = n}) := by
  set L := [u0, u1, u2, u3]
  set v : Fin 4 → V3 := ![u0, u1, u2, u3]
  rw [mcell4, ite_eq_left hhl] at hx
  have hinj4 : Function.Injective v := p14_barV3_inj hp hb
  have hset4 : (L.toFinset : Set V3) = Set.range v := by
    rw [show (L.toFinset : Set V3) = ({u0, u1, u2, u3} : Set V3) by simp [L], p14_range_four]
  have hx' : x ∈ convexHull ℝ (Set.range v) := hset4 ▸ hx
  let cc4 : V3 := circumcenter (Set.range v)
  have hcc4mem : cc4 ∈ convexHull ℝ (Set.range v) := by
    have := XNHPWAB2 V L 3 hp hb hhl
    rwa [XNHPWAB1 V L 3 hp hb hhl, hset4] at this
  have hgd : ∀ t : Fin 4, [u0, u1, u2, u3].getD (t : ℕ) default = v t := fun t => by fin_cases t <;> simp [v]
  have mkPermList : ∀ (a b c d : Fin 4) (hbij : Function.Bijective ![a, b, c, d]),
      ∃ p : Equiv.Perm ℕ, permutes p (Set.Icc 0 3) ∧ (∀ n, 4 ≤ n → p n = n) ∧
        leftActionList p L = [v a, v b, v c, v d] := fun a b c d hbij => by
    let σ : Equiv.Perm (Fin 4) := (Equiv.ofBijective ![a, b, c, d] hbij).symm
    let p := p14_natPerm σ
    have hp0 : p.symm 0 = (a : ℕ) := by simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 0
    have hp1 : p.symm 1 = (b : ℕ) := by simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 1
    have hp2 : p.symm 2 = (c : ℕ) := by simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 2
    have hp3 : p.symm 3 = (d : ℕ) := by simpa [p, σ, Equiv.ofBijective_apply] using p14_natPerm_symm_lt σ 3
    refine ⟨p, fun m => by simpa [Set.Icc, Nat.lt_succ_iff] using p14_natPerm_permutes σ m,
      fun _ hn => p14_natPerm_ge σ hn, ?_⟩
    rw [p14_leftActionList_four_explicit, hp0, hp1, hp2, hp3]; simp only [hgd]
  let cf : Fin 4 → V3 := fun l => circumcenter (Set.range fun s : Fin 3 => v (l.succAbove s))
  have hcf : ∀ l : Fin 4, cf l ∈ convexHull ℝ (v '' {i | i ≠ l}) := fun l => by
    have hτ : Function.Bijective ![l.succAbove 0, l.succAbove 1, l.succAbove 2, l] := by
      fin_cases l <;> decide
    obtain ⟨pl, hperm_l, -, hvl_eq⟩ := mkPermList _ _ _ _ hτ
    have hbvl : barV V 3 (leftActionList pl L) := YIFVQDV_1 V L 3 pl hp hb hhl hperm_l
    have htr2 : truncateSimplex 2 (leftActionList pl L) =
        [v (l.succAbove 0), v (l.succAbove 1), v (l.succAbove 2)] := by
      rw [hvl_eq]; exact (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2
    have hsetvl : ((leftActionList pl L).toFinset : Set V3) = (L.toFinset : Set V3) := by
      rw [hvl_eq, show ([v (l.succAbove 0), v (l.succAbove 1), v (l.succAbove 2), v l].toFinset : Set V3) =
        {v (l.succAbove 0), v (l.succAbove 1), v (l.succAbove 2), v l} by simp,
        p14_four_set (v := v) hτ, ← hset4]
    have hhl2 : hl (truncateSimplex 2 (leftActionList pl L)) < Real.sqrt 2 := by
      have hle := HL_DECREASE V (leftActionList pl L) 3 2 hp hbvl (by omega)
      rw [show hl (leftActionList pl L) = hl L by rw [hl, hl, hsetvl]] at hle
      exact lt_of_le_of_lt hle hhl
    have hbar2 := TRUNCATE_SIMPLEX_BARV V 2 3 _ hbvl (by omega)
    have homega := XNHPWAB2 V _ 2 hp hbar2 hhl2
    rw [XNHPWAB1 V _ 2 hp hbar2 hhl2, htr2] at homega
    have hfs : ([v (l.succAbove 0), v (l.succAbove 1), v (l.succAbove 2)].toFinset : Set V3) =
        Set.range (fun s : Fin 3 => v (l.succAbove s)) := by
      ext z
      refine ⟨fun hz => ?_, fun ⟨s, hs⟩ => by subst hs; fin_cases s <;> simp⟩
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have hfr : v '' {t | t ≠ l} = Set.range (fun s : Fin 3 => v (l.succAbove s)) := by
      change _ = Set.range (v ∘ l.succAbove); rw [Set.range_comp, Fin.range_succAbove]; rfl
    rw [hfs] at homega; rw [hfr]; exact homega
  obtain ⟨i, j, l, hij, hil, hjl, hxmem⟩ := p14_affine_tetra_cover cf hinj4 hx' hcc4mem hcf
  obtain ⟨k, hki, hkj, hkl, hbij⟩ := p14_fin4_complete hij hil hjl
  obtain ⟨p, hperm, hfix, hvl_eq⟩ := mkPermList i j k l hbij
  set vl := leftActionList p L
  have hbvl : barV V 3 vl := YIFVQDV_1 V L 3 p hp hb hhl hperm
  have hltvl : hl vl < Real.sqrt 2 := by
    have hsetvl : (vl.toFinset : Set V3) = (L.toFinset : Set V3) := by
      rw [hvl_eq, show ([v i, v j, v k, v l].toFinset : Set V3) = {v i, v j, v k, v l} by simp,
        p14_four_set (v := v) hbij, ← hset4]
    rwa [hl, hsetvl]
  have hω1vl : omegaListN V vl 1 = midpoint ℝ (v i) (v j) := by
    rw [OMEGA_LIST_1_EXPLICIT (v i) (v j) (v k) (v l) V vl hs hp hbvl hltvl hvl_eq, CIRCUMCENTER_2]
  have hω2vl : omegaListN V vl 2 = cf l := by
    rw [OMEGA_LIST_2_EXPLICIT (v i) (v j) (v k) (v l) V vl hs hp hbvl hltvl hvl_eq]
    exact congrArg circumcenter (p14_face_set3 hij hki.symm hil hkj.symm hjl hkl)
  have hω3vl : omegaListN V vl 3 = cc4 := by
    rw [OMEGA_LIST_3_EXPLICIT (v i) (v j) (v k) (v l) V vl hs hp hbvl hltvl hvl_eq]
    exact congrArg circumcenter (p14_four_set (v := v) hbij)
  have hxrog : x ∈ rogers V vl := by
    rw [ROGERS_EXPLICIT V vl hs hp hbvl, show hdV vl = v i by rw [hvl_eq]; rfl, hω1vl, hω2vl, hω3vl]
    exact hxmem
  exact Set.mem_sUnion.mpr ⟨rogers V vl, Set.mem_image_of_mem _ ⟨hperm, hfix⟩, hxrog⟩

/-- HOL `QZKSYKG2` (QZKSYKG.hl:255-262): `mcell k V ul` is covered by the union
of the Rogers simplices of all left-action permutations of `ul` of `0..k-1`. -/
theorem QZKSYKG2 {V : Set V3} {ul : List V3} {k : ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hk : k ∈ ({0, 1, 2, 3, 4} : Set ℕ)) :
    mcell k V ul ⊆
      ⋃₀ ((fun p => rogers V (leftActionList p ul)) ''
        {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (k - 1)) ∧
          ∀ n : ℕ, k ≤ n → p n = n}) := by
  intro x hx
  have idMem : ∀ m : ℕ, x ∈ rogers V ul →
      x ∈ ⋃₀ ((fun p => rogers V (leftActionList p ul)) ''
        {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (m - 1)) ∧ ∀ n : ℕ, m ≤ n → p n = n}) :=
    fun m hxr => Set.mem_sUnion.mpr ⟨rogers V (leftActionList (Equiv.refl ℕ) ul),
      Set.mem_image_of_mem _ ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩, by rwa [p14_leftActionList_refl]⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [(MCELL_EXPLICIT 0 V ul).1, mcell0] at hx
    exact idMem 0 hx.1
  · rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1] at hx
    split at hx
    · exact idMem 1 hx.1.1
    · exact absurd hx (Set.notMem_empty x)
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rw [(MCELL_EXPLICIT 2 V _).2.2.1] at hx
    have hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
      by_contra hc; rw [mcell2, ite_eq_right hc] at hx; exact hx
    rcases mcell2_subset_rogers_pair hsat hpack hbar hcond rfl rfl rfl rfl hx with hleft | hright
    · exact idMem 2 hleft
    · refine Set.mem_sUnion.mpr ⟨rogers V (leftActionList (Equiv.swap 0 1) [u0, u1, u2, u3]),
        Set.mem_image_of_mem _ ⟨fun m => by
          rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm
          · simp [Equiv.swap_apply_left]
          · simp [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)],
          fun n hn => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)⟩, ?_⟩
      rwa [p14_leftActionList_swap01 u0 u1 u2 u3 (Equiv.swap 0 1) (by simp) (by simp)
        (fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))]
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rw [(MCELL_EXPLICIT 3 V _).2.2.2.1] at hx
    have hcond : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
      by_contra hc; rw [mcell3, ite_eq_right hc] at hx; exact hx
    exact p14_k3_branch hsat hpack hbar hcond.1 hcond.2 hx
  · obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
    rw [(MCELL_EXPLICIT 4 V _).2.2.2.2 le_rfl] at hx
    have hhl : hl [u0, u1, u2, u3] < Real.sqrt 2 := by
      by_contra hc; rw [mcell4, ite_eq_right hc] at hx; exact hx
    exact p14_k4_branch hsat hpack hbar hhl hx

end Kepler.Text
