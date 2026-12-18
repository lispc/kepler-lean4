module

public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Fan.Fan
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-!
# Ball-Annulus Compactness and Dihedral Fan Hypermaps (`dih2k.hl`)

Port of Flyspeck `local/dih2k.hl` (module `Dih2k_hypermap`, Local Fan chapter):
* Finite-product matrix/vector flattening (`FinMat`, `FinVec`, `finProdEquiv`,
  `matvec`, `vecmat`, `vecmats`) and Euclidean row norm/dot products.
* `ballAnnulus` compactness, boundedness, and non-parallelism bounds.
* Continuity and limit lemmas for dihedral/azimuthal maps.
* Hypermap-of-fan (`hyp_p4`, `dih2k_p4`, `localFan_p4`) dart and edge-set lemmas.
-/

namespace Kepler.Text

open Kepler.Geom Set Classical
open Kepler.Text.Fan
open scoped Matrix

/-! ## Finite-product encoding: tybij and index arithmetic -/

/-- HOL `real^N^M`: an `m × n` real matrix; row `i` is `v i : Fin n → ℝ`. -/
abbrev FinMat (m n : ℕ) : Type := Fin m → Fin n → ℝ

/-- HOL `(M,N)finite_product`: the flattening of `FinMat m n`. -/
abbrev FinVec (m n : ℕ) : Type := Fin (m * n) → ℝ

theorem divMod_lt_mul {m n i : ℕ} (hi : i < m * n) : i / n < m ∧ i % n < n := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  exact ⟨(Nat.div_lt_iff_lt_mul hn).2 hi, Nat.mod_lt i hn⟩

theorem mul_add_lt_mul {m n j k : ℕ} (hn : 0 < n) (hj : j < m) (hk : k < n) :
    j * n + k < m * n := by
  have _ := hn
  have h1 : (j + 1) * n ≤ m * n := Nat.mul_le_mul_right n hj
  nlinarith

/-- `finite_product_tybij`: `Fin m × Fin n ≃ Fin (m * n)`. -/
def finProdEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.1 * n + p.2, mul_add_lt_mul (Nat.pos_of_ne_zero fun h => by have := p.2.isLt; omega) p.1.isLt p.2.isLt⟩
  invFun i := ⟨⟨i / n, (divMod_lt_mul i.isLt).1⟩, ⟨i % n, (divMod_lt_mul i.isLt).2⟩⟩
  left_inv p := by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by have := p.2.isLt; omega
    refine Prod.ext (Fin.val_injective ?_) (Fin.val_injective ?_)
    · show (p.1 * n + p.2) / n = p.1
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · show (p.1 * n + p.2) % n = p.2
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv i := Fin.val_injective (by
    show (i / n) * n + i % n = (i : ℕ); rw [Nat.mul_comm]; exact Nat.div_add_mod i n)

/-- Bridge sum: a sum over `Fin (m * n)` splits into an `m × n` double sum. -/
theorem sum_finProdEquiv {m n : ℕ} (g : Fin (m * n) → ℝ) :
    ∑ i, g i = ∑ j, ∑ k, g (finProdEquiv m n ⟨j, k⟩) :=
  (Fintype.sum_equiv (finProdEquiv m n) _ _ fun _ => rfl).symm.trans (Fintype.sum_prod_type _)

/-! ## matvec / vecmat / vecmats (dih2k.hl:107-121) -/

/-- HOL `matvec` (dih2k.hl:107), 0-based analogue. -/
def matvec_p4 {m n : ℕ} (v : FinMat m n) : FinVec m n :=
  fun i => v ⟨i / n, (divMod_lt_mul i.isLt).1⟩ ⟨i % n, (divMod_lt_mul i.isLt).2⟩

/-- HOL `vecmat` (dih2k.hl:113), 0-based analogue. -/
def vecmat_p4 {m n : ℕ} (j : Fin m) (f : FinVec m n) : Fin n → ℝ :=
  fun k => f (finProdEquiv m n ⟨j, k⟩)

/-- HOL `vecmats` (dih2k.hl:117), 0-based analogue. -/
def vecmats_p4 {m n : ℕ} (f : FinVec m n) : FinMat m n :=
  fun j k => f (finProdEquiv m n ⟨j, k⟩)

/-- The index of `(j, k)` in the flattening (HOL `j * dimindex(:N) + i'`). -/
theorem finProdEquiv_val {m n : ℕ} (j : Fin m) (k : Fin n) :
    (finProdEquiv m n ⟨j, k⟩ : ℕ) = j * n + k := rfl

/-- HOL `INDEX_VECMAT` (dih2k.hl:148): the flattened index is in range. -/
theorem INDEX_VECMAT {m n : ℕ} (j : Fin m) (k : Fin n) : j * n + k < m * n :=
  (finProdEquiv m n ⟨j, k⟩).isLt

theorem div_mod_row {m n : ℕ} (hn : 0 < n) (j k : ℕ) (hj : j < m) (hk : k < n) :
    (j * n + k) / n = j ∧ (j * n + k) % n = k := by
  have _ := hj
  exact ⟨by rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hk, Nat.add_zero],
    by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]⟩

/-- HOL `VECMAT_ROW` (dih2k.hl:160): rows of the flattening. -/
theorem VECMAT_ROW {m n : ℕ} (v : FinMat m n) (j : Fin m) :
    vecmat_p4 j (matvec_p4 v) = v j := funext fun k => by
  have h := (finProdEquiv m n).left_inv (j, k)
  exact congrArg (fun p : Fin m × Fin n => v p.1 p.2) h

/-- HOL `VECMATS_MATVEC_ID` (dih2k.hl:187). -/
theorem VECMATS_MATVEC_ID {m n : ℕ} (v : FinMat m n) : vecmats_p4 (matvec_p4 v) = v :=
  funext fun j => VECMAT_ROW v j

/-- HOL `MATVEC_VECMATS_ID` (dih2k.hl:204). -/
theorem MATVEC_VECMATS_ID {m n : ℕ} (f : FinVec m n) : matvec_p4 (vecmats_p4 f) = f :=
  funext fun i => congrArg f ((finProdEquiv m n).right_inv i)

/-- HOL `LINEAR_VECMAT` (dih2k.hl:253). -/
theorem LINEAR_VECMAT {m n : ℕ} (j : Fin m) (x y : FinVec m n) (c : ℝ) :
    vecmat_p4 j (x + y) = vecmat_p4 j x + vecmat_p4 j y ∧
      vecmat_p4 j (c • x) = c • vecmat_p4 j x :=
  ⟨funext fun _ => rfl, funext fun _ => rfl⟩

/-- HOL `VECMAT_VEC` (dih2k.hl:258). -/
theorem VECMAT_VEC {m n : ℕ} (j : Fin m) (c : ℝ) :
    vecmat_p4 j (fun _ : Fin (m * n) => c) = (fun _ : Fin n => c) := funext fun _ => rfl

/-- HOL `VECMAT_ADD` (dih2k.hl:265). -/
theorem VECMAT_ADD {m n : ℕ} (j : Fin m) (x y : FinVec m n) :
    vecmat_p4 j (x + y) = vecmat_p4 j x + vecmat_p4 j y := funext fun _ => rfl

/-- HOL `VECMAT_CMUL` (dih2k.hl:270). -/
theorem VECMAT_CMUL {m n : ℕ} (j : Fin m) (c : ℝ) (x : FinVec m n) :
    vecmat_p4 j (c • x) = c • vecmat_p4 j x := funext fun _ => rfl

/-- HOL `VECMAT_NEG` (dih2k.hl:274). -/
theorem VECMAT_NEG {m n : ℕ} (j : Fin m) (x : FinVec m n) :
    -(vecmat_p4 j x) = vecmat_p4 j (-x) := funext fun _ => rfl

/-- HOL `VECMAT_SUB` (dih2k.hl:279). -/
theorem VECMAT_SUB {m n : ℕ} (j : Fin m) (x y : FinVec m n) :
    vecmat_p4 j (x - y) = vecmat_p4 j x - vecmat_p4 j y := funext fun _ => rfl

/-- HOL `MATVEC_SUB` (dih2k.hl:284). -/
theorem MATVEC_SUB {m n : ℕ} (x y : FinMat m n) :
    matvec_p4 x - matvec_p4 y = matvec_p4 (x - y) := funext fun _ => rfl

/-! ## Euclidean norm/dot on function rows and the flattening -/

/-- HOL `norm` on `real^k` (Euclidean; Mathlib's Pi norm is the sup norm). -/
noncomputable def nrm_p4 {k : ℕ} (x : Fin k → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- HOL `dot` on `real^k`. -/
noncomputable def dotp_p4 {k : ℕ} (x y : Fin k → ℝ) : ℝ := ∑ i, x i * y i

theorem sqrt_add_le_sqrt_add_p4 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

theorem sqrt_sum_le_sum_sqrt_p4 {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Finset ι) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_add_le_sqrt_add_p4 _ _ (hf a) (Finset.sum_nonneg fun i _ => hf i)).trans
      (add_le_add_right ih _)

theorem dist_coord_le {n : ℕ} (a b : Fin n → ℝ) (k : Fin n) :
    dist (a k) (b k) ≤ dist a b :=
  (dist_pi_le_iff dist_nonneg).1 le_rfl k

/-- HOL `NORM_VECMAT` (dih2k.hl:342): row norm ≤ whole norm. -/
theorem NORM_VECMAT {m n : ℕ} (x : FinVec m n) (j : Fin m) :
    nrm_p4 (vecmat_p4 j x) ≤ nrm_p4 x :=
  Real.sqrt_le_sqrt <| (Finset.single_le_sum (f := fun j' : Fin m => ∑ k, x (finProdEquiv m n ⟨j', k⟩) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (sum_finProdEquiv (fun i => x i ^ 2)).symm.le

/-- HOL `DIST_VECMAT` (dih2k.hl:374): row distance ≤ whole distance. -/
theorem DIST_VECMAT {m n : ℕ} (x y : FinVec m n) (j : Fin m) :
    dist (vecmat_p4 j x) (vecmat_p4 j y) ≤ dist x y :=
  (dist_pi_le_iff dist_nonneg).2 fun k => dist_coord_le x y (finProdEquiv m n ⟨j, k⟩)

/-- HOL `DOT_VECMAT` (dih2k.hl:379): dot splits over rows. -/
theorem DOT_VECMAT {m n : ℕ} (x y : FinVec m n) :
    (∑ j, dotp_p4 (vecmat_p4 j x) (vecmat_p4 j y)) = dotp_p4 x y :=
  (sum_finProdEquiv (fun i => x i * y i)).symm

/-- HOL `NORM_VECMAT_SUM` (dih2k.hl:409): norm ≤ sum of row norms. -/
theorem NORM_VECMAT_SUM {m n : ℕ} (x : FinVec m n) :
    nrm_p4 x ≤ ∑ j, nrm_p4 (vecmat_p4 j x) :=
  (Real.sqrt_le_sqrt (sum_finProdEquiv (fun i => x i ^ 2)).le).trans
    (sqrt_sum_le_sum_sqrt_p4 _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) Finset.univ)

/-- HOL `BOUNDED_MATVEC` (dih2k.hl:503). -/
theorem BOUNDED_MATVEC {m n : ℕ} (s : Fin m → Set (Fin n → ℝ))
    (hs : ∀ j, Bornology.IsBounded (s j)) :
    Bornology.IsBounded {x : FinVec m n | ∀ j : Fin m, vecmats_p4 x j ∈ s j} := by
  choose C hC using fun j => Metric.isBounded_iff.1 (hs j)
  have hpos : 0 ≤ (∑ j, |C j|) + 1 := by
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (C j))]
  refine Metric.isBounded_iff.2 ⟨(∑ j, |C j|) + 1, fun x hx y hy => (dist_pi_le_iff hpos).2 fun k => ?_⟩
  let p := (finProdEquiv m n).symm k
  have hk : k = finProdEquiv m n p := ((finProdEquiv m n).apply_symm_apply k).symm
  rw [hk]
  exact (dist_coord_le (vecmats_p4 x p.1) (vecmats_p4 y p.1) p.2).trans <|
    (hC p.1 (hx p.1) (hy p.1)).trans <| (le_abs_self _).trans <|
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p.1)).trans
        (by linarith)

/-- HOL `CLOSED_MATVEC` (dih2k.hl:536). -/
theorem CLOSED_MATVEC {m n : ℕ} (s : Fin m → Set (Fin n → ℝ))
    (hs : ∀ j, IsClosed (s j)) :
    IsClosed {x : FinVec m n | ∀ j : Fin m, vecmats_p4 x j ∈ s j} := by
  rw [show {x : FinVec m n | ∀ j : Fin m, vecmats_p4 x j ∈ s j} =
      ⋂ j, (fun x : FinVec m n => vecmats_p4 x j) ⁻¹' s j by ext; simp]
  exact isClosed_iInter fun j => (hs j).preimage (continuous_pi fun _ => continuous_apply _)

/-- HOL `COMPACT_MATVEC` (dih2k.hl:583). -/
theorem COMPACT_MATVEC {m n : ℕ} (s : Fin m → Set (Fin n → ℝ))
    (hs : ∀ j, IsCompact (s j)) :
    IsCompact {x : FinVec m n | ∀ j : Fin m, vecmats_p4 x j ∈ s j} :=
  Metric.isCompact_of_isClosed_isBounded
    (CLOSED_MATVEC s fun j => (hs j).isClosed) (BOUNDED_MATVEC s fun j => (hs j).isBounded)

/-! ## ball_annulus facts (dih2k.hl:590-608, 635-757) -/

/-- HOL `cstab` (dih2k.hl:42). -/
def cstab_p4 : ℝ := 3.01

/-- HOL `SUC_NOT` (dih2k.hl:610). -/
theorem SUC_NOT {k i : ℕ} (hk : 1 < k) :
    1 ≤ i % k + 1 ∧ i % k + 1 ≤ k ∧ i ≠ i % k + 1 := by
  have h1 : i % k < k := Nat.mod_lt i (by omega)
  refine ⟨by omega, by omega, fun he => ?_⟩
  rcases Nat.lt_or_ge (i % k + 1) k with hlt | hge
  · rw [Nat.mod_eq_of_lt (by omega)] at he; omega
  · have : i = k := by omega
    rw [this, Nat.mod_self] at he; omega

/-- HOL `CLOSED_BALL_ANNULUS` (dih2k.hl:590). -/
theorem CLOSED_BALL_ANNULUS : IsClosed ballAnnulus :=
  IsClosed.sdiff Metric.isClosed_closedBall Metric.isOpen_ball

/-- HOL `BOUNDED_BALL_ANNULUS` (dih2k.hl:595). -/
theorem BOUNDED_BALL_ANNULUS : Bornology.IsBounded ballAnnulus :=
  Metric.isBounded_closedBall.subset Set.sdiff_subset

/-- HOL `COMPACT_BALL_ANNULUS` (dih2k.hl:602). -/
theorem COMPACT_BALL_ANNULUS : IsCompact ballAnnulus :=
  Metric.isCompact_of_isClosed_isBounded CLOSED_BALL_ANNULUS BOUNDED_BALL_ANNULUS

theorem ballAnnulus_norm_bounds {v : V3} (hv : v ∈ ballAnnulus) :
    2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 :=
  ⟨by simpa [dist_zero_right] using hv.2, by simpa [dist_zero_right] using Metric.mem_closedBall.1 hv.1⟩

private theorem collinear_nonneg_ballAnnulus {v w : V3} (hvm : v ∈ ballAnnulus)
    (hwm : w ∈ ballAnnulus) (h2 : 2 ≤ ‖v - w‖) {c : ℝ} (hc0 : 0 ≤ c) (hcw : w = c • v) :
    False := by
  obtain ⟨hv2, hvu⟩ := ballAnnulus_norm_bounds hvm
  obtain ⟨hw2, hwu⟩ := ballAnnulus_norm_bounds hwm
  have h0126 : h0 = 1.26 := rfl
  have e3 : ‖w‖ = c * ‖v‖ := by rw [hcw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
  have e4 : ‖v - w‖ = |‖v‖ - ‖w‖| := by
    calc ‖v - w‖ = ‖(1 - c) • v‖ := by rw [hcw, sub_smul, one_smul]
      _ = |1 - c| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = |1 - c| * |‖v‖| := by rw [abs_of_nonneg (norm_nonneg v)]
      _ = |(1 - c) * ‖v‖| := (abs_mul _ _).symm
      _ = |‖v‖ - ‖w‖| := by rw [sub_mul, one_mul, e3]
  have hb : |‖v‖ - ‖w‖| ≤ 2 * h0 - 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h02 : h0 < 2 := by norm_num [h0126]
  rw [e4] at h2; linarith

private theorem nonparallel_ball_annulus_aux {cstab : ℝ} (hc4 : cstab < 4)
    {v w : V3} (hv : v ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
    (h2 : 2 ≤ ‖v - w‖) (hup : ‖v - w‖ ≤ cstab) : ¬ Collinear3 (0 : V3) v w := by
  obtain ⟨hv2, -⟩ := ballAnnulus_norm_bounds hv
  obtain ⟨hw2, -⟩ := ballAnnulus_norm_bounds hw
  intro hcol
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (fun h => by rw [h] at hv2; norm_num at hv2)).1 hcol
  have hwv : w = c • v := by simpa using hc
  by_cases hc0 : 0 ≤ c
  · exact collinear_nonneg_ballAnnulus hv hw h2 hc0 hwv
  · have e1 : ‖v - w‖ = ‖v‖ + ‖w‖ := by
      rw [hwv, show v - c • v = (1 - c) • v by module, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith), abs_of_neg (not_le.1 hc0)]
      ring
    linarith

/-- HOL `NONPARALLEL_BALL_ANNULUS` (dih2k.hl:635). -/
theorem NONPARALLEL_BALL_ANNULUS {v w : V3} (hv : v ∈ ballAnnulus)
    (hw : w ∈ ballAnnulus) (h2 : 2 ≤ ‖v - w‖) (hup : ‖v - w‖ ≤ cstab_p4) :
    ¬ Collinear3 (0 : V3) v w :=
  nonparallel_ball_annulus_aux (by norm_num [cstab_p4]) hv hw h2 hup

/-- HOL `NONPARALLEL_BALL_ANNULUS362` (dih2k.hl:697). -/
theorem NONPARALLEL_BALL_ANNULUS362 {v w : V3} (hv : v ∈ ballAnnulus)
    (hw : w ∈ ballAnnulus) (h2 : 2 ≤ ‖v - w‖) (hup : ‖v - w‖ ≤ 3.62) :
    ¬ Collinear3 (0 : V3) v w :=
  nonparallel_ball_annulus_aux (by norm_num) hv hw h2 hup

private theorem affGe_zero_smul {v z : V3} (hz : z ∈ affGe {0} {v}) :
    ∃ t : ℝ, 0 ≤ t ∧ z = t • v := by
  obtain ⟨f, hfin, heq, hfv, -⟩ := hz
  refine ⟨f v, hfv v rfl, ?_⟩
  rw [heq]
  by_cases hv0 : v = 0
  · subst hv0; rw [show hfin.toFinset = {0} by ext; simp]; simp
  · rw [show hfin.toFinset = {v, 0} by ext; simp,
      Finset.sum_insert (by simpa using hv0), Finset.sum_singleton]; simp

/-- HOL `VEC0_BALL_ANNULUS` (dih2k.hl:758). -/
theorem VEC0_BALL_ANNULUS {v w z : V3} (h2 : 2 ≤ ‖v - w‖) (hvm : v ∈ ballAnnulus)
    (hwm : w ∈ ballAnnulus) (hzv : z ∈ affGe {0} {v}) (hzw : z ∈ affGe {0} {w}) :
    z = 0 := by
  obtain ⟨t, ht0, htz⟩ := affGe_zero_smul hzv
  obtain ⟨s, hs0, hsw⟩ := affGe_zero_smul hzw
  by_cases ht : t = 0; · simp [htz, ht]
  by_cases hs : s = 0; · simp [hsw, hs]
  exfalso
  refine collinear_nonneg_ballAnnulus hvm hwm h2 (div_nonneg ht0 hs0) ?_
  calc w = s⁻¹ • (s • w) := (inv_smul_smul₀ hs w).symm
    _ = s⁻¹ • (t • v) := by rw [← hsw, htz]
    _ = (t / s) • v := by rw [smul_smul, inv_mul_eq_div]

/-- HOL `angle a b c = acs((a-b)·(c-b)/(|a-b||c-b|))`. -/
noncomputable def angle_p4 (a b c : V3) : ℝ :=
  Real.arccos ((inner ℝ (a - b) (c - b)) / (‖a - b‖ * ‖c - b‖))

/-- HOL `BALL_ANNULUS_3PONITS_ANGLE` (dih2k.hl:814). -/
theorem BALL_ANNULUS_3PONITS_ANGLE {v w : V3} (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hvw : v ≠ w) (h2 : 2 ≤ ‖v - w‖) (hvm : v ∈ ballAnnulus) (hwm : w ∈ ballAnnulus) :
    0 < Real.cos (angle_p4 v w 0) := by
  have _ := hv0; have _ := hw0; have _ := hvw
  obtain ⟨hv2, hvu⟩ := ballAnnulus_norm_bounds hvm
  obtain ⟨hw2, -⟩ := ballAnnulus_norm_bounds hwm
  have hden : 0 < ‖v - w‖ * ‖(0 : V3) - w‖ := by simp only [zero_sub, norm_neg]; positivity
  have hab := abs_le.1 (abs_real_inner_le_norm (v - w) ((0 : V3) - w))
  rw [angle_p4, Real.cos_arccos ((le_div_iff₀ hden).2 (by linarith)) ((div_le_one hden).2 hab.2)]
  have hexpand : inner ℝ (v - w) ((0 : V3) - w) = ‖w‖ ^ 2 - inner ℝ v w := by
    rw [zero_sub, inner_sub_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq]; ring
  have hsq : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * inner ℝ v w + ‖w‖ ^ 2 := norm_sub_sq_real v w
  have h0sq : h0 ^ 2 < 2 := by norm_num [h0]
  rw [hexpand]; exact div_pos (by nlinarith) hden

/-! ## Continuity and limits (dih2k.hl:1297-1578) -/

/-- HOL `CONTINUOUS_ON_LIFT_PRODUCT` (dih2k.hl:1297). -/
theorem CONTINUOUS_ON_LIFT_PRODUCT {m n : ℕ} {s : Set (Fin m → ℝ)}
    (c : Fin n → (Fin m → ℝ) → ℝ) (hc : ∀ j, ContinuousOn (c j) s) :
    ContinuousOn (fun x j => c j x) s :=
  continuousOn_pi.2 hc

/-- HOL `CONTINUOUS_ON_DET` (dih2k.hl:1323). -/
theorem CONTINUOUS_ON_DET {m : ℕ} (s : Set (FinVec m m)) :
    ContinuousOn (fun y => Matrix.det (Matrix.of (vecmats_p4 y))) s :=
  Continuous.continuousOn (Continuous.matrix_det
    (continuous_pi fun j => continuous_pi fun k => continuous_apply (finProdEquiv m m ⟨j, k⟩)))

/-- HOL `ROW_SUB` (dih2k.hl:1370). -/
theorem ROW_SUB {m n : ℕ} (x y : FinVec m n) (j : Fin m) :
    vecmats_p4 (x - y) j = vecmats_p4 x j - vecmats_p4 y j := funext fun _ => rfl

/-- HOL `LIM_MATVEC` (dih2k.hl:1374). -/
theorem LIM_MATVEC {m n : ℕ} (x : ℕ → FinMat m n) (l : FinMat m n)
    (h : ∀ j : Fin m, Filter.Tendsto (fun k => x k j) Filter.atTop (nhds (l j))) :
    Filter.Tendsto (fun k => matvec_p4 (x k)) Filter.atTop (nhds (matvec_p4 l)) :=
  tendsto_pi_nhds.2 fun kk => tendsto_pi_nhds.1 (h ⟨kk / n, (divMod_lt_mul kk.isLt).1⟩) _

/-- HOL `LIM_VECMAT` (dih2k.hl:1443). -/
theorem LIM_VECMAT {m n : ℕ} (x : ℕ → FinMat m n) (l : FinMat m n)
    (h : Filter.Tendsto (fun k => matvec_p4 (x k)) Filter.atTop (nhds (matvec_p4 l))) :
    ∀ j : Fin m, Filter.Tendsto (fun k => x k j) Filter.atTop (nhds (l j)) := fun j =>
  tendsto_pi_nhds.2 fun k => by
    have hinst := tendsto_pi_nhds.1 h (finProdEquiv m n ⟨j, k⟩)
    have hxe : (fun a => matvec_p4 (x a) (finProdEquiv m n ⟨j, k⟩)) = fun a => x a j k :=
      funext fun a => congrFun (VECMAT_ROW (x a) j) k
    have hle : matvec_p4 l (finProdEquiv m n ⟨j, k⟩) = l j k := congrFun (VECMAT_ROW l j) k
    rwa [hxe, hle] at hinst

theorem continuous_ofLpV3 : Continuous (fun v : V3 => (WithLp.ofLp v : Fin 3 → ℝ)) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).continuous

theorem continuous_toLpV3 : Continuous (fun w : Fin 3 → ℝ => (WithLp.toLp 2 w : V3)) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous

theorem continuous_dotP {X : Type*} [TopologicalSpace X] {u v : X → (Fin 3 → ℝ)}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => (u x) ⬝ᵥ (v x)) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hv)

theorem continuous_crossP {X : Type*} [TopologicalSpace X] {u v : X → (Fin 3 → ℝ)}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => (u x) ⨯₃ (v x)) :=
  continuous_pi fun i => by
    simp only [cross_apply]; fin_cases i <;>
      exact (((continuous_apply _).comp hu).mul ((continuous_apply _).comp hv)).sub
        (((continuous_apply _).comp hu).mul ((continuous_apply _).comp hv))

/-- HOL `CROSS_DOT_SEQUENTIALLY` (dih2k.hl:1467). -/
theorem CROSS_DOT_SEQUENTIALLY {f g h : ℕ → V3} {a b c : V3}
    (hf : Filter.Tendsto f Filter.atTop (nhds a))
    (hg : Filter.Tendsto g Filter.atTop (nhds b))
    (hh : Filter.Tendsto h Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n => ((WithLp.ofLp (f n) : Fin 3 → ℝ) ⨯₃
      (WithLp.ofLp (g n) : Fin 3 → ℝ)) ⬝ᵥ (WithLp.ofLp (h n) : Fin 3 → ℝ)) Filter.atTop
      (nhds (((WithLp.ofLp (a) : Fin 3 → ℝ) ⨯₃ (WithLp.ofLp (b) : Fin 3 → ℝ)) ⬝ᵥ
        (WithLp.ofLp (c) : Fin 3 → ℝ))) := by
  have hf' : Filter.Tendsto (fun n => (WithLp.ofLp (f n) : Fin 3 → ℝ)) Filter.atTop
      (nhds (WithLp.ofLp a : Fin 3 → ℝ)) := (continuous_ofLpV3.tendsto a).comp hf
  have hg' : Filter.Tendsto (fun n => (WithLp.ofLp (g n) : Fin 3 → ℝ)) Filter.atTop
      (nhds (WithLp.ofLp b : Fin 3 → ℝ)) := (continuous_ofLpV3.tendsto b).comp hg
  have hh' : Filter.Tendsto (fun n => (WithLp.ofLp (h n) : Fin 3 → ℝ)) Filter.atTop
      (nhds (WithLp.ofLp c : Fin 3 → ℝ)) := (continuous_ofLpV3.tendsto c).comp hh
  have hcr := ((continuous_crossP continuous_fst continuous_snd).tendsto
    (WithLp.ofLp a, WithLp.ofLp b)).comp (hf'.prodMk_nhds hg')
  exact ((continuous_dotP continuous_fst continuous_snd).tendsto
    ((WithLp.ofLp a : Fin 3 → ℝ) ⨯₃ (WithLp.ofLp b : Fin 3 → ℝ), WithLp.ofLp c)).comp
      (hcr.prodMk_nhds hh')

/-! ## finite_product cardinality (dih2k.hl:127-146) -/

/-- HOL `FINITE_PRODUCT_IMAGE`. -/
theorem FINITE_PRODUCT_IMAGE {m n : ℕ} :
    Set.univ = Set.range (matvec_p4 (m := m) (n := n)) :=
  Set.ext fun x => ⟨fun _ => ⟨vecmats_p4 x, MATVEC_VECMATS_ID x⟩, fun _ => trivial⟩

/-- HOL `DIMINDEX_HAS_SIZE_FINITE_PRODUCT` (dih2k.hl:134). -/
theorem DIMINDEX_HAS_SIZE_FINITE_PRODUCT {m n : ℕ} :
    Set.Finite (Set.univ : Set (Fin (m * n))) ∧
      Set.ncard (Set.univ : Set (Fin (m * n))) = m * n :=
  ⟨Set.toFinite _, by simp⟩

/-- HOL `DIMINDEX_FINITE_PRODUCT` (dih2k.hl:142). -/
theorem DIMINDEX_FINITE_PRODUCT {m n : ℕ} :
    Fintype.card (Fin (m * n)) = m * n := Fintype.card_fin _

/-! ## `_p4` copies of external flyspeck defs -/

def EE_p4 (v : V3) (S : Set (Set V3)) : Set V3 := {w | {v, w} ∈ S}

noncomputable def azimCycle_p4 (W : Set V3) (v0 u w : V3) : V3 :=
  if W ⊆ {w} then w
  else
    Classical.epsilon fun z : V3 => z ≠ w ∧ z ∈ W ∧ ∀ q ∈ W, q ≠ w →
      azim v0 u w z < azim v0 u w q ∨
        azim v0 u w z = azim v0 u w q ∧
          ‖projection (z - v0) (u - v0)‖ ≤ ‖projection (q - v0) (u - v0)‖

noncomputable def ivsAzimCycle_p4 (W : Set V3) (v0 v w : V3) : V3 :=
  if h : ∃ x, x ∈ W ∧ azimCycle_p4 W v0 v x = w then h.choose else w

def ordPairs_p4 (E : Set (Set V3)) : Set (V3 × V3) := {p | {p.1, p.2} ∈ E}

def selfPairs_p4 (E : Set (Set V3)) (V : Set V3) : Set (V3 × V3) :=
  {p | p.1 = p.2 ∧ p.1 ∈ V ∧ EE_p4 p.1 E = ∅}

def dartsOfHyp_p4 (E : Set (Set V3)) (V : Set V3) : Set (V3 × V3) :=
  ordPairs_p4 E ∪ selfPairs_p4 E V

set_option linter.unusedVariables false in
noncomputable def eeOfHyp_p4 (x : V3) (V : Set V3) (E : Set (Set V3)) (p : V3 × V3) : V3 × V3 :=
  if p ∈ dartsOfHyp_p4 E V then (p.2, p.1) else p

noncomputable def nnOfHyp_p4 (x : V3) (V : Set V3) (E : Set (Set V3)) (p : V3 × V3) : V3 × V3 :=
  if p ∈ dartsOfHyp_p4 E V then (p.1, azimCycle_p4 (EE_p4 p.1 E) x p.1 p.2) else p

noncomputable def ffOfHyp_p4 (x : V3) (V : Set V3) (E : Set (Set V3)) (p : V3 × V3) : V3 × V3 :=
  if p ∈ dartsOfHyp_p4 E V then (p.2, ivsAzimCycle_p4 (EE_p4 p.2 E) x p.2 p.1) else p

def hasOrders_p4 {α : Type*} (f : α → α) (k : ℕ) : Prop :=
  (∀ i, 0 < i → i < k → f^[i] ≠ id) ∧ f^[k] = id

noncomputable def hyp_p4 (x : V3) (V : Set V3) (E : Set (Set V3)) :
    Hypermap (V3 × V3) := by
  by_cases h : FAN x V E
  · exact hypermapOfFan x V E h
  · exact
      { darts := ∅, edgeMap := 1, nodeMap := 1, faceMap := 1,
        edgeMap_permutes := fun x _ => rfl, nodeMap_permutes := fun x _ => rfl,
        faceMap_permutes := fun x _ => rfl, comp_eq_one := by simp }

noncomputable def face_p4 (H : Hypermap (V3 × V3)) (p : V3 × V3) : Set (V3 × V3) :=
  {y | y ∈ (H.darts : Set (V3 × V3)) ∧ ∃ n : ℕ, H.faceMap^[n] p = y}

def dih2k_p4 (H : Hypermap (V3 × V3)) (k : ℕ) : Prop :=
  H.darts.card = 2 * k ∧
    (∀ p ∈ H.darts, (↑H.darts : Set (V3 × V3))
      = face_p4 H p ∪ (H.nodeMap : V3 × V3 → V3 × V3) '' face_p4 H p) ∧
    hasOrders_p4 (H.faceMap : V3 × V3 → V3 × V3) k ∧
    hasOrders_p4 (H.edgeMap : V3 × V3 → V3 × V3) 2 ∧
    hasOrders_p4 (H.nodeMap : V3 × V3 → V3 × V3) 2

def wedgeGe_p4 (v0 v1 w1 w2 : V3) : Set V3 :=
  {z | 0 ≤ azim v0 v1 w1 z ∧ azim v0 v1 w1 z ≤ azim v0 v1 w1 w2}

noncomputable def wedgeInFanGe_p4 (e : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p4 e.1 E).ncard then
    wedgeGe_p4 0 e.1 e.2 (azimCycle_p4 (EE_p4 e.1 E) 0 e.1 e.2)
  else Set.univ

noncomputable def azimInFan_p4 (e : V3 × V3) (E : Set (Set V3)) : ℝ :=
  if 1 < (EE_p4 e.1 E).ncard then
    azim 0 e.1 e.2 (azimCycle_p4 (EE_p4 e.1 E) 0 e.1 e.2)
  else 2 * Real.pi

def localFan_p4 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  FAN 0 V E ∧
    (∃ p ∈ (hyp_p4 0 V E).darts, FF = face_p4 (hyp_p4 0 V E) p) ∧
    dih2k_p4 (hyp_p4 0 V E) FF.ncard

def convexLocalFan_p4 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  localFan_p4 V E FF ∧
    ∀ x ∈ FF, azimInFan_p4 x E ≤ Real.pi ∧ V ⊆ wedgeInFanGe_p4 x E

/-! ## The section-1 definitions (dih2k.hl:42-124) -/

noncomputable def rhoFun_p4 (y : ℝ) : ℝ :=
  1 + (1 / (2 * h0 - 2)) * (1 / Real.pi) * sol0 * (y - 2)

def finNext {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

noncomputable def tauFun_p4 (f : Finset (V3 × V3)) (E : Set (Set V3)) : ℝ :=
  f.sum (fun e => rhoFun_p4 ‖e.1‖ * azimInFan_p4 e E) -
    (Real.pi + sol0) * (f.card - 2)

def torsor_p4 {α : Type*} (s : Finset α) (k : ℕ) (f : α → α) : Prop :=
  (∀ x ∈ s, f x ∈ s) ∧ (∀ x₁ ∈ s, ∀ x₂ ∈ s, f x₁ = f x₂ → x₁ = x₂) ∧
    (∀ i x, 0 < i → i < k → x ∈ s → f^[i] x ≠ x) ∧
    (∀ x ∈ s, f^[k] x = x) ∧ s.card = k

set_option linter.unusedVariables false in
def constraintSystem_p4 (k d : ℕ) (s : Finset ℕ) (a b : ℕ → ℕ → ℝ)
    (J : Finset (Finset ℕ)) (f : ℕ → ℕ) : Prop :=
  3 ≤ k ∧ k ≤ 6 ∧ torsor_p4 s k f ∧
    (∀ i j, a i j = a j i ∧ b i j = b j i ∧ a i j ≤ b i j) ∧
    (∀ i ∈ s, ∀ j ∈ s, a i j = a i (f^[k] j) ∧ b i j = b i (f^[k] j)) ∧
    J ⊆ (s.image fun i => {i, f i} : Finset (Finset ℕ)) ∧
    J.card + k ≤ 6

def stableSystem_p4 (k d : ℕ) (s : Finset ℕ) (a b : ℕ → ℕ → ℝ)
    (J : Finset (Finset ℕ)) (f : ℕ → ℕ) : Prop :=
  constraintSystem_p4 k d s a b J f ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 ≤ a i j) ∧
    (∀ i ∈ s, a i i = 0 ∧ b i (f i) ≤ cstab_p4) ∧
    (∀ i j, {i, j} ∈ J → a i j = Real.sqrt 8 ∧ b i j = cstab_p4)

def V_SY_p4 {m : ℕ} (v : Fin m → V3) : Set V3 := Set.range v

def E_SY_p4 {m : ℕ} (v : Fin m → V3) : Set (Set V3) :=
  (fun i : Fin m => {v i, v (finNext i)}) '' Set.univ

def F_SY_p4 {m : ℕ} (v : Fin m → V3) : Set (V3 × V3) :=
  (fun i : Fin m => (v i, v (finNext i))) '' Set.univ

def CONDITION1_SY_p4 {m : ℕ} (a b : Fin m → Fin m → ℝ) (v : Fin m → V3) : Prop :=
  ∀ i j : Fin m, a i j ≤ ‖v i - v j‖ ∧ ‖v i - v j‖ ≤ b i j

def CONDITION2_SY_p4 {m : ℕ} (v : Fin m → V3) : Prop :=
  convexLocalFan_p4 (V_SY_p4 v) (E_SY_p4 v) (F_SY_p4 v)

def B_SY1_p4 {m : ℕ} (a b : Fin m → Fin m → ℝ) : Set (FinVec m 3) :=
  (fun v : Fin m → V3 =>
      fun i : Fin (m * 3) =>
        (v ⟨(i : ℕ) / 3, (Nat.div_lt_iff_lt_mul (k := 3) (by norm_num)).mpr i.isLt⟩ :
              Fin 3 → ℝ) ⟨(i : ℕ) % 3, Nat.mod_lt (i : ℕ) (by norm_num : 0 < 3)⟩)
    '' {v | (∀ i : Fin m, v i ∈ ballAnnulus) ∧ CONDITION1_SY_p4 a b v ∧
      CONDITION2_SY_p4 v}

/-! ## Section F: the hypermap of the fan (dih2k.hl:1579-3320) -/

def vecmatsV3_p4 {m : ℕ} (l : FinVec m 3) : Fin m → V3 :=
  fun j => (WithLp.toLp 2 (vecmats_p4 l j) : V3)

/-- HOL `EDGE_IN_E_SY` (dih2k.hl:1610). -/
theorem EDGE_IN_E_SY {m : ℕ} (l : FinVec m 3) (i : Fin m) :
    {vecmatsV3_p4 l i, vecmatsV3_p4 l (finNext i)} ∈ E_SY_p4 (vecmatsV3_p4 l) :=
  ⟨i, Set.mem_univ _, rfl⟩

/-- HOL `MOD_IMP_EQ` (dih2k.hl:1679). -/
theorem MOD_IMP_EQ {k i j : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k)
    (hmod : i % k = j % k) : i = j := by
  rcases Nat.lt_or_ge i k with h1 | h1 <;> rcases Nat.lt_or_ge j k with h2 | h2
  · rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  · rw [le_antisymm hjk h2, Nat.mod_self, Nat.mod_eq_of_lt h1] at hmod; omega
  · rw [le_antisymm hik h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
  · omega

/-- HOL `SUC_POWER2_NOT` (dih2k.hl:2325). -/
theorem SUC_POWER2_NOT {k i : ℕ} (hk : 2 < k) (hik : i ≤ k) :
    i ≠ (i % k + 1) % k + 1 := by
  intro he
  rcases Nat.lt_or_ge i k with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at he
    rcases Nat.lt_or_ge (i + 1) k with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at he; omega
    · rw [le_antisymm (by omega) h2, Nat.mod_self] at he; omega
  · rw [le_antisymm hik h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at he; omega

/-- HOL `FINITE_F_SY` (dih2k.hl:2380). -/
theorem FINITE_F_SY {m : ℕ} (l : FinVec m 3) : (F_SY_p4 (vecmatsV3_p4 l)).Finite :=
  (Set.toFinite _).image _

/-- HOL `FINITE_IMAGE_F_SY` (dih2k.hl:2399). -/
theorem FINITE_IMAGE_F_SY {m : ℕ} (l : FinVec m 3) :
    ((fun i : Fin m => (vecmatsV3_p4 l (finNext i), vecmatsV3_p4 l i)) '' Set.univ).Finite :=
  (Set.toFinite _).image _

/-- HOL `CARD_F_SY_EQ` (dih2k.hl:2007). -/
theorem CARD_F_SY_EQ {m : ℕ} (l : FinVec m 3)
    (hinj : ∀ i j : Fin m, vecmatsV3_p4 l i = vecmatsV3_p4 l j → i = j) :
    Set.ncard (F_SY_p4 (vecmatsV3_p4 l)) = m := by
  rw [F_SY_p4, Set.ncard_image_of_injective _ (fun _ _ h => hinj _ _ (congrArg Prod.fst h)),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- HOL `CARD_IMAGE_F_SY_EQ` (dih2k.hl:2298). -/
theorem CARD_IMAGE_F_SY_EQ {m : ℕ} (l : FinVec m 3)
    (hinj : ∀ i j : Fin m, vecmatsV3_p4 l i = vecmatsV3_p4 l j → i = j) :
    Set.ncard ((fun i : Fin m => (vecmatsV3_p4 l (finNext i), vecmatsV3_p4 l i)) '' Set.univ) = m := by
  rw [Set.ncard_image_of_injective _ (fun _ _ h => hinj _ _ (congrArg Prod.snd h)),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- HOL `EXISTS_POINT_DART_OF_HYP` (dih2k.hl:2825). -/
theorem EXISTS_POINT_DART_OF_HYP {m : ℕ} (l : FinVec m 3) (hm : 2 < m) :
    ∃ x, x ∈ dartsOfHyp_p4 (E_SY_p4 (vecmatsV3_p4 l)) (V_SY_p4 (vecmatsV3_p4 l)) :=
  ⟨(vecmatsV3_p4 l ⟨0, by omega⟩, vecmatsV3_p4 l (finNext ⟨0, by omega⟩)),
    Or.inl (EDGE_IN_E_SY l ⟨0, by omega⟩)⟩

private theorem finNext_ne_self_p4 {m : ℕ} (hm : 1 < m) (i : Fin m) : finNext i ≠ i := by
  intro he
  have hval : ((i : ℕ) + 1) % m = (i : ℕ) := congrArg Fin.val he
  rcases Nat.lt_or_ge ((i : ℕ) + 1) m with h | h
  · rw [Nat.mod_eq_of_lt h] at hval; omega
  · rw [le_antisymm (by omega) h, Nat.mod_self] at hval; omega

/-- HOL `DART_FAN_SY` (dih2k.hl:1579). -/
theorem DART_FAN_SY {m : ℕ} (l : FinVec m 3)
    (hfan : FAN 0 (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l))) (i : Fin m)
    (x : V3 × V3) (hx : x = (vecmatsV3_p4 l i, vecmatsV3_p4 l (finNext i))) :
    x ∈ (hyp_p4 0 (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l))).darts := by
  subst hx
  simp only [hyp_p4, dite_eq_left hfan, hypermapOfFan, Set.Finite.mem_toFinset]
  exact EDGE_IN_E_SY l i

/-- HOL `DART_FAN_SY1` (dih2k.hl:1594). -/
theorem DART_FAN_SY1 {m : ℕ} (l : FinVec m 3)
    (hfan : FAN 0 (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l))) (i : Fin m)
    (x : V3 × V3) (hx : x = (vecmatsV3_p4 l (finNext i), vecmatsV3_p4 l i)) :
    x ∈ (hyp_p4 0 (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l))).darts := by
  subst hx
  simp only [hyp_p4, dite_eq_left hfan, hypermapOfFan, Set.Finite.mem_toFinset]
  show {vecmatsV3_p4 l (finNext i), vecmatsV3_p4 l i} ∈ E_SY_p4 (vecmatsV3_p4 l)
  rw [Set.pair_comm]; exact EDGE_IN_E_SY l i

/-- HOL `EQ_EDGE_E_SY` (dih2k.hl:1622). -/
theorem EQ_EDGE_E_SY {m : ℕ} (l : FinVec m 3)
    (hfan : FAN 0 (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l)))
    (hm : 1 < m) (hinj : ∀ i j : Fin m, vecmatsV3_p4 l i = vecmatsV3_p4 l j → i = j)
    (i : Fin m) {v x w : V3} (hv : vecmatsV3_p4 l i = v)
    (hx : vecmatsV3_p4 l (finNext i) = x) (hvw : ({v, x} : Set V3) = {v, w}) : x = w := by
  have _ := hfan
  have hne : v ≠ x := fun hvx => finNext_ne_self_p4 hm i (hinj _ _ (hv.trans (hvx.trans hx.symm))).symm
  have h1 : x ∈ ({v, w} : Set V3) := hvw ▸ Set.mem_insert_of_mem v rfl
  exact (Set.mem_insert_iff.1 h1).resolve_left hne.symm

/-- HOL `EQ_EDGE_E_SY1` (dih2k.hl:1652). -/
theorem EQ_EDGE_E_SY1 {m : ℕ} (l : FinVec m 3) (hm : 1 < m)
    (hinj : ∀ i j : Fin m, vecmatsV3_p4 l i = vecmatsV3_p4 l j → i = j)
    (i : Fin m) {v x w : V3} (hv : vecmatsV3_p4 l i = v)
    (hx : vecmatsV3_p4 l (finNext i) = x) (hvw : ({v, x} : Set V3) = {w, x}) : v = w := by
  have hne : v ≠ x := fun hvx => finNext_ne_self_p4 hm i (hinj _ _ (hv.trans (hvx.trans hx.symm))).symm
  have h1 : v ∈ ({w, x} : Set V3) := hvw ▸ Set.mem_insert v {x}
  exact (Set.mem_insert_iff.1 h1).resolve_right hne

/-- HOL `SET_OF_EDGE_CARD_EQ2` (dih2k.hl:1715). -/
theorem SET_OF_EDGE_CARD_EQ2 {m : ℕ} (l : FinVec m 3) (hm : 1 < m)
    (hinj : ∀ i j : Fin m, vecmatsV3_p4 l i = vecmatsV3_p4 l j → i = j)
    (i : Fin m) {u v w : V3} (hu : vecmatsV3_p4 l i = u)
    (hv : vecmatsV3_p4 l (finNext i) = v)
    (hw : vecmatsV3_p4 l (finNext (finNext i)) = w) :
    setOfEdge v (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l)) = {u, w} := by
  have _ := hm
  ext p; constructor
  · rintro ⟨⟨j, -, hj⟩, -⟩
    rcases Set.pair_eq_pair_iff.1 hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (h2.symm.trans (by rw [hinj j (finNext i) (h1.trans hv.symm), hw]))
    · have hje : finNext j = finNext i := hinj _ _ (h2.trans hv.symm)
      have hmod : (j : ℕ) % m = (i : ℕ) % m := Nat.ModEq.add_right_cancel' (c := 1) (congrArg Fin.val hje)
      rw [Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt i.isLt] at hmod
      exact Or.inl (h1.symm.trans (by rw [Fin.ext hmod, hu]))
  · rintro (hp | hp)
    · rw [hp]; exact ⟨Set.pair_comm v u ▸ hu ▸ hv ▸ EDGE_IN_E_SY l i, i, hu⟩
    · rw [hp]; exact ⟨hv ▸ hw ▸ EDGE_IN_E_SY l (finNext i), finNext (finNext i), hw⟩

private theorem azimCycle_p4_pair {u w v0 a : V3} :
    azimCycle_p4 ({u, w} : Set V3) v0 a w = u := by
  unfold azimCycle_p4
  by_cases huw : u = w
  · subst huw; rw [ite_eq_left (by simp)]
  · have hnotSub : ¬(({u, w} : Set V3) ⊆ {w}) := fun hs => huw (Set.mem_singleton_iff.1 (hs (Or.inl rfl)))
    rw [ite_eq_right hnotSub]
    have hex : ∃ z : V3, z ≠ w ∧ z ∈ ({u, w} : Set V3) ∧ ∀ q ∈ ({u, w} : Set V3), q ≠ w →
        azim v0 a w z < azim v0 a w q ∨
          azim v0 a w z = azim v0 a w q ∧
            ‖projection (z - v0) (a - v0)‖ ≤ ‖projection (q - v0) (a - v0)‖ :=
      ⟨u, huw, Or.inl rfl, fun q hq hqw => by
        rw [(Set.mem_insert_iff.1 hq).resolve_right hqw]; exact Or.inr ⟨rfl, le_rfl⟩⟩
    have heps := Classical.epsilon_spec hex
    exact (Set.mem_insert_iff.1 heps.2.1).resolve_right heps.1

private theorem ivsAzimCycle_p4_pair {u w v0 a : V3} :
    ivsAzimCycle_p4 ({u, w} : Set V3) v0 a w = u := by
  unfold ivsAzimCycle_p4
  have he : ∃ x, x ∈ ({u, w} : Set V3) ∧ azimCycle_p4 ({u, w} : Set V3) v0 a x = w :=
    ⟨u, Or.inl rfl, by rw [Set.pair_comm]; exact azimCycle_p4_pair⟩
  rw [dite_eq_left he]
  by_cases huw : u = w
  · subst huw; simpa using he.choose_spec.1
  · rcases he.choose_spec.1 with h1 | h1
    · exact h1
    · exfalso; have h2 := he.choose_spec.2
      rw [h1, azimCycle_p4_pair] at h2; exact huw h2

private theorem ee_v_sy_p4 {m : ℕ} (l : FinVec m 3) (hm : 1 < m)
    (hinj : ∀ i j : Fin m, vecmatsV3_p4 l i = vecmatsV3_p4 l j → i = j)
    (i : Fin m) {u v w : V3} (hu : vecmatsV3_p4 l i = u)
    (hv : vecmatsV3_p4 l (finNext i) = v)
    (hw : vecmatsV3_p4 l (finNext (finNext i)) = w)
    (hfan : FAN 0 (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l))) :
    EE_p4 v (E_SY_p4 (vecmatsV3_p4 l)) = ({u, w} : Set V3) := by
  have heq : EE_p4 v (E_SY_p4 (vecmatsV3_p4 l)) =
      setOfEdge v (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l)) :=
    Set.ext fun _ => ⟨fun hw => ⟨hw, hfan.1 ⟨_, hw, Or.inr rfl⟩⟩, fun hw => hw.1⟩
  rw [heq]; exact SET_OF_EDGE_CARD_EQ2 l hm hinj i hu hv hw

/-- HOL `INV_AZIM_CYCLE_EQ` (dih2k.hl:1789). -/
theorem INV_AZIM_CYCLE_EQ {m : ℕ} (l : FinVec m 3)
    (hfan : FAN 0 (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l)))
    (hm : 1 < m) (hinj : ∀ i j : Fin m, vecmatsV3_p4 l i = vecmatsV3_p4 l j → i = j)
    (i : Fin m) {u v w : V3} (hu : vecmatsV3_p4 l i = u)
    (hv : vecmatsV3_p4 l (finNext i) = v)
    (hw : vecmatsV3_p4 l (finNext (finNext i)) = w) :
    ivsAzimCycle_p4 (EE_p4 v (E_SY_p4 (vecmatsV3_p4 l))) 0 v u = w := by
  rw [ee_v_sy_p4 l hm hinj i hu hv hw hfan, Set.pair_comm]; exact ivsAzimCycle_p4_pair

/-- HOL `INV_AZIM_CYCLE_EQ1` (dih2k.hl:1828). -/
theorem INV_AZIM_CYCLE_EQ1 {m : ℕ} (l : FinVec m 3)
    (hfan : FAN 0 (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l)))
    (hm : 1 < m) (hinj : ∀ i j : Fin m, vecmatsV3_p4 l i = vecmatsV3_p4 l j → i = j)
    (i : Fin m) {u v w : V3} (hu : vecmatsV3_p4 l i = u)
    (hv : vecmatsV3_p4 l (finNext i) = v)
    (hw : vecmatsV3_p4 l (finNext (finNext i)) = w) :
    ivsAzimCycle_p4 (EE_p4 v (E_SY_p4 (vecmatsV3_p4 l))) 0 v w = u := by
  rw [ee_v_sy_p4 l hm hinj i hu hv hw hfan]; exact ivsAzimCycle_p4_pair

/-- HOL `FF_OF_HYP_EQ` (dih2k.hl:1871). -/
theorem FF_OF_HYP_EQ {m : ℕ} (l : FinVec m 3)
    (hfan : FAN 0 (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l)))
    (hm : 1 < m) (hinj : ∀ i j : Fin m, vecmatsV3_p4 l i = vecmatsV3_p4 l j → i = j)
    (i : Fin m) {u v w : V3} (hu : vecmatsV3_p4 l i = u)
    (hv : vecmatsV3_p4 l (finNext i) = v)
    (hw : vecmatsV3_p4 l (finNext (finNext i)) = w) :
    ffOfHyp_p4 0 (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l)) (u, v) = (v, w) := by
  unfold ffOfHyp_p4
  have hmem : (u, v) ∈ dartsOfHyp_p4 (E_SY_p4 (vecmatsV3_p4 l)) (V_SY_p4 (vecmatsV3_p4 l)) :=
    Or.inl (hu ▸ hv ▸ EDGE_IN_E_SY l i)
  rw [ite_eq_left hmem, ee_v_sy_p4 l hm hinj i hu hv hw hfan, Set.pair_comm, ivsAzimCycle_p4_pair]

/-- HOL `AZIM_CYCLE_EQ1` (dih2k.hl:2035). -/
theorem AZIM_CYCLE_EQ1 {m : ℕ} (l : FinVec m 3)
    (hfan : FAN 0 (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l)))
    (hm : 1 < m) (hinj : ∀ i j : Fin m, vecmatsV3_p4 l i = vecmatsV3_p4 l j → i = j)
    (i : Fin m) {u v w : V3} (hu : vecmatsV3_p4 l i = u)
    (hv : vecmatsV3_p4 l (finNext i) = v)
    (hw : vecmatsV3_p4 l (finNext (finNext i)) = w) :
    azimCycle_p4 (EE_p4 v (E_SY_p4 (vecmatsV3_p4 l))) 0 v w = u := by
  rw [ee_v_sy_p4 l hm hinj i hu hv hw hfan]; exact azimCycle_p4_pair

/-- HOL `AZIM_CYCLE_EQ` (dih2k.hl:2073). -/
theorem AZIM_CYCLE_EQ {m : ℕ} (l : FinVec m 3)
    (hfan : FAN 0 (V_SY_p4 (vecmatsV3_p4 l)) (E_SY_p4 (vecmatsV3_p4 l)))
    (hm : 1 < m) (hinj : ∀ i j : Fin m, vecmatsV3_p4 l i = vecmatsV3_p4 l j → i = j)
    (i : Fin m) {u v w : V3} (hu : vecmatsV3_p4 l i = u)
    (hv : vecmatsV3_p4 l (finNext i) = v)
    (hw : vecmatsV3_p4 l (finNext (finNext i)) = w) :
    azimCycle_p4 (EE_p4 v (E_SY_p4 (vecmatsV3_p4 l))) 0 v u = w := by
  rw [ee_v_sy_p4 l hm hinj i hu hv hw hfan, Set.pair_comm]; exact azimCycle_p4_pair

/-- HOL `F_SY_INTER_IMAGE_NN_EMPTY` (dih2k.hl:2348). -/
theorem F_SY_INTER_IMAGE_NN_EMPTY {m : ℕ} (l : FinVec m 3) (hm : 2 < m)
    (hinj : ∀ i j : Fin m, vecmatsV3_p4 l i = vecmatsV3_p4 l j → i = j) :
    F_SY_p4 (vecmatsV3_p4 l) ∩
      ((fun i : Fin m => (vecmatsV3_p4 l (finNext i), vecmatsV3_p4 l i)) '' Set.univ) = ∅ := by
  ext d; refine ⟨?_, False.elim⟩
  rintro ⟨⟨j, -, hjeq⟩, ⟨i, -, hieq⟩⟩
  rw [← hjeq, Prod.mk.injEq] at hieq
  have hi2 : finNext (finNext i) = i := (hinj i _ (hinj _ _ hieq.1 ▸ hieq.2)).symm
  have h2mod : Nat.ModEq m (i : ℕ) ((i : ℕ) + 2) := calc
    (i : ℕ) = (((i : ℕ) + 1) % m + 1) % m := (congrArg Fin.val hi2).symm
    _ ≡ ((i : ℕ) + 1) % m + 1 [MOD m] := Nat.mod_modEq _ m
    _ ≡ (i : ℕ) + 2 [MOD m] := Nat.ModEq.add_right 1 (Nat.mod_modEq ((i : ℕ) + 1) m)
  exact absurd (Nat.le_of_dvd (by norm_num) ((Nat.modEq_iff_dvd' (by omega)).1 h2mod)) (by omega)

/-- HOL `COMPACT_BALL_ANNULUS_MATVEC` (dih2k.hl:606). -/
theorem COMPACT_BALL_ANNULUS_MATVEC {m : ℕ} :
    IsCompact {x : FinVec m 3 | ∀ j : Fin m,
      (WithLp.toLp 2 (vecmats_p4 x j) : V3) ∈ ballAnnulus} :=
  COMPACT_MATVEC (fun _ => {w : Fin 3 → ℝ | (WithLp.toLp 2 w : V3) ∈ ballAnnulus}) fun _ => by
    rw [show {w : Fin 3 → ℝ | (WithLp.toLp 2 w : V3) ∈ ballAnnulus} =
        (fun v : V3 => (WithLp.ofLp v : Fin 3 → ℝ)) '' ballAnnulus from
      Set.ext fun w => ⟨fun hw => ⟨WithLp.toLp 2 w, hw, rfl⟩, by rintro ⟨v, hv, rfl⟩; exact hv⟩]
    exact COMPACT_BALL_ANNULUS.image continuous_ofLpV3

/-- HOL `ABS_LT_EPSI` (dih2k.hl:1494). -/
theorem ABS_LT_EPSI (a b : ℝ) (h : |a - b| < b / 4) (hb : 0 < b) : 0 < a := by
  linarith [(abs_lt.1 h).1]

/-- HOL `LIM_SUBSEQUENCE1` (dih2k.hl:1502). -/
theorem LIM_SUBSEQUENCE1 {α : Type*} [TopologicalSpace α] (s : ℕ → α) (l : α)
    (r : ℕ → ℕ) (hs : Filter.Tendsto s Filter.atTop (nhds l)) (hr : ∀ n, n ≤ r n) :
    Filter.Tendsto (s ∘ r) Filter.atTop (nhds l) :=
  hs.comp (Filter.tendsto_atTop_mono hr Filter.tendsto_id)

/-- HOL `SEQUENTIALLY_EQ_2POINT` (dih2k.hl:1508). -/
theorem SEQUENTIALLY_EQ_2POINT {α : Type*} (h f g : ℕ → α)
    (hh : ∀ n, h n = f n ∨ h n = g n) :
    (∃ r : ℕ → ℕ, ∀ n, n ≤ r n ∧ h (r n) = f (r n)) ∨
      (∃ r : ℕ → ℕ, ∀ n, n ≤ r n ∧ h (r n) = g (r n)) := by
  have hof : ∀ {k : ℕ → α}, {n : ℕ | h n = k n}.Infinite →
      ∃ r : ℕ → ℕ, ∀ n, n ≤ r n ∧ h (r n) = k (r n) := fun {k} hinf => by
    have hinf' : ∀ n, ∃ m, n ≤ m ∧ h m = k m := fun n => by
      obtain ⟨m, hm, hgt⟩ := hinf.exists_gt n; exact ⟨m, hgt.le, hm⟩
    choose r hr using hinf'; exact ⟨r, hr⟩
  by_cases hA : {n : ℕ | h n = f n}.Infinite; · exact Or.inl (hof hA)
  by_cases hB : {n : ℕ | h n = g n}.Infinite; · exact Or.inr (hof hB)
  exfalso
  exact Set.infinite_univ.not_finite (by
    rw [show (Set.univ : Set ℕ) = {n | h n = f n} ∪ {n | h n = g n} by ext n; simp [hh n]]
    exact (Set.not_infinite.1 hA).union (Set.not_infinite.1 hB))

/-- HOL `LIM_IN_SET` (dih2k.hl:1529). -/
theorem LIM_IN_SET {f g h : ℕ → V3} {a b c : V3}
    (hf : Filter.Tendsto f Filter.atTop (nhds a))
    (hg : Filter.Tendsto g Filter.atTop (nhds b))
    (hc : Filter.Tendsto h Filter.atTop (nhds c))
    (hh : ∀ n, h n = f n ∨ h n = g n) : c = a ∨ c = b := by
  rcases SEQUENTIALLY_EQ_2POINT h f g hh with ⟨r, hr⟩ | ⟨r, hr⟩
  · left
    have h1 := LIM_SUBSEQUENCE1 h c r hc fun n => (hr n).1
    rw [show h ∘ r = f ∘ r from funext fun n => (hr n).2] at h1
    exact tendsto_nhds_unique h1 (LIM_SUBSEQUENCE1 f a r hf fun n => (hr n).1)
  · right
    have h1 := LIM_SUBSEQUENCE1 h c r hc fun n => (hr n).1
    rw [show h ∘ r = g ∘ r from funext fun n => (hr n).2] at h1
    exact tendsto_nhds_unique h1 (LIM_SUBSEQUENCE1 g b r hg fun n => (hr n).1)

end Kepler.Text
