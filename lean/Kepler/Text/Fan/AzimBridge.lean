-- Consolidated from: BallAnnulusCompact, AzimBridge
module

public import Kepler.Text.Fan.Fan
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Local.LocalFan.OrbitKit
public import Kepler.Text.Local.LocalFan.WrgcvdrCizmrrh
public import Kepler.Text.Local.Scs.Defs
public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Trig.SphereKit
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Basic

@[expose] public section

/-! ### Section: `BallAnnulusCompact` -/
section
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
end

/-! ### Section: `AzimBridge` -/
section
/-!
# Fan-Level Bridge Between `azimCycle` and `sigmaFan` Local-Fan Encodings

Bridges the `azimCycle`-based HYP layer (`_p2`, `_p3`, `_p4`) and the `sigmaFan`-based
hypermap fan kit (`hypermapOfFan`, `LocalFan`), including pointwise map equalities,
orbit/iterate transports, `azimInFan`/`wedgeInFanGe` bridges, HYP hypermap construction,
2-regularity (`localFanLA3TwoNbr_p35`), and `LocalFan ↔ localFan_p3` equivalence.
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

/-- Identity transport on `Hypermap (V3 × V3)`. -/
noncomputable def hypermap_toDart (H : Hypermap (V3 × V3)) : Hypermap (V3 × V3) := H

/-- Shorthand for `hypermapOfFan x V E hfan`. -/
noncomputable def fanHyp {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    Hypermap (V3 × V3) :=
  hypermap_toDart (hypermapOfFan x V E hfan)

theorem toDart_darts (H : Hypermap (V3 × V3)) : (hypermap_toDart H).darts = H.darts := rfl

theorem orbitMap_congr {f g : Equiv.Perm (V3 × V3)}
    (h : (f : V3 × V3 → V3 × V3) = (g : V3 × V3 → V3 × V3)) (d : V3 × V3) :
    orbitMap f d = orbitMap g d := by
  ext y; exact exists_congr fun n => by rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, h]

theorem Dih2k_toDart (H : Hypermap (V3 × V3)) {k : ℕ} (h : Dih2k H k) :
    Dih2k (hypermap_toDart H) k := h

/-! ## §0 Helpers -/

private theorem permutesF_bijOn {α : Type*} {g : α → α} {D : Set α}
    (hp : permutesF_p3 g D) (hfin : D.Finite) : Set.BijOn g D D := by
  have himg : g '' D ⊆ D := by rintro _ ⟨x, hx, rfl⟩; exact hp.1 x hx
  have heq : g '' D = D := Set.eq_of_subset_of_ncard_le himg (Set.InjOn.ncard_image hp.2.2).ge hfin
  exact ⟨hp.1, hp.2.2, fun y hy => heq.symm ▸ hy⟩

private theorem finite_dartsOfHyp_of_fan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) : (dartsOfHyp_p3 E V).Finite :=
  (finite_dart1_fan hfan).union
    ((hfan.2.2.1.1.image fun v : V3 => (v, v)).subset fun p hp => ⟨p.1, hp.2.1, Prod.ext rfl hp.1⟩)

theorem hasOrders_iff_hasOrders_p4 {α : Type*} [DecidableEq α]
    (f : Equiv.Perm α) (k : ℕ) : HasOrders f k ↔ hasOrders_p4 (f : α → α) k := by
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨fun i hi1 hi2 hc => h1 i hi1 hi2 (Equiv.Perm.ext fun a => by rw [Equiv.Perm.coe_pow, hc]; rfl),
      by simpa [Equiv.Perm.coe_pow] using congrArg (fun g : Equiv.Perm α => (g : α → α)) h2⟩
  · exact ⟨fun i hi1 hi2 hc => h1 i hi1 hi2 (by simpa [Equiv.Perm.coe_pow] using congrArg (fun g : Equiv.Perm α => (g : α → α)) hc),
      Equiv.Perm.ext fun a => by rw [Equiv.Perm.coe_pow, h2]; rfl⟩

theorem dartsLA1 (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E) :
    ((@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3)) = dart1OfFan V E :=
  (finite_dart1_fan hfan).coe_toFinset

theorem coe_darts_hypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ((fanHyp hfan).darts : Set (V3 × V3)) = dart1OfFan V E :=
  dartsLA1 x V E hfan

theorem mem_darts_hypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    d ∈ (fanHyp hfan).darts ↔ d ∈ dart1OfFan V E := by
  rw [← Finset.mem_coe, coe_darts_hypermapOfFan hfan]

private theorem apply_nodeMap_hypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    (fanHyp hfan).nodeMap d = if d ∈ dart1OfFan V E then nFanPair x V E d else d := by
  show (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan x V E hfan)) d = _
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res,
    (finite_dart1_fan hfan).coe_toFinset]

private theorem apply_faceMap_hypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    (fanHyp hfan).faceMap d = if d ∈ dart1OfFan V E then fFanPair x V E d else d := by
  show (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan x V E hfan)) d = _
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res,
    (finite_dart1_fan hfan).coe_toFinset]

private theorem apply_edgeMap_hypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    (fanHyp hfan).edgeMap d = if d ∈ dart1OfFan V E then eFanPair V E d else d := by
  show (@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan x V E hfan)) d = _
  simp only [hypermapOfFan, extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res,
    (finite_dart1_fan hfan).coe_toFinset]

/-! ## §1 Definitional twins -/

theorem azimCycle_eq_azimCycle_p3 (W : Set V3) (v w p : V3) :
    azimCycle W v w p = azimCycle_p3 W v w p := rfl

theorem EE_eq_EE_p3 {α : Type*} (v : α) (S : Set (Set α)) : EE v S = EE_p3 v S := rfl

theorem azimCycle_p4_eq_azimCycle_p3 (W : Set V3) (v u w : V3) :
    azimCycle_p4 W v u w = azimCycle_p3 W v u w := rfl

theorem EE_p4_eq_EE_p3 (v : V3) (S : Set (Set V3)) : EE_p4 v S = EE_p3 v S := rfl

theorem ordPairs_p4_eq_ordPairs_p3 (E : Set (Set V3)) : ordPairs_p4 E = ordPairs_p3 E := rfl

theorem selfPairs_p4_eq_selfPairs_p3 (E : Set (Set V3)) (V : Set V3) :
    selfPairs_p4 E V = selfPairs_p3 E V := rfl

theorem dartsOfHyp_p4_eq_dartsOfHyp_p3 (E : Set (Set V3)) (V : Set V3) :
    dartsOfHyp_p4 E V = dartsOfHyp_p3 E V := rfl

theorem eeOfHyp_p4_eq_eeOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (p : V3 × V3) :
    eeOfHyp_p4 x V E p = eeOfHyp_p3 x V E p := rfl

theorem nnOfHyp_p4_eq_nnOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (p : V3 × V3) :
    nnOfHyp_p4 x V E p = nnOfHyp_p3 x V E p := rfl

/-! ## §2 Function-level master bridge: HYP maps = hypermapOfFan maps -/

theorem eeOfHyp_p3_eq_edgeMap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    eeOfHyp_p3 x V E d = (fanHyp hfan).edgeMap d := by
  rw [apply_edgeMap_hypermapOfFan hfan d]; unfold eeOfHyp_p3
  by_cases hd : d ∈ dart1OfFan V E
  · have hD : d ∈ dartsOfHyp_p3 E V := Set.mem_union_left _ hd
    simp only [hd, hD, ↓reduceIte]; rfl
  · simp only [hd, ↓reduceIte]
    split_ifs with hD
    · rcases hD with hord | hself
      · exact absurd (hord : d ∈ dart1OfFan V E) hd
      · exact Prod.ext hself.1.symm hself.1
    · rfl

theorem nnOfHyp_p3_eq_nodeMap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    nnOfHyp_p3 x V E d = (fanHyp hfan).nodeMap d := by
  rw [apply_nodeMap_hypermapOfFan hfan d]; unfold nnOfHyp_p3
  by_cases hd : d ∈ dart1OfFan V E
  · have hD : d ∈ dartsOfHyp_p3 E V := Set.mem_union_left _ hd
    simp only [hd, hD, ↓reduceIte,
      AZIM_CYCLE_EQ_SIGMA_FAN hfan ((properties_of_setOfEdge_fan x V E d.1 d.2 hfan).mp hd)]
    rfl
  · simp only [hd, ↓reduceIte]
    split_ifs with hD
    · rcases hD with hord | hself
      · exact absurd (hord : d ∈ dart1OfFan V E) hd
      · rw [W_SUBSET_SINGLETON_IMP_IDE (W := EE_p3 d.1 E) (p := d.2) (v := x) (w := d.1)
          (fun w hw => by rw [hself.2.2] at hw; exact False.elim hw), Prod.mk.eta]
    · rfl

theorem ffOfHyp_p3_eq_faceMap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    ffOfHyp_p3 x V E d = (fanHyp hfan).faceMap d := by
  rw [apply_faceMap_hypermapOfFan hfan d]; unfold ffOfHyp_p3
  by_cases hd : d ∈ dart1OfFan V E
  · have hD : d ∈ dartsOfHyp_p3 E V := Set.mem_union_left _ hd
    have hw : {d.2, d.1} ∈ E := Set.pair_comm d.1 d.2 ▸ hd
    simp only [hd, hD, ↓reduceIte,
      IVS_AZIM_EQ_INVERSE_SIGMA_FAN hfan hw, inverse_sigma_fan_eq_inverse1 hfan hw]
    rfl
  · simp only [hd, ↓reduceIte]
    split_ifs with hD
    · rcases hD with hord | hself
      · exact absurd (hord : d ∈ dart1OfFan V E) hd
      · rw [show EE_p3 d.2 E = ∅ by rw [← hself.1]; exact hself.2.2, IVS_AZIM_EMPTY_IDE]
        exact Prod.ext hself.1.symm hself.1
    · rfl

theorem ffOfHyp_p3_eq_faceMap_fun {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ffOfHyp_p3 x V E = ((fanHyp hfan).faceMap : V3 × V3 → V3 × V3) :=
  funext (ffOfHyp_p3_eq_faceMap hfan)

theorem ffOfHyp_p3_eq_faceMapLA1_fun {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ffOfHyp_p3 x V E = ⇑(@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) :=
  ffOfHyp_p3_eq_faceMap_fun hfan

theorem nnOfHyp_p3_eq_nodeMap_fun {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    nnOfHyp_p3 x V E = ((fanHyp hfan).nodeMap : V3 × V3 → V3 × V3) :=
  funext (nnOfHyp_p3_eq_nodeMap hfan)

theorem eeOfHyp_p3_eq_edgeMap_fun {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    eeOfHyp_p3 x V E = ((fanHyp hfan).edgeMap : V3 × V3 → V3 × V3) :=
  funext (eeOfHyp_p3_eq_edgeMap hfan)

theorem eeOfHyp_p3_eq_edgeMapLA1_fun {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    eeOfHyp_p3 x V E = ⇑(@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) :=
  eeOfHyp_p3_eq_edgeMap_fun hfan

theorem nnOfHyp_p3_eq_nodeMapLA1_fun {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    nnOfHyp_p3 x V E = ⇑(@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) :=
  nnOfHyp_p3_eq_nodeMap_fun hfan

/-! ## §3 Iterate and orbit transports -/

theorem iter_faceMap_eq_iter_ffOfHyp {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (k : ℕ) (d : V3 × V3) :
    ((fanHyp hfan).faceMap : V3 × V3 → V3 × V3)^[k] d = (ffOfHyp_p3 x V E)^[k] d := by
  rw [ffOfHyp_p3_eq_faceMap_fun hfan]

theorem iter_nodeMap_eq_iter_nnOfHyp {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (k : ℕ) (d : V3 × V3) :
    ((fanHyp hfan).nodeMap : V3 × V3 → V3 × V3)^[k] d = (nnOfHyp_p3 x V E)^[k] d := by
  rw [nnOfHyp_p3_eq_nodeMap_fun hfan]

theorem orbitMap_faceMap_eq_orbitF {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    orbitMap (fanHyp hfan).faceMap d = orbitF_p3 (ffOfHyp_p3 x V E) d := by
  ext y; simp only [orbitMap, orbitF_p3, Equiv.Perm.coe_pow, iter_faceMap_eq_iter_ffOfHyp hfan]

theorem orbitMap_LA1faceMap_eq_orbitF {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d = orbitF_p3 (ffOfHyp_p3 x V E) d :=
  orbitMap_faceMap_eq_orbitF hfan d

theorem N_HYP_TO_AZIM_CYCLE {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {u v : V3} (huv : (u, v) ∈ dartsOfHyp_p3 E V) (n : ℕ) :
    (nnOfHyp_p3 x V E)^[n] (u, v) = (u, (azimCycle (EE u E) x u)^[n] v) :=
  N_HYP_TO_AZIM_CYCLE_LEM hfan huv n

theorem ITER_AZIM_CYCLE_EQ_ITER_SIGMA' {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hv : {v, u} ∈ E) (a : V3) (ha : a ∈ EE v E) (n : ℕ) :
    (azimCycle (EE v E) x v)^[n] a = (sigmaFan x V E v)^[n] a :=
  ITER_AZIM_CYCLE_EQ_ITER_SIGMA (x := x) (V := V) (E := E) (v := v) (u := u)
    hfan hv (a := a) ha n

theorem iter_ffOfHyp_eq_iter_fFanPair {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) (k : ℕ) :
    (ffOfHyp_p3 x V E)^[k] d = (fFanPair x V E)^[k] d := by
  have hmem : ∀ i : ℕ, (fFanPair x V E)^[i] d ∈ dart1OfFan V E := by
    intro i; induction i with
    | zero => exact hd
    | succ j ih => rw [Function.iterate_succ_apply']; exact fFanPair_mem_dart1 hfan ih
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ffOfHyp_p3_eq_faceMap hfan, apply_faceMap_hypermapOfFan hfan, ih]
    simp only [hmem j, ↓reduceIte]

/-! ## §4 `azimInFan` and `wedgeInFanGe` rendering bridges -/

theorem sigmaFan_univ_eq {V : Set V3} {E : Set (Set V3)} (hsub : ⋃₀ E ⊆ V) (v u : V3) :
    sigmaFan 0 Set.univ E v u = sigmaFan 0 V E v u := by
  have h2 : setOfEdge v Set.univ E = setOfEdge v V E := by
    ext w; simp only [setOfEdge, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    exact ⟨fun hw => ⟨hw, hsub (Set.mem_sUnion.mpr ⟨{v, w}, hw, by simp⟩)⟩, fun hw => hw.1⟩
  simp only [sigmaFan, h2]

theorem azimInFan_eq_azimInFan_p3 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    azimInFan d E = azimInFan_p3 d E := by
  have hu := (properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hd
  unfold azimInFan azimInFan_p3
  rw [show ee d.1 E = EE_p3 d.1 E from rfl, AZIM_CYCLE_EQ_SIGMA_FAN hfan hu,
    sigmaFan_univ_eq hfan.1]

theorem wedgeInFanGe_eq_wedgeInFanGe_p3 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    wedgeInFanGe d E = wedgeInFanGe_p3 d E := by
  have hu := (properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hd
  unfold wedgeInFanGe wedgeInFanGe_p3
  rw [show ee d.1 E = EE_p3 d.1 E from rfl, AZIM_CYCLE_EQ_SIGMA_FAN hfan hu,
    sigmaFan_univ_eq hfan.1]
  rfl

/-! ## §5 The HYP hypermap of a fan -/

theorem comp_of_hyp_eq_id {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    eeOfHyp_p3 x V E (nnOfHyp_p3 x V E (ffOfHyp_p3 x V E d)) = d := by
  rw [eeOfHyp_p3_eq_edgeMap hfan, nnOfHyp_p3_eq_nodeMap hfan, ffOfHyp_p3_eq_faceMap hfan]
  simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun (fanHyp hfan).comp_eq_one d

theorem exists_hypHyp_of_fan {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E := by
  have hfin := finite_dartsOfHyp_of_fan hfan
  have hcoe : (↑hfin.toFinset : Set (V3 × V3)) = dartsOfHyp_p3 E V := hfin.coe_toFinset
  have hBre := bijOn_res hcoe (permutesF_bijOn (EE_OF_HYP_PERMUTES_DARTS x V E) hfin)
  have hBrn := bijOn_res hcoe (permutesF_bijOn (FAN_IMP_NN_OF_HYP_PERMUTES_DARTS hfan) hfin)
  have hBrf := bijOn_res hcoe (permutesF_bijOn (FAN_IMP_FACE_MAP_PERMUTES_DARTS hfan) hfin)
  have ext_eq : ∀ {g : V3 × V3 → V3 × V3} (hB : Set.BijOn (Kepler.Text.Fan.res g hfin.toFinset) _ _)
      (hoff : ∀ d, d ∉ dartsOfHyp_p3 E V → g d = d),
      (extendPerm hfin.toFinset g hB : V3 × V3 → V3 × V3) = g := fun hB hoff => by
    funext d; simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    split_ifs with hd
    · rfl
    · exact (hoff d hd).symm
  have hHe := ext_eq hBre fun d hd => by simp [eeOfHyp_p3, hd]
  have hHn := ext_eq hBrn fun d hd => by simp [nnOfHyp_p3, hd]
  have hHf := ext_eq hBrf fun d hd => by simp [ffOfHyp_p3, hd]
  exact ⟨
    { darts := hfin.toFinset
      edgeMap := extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre
      nodeMap := extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn
      faceMap := extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf
      edgeMap_permutes := extendPerm_permutes
      nodeMap_permutes := extendPerm_permutes
      faceMap_permutes := extendPerm_permutes
      comp_eq_one := Equiv.Perm.ext fun d => by
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hHe, hHn, hHf]
        exact comp_of_hyp_eq_id hfan d },
    hcoe, hHe, hHn, hHf⟩

/-! ## §5.5 W1 core: `localFan_p3` ⇒ 2-regular -/

section W1Core

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

theorem w1_nnFst (z : V3 × V3) : (nnOfHyp_p3 0 V E z).1 = z.1 := by
  unfold nnOfHyp_p3; split <;> rfl

theorem w1_nn_apply (V : Set V3) {E : Set (Set V3)} {a b : V3} (hab : {a, b} ∈ E) :
    nnOfHyp_p3 0 V E (a, b) = (a, azimCycle_p3 (EE_p3 a E) 0 a b) := by
  simp only [nnOfHyp_p3, IN_E_IMP_IMP_IN_DARTS (V := V) hab, ↓reduceIte]

theorem w1NoIso_p35 (h : localFan_p3 V E FF) : ∀ u ∈ V, EE_p3 u E ≠ ∅ := by
  obtain ⟨H, hdarts, _, hnode, hface, _, ⟨x, hx, _⟩, hdih⟩ := h
  have hcard := hdih.1; have horb := hdih.2.1
  have hcardPos : 0 < H.darts.card := Finset.card_pos.mpr ⟨x, hx⟩
  intro u hu hEu
  have hselfD : (u, u) ∈ dartsOfHyp_p3 E V := Set.mem_union_right _ ⟨rfl, hu, hEu⟩
  have hselfF : (u, u) ∈ H.darts := Finset.mem_coe.mp (hdarts ▸ hselfD)
  have hfixF : (H.faceMap : V3 × V3 → V3 × V3) (u, u) = (u, u) := by
    simp only [hface, ffOfHyp_p3, hselfD, ↓reduceIte, ivsAzimCycle_p3, hEu]
  have hfixN : (H.nodeMap : V3 × V3 → V3 × V3) (u, u) = (u, u) := by
    simp only [hnode, nnOfHyp_p3, hselfD, ↓reduceIte]
    rw [W_SUBSET_SINGLETON_IMP_IDE (by rw [hEu]; exact Set.empty_subset _) 0 _]
  have h2 := horb (u, u) hselfF
  rw [show H.face (u, u) = {(u, u)} from orbitMap_eq_singleton (f := H.faceMap) hfixF,
    Set.image_singleton, hfixN, Set.union_singleton] at h2
  have hcard1 : H.darts.card = 1 := by
    have hnc := Set.ncard_coe_finset H.darts; rw [h2] at hnc; simpa using hnc.symm
  omega

theorem w1_azim3 (hfan : Fan.FAN 0 V E) {v u0 s q : V3}
    (hu0E : {v, u0} ∈ E) (hsE : {v, s} ∈ E) (hqE : {v, q} ∈ E)
    (hmin1 : azim 0 v u0 s ≤ azim 0 v u0 q)
    (hmin2 : azim 0 v s u0 ≤ azim 0 v s q)
    (hsne : s ≠ u0) : False := by
  have hadd := Fan.sum2_azim_fan hfan hu0E hsE hqE hmin1
  have hzero : azim 0 v u0 s ≠ 0 := fun hzz =>
    hsne (Fan.unique_azim0_point_fan hfan hu0E hsE hzz).symm
  have hcomp : azim 0 v s u0 = 2 * Real.pi - azim 0 v u0 s := by
    simp only [azim_compl (Fan.fan_not_collinear hfan hu0E) (Fan.fan_not_collinear hfan hsE),
      hzero, ↓reduceIte]
  have hlt := azim_lt_two_pi (v := 0) (w := v) (w1 := u0) (w2 := q)
  linarith

theorem w1SigmaBnd_p35 (h : localFan_p3 V E FF) : ∀ u ∈ V, (EE_p3 u E).ncard ≤ 2 := by
  obtain ⟨H, _, _, hnode, _, hfan, _, hdih⟩ := id h
  have hnnSq : ∀ d : V3 × V3, (⇑H.nodeMap) ((⇑H.nodeMap) d) = d := fun d => by
    simpa [Function.iterate_succ] using congrFun hdih.2.2.2.2.2 d
  intro v hv
  have hEEsoe : EE_p3 v E = Fan.setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v
  obtain ⟨u0, hu0⟩ := Set.ne_empty_iff_nonempty.mp (w1NoIso_p35 h v hv)
  have hu0soe : u0 ∈ Fan.setOfEdge v V E := hEEsoe ▸ hu0
  by_cases hcA : EE_p3 v E ⊆ {u0}
  · exact (Set.ncard_le_ncard hcA (Set.finite_singleton u0)).trans (by simp)
  · have hneU : Fan.setOfEdge v V E ≠ {u0} := fun he => hcA fun q hq => by
      simpa [he] using (hEEsoe ▸ hq : q ∈ Fan.setOfEdge v V E)
    obtain ⟨hsm, hsne, hsmin⟩ := Fan.SIGMA_FAN hneU hfan hu0soe
    set s : V3 := Fan.sigmaFan 0 V E v u0
    have hstep1 : (⇑H.nodeMap) (v, u0) = (v, s) := by
      rw [hnode, w1_nn_apply V hu0, AZIM_CYCLE_EQ_SIGMA_FAN hfan hu0soe]
    have key := hnnSq (v, u0)
    rw [hstep1, hnode, w1_nn_apply V hsm.1] at key
    have hsf2 : Fan.sigmaFan 0 V E v s = u0 :=
      (AZIM_CYCLE_EQ_SIGMA_FAN hfan hsm).symm.trans (congrArg Prod.snd key)
    have hneS : Fan.setOfEdge v V E ≠ {s} := fun he =>
      hsne (show u0 = s by simpa [he] using hu0soe).symm
    obtain ⟨-, -, hsmin2⟩ := Fan.SIGMA_FAN hneS hfan hsm
    rw [hsf2] at hsmin2
    have hsub2 : EE_p3 v E ⊆ {u0, s} := fun q hq => by
      by_cases hqu : q = u0
      · exact hqu ▸ Set.mem_insert u0 {s}
      · by_cases hqs : q = s
        · exact hqs ▸ Set.mem_insert_of_mem u0 rfl
        · exact False.elim (w1_azim3 hfan hu0 hsm.1 hq
            (hsmin q (hEEsoe ▸ hq) hqu) (hsmin2 q (hEEsoe ▸ hq) hqs) hsne)
    exact (Set.ncard_le_ncard hsub2 (Set.toFinite _)).trans (by
      rw [Set.ncard_insert_of_notMem (by simpa using hsne.symm) (Set.finite_singleton s),
        Set.ncard_singleton])

theorem w1TwoLe_p35 (h : localFan_p3 V E FF) : ∀ u ∈ V, 2 ≤ (EE_p3 u E).ncard := by
  have hnoIso := w1NoIso_p35 h
  obtain ⟨H, hdarts, _, hnode, _, _, ⟨x, hx, hFF⟩, hdih⟩ := h
  have hcard := hdih.1; have horb := hdih.2.1
  have hfinFF : FF.Finite := H.darts.finite_toSet.subset (hFF ▸ H.face_subset_darts hx)
  have hbelt : (↑H.darts : Set (V3 × V3)) = FF ∪ ((⇑H.nodeMap) '' FF) := by
    have := horb x hx; rwa [← hFF] at this
  have hninj : Function.Injective (⇑H.nodeMap) := Equiv.injective _
  have hdisj : FF ∩ ((⇑H.nodeMap) '' FF) = ∅ := by
    have hun := Set.ncard_union_add_ncard_inter FF ((⇑H.nodeMap) '' FF) hfinFF
      (hfinFF.image (⇑H.nodeMap))
    rw [← hbelt, Set.ncard_coe_finset, hninj.injOn.ncard_image] at hun
    exact (Set.ncard_eq_zero (hfinFF.subset Set.inter_subset_left)).mp (by omega)
  intro v hv
  obtain ⟨u0, hu0⟩ := Set.ne_empty_iff_nonempty.mp (hnoIso v hv)
  set Sv := {d : V3 × V3 | d ∈ (↑H.darts : Set (V3 × V3)) ∧ d.1 = v}
  set Tv := {d : V3 × V3 | d ∈ FF ∧ d.1 = v}
  have hcardSv : Sv.ncard = (EE_p3 v E).ncard := by
    have hSvimg : Sv = (fun w : V3 => (v, w)) '' EE_p3 v E := by
      ext ⟨dv, dw⟩; simp only [Sv, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hd, rfl⟩
        rcases (hdarts ▸ hd : (dv, dw) ∈ dartsOfHyp_p3 E V) with hord | hself
        · exact ⟨dw, hord, rfl⟩
        · exact absurd hself.2.2 (hnoIso dv hv)
      · rintro ⟨w, hw, h⟩; injection h with h1 h2; subst h1 h2
        exact ⟨hdarts ▸ Set.mem_union_left _ hw, rfl⟩
    rw [hSvimg]; exact Set.InjOn.ncard_image fun _ _ _ _ h => by simpa using h
  have hsplit : Sv = Tv ∪ ((⇑H.nodeMap) '' Tv) := by
    ext d; simp only [Sv, Tv, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hd, hd1⟩
      rcases (hbelt ▸ hd : d ∈ FF ∪ (⇑H.nodeMap) '' FF) with hF | ⟨z, hzF, rfl⟩
      · exact Or.inl ⟨hF, hd1⟩
      · exact Or.inr ⟨z, ⟨hzF, by rw [hnode, w1_nnFst] at hd1; exact hd1⟩, rfl⟩
    · rintro (⟨hF, hd1⟩ | ⟨z, ⟨hzF, hz1⟩, rfl⟩)
      · exact ⟨hbelt ▸ Or.inl hF, hd1⟩
      · exact ⟨hbelt ▸ Or.inr ⟨z, hzF, rfl⟩, by rw [hnode, w1_nnFst]; exact hz1⟩
  have hdisjT : Tv ∩ ((⇑H.nodeMap) '' Tv) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun d ⟨hdT, z, hzT, hzd⟩ => by
      have hm : d ∈ FF ∩ (⇑H.nodeMap) '' FF := ⟨hdT.1, z, hzT.1, hzd⟩
      rw [hdisj] at hm; exact hm
  have hTvfin : Tv.Finite := hfinFF.subset fun _ hd => hd.1
  have hunT := Set.ncard_union_add_ncard_inter Tv ((⇑H.nodeMap) '' Tv) hTvfin
    (hTvfin.image (⇑H.nodeMap))
  rw [← hsplit, hcardSv, hdisjT, Set.ncard_empty, hninj.injOn.ncard_image] at hunT
  have hTvne : Tv.Nonempty := by
    have hin : (v, u0) ∈ Tv ∪ ((⇑H.nodeMap) '' Tv) :=
      hsplit ▸ ⟨hdarts ▸ Set.mem_union_left _ hu0, rfl⟩
    rcases hin with hT | ⟨z, hzT, _⟩
    · exact ⟨(v, u0), hT⟩
    · exact ⟨z, hzT⟩
  have hTv1 : 1 ≤ Tv.ncard := (Set.ncard_pos hTvfin).mpr hTvne
  omega

theorem localFanLA3TwoNbr_p35 (h : localFan_p3 V E FF) : ∀ u ∈ V, (EE_p3 u E).ncard = 2 :=
  fun v hv => le_antisymm (w1SigmaBnd_p35 h v hv) (w1TwoLe_p35 h v hv)

end W1Core

/-! ## §6 Master face-data extraction and converses -/

theorem localFan_data {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) :
    FAN 0 V E ∧
    ∃ d ∈ dart1OfFan V E,
      FF = orbitF_p3 (ffOfHyp_p3 0 V E) d ∧
      FF = orbitMap (fanHyp h.1).faceMap d ∧
      FF ⊆ dart1OfFan V E ∧
      FF.Finite ∧
      (dart1OfFan V E).ncard = 2 * FF.ncard ∧
      hasOrders_p4 (ffOfHyp_p3 0 V E) FF.ncard ∧
      hasOrders_p4 (eeOfHyp_p3 0 V E) 2 ∧
      hasOrders_p4 (nnOfHyp_p3 0 V E) 2 ∧
      ∀ y ∈ dart1OfFan V E,
        orbitF_p3 (ffOfHyp_p3 0 V E) y ∪
          (nnOfHyp_p3 0 V E) '' orbitF_p3 (ffOfHyp_p3 0 V E) y = dart1OfFan V E := by
  obtain ⟨hfan, x, hx, hFF, ⟨hcard, horb, hof, hoe, hon⟩, -⟩ := h
  have hsub : FF ⊆ dart1OfFan V E := hFF ▸
    (orbitMap_subset_of_permutesOn (hypermapOfFan 0 V E hfan).faceMap_permutes hx).trans
      (dartsLA1 0 V E hfan).subset
  refine ⟨hfan, x, (mem_darts_hypermapOfFan hfan x).mp hx,
    by rw [hFF, orbitMap_LA1faceMap_eq_orbitF hfan x], hFF, hsub, (finite_dart1_fan hfan).subset hsub,
    by rw [← dartsLA1 0 V E hfan, Set.ncard_coe_finset]; exact hcard,
    by rw [ffOfHyp_p3_eq_faceMapLA1_fun hfan]; exact (hasOrders_iff_hasOrders_p4 _ _).mp hof,
    by rw [eeOfHyp_p3_eq_edgeMapLA1_fun hfan]; exact (hasOrders_iff_hasOrders_p4 _ _).mp hoe,
    by rw [nnOfHyp_p3_eq_nodeMapLA1_fun hfan]; exact (hasOrders_iff_hasOrders_p4 _ _).mp hon,
    fun y hy => by
      rw [← orbitMap_LA1faceMap_eq_orbitF hfan y, nnOfHyp_p3_eq_nodeMapLA1_fun hfan,
        ← dartsLA1 0 V E hfan]
      exact horb y ((mem_darts_hypermapOfFan hfan y).mpr hy)⟩

theorem Dih2k_of_dih2k_p3 {k : ℕ} {H H2 : Hypermap (V3 × V3)}
    (hdart : H.darts = H2.darts)
    (hface : ((H2.faceMap : V3 × V3 → V3 × V3)) = ⇑H.faceMap)
    (hnode : ((H2.nodeMap : V3 × V3 → V3 × V3)) = ⇑H.nodeMap)
    (hedge : ((H2.edgeMap : V3 × V3 → V3 × V3)) = ⇑H.edgeMap)
    (h : Dih2k H k) : Dih2k H2 k := by
  obtain ⟨hcard, horb, hof, hoe, hon⟩ := h
  refine ⟨hdart ▸ hcard, fun d hd => ?_,
    Equiv.Perm.ext (congrFun hface) ▸ hof,
    Equiv.Perm.ext (congrFun hedge) ▸ hoe,
    Equiv.Perm.ext (congrFun hnode) ▸ hon⟩
  have hb := horb d (hdart ▸ hd)
  rw [hdart, ← orbitMap_congr hface d, hnode.symm] at hb
  exact hb

theorem dih2k_p3_of_Dih2k {H H' : Hypermap (V3 × V3)} {k : ℕ}
    (hdart : H.darts = H'.darts)
    (hface : ((H.faceMap : V3 × V3 → V3 × V3)) = ⇑H'.faceMap)
    (hnode : ((H.nodeMap : V3 × V3 → V3 × V3)) = ⇑H'.nodeMap)
    (hedge : ((H.edgeMap : V3 × V3 → V3 × V3)) = ⇑H'.edgeMap)
    (h : Dih2k H k) : dih2k_p3 H' k := by
  obtain ⟨hcard, horb, hof, hoe, hon⟩ := h
  refine ⟨hdart ▸ hcard, fun d hd => ?_,
    hface ▸ (hasOrders_iff_hasOrders_p4 _ _).mp hof,
    hedge ▸ (hasOrders_iff_hasOrders_p4 _ _).mp hoe,
    hnode ▸ (hasOrders_iff_hasOrders_p4 _ _).mp hon⟩
  rw [← hdart, show H'.face d = orbitMap H'.faceMap d from rfl, ← orbitMap_congr hface d, ← hnode]
  exact (horb d (hdart ▸ hd)).symm

theorem LocalFan.of_localFan_p3 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p3 V E FF) (hno : dartsOfHyp_p3 E V = dart1OfFan V E) :
    LocalFan V E FF := by
  have hkeep := h
  obtain ⟨H, hdarts, hedge, hnode, hface, hfan, ⟨x, hx, hFF⟩, hdih⟩ := h
  have hcoF := hface.trans (ffOfHyp_p3_eq_faceMapLA1_fun hfan)
  have hcoN := hnode.trans (nnOfHyp_p3_eq_nodeMapLA1_fun hfan)
  have hcoE := hedge.trans (eeOfHyp_p3_eq_edgeMapLA1_fun hfan)
  have hDartF : @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) = H.darts :=
    Finset.coe_injective ((dartsLA1 0 V E hfan).trans (hno.symm.trans hdarts.symm))
  refine ⟨hfan, x, hDartF ▸ hx, hFF ▸ orbitMap_congr hcoF x,
    ⟨hDartF ▸ hdih.1, fun d hd => by
      rw [hDartF, ← hcoN, ← orbitMap_congr hcoF d]; exact (hdih.2.1 d (hDartF ▸ hd)).symm,
      (hasOrders_iff_hasOrders_p4 _ _).mpr (hcoF ▸ hdih.2.2.1),
      (hasOrders_iff_hasOrders_p4 _ _).mpr (hcoE ▸ hdih.2.2.2.1),
      (hasOrders_iff_hasOrders_p4 _ _).mpr (hcoN ▸ hdih.2.2.2.2)⟩,
    fun u hu => localFanLA3TwoNbr_p35 hkeep u hu⟩

/-! ## §8 `_p2`↔`_p3` vocabulary bridges and `localFan_p3.of_LocalFan` -/

theorem azimCycle_p2_eq_azimCycle_p3 (W : Set V3) (v w p : V3) :
    azimCycle_p2 W v w p = azimCycle_p3 W v w p := rfl

theorem ivsAzimCycle_p2_eq_ivsAzimCycle_p3 (W : Set V3) (v0 v w : V3) :
    ivsAzimCycle_p2 W v0 v w = ivsAzimCycle_p3 W v0 v w := rfl

theorem EE_p2_eq_EE_p3 {α : Type*} (v : α) (S : Set (Set α)) : EE_p2 v S = EE_p3 v S := rfl

theorem ordPairs_p2_eq_ordPairs_p3 {α : Type*} (E : Set (Set α)) :
    ordPairs_p2 E = ordPairs_p3 E := rfl

theorem selfPairs_p2_eq_selfPairs_p3 {α : Type*} (E : Set (Set α)) (V : Set α) :
    selfPairs_p2 E V = selfPairs_p3 E V := rfl

theorem dartsOfHyp_p2_eq_dartsOfHyp_p3 {α : Type*} (E : Set (Set α)) (V : Set α) :
    dartsOfHyp_p2 E V = dartsOfHyp_p3 E V := rfl

theorem eeOfHyp_p2_eq_eeOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    eeOfHyp_p2 x V E d = eeOfHyp_p3 x V E d := rfl

theorem nnOfHyp_p2_eq_nnOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    nnOfHyp_p2 x V E d = nnOfHyp_p3 x V E d := rfl

theorem ffOfHyp_p2_eq_ffOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    ffOfHyp_p2 x V E d = ffOfHyp_p3 x V E d := rfl

theorem hasOrders_p2_iff_hasOrders_p3 {α : Type*} (f : α → α) (k : ℕ) :
    hasOrders_p2 f k ↔ hasOrders_p3 f k := Iff.rfl

theorem dih2k_p2_iff_dih2k_p3 {α : Type*} [DecidableEq α] (H : Hypermap α) (k : ℕ) :
    dih2k_p2 H k ↔ dih2k_p3 H k := Iff.rfl

theorem hno_of_no_isolated {V : Set V3} {E : Set (Set V3)}
    (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) : dartsOfHyp_p3 E V = dart1OfFan V E := by
  ext d; simp only [dartsOfHyp_p3, ordPairs_p3, selfPairs_p3, dart1OfFan, Set.mem_union,
    Set.mem_ofPred_eq]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨_, hd1V, hE⟩)
  · exact h
  · obtain ⟨w, hw⟩ := hedge d.1 hd1V
    have hw' : w ∈ EE_p3 d.1 E := hw
    rw [hE] at hw'; exact False.elim hw'

theorem hno_p2_of_no_isolated {V : Set V3} {E : Set (Set V3)}
    (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) : dartsOfHyp_p2 E V = dart1OfFan V E :=
  hno_of_no_isolated hedge

theorem localFan_p3.of_LocalFan {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hno : dartsOfHyp_p3 E V = dart1OfFan V E) :
    localFan_p3 V E FF := by
  obtain ⟨_, d, hd1, hFFo, _, _, _, _, hoff, hofe, honn, horb⟩ := localFan_data h
  obtain ⟨hfan, _, _, _, hD, _⟩ := h
  obtain ⟨H, hdarts, hedge, hnode, hface⟩ := exists_hypHyp_of_fan hfan
  have hcoe : (↑H.darts : Set (V3 × V3)) = dart1OfFan V E := hdarts.trans hno
  have hfaceOrb : ∀ y : V3 × V3, H.face y = orbitF_p3 (ffOfHyp_p3 0 V E) y := fun y => by
    ext z; simp only [Hypermap.face, orbitMap, orbitF_p3, Equiv.Perm.coe_pow, hface]
  refine ⟨H, hdarts, hedge, hnode, hface, hfan,
    ⟨d, Finset.mem_coe.mp (hdarts ▸ Set.mem_union_left _ hd1), by rw [hfaceOrb d, hFFo]⟩,
    ⟨?_, fun y hy => ?_, hface ▸ hoff, hedge ▸ hofe, hnode ▸ honn⟩⟩
  · have hHeq : H.darts = @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan 0 V E hfan) :=
      Finset.coe_injective (hcoe.trans (dartsLA1 0 V E hfan).symm)
    exact hHeq ▸ hD.1
  · rw [hcoe, hnode, hfaceOrb y]; exact (horb y (hcoe ▸ hy)).symm

theorem localFan_p2_iff_localFan_p3 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} :
    localFan_p2 V E FF ↔ localFan_p3 V E FF := Iff.rfl

theorem localFan_p2.of_localFan_p3 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p3 V E FF) : localFan_p2 V E FF := h

theorem localFan_p3.of_localFan_p2 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) : localFan_p3 V E FF := h

theorem localFan_p2.of_LocalFan {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hno : dartsOfHyp_p3 E V = dart1OfFan V E) :
    localFan_p2 V E FF :=
  localFan_p3.of_LocalFan h hno

theorem localFan_p3.of_LocalFan_noIso {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) : localFan_p3 V E FF :=
  localFan_p3.of_LocalFan h (hno_of_no_isolated hedge)

theorem localFan_p2.of_LocalFan_noIso {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) : localFan_p2 V E FF :=
  localFan_p2.of_LocalFan h (hno_of_no_isolated hedge)

theorem localFanEquiv_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} :
    LocalFan V E FF ↔ localFan_p3 V E FF := by
  constructor
  · rintro ⟨hfan, x0, hx0, hFF0, hD0, h2reg⟩
    refine localFan_p3.of_LocalFan ⟨hfan, x0, hx0, hFF0, hD0, h2reg⟩ (hno_of_no_isolated fun u hu => ?_)
    have h2 := h2reg u hu
    exact Set.ne_empty_iff_nonempty.mp fun hE : ee u E = ∅ => by rw [hE, Set.ncard_empty] at h2; omega
  · intro h3
    refine LocalFan.of_localFan_p3 h3 (hno_of_no_isolated fun u hu => ?_)
    have h2 := localFanLA3TwoNbr_p35 h3 u hu
    exact Set.ne_empty_iff_nonempty.mp fun hE : EE_p3 u E = ∅ => by rw [hE, Set.ncard_empty] at h2; omega

/-! ## §9 `_p4`-consumer corollaries -/

theorem face_p4_eq_orbitMap
    (H : @Hypermap (V3 × V3) (fun a b => instDecidableEqProd a b))
    (p : V3 × V3)
    (hp : p ∈ (@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b) H :
      Finset (V3 × V3))) :
    face_p4 H p =
      orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b) H) p := by
  ext y; refine ⟨fun ⟨_, n, hn⟩ => ⟨n, hn⟩, fun ⟨n, hn⟩ => ⟨?_, n, hn⟩⟩
  rw [← hn]
  exact Finset.mem_coe.mp
    ((@Hypermap.faceMap_permutes (V3 × V3) (fun a b => instDecidableEqProd a b) H).pow_apply_mem n hp)

theorem dih2k_p4_iff_Dih2k
    (H : @Hypermap (V3 × V3) (fun a b => instDecidableEqProd a b)) (k : ℕ) :
    dih2k_p4 H k ↔ @Dih2k (V3 × V3) (fun a b => instDecidableEqProd a b) H k := by
  constructor <;> rintro ⟨hcard, horb, hof, hoe, hon⟩
  · exact ⟨hcard, fun d hd => by rw [← face_p4_eq_orbitMap H d hd]; exact (horb d hd).symm,
      (hasOrders_iff_hasOrders_p4 _ _).mpr hof, (hasOrders_iff_hasOrders_p4 _ _).mpr hoe,
      (hasOrders_iff_hasOrders_p4 _ _).mpr hon⟩
  · exact ⟨hcard, fun p hp => by rw [face_p4_eq_orbitMap H p hp]; exact (horb p hp).symm,
      (hasOrders_iff_hasOrders_p4 _ _).mp hof, (hasOrders_iff_hasOrders_p4 _ _).mp hoe,
      (hasOrders_iff_hasOrders_p4 _ _).mp hon⟩

theorem hyp_p4_of_fan {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    hyp_p4 x V E = Fan.hypermapOfFan x V E hfan := by
  simp [hyp_p4, hfan]

theorem localFan_p4_of_LocalFan {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) : localFan_p4 V E FF := by
  obtain ⟨hfan, x, hx, hFF, hD, _⟩ := h
  rw [localFan_p4]; refine ⟨hfan, ⟨x, ?_, ?_⟩, ?_⟩
  · rw [hyp_p4_of_fan hfan]; exact hx
  · rw [hyp_p4_of_fan hfan, hFF]
    exact (face_p4_eq_orbitMap (Fan.hypermapOfFan 0 V E hfan) x hx).symm
  · rw [hyp_p4_of_fan hfan]
    exact (dih2k_p4_iff_Dih2k (Fan.hypermapOfFan 0 V E hfan) FF.ncard).mpr hD

end Kepler.Text
end
