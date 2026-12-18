module

public import Kepler.Text.Fan.Polytope
public import Kepler.Statement
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Periodic Cell-Cluster Model (`TARJJUW`, `OXLZLEZ1`, `OXLZLEZ2`)

Defines the periodic cell-cluster model `CcV11` and `weakly_saturated`, proves the
periodicity toolkit (`periodic_nk`, `periodic_mod`, `MOD_INJ1_ALT`, `periodic_sum`),
and establishes the main estimate `GRHIDFA_concl` (Flyspeck `OXLZLEZ2`).
-/

set_option autoImplicit false

namespace Kepler.Text

open Kepler.Geom Set Classical
open scoped BigOperators

/-! ## Section 1: Public Definitions (`TARJJUW` / `OXLZLEZ1`) -/

/-- HOL `weakly_saturated` (`TARJJUW.hl:21-25`). -/
def weakly_saturated (V : Set V3) (r r' : ℝ) : Prop :=
  ∀ v : V3, 2 ≤ dist (0 : V3) v → dist (0 : V3) v ≤ r' →
    ∃ u : V3, u ∈ V ∧ u ≠ 0 ∧ dist u v < r

/-- HOL `cc_eps` (`OXLZLEZ1.hl:23`). -/
def cc_eps : ℝ := 0.0057

/-- Flyspeck constant `a_spine5` (`sphere.hl:632`). -/
def a_spine5 : ℝ := 0.0560305

/-- Flyspeck constant `b_spine5` (`sphere.hl:634`). -/
def b_spine5 : ℝ := -0.0445813

/-- HOL type `cc_v11` (`OXLZLEZ1.hl:25-27`). -/
structure CcV11 where
  ccReals : List (ℕ → ℝ)
  ccBools : List (ℕ → Prop)
  ccCard : ℕ

def pair_of_cc_v11 (cc : CcV11) : List (ℕ → ℝ) × (List (ℕ → Prop) × ℕ) :=
  (cc.ccReals, cc.ccBools, cc.ccCard)

def cc_real_v11 (cc : CcV11) : List (ℕ → ℝ) := (pair_of_cc_v11 cc).1
def cc_bool_v11 (cc : CcV11) : List (ℕ → Prop) := (pair_of_cc_v11 cc).2.1
def cc_card_v11 (cc : CcV11) : ℕ := (pair_of_cc_v11 cc).2.2

def cc_azim_v11 (cc : CcV11) (i : ℕ) : ℝ := (cc_real_v11 cc).getD 0 (fun _ => 0) i
def cc_gg_v11 (cc : CcV11) (i : ℕ) : ℝ := (cc_real_v11 cc).getD 1 (fun _ => 0) i
def cc_gg3a_v11 (cc : CcV11) (i : ℕ) : ℝ := (cc_real_v11 cc).getD 2 (fun _ => 0) i
def cc_gg3b_v11 (cc : CcV11) (i : ℕ) : ℝ := (cc_real_v11 cc).getD 3 (fun _ => 0) i

def cc_subcrit_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 0 (fun _ => False) i
def cc_crit_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 1 (fun _ => False) i
def cc_supercrit_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 2 (fun _ => False) i
def cc_small_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 3 (fun _ => False) i
def cc_small_eta_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 4 (fun _ => False) i
def cc_4cell_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 5 (fun _ => False) i

def cc_hassmall_v11 (cc : CcV11) (i : ℕ) : Prop :=
  cc_small_v11 cc i ∧ cc_small_v11 cc (i + 1)

def cc_qu_v11 (cc : CcV11) (i : ℕ) : Prop :=
  cc_hassmall_v11 cc i ∧ cc_4cell_v11 cc i ∧ cc_subcrit_v11 cc i

def cc_qx_v11 (cc : CcV11) (i : ℕ) : Prop := cc_4cell_v11 cc i ∧ ¬cc_qu_v11 cc i
def cc_qy_v11 (cc : CcV11) (i : ℕ) : Prop := ¬cc_4cell_v11 cc i

/-- HOL `periodic` (`OXLZLEZ1.hl:59`). -/
def periodic {α : Type*} (f : ℕ → α) (n : ℕ) : Prop := ∀ i, f (i + n) = f i

def cc_bool_model_v11 (cc : CcV11) : Prop :=
  cc_card_v11 cc ≠ 0 ∧
  periodic (cc_subcrit_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_crit_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_supercrit_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_small_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_small_eta_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_4cell_v11 cc) (cc_card_v11 cc) ∧
  (∀ i, ¬(cc_crit_v11 cc i ∧ cc_supercrit_v11 cc i)) ∧
  (∀ i, ¬(cc_crit_v11 cc i ∧ cc_subcrit_v11 cc i)) ∧
  (∀ i, ¬(cc_supercrit_v11 cc i ∧ cc_subcrit_v11 cc i)) ∧
  (∀ i, cc_4cell_v11 cc i → cc_crit_v11 cc i ∨ cc_subcrit_v11 cc i ∨ cc_supercrit_v11 cc i) ∧
  (∀ i, cc_small_eta_v11 cc i → cc_small_v11 cc i)

def cc_bool_prep_v11 (cc : CcV11) : Prop := ∀ i, cc_qy_v11 cc i → ¬cc_qy_v11 cc (i + 1)

def cc_real_model_v11 (cc : CcV11) : Prop :=
  periodic (cc_azim_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_gg_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_gg3a_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_gg3b_v11 cc) (cc_card_v11 cc) ∧
  (∀ i, (0.606 : ℝ) ≤ cc_azim_v11 cc i) ∧
  (∀ i, cc_4cell_v11 cc i → cc_azim_v11 cc i < 2.8) ∧
  (∑ i ∈ Finset.Icc 0 (cc_card_v11 cc - 1), cc_azim_v11 cc i = 2 * Real.pi) ∧
  ((cc_card_v11 cc = 4 ∧ ∃ i, cc_4cell_v11 cc i ∧ cc_crit_v11 cc i ∧
      cc_qu_v11 cc (i + 1) ∧ cc_qu_v11 cc (i + 2) ∧ cc_qu_v11 cc (i + 3)) →
    (0 : ℝ) ≤ ∑ i ∈ Finset.Icc 0 (cc_card_v11 cc - 1), cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i → -cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i ∧ ¬cc_small_eta_v11 cc i → cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i ∧ ¬cc_small_eta_v11 cc (i + 1) → cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i ∧ cc_qy_v11 cc (i + 1) →
    (0 : ℝ) ≤ cc_gg_v11 cc i + cc_gg3a_v11 cc (i + 1)) ∧
  (∀ i, cc_qu_v11 cc (i + 1) ∧ cc_qy_v11 cc i →
    (0 : ℝ) ≤ cc_gg3b_v11 cc i + cc_gg_v11 cc (i + 1)) ∧
  (∀ i, cc_4cell_v11 cc i → a_spine5 + b_spine5 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i → (-0.0659 : ℝ) + 0.042 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i → (-0.0142852 : ℝ) + 0.00609451 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i → (0.161517 : ℝ) - 0.119482 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i → (0 : ℝ) ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ 2.3 < cc_azim_v11 cc i → cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_hassmall_v11 cc i ∧ cc_qy_v11 cc (i + 1) →
    cc_eps ≤ cc_gg_v11 cc i + cc_gg3a_v11 cc (i + 1)) ∧
  (∀ i, cc_qx_v11 cc (i + 1) ∧ cc_hassmall_v11 cc (i + 1) ∧ cc_qy_v11 cc i →
    cc_eps ≤ cc_gg3b_v11 cc i + cc_gg_v11 cc (i + 1)) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_small_v11 cc i ∧ ¬cc_small_v11 cc (i + 1) →
    cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_small_v11 cc (i + 1) ∧ ¬cc_small_v11 cc i →
    cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_hassmall_v11 cc i →
    (0.213849 : ℝ) - 0.119482 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_hassmall_v11 cc i ∧ cc_supercrit_v11 cc i →
    (0.00457511 : ℝ) + 0.00609451 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i → cc_gg3a_v11 cc i + cc_gg3b_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i → (0 : ℝ) ≤ cc_gg3a_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i → (0 : ℝ) ≤ cc_gg3b_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i → (0.008 : ℝ) * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i ∧ cc_small_eta_v11 cc i ∧ ¬cc_small_eta_v11 cc (i + 1) ∧
    cc_azim_v11 cc i < 1.074 → a_spine5 + b_spine5 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i ∧ ¬cc_small_eta_v11 cc i ∧ cc_small_eta_v11 cc (i + 1) ∧
    cc_azim_v11 cc i < 1.074 → a_spine5 + b_spine5 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i ∧ cc_small_eta_v11 cc i ∧ cc_small_eta_v11 cc (i + 1) →
    a_spine5 + b_spine5 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i ∧ cc_small_eta_v11 cc i ∧ cc_small_eta_v11 cc (i + 1) ∧
    (1.946 : ℝ) ≤ cc_azim_v11 cc i ∧ cc_azim_v11 cc i ≤ 2.089 →
    (3 : ℝ) * cc_eps ≤ cc_gg_v11 cc i)

/-! ## Section 2: Periodicity Toolkit -/

theorem periodic_nk {α : Type*} {f : ℕ → α} {n : ℕ} (h : periodic f n) (_hn : 0 < n)
    (i k : ℕ) : f (i + k * n) = f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc]; exact (h (i + k * n)).trans ih

theorem periodic_mod {α : Type*} {f : ℕ → α} {n : ℕ} (h : periodic f n) (hn : n ≠ 0)
    (m : ℕ) : f m = f (m % n) := by
  have h2 : m % n + m / n * n = m := by rw [Nat.mul_comm]; exact Nat.mod_add_div m n
  calc f m = f (m % n + m / n * n) := by rw [h2]
    _ = f (m % n) := periodic_nk h (Nat.pos_of_ne_zero hn) (m % n) (m / n)

theorem MOD_INJ1_ALT {k n : ℕ} (hn : n ≠ 0) (hk : k < n) (hk0 : k ≠ 0) (x : ℕ) :
    x % n ≠ (x + k) % n := by
  intro h
  have hxm : x % n < n := Nat.mod_lt x (Nat.pos_of_ne_zero hn)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hk] at h
  rcases Nat.lt_or_ge (x % n + k) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hsplit : x % n + k = (x % n + k - n) + n := by omega
    rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x % n + k - n < n)] at h
    exact hk0 (by omega)

theorem periodic_sum {f : ℕ → ℝ} {n : ℕ} (h : periodic f n) (hn : n ≠ 0) (i : ℕ) :
    ∑ x ∈ Finset.Icc i (n - 1 + i), f x = ∑ x ∈ Finset.range n, f x := by
  induction i with
  | zero => rw [Nat.add_zero, ← Nat.range_eq_Icc_zero_sub_one n hn]
  | succ i ih =>
    have heq : n - 1 + (i + 1) = n + i := by omega
    rw [heq]
    have hIcc : Finset.Icc i (n + i) = insert i (Finset.Icc (i + 1) (n + i)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit : ∑ x ∈ Finset.Icc i (n + i), f x =
        f i + ∑ x ∈ Finset.Icc (i + 1) (n + i), f x := by
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hA : ∑ x ∈ Finset.Icc i (n + i), f x =
        ∑ x ∈ Finset.Icc i (n - 1 + i), f x + f (n + i) := by
      have heq2 : n - 1 + i + 1 = n + i := by omega
      rw [← heq2]; exact Finset.sum_Icc_succ_top (show i ≤ n - 1 + i + 1 by omega) f
    have hper : f (n + i) = f i := by rw [Nat.add_comm]; exact h i
    linarith

/-! ## Section 3: Direct Proof of `GRHIDFA_concl` (HOL `OXLZLEZ2`) -/

private lemma periodic_sum_shift {f : ℕ → ℝ} {n : ℕ} (h : periodic f n) (hn : n ≠ 0) (k : ℕ) :
    ∑ i ∈ Finset.range n, f (k + i) = ∑ i ∈ Finset.range n, f i := by
  rw [← periodic_sum h hn k]
  refine Finset.sum_bij (fun i _ => k + i)
    (fun i hi => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
    (fun _ _ _ _ heq => by omega)
    (fun y hy => ⟨y - k, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hy; omega),
      by have := Finset.mem_Icc.mp hy; omega⟩)
    (fun _ _ => rfl)

private lemma sum_range_3 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 3, f i = f 0 + f 1 + f 2 := by simp [Finset.sum_range_succ]

private lemma sum_range_4 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 4, f i = f 0 + f 1 + f 2 + f 3 := by simp [Finset.sum_range_succ]

private lemma sum_range_5 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by simp [Finset.sum_range_succ]

private lemma pi_two_bounds : (6.283184 : ℝ) < 2 * Real.pi ∧ 2 * Real.pi < 6.283186 :=
  ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6]⟩

private lemma periodic_qu {cc : CcV11} (hb : cc_bool_model_v11 cc) :
    periodic (cc_qu_v11 cc) (cc_card_v11 cc) := fun i => by
  obtain ⟨_, hp_sub, _, _, hp_sm, _, hp_c4, _⟩ := hb
  change ((cc_small_v11 cc (i + cc_card_v11 cc) ∧ cc_small_v11 cc (i + cc_card_v11 cc + 1)) ∧
      cc_4cell_v11 cc (i + cc_card_v11 cc) ∧ cc_subcrit_v11 cc (i + cc_card_v11 cc)) =
    ((cc_small_v11 cc i ∧ cc_small_v11 cc (i + 1)) ∧ cc_4cell_v11 cc i ∧ cc_subcrit_v11 cc i)
  rw [Nat.add_right_comm, hp_sm i, hp_sm (i + 1), hp_c4 i, hp_sub i]

private lemma periodic_qx {cc : CcV11} (hb : cc_bool_model_v11 cc) :
    periodic (cc_qx_v11 cc) (cc_card_v11 cc) := fun i => by
  have hp_qu := periodic_qu hb
  change (cc_4cell_v11 cc (i + cc_card_v11 cc) ∧ ¬cc_qu_v11 cc (i + cc_card_v11 cc)) =
    (cc_4cell_v11 cc i ∧ ¬cc_qu_v11 cc i)
  rw [hb.2.2.2.2.2.2.1 i, hp_qu i]

private lemma filter_singleton_off {P : ℕ → Prop} [DecidablePred P] {n : ℕ} (hn0 : n ≠ 0)
    (hpP : periodic P n) {k : ℕ} (hk : k ∈ (Finset.range n).filter P)
    (hcard : ((Finset.range n).filter P).card = 1) {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    ¬P (k + d) := by
  have hS_eq : (Finset.range n).filter P = {k} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hk, fun x hx => by
      by_contra hne
      have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hk⟩)
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at hle; omega⟩
  intro hPkd
  have hmem : (k + d) % n ∈ (Finset.range n).filter P := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)),
     by rw [← periodic_mod hpP hn0]; exact hPkd⟩
  rw [hS_eq, Finset.mem_singleton] at hmem
  have hklt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  exact MOD_INJ1_ALT hn0 hdn (by omega) k (by rw [Nat.mod_eq_of_lt hklt]; exact hmem.symm)

private lemma filter_not_empty_all {P : ℕ → Prop} [DecidablePred P] {n : ℕ} (hn0 : n ≠ 0)
    (hpP : periodic (fun i => ¬P i) n)
    (h0 : ((Finset.range n).filter (fun i => ¬P i)).card = 0) (i : ℕ) : P i := by
  by_contra hni
  have hmem : i % n ∈ (Finset.range n).filter (fun i => ¬P i) := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)),
     by rw [← periodic_mod hpP hn0]; exact hni⟩
  have := Finset.card_pos.mpr ⟨i % n, hmem⟩; omega

private lemma cc_right_eps {cc : CcV11} (hr : cc_real_model_v11 cc) (k : ℕ)
    (hy : cc_qy_v11 cc k) (hc4 : cc_4cell_v11 cc (k + 1)) (hsm2 : cc_small_v11 cc (k + 2))
    (hnsme1 : ¬cc_small_eta_v11 cc (k + 1)) :
    cc_eps ≤ cc_gg3b_v11 cc k + cc_gg_v11 cc (k + 1) := by
  by_cases hqu1 : cc_qu_v11 cc (k + 1)
  · linarith [hr.2.2.2.2.2.2.2.2.2.1 (k + 1) ⟨hqu1, hnsme1⟩, hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hy]
  · have hqx1 : cc_qx_v11 cc (k + 1) := ⟨hc4, hqu1⟩
    by_cases hsm1 : cc_small_v11 cc (k + 1)
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ⟨hqx1, ⟨hsm1, hsm2⟩, hy⟩
    · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) ⟨hqx1, hsm2, hsm1⟩,
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hy]

private lemma cc_left_eps {cc : CcV11} (hr : cc_real_model_v11 cc) (j : ℕ)
    (hc4 : cc_4cell_v11 cc j) (hy : cc_qy_v11 cc (j + 1)) (hsm0 : cc_small_v11 cc j)
    (hnsme1 : ¬cc_small_eta_v11 cc (j + 1)) :
    cc_eps ≤ cc_gg_v11 cc j + cc_gg3a_v11 cc (j + 1) := by
  by_cases hqu0 : cc_qu_v11 cc j
  · linarith [hr.2.2.2.2.2.2.2.2.2.2.1 j ⟨hqu0, hnsme1⟩,
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (j + 1) hy]
  · have hqx0 : cc_qx_v11 cc j := ⟨hc4, hqu0⟩
    by_cases hsm1 : cc_small_v11 cc (j + 1)
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j ⟨hqx0, ⟨hsm0, hsm1⟩, hy⟩
    · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j ⟨hqx0, hsm0, hsm1⟩,
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (j + 1) hy]

private lemma cc_isolated_qu (cc : CcV11) (hb : cc_bool_model_v11 cc) (hp : cc_bool_prep_v11 cc)
    (hr : cc_real_model_v11 cc) (hsum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_gg_v11 cc i < 0) :
    ∃ i0, cc_qu_v11 cc i0 ∧ cc_gg_v11 cc i0 < 0 ∧
      cc_4cell_v11 cc (i0 + 1) ∧ cc_4cell_v11 cc (i0 + cc_card_v11 cc - 1) := by
  classical
  set n := cc_card_v11 cc
  have hn0 := hb.1
  have hp_qy : periodic (cc_qy_v11 cc) n := fun i => congrArg Not (hb.2.2.2.2.2.2.1 i)
  have hp_qu := periodic_qu hb
  let chg : ℕ → ℝ := fun i =>
    if cc_qy_v11 cc i then cc_gg_v11 cc i - cc_gg3a_v11 cc i - cc_gg3b_v11 cc i
    else cc_gg_v11 cc i + (if cc_qy_v11 cc (i + 1) then cc_gg3a_v11 cc (i + 1) else 0) +
      (if cc_qy_v11 cc (i + n - 1) then cc_gg3b_v11 cc (i + n - 1) else 0)
  have hchg_sum : ∑ i ∈ Finset.range n, chg i = ∑ i ∈ Finset.range n, cc_gg_v11 cc i := by
    let fA : ℕ → ℝ := fun i => if cc_qy_v11 cc i then cc_gg3a_v11 cc i else 0
    let fB : ℕ → ℝ := fun i => if cc_qy_v11 cc i then cc_gg3b_v11 cc i else 0
    have hp_fA : periodic fA n := fun i => by simp only [fA, hp_qy i]; split_ifs <;> [exact hr.2.2.1 i; rfl]
    have hp_fB : periodic fB n := fun i => by simp only [fB, hp_qy i]; split_ifs <;> [exact hr.2.2.2.1 i; rfl]
    have hterm : ∀ i, chg i = cc_gg_v11 cc i + fA (i + 1) - fA i + fB (i + n - 1) - fB i := by
      intro i
      by_cases hy : cc_qy_v11 cc i
      · have hy1 : ¬cc_qy_v11 cc (i + 1) := hp i hy
        have hyp : ¬cc_qy_v11 cc (i + n - 1) := fun h => hp (i + n - 1) h (by
          have : i + n - 1 + 1 = i + n := by omega
          show cc_qy_v11 cc (i + n - 1 + 1)
          rw [this, hp_qy i]; exact hy)
        simp only [chg, fA, fB, hy, hy1, hyp, ↓reduceIte]; ring
      · simp only [chg, fA, fB, hy, ↓reduceIte]; ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA_eq : ∑ i ∈ Finset.range n, fA (i + 1) = ∑ i ∈ Finset.range n, fA i := by
      simpa only [add_comm _ 1] using periodic_sum_shift hp_fA hn0 1
    have hB_eq : ∑ i ∈ Finset.range n, fB (i + n - 1) = ∑ i ∈ Finset.range n, fB i := by
      have h1 : ∀ i, fB (i + n - 1) = fB ((n - 1) + i) := fun i => by congr 1; omega
      simp only [h1]; exact periodic_sum_shift hp_fB hn0 (n - 1)
    linarith
  have hex_neg : ∃ i0 ∈ Finset.range n, chg i0 < 0 := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonneg hall]
  obtain ⟨i0, _, hneg⟩ := hex_neg
  by_cases hy : cc_qy_v11 cc i0
  · simp only [chg, hy, ↓reduceIte] at hneg
    linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i0 hy]
  · simp only [chg, hy, ↓reduceIte] at hneg
    have h4 : cc_4cell_v11 cc i0 := by unfold cc_qy_v11 at hy; push Not at hy; exact hy
    have hqu : cc_qu_v11 cc i0 := by
      by_contra hnq
      have h1 : 0 ≤ (if cc_qy_v11 cc (i0 + 1) then cc_gg3a_v11 cc (i0 + 1) else 0) := by
        split <;> [exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ‹_›; exact le_rfl]
      have h2 : 0 ≤ (if cc_qy_v11 cc (i0 + n - 1) then cc_gg3b_v11 cc (i0 + n - 1) else 0) := by
        split <;> [exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ‹_›; exact le_rfl]
      linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i0 ⟨h4, hnq⟩]
    have hc4_next : cc_4cell_v11 cc (i0 + 1) := by
      by_contra hy1
      have h2 : 0 ≤ (if cc_qy_v11 cc (i0 + n - 1) then cc_gg3b_v11 cc (i0 + n - 1) else 0) := by
        split <;> [exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ‹_›; exact le_rfl]
      have hqy1 : cc_qy_v11 cc (i0 + 1) := hy1
      simp only [hqy1, ↓reduceIte] at hneg
      linarith [hr.2.2.2.2.2.2.2.2.2.2.2.1 i0 ⟨hqu, hqy1⟩]
    have hc4_prev : cc_4cell_v11 cc (i0 + n - 1) := by
      by_contra hyp
      have h1 : 0 ≤ (if cc_qy_v11 cc (i0 + 1) then cc_gg3a_v11 cc (i0 + 1) else 0) := by
        split <;> [exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ‹_›; exact le_rfl]
      have hqyp : cc_qy_v11 cc (i0 + n - 1) := hyp
      simp only [hqyp, ↓reduceIte] at hneg
      have hqu' : cc_qu_v11 cc (i0 + n - 1 + 1) := by
        rw [show i0 + n - 1 + 1 = i0 + n by omega, hp_qu i0]; exact hqu
      have hgg_eq : cc_gg_v11 cc (i0 + n - 1 + 1) = cc_gg_v11 cc i0 := by
        rw [show i0 + n - 1 + 1 = i0 + n by omega, hr.2.1 i0]
      linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.1 (i0 + n - 1) ⟨hqu', hqyp⟩]
    have hnqy1 : ¬cc_qy_v11 cc (i0 + 1) := not_not.mpr hc4_next
    have hnqyp : ¬cc_qy_v11 cc (i0 + n - 1) := not_not.mpr hc4_prev
    simp only [hnqy1, hnqyp, ↓reduceIte, add_zero] at hneg
    exact ⟨i0, hqu, hneg, hc4_next, hc4_prev⟩

private lemma cc_case_a (cc : CcV11) (hb : cc_bool_model_v11 cc) (hr : cc_real_model_v11 cc)
    (hn : cc_card_v11 cc = 5)
    (hSy : ((Finset.range (cc_card_v11 cc)).filter (cc_qy_v11 cc)).card = 1)
    (hsum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_gg_v11 cc i < 0)
    (haz_sum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_azim_v11 cc i = 2 * Real.pi)
    (hspine : ∀ (az_qy : ℝ), ∑ i ∈ (Finset.range (cc_card_v11 cc)).filter (cc_qy_v11 cc), cc_azim_v11 cc i = az_qy →
      4 * a_spine5 + b_spine5 * (2 * Real.pi) + (0.008 - b_spine5) * az_qy < 0) : False := by
  classical
  let n := cc_card_v11 cc
  have hn0 := hb.1
  have hp_qy : periodic (cc_qy_v11 cc) n := fun i => congrArg Not (hb.2.2.2.2.2.2.1 i)
  let Sy := (Finset.range n).filter (cc_qy_v11 cc)
  have hSy' : Sy.card = 1 := by convert hSy
  obtain ⟨k, hkSy⟩ := Finset.card_pos.mp (by omega : 0 < Sy.card)
  have hqy_k : cc_qy_v11 cc k := (Finset.mem_filter.mp hkSy).2
  have hc4_off : ∀ d, 1 ≤ d → d ≤ 4 → cc_4cell_v11 cc (k + d) := fun d hd1 hd4 => by
    by_contra hqy'
    exact filter_singleton_off hn0 hp_qy hkSy hSy hd1 (by omega) hqy'
  have h5gg := hsum
  rw [← periodic_sum_shift hr.2.1 hn0 k, hn, sum_range_5] at h5gg
  have h5az := haz_sum
  rw [← periodic_sum_shift hr.1 hn0 k, hn, sum_range_5] at h5az
  have hSy_eq : Sy = {k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hkSy, fun x hx => by
    by_contra hne
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hkSy⟩)
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at hle; omega⟩
  have hspine_k := hspine (cc_azim_v11 cc k) (by rw [show (Finset.range (cc_card_v11 cc)).filter (cc_qy_v11 cc) = Sy from rfl, hSy_eq, Finset.sum_singleton])
  have hpi := pi_two_bounds
  have haz_lt : cc_azim_v11 cc k < 1.074 := by
    by_contra hge; push Not at hge
    norm_num [a_spine5, b_spine5] at hspine_k
    nlinarith [hpi.2]
  have hno_sp : ¬(a_spine5 + b_spine5 * cc_azim_v11 cc k ≤ cc_gg_v11 cc k) := fun hsp0 => by
    have hsp := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h1' := hsp (k + 1) (hc4_off 1 (by omega) (by omega))
    have h2' := hsp (k + 2) (hc4_off 2 (by omega) (by omega))
    have h3' := hsp (k + 3) (hc4_off 3 (by omega) (by omega))
    have h4' := hsp (k + 4) (hc4_off 4 (by omega) (by omega))
    simp only [add_zero] at h5gg h5az
    norm_num [a_spine5, b_spine5] at hsp0 h1' h2' h3' h4'
    linarith [hpi.2]
  have hnsme0 : ¬cc_small_eta_v11 cc k := fun h0' => hno_sp (by
    by_cases h1' : cc_small_eta_v11 cc (k + 1)
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ⟨hqy_k, h0', h1'⟩
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ⟨hqy_k, h0', h1', haz_lt⟩)
  have hnsme1 : ¬cc_small_eta_v11 cc (k + 1) := fun h1' => hno_sp
    (hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ⟨hqy_k, hnsme0, h1', haz_lt⟩)
  have hqy_k5 : cc_qy_v11 cc (k + 4 + 1) := by rw [show k + 4 + 1 = k + n by omega, hp_qy k]; exact hqy_k
  have hnsme5 : ¬cc_small_eta_v11 cc (k + 4 + 1) := by
    rw [show k + 4 + 1 = k + n by omega, hb.2.2.2.2.2.1 k]; exact hnsme0
  have hg3a5 : cc_gg3a_v11 cc (k + 4 + 1) = cc_gg3a_v11 cc k := by
    rw [show k + 4 + 1 = k + n by omega, hr.2.2.1 k]
  have h3ab := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k
  have h3a_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k
  have h3b_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k
  have hgg1_nn : 0 ≤ cc_gg3b_v11 cc k + cc_gg_v11 cc (k + 1) := by
    by_cases hq : cc_qu_v11 cc (k + 1)
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.1 k ⟨hq, hqy_k⟩
    · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) ⟨hc4_off 1 (by omega) (by omega), hq⟩]
  have hgg4_nn : 0 ≤ cc_gg_v11 cc (k + 4) + cc_gg3a_v11 cc k := by
    by_cases hq : cc_qu_v11 cc (k + 4)
    · rw [← hg3a5]; exact hr.2.2.2.2.2.2.2.2.2.2.2.1 (k + 4) ⟨hq, hqy_k5⟩
    · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 4) ⟨hc4_off 4 (by omega) (by omega), hq⟩]
  have hqu_lo := hr.2.2.2.2.2.2.2.2.1
  have hqx_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [add_zero] at h5gg
  by_cases hq2 : cc_qu_v11 cc (k + 2) <;> by_cases hq3 : cc_qu_v11 cc (k + 3)
  · have hR := cc_right_eps hr k hqy_k (hc4_off 1 (by omega) (by omega)) hq2.1.1 hnsme1
    have hL := cc_left_eps hr (k + 4) (hc4_off 4 (by omega) (by omega)) hqy_k5 hq3.1.2 hnsme5
    rw [hg3a5] at hL; linarith [hqu_lo (k + 2) hq2, hqu_lo (k + 3) hq3]
  · have hR := cc_right_eps hr k hqy_k (hc4_off 1 (by omega) (by omega)) hq2.1.1 hnsme1
    linarith [hqu_lo (k + 2) hq2, hqx_nn (k + 3) ⟨hc4_off 3 (by omega) (by omega), hq3⟩]
  · have hL := cc_left_eps hr (k + 4) (hc4_off 4 (by omega) (by omega)) hqy_k5 hq3.1.2 hnsme5
    rw [hg3a5] at hL
    linarith [hqx_nn (k + 2) ⟨hc4_off 2 (by omega) (by omega), hq2⟩, hqu_lo (k + 3) hq3]
  · linarith [hqx_nn (k + 2) ⟨hc4_off 2 (by omega) (by omega), hq2⟩,
      hqx_nn (k + 3) ⟨hc4_off 3 (by omega) (by omega), hq3⟩]

private lemma cc_case_b (cc : CcV11) (hb : cc_bool_model_v11 cc) (hr : cc_real_model_v11 cc)
    (hn : cc_card_v11 cc = 4)
    (hSy : ((Finset.range (cc_card_v11 cc)).filter (cc_qy_v11 cc)).card = 1)
    (hsum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_gg_v11 cc i < 0)
    (haz_sum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_azim_v11 cc i = 2 * Real.pi) : False := by
  classical
  let n := cc_card_v11 cc
  have hn0 := hb.1
  have hp_qy : periodic (cc_qy_v11 cc) n := fun i => congrArg Not (hb.2.2.2.2.2.2.1 i)
  let Sy := (Finset.range n).filter (cc_qy_v11 cc)
  have hSy' : Sy.card = 1 := by convert hSy
  obtain ⟨k, hkSy⟩ := Finset.card_pos.mp (by omega : 0 < Sy.card)
  have hqy_k : cc_qy_v11 cc k := (Finset.mem_filter.mp hkSy).2
  have hc4_off : ∀ d, 1 ≤ d → d ≤ 3 → cc_4cell_v11 cc (k + d) := fun d hd1 hd3 => by
    by_contra hqy'
    exact filter_singleton_off hn0 hp_qy hkSy hSy hd1 (by omega) hqy'
  have h4gg := hsum; rw [← periodic_sum_shift hr.2.1 hn0 k, hn, sum_range_4] at h4gg
  have h4az := haz_sum; rw [← periodic_sum_shift hr.1 hn0 k, hn, sum_range_4] at h4az
  simp only [add_zero] at h4gg h4az
  have hqy_k4 : cc_qy_v11 cc (k + 3 + 1) := by rw [show k + 3 + 1 = k + n by omega, hp_qy k]; exact hqy_k
  have hg3a4 : cc_gg3a_v11 cc (k + 3 + 1) = cc_gg3a_v11 cc k := by
    rw [show k + 3 + 1 = k + n by omega, hr.2.2.1 k]
  have h3ab := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k
  have h3a_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k
  have h3b_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k
  have hqx_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqu_lo := hr.2.2.2.2.2.2.2.2.1
  have hgg1_nn : 0 ≤ cc_gg3b_v11 cc k + cc_gg_v11 cc (k + 1) := by
    by_cases hq : cc_qu_v11 cc (k + 1)
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.1 k ⟨hq, hqy_k⟩
    · linarith [hqx_nn (k + 1) ⟨hc4_off 1 (by omega) (by omega), hq⟩]
  have hgg3_nn : 0 ≤ cc_gg_v11 cc (k + 3) + cc_gg3a_v11 cc k := by
    by_cases hq : cc_qu_v11 cc (k + 3)
    · rw [← hg3a4]; exact hr.2.2.2.2.2.2.2.2.2.2.2.1 (k + 3) ⟨hq, hqy_k4⟩
    · linarith [hqx_nn (k + 3) ⟨hc4_off 3 (by omega) (by omega), hq⟩]
  have hq2 : cc_qu_v11 cc (k + 2) := by
    by_contra hnq; linarith [hqx_nn (k + 2) ⟨hc4_off 2 (by omega) (by omega), hnq⟩]
  have hsme1 : cc_small_eta_v11 cc (k + 1) := by
    by_contra hnsme1
    have hR := cc_right_eps hr k hqy_k (hc4_off 1 (by omega) (by omega)) hq2.1.1 hnsme1
    linarith [hqu_lo (k + 2) hq2]
  have hsme0 : cc_small_eta_v11 cc k := by
    by_contra hnsme0
    have hnsme4 : ¬cc_small_eta_v11 cc (k + 3 + 1) := by
      rw [show k + 3 + 1 = k + n by omega, hb.2.2.2.2.2.1 k]; exact hnsme0
    have hL := cc_left_eps hr (k + 3) (hc4_off 3 (by omega) (by omega)) hqy_k4 hq2.1.2 hnsme4
    rw [hg3a4] at hL; linarith [hqu_lo (k + 2) hq2]
  have hq1 : cc_qu_v11 cc (k + 1) := by
    by_contra hnq1
    have hR := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
      ⟨⟨hc4_off 1 (by omega) (by omega), hnq1⟩, ⟨hb.2.2.2.2.2.2.2.2.2.2.2 _ hsme1, hq2.1.1⟩, hqy_k⟩
    linarith [hqu_lo (k + 2) hq2]
  have hq3 : cc_qu_v11 cc (k + 3) := by
    by_contra hnq3
    have hsm4 : cc_small_v11 cc (k + 3 + 1) := by
      rw [show k + 3 + 1 = k + n by omega, hb.2.2.2.2.1 k]; exact hb.2.2.2.2.2.2.2.2.2.2.2 _ hsme0
    have hL := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 3)
      ⟨⟨hc4_off 3 (by omega) (by omega), hnq3⟩, ⟨hq2.1.2, hsm4⟩, hqy_k4⟩
    rw [hg3a4] at hL; linarith [hqu_lo (k + 2) hq2]
  have hpi := pi_two_bounds
  by_cases hlt1 : cc_azim_v11 cc k < 1.946
  · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k,
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) hq1,
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 2) hq2,
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 3) hq3, hpi.1]
  · by_cases hgt2 : 2.089 < cc_azim_v11 cc k
    · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hqy_k,
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) hq1,
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 2) hq2,
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 3) hq3, hpi.2]
    · push Not at hlt1 hgt2
      linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k
        ⟨hqy_k, hsme0, hsme1, hlt1, hgt2⟩, hqu_lo (k + 1) hq1, hqu_lo (k + 2) hq2, hqu_lo (k + 3) hq3]

private lemma cc_case_c (cc : CcV11) (hb : cc_bool_model_v11 cc) (hr : cc_real_model_v11 cc)
    (hn : cc_card_v11 cc = 4)
    (hSy0 : ((Finset.range (cc_card_v11 cc)).filter (cc_qy_v11 cc)).card = 0)
    (hsum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_gg_v11 cc i < 0)
    (haz_sum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_azim_v11 cc i = 2 * Real.pi)
    (hsum_icc : ∑ i ∈ Finset.Icc 0 (cc_card_v11 cc - 1), cc_gg_v11 cc i < 0) : False := by
  classical
  let n := cc_card_v11 cc
  have hn0 := hb.1
  have hp_qy : periodic (cc_qy_v11 cc) n := fun i => congrArg Not (hb.2.2.2.2.2.2.1 i)
  have hall_c4 : ∀ i, cc_4cell_v11 cc i := filter_not_empty_all hn0 hp_qy
    (by rw [show (Finset.range n).filter (fun i => ¬cc_4cell_v11 cc i) =
      (Finset.range (cc_card_v11 cc)).filter (cc_qy_v11 cc) from by ext; simp [cc_qy_v11, n]]; exact hSy0)
  have hqx_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqu_lo := hr.2.2.2.2.2.2.2.2.1
  have hall_sm : ∀ i, cc_small_v11 cc i := by
    intro j; by_contra hnsm
    have h4gg := hsum; rw [← periodic_sum_shift hr.2.1 hn0 j, hn, sum_range_4] at h4gg
    simp only [add_zero] at h4gg
    have hnsm4 : ¬cc_small_v11 cc (j + 4) := by rw [← hn, hb.2.2.2.2.1 j]; exact hnsm
    have hqx0 : cc_qx_v11 cc j := ⟨hall_c4 j, fun h => hnsm h.1.1⟩
    have hqx3 : cc_qx_v11 cc (j + 3) := ⟨hall_c4 (j + 3), fun h => hnsm4 h.1.2⟩
    have hsm1 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsm0 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases hq1 : cc_qu_v11 cc (j + 1) <;> by_cases hq2 : cc_qu_v11 cc (j + 2)
    · linarith [hsm1 j ⟨hqx0, hq1.1.1, hnsm⟩, hsm0 (j + 3) ⟨hqx3, hq2.1.2, hnsm4⟩,
        hqu_lo (j + 1) hq1, hqu_lo (j + 2) hq2]
    · linarith [hsm1 j ⟨hqx0, hq1.1.1, hnsm⟩, hqx_nn (j + 3) hqx3,
        hqu_lo (j + 1) hq1, hqx_nn (j + 2) ⟨hall_c4 (j + 2), hq2⟩]
    · linarith [hqx_nn j hqx0, hsm0 (j + 3) ⟨hqx3, hq2.1.2, hnsm4⟩,
        hqx_nn (j + 1) ⟨hall_c4 (j + 1), hq1⟩, hqu_lo (j + 2) hq2]
    · linarith [hqx_nn j hqx0, hqx_nn (j + 3) hqx3,
        hqx_nn (j + 1) ⟨hall_c4 (j + 1), hq1⟩, hqx_nn (j + 2) ⟨hall_c4 (j + 2), hq2⟩]
  let Sx := (Finset.range n).filter (cc_qx_v11 cc)
  have hpi := pi_two_bounds
  by_cases hx0 : Sx.card = 0
  · have hqu_all : ∀ i < 4, cc_qu_v11 cc i := fun i hi => by
      by_contra hnq
      have hmem : i ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨hall_c4 i, hnq⟩⟩
      have := Finset.card_pos.mpr ⟨i, hmem⟩; omega
    have h4gg0 := hsum; rw [hn, sum_range_4] at h4gg0
    have h4az0 := haz_sum; rw [hn, sum_range_4] at h4az0
    have h042 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    linarith [h042 0 (hqu_all 0 (by omega)), h042 1 (hqu_all 1 (by omega)),
      h042 2 (hqu_all 2 (by omega)), h042 3 (hqu_all 3 (by omega)), hpi.1]
  · by_cases hx1 : Sx.card = 1
    · obtain ⟨k, hkSx⟩ := Finset.card_pos.mp (by omega : 0 < Sx.card)
      have hqx_k : cc_qx_v11 cc k := (Finset.mem_filter.mp hkSx).2
      have hqu_off : ∀ d, 1 ≤ d → d ≤ 3 → cc_qu_v11 cc (k + d) := fun d hd1 hd3 => by
        by_contra hnq
        exact filter_singleton_off hn0 (periodic_qx hb) hkSx hx1 hd1 (by omega) ⟨hall_c4 (k + d), hnq⟩
      rcases hb.2.2.2.2.2.2.2.2.2.2.1 k (hall_c4 k) with hcr | hsub | hsup
      · have hd := hr.2.2.2.2.2.2.2.1 ⟨hn, k, hall_c4 k, hcr, hqu_off 1 (by omega) (by omega),
          hqu_off 2 (by omega) (by omega), hqu_off 3 (by omega) (by omega)⟩
        linarith [hsum_icc]
      · exact hqx_k.2 ⟨⟨hall_sm k, hall_sm (k + 1)⟩, hall_c4 k, hsub⟩
      · have h4gg := hsum; rw [← periodic_sum_shift hr.2.1 hn0 k, hn, sum_range_4] at h4gg
        have h4az := haz_sum; rw [← periodic_sum_shift hr.1 hn0 k, hn, sum_range_4] at h4az
        simp only [add_zero] at h4gg h4az
        have h006 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
            ⟨hqx_k, ⟨hall_sm k, hall_sm (k + 1)⟩, hsup⟩,
          h006 (k + 1) (hqu_off 1 (by omega) (by omega)),
          h006 (k + 2) (hqu_off 2 (by omega) (by omega)),
          h006 (k + 3) (hqu_off 3 (by omega) (by omega)), hpi.1]
    · have hge2 : (2 : ℝ) ≤ (Sx.card : ℝ) := by exact_mod_cast (show 2 ≤ Sx.card by omega)
      have hbound : ∑ i ∈ Finset.range n, ((if cc_qx_v11 cc i then (0.213849 : ℝ) else 0.161517) -
          0.119482 * cc_azim_v11 cc i) ≤ ∑ i ∈ Finset.range n, cc_gg_v11 cc i := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hxi : cc_qx_v11 cc i
        · simp only [hxi, ↓reduceIte]
          exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i ⟨hxi, ⟨hall_sm i, hall_sm (i + 1)⟩⟩
        · simp only [hxi, ↓reduceIte]
          exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i
            (by unfold cc_qx_v11 at hxi; push Not at hxi; exact hxi (hall_c4 i))
      have hconst : ∑ i ∈ Finset.range n, (if cc_qx_v11 cc i then (0.213849 : ℝ) else 0.161517) =
          (0.161517 : ℝ) * (n : ℝ) + (0.213849 - 0.161517) * (Sx.card : ℝ) := by
        have h1 : ∀ i, (if cc_qx_v11 cc i then (0.213849 : ℝ) else 0.161517) =
            0.161517 + (if cc_qx_v11 cc i then (0.213849 - 0.161517 : ℝ) else 0) := fun i => by
          split <;> ring
        simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_filter, Sx]; ring
      have hn4r : (n : ℝ) = 4 := by exact_mod_cast hn
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hconst, haz_sum, hn4r] at hbound
      linarith [hpi.2, hge2]

private lemma cc_case_d (cc : CcV11) (hb : cc_bool_model_v11 cc) (hr : cc_real_model_v11 cc)
    (hn : cc_card_v11 cc = 3)
    (hSy0 : ((Finset.range (cc_card_v11 cc)).filter (cc_qy_v11 cc)).card = 0)
    (hsum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_gg_v11 cc i < 0)
    (haz_sum : ∑ i ∈ Finset.range (cc_card_v11 cc), cc_azim_v11 cc i = 2 * Real.pi) : False := by
  classical
  let n := cc_card_v11 cc
  have hn0 := hb.1
  have hp_qy : periodic (cc_qy_v11 cc) n := fun i => congrArg Not (hb.2.2.2.2.2.2.1 i)
  have hall_c4 : ∀ i, cc_4cell_v11 cc i := filter_not_empty_all hn0 hp_qy
    (by rw [show (Finset.range n).filter (fun i => ¬cc_4cell_v11 cc i) =
      (Finset.range (cc_card_v11 cc)).filter (cc_qy_v11 cc) from by ext; simp [cc_qy_v11, n]]; exact hSy0)
  have hqx_nn := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqu_lo := hr.2.2.2.2.2.2.2.2.1
  have h042 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h3gg := hsum; rw [hn, sum_range_3] at h3gg
  have h3az := haz_sum; rw [hn, sum_range_3] at h3az
  have hpi := pi_two_bounds
  have h_2qx_1qu : ∀ a b c, cc_qx_v11 cc a → cc_qx_v11 cc b → cc_qu_v11 cc c →
      cc_azim_v11 cc a + cc_azim_v11 cc b + cc_azim_v11 cc c = 2 * Real.pi →
      cc_gg_v11 cc a + cc_gg_v11 cc b + cc_gg_v11 cc c < 0 → False := by
    intro a b c hqa hqb hqc haz3 hgg3
    by_cases ha : 2.3 < cc_azim_v11 cc a
    · linarith [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ⟨hqa, ha⟩, hqx_nn b hqb, hqu_lo c hqc]
    · by_cases hb' : 2.3 < cc_azim_v11 cc b
      · linarith [hqx_nn a hqa, hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b ⟨hqb, hb'⟩, hqu_lo c hqc]
      · push Not at ha hb'
        linarith [hqx_nn a hqa, hqx_nn b hqb, h042 c hqc, hpi.1]
  have h_1qx_2qu : ∀ a b c, cc_qx_v11 cc a → cc_qu_v11 cc b → cc_qu_v11 cc c →
      cc_azim_v11 cc a + cc_azim_v11 cc b + cc_azim_v11 cc c = 2 * Real.pi →
      cc_gg_v11 cc a + cc_gg_v11 cc b + cc_gg_v11 cc c < 0 → False := fun a b c hqa hqb hqc haz3 hgg3 =>
    by linarith [hqx_nn a hqa, hr.2.2.2.2.2.1 a hqa.1, h042 b hqb, h042 c hqc, hpi.1]
  by_cases hq0 : cc_qu_v11 cc 0 <;> by_cases hq1 : cc_qu_v11 cc 1 <;> by_cases hq2 : cc_qu_v11 cc 2
  · linarith [h042 0 hq0, h042 1 hq1, h042 2 hq2, hpi.1]
  · exact h_1qx_2qu 2 0 1 ⟨hall_c4 2, hq2⟩ hq0 hq1 (by linarith) (by linarith)
  · exact h_1qx_2qu 1 0 2 ⟨hall_c4 1, hq1⟩ hq0 hq2 (by linarith) (by linarith)
  · exact h_2qx_1qu 1 2 0 ⟨hall_c4 1, hq1⟩ ⟨hall_c4 2, hq2⟩ hq0 (by linarith) (by linarith)
  · exact h_1qx_2qu 0 1 2 ⟨hall_c4 0, hq0⟩ hq1 hq2 (by linarith) (by linarith)
  · exact h_2qx_1qu 0 2 1 ⟨hall_c4 0, hq0⟩ ⟨hall_c4 2, hq2⟩ hq1 (by linarith) (by linarith)
  · exact h_2qx_1qu 0 1 2 ⟨hall_c4 0, hq0⟩ ⟨hall_c4 1, hq1⟩ hq2 (by linarith) (by linarith)
  · linarith [hqx_nn 0 ⟨hall_c4 0, hq0⟩, hqx_nn 1 ⟨hall_c4 1, hq1⟩, hqx_nn 2 ⟨hall_c4 2, hq2⟩]

/-- HOL `GRHIDFA_concl` (`OXLZLEZ1.hl:173-174`): a periodic cell-cluster model
cannot have negative total `cc_gg_v11`. -/
theorem GRHIDFA_concl (cc : CcV11) (hb : cc_bool_model_v11 cc) (hp : cc_bool_prep_v11 cc)
    (hr : cc_real_model_v11 cc)
    (hsum_icc : ∑ i ∈ Finset.Icc 0 (cc_card_v11 cc - 1), cc_gg_v11 cc i < (0 : ℝ)) :
    False := by
  classical
  let n := cc_card_v11 cc
  have hn0 := hb.1
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hIcc_eq : Finset.Icc 0 (n - 1) = Finset.range n := (Nat.range_eq_Icc_zero_sub_one n hn0).symm
  have hsum : ∑ i ∈ Finset.range n, cc_gg_v11 cc i < 0 := by rwa [← hIcc_eq]
  have haz_sum : ∑ i ∈ Finset.range n, cc_azim_v11 cc i = 2 * Real.pi := by
    rw [← hIcc_eq]; exact hr.2.2.2.2.2.2.1
  have hpi := pi_two_bounds
  obtain ⟨i0, hqu0, _, hc4_next0, hc4_prev0⟩ := cc_isolated_qu cc hb hp hr hsum
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hn12 : n = 1 ∨ n = 2 := by omega
    have h_az_hi := hr.2.2.2.2.2.1
    rcases hn12 with hn1 | hn2
    · dsimp only [n] at hn1
      have h1 := haz_sum; rw [← periodic_sum_shift hr.1 hn0 i0, hn1, Finset.sum_range_one, add_zero] at h1
      linarith [h_az_hi i0 hqu0.2.1, hpi.1]
    · dsimp only [n] at hn2
      have h1 := haz_sum
      rw [← periodic_sum_shift hr.1 hn0 i0, hn2, Finset.sum_range_succ, Finset.sum_range_one, add_zero] at h1
      linarith [h_az_hi i0 hqu0.2.1, h_az_hi (i0 + 1) hc4_next0, hpi.1]
  let S4 := (Finset.range n).filter (cc_4cell_v11 cc)
  let Sy := (Finset.range n).filter (cc_qy_v11 cc)
  have hSy_not : Sy = (Finset.range n).filter (fun i => ¬cc_4cell_v11 cc i) := by
    ext; simp [Sy, cc_qy_v11]
  have hS4_Sy_card : S4.card + Sy.card = n := by
    rw [hSy_not]
    exact (Finset.card_filter_add_card_filter_not (s := Finset.range n) (p := cc_4cell_v11 cc)).trans
      (Finset.card_range n)
  have hne01 : i0 % n ≠ (i0 + 1) % n := MOD_INJ1_ALT hn0 (by omega) (by omega) i0
  have hne02 : i0 % n ≠ (i0 + n - 1) % n := by
    rw [show i0 + n - 1 = i0 + (n - 1) by omega]; exact MOD_INJ1_ALT hn0 (by omega) (by omega) i0
  have hne12 : (i0 + 1) % n ≠ (i0 + n - 1) % n := by
    have h := MOD_INJ1_ALT hn0 (show n - 2 < n by omega) (by omega) (i0 + 1)
    rwa [show i0 + 1 + (n - 2) = i0 + n - 1 by omega] at h
  have hsub3 : ({i0 % n, (i0 + 1) % n, (i0 + n - 1) % n} : Finset ℕ) ⊆ S4 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos),
        by rw [← periodic_mod hb.2.2.2.2.2.2.1 hn0]; exact hqu0.2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos),
        by rw [← periodic_mod hb.2.2.2.2.2.2.1 hn0]; exact hc4_next0⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos),
        by rw [← periodic_mod hb.2.2.2.2.2.2.1 hn0]; exact hc4_prev0⟩
  have hS4_ge3 : 3 ≤ S4.card := by
    calc 3 = ({i0 % n, (i0 + 1) % n, (i0 + n - 1) % n} : Finset ℕ).card := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne12]
          · simp [hne01, hne02]
      _ ≤ S4.card := Finset.card_le_card hsub3
  have hspine_ineq : (S4.card : ℝ) * a_spine5 + b_spine5 * (2 * Real.pi) +
      (0.008 - b_spine5) * (∑ i ∈ Sy, cc_azim_v11 cc i) < 0 := by
    have hsplit_gg : ∑ i ∈ Finset.range n, cc_gg_v11 cc i =
        (∑ i ∈ S4, cc_gg_v11 cc i) + (∑ i ∈ Sy, cc_gg_v11 cc i) := by
      rw [hSy_not]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.range n) (cc_4cell_v11 cc) (cc_gg_v11 cc)).symm
    have hsplit_az : ∑ i ∈ Finset.range n, cc_azim_v11 cc i =
        (∑ i ∈ S4, cc_azim_v11 cc i) + (∑ i ∈ Sy, cc_azim_v11 cc i) := by
      rw [hSy_not]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.range n) (cc_4cell_v11 cc) (cc_azim_v11 cc)).symm
    have h4_le : (S4.card : ℝ) * a_spine5 + b_spine5 * (∑ i ∈ S4, cc_azim_v11 cc i) ≤
        ∑ i ∈ S4, cc_gg_v11 cc i := by
      calc (S4.card : ℝ) * a_spine5 + b_spine5 * (∑ i ∈ S4, cc_azim_v11 cc i)
          = ∑ i ∈ S4, (a_spine5 + b_spine5 * cc_azim_v11 cc i) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        _ ≤ ∑ i ∈ S4, cc_gg_v11 cc i :=
            Finset.sum_le_sum fun i hi => hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (Finset.mem_filter.mp hi).2
    have hy_le : (0.008 : ℝ) * (∑ i ∈ Sy, cc_azim_v11 cc i) ≤ ∑ i ∈ Sy, cc_gg_v11 cc i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi =>
        hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (Finset.mem_filter.mp hi).2
    have hlin : (S4.card : ℝ) * a_spine5 + b_spine5 * (2 * Real.pi) +
        (0.008 - b_spine5) * (∑ i ∈ Sy, cc_azim_v11 cc i) =
        ((S4.card : ℝ) * a_spine5 + b_spine5 * (∑ i ∈ S4, cc_azim_v11 cc i)) +
        0.008 * (∑ i ∈ Sy, cc_azim_v11 cc i) := by
      rw [← haz_sum, hsplit_az]; ring
    linarith
  have hS4_le4 : S4.card ≤ 4 := by
    by_contra hge5
    have h5 : (5 : ℝ) ≤ (S4.card : ℝ) := by exact_mod_cast (show 5 ≤ S4.card by omega)
    have hSy_nn : 0 ≤ ∑ i ∈ Sy, cc_azim_v11 cc i :=
      Finset.sum_nonneg fun i _ => by linarith [hr.2.2.2.2.1 i]
    norm_num [a_spine5, b_spine5] at hspine_ineq
    nlinarith [hpi.2]
  have hSy_le1 : Sy.card ≤ 1 := by
    by_contra hge2
    have h2 : (2 : ℝ) ≤ (Sy.card : ℝ) := by exact_mod_cast (show 2 ≤ Sy.card by omega)
    have hSy_az_ge : (Sy.card : ℝ) * 0.606 ≤ ∑ i ∈ Sy, cc_azim_v11 cc i := by
      calc (Sy.card : ℝ) * 0.606 = ∑ _i ∈ Sy, (0.606 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Sy, cc_azim_v11 cc i := Finset.sum_le_sum fun i _ => hr.2.2.2.2.1 i
    rcases (show S4.card = 3 ∨ S4.card = 4 by omega) with h3 | h4
    · have hS4_eq : S4 = {i0 % n, (i0 + 1) % n, (i0 + n - 1) % n} := by
        refine (Finset.eq_of_subset_of_card_le hsub3 ?_).symm
        rw [h3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne12]
        · simp [hne01, hne02]
      have hqy_of : ∀ k, 2 ≤ k → k ≤ n - 2 → cc_qy_v11 cc (i0 + k) := fun k hk1 hk2 hc => by
        have hmem : (i0 + k) % n ∈ S4 := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos), by rw [← periodic_mod hb.2.2.2.2.2.2.1 hn0]; exact hc⟩
        rw [hS4_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact MOD_INJ1_ALT hn0 (by omega : k < n) (by omega) i0 h.symm
        · have h' := MOD_INJ1_ALT hn0 (show k - 1 < n by omega) (by omega) (i0 + 1)
          rw [show i0 + 1 + (k - 1) = i0 + k by omega] at h'; exact h' h.symm
        · have h' := MOD_INJ1_ALT hn0 (show n - 1 - k < n by omega) (by omega) (i0 + k)
          rw [show i0 + k + (n - 1 - k) = i0 + n - 1 by omega] at h'; exact h' h
      exact hp (i0 + 2) (hqy_of 2 (by omega) (by omega)) (hqy_of 3 (by omega) (by omega))
    · have h4r : (S4.card : ℝ) = 4 := by exact_mod_cast h4
      rw [h4r] at hspine_ineq
      norm_num [a_spine5, b_spine5] at hspine_ineq
      nlinarith [hpi.2, hSy_az_ge]
  rcases (show (S4.card = 4 ∧ Sy.card = 1) ∨ (S4.card = 3 ∧ Sy.card = 1) ∨
      (S4.card = 4 ∧ Sy.card = 0) ∨ (S4.card = 3 ∧ Sy.card = 0) by omega) with
    ⟨h4, h1⟩ | ⟨h3, h1⟩ | ⟨h4, h0⟩ | ⟨h3, h0⟩
  · exact cc_case_a cc hb hr (by omega) h1 hsum haz_sum fun az_qy haz => by
      have h4r : (S4.card : ℝ) = 4 := by exact_mod_cast h4
      rwa [← haz, ← h4r]
  · exact cc_case_b cc hb hr (by omega) h1 hsum haz_sum
  · exact cc_case_c cc hb hr (by omega) h0 hsum haz_sum hsum_icc
  · exact cc_case_d cc hb hr (by omega) h0 hsum haz_sum

end Kepler.Text
