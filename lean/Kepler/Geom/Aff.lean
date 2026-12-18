/-
Kepler.Geom.Aff — 仿射半空间词汇（flyspeck 几何章，Lean 移植）

源：HOL Light `Multivariate/flyspeck.ml:685–699`（持久副本
`/home/scroll/hol-light-ref/Multivariate-flyspeck.ml`）：

    lin_combo V f = vsum V (λv. f v • v)
    affsign sgn s t v ⟺ ∃f. v = lin_combo (s ∪ t) f
                              ∧ (∀w. w ∈ t → sgn (f w))
                              ∧ ∑(s ∪ t) f = 1
    aff_gt/ge/lt/le = affsign sgn_gt/ge/lt/le

语义注记：HOL 的 `sum`/`vsum` 在无限集上给出未指定废值；所有 fan 章消费
方都是有限点集。Lean 侧把有限性做成显式见证（`∃ h : (s ∪ t).Finite`），
无限情形 `Affsign` 直接为 False（HOL 为废值，理论不触及）。
-/

module

public import Kepler.Geom.Azim
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Affine Cones and Signed Affine Combinations (`Kepler.Geom.Aff`)

Ports Flyspeck's signed affine hull vocabulary (`lin_combo`, `affsign`, `aff_gt`,
`aff_ge`, `aff_lt`, `aff_le`; HOL Light `Multivariate/flyspeck.ml:685-699`) to
`V3 = EuclideanSpace ℝ (Fin 3)`.

Finiteness of `s ∪ t` is carried as an explicit `Set.Finite` witness in `Affsign`
(avoiding HOL Light's unspecified infinite-sum convention), together with basic
inclusion, monotonicity, and 2-point/3-point half-plane characterizations used by
the fan and packing chapters.
-/

open Classical

namespace Kepler.Geom

variable {s t : Set V3}

/-- HOL `lin_combo V f`（flyspeck.ml:685）。无限集上 HOL 为废值；此处取 0。 -/
noncomputable def linCombo (S : Set V3) (f : V3 → ℝ) : V3 :=
  if h : S.Finite then ∑ w ∈ h.toFinset, f w • w else 0

/-- HOL `affsign sgn s t v`（flyspeck.ml:688，有限性显式化版本）。 -/
def Affsign (sgn : ℝ → Prop) (s t : Set V3) (v : V3) : Prop :=
  ∃ f : V3 → ℝ, ∃ h : (s ∪ t).Finite,
    v = ∑ w ∈ h.toFinset, f w • w ∧
      (∀ w ∈ t, sgn (f w)) ∧
      ∑ w ∈ h.toFinset, f w = 1

/-- HOL `aff_gt = affsign sgn_gt`（严格正组合锥）。 -/
def affGt (s t : Set V3) : Set V3 := {v | Affsign (fun x => 0 < x) s t v}

/-- HOL `aff_ge = affsign sgn_ge`。 -/
def affGe (s t : Set V3) : Set V3 := {v | Affsign (fun x => 0 ≤ x) s t v}

/-- HOL `aff_lt = affsign sgn_lt`。 -/
def affLt (s t : Set V3) : Set V3 := {v | Affsign (fun x => x < 0) s t v}

/-- HOL `aff_le = affsign sgn_le`。 -/
def affLe (s t : Set V3) : Set V3 := {v | Affsign (fun x => x ≤ 0) s t v}

private theorem sum_pair_eq {M : Type*} [AddCommMonoid M] {s : Set V3}
    (hfin : s.Finite) {a b : V3} (hs : s = {a, b}) (hab : a ≠ b) (g : V3 → M) :
    ∑ w ∈ hfin.toFinset, g w = g a + g b := by
  have h2 : hfin.toFinset = ({a, b} : Finset V3) := by
    ext w
    simp [hs]
  rw [h2, Finset.sum_insert (by simp [hab]), Finset.sum_singleton]

private theorem sum_triple_eq {M : Type*} [AddCommMonoid M] {s : Set V3}
    (hfin : s.Finite) {a b c : V3} (hs : s = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (g : V3 → M) :
    ∑ w ∈ hfin.toFinset, g w = g a + g b + g c := by
  have h3 : hfin.toFinset = ({a, b, c} : Finset V3) := by
    ext w
    simp [hs]
  rw [h3, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, add_assoc]

private theorem union_pair_singleton (a b c : V3) :
    ({a, b} ∪ {c} : Set V3) = {a, b, c} := by
  ext w; simp; tauto

private theorem union_singleton_pair (a b c : V3) :
    ({a} ∪ {b, c} : Set V3) = {a, b, c} := by
  ext w; simp; tauto

private theorem union_singleton_singleton (a b : V3) :
    ({a} ∪ {b} : Set V3) = {a, b} := by
  ext w; simp; tauto

/-- HOL AFF_GT_2_1 的射线刻画：三点互异时
`y ∈ aff_gt {v0,v1} {x} ↔ ∃ c>0, ∃ h, y - v0 = c•(x - v0) + h•(v1 - v0)`。 -/
theorem affGt_pair_iff {v0 v1 x y : V3} (hv0v1 : v0 ≠ v1) (hx0 : x ≠ v0)
    (hx1 : x ≠ v1) :
    y ∈ affGt {v0, v1} {x} ↔
      ∃ c : ℝ, 0 < c ∧ ∃ h : ℝ, y - v0 = c • (x - v0) + h • (v1 - v0) := by
  have hfin : ({v0, v1} ∪ {x} : Set V3).Finite :=
    ((Set.finite_singleton v1).insert v0).union (Set.finite_singleton x)
  constructor
  · rintro ⟨f, hfin', hsum, hpos, hone⟩
    rw [sum_triple_eq hfin' (union_pair_singleton v0 v1 x) hv0v1 hx0.symm hx1.symm
      (fun w => f w • w)] at hsum
    rw [sum_triple_eq hfin' (union_pair_singleton v0 v1 x) hv0v1 hx0.symm hx1.symm f] at hone
    have hf0 : f v0 = 1 - f v1 - f x := by linarith
    refine ⟨f x, hpos x (Set.mem_singleton x), f v1, ?_⟩
    rw [hsum, hf0]
    module
  · rintro ⟨c, hc, h, hy⟩
    let f : V3 → ℝ := fun z => if z = x then c else if z = v1 then h else 1 - c - h
    refine ⟨f, hfin, ?_, ?_, ?_⟩
    · rw [sum_triple_eq hfin (union_pair_singleton v0 v1 x) hv0v1 hx0.symm hx1.symm
        (fun w => f w • w)]
      simp only [f, ↓reduceIte, hx0.symm, hv0v1, hx1.symm]
      rw [show y = (y - v0) + v0 from (sub_add_cancel y v0).symm, hy]
      module
    · rintro w rfl
      simpa [f] using hc
    · rw [sum_triple_eq hfin (union_pair_singleton v0 v1 x) hv0v1 hx0.symm hx1.symm f]
      simp [f, hx0.symm, hv0v1, hx1.symm]

/-- 单点 ∪ 单点 的标量/向量和分解。 -/
theorem sum_insert_single_s {f : V3 → ℝ} {x v : V3}
    (hfin : ({x} ∪ {v} : Set V3).Finite) (hxv : x ≠ v) :
    ∑ w ∈ hfin.toFinset, f w = f x + f v :=
  sum_pair_eq hfin (union_singleton_singleton x v) hxv f

theorem sum_insert_single_v {f : V3 → ℝ} {x v : V3}
    (hfin : ({x} ∪ {v} : Set V3).Finite) (hxv : x ≠ v) :
    ∑ w ∈ hfin.toFinset, f w • w = f x • x + f v • v :=
  sum_pair_eq hfin (union_singleton_singleton x v) hxv (fun w => f w • w)

/-- 单点 ∪ 两点集 的标量/向量和分解。 -/
theorem sum_insert_pair_s {f : V3 → ℝ} {x v u : V3}
    (hfin : ({x} ∪ {v, u} : Set V3).Finite) (hxv : x ≠ v) (hxu : x ≠ u)
    (hvu : v ≠ u) :
    ∑ w ∈ hfin.toFinset, f w = f x + f v + f u :=
  sum_triple_eq hfin (union_singleton_pair x v u) hxv hxu hvu f

theorem sum_insert_pair_v {f : V3 → ℝ} {x v u : V3}
    (hfin : ({x} ∪ {v, u} : Set V3).Finite) (hxv : x ≠ v) (hxu : x ≠ u)
    (hvu : v ≠ u) :
    ∑ w ∈ hfin.toFinset, f w • w = f x • x + f v • v + f u • u :=
  sum_triple_eq hfin (union_singleton_pair x v u) hxv hxu hvu (fun w => f w • w)

/-- 三点组合的 affsign 见证（构造方向）。 -/
theorem Affsign.of_triple {sgn : ℝ → Prop} {x v u y : V3} (t1 t2 : ℝ)
    (h1 : sgn t1) (h2 : sgn t2)
    (hy : y = (1 - t1 - t2) • x + t1 • v + t2 • u)
    (hxv : x ≠ v) (hxu : x ≠ u) (hvu : v ≠ u) :
    Affsign sgn {x} {v, u} y := by
  have hfin2 : ({x} ∪ {v, u} : Set V3).Finite :=
    (Set.finite_singleton x).union ((Set.finite_singleton u).insert v)
  let f : V3 → ℝ := fun z => if z = v then t1 else if z = u then t2 else 1 - t1 - t2
  refine ⟨f, hfin2, ?_, ?_, ?_⟩
  · rw [sum_insert_pair_v hfin2 hxv hxu hvu]
    simp [f, hxv, hxu, hvu.symm, hy]
  · rintro z (rfl | rfl)
    · simpa [f] using h1
    · simpa [f, hvu.symm] using h2
  · rw [sum_insert_pair_s hfin2 hxv hxu hvu]
    simp [f, hxv, hxu, hvu.symm]
    ring

/-- aff_ge {x} {v} 的射线提取。 -/
theorem affGe_ray {x v y : V3} (hxv : x ≠ v) (hmem : y ∈ affGe {x} {v}) :
    ∃ t : ℝ, y - x = t • (v - x) := by
  obtain ⟨f, hfin, hsum, -, hone⟩ := hmem
  rw [sum_insert_single_s hfin hxv] at hone
  rw [sum_insert_single_v hfin hxv] at hsum
  refine ⟨f v, ?_⟩
  have hfx : f x = 1 - f v := by linarith
  rw [hsum, hfx]
  module

end Kepler.Geom
