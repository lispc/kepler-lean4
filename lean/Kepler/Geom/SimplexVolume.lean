/-
Kepler.Geom.SimplexVolume — gammaX Wave V：体积桥（docs/gamax-bridge-scout.md V1–V4）。

四面体实体积桥，供下一波接通 PA20 `gammaX_gamm4fgcy` / `gammaX_gamma3f` 的
`volume.real (convexHull …) = volY …` 槽。本文件不 import PA20：消费接线在下一波
由 PA20 反向 import 本模块（避免模块环）。四层：

  V1  标准单形测度：`volume.real stdTetra = 1/6`。路线：`Fin n → ℝ` 上的标准单形
      `piSimplex n` 经 `measurePreserving_piFinSuccAbove`（Fubini 切片，唯一真新
      测度件）+ `Measure.addHaar_smul`（切片缩放 c^n）+ `integral_pow` 逐维递降，
      再经 `WithLp.toLp`（volume-preserving）搬运到 V3。
  V2  迁移：平移不变（复用 `Kepler.Geom.Volume.volume_real_add_left`）+ 线性映射
      `|det|` 缩放（`Measure.addHaar_image_linearMap`，PA15:2069-2071 实战模板）。
  V3  Gram 代数：六距离平方的 `Kepler.Text.deltaX` = 4 × Gram 行列式（纯环等式
      `deltaX_eq_four_mul_det_gram`）；`LinearMap.normDet` 桥
      （`normDet_sq_eq_det_gram` + `normDet_eq_norm_det`，Mathlib NormDet.lean:304）
      把 |det f|² 接到 Gram 行列式。
  V4  装配：`volume.real (convexHull ℝ {p0,p1,p2,p3}) = √(deltaX 六距离²)/12`。
      右端与 PA20 `volY y1…y6 = volXf (y1²)…(y6²) = √(deltaX (y1²)…)/12`
      （PackingAuto20.lean:99-104）定义相等；y1..y6 排列约定与
      `gammaX_gamm4fgcy`（PackingAuto20.lean:1473-1475）一致：
        y1 = dist p0 p1, y2 = dist p0 p2, y3 = dist p0 p3,
        y4 = dist p2 p3, y5 = dist p1 p3, y6 = dist p1 p2.

零 sorry；公理仅标准三（Geom 层纪律）。
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Kepler.Geom.Volume
public import Kepler.Text.Trig.SphereKit

@[expose] public section

namespace Kepler.Geom

open MeasureTheory Measure Set Classical
open scoped Pointwise InnerProductSpace

/-! ## Shared Helpers -/

/-- 内积的半和公式（极化恒等式的实形式）。 -/
private theorem inner_eq_halfof (x y : V3) :
    ⟪x, y⟫_ℝ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) / 2 := by
  rw [norm_sub_sq_real]
  ring

/-- 差向量范数的距离形。 -/
private theorem norm_sub_eq_dist (p q : V3) : ‖p - q‖ = dist q p := by
  rw [dist_eq_norm, norm_sub_rev]

/-- `ofLp` 与 `Finset.sum` 交换。 -/
private theorem ofLp_sum {ι : Type*} [Fintype ι] (s : Finset ι) (g : ι → V3) :
    (WithLp.ofLp (∑ i ∈ s, g i)) = ∑ i ∈ s, WithLp.ofLp (g i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [ha, ih, WithLp.ofLp_add]

/-- `MeasurableEquiv.toLp` 的函数形与 `WithLp.toLp 2` 一致。 -/
private theorem toLp_eq (x : Fin 3 → ℝ) :
    (WithLp.toLp 2 x : V3) = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) x := rfl

/-! ## V3: Gram Algebra — `deltaX` (Six Squared Edge Lengths) = 4 × Gram Determinant -/

/-- 纯代数核：以六距离 y1..y6（PA20 约定）为变量的 `Kepler.Text.deltaX` 恰为
半和型 Gram 矩阵（对角 `y_i²`，非对角半和 `(y_i² + y_j² - y_k²)/2`）的行列式的
4 倍（Cayley–Menger 的 Gram 形；`ring` 级恒等式）。 -/
theorem deltaX_eq_four_mul_det_gram (y1 y2 y3 y4 y5 y6 : ℝ) :
    Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) / 4
      = Matrix.det (Matrix.of
          ![![y1 * y1, (y1 * y1 + y2 * y2 - y6 * y6) / 2, (y1 * y1 + y3 * y3 - y5 * y5) / 2],
            ![(y1 * y1 + y2 * y2 - y6 * y6) / 2, y2 * y2, (y2 * y2 + y3 * y3 - y4 * y4) / 2],
            ![(y1 * y1 + y3 * y3 - y5 * y5) / 2, (y2 * y2 + y3 * y3 - y4 * y4) / 2, y3 * y3]]) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
  unfold Kepler.Text.deltaX
  field_simp
  ring

/-- 把标准基映到给定三向量的线性件（`Basis.constr`）。 -/
noncomputable def tetraMap (v1 v2 v3 : V3) : V3 →ₗ[ℝ] V3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.constr ℝ ![v1, v2, v3]

/-- `tetraMap` 在标准正交基上的取值。 -/
theorem tetraMap_basis (v1 v2 v3 : V3) (i : Fin 3) :
    tetraMap v1 v2 v3 ((EuclideanSpace.basisFun (Fin 3) ℝ) i) = ![v1, v2, v3] i :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.constr_basis ℝ ![v1, v2, v3] i

/-- Gram 矩阵（`Matrix.gram` 条目 = 内积）在标准基坐标下的显式矩阵。 -/
theorem gram_tetra_eq (v1 v2 v3 : V3) :
    (Matrix.gram ℝ fun i : Fin 3 => tetraMap v1 v2 v3 ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
      = Matrix.of ![![⟪v1, v1⟫_ℝ, ⟪v1, v2⟫_ℝ, ⟪v1, v3⟫_ℝ],
                    ![⟪v2, v1⟫_ℝ, ⟪v2, v2⟫_ℝ, ⟪v2, v3⟫_ℝ],
                    ![⟪v3, v1⟫_ℝ, ⟪v3, v2⟫_ℝ, ⟪v3, v3⟫_ℝ]] := by
  have hb := tetraMap_basis v1 v2 v3
  ext i j
  simp only [Matrix.gram, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp only [hb] <;> rfl

/-- **V3 主件**：`tetraMap v1 v2 v3` 的 `det` 平方 = 六距离平方的 `deltaX` / 4，
其中 y1..y6 按被映向量两两长度的 PA20 约定读取。 -/
theorem det_sq_eq_deltaX_div_four (v1 v2 v3 : V3)
    (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : ‖v1‖ = y1) (h2 : ‖v2‖ = y2) (h3 : ‖v3‖ = y3)
    (h4 : ‖v2 - v3‖ = y4) (h5 : ‖v1 - v3‖ = y5) (h6 : ‖v1 - v2‖ = y6) :
    (LinearMap.det (tetraMap v1 v2 v3)) ^ 2
      = Kepler.Text.deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) / 4 := by
  have hgram : (Matrix.gram ℝ
        fun i : Fin 3 => tetraMap v1 v2 v3 ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
      = Matrix.of
          ![![y1 * y1, (y1 * y1 + y2 * y2 - y6 * y6) / 2, (y1 * y1 + y3 * y3 - y5 * y5) / 2],
            ![(y1 * y1 + y2 * y2 - y6 * y6) / 2, y2 * y2, (y2 * y2 + y3 * y3 - y4 * y4) / 2],
            ![(y1 * y1 + y3 * y3 - y5 * y5) / 2, (y2 * y2 + y3 * y3 - y4 * y4) / 2, y3 * y3]] := by
    have h4' : ‖v3 - v2‖ = y4 := by rwa [norm_sub_rev]
    have h5' : ‖v3 - v1‖ = y5 := by rwa [norm_sub_rev]
    have h6' : ‖v2 - v1‖ = y6 := by rwa [norm_sub_rev]
    rw [gram_tetra_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [inner_eq_halfof, h1, h2, h3, h4, h5, h6, h4', h5', h6'] <;>
      ring
  have hsq := LinearMap.normDet_sq_eq_det_gram (tetraMap v1 v2 v3)
    (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hsq' : (LinearMap.det (tetraMap v1 v2 v3)) ^ 2 =
      (Matrix.gram ℝ fun i : Fin 3 =>
        tetraMap v1 v2 v3 ((EuclideanSpace.basisFun (Fin 3) ℝ) i)).det := by
    simpa [LinearMap.normDet_eq_norm_det, sq_abs] using hsq
  rw [hsq', hgram, deltaX_eq_four_mul_det_gram]

/-! ## V1: Measure of the Standard Simplex on `Fin n → ℝ` (Fubini Slicing) -/

/-- 标准单形 `{x | ∀ i, 0 ≤ x i ∧ ∑ i, x i ≤ 1}`（`Fin n → ℝ` 上）。 -/
def piSimplex (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i ∧ ∑ i, x i ≤ 1}

theorem measurableSet_piSimplex (n : ℕ) : MeasurableSet (piSimplex n) := by
  have heq : piSimplex n =
      (⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' Ici 0) ∩
      ((fun x : Fin n → ℝ => ∑ i, x i) ⁻¹' Iic 1) := by
    ext x
    simp only [piSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
    constructor
    · intro h
      refine ⟨fun i => (h i).1, ?_⟩
      rcases isEmpty_or_nonempty (Fin n) with hempty | ⟨⟨i⟩⟩
      · simp [Finset.sum_eq_zero fun i _ => isEmptyElim i]
      · exact (h i).2
    · exact fun ⟨h1, h2⟩ i => ⟨h1 i, h2⟩
  rw [heq]
  exact (MeasurableSet.iInter fun i => measurableSet_Ici.preimage (measurable_pi_apply i)).inter
    (measurableSet_Iic.preimage
      (continuous_finsetSum Finset.univ fun i _ => continuous_apply i).measurable)

/-- 缩放切片（V1 备件）：`{f | f ≥ 0, ∑ f ≤ c} = c • 标准单形`（`0 ≤ c`）。 -/
theorem smul_piSimplex_slice (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    {f : Fin n → ℝ | (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ c} = c • (piSimplex n) := by
  ext f
  simp only [Set.mem_ofPred_eq, mem_smul_set, piSimplex]
  constructor
  · rintro ⟨hf0, hfsum⟩
    by_cases hcz : c = 0
    · refine ⟨0, fun j => ⟨le_rfl, by simp⟩, ?_⟩
      ext j
      rw [hcz] at hfsum
      have hz : ∑ i, f i = 0 := le_antisymm hfsum (Finset.sum_nonneg fun i _ => hf0 i)
      simp [(Finset.sum_eq_zero_iff_of_nonneg fun i _ => hf0 i).mp hz j (Finset.mem_univ j)]
    · refine ⟨c⁻¹ • f, fun j => ⟨mul_nonneg (inv_nonneg.mpr hc) (hf0 j), ?_⟩,
        by rw [smul_smul, mul_inv_cancel₀ hcz, one_smul]⟩
      calc ∑ j, c⁻¹ * f j = c⁻¹ * ∑ j, f j := (Finset.mul_sum _ _ _).symm
        _ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left hfsum (inv_nonneg.mpr hc)
        _ = 1 := inv_mul_cancel₀ hcz
  · rintro ⟨g, hgp, rfl⟩
    refine ⟨fun j => mul_nonneg hc (hgp j).1, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rcases isEmpty_or_nonempty (Fin n) with hempty | ⟨⟨j0⟩⟩
    · simp [Finset.sum_eq_zero fun i _ => isEmptyElim i, hc]
    · exact mul_le_of_le_one_right hc (hgp j0).2

/-- 缩放切片的测度（V1 备件）：体积因子 `c^n`。 -/
theorem measure_pi_slice (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
        {f : Fin n → ℝ | (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ c}
      = ENNReal.ofReal (c ^ n) *
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) (piSimplex n) := by
  rw [smul_piSimplex_slice n c hc, Measure.addHaar_smul,
    abs_of_nonneg (pow_nonneg hc _), Module.finrank_fin_fun ℝ]

theorem measure_piSimplex_zero :
    (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) (piSimplex 0) = 1 := by
  have h : piSimplex 0 = Set.univ := by ext x; simp [piSimplex]
  rw [h]
  exact Measure.pi_empty_univ _

/-- **V1 核心（切片步）**：`(n+1)` 维标准单形测度 = `1/(n+1)` × `n` 维标准单形测度。
经 `piFinSuccAbove` 量测保持等价 + `Measure.prod_apply` 截面 + 缩放因子 `(1-t)^n`。 -/
theorem measure_piSimplex_succ (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)) (piSimplex (n + 1))
      = ENNReal.ofReal (1 / ((n : ℝ) + 1)) *
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) (piSimplex n) := by
  set v := (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) (piSimplex n)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))
      (volume.prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) :=
    MeasureTheory.measurePreserving_piFinSuccAbove _ _
  have himgm : MeasurableSet (e '' piSimplex (n + 1)) := by
    rw [MeasurableEquiv.image_eq_preimage_symm]
    exact (measurableSet_piSimplex (n + 1)).preimage e.symm.measurable
  have h0 : (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)) (piSimplex (n + 1))
      = (volume.prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ)))
          (e '' piSimplex (n + 1)) := by
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable himgm, Set.preimage_image_eq _ e.injective]
  rw [h0, Measure.prod_apply himgm]
  have hexiff : ∀ x : Fin (n + 1) → ℝ, x ∈ piSimplex (n + 1) ↔
      0 ≤ x 0 ∧ (∀ j, 0 ≤ x (Fin.succAbove 0 j)) ∧
        ∑ j, x (Fin.succAbove 0 j) ≤ 1 - x 0 := by
    intro x
    simp only [piSimplex, Set.mem_ofPred_eq]
    constructor
    · intro hmem
      have hall : ∀ j, 0 ≤ x (Fin.succAbove 0 j) := fun j => (hmem _).1
      have hsum1 := (hmem 0).2
      rw [Fin.sum_univ_succAbove x 0] at hsum1
      exact ⟨(hmem 0).1, hall, by linarith⟩
    · intro ⟨hx0, hj, hsum⟩
      have hall : ∀ i, 0 ≤ x i := (Fin.forall_iff_succAbove 0).mpr ⟨hx0, hj⟩
      refine fun i => ⟨hall i, ?_⟩
      rw [Fin.sum_univ_succAbove x 0]
      linarith
  have himgsec : ∀ t : ℝ, Prod.mk t ⁻¹' (e '' piSimplex (n + 1))
      = {f : Fin n → ℝ | 0 ≤ t ∧ (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ 1 - t} := by
    intro t
    ext f
    rw [Set.mem_preimage, MeasurableEquiv.image_eq_preimage_symm, Set.mem_preimage,
      hexiff (e.symm (t, f))]
    simp [e]
  have hsec : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
          {f : Fin n → ℝ | 0 ≤ t ∧ (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ 1 - t}
        = ENNReal.ofReal ((1 - t) ^ n) * v := by
    intro t ht1 ht2
    have hs : {f : Fin n → ℝ | 0 ≤ t ∧ (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ 1 - t}
        = {f : Fin n → ℝ | (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ 1 - t} := by
      ext f
      simp only [Set.mem_ofPred_eq]
      exact and_iff_right ht1
    rw [hs, measure_pi_slice n (1 - t) (by linarith)]
  have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal ((1 - t) ^ n)) := by fun_prop
  have hintegr : MeasureTheory.Integrable (fun t : ℝ => (1 - t) ^ n)
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
    ((continuous_const.sub continuous_id).pow n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)] fun t : ℝ => (1 - t) ^ n := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact pow_nonneg (sub_nonneg.mpr ht.2) n
  have hint : ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t) ^ n ∂(volume : Measure ℝ)
      = 1 / ((n : ℝ) + 1) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n) 1, integral_pow]
    norm_num
  have hIoc : ∀ᵐ t : ℝ,
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
          (Prod.mk t ⁻¹' (e '' piSimplex (n + 1)))
        = (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => ENNReal.ofReal ((1 - t) ^ n) * v) t := by
    rw [MeasureTheory.ae_iff]
    refine measure_mono_null (fun t ht => ?_) (Real.volume_singleton (a := 0))
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at ht ⊢
    by_contra ht0
    apply ht
    by_cases htI : t ∈ Set.Ioc (0 : ℝ) 1
    · rw [himgsec t, Set.indicator_of_mem htI]
      exact hsec t htI.1.le htI.2
    · rw [himgsec t, Set.indicator_of_notMem htI]
      have hempty : {f : Fin n → ℝ | 0 ≤ t ∧ (∀ j, 0 ≤ f j) ∧ ∑ j, f j ≤ 1 - t} = ∅ := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨ht_nn, hall, hsum⟩
        have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
        have ht_gt : 1 < t := lt_of_not_ge fun hle => htI ⟨ht_pos, hle⟩
        have hsum0 : 0 ≤ ∑ j, f j := Finset.sum_nonneg fun j _ => hall j
        linarith
      simp [hempty]
  rw [lintegral_congr_ae hIoc, lintegral_indicator measurableSet_Ioc, lintegral_mul_const v hmeas,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintegr hnn, hint]

/-- **V1 主定理**：`Fin n → ℝ` 上标准单形测度 = `1/n!`。 -/
theorem measure_piSimplex (n : ℕ) :
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) (piSimplex n)
      = ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
  induction n with
  | zero => simp [measure_piSimplex_zero]
  | succ n ih =>
    rw [measure_piSimplex_succ, ih, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    push_cast [Nat.factorial_succ]
    ring

/-! ## V1': Standard Tetrahedron in `V3` Has Volume `1/6` -/

/-- 标准四面体：0 与三个单位坐标向量的凸包。 -/
noncomputable def stdTetra : Set V3 :=
  convexHull ℝ (insert (0 : V3)
    {PiLp.single 2 (0 : Fin 3) (1 : ℝ), PiLp.single 2 1 (1 : ℝ), PiLp.single 2 2 (1 : ℝ)})

/-- 生成点的坐标事实：坐标非负、坐标和 ≤ 1。 -/
private theorem pt_facts (u : V3) (hu : u = 0 ∨ u = PiLp.single 2 (0 : Fin 3) (1 : ℝ) ∨
    u = PiLp.single 2 1 (1 : ℝ) ∨ u = PiLp.single 2 2 (1 : ℝ)) :
    (∀ j, 0 ≤ (WithLp.ofLp u) j) ∧ ∑ j, (WithLp.ofLp u) j ≤ 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> refine ⟨fun j => ?_, ?_⟩
  all_goals simp [PiLp.single_apply]
  all_goals (split_ifs <;> norm_num)

/-- 标准四面体 = `piSimplex 3` 经 `WithLp.toLp 2` 的像。 -/
theorem stdTetra_eq_image :
    stdTetra = (WithLp.toLp 2 : (Fin 3 → ℝ) → V3) '' (piSimplex 3) := by
  ext x
  show x ∈ stdTetra ↔ x ∈ (WithLp.toLp 2 : (Fin 3 → ℝ) → V3) '' (piSimplex 3)
  constructor
  · intro hx
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hxz⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have hzf : ∀ i : ι, z i = 0 ∨ z i = PiLp.single 2 (0 : Fin 3) (1 : ℝ) ∨
        z i = PiLp.single 2 1 (1 : ℝ) ∨ z i = PiLp.single 2 2 (1 : ℝ) := fun i => hz i
    refine ⟨WithLp.ofLp x, fun j => ⟨?_, ?_⟩, WithLp.toLp_ofLp 2 x⟩
    · have hentry : (WithLp.ofLp x) j = ∑ i, w i * (WithLp.ofLp (z i)) j := by
        rw [← hxz, ofLp_sum, Finset.sum_apply]
        simp
      rw [hentry]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) ((pt_facts _ (hzf i)).1 j)
    · have hentry : ∑ j, (WithLp.ofLp x) j = ∑ j, ∑ i, w i * (WithLp.ofLp (z i)) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hxz, ofLp_sum, Finset.sum_apply]
        simp
      rw [hentry, Finset.sum_comm]
      calc ∑ i, ∑ j, w i * (WithLp.ofLp (z i)) j
          = ∑ i, w i * ∑ j, (WithLp.ofLp (z i)) j :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ i, w i * 1 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pt_facts _ (hzf i)).2 (hw0 i)
        _ = 1 := by simp [hw1]
  · rintro ⟨f, hf, rfl⟩
    have hf0 : ∀ j, 0 ≤ f j := fun j => (hf j).1
    have hf1 : ∑ j, f j ≤ 1 := (hf 0).2
    refine mem_convexHull_of_exists_fintype
      (![1 - ∑ j, f j, f 0, f 1, f 2] : Fin 4 → ℝ)
      (![0, PiLp.single 2 (0 : Fin 3) (1 : ℝ), PiLp.single 2 1 (1 : ℝ),
          PiLp.single 2 2 (1 : ℝ)] : Fin 4 → V3)
      ?_ ?_ ?_ ?_
    · intro i; fin_cases i
      · exact sub_nonneg.mpr hf1
      · exact hf0 0
      · exact hf0 1
      · exact hf0 2
    · simp [Fin.sum_univ_four, Fin.sum_univ_three]
      ring
    · intro i; fin_cases i <;> simp
    · have hent : ∀ j, (WithLp.ofLp (∑ i : Fin 4,
            (![1 - ∑ j, f j, f 0, f 1, f 2] : Fin 4 → ℝ) i •
              (![0, PiLp.single 2 (0 : Fin 3) (1 : ℝ), PiLp.single 2 1 (1 : ℝ),
                  PiLp.single 2 2 (1 : ℝ)] : Fin 4 → V3) i)) j = f j := by
        intro j
        rw [ofLp_sum, Fin.sum_univ_four]
        fin_cases j <;> simp
      have h1 := congrArg (WithLp.toLp 2) (funext hent)
      rwa [WithLp.toLp_ofLp] at h1

theorem measurableSet_stdTetra : MeasurableSet stdTetra := by
  have hset : (WithLp.toLp 2 : (Fin 3 → ℝ) → V3) = MeasurableEquiv.toLp 2 (Fin 3 → ℝ) := rfl
  rw [stdTetra_eq_image, hset, MeasurableEquiv.image_eq_preimage_symm]
  exact (measurableSet_piSimplex 3).preimage (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable

/-- **V1 主定理（V3 形）**：标准四面体体积 = 1/6。 -/
theorem volume_real_stdTetra : volume.real stdTetra = 1 / 6 := by
  have hT := PiLp.volume_preserving_toLp (Fin 3)
  have hmeas : MeasurableSet ((WithLp.toLp 2 : (Fin 3 → ℝ) → V3) '' piSimplex 3) := by
    change MeasurableSet ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) '' piSimplex 3)
    exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableSet_image.mpr (measurableSet_piSimplex 3)
  have himg : (volume : Measure V3)
      ((WithLp.toLp 2 : (Fin 3 → ℝ) → V3) '' (piSimplex 3))
      = (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) (piSimplex 3) := by
    rw [← hT.map_eq, Measure.map_apply hT.measurable hmeas,
      Set.preimage_image_eq _ (fun _ _ h => congrArg WithLp.ofLp h), volume_pi]
  rw [stdTetra_eq_image, Measure.real_def, himg, measure_piSimplex]
  norm_num [Nat.factorial]

/-! ## V2: Translation and Linear `|det|` Transport -/

/-- 平移仿射映射 `q ↦ p + q`。 -/
def transMap (p : V3) : V3 →ᵃ[ℝ] V3 where
  toFun q := p + q
  linear := LinearMap.id
  map_vadd' x y := by simp; abel

/-- **V2（线性迁移）**：线性像的实值测度 = `|det|` × 原
（`addHaar_image_linearMap`，PA15:2069-2071 实战模板）。 -/
theorem volume_real_linearMap_image (f : V3 →ₗ[ℝ] V3) (s : Set V3) :
    volume.real (f '' s) = |LinearMap.det f| * volume.real s := by
  rw [Measure.real_def, Measure.real_def, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- **V2（平移不变）**：平移像的实值测度不变（复用 `volume_real_add_left`）。 -/
theorem volume_real_transMap_image (p : V3) (s : Set V3) :
    volume.real ((transMap p : V3 → V3) '' s) = volume.real s :=
  volume_real_add_left p s

/-! ## V4: Assembly — Convex Hull Volume of a Tetrahedron = `volY` -/

/-- **V4 主定理**：四面体凸包的实体积 = `√(deltaX 六距离²)/12`，即 PA20 `volY`
六距离（`volY y1..y6 = volXf (y1²)…(y6²) = √(deltaX (y1²)…)/12`，PackingAuto20.lean:99-104，
定义相等）。y1..y6 排列约定与 PA20 `gammaX_gamm4fgcy`（:1473-1475）一致：
y1 = dist p0 p1, y2 = dist p0 p2, y3 = dist p0 p3,
y4 = dist p2 p3, y5 = dist p1 p3, y6 = dist p1 p2。 无退化性假设。 -/
theorem volume_real_convexHull_tetra (p0 p1 p2 p3 : V3) :
    volume.real (convexHull ℝ {p0, p1, p2, p3})
      = Real.sqrt (Kepler.Text.deltaX ((dist p0 p1) ^ 2) ((dist p0 p2) ^ 2) ((dist p0 p3) ^ 2)
          ((dist p2 p3) ^ 2) ((dist p1 p3) ^ 2) ((dist p1 p2) ^ 2)) / 12 := by
  set f := tetraMap (p1 - p0) (p2 - p0) (p3 - p0)
  have hkey := det_sq_eq_deltaX_div_four (p1 - p0) (p2 - p0) (p3 - p0)
    (dist p0 p1) (dist p0 p2) (dist p0 p3) (dist p2 p3) (dist p1 p3) (dist p1 p2)
    (norm_sub_eq_dist _ _) (norm_sub_eq_dist _ _) (norm_sub_eq_dist _ _)
    (by rw [sub_sub_sub_cancel_right, norm_sub_eq_dist, dist_comm])
    (by rw [sub_sub_sub_cancel_right, norm_sub_eq_dist, dist_comm])
    (by rw [sub_sub_sub_cancel_right, norm_sub_eq_dist, dist_comm])
  simp only [← pow_two] at hkey
  set A : V3 →ᵃ[ℝ] V3 := (transMap p0).comp f.toAffineMap
  have hAapp : ∀ q : V3, A q = p0 + f q := fun _ => rfl
  have hcase0 : A 0 = p0 := by simp [hAapp]
  have hcase : ∀ i : Fin 3, A (PiLp.single 2 i (1 : ℝ)) = ![p1, p2, p3] i := by
    intro i
    have hsingle : PiLp.single 2 i (1 : ℝ) = (EuclideanSpace.basisFun (Fin 3) ℝ) i :=
      (EuclideanSpace.basisFun_apply (Fin 3) ℝ i).symm
    rw [hsingle, hAapp, tetraMap_basis]
    fin_cases i <;> simp
  have himgset : (A : V3 → V3) '' stdTetra = convexHull ℝ {p0, p1, p2, p3} := by
    unfold stdTetra
    rw [AffineMap.image_convexHull]
    congr 1
    ext q
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl | rfl | rfl | rfl, rfl⟩
      · simp [hcase0]
      · simp [hcase 0]
      · simp [hcase 1]
      · simp [hcase 2]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, hcase0⟩
      · exact ⟨PiLp.single 2 (0 : Fin 3) 1, by simp, hcase 0⟩
      · exact ⟨PiLp.single 2 1 1, by simp, hcase 1⟩
      · exact ⟨PiLp.single 2 2 1, by simp, hcase 2⟩
  have hcomp : ((A : V3 → V3) '' stdTetra)
      = ((fun q : V3 => p0 + q) '' ((f : V3 → V3) '' stdTetra)) := by
    ext z
    simp only [Set.mem_image]
    exact ⟨fun ⟨q, hq, hqz⟩ => ⟨f q, ⟨q, hq, rfl⟩, hqz⟩,
      fun ⟨_, ⟨q, hq, rfl⟩, hqz⟩ => ⟨q, hq, hqz⟩⟩
  rw [← himgset, hcomp, volume_real_add_left p0, volume_real_linearMap_image, volume_real_stdTetra]
  have hdX0 : 0 ≤ Kepler.Text.deltaX ((dist p0 p1) ^ 2) ((dist p0 p2) ^ 2) ((dist p0 p3) ^ 2)
      ((dist p2 p3) ^ 2) ((dist p1 p3) ^ 2) ((dist p1 p2) ^ 2) := by
    linarith [hkey, sq_nonneg (LinearMap.det f)]
  have habs : |LinearMap.det f|
      = Real.sqrt (Kepler.Text.deltaX ((dist p0 p1) ^ 2) ((dist p0 p2) ^ 2) ((dist p0 p3) ^ 2)
          ((dist p2 p3) ^ 2) ((dist p1 p3) ^ 2) ((dist p1 p2) ^ 2)) / 2 := by
    rw [← Real.sqrt_sq_eq_abs, hkey, Real.sqrt_div hdX0, show Real.sqrt 4 = 2 by norm_num]
  rw [habs]
  ring

end Kepler.Geom
