# statement-fidelity.md — 陈述保真度对照

> **CANONICAL** — 顶层形式化陈述与原版 Flyspeck 及外部基准逐项对照的权威说明。

目的：验证 [`lean/Kepler/Statement.lean`](../lean/Kepler/Statement.lean)、[`lean/Kepler/DensityBridge.lean`](../lean/Kepler/DensityBridge.lean) 与 [`lean/Kepler/Spec.lean`](../lean/Kepler/Spec.lean) 中的导出定理与原版数学陈述及主流评审平台完全一致。

---

## 1. Flyspeck 计数上界逐项对照

对照基准：`reference/flyspeck` @ `1ce0353`，`text_formalization/general/the_main_statement.hl:19-24`：

```
the_kepler_conjecture <=>
  (!V. packing V
         ==> (?c. !r. &1 <= r
                      ==> &(CARD(V INTER ball(vec 0,r))) <=
                          pi * r pow 3 / sqrt(&18) + c * r pow 2))
```

本项目（[`lean/Kepler/Statement.lean`](../lean/Kepler/Statement.lean) / [`lean/Kepler/Final.lean`](../lean/Kepler/Final.lean)）：

```lean
∀ V : Set (EuclideanSpace ℝ (Fin 3)),
  (∀ u ∈ V, ∀ v ∈ V, dist u v < 2 → u = v) →
  ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
    ((V ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r).ncard : ℝ) ≤
      Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2
```

| Flyspeck (HOL Light) | 本项目 (Lean 4) | 说明 |
|---|---|---|
| `V : real^3 -> bool` | `V : Set Space3`，`Space3 := EuclideanSpace ℝ (Fin 3)` | $\mathbb{R}^3$ 欧氏度量空间标准模型，`dist` 一致 |
| `packing V`（`general/sphere.hl:425`） | `Packing V` | 逐字同形：`∀ u v ∈ V, dist u v < 2 → u = v` |
| `CARD (V INTER ball (vec 0, r))` | `(V ∩ Metric.ball 0 r).ncard` | `Packing V` 下集合有限（见 §2），无无限集归零陷阱 |
| `&(CARD ...)` | `((...).ncard : ℝ)` | 自然数到实数嵌入 |
| `ball (vec 0, r)` | `Metric.ball 0 r` | 均为**开**球 |
| `pi * r pow 3 / sqrt(&18)` | `Real.pi * r ^ 3 / Real.sqrt 18` | 常数完全相同 |
| `?c. !r. &1 <= r` | `∃ c : ℝ, ∀ r : ℝ, 1 ≤ r` | 量词顺序与约束相同，`c` 无符号约束 |

---

## 2. 有限性消歧证明

HOL Light 的 `CARD` 与 Lean 的 `Set.ncard` 对无限集均约定返回 `0`。`Kepler.Packing.finite_inter_ball` 已给出**完整无 `sorry` 证明**：在 `Packing V` 假设下，`V` 中球心两两距离 `≥ 2`，因此半径 `1` 的开球两两不交且均落入 `ball 0 (r + 1)`，体积计数界给出 `(V ∩ Metric.ball 0 r).Finite`，排除了无限集退化语义陷阱。

---

## 3. 无条件三合一陈述扩展（`DensityBridge.lean`）

在 [`lean/Kepler/DensityBridge.lean`](../lean/Kepler/DensityBridge.lean) 中，本项目将 Flyspeck 密度上界 `the_kepler_conjecture_e2e` 与**无条件 FCC 格点密度下界 `fcc_density_ge`** 结合，进一步在标准三公理下无条件导出两大外部基准表述（全汇总于 [`lean/Kepler/Spec.lean`](../lean/Kepler/Spec.lean)）：

1. **Flyspeck 计数上界**：`Kepler.the_kepler_conjecture_e2e` / `Kepler.the_kepler_conjecture`
2. **Caltech × SAIR Mathathon P15 / `Sphere-Packing-Lean`**：`Kepler.spherePackingConstant_three_eq`（`SpherePackingConstant 3 = ENNReal.ofReal (Real.pi / Real.sqrt 18)`）
3. **`leanprover/lean-eval`**：`Kepler.leanEval_delta_three_eq`（`Δ 3 = Real.pi / Real.sqrt 18`）

---

## 4. 与历史接口过渡笔记的关系

2026 年 9–12 月 `Assembly` 接线期间关于 `IdLists` / `FAN` / `IsHypermapOfList` 的接口占位与过渡折算已全部由实际无 `sorry` 证明替换闭合（见 `lean/Kepler/LP/StaticBridge/IdLists.lean`、`lean/Kepler/Assembly.lean` 与 `git log`），当前顶层无任何 `Prop := sorry` 或空占位。
