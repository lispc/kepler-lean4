# NLI Checker 现役引擎清册（`nli-checker-inventory.md`）

> **LIVE** — 反映 `v4.37.0` 五支柱架构下的现役 NLI 检查器栈。历史上曾存在的多代过渡引擎（`Interval/Cases`、`TaylorSecond`、`TaylorCert`、`NLI6`、`lean/legacy/` 等）**均已彻底退役并从代码库删除**。

---

## 1. 设计准则

- 所有 NLI 检查器统一收敛至 [`lean/Kepler/Nli/Engines/`](../lean/Kepler/Nli/Engines/)，采用**零-Mathlib 纯内核可执行检查器 + 独立健全性证明（`*Sound*.lean`）**分离架构，避免 `decide +kernel` 展开重型 Mathlib 结构。
- 算法选型决策树与瘦身规范见 [`nli-algorithm-playbook.md`](nli-algorithm-playbook.md)。

---

## 2. 现役核心引擎（`lean/Kepler/Nli/Engines/`）

| 引擎目录 | 核心技术 | 主要消费家族 |
|---|---|---|
| **`AnalyticBase56/`** | 共享解析 `2^56` 核心、基础健全性与几何桥 | `AnalyticLp`、`Analytic56`、`AnalyticTetra56`、`IyouAnalytic` |
| **`LpCompact/`**（`FlatCoreV2`、`FlatCoreNatLeaf`、`FlatCoreNatLeafSound`、`AnalyticLp*`、`AnalyticTetra56*`） | 带符号纯 `Nat` 区间 `SI`、三层稀疏二阶射流 `SJet56`、直接 `SI → ℝ` 健全性（旧代 signed-`Int` `FQI` 与 `CoreL2Plus`/`CoreSoundL2Plus`/`FlatCoreNatLeafEq`/`FlatCoreDualCholEq` 已全部退役） | `Certs/LpCompact/`、`Certs/Backport3/`、`Certs/T11Direct/`、`Pent2BCert` |
| **`FermatPoly/`** | 预平移稀疏 `Nat` 多项式认证器（`SN`, `2^48`） | `Certs/LpCompact/` 稀疏多项式分片、`Fermat5D` |
| **`BernPoly/`** | 精确整数多元 Bernstein 张量正定性认证器 | `Certs/Tier1Diet/`、`Certs/Slim/`、`OxCompact` 2D 基元 |
| **`FlatJet56/`** | 轻量兼容 shim（仅 re-export `LpCompact.FlatCore` + `fj56ForallMem_{nil,cons}`；旧 `Sound.lean` 已退役） | 4 个追踪生成的兼容分片 |
| **`OxCompact/`** | 参数化母定理引擎（`Y4Mono`、`SymK2Kernel`/`PJet96Sound`、`ShapeBank`、`BoxBase`） | `Certs/OxCompact/Masters/`（`230 → 4` 条母定理） |
| **`RestCompact/`** | `Analytic56*`、`Gamma3fAnalytic56*`、`CornerGuard*`、`RestBridge`（旧 `Gamma3fCore` 已退役） | `Certs/RestCompact/`、`Certs/TskCell3/`、`Masters/` |
