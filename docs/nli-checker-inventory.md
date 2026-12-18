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
| **`LpCompact/`**（`FlatCoreV2`、`FlatCore`、`FlatCoreNatLeaf`） | 带符号纯 `Nat` 区间 `SI`、三层稀疏二阶射流 `SJet56`、四叉基数树 `Tree4`、纯 `Nat` `DualChol`/`Quad`/`MonoPin` | `Certs/LpCompact/`、`Certs/Backport3/`、`Certs/Has140/`、`Certs/T11Direct/` |
| **`FermatPoly/`** | 预平移稀疏 `Int` 多项式认证器（v2 内核孪生） | `Certs/LpCompact/` 稀疏多项式分片 |
| **`BernPoly/`** | 精确整数多元 Bernstein 张量正定性认证器 + `Bern2DCore` | `Certs/Tier1Diet/`、`OxCompact` 2D 基元 |
| **`FlatJet56/`** | 统一 `SJet56` 通用内核与 `CertSound` 桥 | `Certs/Tier1Diet/`、`OxCompact` 与 `Text/Local/*Direct/` |
| **`OxCompact/`** | 参数化母定理引擎（`Y4Mono`、`SymK2Kernel` 等） | `Certs/OxCompact/Masters/`（`230 → 4` 条母定理） |
| **`RestCompact/`** | `RestCompact` 专用 `Flat56` / DAG 导数引擎（`DagSound`、`Flat56Core`、`RestBridge`） | `Certs/RestCompact/`、`Certs/TskCell3/` |
| **`Has140/`** | 单调性降维（`Has140Core`、`affLmin`）与 `1`-槽拟凹 3D 归约 | `Certs/Has140/`、`Certs/T11Direct/` |
