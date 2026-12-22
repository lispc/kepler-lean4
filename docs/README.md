# docs/ — 文档地图

> **目录结构**：本发布仓的 `docs/` 仅保留现行权威文档；`v2.0` 之前战役日志、SF 提案补丁与 HOL 章节索引保留在归档开发仓 [`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4)。
> 根级入口：[`README.md`](../README.md) / [`README.zh.md`](../README.zh.md)、[`AGENTS.md`](../AGENTS.md)（现行规则）、[`DECISIONS.md`](../DECISIONS.md)（架构裁决日志）。

## 1. 核心审计与推进账本

- **[`AUDIT.md`](AUDIT.md)** — **独立审计与可复现档案**：`v2.4.0`（`b3f15c8` / `a39b1d6`）冷编、`788/788` `FastReplay`、四内核交叉验证（`con-leche` / `con-ron` / `nanoda_bin`），以及 post-`v2.4` NLI 收敛检查点（`fb3026c`，`782` 模块）。
- **[`priority-queue.md`](priority-queue.md)** — **实时运营账本与进度台账**：当前 `main` 指标、已完成里程碑、`S8-zero + P7` 探针结论、外部平台状态与止损规则。
- **[`statement-fidelity.md`](statement-fidelity.md)** — **陈述保真度对照**：`Kepler.the_kepler_conjecture_e2e` 与 Flyspeck 的逐项对照，以及 `DensityBridge` 三合一无条件陈述范围。
- **[`submission-readiness.md`](submission-readiness.md)** — **外部提交与社区外溢**：SAIR Mathathon P15、`lean-eval`、`Sphere-Packing-Lean`、`leanblueprint` 与 Mathlib/Reservoir 拆包清单。

## 2. 架构、工具与开发规范

- **[`architecture.md`](architecture.md)** — **五支柱证书架构与 TCB**：各支柱职责、纯内核证书验证流水线与 Hales 原书的 4 项稳定结构差异。
- **[`tools.md`](tools.md)** — **构建、验收与重放工具手册**：标准 `lake build`、`verify.py`、`run_leanchecker.py`、静态闸门、五槽单模块编译规范及开发者 `codegen`/`materialize_certs.py` 工具。
- **[`nli-checker-inventory.md`](nli-checker-inventory.md)** — **现役 NLI 引擎清册**：`Kepler/Nli/Engines/` 下在役零-Mathlib 引擎与分片对应关系。
- **[`nli-algorithm-playbook.md`](nli-algorithm-playbook.md)** — **NLI 算法选型指南**：多范式分支定界、多项式认证与母定理选型参考。
- **[`pitfall-register.md`](pitfall-register.md)** — **全仓高频雷区登记册**（`AGENTS.md` §7 的完整条目）。

## 3. 工程档案（存放在历史归档仓）

- `statement-fix-proposals.md`、`def-fix-charters/`、`text-hol-index.tsv` 及按月战役日志 `history/`、`archive/` 均已完整保留在只读归档仓 [`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4)。
