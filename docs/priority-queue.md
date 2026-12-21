# priority-queue.md — 实时工程账本与 `v2.4` 终验状态

> **CANONICAL** — 现行全仓实时指标、已完成里程碑与后续队列的唯一权威账本。
> **当前锚点**：`v2.4`（证明与证书锚点 `b3f15c8`；`leanprover/lean4:v4.37.0` + 锁定 `mathlib4 v4.37.0`，全仓原生 `autoImplicit = false`，真·标准三 `[propext, Classical.choice, Quot.sound]`，0 `sorryAx`，0 `native_decide`，活跃生成证书 `358/358` 全量入库且比特精确可复现）。
> `v2.0.0` 之前的旧版全量日志已归档在 [`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4) (`docs/archive/pre-v2/priority-queue-2026-12-15.md`)。

---

## 1. 核心实测指标

| 节点 | Tracked 文件 / LOC | `Kepler.Spec` 模块数 | 冷编译 `CPU·h` (`user+sys`) | 5 槽墙钟 | 备注 |
|---|---:|---:|---:|---:|---|
| `v2.0.0` (`1d1835eda`) | `708` / `499,775` | `2,848` | `13.399 h` | `~2h 50m` | 已发布至 `lispc/kepler-lean4 v2.0.0`；`2,848/2,848` 裸 `leanchecker` + `SafeVerify` PASS |
| 后 Wave 4I 基线 (`fa663d405`) | — / `404,617` | `2,317` | **`5.372 h`** (`4.977 h user`) | **`1h 32m 09s`** | 单文件峰值 `4,850 MiB`；Nli `2.810h` / Text `0.986h` / Graphs `0.914h` / LP `0.649h` |
| **`v2.1.0` (`ee4c5bd`)** | **`708` / `382,892`** | **`1,656`** | **`5.400 h`** (`4.985h user + 0.415h sys`) | **`45m 42s`** (`2,742.13s`, `lake build -j6`) | `3.7×` 墙钟 / `2.48×` CPU vs `v2.0.0`；峰值 RSS `3.36 GiB`（0 swap）；公有 `.olean 321.1 MiB`；`1,656/1,656` 裸 `leanchecker` PASS（`48m 44s` / `4.83 h`）；`leanchecker-paranoid` `7.55s` PASS |
| **`v2.2.0` (`0248033`)** | **`575` / `415,990`** | **`1,303`** | **`3.510 h`** (`3.165h user + 0.345h sys`) | **`26m 59s`** (`1,619.00s`, `LEAN_NUM_THREADS=6 lake build`) | **`-35.0%` CPU / `-41.0%` 墙钟 vs `v2.1.0`**（`9,379` 作业）；`autoImplicit = false`；峰值 RSS `3.88 GiB`（`max_sum_rss = 14.77 GiB`，`0` swap）；公有 `.olean 331.0 MiB`、`.olean.private 2.36 GiB`、`.ir 64.1 MiB`；**`1,303/1,303` `FastReplay` PASS（`22m 34s` / `1.864 h`）**；`807/807` 干净克隆物化一致 |
| **`v2.3` (`8facb18` / `c483c8b`)** | **`1,030` / `609,777`**（`431` 手写 `327,422` + `599` 入库生成 `282,355`） | **`1,019`** | **`3.065 h`** (`2.844h user + 0.221h sys`) | **`24m 17s`** (`1,456.85s`, `LEAN_NUM_THREADS=6 lake build`) | **`-12.7%` CPU / `-10.0%` 墙钟 vs `v2.2.0`**（`4.37×` CPU vs `v2.0.0`；`8,803` 作业，干净 0-cache 零 codegen/GLPK，`AxiomAudit.lean` 5/5 Std3）；tame 图 `576`（`-81.6%`）、LP 叶 `7,125`（`-37.2%`）；`0/0` 超 `2,000` LOC 豁免；峰值 RSS `5.83 GiB`（`max_sum_rss = 11.95 GiB`，`vm_pressure = 1`，`0` swap）；`.olean 221.3 MiB`（`-33.1%`）、`.olean.private 1.99 GiB`（`-15.6%`）、`.ir 63.6 MiB`（`-0.8%`）；**`1,019/1,019` `FastReplay` PASS（`20m 18s` / `1.675 h`，峰值 RSS `5.04 GiB`）**；**`599/599` `materialize_certs --all --verify` 比特精确一致** |
| **`v2.4` (`b3f15c8`)** | **`799` / `597,597`**（`441` 手写 `345,623` + `358` 入库生成 `251,974`） | **`788`** | **`2.631 h`** (`2.418h user + 0.213h sys`) | **`19m 33s`** (`-j6`) / **`17m 07s`** (`-j9`) | **`-14.2%` CPU / `-19.5%` `-j6` 墙钟 vs `v2.3`**（**`-29.5%` `-j9` 墙钟**，`5.09×` CPU vs `v2.0.0`；`8,341` 作业，`-j6` 并行效率 `95.2%`，干净 0-cache，`AxiomAudit.lean` 5/5 Std3）；`0/0` 超 `2,000` LOC 豁免；峰值 RSS **`2.95 GiB`**（`-49.4%`，`max_sum_rss = 9.07 GiB` `-j6` / `13.15 GiB` `-j9`，`vm_pressure = 1`，`0` swap）；`.olean 242.3 MiB`、`.olean.private 2.01 GiB`、`.c 71.9 MiB`；**`788/788` `FastReplay` PASS（`15m 19s` / `1.257 h`，峰值 RSS `1.99 GiB` [`-60.5%`]，最慢 `34.62s`）**；**`358/358` `materialize_certs --all --verify` 比特精确一致** |

---

## 2. 已落库里程碑（`fa663d405 → 9eae6b16c`）

- **`M1a` (`fa663d405`) & `M1b` (`03e914153`)**：纯数学 `Text/` 非 Direct 模块清零 `maxHeartbeats`（`45` 个文件现代 Mathlib 重写）。
- **`Wave 3C` (`c59c8fa8c`)**：`LP.DenseCore.Fleet.S7Cover*` SIMD 纯 `Nat` 内核 + `PentChunks` 直切（`3.94×`）。
- **`M4a` (`663b482a9`)**：Top 11 最慢/高 RSS 手写 Sound & Close 瘦身（`-87.5%` 编译 CPU，峰值 RSS `4.85 → 2.02 GiB`）。
- **`Wave 3E` (`e0f534575`)**：`Backport3/W0` DualChol + `+kernel`（`5.18×`）、`Bern2DCore`（`8.64×`）、`SymK2Kernel`（`4.24×`）。
- **`Wave 4I` (`e846e9273` + `151571260`)**：`21` 个 `PentHexDirect` & `QuadDirect` 胶水瘦身（`-9,450` LOC，`-47.7%` 编译耗时）。
- **`Wave 2C` (`8db348e55`)**：`StaticCert` 位打包 S7/S7A 内核（`1.91×–2.36×`，`SoundS7AKernel` RSS `-43%`）。
- **`M4b` (`459841654`)**：`14` 个慢速/高 RSS Sound & Close 模块（`-69.2%` CPU，`0 maxHeartbeats`，`0` warnings）。
- **`Stage M2` (`1a16bb756`)**：`Kepler/Geom/` 全 `10` 个文件现代 Mathlib 原生化（`-1,562` LOC，`0 maxHeartbeats`，`0` warnings）。
- **`Stage M4-Graphs` (`4095bbe3c`)**：`Graphs/StaticPeel/` `18/24` 文件 Mathlib 化（`15 → 0 maxHeartbeats`，指令 `-12.0%`）。
- **`Option B` (`219e5e8b4`)**：`LitRowsP3..P7` + `NodesS7`（**`311.77s → 31.14s = 10.0×`**，`-8,735` LOC，清零 5/6 超 2k 行文件与 10/13 `all_goals`）。
- **`Stage M4c` (`b77f60b0a`)**：`14` 个 Nli Sound & Close 模块瘦身（`434.67s → 205.54s = -52.7%`，`0 maxHeartbeats`，`0` warnings），**正式解锁 Dir 6b**。
- **`Stage M4d` (`c22aed149`) & `Stage M4e` (`b3e3085c2`)**：`LP/GeoCore` + `CoverBridge` `58` 文件与收官 `24` 文件全面清零（`-83 maxHeartbeats`，warnings `3,994 → 0`，`M4e` `-853` LOC / `-21.0%` CPU），**`LP/` 整柱毕业**。
- **`Dir 2` (`14e505f83`)**：4 族小分片合并（`838 → 316` 模块 **`-522`**，`Kepler.Spec 2,321 → 1,799`，`.olean 176 → 50.3 MiB`，CPU `-573.4s`）。
- **`Stage M4-Graphs2` (`7a263d482`)**：`Graphs/StaticCert/Sound*` 11 文件清零（`-172` LOC，`11 → 0 maxHeartbeats`，`464 → 0` warnings，`-26.6%` CPU），**`Graphs/` 整柱毕业**。
- **`Stage M4-NliEng` (`67afaf1bf`)**：`Nli/{Banks,Masters,Engines}` `37` 文件 Mathlib 化（`-887` LOC，`-138.82s` / `-39.7%` CPU，`39 → 0 maxHeartbeats`，`528 → 0` warnings，清零最后 `36` 处 `all_goals >= 3`）。
- **`LP SoundAlignA–F` (`6199cf570`)**：新增 `SoundAlignCore.lean` 参数化生成器（`9,473 → 2,903` LOC `-69.4%`，`119.98s → 9.05s = 13.3×`，`24 → 0 set_option`，`548 → 0` warnings）。
- **`Stage M3a` (`e104bed51`)**：`67` 个非 Direct `Text/` 模块消除 `setOfList`/`affDim` 遗留包装（`-440` LOC）。
- **`Stage M4-Direct` (`0539cafb2`)**：`PentHexDirect`/`QuadDirect` `26` 文件清零剩余 `25` 处 `maxHeartbeats`、`18` 处 `maxRecDepth`、`0` warnings、`-26.1%` CPU，**`Text/` 整柱毕业**。
- **`Dir 2 Batch B` (`e5547397d`)**：`nli_rest_compact` 合并 `153 → 45`（`-108` 模块，`-2,957` LOC，`-24.42s` CPU）。
- **`Dir 6b` (`06262fdc4`)**：Tier-3 按验证成本加权的 LP 割集剪枝（退役 `21` 条 `LpIneqs` + `32` NLI 分片 + `GroupALP.lean`，`Kepler.Spec -36` 模块，`-13,032` LOC，`-707.86s` CPU）。
- **`Stage M4-NliCertsC` (`6aaaa7b22`)**：`RestCompact`/`LpCompact`/`Assembly`/`TextBridges` `37` 个胶水文件清零（`-165` LOC，`-55.3s` CPU，`0 maxHeartbeats`/`maxRecDepth`/`all_goals`/warnings）。
- **`Stage M4-NliCertsA+B` (`f38c907c7`)**：`Tier1Diet`/`Has140`/`Backport3`/`DihT2`/`Gamma23`/`Kc`/`OxCompact/Masters`/`Rqwuddu`/`Slim`/`T11Direct`/`TskCell3` `89` 文件清零（`-1,219` LOC，`-195.0s` CPU，`457 → 0` warnings，`72 → 1` HB，`30 → 0` `all_goals`）。
- **`Stage M4-PostDir6b` (`ecf27ef5f`)**：`Dir 6b` 后 `LP`/`Nli` 收尾 `16` 文件清零（`-64` LOC，`213 → 0` warnings，`0` HB/`maxRecDepth`/`linter.*`，`23/23` Std3 公理，`19/19` 裸 `leanchecker` PASS；`LP` `59,361` LOC / `Nli` `145,029` LOC）。
- **`Stage M4-NliEng2` (`9eae6b16c`)**：`Nli/Engines/{LpCompact,RestCompact,OxCompact}` `22` 文件全面清零（`19 → 0 HB`、`22 → 0 RD`、`1 → 0 all_goals`、`396 → 0` warnings、单文件峰值 RSS `2.81 → 2.42 GiB`，`26/26` Std3 公理 + `26/26` 裸 `leanchecker` PASS；`Nli` `145,056` LOC），**`Nli/` 整柱与全仓五柱手写证明全部毕业**。
- **工程收口**：收紧 `check_antipatterns.py`（`all_goals` 白名单清零、`> 2,000 LOC` 仅余 `Hex.lean`）；修复发布仓 GitHub CI 静态闸全绿；`lean/lakefile.toml` `defaultTargets` 切为 `["KeplerSpec"]`。
- **已证否 / 止损归档**：**Dir 6a**（`FlatCoreV2` 6-构造子 Phase 1 `+5,365` LOC 仅换 `1.15×`，Phase 2 树缩减 `1.01×–1.04×` `NO-GO`）决定不合入 `main`。

---

## 3. 在飞与排队（Wave 1–3 已收官终验 `0248033`）

### Wave 1–3 性能战役已终验落库（`8967641 → 0248033`）
- **核心改动**：全仓启用 `autoImplicit = false`（`8967641`）；引入 `Analytic56` / `Gamma3fAnalytic56` / `AnalyticLp` / `AnalyticTetra56` / `AnalyticExt` / `Fermat5D` 解析引擎家族、`StaticCert S7A` 位打包表 + `T34FSS2`、`GoodListBK`；合并精简 `171` 个模块并重打包 `QuadDirect`、`PentHexDirect`、`Mx*`、`TskCell3`、`Masters`、`Tier1Diet`、`Backport3`；新增零 `unsafe` `lean/scripts/FastReplay.lean`（`-92% sys`）；瘦身 7 个引擎 `*Sound*.lean`（`497.6s → 197.6s`，`2.52×`）；对齐 `materialize_certs.py`（`92cd5d3`）与 `Cell3Certs` `@[expose]`（`0248033`）达成 **`807/807`** 干净克隆比特精确复现。
- **零缓存冷编（`LEAN_NUM_THREADS=6 lake build`，`0248033`）**：`9,379` 作业（`task-912` `1,296` + `task-953` `7` 尾模块）全部通过，墙钟 **`26m 59s`**（`1,619.00s`）、总 CPU **`3.510 CPU·h`**、单进程峰值 RSS **`3.88 GiB`**（`max_sum_rss = 14.77 GiB`，`max_vm_pressure = 1`，`0` swap）；`AxiomAudit.lean`（5/5）+ `Kepler.Spec`（4/4）严格标准三。
- **独立裸内核重放（`FastReplay`）**：**`1,303 / 1,303` PASS（`0` FAIL，`0` unchecked，`0` 前缀冲突）**，墙钟 **`22m 34s`**（`1,354.2s`）、模块累计 **`1.864 CPU·h`**（`6,709.89s`）、峰值 RSS **`3.68 GiB`**。

### `v2.1.0` 历史终验（`ee4c5bd`）
- **零缓存标准冷编译（`LEAN_NUM_THREADS=6 lake build`，`ee4c5bd`）**：`10,091` 作业全部通过，墙钟 **`45m 42s`**（`2,742.13s`）、总 CPU **`5.400 CPU·h`**、单进程峰值 RSS **`3.36 GiB`**（`0` swap）、公有 `.olean 321.1 MiB`。
- **全图独立核重验**：`1,656 / 1,656` 裸 C++ `leanchecker` PASS（`48m 44s` / `4.83 CPU·h`）+ `leanchecker-paranoid Kepler.Spec` PASS（`7.55s`）+ `AxiomAudit.lean` 严格标准三。
- **Rust `nanoda_bin 0.4.31` 外部核重验**：`leanexport` 导出 `Kepler.Spec.leanEval_delta_three_eq`（`2.8 GiB`，`1m 52s`）后 `nanoda_bin` **PASS（`rc = 0`）**，耗时 **`52m 09s`**，峰值 RSS `14.05 GiB`。
- **arXiv 技术论文定稿**：`paper/{main.tex,references.bib,Makefile,README.md,kepler_lean4.pdf}`（25 页 PDF，0 占位符）。

### 后续排队队列
1. **`v2.4` 极速推进战役（已收官终验 `b3f15c8`）**：合入 16 条速度与整合车道（`A1–A5`、`B4a`、`B2`、`B3`、`V2c`、`V7b`、`V4b2`、`V5b`、`B1-finish`、`B5a/b/c`）：`ConcavCerts` `296s → 32s`（`9.2×`），`SoundS7AzimFast` `FastReplay` `65.45s → 0.72s`（`90.9×`、RSS `5.04 → 0.24 GiB`），`SoundS7AzimMain` `77s → 12–14s`，`PentHexDirect` `FastReplay` `943.2s → 251.4s`（`3.75×`），`DenseCore` `FastReplay` `451.6s → 233.3s`（`1.94×`、RSS `7.58×` 下降），`W6_Wt0/Wt1/Cell3Certs` `48.6s → 16.5s`（`2.95×`），纯 `Nat` `noncomputable def` LCNF 清理（`WingAA1Core` `79.8s → 1.05s`、`WingDerivAA1Core` `47.9s → 0.89s`、`ConcavAA1Core` `27.2s → 0.85s`），并整合 `B5a/b/c` 共 `-180` 个碎模块。结果：`Kepler.Spec` **`1,019 → 788`（`-231`）**、tracked **`1,030 / 609,777 → 799 / 597,597`**；0-cache **`-j6` `19m 33s` / `2.631 CPU·h`（`95.2%` 效率，峰值 RSS `2.95 GiB`）**、**`-j9` `17m 07s`（`sum RSS = 13.15 GiB`，`vm_pressure = 1`）**、**`788/788` `FastReplay` `15m 19s` / `1.257 CPU·h` / 峰值 RSS `1.99 GiB`（最慢 `34.62s`）**、**`358/358` `materialize_certs --all --verify` 比特精确零 diff**。
2. **`v2.3` 数学捷径与引擎收敛战役（已完成 `8facb18` / `c483c8b`）**：见 [`docs/v23-optimization-backlog.md`](v23-optimization-backlog.md)。自 `0248033` 起合入 30 个提交：`Kepler.Spec` `1,303 → 1,019`，0-cache `-j6` `3.065 CPU·h` / `24m 17s`，`1,019/1,019` `FastReplay` `20m 18s` / `1.675 h`，`599/599` `materialize_certs --all --verify` 比特精确。
2. **外部平台提交与对齐**：`leanprover/lean-eval`（私有提交仓 `lispc/kepler-lean-eval` 已同步至 `0248033` / `d12e637`，**`1,303` 模块、原生 `autoImplicit = false`**，并已触发评测 `01a28db9-d199-72ec-b94b-8fbbdd874a57`）与 SAIR Mathathon P15。
3. **（已完成）默认 `autoImplicit = false`**：已在 `8967641` 合入 `lean/lakefile.toml` 并清零全仓 36 个隐式绑定依赖模块。
4. **可选清理**：移除已退出 `Kepler.Spec` 闭包的 4 个旧 `RestDagFast*` 源文件及剩余非阻断 linter info/warning。

---

## 4. 明确止损清单（不做项）
- 不合入高 LOC 膨胀换微弱加速的微内核改动（如 Dir 6a Phase 1）。
- 不重写 `PentHexDirect` 的 5/6 边形几何变分归纳。
