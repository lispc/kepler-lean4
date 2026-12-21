# AGENTS.md — 本仓库的现行硬规则

> 给所有接手本仓库的 agent。**先读完这份宪法，再动手。**
> 违反以下任何一条，产出作废。历史裁决演进见 [`DECISIONS.md`](DECISIONS.md)；完整雷区登记册见 [`docs/pitfall-register.md`](docs/pitfall-register.md)；最新独立审计与基线见 [`docs/AUDIT.md`](docs/AUDIT.md)。

## 1. 现状、终局口径与工具链

- **现行底线（真·标准三已达成，只准守牢不准回退）**：
  - `lean/Kepler/Final.lean`（`Kepler.the_kepler_conjecture_e2e`、`Kepler.the_kepler_conjecture`、`Kepler.spherePackingConstant_three_eq`、`Kepler.leanEval_delta_three_eq`）与单页独立审计入口 `lean/Kepler/Spec.lean` 的全部导出定理均严格依赖 **`[propext, Classical.choice, Quot.sound]`**（**零 `sorryAx`、零 `native_decide` / `Lean.ofReduceBool`、零自定义或跨证明器公理、零 `unsafe` / `implemented_by` / `@[extern]`**）。
  - 585 条历史图枚举 `native_decide` shard 已全部退役并由纯内核 `Graphs/StaticPeel` + `Graphs/StaticCert` Iso-DAG 替代；**永久禁止新增任何 `native_decide`**。
  - **禁止在本文件手抄动态指标**——实时冷编耗时、模块数、LOC 与审计遥测以 [`docs/AUDIT.md`](docs/AUDIT.md) 与 [`docs/priority-queue.md`](docs/priority-queue.md) 为准。
- **工具链与模块架构**：
  - 默认工具链 = **`leanprover/lean4:v4.37.0`** + 锁定 `mathlib4 v4.37.0`（`lean/lean-toolchain`、`lean/lake-manifest.json`），全仓启用 Lean 4 `module` 系统与 5-pillar 布局（`Kepler/{Geom,Text,Graphs,LP,Nli}/` + 顶层 `Statement` / `DensityBridge` / `Assembly` / `Final` / `Spec`）。
  - 历史 `4.32.2` / `4.36` 池与 **Text T3 93 模块冻结已解除**：`Kepler/Text/` 全部模块均可按规范重构、用 `grind` / Mathlib API 精简（但须保持零 `sorryAx`、零陈述漂移、通过静态闸与重放验证）。
- **唯一验收语言**：编排者**亲跑** `#print axioms`（`lean/scripts/AxiomAudit.lean` 或直接对目标定理），并通过 `scripts/run_leanchecker.py` 独立内核重放（不转述车道日志）。

## 2. 禁造边（最高优先）

- 严禁**新增** `axiom` / `sorry` / `admit` / `native_decide` / `unsafe` / `implemented_by` / `@[extern]` / 假定理。
- 严禁改陈述来让证明通过：顶层/接口陈述改动只走 **SF 通道**（`docs/statement-fix-proposals.md`）；核心定义改动只走 **DEF-FIX 通道**（`docs/def-fix-charters/`）。
- 不允许通过弱化或删除目标定理来“减行/提速”；任何重构必须保持 `Kepler.Spec` / `Kepler.Final` 导出签名与 `SafeVerify`（`--disallow-partial`）完全兼容。
- 严禁在 `lean/Kepler/**/*.lean`、`codegen/` 与活跃 `scripts/` 中写入本机硬编码路径（如 `/Users/...`、`c17_backup`、`check_antipatterns.py` 自动拦截）。

## 3. 车道纪律、目录与代码规范

- **隔离开发**：实验/大改动先在 `/tmp/<lane>/` 或 scratch 隔离验证，**不污染主仓 tracked 文件与只读 `.olean` 池**；正式落库产物按需备份至 `~/c17_backup/lane_snapshots/<lane>/`（**0 symlink**）。
- **异步与不限时（2026-11-22 裁决）**：子任务一律异步派发；**subagent 永不设置超时**（不得传 timeout 或用外部 killer 限时；物理内存护栏不是 agent 超时）。
- **五柱目录与卫生铁律**（由 `python3 scripts/check_antipatterns.py` 静态强制）：
  - 禁止新增 `*Auto*` / `*Part<N>` / `*Dirty*` / `*Legacy*` 文件；禁止 blanket `import Mathlib`；禁止新增非表类 `> 2,000` LOC 文件；大型字面量列表（≥ 80 行）必须标 `noncomputable def`。
  - `lean/Kepler/Text/` 根目录不放新模块，统一归入按主题划分的子目录（`Hypermap/`、`Fan/`、`Trig/`、`Packing/`、`Local/`、`Reduction/`）。
  - NLI 引擎统一放在 `lean/Kepler/Nli/Engines/`；优先收敛与复用（如纯 `Nat` `SI`/`SJet56`、`BernPoly`、`FermatPoly`），**避免再派生平行引擎分叉**。参考 [`docs/nli-algorithm-playbook.md`](docs/nli-algorithm-playbook.md) 与 [`docs/nli-checker-inventory.md`](docs/nli-checker-inventory.md)。
- **Codegen 治理规范**：[`codegen/README.md`](codegen/README.md) + [`codegen/REGISTRY.tsv`](codegen/REGISTRY.tsv)（静态闸 `python3 scripts/check_codegen.py`）。所有生成器落入 `codegen/<family>/` 并复用 `codegen/lib/{emit,slot_compile}.py`（3 行来源头 + `noncomputable def` + 禁造边与 `-/` 检查、单文件 `≤ 2,000` LOC）；**活跃证书全量入库（2026-12-20 裁决）**：所有被 `Kepler.Spec` 引用的生成 `.lean` 证书均显式 `tracked` 进 git（大族记 `TRACKED_WITH_MANIFEST`），使普通验证者只需 `git clone` → `cd lean && lake build` 即可直接验证；`codegen/` + 紧凑种子 + `manifest*.sha256` + `scripts/materialize_certs.py` 退居为**开发者/维护者再生与比特精确校验工具**。仅历史退役族保留 `.gitignore` / `IGNORED_WITH_MANIFEST`。

## 4. 本机编译与内存硬护栏

- **标准构建设定（`defaultTargets = ["KeplerSpec"]`）**：
  - 外部/全新克隆标准构建命令：`cd lean && LEAN_NUM_THREADS=6 lake build`（在 `≥ 64 GB` 机器可直接 `lake build`）；**永久禁止 `lake build Kepler`**（`Kepler` 通配 glob 仅供单模块成员声明）。
- **低内存 / 遥测 / 单模块受护编译**：
  - 内存受限批建：`python3 scripts/verify.py --max-jobs 5 --max-ram-gb 24`（自带内存与压力监控 + 模块耗时 TSV）；
  - 独立单文件：`nice -n 19 lean --threads=1 -o <out.olean> <src.lean>`（显式 `LEAN_PATH`，或经 `lake env`）。
- **全局并发硬闸（5 槽信号量，车道/并行任务）**：
  - 同一时刻全机 **`lean` 进程数 ≤ 5 ∧ `lean` 总 RSS ≤ 24 GB ∧ `kern.memorystatus_vm_pressure_level` < 2**（不以 `Pages free` 或 `swapused` 单独告警）。
  - 每车道 ≤ 1 个 `lean`（独立目标需逐个串行 `lake build`，避免单条多目标命令在 `LEAN_NUM_THREADS=1` 下并行派生多个 `lean`）；所有自写编译脚本必须通过原子目录锁 `/tmp/lean_slot{1,2,3,4,5}.d` 取槽并写入 `$slot/pid`（退出 `trap` 删 `pid` + `rmdir` 释放，**禁 `exec` 起 lean** 致锁泄漏），并内嵌孤儿自杀检查（`[ "$PPID" = "1" ] && exit 1`）。
- **Pool 纪律（0 symlink）**：建 island 池一律复制式（`cp -c -R` / `rsync -a --update`，**禁 `ln -sfn`、禁 `--ignore-existing`**），建完核查 `find <池> -type l | wc -l` = 0。

## 5. 落库与验收流程

- **验收 root = `Kepler.Final` & `Kepler.Spec`**（`lean/lakefile.toml` 命名 target `KeplerAcceptance` / `KeplerSpec`，且 `defaultTargets = ["KeplerSpec"]`）。
- **多车道快合模式（攒批合并火车 + `.olean` 热回填，默认启用）**：
  1. **单笔入轨（每线 1 个独立原子 commit；单车道仅局部验收）**：车道在隔离 worktree 内只编译与验证**本车道改动模块 + 直接下游消费者**（及 `#print axioms` 与静态闸），**严禁在单核（`LEAN_NUM_THREADS=1`）子车道内拉起全树 `lake build Kepler.Final Kepler.Spec`**（否则跨波次 `.trace` 差值会迫使单核重编数十个无关重型分片、白耗数十分钟；全链集成构建统一留给主仓多核波次 Checkpoint）。验收通过后主仓即时 `cherry-pick` 入轨（涉及生成族时同步提交重生成的 `.lean` 证书、种子与 `manifest*.sha256`）并执行**快检**——三道静态治理闸（`python3 scripts/check_codegen.py`、`python3 scripts/check_acceptance_targets.py`、`python3 scripts/check_antipatterns.py`）全 `PASS`、受影响族 `python3 scripts/materialize_certs.py --family <fam> --verify-only`（开发者重生成时用 `--verify`）100% 通过、`git status` 干净；无需每笔阻塞等待主仓单独重编全链 `Kepler.Spec`，可直接解锁并派发下一条依赖车道。
  2. **`.olean` 热回填（0 symlink、禁跨柱误覆盖）**：对无实质源码冲突（或仅调整 `check_acceptance_targets.py` / `REGISTRY.tsv`）的合并，且当前主仓无活跃 `lake`/`lean` 写 `.lake` 时，可在清理该车道 worktree 前用 `rsync -a --update`（**禁 `--ignore-existing`、禁 symlink**）将**该车道新增/改动模块及上游未在主仓漂移的受影响产物**（`.olean` / `.olean.private` / `.olean.server` / `.ilean` / `.trace`）回填至主仓 `lean/.lake/build/lib/lean/`，严禁盲目整目录覆盖主仓已更新的其他柱 `.olean`，回填后核查 `find lean/.lake -type l | wc -l` = 0，避免主仓与后续 worktree 重复冷编相同分片。
  3. **波次 Checkpoint（每 2–4 笔或波次收口必跑）**：在主仓执行一次受护全链增量构建直至 `Kepler.Final` / `Kepler.Spec`（`rc=0`，优先 `python3 scripts/verify.py --root Kepler.Spec --max-jobs 4 --max-ram-gb 24 --check-axioms` 或受护 `lake build`）并亲跑 `lean/scripts/AxiomAudit.lean`（全部导出定理严格 `[propext, Classical.choice, Quot.sound]`）；若跨线引入接口或编译回退，按独立原子 commit 快速定位修复后再进入下一波次。
  4. **终局铁证与对账（发布/大波次收官必跑，不信任何跨 worktree 回填缓存）**：全量 `python3 scripts/materialize_certs.py --all --verify` + 三道静态闸 + 完整 `Kepler.Final` / `Kepler.Spec` 校验 + 亲跑 `#print axioms` + 独立内核重放 `scripts/run_leanchecker.py --root Kepler.Spec --fast-replay` 100% 通过，并同步更新 [`docs/AUDIT.md`](docs/AUDIT.md) / [`docs/priority-queue.md`](docs/priority-queue.md) 中对应实测数。
- **单笔独立改动兜底**：非多车道攒批的独立改动，按静态治理全过 → 五槽受护编译至 `Kepler.Final` / `Kepler.Spec` → 亲跑 `#print axioms` & `leanchecker` → 单笔提交对账执行。

## 6. 文档纪律与遇难先查原版

- **三层权威序**：账本层（`docs/AUDIT.md` / `docs/priority-queue.md`）> 入口层（`README*` / `AGENTS.md` / `docs/README.md`）> 历史层（`DECISIONS.md` 旧条目 / `docs/history/` / `docs/archive/`，只增不改，纠错加 `ERRATA`）。
- **止损**：单件超过 ~450 行或 3 轮结构性卡死即止损交班；不确定标 `UNRESOLVED`，以机器证据（编译/`#print axioms`/反例探针）为准。**遇复杂数学先查原版** `reference/flyspeck/`（HOL Light）与 `reference/afp-flyspeck-tame/`（Isabelle AFP），不盲猜。
- **证否口径（2026-11-22 裁决）**：资源预算耗尽只产生 `PAUSE_COST` / `BUDGET_EXHAUSTED`，不得外推成数学 NO-GO；NO-GO 必须钉死具体对象（原命题 vs 某方法 vs 某优化目标）。

## 7. 高频机械雷区（精选 14 条；完整 80+ 条见 `docs/pitfall-register.md`）

1. **注释 lexer**：代码与注释正文（含引号内）禁字面 `-/`，否则提前闭合块注释。（PR-1/5）
2. **库形状**：`Nat.iterate` 右嵌套、`List.append` 左结合；`List.Disjoint` 为 `∀ ⦃a⦄, a ∈ l₁ → a ∈ l₂ → False`；`List.Perm` 裸文件写全名；`getElem_append_right` 的 `h₂` 具名传参。（PR-3/4/11）
3. **改写次序**：`rw` 只改首个匹配、`simp only [if_pos/if_neg h]` 改全部；`(ite c a b).2` 不 defeq，先 `by_cases`；`rw [← h]` 在 `getElem` 上 motive 报错用私有 `getElem_eq_of_eq`。（PR-6/10/12）
4. **签名先查**：`#check @Lemma.name` 再写；`Real.sq_sqrt` 证 `√(a²)=a`、`(√a)²=a` 用 `Real.mul_self_sqrt`；`OfScientific` 浮点字面量（如 `(9.0 : ℝ)`）与整数 `(9 : ℝ)` 不 defeq，用 `norm_num` 桥接。（PR-2/29/30）
5. **命名空间 ≠ 文件路径**：`unknown constant` 两成因 = import 面过窄 vs 声明 `namespace` 与文件路径不同——先 `rg -n "^namespace" <file>`，不要盲猜。（PR-4/7/73）
6. **验收双检**：`error=0` 与 `#print axioms` 缺一不可；`Set.ncard_eq_toFinset_card` 等 autoParam 会静默插 `sorryAx`。（PR-14/15）
7. **陈述禁 `let (a,b,c) = f x` 模式绑定**：defeq 打爆 heartbeats，改显式参数 + 等式前提。（PR-16）
8. **数学断言先跑反例探针**：`Coplanar` 两读法（Mathlib 秩 ≤2 vs Geom 存在形）不可混用。（PR-19/20）
9. **检索用 `rg` 禁裸 `grep` 扫仓**（会扫 `.lake` 卡数分钟）；`rg -r` 是 replace 不是 recursive。（PR-21）
10. **patch 头双侧必须 `a/lean/... b/lean/...`**，apply 后必查 `git status` 防路径漂移。（PR-26）
11. **量产文件批量错 → 改生成器整文件重生成**，不做正则热补丁。（PR-32）
12. **tactic 块行首 `-` 是 case bullet**：多行算术续行勿以 `-` 开头。（PR-35）
13. **池与锁铁律**：0 symlink、`rsync -a --update`（禁 `--ignore-existing`）、禁 `exec` 起 lean、发现无主锁先查 `pgrep lean` + 持锁进程再清理。（PR-36/37/72/74）
14. **命名冲突**：`open Foo (…)` 错一字整行失效；引入新桥接模块时防范 `targetFun` 等同名冲突，公用小定义单独拆小文件解耦。（PR-13）
