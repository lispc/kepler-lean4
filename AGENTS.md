# AGENTS.md — 本仓库的现行硬规则

> 给所有接手本仓库的 agent。**先读完这份 ~135 行宪法，再动手。**
> 违反以下任何一条，产出作废。历史裁决演进见 [`DECISIONS.md`](DECISIONS.md)；完整雷区登记册见 [`docs/pitfall-register.md`](docs/pitfall-register.md)。

## 1. 终局目标、工具链与验收

- **终局目标（2026-12-10 用户裁决升级）**：**真·标准三**——
  `#print axioms Kepler.the_kepler_conjecture_e2e`（`lean/Kepler/Final.lean`）=
  **`[propext, Classical.choice, Quot.sound]`**（**零 `sorryAx`、零 `native_decide`**）。
  - 当前在库的 585 条图枚举 `native_decide` shard 是**正在逐族清零的过渡基座**
    （`Kepler/Graphs/ProdCert/*` 纯内核 Iso-DAG 路线推进中：Tri 已落库、Quad/Hex/Pent 逐族替代；**绝不允许再新增任何 `native_decide`**）。
  - `Kepler.Assembly.textCapstone`（Text 锥）已是标准三、零 `sorryAx`；顶层三合一桥
    `lean/Kepler/DensityBridge.lean` 已直通 `SAIR/Sphere-Packing-Lean` 与 `lean-eval` 陈述。
- **唯一实时账本**：**绝不在本文件或 README 手抄动态债务计数**——所有实时 SORRIED、子债分解、在飞车道唯一出处为 [`docs/priority-queue.md`](docs/priority-queue.md)（报锥内 sorry 须给 `Text / Assembly` 分解）。
- **工具链（2026-12-01 / 12-10 裁决）**：
  - 默认工具链 = **Lean 4.32.2**（`lean/lean-toolchain`，`.lake` = 4.32 池，`.lake-432` 为兼容 symlink）。
  - 短期维持 4.32.2 冻结以保护 16+ GB 已编 `.olean`；原 4.36 Text 世界保留于 `.lake-436/`。
    等 585→0 与 NLI/hLP 收官（或旧 `Interval/Cases` 清空）后，在统一窗口联动完成 4.36+ 升级、Text T3 定义解耦与引擎迁入 `Kepler/Nli/Engines/`。
- **唯一验收语言**：编排者**亲跑** `#print axioms`（不转述车道日志）。

## 2. 禁造边（最高优先）

- 严禁**新增** `axiom` / `sorry` / `admit` / `native_decide` / 假定理。能改内核 `decide` 的必须改。
- 严禁改陈述来让证明通过：陈述改动只走 **SF 通道**（`docs/statement-fix-proposals.md`，路径不可移动，`auto_gate.sh` 依赖它）；定义改动只走 **DEF-FIX 通道**（`docs/def-fix-charters/`）。
- 严禁删 `sorry` 假装关闭；删除面必须恰好等于被真证的声明。
- 上游为假桩时判 **BLOCKED** 并报告，不绕着假桩凑证。

## 3. 车道纪律与必读规范

- **隔离开发**：车道在 `/tmp/<lane>/`（APFS 拷贝或独立副本）工作，**主仓 tracked 文件与 `.lake` 对车道只读、零改动**；产物（`patch.diff` / `DELIVERY.md` / `logs/`）备份至 `~/c17_backup/lane_snapshots/<lane>/`（**0 symlink**）。
- **异步与不限时（2026-11-22 裁决）**：子任务一律异步派发；**subagent 永不设置超时**（不得传 timeout 或用外部 killer 限时；物理内存护栏不是 agent 超时）。派单记录与发信回执同批落账；1 小时无产出可发一行状态检查。
- **新 NLI 车道开工前必读**：
  1. [`docs/nli-algorithm-playbook.md`](docs/nli-algorithm-playbook.md) — 30 秒算法选型决策树、十大武器库（`BernPoly`/`Has1`/`K2T`/L4 等）、代码瘦身 5 条铁律与反模式；预计墙钟 **> 5 h** 或单叶成本明显高于 HOL 基线（> 3×）须先汇报审批，严禁盲跑暴力农场。
  2. [`docs/nli-checker-inventory.md`](docs/nli-checker-inventory.md) — **「黄金 4 件套」准入**（新债仅限 `BernPoly` / `K2T` / `Has1` / 紧凑 `OxIsland`，禁止在 `TaylorCert/` 派生新分叉；新引擎一律放 `lean/Kepler/Nli/Engines/`；历史活引擎与 `CertTM` **永久冻结/退役**）。
- **Text 模块规范**：[`docs/text-hol-index.md`](docs/text-hol-index.md)（`python3 scripts/gen_text_hol_index.py` 重建）列出全部 `Kepler.Text.*` 模块的 HOL `.hl` 对应与 `T0/T1/T2/T3` 爆炸层级（**T3 93 模块在 4.32 池冻结不动**）。**目录铁律**：禁止再把新 NLI/LP 放进 `lean/Kepler/Text/` 根目录；禁止新增 `*Auto<N>` / `Part<N>` 或 >2,000 行巨石文件，新 Text 模块放入按章节划分的子目录（`Tame/`、`Local/`、`Packing/` 等）。
- **Codegen 治理规范（2026-12-10 确立）**：[`codegen/README.md`](codegen/README.md) + [`codegen/REGISTRY.tsv`](codegen/REGISTRY.tsv)（静态闸 `make check-codegen`）。所有新生成器落入 `codegen/<family>/` 并复用 `codegen/lib/{emit,slot_compile}.py`（3 行来源头 + `noncomputable def` + 禁造边与 `-/` 检查）；**进 git 硬门槛**：`≤ 20` 文件且 `≤ 5,000` 行可 tracked 进 git，超出则一律走 `.gitignore` + 生成器 + 紧凑输入 + `manifest.sha256`。

## 4. 本机编译与内存硬护栏

- **永久禁止裸 `lake build`（多目标 / 全树 / Assembly / shard）**：`lake` 无并发上限，默认全核扇出（12 路 × 10+ GB RSS）会直接触发 swap 枯竭与 macOS kernel panic。
- **唯一合法编译方式**：独立单文件 `nice -n 19 lake env lean --threads=1 -o <out.olean> <src.lean>`（或直调 `lean` + 显式 `LEAN_PATH`）。
- **全局并发硬闸（5 槽信号量，2026-12-10 放宽）**：
  - 同一时刻全机 **`lean` 进程数 ≤ 5 ∧ `lean` 总 RSS ≤ 24 GB ∧ `kern.memorystatus_vm_pressure_level` < 2**（不以 `Pages free` 或 `swapused` 单独告警）。
  - 每车道 ≤ 1 个 `lean`；所有编译脚本必须通过原子目录锁 `/tmp/lean_slot{1,2,3,4,5}.d` 取槽、退出 `trap` 释放（**禁 `exec` 起 lean**，否则 trap 不触发致锁泄漏），并内嵌孤儿自杀检查（`[ "$PPID" = "1" ] && exit 1`）。
- **Pool 纪律（0 symlink）**：建 island 池一律复制式（`cp -c -R` / `rsync -a --update`，**禁 `ln -sfn`、禁 `--ignore-existing`**），建完核查 `find <池> -type l | wc -l` = 0。`LEAN_PATH` 首个含 `Kepler/` 的目录独占解析。
- **CertShards 历史 precompile 口径**：若需重建旧 `CertShards`（580 R 族），须走 `precompileModules` + `--load-dynlib`（实测 13.9×），但正常优先走 `ProdCert` 纯内核替换。

## 5. 落库与验收流程

- **验收 root = `Kepler.Final`**（`lean/lakefile.toml` 命名 target `KeplerAcceptance`，roots = `["Kepler.Final"]`；`defaultTargets = ["KeplerText"]` 仅含 Text 锥，**不是**全库验收；静态自检 `python3 scripts/check_acceptance_targets.py` / `make acceptance-check`）。
- **标准落库四步法**（`auto_gate.sh` 的全树 Text roots 构建步已永久禁用）：
  1. **备份与静态审计**：车道产物先备份至 `~/c17_backup/lane_snapshots/<lane>/`（0 symlink）；核查零新增 `sorry`/`admit`/`axiom`/`native_decide`；检查 `git status` 严防混入并发会话文件。
  2. **主仓五槽受护编译**：按拓扑序单文件编译新/改模块 → 视涉及范围重编 `Kepler.Nli.Assembly.Nli` / `Kepler.Assembly` / `Kepler.Final`（改 `Assembly.lean` 必重编 `Assembly.olean` `rc=0`，不信旧 olean）。
  3. **编排者亲跑 `#print axioms` 与根面比对**：对每条新闭合定理验证 `[propext, Classical.choice, Quot.sound]`（0 `sorryAx`）；复跑 `Kepler.the_kepler_conjecture_e2e` 与基线逐字节 diff（除非本笔刻意消去 `native_decide` shard）。
  4. **单笔提交与对账**：一个落库一笔 commit（`git add` 精确指定本笔路径）；更新 `docs/priority-queue.md`（及涉及的 live 战役文档）。

## 6. 文档纪律与遇难先查原版

- **三层权威序**：账本层（`docs/priority-queue.md` / `docs/trust-base.md` / `docs/e2e-reachability-map.tsv`）> 入口层（`README*` / `AGENTS.md` / `docs/README.md`）> 历史层（`DECISIONS.md` 旧条目 / `docs/history/` / `docs/archive/`，只增不改，纠错加 `ERRATA`）。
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
