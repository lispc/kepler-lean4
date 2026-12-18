# Pitfall Register — 全仓雷区登记册

> **LIVE** — 雷区唯一全文登记处；AGENTS §7.1 只留 ≤20 条精简版。
>
> **定位（2026-11-19 用户裁定：AGENTS §7.1 最多维护 20 条）**：本册是雷区的
> **唯一全文登记处**；`AGENTS.md` §7.1 只保留 ≤20 条现行高频条的精简版。
> **维护规则**：
> 1. 新雷区先入册（全文 + 出处 lane + 日期），再视频率晋升 AGENTS；
>    晋升条件 = 两周内 ≥2 车道踩中，或属禁造/锁/池级基础设施事故。
> 2. AGENTS 满 20 条时，最低频者降级回本册，AGENTS 只留映射行。
> 3. 编号沿用历史号（PR-N ↔ 原 AGENTS §7.1-N），不改号——外部文档大量引用
>    `§7.1-N`；合并条目在 AGENTS 侧标注合并的 PR 号。
> 4. 降级 ≠ 作废；只有精确反例/勘误才作废（加 ERRATA 标记，不删原文）。

## 0. AGENTS §7.1 现行 20 条 ↔ PR 号映射（2026-11-19 重组）

| AGENTS 条 | 内容 | 吸收的 PR |
|---|---|---|
| 1 | 注释 lexer（字面 `-/` + comment-depth） | PR-1, PR-5 |
| 2 | 库形状（iterate/append/Disjoint/nodup/Perm/getLast!） | PR-3, PR-4, PR-11 |
| 3 | 改写次序（rw 首匹配 / ite .2 / getElem motive） | PR-6, PR-12, PR-10 |
| 4 | 签名与展开先查再写（eq_N / 实参序 / sq_sqrt 方向 / 括号 / HOF 拆分） | PR-2, PR-29, PR-30, PR-31, PR-28 |
| 5 | 本树无 Mathlib tactic（tauto→grind） | PR-8 |
| 6 | unknown 先查 import 面；负探针按最新叶闭包 | PR-4 尾注, PR-18 |
| 7 | grep 命中 ≠ 声明 | PR-7 |
| 8 | open 错名整条失效 | PR-13 |
| 9 | error 计数 0 与 axioms 双检 + autoParam 污染 | PR-14, PR-15 |
| 10 | 陈述禁 let 模式绑定；陈述写法变更记 DIFFERS | PR-16 |
| 11 | 数学断言先反例探针；Coplanar 两读法不混用 | PR-20, PR-19 |
| 12 | shell 一律 rg；`-r` 是 replace | PR-21 |
| 13 | 状态以事实源为准（通知双向假 / wire / mtime 收账 / sync_lean 例行） | PR-22, PR-24, PR-23, PR-34 |
| 14 | def 勘正双重对表；视同陈述改动 | PR-25 |
| 15 | patch 头双侧路径 + rename 事故签名 | PR-26 |
| 16 | 长上下文退化 → fresh；编排者 3 轮止损 | PR-27, PR-33 |
| 17 | 量产批量错 → 生成器整文件重生成 | PR-32 |
| 18 | tactic 块行首 `-` 是 bullet | PR-35 |
| 19 | 池纪律：复制式 island、禁 ln -s、.lake 只读、LEAN_PATH 独占解析 | PR-36, PR-9 |
| 20 | 锁纪律：禁 exec 起 lean（丢 trap）；无主锁取证后清 | PR-37 |

未入 AGENTS 的册内条目：PR-17（已 ERRATA）、PR-38–49（handoff 五条 + 2026-11-19 新增八条：linarith 原子化 / 短命脚本重写 / 时间戳实测 / guard-槽序 / 判死公式核对 / 语法恢复假绿 / 拷入核源池零链接）。
外部散件索引见 §F。

---

## A. Lean / tactic 陷阱

**PR-1 注释正文禁字面 `-/`**（同车道 6 次、跨车道多次）：哪怕在引号内，lexer
照样提前闭合注释，后续 `import` 全变垃圾。注释框统一用 `└──…` 收尾。

**PR-2 def 展开先查方程引理**：`rfl`/`show` 失败时先 `#check foo.eq_1/eq_2/eq_3`
——RHS 常是 Prop-ite 而非 `bif/cond`，按 `cond` 写必错。

**PR-3 构造树方向**：`Nat.iterate` 右嵌套、`List.append` 左结合（`infixl`）；
pow/拼接目标必须按此摆。

**PR-4 List 形状与 import 面**：`List.append_eq_nil` 不存在；
`List.getElem_append_right` 的 `h₂` 须具名传参；**`List.Disjoint`（Batteries
Data/List/Basic.lean:544）真实形状 `∀ ⦃a⦄, a ∈ l₁ → a ∈ l₂ → False`**，
收口用 `(hdisp hx1 hx2).elim`；`List.nodup_append` 第三分量才是裸两变量
`∀ a, a∈l₁ → ∀ b, a∈l₂ → a≠b`；互转各需一个 lambda。尾注：`#check` 报
unknown identifier 时先怀疑探针 import 面，再怀疑存在性（2026-11-10 有车道
因 bare-prelude 误判 `List.Disjoint` 不存在）。

**PR-5 批量改注释先跑 comment-depth 核查**（`/-` 与 `-/` 计数），否则层次归零。

**PR-6 `rw` 只重写首个匹配**：`simp only [if_pos/if_neg h]` 重写全部匹配 if；
LHS/RHS 各带同条件 `if` 时 `rw [if_pos]` 只改一边，会伪造「类型不匹配」假象
（j3def 连续 8 轮，一替换即全绿）。另：`exact f a _ (by tactic)` 里元变量与
tactic 实参求值次序有坑，显式给实参。

**PR-8 本树无 Mathlib tactic**：`tauto` 不可用（unknown tactic）⇒ 命题收口用
core 的 `grind`（j3def T9 五处一次通过，产物标准三）；`simp only [...]` 的
unusedSimpArgs linter 警告不影响 RC。

**PR-10 `rw [← h]` 在 `getElem` 上 motive 不 type correct**（依赖索引）：改私有
`getElem_eq_of_eq`（证明无关，`rfl` 级）+ `rw` 该等式。

**PR-11 命名法与参数名**：`Perm` 的 `~` 是 scoped notation——裸文件写
`List.Perm xs xs'`；`List.getD_eq_getElem` 界证明参数名是 `hn`（非 `h`）。

**PR-12 `(ite c a b).2` 不 defeq `ite c a.2 b.2`**（`c : Bool` 变量表达式时
Decidable 不归约）：别用 `change` 推进 ite 分支；先 `rw [show β = ite形 from rfl]`
展开本体，再 `by_cases` + `if_pos/if_neg`。

**PR-13 `open Foo (fList eList …)` 写错一个名字整条 open 失效**，且只报该名一处，
随后满屏 unknown identifier ⇒ 先核 `#check` 真实命名空间（`fList`/`eList` 在
`Kepler.Assembly`，不在 `Reduction5`）。`getLast!` 按前缀构造子递归
（`(l++[a]).getLast! = a` 走 `getLastD_concat`；`l.reverse.getLast!` 需对
`l.reverse` 用再 `reverse_reverse`）。

**PR-16 陈述里写 `let (a,b,c) = f x` 模式绑定，最终 defeq 检验打爆 heartbeats**
（实测 8M 仍爆）⇒ 改显式 `a b c` 参数 + 假设 `h : f x = (a,b,c)`，前提/结论
一字未改（j3-t9c2 T9D：115 s）。陈述写法变更（含 defeq 等价）必须记 DIFFERS。

**PR-28 `HasDerivAt` 链嵌套 add 的 HOF 贪心值拆分**（2026-11-18 ox3q1h S2a）：
`refine HasDerivAt.add` 的 unifier 贪心拆分与 piece 树分组不一致时逐层 mismatch。
对策 = hfun 分组括号重写：`have hfun : (fun t => poly) = fun t => (组₁)+(组₂) :=
by funext t; unfold D; ring`，然后 `rw [hfun]`。

**PR-29 Mathlib 实参序双坑**（同日连环实证）：`HasDerivAt.const_mul (c) (hc)` c 在前；
`hasDerivAt_const (x) (c)` x 在前。新引理首次使用先 `#check @Lemma.name`。

**PR-30 `Real.sq_sqrt` 是错引**：证 `(√a)² = a` 用 `pow_two` +
`Real.mul_self_sqrt hx`；`Real.sq_sqrt` 证 `√(a²)=a`（方向不同）。同文件踩两次。

**PR-31 整值最外层必须括号**：`Term / (DEN) x1` 中 `(DEN) x1` 被吃成函数应用。

**PR-32 生成器整文件重生成 > 增量正则补丁**（2026-11-18 ChainBatch1：kn-wrap
正则截断供给行 12 处）——量产文件批量错时不做增量补丁，改参数重跑生成器。

**PR-35 tactic 块行首 `-` 是 case bullet**（2026-11-18 S2a）：多行项续行以 `-`
开头被解析为 bullet → 后续全乱。续行 `-` 挪到上一行行尾（`… -\n    (…)`）。

**PR-48 语法错误后的 parse recovery 照样建声明，`#print axioms` 会假绿**
（2026-11-19 ztg-bernstein-pilot 编排者探针实证）：定理签名写成
`(x1 : ℝ, x2 : ℝ, …)` 逗号 binder（Lean 4 定理签名不收）⇒ 单点语法错误、
RC=1、不写 olean；但 Lean 的错误恢复**仍把该名声明进环境**，文件尾
`#print axioms <该名>` 照样打出「does not depend on any axioms」——
自审计行在**签名已损坏**的前提下假绿。探针三行复现：
`theorem t (x : Nat, y : Nat) : Nat := x + y` + `#print axioms t`
→ 一条 error + 一条假绿。这是 AGENTS #9「error 计数 0 与 axioms 双检
缺一不可」的最硬实证：**只看 axioms 行会收下一个陈述已损坏的定理**。
推论：任何文件的文件尾自审计在 error≠0 时全部作废；发射器顶层模板与
量产模板必须同构（本例量产 2,427 条全空格形 ✓、顶层 1 条逗号形 ✗）。

**PR-62 `whnf` 把含 `dInv` 的 DC 项展开到 `Int.log2`，符号实参下 260–313 s**
（2026-11-25 wt1-emission-pilot-w1）：`DC` 区间算子的 `dInv` 走 `Int.log2`
（良基递归）；项里带符号实参时，`exact`/`rfl` 的 `whnf` 会一路展开，
单条 `exact dMul_mem (dMatanD_mem …) …` 实测 **290 s**（总编译 313 s），
孤立一个 `rfl` 投影等式 **260 s**（4 例探针 >10 min）。对策：把"头在
`dMul … dInv` 之下"的 AD 槽定义成 `@[irreducible] def`（`sqrtSlot`/`matanSlot`）
+ 等式引理，证明走 `change`→`rw [slot_eq]`→`exact`；**编译 313 s → 5 s**。
内核仍可计算**闭合**输入（只挡 elaborator 透明性），不影响 `decide`/`norm_num`
收尾。出处：`DCJet.lean` 的 profiler（`logs/dcjet_prof`）。

**PR-63 DC 树的 kernel 归约三则（2026-11-25 wt1-emission-pilot-w1 / M7，全部实测）**：
① **复合项 `rfl` 会 `maxRecDepth` 爆炸**：`rfl` 证
`dSub (dDiv (dMul HALF PIbr) ⟨S⟩) (dDiv ⟨T⟩ ⟨A⟩) = ⟨lit⟩`，在 `maxRecDepth 2e6`
下栈溢出，**而每个子项与每步单独求值全绿** ⇒ 规则：**一 op 一引理、平面字面量
操作数、`rw` 拼装**；任何复合 `DC` 项都不许交给 `rfl`/`decide`（`dMatanMir`/
`dMatanD` 各拆 6 步）。
② **`⟨f1, f2, f3⟩` 造 `JetMem` 可 >60 s**（匿名构造子字段类型要展开 def，撞上
`DC` 结构字面量）：同证明改 `refine ⟨…, ?_, ?_⟩` + `simpa [JDlt] using …` 瞬时。
③ **`decide` 不许展开树**：slack 定义里写 `V := Pt.JTop.value` 时 `decide` 归约
`slackZ` → 点树 → 撞上 `dSqrt` 永久卡死；改 `V`/`G` 为**字面量 def**，用桥接引理
（`V_mem`/`G*_eq`/`G_mem`）接回树槽，slack 1.4 s 收敛。出处：`m7/M7-STATUS.md` §3。

**PR-64 `DC` 端点括号跨 dyadic scale 直接取 hull 不 sound，必须先 `dRescale`**
（2026-11-25 `wt1-dcmatan-mono-w1` 实测）：区间算子的输出与实参箱常落在**不同 k**
（实测 `dMatanDNeg` k=199、`dMatanD` k=201、箱 k=200）；把 `⟨k1, lo, hi⟩` 的端点与
`⟨k2, ·⟩` 的端点混进同一个 `⟨A.k, ·, ·⟩` 会**静默错证书**（自测 hull 得
`[-0.644, -0.515]`，真范围 `[-1.289, -0.258]`）。对策：`DCMatanMono.dRescale k B`
（精确左移 + 外向 floor/ceil，`dRescale_mem`）把两端先归一到 `A.k` 再取 hull；
生成器发射 hull 时必须显式 rescale，不许假设 scale 相同。出处：`DCMatanMono.lean` §1。

**PR-65 同机多车道：清 orphan 只许按自己的 `--root` 精确匹配，禁按 comm/RSS 猜**
（2026-11-26 `wt1-bulk-c-w1` 实事故）：三车道并行量产时，bulk-c 用
`ps -eo pid,ppid,etime,rss,comm | awk '$5=="lean"'` 找"自己的 orphan"，把 bulk-a 的
在飞编译（`--root /tmp/wt1-bulk-a-w1/lean`）误杀：受害者 rc=−15、RSS 只剩 668 MB
（lake shim，lean 未长起来）、日志仅 "/usr/bin/time: command terminated abnormally"、
无 error/sorryAx —— 这是"外部 SIGTERM"的标准签名，**不是**证明失败。
规则：① 优先不 kill，靠 PPID=1 自杀检查 + 自然结束；② 确需清理时
`ps -o pid,ppid,command` 核对**完整命令行**里的 `--root <本车道>`；
③ 看到 rc<0 ∧ error=0 ∧ olean 缺失 → 归因外部信号、原文件重编（不计真失败）；
④ 平台 ~60 min 整组杀后台命令是**恢复事件**（无 orphan），分段 ≤55 min + 按
`summary.tsv` 跳过已完成箱续跑，不许用外部 killer 给自己的 lean 限时。

**PR-66 bash `$PPID` 是启动快照，循环里的孤儿自检不会触发**
（2026-11-26 `wt1-l1bulk-c-w1` 实测）：脚本用 `nohup … &` 启动后被 reparent 到 1，
而 `[ "$PPID" = "1" ]` 读的是**解释器启动时**的 PPID（仍是旧父进程），所以段内
178–190 箱在成为孤儿后继续跑完。**逐轮孤儿自检必须 `ps -o ppid= -p $$`**（或
`/proc/$$/stat`），不能用 `$PPID`。配套两条：`python3 -I` 不把脚本目录加入
`sys.path`（`gen_m9.py` 导入 `dcrep`/`node_table` 会 `ModuleNotFoundError`；修法 =
`runpy` + 显式插入生成器目录，生成器本体不改）；`--root <lane>/lean` 不会劫持
`Kepler.*` 的 import（PR-36/9 的担忧在本次 74×RC=0 下未出现，负探针仅
`unknownIdentifier`）。

**PR-67 `lean -o` 验收有两个静默失败面**（2026-11-28 `nli-signcert-gapA-w1` 实证，
花了 9 次 100 s 重编）：
(a) `grep -c "error:"` **漏** `error(lean.dependsOnNoncomputable):` 这类带括号的
error 形式。一个文件可以「error: 计数 0 + `#print axioms` 正常」但 olean **静默不写**。
验收必须用 `grep -cE 'error(\(|:)'`，并同时检查 **olean 文件存在**与
`#print axioms`（三件缺一不可）。
(b) `lean -o <path>` 的**文件名必须等于模块名**（大小写逐字符）；名字不匹配时
RC=0 但产物不写。复验时先 `ls -l <olean>` 再谈通过。

**PR-70 4.36 elaborator 会 δ-展开「当作项使用的常量」的证书体；`@[irreducible]` 救不了；修法 = 绕开常量就地重推 + rw 局部假设**（2026-11-30 `wt0w-f263-fix-w1` 实证，=`nli-436-depth-fix-w1` 回归的通用修法）：

- **现象**：`theorem P<k>pass` 陈述本身绿（`#check P0pass` OK），但把它**当项应用**
  （`exact P0pass x hx`、甚至 `#check (P0pass : <类型>)`）在 4.36 默认 `maxRecDepth`
  下爆 `maximum recursion depth`。`trace.Meta.isDefEq.delta` 显示：统一 `sStep` 实参时
  elaborator 把 `sStepG ↦45、stdStep ↦45、Fold ↦45、NNode2.op ↦137…` 整条证书体
  δ-展开。4.32 同文件全绿 ⇒ 不是数学问题，是 elaborator 行为差异。
- **失效修法矩阵（V0–V9 + P1，全实测 rc=1）**：所有把常量当项的写法全灭
  （`rw ←`/`apply`/`simpa`/`congrArg`/`have`+传输）；**`@[irreducible] def P<k>pass`
  也不行**——delta trace 显示展开的是 `sStepG` 不是 wrapper 本身，irreducible 没碰到痛点；
  4.36 还拒绝在 theorem 上设 reducibility 属性 ⇒ proof-only 改写全部死路。
- **有效修法（H1，wt0w-f263-fix-w1 选定）**：leaf 不再引用贵常量，就地用**底层原件**
  重推 `sRoot` 形命题（该路径 elaboration 便宜，对照 H5 实测绿），再 `rw` 打在
  **局部小假设**上收口：
  ```lean
  have h : ∀ x ∈ Box, 0 < (sRoot cert ctx (sStepG cert ctx)).f x :=
    @checkNLI2_sound pre0 cert ctx (sStepG cert ctx) (sStepG_sound cert ctx) hcheck
  rw [P0sRoot_f263] at h   -- rw 局部 h，不打在巨常量上
  exact h
  ```
  常量原样保留（陈述/数据/信任零变化）；无属性、无 depth 选项 ⇒ 文本工具链中性，
  4.32 同文字直接复编。
- **同类先例**：CQITNPEA 的 `by decide +kernel`（`2627fd51`）同族——4.36 elaboration
  深度墙的修法家族 = ①绕开 elaborator（`decide +kernel`）②绕开贵常量（H1 就地重推）。
  遇 4.36「常量绿、应用爆」先跑 delta trace 找真正被展开的符号，再从矩阵挑修法；
  生成文件走生成器侧整文件重发（§7.1-17），不做增量正则。
- **2026-11-30 `c549-leaf-assembly-w1` 精化（PR-70b）**：墙的机制可进一步钉死——不是
  「把常量当项」本身，而是应用 `checkNLI6_sound` 时**结论里的结构投影**
  `SJet.f (sRoot … sStepC)` 被 elaborator `whnf`：`SJet.f` 强制展开 `sRoot` ⇒
  `match Fold sStepC cert.nodes []` ⇒ 具体 step 把 93 节点 DAG 整折
  （`diagnostics` 实测 `Fold ↦ 83`、`sStepC ↦ 83`）。H1 原字面式（直接项 /
  `have` 全标注 / lambda / wrapper / `let`）实测全 rc=1。有效新式 **H2**（零 attribute、
  零 option）：
  ```lean
  generalize h : sStepC = s
  have hh : ∀ x ∈ D, 0 < (sRoot cert ctx s).f x :=
    checkNLI6_sound pre cert ctx s (h ▸ hstepC) check
  exact hh
  ```
  变量 step 的 `Fold` 只展 1 步即 stuck；`#print` 存证证明值仍是 `sStepC` 的具体实例。
  备用：`attribute [local irreducible] sRoot` / `sStepC` 亦 rc=0（跨文件非 local 属性被拒）。
  选择顺序：H2（局部、可移植）> local irreducible（依赖文件布局）> H1（仅当结论无
  `SJet.f (sRoot …)` 投影时）。

**PR-71 new-file patch 缺 `@@` hunk 头 ⇒ `git apply` 空洞成功、落盘 0 字节；apply rc=0 ≠ 内容落盘**（2026-11-30 `c549-stmt-bridge-w1` 实证）：

- **现象**：lane 交付 patch.diff 有 `diff --git`/`new file mode`/`index`/`+++` 头与
  448 行 `+` 正文，但**无任何 `@@` hunk 头**（`rg -c '^@@'` = 0）。`git apply --check`
  PASS、`git apply` rc=0、`git status` 显示新文件存在——文件却是 **0 字节**。
- **拦截点**：编排者闸首跑 0.04 s 退出「声明全查无」，不是闸逻辑错而是输入空；
  `apply --check` PASS + apply rc=0 双绿**都不是**内容落盘的证据。
- **对策**：落库前固定三查：① `rg -c '^@@' patch` ≥1；② apply 后 `wc -l`/`shasum`
  与交付 src 逐字比对（本例 `git hash-object src` = patch index 行 `11415ff5…`
  吻合后按 src 恢复，修正版 patch 从落库 commit 重生成入快照 + PATCH_DEFECT.md）；
  ③ 落库 commit message 记 patch 缺陷出处。（PR-15 姊妹条：那条管 a/b 前缀与
  rename 误判，这条管 hunk 头缺失与静默空文件。）

**PR-68 车道内用户批准可能不同步到编排者；untracked 文件也破坏 clean-tree 假设**
（2026-11-28 `signcert-curv6-centered-w1` 实证）：子 agent 可在车道内直接收到用户
批准（“Run the 51-box closure”），但该消息因 UI 问题未进入编排者会话；DELIVERY
写“用户明批”时，编排者不能仅凭自身会话历史判假，应先向用户复核。另：收线时主仓
有一个未跟踪的同内容 `Gamma4SignWindow.lean`；`git status --porcelain` 的 `??`
行同样会破坏编排者的 clean-tree 假设，落库前必须清点（untracked ≠ tracked，
但仍要处理，不能默认主仓干净）。

**PR-69 车道 `artifacts/oleans` 是扁平命名；回灌主池必须显式映射树路径**（2026-11-30
编排者实证）：`shard-precompile-436-w2` 的 `artifacts/oleans/` 文件名为
`QuadR_K068.olean` / `PentR3_K004.olean`（非树形）；编排者按「相对路径直接 cp」
把 88 个 olean 落到主池根（`.lake/build/lib/lean/QuadR_K068.olean`），池内
`CertShards` 计数不动且产生 88 个错位文件。签名：`find <池> -maxdepth 1 -name
'*_K*.olean'` 非空 + `Kepler/Graphs/CertShards` 计数不变。处理：确认全为新建
常规文件（非 symlink）后删除，改用显式映射
`QuadR_K*.olean → Kepler/Graphs/CertShards/QuadR/K*.olean`、
`PentR3_K*.olean → Kepler/Graphs/CertShards/PentR3/K*.olean` 重灌；重灌后
`find <池>/Kepler/Graphs/CertShards -name '*.olean' | wc -l` 应 = 580。

**PR-76 `pAtanJet` 的 value 通道是常量 `[-1,1]`，`pVB`/`dAtanOK` 只是 guard**
（2026-12-03 `tag11-halfatn-packed-w1` 工单勘误实证）：`PackedJetX.lean:182-186`
的 packed atan value 恒为 `[-1,1]`；`dAtanOK`/`pVB` 的 `|t|≤1` 只决定节点能否
走 packed atan，**不提供值界**。推论：① 依赖 packed atan 值精度的终端
（如 `pCheckXTerm`）在 γ4 上必为假，除非另加 tight 值通道；② halfatn4 /
`π/2−atan(1/t)` 重写只换参数、不解决值通道，仍要新规则 + `Fcert_eq_target`
桥；③ 正确解 = checker 级 tight 值通道 `f≤atan≤g` on `|t|≤1/2`、guard 外回落
delegated（`PackedAtanTight`/`PackedRuleXTight`，`4744a38f1`）。误判代价：
route A premise 作废（413→763 节点、≈12.7 s/叶）。

**PR-77 性能投影的单位必须是「Lean cert 叶」：HOL pass/cell 数 ≠ Lean 覆盖叶**
（2026-12-03 `ox-ribcyxu-9disj-scout-w1` 实证）：RIBCYXU 的 **21,133** 是 HOL
96 片 interval bank 的 **pass 箱数**（`ineqs1.txt:5794-5889`），不是 Lean 覆盖
叶；`21,133 × 10.96 s = 58.7 CPU·h` 与 `21,133 × 172.85 s = 1,014.7 CPU·h`
都是单位混乘。真实 Lean 锥覆盖 N≈4,073–5,002 cert 叶（待收敛），packed
12.2–15.2 CPU·h、per-leaf 4.12×，exact 149–240 h。另 `rcyd-close-w1` 的
「19k 叶/127 CPU·h」是 3,600 s 截断快照：18,570 accepted 只覆盖 3.666% 体积，
全盒 ≥5.06e5 叶 ≈3,370 h。**规则**：任何 `N × s/叶` 投影前先钉
① 单位 = Lean cert 叶（不是 HOL pass/cell/箱）；② 覆盖体积=1 或给出
未覆盖份额；③ 检查截断/checkpoint 是否只覆盖子域；HOL pass 数只能作分母
对照。跨表示常数同样要复核：`γ4/2>0.0057` 在 RIBCYXU 盒为假
（min 4.1169e-5，与 QITNPEA 差 139×），不得跨族搬用。

**PR-80 RPN 证书 `ite` guard 极性：负条件取 then 分支**（2026-12-07
`t11-glfvcvk4-rbrc-calib-w1` 实证，`emit_lean.py:1575`）：bb_arb 证书 RPN
栈里的 `ite`，guard 求值为**负**时走 `then`（而非常规 else）——发射器若按
直觉映射 `ite c a b → if c then a else b`，含 `ite` 的叶会全错。发射/复刻
任何含 `ite` 的证书前，先单叶探针验证极性，再量产。

## B. 陈述与审计纪律

**PR-7 grep 命中 ≠ 声明**：同名符号可能只在注释/排期注记里（2026-11-09 实测
六件全树仅注释命中）。判「已落」必须 `#check` 或
`rg -E '^(theorem|lemma|def|noncomputable def) <name>'`。

**PR-14 error 计数与 axioms 双检**：有未解目标的声明会以 `sorryAx` 进入环境
（不只 error 时）；一处 error 可让另一处未收口声明静默带债；private helper 的
error 会为失败声明合成 sorry 占位污染下游（wsewpch wave1）——「意外 sorryAx」
先查同文件 error，再怀疑证明。

**PR-15 `Set.ncard_eq_toFinset_card` 的 autoParam 静默插 `sorryAx`**（Finiteness
解不出时）：必须显式给证人，否则审计线被污染而编译仍 RC=0。

**PR-25 私有 def 实参序勘正先双重对表**（2026-11-13 n2def-w1：车道把
`planar2F_p21` 实参序按 HOL 第一版 :1038 改，但被改 def 属第二版、锚序本来就
对）：① 先查 def 直接消费者；② HOL 同文件多版本定理时锚序对上对应版本；
③ 改 def = 改所有消费者语义，视同陈述改动走 SF/DEF-FIX。

**PR-26 patch 头必查 a/b 双侧路径**（2026-11-14 hexsym-w1：b 侧 `/tmp/...` 被
判 rename，apply --check 照样 PASS，应用后目标文件被删、成品落 tmp/）：apply 前
`head -5` 看双侧须 `a/lean/... b/lean/...`；apply 后 `git status` 必查（`D 目标`
+ 未跟踪 `tmp/` = 事故签名）。

**PR-38 patch 面常比工单多**（2026-11-18 SF 111 是 14 不是 12）：工单写「N 文件」
时以实际依赖闭包为准；两个 kit 可能是类型检查必需。

**PR-39 落地审计三件套**：`shasum -c manifest` → 从落地源按 import 序重编 →
自己写探针 `#print axioms`；不要只信车道日志。

**PR-40 SF 类独立断言**：逐文件数前提 + 检查所有删除行只落在调用点（SF 111：
387 前提、596 删除行全部 hstep/hsl/hslp）。

**PR-41 `decide +kernel` 证明项不引用数据 def**（kParams/kBox 只在类型里）⇒
K_REACH 增量远小于叶数×声明数，属正常，勿误判。

**PR-42 文件尾 `#print axioms <名>` 可能解析到同名旧定理**（ChainBatch2 尾部
解析到 Chain3 旧试点）：审计必须用显式探针。

**PR-43 linarith 对乘积项做语法原子化**（2026-11-19 `cell3-wt2a-core-w2`
v9 实测）：`Y·(A+B+C)` 无法与 `Y·A+Y·B+Y·C` 配对——linarith 按语法树匹配
而非模分配律。对策 = 把包络值分布成三个独立 `+` 项、`hmargin` 与部件同括法
书写；量产生成器必须沿用同一书写规范。
（同车道另两条 WIP 级勘误，入册供后人对照：① 前代 WIP 的 `dlt_anti_b/c`
恒等式本身写错——按真族交叉积 `4·b·c` 重写陈述与证明后才收口；② Lean 的
`lfun`（PackingAuto2.lean:466）是纯线性函数、无 ite，前代按 python 版 if 形
写错——**符号断言以 Lean 定义为准、不以数值脚本镜像为准**。）

**PR-44 重写「被反复调用的短命脚本」会咬在飞实例**（2026-11-19 编排者实事故：
重写 orch_compile.sh 锁协议时，一个正在锁循环里的旧实例按字节偏移继续读
**新脚本文本** → 撞上 `SLOT: unbound variable` 崩溃，编译静默未发生；外层
管道的 `head` 还把 rg 的失败码吞成 exit 0）。对策：① 改这类脚本用「新文件名 +
调用方切换」或先确认无存活实例（`pgrep -fl <script>`）；② 后台任务判定成败
以**产物存在性**（olean/日志里的 time 行）为准，不以管道 exit code 为准。

**PR-45 纯新增 patch 缺 hunk 头 = apply --check 静默落空文件**（2026-11-23
编排者实事故，`ztg-joint6-trio-w1` 落库）：车道 patch.diff 第二段的 `@@ -0,0 +1,N @@`
缺失（生成器只给首段发了 hunk 头），`git apply --check` 照样 PASS、`git apply`
照样成功——但目标文件被落成 **0 行空文件**，无任何报错。对策：① patch 落库后
必须 `wc -l` 复核新增文件行数与工单/交付声明一致；② 纯新增文件可直接「快照直拷 +
SHA256 对表」替代 patch 应用（复制 ≡ 正确 patch，且天然绕开 diff 生成器缺陷）；
③ 车道生成 patch 后应自检：`grep -c '^@@' patch.diff` ≥ 文件段数。

**PR-45 账本时间戳必须实测，不许估值**（2026-11-19 编排者自纠：续1281/1282
两条 pq 日志的时间戳是写时的估计值，比真实钟快了 25–70 分钟，已入 ERRATA）。
对策：写任何带时间戳的账目行之前先跑 `date`，禁止凭感觉填；条目已发出后
发现时间戳错，加 ERRATA 不覆写。

**PR-53 内核 `decide` 深求值跑主线程：lean 的 `-s/--tstack` 无效，抬栈走 shell
`ulimit`；车道沙盒 hard 限被 clamp 时编排者侧代编（2026-11-20 iyou L23 实证）**：
57 条目肥叶证书在默认 8 MB 栈爆（`Stack overflow detected. Aborting.`，94 s）；
lean 自带 `-s`/`--tstack`（256 MB/1 GB 两档实测）**均无效**——该 flag 只作用于
spawn 线程，kernel decide 求值走**主线程**吃 ulimit 的进程栈。修复：在**同一
shell 调用内**先 `ulimit -s <值>` 再起编译（子进程继承）；本机硬限 65520 KB，
**16 MB 不够、64 MB 顶格过**（57 条目实测；先小后大探边界）。另两条实测伴随
事实：① 车道沙盒被 clamp 到软=硬=8176 KB 且 setrlimit 被拒 ⇒ 深求值编译**只能
编排者侧代编**；② 深求值代价类 = 千秒级墙钟 + **数十 GB 峰值 RSS**（L23 N00
@64MB：1,097 s / 78.7 GB，重度换页）——排班须单件 + pressure 监控，不吃 24 GB
运行中闸（该闸只查起前不查运行中）。

**PR-52 发射器 replica「逐位复现」≠ kernel 语义一致——验波必须含 kernel 真类抽样；
进度心跳必须墙钟制（2026-11-20 `iyou-build-w1` L23 实证）**：L23 叶数据坏源的定性
走了三步才到位——最初疑「salvage 谎报」，replica 对 20:15 json 逐位复现（lb/ntr/salv
全同）后又疑「数据没错」；最终 64MB 栈下的 kernel decide 判 **8/12 叶事实为假**。
根因 = **replica 与 kernel 在宽盒 regime 有语义暗区**（43-triple 真类与 55-triple 假类
之间的区域未定界），replica 自洽完全掩盖了它。对策：① 波验证**必须**含 kernel 真类
抽样——代表性叶送过真实内核（本例一次 1,097 s 的编译就揭穿了整批数据），replica
复现不构成免检；② cap-47 发射器的 TWOP 填充维在真维耗尽后**无限对半分裂**（旧版
零宽维天然免疫）——发射器改动引入新死症时，旧免疫不算新安全；③ **评估心跳用
eval 计数有盲区**（卡在循环前的根检查则永不打印，82229 楔死被它藏了数小时）——
长跑监控一律墙钟心跳。翻案资产：BLOCKED-forensics 与 15 件工具在
`~/c17_backup/lane_snapshots/iyou-build-w1/`。

**PR-51 车道 git 操作必须带 cwd 守卫；`git clean` 不可用于 scratch 管理
（2026-11-20 `cases-swap-c840-w1` 自愈事故）**：车道在 scratch 仓模拟 apply 时
先跑了 `git clean`（误删自身 sim 目录），随后一条 `cd` 失败且无守卫 →
`git apply` 落在**主仓工作树**（497 D + 1 M + 未跟踪件；index 未动）。08:38
车道自查发现后即刻 checkout+rm 还原，终态 tracked 零改动、68 未跟踪件与开工
同集（编排者闸前独立复核确认：`git status` 非?? 行=0、家族 499 件与 HEAD
零差异）。对策：① 车道任何 `git apply/add/rm` 前必须断言 cwd（非
`/tmp/<lane>/…` 即退出）；② scratch 清理一律 `rm -rf <具名目录>`，禁
`git clean`（cwd 漂移时清错树且无确认）；③ 车道工具每次 git 操作后顺手对
主仓跑 `git -C <主仓> status --porcelain | grep -v '^??'` 应为零（早检早报）。
PR-15 的「apply 后必查 status」检测面保留；本条补「车道侧防误」面。单次
自愈、零落地损伤，未达 §7.1 晋升门槛，先入册。

**PR-50 `pgrep 'bin/lean -o' 会把 `/usr/bin/time` 包装进程一并命中（2026-11-19
恢复链误杀）**：编排者看到「两个进程在编同一文件」误判为孤儿+现行双编译，
按 PPID 取证杀了「较老」者——实为**同一编译的 wrapper+lean 对**（time 包装的
命令行内嵌完整 lean 命令，etime 与子进程相同）。结果误杀现行编译（浪费 14 min，
链自愈进散件重试）。对策：pgrep 杀 lean 前必须沿 PPID 链核对——包装进程
PPID = 车道脚本、lean PPID = time 包装；「同文件双进程 + etime 相同」的签名
= 一对编译，不是两路。

**PR-49 向主池拷入前必须核「源池零链接」（2026-11-19 编排者自伤事故，
PR-36 同源）**：从历史岛池向主池回灌 olean 时，源池 `/tmp/tskasm-land-w1/pool`
是 11-17 旧链接式设计（其「文件」是指向主池自身的 symlink）；
`rsync -a --ignore-existing` 对「源=链接、dest=真文件」的**类型错配不做跳过**
——逐个把主池真实 olean 替换成自指死链（36,198 件、主池 Kepler 段全灭）。
教训：① 复制式纪律从「建池」扩展到「从任何历史池拷入」——拷前源必须过
`find <源> -type l | wc -l` = 0，非零即停；② `--ignore-existing` 不保护
类型错配，链接式源池永远不可作为 rsync 源；③ 编译缓存是唯一易失层——
git 源码 + 复制式物理件 + 快照是恢复三支柱（本次 XLLIPLS 物理件与今日
全部落库件幸存即因此）。恢复成本：4,499 件重编 ≈ 1–1.5 天。

**PR-46 护栏等待不得占槽（slot-after-guard）**（2026-11-19 iyou 车道饿死
事故实证：orch_compile.sh 先取槽后过 guard——一个 8.2 GB 大件把 pressure 顶到 2
后，**所有等待者各自占着一个槽在 guard_wait 里 45 s 轮询**，三槽被不推进的
等待者占满，全场死等 72+ 分钟、LP 双链 23 分钟零推进、iyou 车道全程 0 分钟
编译时间收线）。对策：① 正解 = guard 先行、过闸后再取槽（等待者不持槽）；
② 修复窗口须在无在飞调用方时（PR-44 mid-flight 重读约束）——当前以「杀掉
压力源头 + 人工排终局链」过渡，脚本改造排入下一次静默窗口。

## C. 车道流程与交付

**PR-18 负探针按最新叶闭包**（2026-11-10 AQ12 W1b：探针未 import
`JcajyduAqLeaf8W0`，`memPartsImp`/`sndMemRtran1` 假阴性）：负探针必须按最新叶
文件全集建 import 闭包，再逐名做语义 grep/`#check` 复核；unknown 有两个成因
（改名 vs 导入闭包过窄），别只查名字。

**PR-22 中断潮三形态 + 僵尸锁正解**（2026-11-13 17 例）：(a) turn 无终讯截断；
(b) 假失败（通知 failed 但 agent 活着继续干）；(c) resume 撞 already running
（真在跑 vs 注册表未回收）。办法：① fresh 接管前必做 ps 预检 + 快照 mtime 双查；
② 开场先落 b/ 起点文件；③ 从快照 WIP 续，不从 HEAD 重来；④ 里程碑落盘制是生死线；
⑤ resume 撞锁等 90 s 重试 ≤2 次转 fresh。

**PR-23 交付泄漏三态**（2026-11-13 三例）：① 晚交付（假失败后 1.5 h 又产出
patch）；② patch 未落快照（DELIVERY 列的文件不存在）；③ 交付≠picked（已交付
但账本按挂起记）。硬纪律：工单必须要求 patch 写进快照；接管/收工前按 mtime 扫
最近目录，「有 DELIVERY 无 LANDED commit」立即 pick 或显式退役。

**PR-24 通知双向误报**（agent-52/51 实证，仅 Kimi Code harness）：completed/
failed 都可能是假的。判死/判活唯一准则 = agent wire.jsonl mtime 是否 1 分钟内
增长；收 completed 通知也先查活性。绝不因通知就归档遗产/撤单/派接管。

**PR-27 长上下文退化 → 果断换 fresh**（2026-11-17/18 双向实证）：sub agent
多轮 resume 后 micro-turn 化；编排者接管也同退化。处置 = 交接包落快照后立即
spawn 新鲜 session；接管 3 轮未收即停手交回车道。

**PR-33 编排者接管也退化**：见 PR-27（合并记）。

**PR-34 车道交付物落快照入轮末例行**（ox3q1h 连续 5 次快照缺 lean/ 镜像）：
sync_lean.sh 固化到轮末例行；编排者代抄 5 次后移交车道自管。

**PR-36 symlink farm 穿透**（2026-11-19 lp-packed-single-leaf-w2 实事故：父目录
穿透后批量 `ln -sfn`，主仓大量 LP 构建产物被替换为自指死链，970 件受损、193
olean 待重编）：任何 `ln -sfn` 前必须对目标父路径每一级 `test -d && ! -L` 并
`readlink -f` 核到 farm 根；`Kepler` 根仍是 symlink 时严禁写其子层，先干跑打印。
发现误写立即停手、清点、保全快照并报告；构建池恢复另批不擅自重建。精确事故
范围以 `docs/priority-queue.md` 文件头为准。**现行正解 = 建 island 池一律复制式
（cp/rsync），主仓 `.lake` 对车道只读，写前 `test -L`、开池后
`find <池> -type l | wc -l` 须为 0。**

**PR-37 编译脚本禁 `exec` 起 lean**（2026-11-19 fat1-g-positivity-w1 实事故：
`exec nice lean …` 替换进程镜像，EXIT trap 不存活 ⇒ lean 退出后全局锁
`/tmp/lean_global_lock.d` 永不释放，两把无主锁把全场编译各楔死 ~20 min，
compile5–8 空日志 = 各自 20 min lock timeout）：锁脚本一律非 exec 调用 lean，
让 trap 在脚本退出时触发；发现无主锁先取证（`pgrep lean` 为空、无日志增长、
无等待外的存活脚本）再 `rmdir`，有效 PID 持锁绝不动。

**PR-54 生成器必须强制确定性：`PYTHONHASHSEED=0` + 按内容登记弃位置索引**
（2026-11-24 `ztg-joint6-trio-w1` M3 两轮失败实证，续1460/1465）：Python 集合
迭代序随进程哈希随机化漂移 → 轨道规范代表逐运行不同 → 先生成的 THM 模块与
后生成的 Corners 的原子编号指派**错位**（t20/t112/t155/t140 两批文件指向不同
原子），Lean 侧表现为 linarith 原子配对失败。对策：① 一切生成器跑前
`PYTHONHASHSEED=0`（env 固定，写进车道工单与脚本头）；② 跨文件共享的编号/
指派一律按**内容名**（EQNAME 按原子登记），弃 eq_index 位置索引；③ 生成链
跨运行复用时先 diff 两次生成的输出一致性。

**PR-55 同源镜像必须与 Lean 对表验证，Python 自检全过 ≠ Lean 行为一致**
（2026-11-24 双车道同日实证，续1464/1465）：① wt1-close：Python 镜像 sanity
三点逐位一致，但 Lean kit 的 `matanBr` l3 臂嵌套符号错（`dSub(dSub(X,it),…)`
应为 `dAdd(dSub(X,it),…)`）→ 垃圾臂 +3.75e6 激活后 margin 塌 ±10⁵、C 代掉落
34.8%（缺陷 #7）——镜像同款嵌套错（同源）却未被 sanity 抓到；② ztg：镜像
覆盖率自检 144/144 全过（goal/hyp 原子多重集相等），Lean 实际 simp 后 trace 级
不匹配 ⇒ 镜像对 simp 行为建模有偏差。对策：① 镜像与 Lean 的对表必须含
**逐 slot 常数 diff**（对发射产物，非对镜像自身）；② 「自检过」只证明镜像
内部自洽，关键口径（simp 轨迹/表达式嵌套）要抽查 Lean 实际输出（`#eval`/
错误 trace）反推；③ 同源双实现的 bug 会**同形复制**——修正一方后另一方必须
同步 diff。

## D. shell 与基础设施

**PR-9 LEAN_PATH 解析 = 首个含 `Kepler/` 顶层目录的 entry 独占**（Lean 4.32
实测）：引用 /tmp 侧 olean 时该 entry 必须自身含完整 Kepler/ 树，否则解析停在
该 entry 报「object file … does not exist」。探针最简法：把新 olean 装进
`.lake` 再跑（现行正解 = 复制式池，见 PR-36）。

**PR-21 shell 文本检索一律 rg，禁裸 `grep -rn` 扫仓**（实测裸 grep 全仓 444 s）：
本机 `~/.kimi-code/bin/rg`（v15）默认遵守 .gitignore（.lake/*.olean 自动跳过）；
兼容 grep 时必须 `-I` + `--exclude-dir={.lake,.git,reference,_distfiles}`。
变体：`rg -rn` 的 `-r` 是 replace 旗标（mangle 输出仍 RC=0）——`-n` 必须独立写。

**PR-56 memlim（ps 轮询杀）口径虚高 ~1.6–1.85×：cap 按 ps 项定值换算，footprint
不可用**（2026-11-24 wt1-close 双轮定标实证，续1453/1454）：同一进程
`ps` 子树 RSS 读 11 GB 时 `/usr/bin/time` 真实 peak 6.83 GB（1.61×）、读 ≥12 GB
时真实 6.5 GB（1.85×）——早杀不漏杀（保守向），但会误杀本可完成的编译；
`ps -o footprint` 实测差 57×（3 GB hog 读 ~55 MB），**否决**。对策：① cap 定值
按 ps 口径：真实峰 × ~1.6 留余量；② 关键长编译并行挂 `/usr/bin/time -l` 双
口径入报告；③ memlim v2.1 日志默认 `~/c17_backup/logs/`（持久——/tmp 会在
重启后消失，见 PR-57）；④ 联合预算：多车道并发时 Σps帽 ≤ 28 GB（≈ real ≤17 GB）。

**PR-57 /tmp 工作区重启即失：checkpoint 原则 + 快照验证必须文件级**
（2026-11-24 内核 panic 04:20 事故链，续1456/1457）：watchdog panic 重启后
/tmp 全清——车道工作区、lean 槽信号量、memlim 日志全部蒸发；事故取证不可
重建。三条对策：① **checkpoint 原则：重跑成本 > 5 分钟工作量的进度必须落
快照**（wt1 曲线每 20 片、farm 每 20 叶/30 分钟、且做成代码如 farm 的
sync_snapshot()）；② **快照验证必须文件级（数量 + 字节 + SHA/mtime）**——
「目录名在场」不是验证，编排者本日三次「存在性冒充内容性」失误同根（105
模块假阴性路径拼接 / 删目录看反 ls / farm 快照空目录误判已保护）；③ 长驻
工具的状态与日志一律落 `~/c17_backup/`（durable），/tmp 只放可重生产物。

**PR-72 池卫生：落库 mv/del 模块路径后池 olean 钉死 + 新树零 olean + 顶层裸
import 件缺池 ⇒ plain-lean 岛不可入**（2026-12-01 `repo-hygiene-review-w1` 实证；
当日 ≥4 车道独立命中，登记入册车道 = `repo-hygiene-exec-w1`）：

- **现象（两类签名）**：
  ① **池内 olean 建于模块移动/删除之前**：`.lake-432` 池的 `Jet6/Sem/Steps`
  等 olean 建于 `998df1ec`（顶层 `Wt0MatanData` 迁入 `Wt0W/`）之前，import
  记录仍钉已删除的顶层模块 ⇒ 任何 plain-lean 岛内复编在 `AccKit.lean:34` 报
  `unknown module prefix 'Wt0MatanData'`；对「源码新、olean 旧」的 stale 件
  （`AtanN`/`Sound`/`SegKit`/`Jet6`/`Wt0MatanData` + `Wt0W/` 34 件，共 38）
  则报 unknown id——**stale olean 比缺 olean 更毒**（错误信息把定位引向假模块名）。
  ② **新落库树池内零 olean + 顶层裸 import 件缺池**：11-29→12-01 落库面
  `NLI6/T11Pilot` 379 + `NLI6/C549` 1,983 + `C549G5/C549W1` 21 + NLI6 顶层
  25 ≈ **2,408 个 olean 缺**；顶层 `CellSound.olean`（源在 `lean/` 顶层、被
  `NLI6/Cell6.lean:18`/`AccKit.lean:35` 裸 `import CellSound`）在 4.32 池不存在
  ⇒ 岛协议第一跳即死。
- **当日命中（≥4 次独立，互不知情）**：`nli6-jet6f-pilot-w1/DELIVERY.md:58`
  （"main `.lake-432` pool cannot be imported with plain lean"）；
  `nli6-import-slim-w1/Evidence.md:98-100`（被迫 HEAD-fresh 链重建）；
  `repo-hygiene-review-w1` 10:29 从零复现（其第二探针同时再踩 PR-9 前半）；
  另有第三车道由编排者转述。
- **根因**：池是**时点快照，不是 HEAD 的函数**——落库 commit 只改 git 树、
  池不跟着变；mv/del 类落库（`998df1ec`）没有伴随「池失效清单」，旧 olean
  留在池里形成钉死 import 边。
- **三查对策（开池/收线各跑一遍）**：
  ① **开池先核对建池 HEAD**：开工第一动作记「新鲜度锚」——任一最近落库代表
  模块的源 mtime vs 池内 olean mtime（或直接向编排者问池基线 commit）；
  不对 HEAD 的池不直接用，走 CoW 克隆 + 按消费面增量补编（`cp -Rc` 复制式，
  PR-36 纪律）。
  ② **叶闭包 import 面复编抽查**：岛内正式编译前先抽 **1 个最深消费叶**
  （不是 kit 件）做 `lean -o /tmp/x.olean <叶>` 探针——kit 件全绿 ≠ 叶可编
  （stale 边藏在叶的传递闭包里；review 车道实测整链从当前源 4.32 干净复编
  ≈40 CPU·s，叶级 ≈9.3 s/片，补编成本低）。
  ③ **QUEUE/收线 DONE 标记核验**：凡依赖「池已修好」的收线声明，必须附链
  健康探针证据（代表叶 `lean -o` rc=0 + 编排者亲跑 `#print axioms`），
  不接受口头 DONE。
- **编排者侧配套**：① mv/del 模块路径的落库 commit 在 message 附**池失效
  清单**（哪些 olean 变孤儿/钉死、哪些新树段池内为零）；② 收线步加一次链
  健康探针；③ 指定共享 HEAD-faithful 基池（jet6f/import-slim 系 CoW 克隆池
  `pool432`）为车道克隆源，池修复降级为例行维护。
- **同族条目（不同根因）**：PR-9（LEAN_PATH 首个 Kepler entry 独占解析）、
  PR-69（扁平 olean 回灌错位）、PR-36（复制式池禁 symlink）。本条是**时点
  漂移**（池内容对 git HEAD 过期），不是路径映射或解析规则问题。
- **§7.1 晋升/降级建议（`repo-hygiene-exec-w1` 提议，§7.1 本体不动，编排者
  终审）**：本条两周内 ≥4 车道独立命中（超 ≥2 门槛）且属池级基础设施事故，
  **够格晋升 AGENTS §7.1**；§7.1 满 20 条须顶掉一条，建议顶掉候选 =
  **§7.1-20（锁纪律：禁 exec 起 lean）**——事故源已被 PR-37 全文吸收、触发面
  （手写脚本 exec 起 lean）由编排者统一脚本规避、近两周零复发；备选候选 =
  §7.1-18（tactic 块行首 `-` bullet，纯编辑语法面、低频）。二选一留终审。

**PR-78 `lake env` 必须在 lake 项目根（`lean/`）下运行；车道目录裸调必失败**
（2026-12-07 `t11-glfvcvk4-rbrc-calib-w1` 实证）：从 `/tmp/<lane>/` 直接
`lake env lean …` 拿不到主池环境（lake 找不到 `lean-toolchain`/`lakefile` 的
根）。解法二选一：① 岛协议——显式 `LEAN_PATH` 指向主池 + 直调 `lean`
（`lake env` 都不用）；② 编译命令 `cwd` 固定在仓库 `lean/`。编排者驱动脚本
（build_tree 等）一律走 ②，车道脚本一律走 ①。

**PR-79 `lean --run` 只吃源文件，不吃 olean**（2026-12-07 同车道实证）：
`lean --run <file>.olean` 直接报错——`--run` 的语义是编译并运行**源**文件的
`main`；要执行已编译产物里的探针时，写一个临时 `.lean` 源（import 目标模块）
再 `--run` 该源。

**PR-81 槽信号量释放：`os.rmdir` 只删空目录，槽内 pid 文件必致静默泄漏**
（2026-12-07 编排者 build_tree.py 实证，多方取槽当天即触发）：取槽时在
`/tmp/lean_slotN.d/` 写 pid 文件、释放时 `os.rmdir` ——非空目录 `OSError`
被 `except: pass` 吞掉，**槽只进不出**：单驱动自死锁（自己持有全部 3 槽
等待自己释放）+ 其他车道永久等槽。修复 = 先 `os.remove(pid)` 再 `rmdir`
（兜底 `shutil.rmtree`）。任何「mkdir 取锁 / rmdir 释放」的锁都必须先清空
目录内容，且释放失败不许静默。

**PR-82 `copy2`/`rsync -a` 保留源 mtime + mtime-skip 驱动 = 全量误跳**
（2026-12-07 B-K 287 件替换首跑实证）：交付文件用 `shutil.copy2` 落树，
其 mtime 是车道生成时刻（早于池内 olean）⇒ 驱动「olean 比 source 新即跳过」
把 287 件全新文件全部误判 already-built，池里仍是旧体且无任何报错。
修复 = 交付后统一 `touch` 或驱动改 sha 对比；`--update` 语义同理不可信。
新池/替换后必须抽 1 件 sha 对账（池体 vs 期望体）再放量。

**PR-83 kernel 单价测量必须用「累加器返值」形态；decide Bool 命令式链有平坦快路径**
（2026-12-07 `dyadic-trunc-probe-w1` 实证）：首版基准把链写成 Bool 命题的
命令式 `decide` 序列，漏了递归调用仍得到「~3 ms/步」的平坦曲线——Bool
`decide` 在该形态下存在快速路径，对单价不敏感，一步定终身。修复 = 每条
基准必须返回累加值（sumN 型线性已验证）且证明结论依赖**全部**步；另
大 `Rational` 上的 `decide`/`norm_cast` 会 kernel 卡死——等值/数值事实先
降到 `Nat`/`Int` 层原生 `decide`（字面量等值族）。

**PR-84 新 Mathlib `MulRightMono` 在 ℚ 上不合成；ℚ 移位桥用 `linear_combination`**
（2026-12-07 同车道）：`MulRightMono ℚ` 实例缺席导致 `gcongr`/`mono` 类
自动化静默失败；ℚ 上的移位/缩放单调桥改写为 `linear_combination` 显式组合。

**PR-85 kernel β-归约无参数共享：定义体内复用变量必须 `let` 绑定**
（2026-12-07 `lp-archivecert-phaseA-w1` D0 实证）：`def f x := g (mapRows x) (h (mapRows x))`
型定义在 `decide` 内核求值里每次引用都从头β-归约重算——`cmOfMapped` 的 `ms`
被引用 cols 次 ⇒ 每列整体重求值 mapRows（O(cols²·nnz·dr-eval)，RSS 爆 20 GB+、
决定不收敛）。修复 = 定义体 `let ms := mapRows x; …` 共享一次。任何被 decide
内核执行的生成器定义，凡同一子表达式引用 >1 次必须先 let 绑定；性能异常
先查 β-归约重算。

**PR-86 大嵌套 Int 字面量触发延迟 `OfNat`/`Neg` 合成：发射器用构造子形**
（2026-12-07 `lp-termb-concrete-keys-w1` D1 实证）：生成器发出的大嵌套列表
字面量里写裸 Int 数字字面量（如 467 列 `[340, -1, …]`），带 import 时
typeclass inference 要为每个字面量合成 `OfNat Int`/`Neg`——单文件实测
**65.8 s**（裸负数 340 s、`(0 - n)` 623 s+）；改 `Int.ofNat`/`Int.negSucc`
显式构造子后 **0.12 s**（约 500×）。批量生成器一律用构造子形，禁裸 Int
字面量；大列表字面量性能异常先查字面量合成。

**PR-87 大模块 olean 写盘器栈溢出：`writeModule` 的 `symbolFrequencyExt` 需大栈**
（2026-12-08 `u2-mega-accessor-w1` B0169 首轮 rc=134 实证，crash report
lean-2026-12-08-134510.ips）：巨型模块（9,080 槽 / 20k+ binder，accessor 形式
源 17.1 MB）在**证明面全部通过后**，olean 写盘器的
`LibrarySuggestions.symbolFrequencyExt` 递归（depth 9,323）超 8 MB 默认栈
⇒ rc=134 (SIGABRT)，表象像编译失败实则纯基础设施。修复 = 编译命令外包
`ulimit -s 65520`（64 MB 栈）重试即过。诊断要点：rc=134 + crash report 指向
writeModule/栈 ⇒ 先查 crash 前日志的 axioms 打印（已打印 = 证明面 OK，勿重试
证明路线）；大模块（>10 MB 源）岛编译一律加大栈。

**PR-88 发射器 `unfold` 列表必须拓扑排序：单遍按序展开会漏新暴露片**
（2026-12-08 `t11-boxb-f0fix-w1` 实证，修正 f7fix 的「ring_nf atan 原子残留」
初判）：Lean `unfold [a, b, c…]` 按列表序**单遍**处理——若 A 的展开体新暴露 B
而 B 排在 A 之后未被展开，B 以原子形态存活到收尾 `ring_nf`/`simp` 造成
「不可证」假象（1008824382 `Fcert_eq_target_0` 卡死 ~2h 级）。发射器按 term
首遇序拼接 unfold 列表在双 wrapper 析取债上必然踩雷。修复 = 暴露边表
（A 定义体含 B ⇒ A 先于 B）+ 稳定 Kahn 拓扑排序；已合法列表恒等。
诊断要点：卡点先做两侧 `pp.deepTerms false` 全量 dump 的 LCP/LCS + token
多重集 diff，找「折叠原子 vs 完全展开」分歧窗口，勿凭表象归因 ring_nf。

## E. 数学认知陷阱

**PR-58 `Set (Fin n → ℝ)` 域构造与假设传递五则**（2026-11-24
`wt1c2-opendomain-fix-w1` 实证，DELIVERY §4）：① `∩` 在 `Set (Fin 3 → ℝ)`
上有 `Pi.instInter`/`Set.inter` 实例歧义——unfold/show/rfl 会静默失配；成员
拆装走纯 defeq（rcases/匿名构造子），显式 `Set.inter` 又会使
`simp only [Set.mem_inter_iff]` 失配（引理项走 instInter 路径）；② 本版
Mathlib `mem_inter_iff` 是显式 binder `(x a b)`，须全参应用；③ `mul_le_mul`
第 4 参是 `0 ≤ b`（上界左元）；④ `positivity` 不认 `x 0` 这类投影应用——
正性条件先 `have` 出数值引理再喂；⑤ linarith 数字界必须与各单项系数方向
**配对齐全**（Δ 分解式 X² 系数为负须配上界——失败多为漏配上界，非原子问题）。
另附编排者侧同日教训（续1480）：**落库后验收下游文件必须带 `-o` 装池或对齐
LEAN_PATH**——不带 `-o` 的裸编译过的是源码自检，下游仍对池内旧接口 olean
编译，error-recovery 会插 `sorryAx` 造出「假污染」读数（先查池 olean mtime
是否 ≥ 本轮源 commit）。

**PR-59 patch.diff 完整性必须三相检查：`@@` 头存在 + `apply --check` + apply 后 `wc -l` 非零**
（2026-11-24 两次同型事故：`4a0b5e46` Wide 段缺 `@@ -0,0 +1,1735 @@`、
`wt1-matan-negkit-w1` 整份 patch 缺 `@@ -0,0 +1,675 @@` 且 `index` 行为残值
`0000000..0000001`）：`git apply` 对残损 diff **静默成功并产出 0 字节空文件**——
空文件编译 RC=0，形成**假通过**（negkit 靠 `#print axioms` 发现文件为空才抓住）。
三项检查缺一不可：① `grep -c '^@@' patch.diff` ≥ hunk 数；② `git apply --check`；
③ apply 后 `wc -l <target>` 非零且与 patch `^+` 行数大致相符。车道交付 patch 时
自检三相；编排者落库三件套把 ③ 列为必做。对照：同日 LeafChain/LeafShapes patch
三相全过——同批次两种 patch 质量并存，属生成器/手写差异而非环境问题。

**PR-60 wt1 叶发射五则：物化集合对齐 / mem 括号 / Dlt 桥 / rw 侧目标 / 除法类型标注**
（2026-11-24 `wt1-emission-cont-w1` 实证，DELIVERY §3/§7；前两条已造成一次真实误诊）：
① **物化叶集合必须 = `gen_shapes.real_of_slot` 的叶集合**（`NAMED` 中实数字符串 ≠ `'0'`
的全部 ∪ boot 字面量 ∪ matan 渲染名）。少一个 ⇒ Lean `autoImplicit` 把它当隐式变量，
报错形如「unsolved goals + 上下文里 `w_b0_sI : QInterval`」——**极易误诊成数学/精度或
`QInterval.inv` 分母问题**（`wt1-full-emission-w1` 的 P1d 就是这么误诊的，已 ERRATA；
正确修法一次物化 71 槽、单条 `norm_num` 2–12 op 全闭，无需任何两段链）。
② `QInterval.mem` 的实数侧必须加括号：`.mem ({real})`；否则 `w1DltD y4 y5 y6` 被解析成
三次应用。③ `Dlt` 槽的桥只能是 **ℝ 等式**（`(Dlt.lo:ℝ) = w1Dlt hi hi hi`），
不能桥成 `QInterval.mk`（字段是 ℚ，`w1Dlt` 是 ℝ）。④ **无条件 `rw [h]` 会为 `h` 里
未出现的显式 binder 造 `⊢ ℝ` 侧目标**（`rw [w_b0_x4_real]`/`rw [sh_lf4]`）；形状引理
显式给 y4 y5 y6，无用的 `_real` 桥直接不发（`div` vs `mul⁻¹` 是 defeq，`exact` 直过）。
⑤ 直编时 `![(x:ℚ)/(y:ℚ) : ℝ]` 的 `: ℝ` 会挂到除法上（`Real.instDivInvMonoid`，
noncomputable ⇒ `def` 报错）——写 `((x:ℚ)/(y:ℚ)) : ℝ` 或 `(w.lo : ℚ) : ℝ`。

**PR-61 性能目标漂移：方案先行、对齐后补（2026-11-25 用户裁定入册）**
现象：连续多轮以「先做出来再说」推进，产物比 HOL 原版差一个量级以上，且把预算/平台
当成理由——叶发射 olean 体积、checker 体积、50 GB 方案连续三跳都未先量原版；根因是
工单只问「能不能做成」，不问「跟原版比贵多少」，选型前从不先量原版。
规则：`AGENTS.md` §7.3 + `docs/hol-parity-gate.md`——PARITY CARD 先行（六维、`file:line`
出处、带宽判定）；结构性差异必须给可实现下界；预算不是理由；任一转差即停。
取证：pq 续1510/1511/1512。

**PR-19 `Coplanar` 两个读法不许混用**（stepB W3b）：Mathlib `Coplanar ℝ`
（秩 ≤2）与 `Kepler.Geom.Coplanar`（存在形 `∃ a b c, … ∧ u = a•v+b•w+c•x`）
不是同一谓词，互转需桥接件；同文件内统一一种，跨读法显式加桥。

**PR-20 e 步跨面陷阱**（AQ8 四个已证假）：`NormalListSpine` 的 `loopListSpine`
只保证每步 f 弧或 e 步，**e 步可跨到相邻面**；⇒ 面成员性只从 f 弧或显式假设取；
「单射/同 node ⇒ 同 part/全 r 在面」类断言先写 10 行反例探针再立件；已落条件形
前提被证假时保留件不动、另立收窄件。

**PR-17（ERRATA 作废，历史保留）**：~~`TameSpine.markedListMarked` 带
sorryAx~~——`TameList16:1109` 已于 `967ebbb5` 真证，现标准三；`IsMarked` 路线
可安全消费；按本条绕行的旧件可择机简化。历史事实保留（该债未清前确实污染
下游 axioms 面）。

**PR-47 「不可能性」定量断言必须先对已落库已证规范形核公式**（2026-11-19
`cell3-sqrt8-sa-math-w1` 实证）：math5-w4 路线图 §9 的「sqrt8 a-矩形损失
0.0293 = 8×角点余量 ⇒ 必须 125–512 cell、不可写」判死，用的是与 `NliBanks20`
**已证规范形**（`ea4X/ea5X/ea6X` + `sol_euler4/5/6_eq`）在一般点不一致的
a-公式——两者仅在 y5=y6 对称点巧合相符，角点自检发现不了。真实 a-矩形超额
仅 **1.5×** 余量，朴素链损失大头在 dih/lfun 侧；原判死数字全盘失准。
对策：任何「X 不可行，因为数字」的定量判死入档前，必须先与已落库且
axioms-clean 的对应规范形在**非对称一般点**数值比对一致；对称点核对不算数。

**PR-72 晋升终审（2026-12-01，编排者）**：够格属实（当日 ≥5 车道命中），但
**晋升方式 = 吸收而非新增编号**：PR-72 全文并入 **AGENTS §7.1-19（池纪律）** 同族吸收
（先例：19 已吸收 PR-36/9），§7.1-19 增补「开池三查」精要 + PR-72/74 指针；**§7.1-20
（锁纪律）不顶掉**——exec 锁泄漏虽近期零复发，但属全机器级事故源，保留。此决定关闭
`repo-hygiene-exec-w1` 的晋升提议。

**PR-73 声明 namespace ≠ 文件路径（三类高频变体，当日 3 车道独立踩中）**
（2026-12-01：编排者 `kc-t0`/`lp-g5-bridge` 终验探针 + `kc-t0` 车道内探针；先例
`C549NLI<i>` 无 `.C549.` 段，2026-11-30）：
- 现象：`#print axioms`/`exact` 报 unknown constant，但 import 面完全正确、
  olean 内名字存在——因为**定理的真实 namespace 由源文件内 `namespace` 命令决定，
  与文件路径零关系**。当日三例：`NliKcblrqcSplit.lean` 的定理在
  `Kepler.Assembly`（非 `Kepler.Nli.Assembly.NliKcblrqcSplit`）；
  `LPRecipeG5Sample00.lean` 的定理在 `Kepler.Text.LP.G5`（非文件名派生）；
  车道内探针曾把 `Kepler.Text.TaylorSecond.NLI6.C2570626711.bank_bridge_123`
  写成不存在的 `...StmtBridge257` 路径形。
- 对策：**首次 #check 任何外部模块声明前，先
  `rg -n "^namespace" <file>.lean`**（或 `#check @全名` 试错两次即停、转 grep）；
  探针模板注释里写「namespace 以源文件为准，不以路径为准」。关联 PR-13（unknown
  先怀疑 import 面）——本条是第二成因：import 对、namespace 错。

**PR-74 olean 身份 = (路径, 源版本) 二元组：拷贝式入池静默换体**
（2026-12-01 编排者 `.lake` 换位 + P0-1 拷贝式池重建实证）：
- 现象：①拷贝式入池用 `rsync --ignore-existing` 保错了方向——主池 11-25 代
  陈旧 `Nli.olean`/`NliKcblrqcSplit.olean`（sorry 体）未被新池覆盖，编排者
  axioms 探针当场读出假 `sorryAx`（真证已被陈旧体顶替显示）；改 `--update`
  （新压旧）后全绿。②`kc-wave-a` 终探针解析到 12:24 旧 `pool432b/Nli.olean`
  （早于 12:47 patched 编译）误报 sorryAx——**陈旧 olean 静默换体只能靠
  axioms 闸抓**（文件名/路径完全一致、import 一切正常）。
- 对策：**拷贝式入池一律 `rsync -a --update`（新压旧），禁 `--ignore-existing`**；
  入池后必跑：①代表定理 `#print axioms` 探针（正好覆盖当日新真证件——sorry 体
  与真证体在此处可区分）；②根面 589 行 sha `b2b6ebff` 核对；③任何「收线探针
  说带 sorryAx」的结论，先查探针解析到的 olean mtime vs 最新编译 mtime 再采信
  （`stat -f "%Sm"`，30 秒）。关联 PR-72（时点漂移）、PR-69（回灌错位）。
- **standing practice（同日用户批）**：车道交付须附 olean 树；编排者收线
  `rsync -a --update` 拷入主池 + 跑闸。

**PR-75 长队列静默 reaper 死亡：完成通知不可信，须「标记 + 计数」双核验**
（2026-12-01 `kc-wave-a-w1` ×2 + `t11-fastwin-sliceB-w1` ×2 外部 SIGTERM/SIGKILL）：
- 现象：后台编译队列在 60–72 min 存活期边界被平台静默击杀，**零错误输出**——
  死亡签名 = 队列日志最后一行「done LeafN」+ 下一叶 **0 字节 `.time/.out`**；
  `kc-wave-a` 第一次误读「09:04 队列完成」（实为 320/646 中断），交付监视器
  也差点二次误信。
- 对策：①**队列分片 ≤45 min**（< reaper 窗口下界）；②每叶**幂等 resume**
  （完成标记 + olean 存在性，重跑无害）；③完成判定 = **`QUEUE DONE` 标记 + 
  olean 计数对账**，永不信完成通知本身（PR-22 的队列特化）；④收线探针证据
  与 PR-74 的 mtime 核验合用。关联 PR-22（通知双向可能是假）、PR-13（事实源）。

**PR-76 本 pin 的 Mathlib 战术模块在 module-system 下不向 classic 文件导出 tactic（`import Mathlib.Tactic.Linarith` ≠ 可用 `linarith`）**
（2026-12-09 `ox-v4-n3i30-close-w1` 8 组探针实测；`t11-has1-wave0` ERRATA-4 邻接证据）：
- 现象：4.32.2 pin 的 Mathlib 战术模块已用 module-system（`module` / `public meta`），
  `import Mathlib.Tactic.Linarith` 在 classic 文件里**不导出 `linarith` elab**——
  生成器发射 `linarith` 的叶批报 `Unknown identifier linarith`（`LeafG00B0` 单批 12+ 处）；
  `norm_num` 经其它 import 路径可用、`linarith` 不可，**同一 Mathlib 包内不同 tactic 的可见性不可外推**。
- 对策：①量产模板只用已在目标 import 闭包实测可用的原语（`norm_num`/`simp`/`le_trans`/`gcongr` 等）；
  ②换 tactic 前先写单文件探针在**接收模块实际 import 闭包**里跑 `example`（8 组探针成本分钟级）；
  ③批错整批重生成（PR-32），不做增量补丁。`BoxBounds` 能用 `linarith` 是因为其闭包另有路径，不可类比。

**PR-77 `decide`（尤其 `+kernel`）对 ℚ/Rat 多项式命题会卡死：Rat 正则化走 `Nat.gcd` 的 wf 递归，kernel 求值器不归约**
（2026-12-09 `t11-782-s3-close-w1` 实测；`t11-has1-wave0` 相邻但未触 kernel 路径）：
- 现象：对 ℚ 系数多项式命题直接 `decide`/`decide +kernel` 不返回——`Rat` 的加乘触发 gcd 归一化（`Nat.gcd` well-founded 递归），kernel 卡在归约；批量发射时会表现为「编译挂起不报错」而非失败。
- 对策：① 计算绕开 `Rat`：`norm_num [deltaXQ, QR.toQ]` 把 QR/ℚ 字面量推成 ℝ 数值（T1 路线实测 11.5 s/叶）；② 整数缩放：3 次齐次多项式 → `deltaXZ` + `deltaQ_div`，每 corner `decide +kernel` 在 ℤ 上（预估 8.8 h → 0.5–1 h）；③ 批量前先小批探针实测 s/叶。
- 关联（同车道战术资产）：`permQRσ LO` 与证书字面盒**非 defeq** → T5 逐坐标 `fin_cases <;> rfl` cast；树叶原子必须 `PosTreeN.leaf` 包裹；`import Kepler.Text` 不是模块。

## F. 外部散件索引（全文在各自出处，本册只登记不复制）

| 出处 | 内容 |
|---|---|
| `docs/fill-worker-playbook.md` §5.3 | 本 toolchain 的 Mathlib 改名速查（「这里是雷区清单」） |
| 同上 §5.4' | 2026-10-12 mega 波实测雷区汇总（按线归档） |
| 同上 §5.4 | 各 lane 已知卡点速查 |
| 同上 §6 | 教训日志（2026-11-01/03 收官波） |
| `~/c17_backup/lane_snapshots/hex51-w2/`（DELIVERY §5） | 雷区六则 |
| `~/c17_backup/lane_snapshots/pent4-w1/`（DELIVERY §4） | 雷区八则 + §6 遗留清单 |
| `docs/la3-wrgcvdr-handoff.md` | 新雷区五条（ncard 是 ℕ 值/autoParam/Equiv.Perm.coe_pow/‹›取回/eta 展开挡 rw） |
| `docs/assets/biefjhu/PA22g-handoff.md` | 四条（Real.sq_sqrt 方向/eq_div_iff≠0 槽/mul_le_mul 别名参数序/rw 含 x/2 被 ring_nf 展开） |
| `docs/archive/.../mono-corner-scout.md`（W5） | 六条（裸区间镜像≠内核宽度/isqrt 低精度/zip 截断静默/gsplit 队列须重排/subboxes 双层 pair/内核保真差） |
| `docs/handoff-2026-11-18.md` §6 | 本轮补充五条（已升格为 PR-38–42） |

> 用户记忆中的「两份丢失清单」即：① fill-worker-playbook 内嵌三节（在仓内但
> 埋在工人手册）；② 车道 DELIVERY 的「雷区 N 则」散件（hex51-w2/pent4-w1 等，
> 长期只在 ~/c17_backup 快照层、仓内无索引）。2026-11-19 起统一由本册吸收索引。
