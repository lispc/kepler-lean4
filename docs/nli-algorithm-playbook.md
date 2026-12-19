# NLI 不等式证明算法选型与最佳实践指南（LIVE PLAYBOOK）

> **LIVE PLAYBOOK（2026-12-10 确立，所有新 NLI 车道开工前必读）**
> 本文沉淀本项目在数百条非线性不等式（NLI）实战与千倍瘦身中验证过的**算法选型决策树、武器库速查表、代码瘦身铁律与已证伪反模式**。
> - **配套文档**：历史族级路线 `nli-campaign.md` 与 `nli-recost-2026-12-10.md` 已归档至 [`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4)；**NLI Checker 引擎总账与黄金 4 件套准入规范**见 [`nli-checker-inventory.md`](nli-checker-inventory.md)；实时计数唯一出处见 [`priority-queue.md`](priority-queue.md)。
> - **信任铁律**：本文全部方法**零新增 `axiom`/`sorry`/`admit`/`native_decide`**，验收产物严格保持 `[propext, Classical.choice, Quot.sound]`。

---

## 1. 30 秒选型决策树（开工前按序排查）

拿到一条开放 NLI `sorry`，**严禁直接暴力 6D 细分或盲套旧模板**。按下面顺序自上而下匹配，命中第一条即走该最优路径：

```mermaid
flowchart TD
    S["拿到新 NLI sorry"] --> Q1{"1. 纯多项式 / 移项平方可消 √Δ？\n(无 atan 或仅单 dihY 常数界)"}
    Q1 -->|是| A1["W1 纯代数展开 (0叶)\n或 W2 BernPoly 整数 Bernstein\n或 W3 ℤ-scaled 64角点凹性"]
    Q1 -->|否| Q2{"2. 仅 1 个超越项 + 线性 y？\n(dihY / dih2Y / dih3Y / rhazim / solY)"}
    Q2 -->|是| A2["W4 微积分导数消 atan + 移项平方消 √Δ\n→ BernPoly 钉 2–6 维 + arctan_le_poly9"]
    Q2 -->|否| Q3{"3. TAUMCOMBO / r755 族？\n(taum + a·dihY + 线性/修正槽)"}
    Q3 -->|是| A3["W5 TaumSlotKit/Dirty + ¬P 条件单调 (Route B)\n或 W6 分板单调 M1234 (has-1/4/0)\n纯多项式前置全交给 BernPoly"]
    Q3 -->|否| Q4{"4. 多 atan 但可结构降维？\n(双翼分离 / 超曲面 / 对称单调 / 退化奇点)"}
    Q4 -->|是| A4["W7 Schläfli+Padé[3/2] (L4)\nW8 0-atan 导数+有理化 halfatn (TSKXLL)\nW9 x4* 超曲面塌缩 (L7) / 加性分离 (L3)"]
    Q4 -->|否| A5["W10 强耦合多 atan 终极栈\nL8 惰性 V4 商树 + L6 Möbius π/4\n+ OxIsland / PackedFuseSymK2T + 紧凑发射器"]
```

**黄金法则**：
> **先降维，再平滑，再换最快内核检查器，最后才谈细分叶数。**
> 实战反复证明：一次正确的数学降维或表示切换带来 **`10×–1,000×`** 收益，远超堆算力或调参。

---

## 2. 按不等式类型选算法：十大武器库速查表

| 编号 | 适用不等式类型 | 推荐算法 / 核心模块 | 实战标杆（本仓实测） | 典型规模 & 速度 | 边界与注意 |
|---|---|---|---|---|---|
| **W1** | 低次纯代数、`x_i≈4` 扰动、精确因式分解（如 `deltaY > 0`, `deltaX4_2 > 0`, `upsX > 0`） | `nlinarith` / `ring` 展开围绕角点 `4 + ε_i` | `SlimXLL/Bridge.lean` (`841918f10`), `C549G5/Close.lean` (`d53cdfc5b`) 4 轴偏导 | **0 叶**，`< 5 s` | 优先手算/SymPy 找因式分解，不要为 1 行代数开细分树 |
| **W2** | **一般纯多项式**（`POLY-ONLY`、平方消根后的单 `dih` 常数界、导数分子 `num1 > 0`、`eulerAX`、分板单调引理） | **`BernPoly.lean`**（`Kepler.Text.TaylorSecond.NLI6.BernPoly`，内核反射多元整数 Bernstein `evalPoly_pos_of_bern` + `by decide`） | **`C2570626711`**（`646 叶 → 0 叶`, `14 s`, 405 项）；**`C549`**（`1,983 叶 → 0 叶`, `27 s`, 1,280 项）；`782` T3；Wave P1 11 条 `POLY-ONLY` | **0–数十叶**，单叶 `0.05–15 s`，**0 `ℚ` gcd** | 见 §3 详表：总项数 $\prod(d_i+1) \le 4,000$ 极快；更高次先钉 1–2 维或做少量二分 |
| **W3** | **逐坐标凹的纯多项式**（如 `deltaX > 0`、`delta_ear > c`，极小值必在 $2^n$ 角点） | **`Has1DeltaZ.lean`**（齐次整数缩放 `deltaXZ` + `decide +kernel` 64 角点） | `t11-782-s3-close-w1` T1（2,753 叶：`8.8 h → 0.79 h`，**10.5×**） | **`1.03 s/叶`**（含 64 角点） | 严禁在 `ℚ` 上跑 `decide`（`Rat.blt` 走 `Nat.gcd` 内核卡死）；能用 W2 全局闭时优先 W2 |
| **W4** | **单超越项 `±dihY/dih2Y/dih3Y/rhazim/solY` + 线性 `y`**（如 LP 约 50–60 条 `ATAN-SUM`、Crossdiag `1085358243`） | **`C549` 微积分钉维 + `BernPoly` + `arctan_le_poly9`**（`∂dih/∂y_j` 无 `atan`，移项平方消 `√Δ` → `BernPoly` 钉 2–6 维，角点用 9 阶 Taylor 收口） | `C549G5/Close.lean`（`186k 行 / 2.48 GiB → 686 行 / 4.15 MiB`，`27 s`） | **0–几十叶**，秒–分钟级 | `arctan_le_poly9` 适用 `x ≥ 0`；负参数用奇函数对称性；`y` 线性系数较大导致个别轴不单调时，钉完其余轴后 1D/2D 用 K2T 收尾 |
| **W5** | **`TAUMCOMBO`（`taum + a·dihY + 线性`）含析取支 `P`**（LP Top 25、`T11-direct` 10 条） | **`TaumSlotKit` / `TaumSlotKitDirty` + Route B `¬P` 条件单调**（干净槽 `y4/y5/y6` + 脏槽 `y1`；全盒 `MIXED` 时优先查析取补域 `¬P` 上单调！） | **LP #111 `3508342905`**（`c556dc95e`：6D 暴力 `57,389 叶` → **976 叶 / 0.83 h**，**58.8×**）；LP `542`（`29,862 → 1,375 叶`） | 4D/3D 降维，**0.2–2 h/债** | **切忌轻信稀疏采样 CONST**（`v10 §27` 教训）；`num1 > 0` / `delta > 0` 前置用 W2 `BernPoly` 证；`y3` 仅缺 `monoOn` 包装引理 |
| **W6** | **模板族 `7550003505`（`has-1` 及推广 `has-4`/`has-0`）** | **L9 分板单调 `Has1MonoKit`**（按长边 `≤ 3.70` / 伴边分板，3D 多项式证 `∂taum/∂y_k > 0`，`4`-槽导数=0、`0`-槽导数=常数均可复用！）+ **稳定子对称传输** | `T11-has1` 15 条（`6,006 h → 41.7–54.1 h`，**110×**；`1_1_1` 151 叶） | **0.08–10 h/债**（0.02× HOL） | S3 传输严格限于**槽指标稳定子**（`1_1_1` 6×、两同 2×、全异 1×）；不要对非对称守卫做传输 |
| **W7** | **含 `Δ = 0` 退化角点的 `γ4`/`dih` 单调导数墙**（`1/√Δ` 炸 `dSqrtOK`） | **L4 欧氏 Schläfli 恒等式 + Padé [3/2] 上界** $\arctan u \le \frac{u(15+4u^2)}{15+9u^2}$ → 消去全部 `√Δ` 与 `atan`，得纯多项式导数下界 $Q(y) > 0$ | **`WKGUESBsym`**（`374.7 h → 330 叶 / 8 min`，快 HOL **2,000×**） | 数百叶或交给 W2 `BernPoly` 几叶 | 极适合 `Tsk`（`RIBCYXUsym`/`IYOUOBFsym`）、`Rest`（`GLFVCVK4`/`FHB*`）及 `Ox` 退化带 |
| **W8** | **对称多 `atan` 四面体**（如 `γ4 > 0` on 紧盒） | **`TSKXLL` 范式**：0-`atan` 导数降维（利用 `d_k < π/2` 消导数唯一 `atan`）+ $V_4$ 对称钉 4 边 + **有理化 `halfatn`** 消 `√(1+a²)` + 2D `PackedFuseSymK2T` | **`TSKAJXY-XLLIPLS`**（`841918f10`：`6,512 叶 / 639k 行` → **52 叶 / 3,692 行 / 3 min**，**125×**） | 2D 切片仅 **几十叶 / 1–3 min** | 有理化公式 $1 + a_1^2 = \left(\frac{y_1(16-y_1^2)}{2\sqrt\Delta}\right)^2$ 把 `atan` 参数压进 `(-1,1)` 单标签 `(11,11,11)` |
| **W9** | **带弯曲曲面析取 `f1=0` 或双翼加性结构** | **L7 精确 $x_4^*(c)$ 超曲面塌缩**（消弯曲墙 + 消 1 `atan` + `ring` 导数分子）或 **L3 加性分离降维**（6D → 3D+3D）+ **L6 Möbius $\pi/4$ 移位** | **`8293089898`**（`736 h → 1,113 叶 / 0.32 h`，**500×**）；**`IXPOTPA`**（`77.6 h → 164 叶 / 0.065 h`，**698×**） | **0.06–0.5 h/债** | 双翼耦合项用析取补域给出精确常数下界；Möbius $\arctan(p/q)=\frac\pi 4+\arctan\frac{p-q}{p+q}$ 避开 `|t|≈1` 截断退化 |
| **W10** | **强耦合多 `atan` 且无法全钉维**（如 `Ox` 103、部分 `QITNPEA`） | **L8 M4b 惰性 $V_4$-Orbit 商树** + **`OxIsland`（`2.60 s/叶`）/ `PackedFuseSymK2T`（`1.5–2.5 s/叶`）** + 共享 `ShapeBank` + 紧凑发射器 | `OxIsland` 批量终端（`0065499ce`, `2.60 s/叶`）；`y4-0atan-11`（11 条重债再压 `4.4×–8.7×`） | **`1.5–3.5 s/叶`**（较旧 `OxV4` 17 s 快 **6×**） | **停用旧 `OxV4` `17 s/叶` 放量！** `shift_lo` 合法域严格为 `t_iv.hi < 0`（见 `ox-v4-fleet-f1-w1` §3.2） |

---

## 3. `BernPoly.lean` 专项使用手册（何时用、怎么用最快）

`lean/Kepler/Text/TaylorSecond/NLI6/BernPoly.lean`（commit `d53cdfc5b`，514 行，4.5 s 编译，1.39 MiB `.olean`）提供了**纯标准三、零 `ℚ` gcd、全 GMP 整数**的多元正性引擎：

### 3.1 核心原语
- `Poly n`：递归 Horner 整数多项式（`Poly 0 = ℤ`，`Poly (n+1) = List (Poly n)`）。
- `evalPoly_pos_of_bern`：只需在内核通过 1 次 **`allPos (polyToUB (pTrim p)) = true := by decide`**，即证 $\forall x \in [0,1]^n,\; P(x) > 0$。
- `arctan_le_poly9`：对所有 $x \ge 0$，$\arctan x \le x - \frac{x^3}{3} + \frac{x^5}{5} - \frac{x^7}{7} + \frac{x^9}{9}$（MVT 证导数 $\frac{x^{10}}{1+x^2} \ge 0$）。

### 3.2 实战配方（4 步把任何低次不等式送进 `BernPoly`）
1. **变量仿射归一化到 $[0,1]^n$**：把 $x_i \in [a_i/D, b_i/D]$ 代入 $x_i = (a_i + w_i t_i)/D$，整式乘公共分母幂 $D^{\deg}$ 得整系数多项式 $P(t_1,\dots,t_n) \in \mathbb{Z}[t]$。
2. **控制张量规模（经验红线）**：
   - 非规范化 Bernstein 系数个数 = $\prod_{i=1}^n (d_i + 1)$。
   - **绿区（秒级）**：$\le 2,000$ 项（`C257` 405 项 **14 s**；`C549` 1,280 项 **27 s**）。
   - **黄区（可接受）**：$2,000\text{–}6,000$ 项（建议先检查能否钉 1 个单调变量或分 2–4 子盒）。
   - **红区（勿硬撞）**：$> 10,000$ 项（如 6D 6 次或 10D 未分解）→ 先用微积分/对称性降维，或拆分公共因子。
3. **非全局正时的子盒剖分**：
   - 若整盒上 Bernstein 最小系数 $\le 0$（可能是过近似或析取边界），**不要立刻放弃回退到 K2T**！先在 Python 做 **Bernstein 驱动的二分树**：往往切 2–32 个子盒即可让每片上某个析取支的 Bernstein 系数全正（因为 Bernstein 误差以 $O(h^2)$ 收敛，远快于区间算术的 $O(h)$！）。
4. **单 `atan` / 单 `√Δ` 转化技巧**：
   - 形如 $A > B\sqrt\Delta$（且 $A > 0, B > 0$）$\iff A^2 - B^2\Delta > 0$（纯多项式！）。
   - 形如 $\mathrm{dihY} > c$（$c \in (0,\pi)$）$\iff \arctan(-\Delta_4/\sqrt{4x_1\Delta}) > c - \pi/2 \iff$ 取有理近似 $s_0 \approx \tan(c - \pi/2)$，用 `arctan_le_poly9` 证 $\arctan(s_0)$ 与 $c-\pi/2$ 的大小关系，再平方化为 $4 x_1 \Delta s_0^2 - \Delta_4^2 > 0$（`C257` 模板，0 导数、0 细分叶！）。

---

## 4. 代码体积与 `.olean` 瘦身硬规范（5 条铁律）

本项目曾因旧自动生成器把仓库撑到 20,600 文件 / 617 万行 / 36 GiB `.olean`（仅 `C549`+`C257`+`TSKXLL` 三债就占了 **9,469 文件 / 97.7 万行 / 4.71 GiB**，现已全部替换为 6 文件 / 5,100 行 / 16.6 MiB）。**所有新 NLI 发射器必须遵守**：

1. **纯证书数据一律 `noncomputable def`**：Lean 4 默认为每个 `def` 生成海量 C/IR 编译器代码，把大列表/大树标为 `noncomputable def` 可直接压缩 **38×–42× `.olean` 体积**（实测见 `trust585-compact-cert-w1` 与 `SlimXLL`；仅把传给 `by decide` 的实际计算项留作可计算或用紧凑内核编码）。
2. **禁止「每叶一文件 / 每叶一套样板定理」**：用紧凑列表/树驱动单个批量 `by decide` + 通用 soundness 引理（`List.all` / `checkTree_sound`），一个债控制在 **1–10 个文件**以内，而非数百文件。
3. **跨债共享 `ShapeBank` / `Bridge` / `MonoKit`**：同族债（如 Ox 103、T11-has1 15、LP TAUMCOMBO）的表达树形状与桥引理参数化后只写一份，严禁每债复制粘贴 30 份 `BridgeG*.lean`。
4. **对称性尽量在根部 WLOG 一次消去**：对 $V_4$/$Z_2$/$S_3$ 不变不等式，优先在根部按边序做 2/4/6 路 `WLOG`（如 `y4 ≤ y5 ≤ y6`），把覆盖树直接缩为 $1/|G|$，避免生成数万条 T5 传输叶。
5. **「`Core`（零 Mathlib）与 `Sound/Bridge` 物理拆层」+ 合批消启动税（2026-12-10 铁律）**：新引擎把纯 `Int`/`Nat`/`Bool` 检查器单独放进零-Mathlib 的 `Core` 模块，批量叶子文件（每文件 50–200 叶 / ≤2,000 行 / 30–90 s 计算量）只 `import Core`（由 `codegen/lib/emit.py` 的 `forbid_heavy_imports=True` 强制拦截 `Mathlib`/`LocalAuto`/`SphereKit`/`Align`），启动从 4 s / 5 GB 降至 ~0.15 s / <200 MB；`Mathlib` 与对齐桥只在整条债仅编一次的 `Sound` + `StmtBridge` 里引入。公用小引理（如 `tsk_atan1_eval`、`BernPoly`）独立成轻量文件，防止传递导入大树或命名空间冲突。
6. **Codegen 准入与远期紧凑编码备忘**：新生成器统一落入 [`codegen/<family>/`](../codegen/README.md)（复用 `codegen/lib/`，`≤ 20` 文件且 `≤ 5,000` 行进 git，超出走 `.gitignore` + `manifest.sha256`）。**远期 R&D 备忘（2026-12-10 立项备忘、暂不施工）**：后续有空可试验将批量证书数据压成单行 `ByteArray` / `Array Nat` 字面量（或外置数据 + 轻量纯内核解码器），实现数据与代码彻底分离。

---

## 5. 开工前 5 步检查清单（零浪费纪律）

1. **先做零-Lean Python 探针（< 5 分钟）**：
   - 核对陈述真身（`LpIneqProps.lean` / `LocalAuto1.lean` / `Nli.lean`），**绝不轻信二手标签**（例：`9893763499` 曾误标 `TAUMCOMBO`，实为 `POLY-ONLY`）。
   - 用**精确有理数 `Fraction`** 写盒界与体积守恒检验（**严防整数/分数单位错位**——`ext340` 曾因传 `340` 而非 `Fraction(340, 100)` 产出伪 8 叶结论！）。
   - 做**密集对抗采样**（全盒角点 + 边缘 + 随机 ≥ 1,000 点）验证单调性方向与符号；**稀疏采样 CONST 一律标 `SAMPLED-UNVERIFIED`**（`v10 §27` 教训）。
2. **按 §1 决策树选最简算法**：先试 W1/W2（能否 0–50 叶闭），再试 W4–W9 降维，最后才上 W10。
3. **写两条内核真拒负控（Negative Control）**：腐坏证书 / 未剖分根盒必须被 checker 判 `= false`（`by decide +kernel`）或 `RC=1`，排除 vacuous 假绿。
4. **先跑 8–32 叶计时探针再放量**：实测 `s/叶`、Peak RSS、`.olean` 大小，线性外推全量超预算就立刻止损换算法（`AGENTS.md` §7）。
5. **双检验收**：`error = 0` + 编排者亲跑 `#print axioms` = `[propext, Classical.choice, Quot.sound]` + 589 根面逐字节一致。

---

## 6. 已证伪反模式（不要再踩的坑）

| 反模式 | 为什么错 / 实测惨痛教训 | 正确替代 |
|---|---|---|
| **裸 6D 暴力细分**（不先查单调/对称/条件域） | `3508342905` 暴力 57,389 叶 vs Route B **976 叶**；`TSKXLL` 6,512 叶 vs 2D **52 叶**；`C549` 1,983 叶 vs **0 叶** | 先走 W1–W9 降维 |
| **在 `ℚ` 上用 `decide` / `decide +kernel`** | `Rat.blt` 依赖 `Nat.gcd`（well-founded 递归），内核 whnf 卡死报 `did not reduce`（`782` probe4 实测） | 整数缩放 `ℤ`（`BernPoly` / `Has1DeltaZ`）+ `decide` |
| **继续按旧 `OxV4`（`17 s/叶` + 逐债 `ShapeG/BridgeG`）放量** | 9 债 F1 实测比 scout 慢 **5.3×–15.8×**，103 债需 `5,000–6,800 h` + `+80 GiB .olean` | 切 `OxIsland` (`2.6 s/叶`) / `K2T` + 共享 `OxShapeBank` + 紧凑发射器 |
| **不加验证地用稀疏采样 CONST 钉维** | `taum-kit-a-slots-w1` 备忘被 `v10 §27` 全盘证伪（`260`/`350` 的 `y5/y6`、`161` 的 `y4` 实际全 `MIXED`） | 密集对抗采样 + 区间/Bernstein 硬证，或改走 `¬P` 条件域单调（Route B） |
| **非对称树直接去重（M3）或半开剪枝（M1/M2）** | M3 真实漏点；M1/M2 撞 $O(1/M)$ 边界壁（`ox-v4-sym-pilot-w1` 实测） | 根部 WLOG 对称归约，或 M4b 惰性轨道商树（精确体积守恒 + 零漏审计） |
| **无 `err/2` 的一阶近似（旧 A2 / `iaStepRaw`）** | 数学上 **unsound**（`t11-2_2_2` 反例 `V.lo = -38.2` 真值 `+78.3`） | 仅用 sound 二阶（`PackedFuseSymK2T` / `OxIsland`）或精确 Bernstein (`BernPoly`) |
| **把 `shift_lo` 用在 `t_iv.hi ≥ 0` 上** | `u=(t+1)/(1-t)` 在 `t>0` 时 `|u|>1`，触发 Lean `pAtanValOK` 失败（`n1_i7` L691/L694 实测） | `shift_lo` 严格要求 `t_iv.hi < 0`，否则用 `plain` 或 `halfatn` |
| **每叶一 `theorem` + 可计算大 `def` 爆炸发射** | 单债膨胀数万–数十万行、数百 MB `.olean`，拖垮 `Nli.lean` 内存 | `noncomputable def` + 列表/树批量 `by decide` + 共享桥 |
