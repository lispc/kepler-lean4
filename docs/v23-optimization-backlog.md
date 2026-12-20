# `v2.3` Mathematical Shortcuts & Engine Convergence Backlog

> **LIVE** — Tracks the `v2.3` optimization campaign (baseline: `v2.2.0` / `0248033` / `d33d50b`: `1,303` `Kepler.Spec` modules, `575` tracked `lean/Kepler/**/*.lean` files / `404,055` reachable tracked LOC, `430,880` reachable untracked LOC, `3.510 CPU·h` cold build, `1.864 CPU·h` `FastReplay`).
> **Current `main` anchor (`d3bcb66`)**: `Kepler.Final = 1,078`, `Kepler.Spec = 1,079` (**`-224` modules** vs `1,303`), `KeplerText = 224`, **`479` tracked `.lean` files** (**`-96`** vs `575`).
> **Campaign priority (user decision, 2026-12-20)**: **Speed #1, cleanliness/LOC #2.** Only `S1 (+ S2b closed_only)`, `M1.3b`, and `T4b` remain in flight; all other backlog candidates are explicitly **PAUSED / DEFERRED**.
> **Generated-cert Git policy (user decision, 2026-12-20)**: All active `Kepler.Spec` generated `.lean` certificates are tracked directly in git (`codegen/` + `materialize_certs.py` become developer/maintainer tools; ordinary verifiers need only `elan` + `lake build`). The atomic `.gitignore` cleanup + `git add` of the final ~50–55 MB active certs + zero-GLPK CI switch lands immediately once `w3-m1-3b`, `w3-s1`, and `w3-t4b` merge.
> Every change must preserve `Kepler.Spec` and `Kepler.Final` signatures identically under True Standard Three `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `native_decide`, zero `unsafe`/`implemented_by`/`@[extern]`.

---

## 1. `v2.3` Campaign Status (`main = d3bcb66`)

Concurrency cap: at most **5 active subagents** (`Workspace="share"`, no timeouts), 5-slot cooperative Lean v4.37.0 lock (`/tmp/lean_slot{1..5}.d`, `lean ≤ 5`, total RSS `≤ 24 GB`, `vm_pressure < 2`, `--threads=1`, zero symlinks). Fast-landing protocol codified in [`AGENTS.md`](../AGENTS.md) §5 (`ed6440c`).

### 1.1 Merged on `main` (16 optimization entries + 2 infra commits)

| Commit | Item | Key Measured Impact |
|---|---|---|
| `f0f3d3c` | **T1** | `lpW1_6988401556` via `lpW2_8248508703` dominance + 7-node `AnalyticLp`, `lpW1_2390583444` inlined (`-18` mods, `-9,830` LOC) |
| `19d5d13` | **S5** | 20-line pointed-cone bypass in `PolarPerimeter` → `LpGeoYBridge`; deleted `InteriorAngle`, `CircularFan`, `LunarAngleMono`, `CircularLunar` (`-4` mods, `-3,941` tracked LOC, `-9.73 MiB`) |
| `2db8c69` | **M1.1** | Retired 6 `RestCompact` + 9 `Masters` legacy modules; converted 6 `Flat56` `cosDih` trees to `Analytic56Core` (`-15` mods, `-9,571` tracked LOC) |
| `f9279ff` | **M2 + T2** | Upgraded `Tri` to `--s7a`, decoupled `ArchiveData` from `StaticCert` core, deleted `Checker`/`CheckerS7`/`Sound`/`SoundBase`, tuned `mark_cuts` (`inline_words=10`) (`-4` tracked / `-39` generated mods, `-5,587` tracked / `-96,673` untracked LOC) |
| `93ea15c` | **M1.4** | Retired 8 96-bit `SymK2Kernel*`/`Matan*`/`Cell3Core` modules (`-5,116` tracked LOC) |
| `0a219cd` | **S4** | Unified `QuadDirect`+`PentHexDirect` Lagrange multiplier `(33/200, -11/100)` (`-16` mods, `-7,214` untracked LOC, `-5.29 MiB`) |
| `8efceda` / `f0e58a0` | **S3 Wave 1** | Retired `7931207804` (`ineq93`) across 39 LP graphs (`-25` NLI mods / `-7,440` LOC, `+104` Fleet leaves) |
| `6c68208` | **T3** | Retired `Nli/Interval/{Div,TransBase,Trans}`, `Scs/AppendixConcl`, 74 tracked files (`-30,899` tracked LOC) + 43 dead offline shards (`-19,702` LOC = `-50,601` total LOC, `-4` Spec mods) |
| `540fcb2` | **M1.2** | Unified `AnalyticBase56/{Core,SoundBase,GeomSound}` (`+3` mods, `-400` net tracked LOC; 5 heavy shards `-8.6%` compile time) |
| `ed6440c` | *Protocol* | Codified Batch Merge Train + selective 0-drift `.olean` hot-backfill in `AGENTS.md` §5 |
| `9777f5a` | **S3 Wave 2** | Retired `2763799127` (`ineq7`+`ineq39`) across LP Fleet (`11,451 → 11,514`, `+63` leaves) & W1 NLI (`-5` mods, `-3,111` total LOC) |
| `5d54ea5` | **M4 (Part 1)** | Unified `QuadDirect`/`PentHexDirect` onto pure-`Nat` `SJet56`, deleted 7 tracked files (`-2,826` net tracked LOC, `-6` mods, `-17.81 MiB` `.olean+.olean.private`; 0 legacy `FlatCore`/`Flat56` imports in `Text/Local/`) |
| `c931fde` | **M3a** | Deleted 15 tracked LP modules, pruned 43 dead `DenseFam*` / 71 dead `FamX` / 13 dead `lpIneqStatement_*`, hoisted 10 Fleet combinators (`-9,921` tracked + `-3,482` untracked = `-13,403` LP LOC, `-8` Spec mods) |
| `a323494` | **T4a (Target A)** | Batched 6D→0D `ConcavAA1` retired 14 `nliTskRIBCYXUsym`/`nliTskIYOUOBFsym` shards (`-8,923` untracked LOC, `-7,346` net total LOC, `-11` Spec mods, `.olean` `4.4M → 658K`) |
| `8c8ce84` | *Tooling* | Fixed transitive dirty-dependency propagation in `scripts/verify.py` |
| `5d96ed9` | **M1.3a** | Migrated W5b (18→6 shards), `1085358243`, `8082208587`, `1642527039`, `C3_s8_30_y4_c3_mu0`, and `IyouSharpV2*` off `FlatCore`/`FlatJet56` (`-13` Spec mods) |
| `a3fbd83` | **S2b** | Open-hole `azim_tau` Euler disk Farkas LP in `CheckerS7A` + bit-packed `CheckerS7AzimFast` v2 (`distinct_tag7` `3,016 → 576` [`-80.9%`], `144 → 103` files, `109,326 → 78,496` untracked LOC; currently being speed-tuned to `closed_only` inside `w3-s1` — see §1.3) |
| `d3bcb66` | **M3b** | Bypassed 4-layer LP alignment bridge (`LitRowsP3..P7`, `Model/{Families,SemKit}`, `SoundAlignA..F`) and retired 5 dead v1 LP modules (`ColMajor`, `ColMajorRealSound`, `TermBound`, `LPSchema`, `TreeCoverBridge`) (`-18` Spec mods, `-6,873` tracked LOC) |

*(Last Wave Checkpoint `task-608` passed 100% through `a323494` + `8c8ce84` in `18m19s` with `AxiomAudit.lean` 5/5 Std3; next Wave Checkpoint + final `run_leanchecker.py --fast-replay` runs once the 3 active lanes land.)*

### 1.2 In-Flight Lanes (3/5 active, disjoint file ownership)

| Lane | Items | Scope & Target Impact |
|---|---|---|
| `w3-m1-3b` | **M1.3b** | Extract `BoxQRCore`, sever remaining legacy couplings (`FlatCoreV2Sound`, delete `DagFoldBridge`), retire `FlatCore*`/`FlatJet56*`/`LpCompact.Core*`/`OxCompact.Core*` |
| `w3-s1` | **S1 + S2b `closed_only`** | Switch `STATIC_PEEL_FLAGS` to `--azim-min-closed 99` (`80m → ~17.6m`, `54.3 MB → 16.87 MB`, keeping identical `576` surviving graphs); delete `Graphs/ArchiveData/**` (incl. sole grandfathered `>2,000` LOC `Hex.lean`), `GoodList` shards, `S7FilterFgraph`, `S7Cover*`, `S7Lists*`, `WM*GraphsEq`, collapse `ArchTree` `16 → 4` files, prune `DenseCore/Fleet` `3,129 → 576` graphs |
| `w3-t4b` | **T4b** | Offline 1–2 step strong-branching lookahead on the `16` `Mx` graphs (esp. 5 `MxGG` whales = `3,235` leaves) + Top `25–30` `S2b`-surviving `M25` graphs, zero Lean kernel changes (writes directly to `codegen/lp_densecore/seeds/*` + `opt_strong_branch.py`) |

### 1.3 `S2b` Speed-First Pareto Sweep & Post-`S2b` Fleet Breakdown

Measured on `gen_static_peel_cert.cc --dry-run` (all 4 families, `est_cpu_min = (non_az * 0.0013 + az * 0.055) / 60`, calibrated against `cur_s2b` actual `80.0m` and `no_azim` `~10–15m`):

| Config | `distinct_tag7` | Total Words | `az` Hits (`open` / `closed`) | Sub-thms | Emitted Bytes (excl. Arch) | C++ Gen | Est. 1-Thread Lean CPU |
|---|---:|---:|---:|---:|---:|---:|---:|
| `no_azim` (`f9279ff`) | `3,016` | `606,649` | `0` (`0 / 0`) | `7,865` | `17.6 MB` (incl. Arch) | `44.2s` | **`13.14 min`** |
| **`closed_only` (`mc=99`)** | **`576`** | `606,744` | **`4,970` (`0 / 4,970`)** | `7,901` | **`16.87 MB`** (`128` files / `111` shards) | **`92.6s`** | **`17.59 min`** (**selected**) |
| `mc11` | `576` | `602,239` | `7,436` (`4,628 / 2,808`) | `7,860` | — | `114.1s` | `19.70 min` |
| `mc10` | `576` | `593,813` | `13,778` (`12,300 / 1,478`) | `7,816` | — | `180.1s` | `25.20 min` |
| `mc9_h1` / `mc9` / `mc8_h1` | `576` (partial) | — | — | — | — | `Quad >120s` | strictly slower (`Pent` `13.6–13.7m` alone) |
| `cur_s2b` (`a3fbd83`, `mc={1,3,2,3}`) | `576` | `397,502` | `83,155` (`81,690 / 1,465`) | `5,859` | `54.3 MB` (incl. Arch) | `>4m` (`Quad`) | `83.04 min` (`80.0m` actual) |

- **Post-`S2b` `DenseCore/Fleet` survival** (exact match against the `576` surviving graphs):
  - **`M3`**: `2,664 → 151` (`-94.3%`)
  - **`M2.5`**: `449 → 409` (`91.1%`, `4,252` leaves)
  - **`Mx`**: `16 → 16` (`100%`, `4,091` leaves: 5 `MxGG` = `3,235`L [`G03` `1,627`, `G05` `570`, `G00` `441`, `G14` `332`, `G01` `265`] + 11 `MxB` = `856`L)
  - Total: `3,129 → 576` graphs (`-81.6%`), `11,514 → 8,494` leaves (`-26.2%`).

---

## 2. Paused / Deferred Backlog (User Decision: Hold for Later)

All items below are explicitly **PAUSED / DEFERRED** (promoted items `M4` Part 1, `T3`, `T4a`, and `T4b` have moved to §1):

1. **Unused internal NLI conjuncts & 2 wrappers** (do not affect `Kepler.Spec`/`Final`; shrinks internal HOL-aligned conjunction tables in `PA21/Defs.lean` & `IdLists.lean`):
   - `pack_nonlinear_non_ox3q1h`: `bank_CJFZZDW` (slot 7/7 of `cell3_bank`, unused downstream).
   - `pack_nonlinear_rest` (9 unused entries): `bank_BIXPCGWb`, `bank_GLFVCVK4y4crit`, `bank_GLFVCVK4y4subcrit`, `bank_MKFKQWUhalfwt`, `bank_QITNPEA3725403817`, `bank_QITNPEA4003532128a`, `bank_QITNPEA5814748276`, `bank_QITNPEAv24003532128`, `bank_ZTGIJCF0`.
   - `LpIneqs`: `2327525027` (0 external callers; check internal `LpTaumClose` use for `5429228381`).
   - Misc wrappers: `Nli/Assembly/IneqPilot.lean` (`certifiedIneqHoldsPilotCase`), `JEJTVGB_pent_pro_concl` (keep `poly5Pro_ext_ge_0616` reused by `std6`).
2. **`S2a` — `S8-zero` + `S8-cyc` Single-Vertex & Cyclic Face-Order Pre-Pruning**: Graph-kill goal already subsumed by `S2b`; only potentially relevant later as a zero-Farkas table pre-filter if `closed_only` `StaticCert` (`17.6 min`) still warrants trimming.
3. **`M4` Part 2 — `PentHexDirect` `Poly5/6` & `VarPoly5/6` Parameterization**: Live `main` footprint = `3,711` tracked LOC generating `69.96 MiB` `.olean.private` (`VarPoly5`, `VarPoly6`, `Poly5Base`, `Poly6Base`, `TrigHelpers`, `GeomTri`, `TaumMono5`). Potential `-800..1,000` tracked LOC / `-25..35 MiB` `.olean.private`.
4. **`S3 Wave 3` — `19` Rare & Pure-`Mx` `LpCompact` Cuts + `perimZ`**: Post-`S2b`, `Mx` survives `100%` and `0/97` `DenseFam` families drop to zero (rarest: `rho_def_neg` 1, `tau4` 1, `ineq80` 2, `ineq8` 5, `ineq79` 7, `ineq103` 8, `ineq35` 8, `ineq81` 9, `yy2` 9). Full `Mx` extinction risks leaf explosion; only worth a future 5-min GLPK ablation for isolated low-usage wins.
5. **`P7` — `StaticCert` `tag 2 sub 3` (`prunePairVS7`) Pre-Pruning**: Still `55,241 / 397,502` words (`13.90%`) in `cur_s2b` (`~6k` untracked LOC), low CPU impact; only bundle with `S2a` if ever revisited.
6. **`Text/Geom` `_p2/_p3/_p4` Definition Dedup** (`83` matches): `~500–800` tracked LOC, near-zero runtime gain, broad cross-file churn.

---

## 3. Verified NO-GOs (Do Not Re-Explore)

1. **Single-vertex `StarData` global `y1` budget & 5-branch `QuadCut`**: GLPK proved only `+4..+8` extra killed graphs; single-vertex bounds have hit their geometric ceiling.
2. **Inlining DenseCore LP certs into `StaticCert` `tag 7` leaves**: `5,750` leaves map to `3,016` unique graphs (`3.05×` dedup on Quad), so inlining nearly doubles LP size/replay.
3. **Post-hoc LP graph automorphism / leaf dedup**: Top 25 graphs have `|Aut| ≤ 2` (`MxGG03` `1,406/1,422` unique = `1.01×`).
4. **1-piece W5b linear/quadratic master**: Fails `2513405547` by `-0.0032` to `-0.0139`.
5. **W5b 2-piece linear-`dih` constants** (`taum - 0.48·dihY > -0.29702` / `taum - 0.58·dihY > -0.38644`, verified in `M1.3a`): Numerical counterexamples `(2.34,2,2,2,3.01,2)` fails by `-0.00112`, `(2.52,2,2,2.057857,3.01,2)` fails by `-0.00622`; W5b was instead closed cleanly on `AnalyticBase56` via the proved `Lp829Spherical` reduction.
6. **Retiring `9251360200` (`ineq98`)** (verified in `S3 Wave 2`): True LP ceiling — on `G03` leaf under all 111 live families minus `ineq98`, saturating remaining dynamic splits gives `obj = 12.002457 > 12.0`.
7. **`T4a` Target B (4 `ZTGIJCF4_*` banks, `4,955`L)**: `M2D` structurally inapplicable (`1_0_0_0` has adjacent long edges `y1,y3`; other 3 have `w=3`); `ConcavAA1` is CPU-slower (`~239–411s` vs `~168s` `Flat56` baseline).
8. **Dominance `7863247282 → 1642527039`**: `7863` was already on `AnalyticLp`/`FermatPoly` and `1642` does not dominate `7863` at its `S3`/`S11` corner.
9. **Deleting `PJet2Flat56Core.lean` L75–305**: Not dead — `M2DAnalytic56Sound` has 120 live references to its `SJet2` combinators.
10. **Open-hole `azim_tau` LP at low `--azim-min-closed`** (verified in `S2b` Pareto sweep): Speed-dominated by `closed_only` (`--azim-min-closed 99`) — every tested open-hole setting (`mc=11`, `mc=10`, `mc=9_h1`, `mc=9`, `mc=8_h1`, `cur_s2b`) strictly increases total `az_hits` and Lean compile time (`19.7m–80.0m` vs `17.59m`) for the exact same `576` surviving graphs.
11. **Rewriting `DensityBridge.lean` (`935`L) or `Geom/` (`2.7k`L)**: Total `0.004h` (`0.1%` of build/replay); Mathlib `ZLattice` would be heavier.
12. **Rewriting `PentHexDirect` back to variational calculus** (existing `priority-queue.md` stop-loss).
13. **Dir 6a 6-ctor `FlatCoreV2`** (previously tested and rejected).
