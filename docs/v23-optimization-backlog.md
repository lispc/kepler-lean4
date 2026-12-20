# `v2.3` Mathematical Shortcuts & Engine Convergence Backlog

> **LIVE** — Tracks the approved 10-item `v2.3` optimization campaign (baseline: `v2.2.0` / `0248033` / `d33d50b`, `1,303` `Kepler.Spec` modules, `404,055` reachable tracked LOC, `430,880` reachable untracked LOC, `3.510 CPU·h` cold build, `1.864 CPU·h` `FastReplay`) plus deferred opportunities and verified NO-GOs for later waves.
> Every change must preserve `Kepler.Spec` and `Kepler.Final` signatures identically under True Standard Three `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `native_decide`, zero `unsafe`/`implemented_by`/`@[extern]`.

---

## 1. Active `v2.3` Campaign (Approved: `S1, S2b, S3(w1,w2), S4, S5, M1, M2, M3, T1, T2`)

Concurrency cap: at most **5 active subagents** (`Workspace="share"`, no timeouts), 5-slot cooperative Lean v4.37.0 lock (`/tmp/lean_slot{1..5}.d`, `lean ≤ 5`, total RSS `≤ 24 GB`, `vm_pressure < 2`, `--threads=1`, zero symlinks).

### Wave 1 (Parallel, Disjoint Ownership)
| Lane | Items | Scope & Target Impact |
|---|---|---|
| `w1-t1` | **T1** | Dominance `8248508703 → 6988401556` + inline `2390583444` pilot in `CloseW1Free.lean` — disconnects `T11Direct` K2, `Has140`, `BoxBMono`, `T11_7823243247S3`, `NegCtlFlat56` (`-18` mods / `-10,027` LOC) |
| `w1-s5` | **S5** | 20-line pointed-cone bypass (`azimDart < π ⇒ generic_p3`) in `PolarPerimeter.lean` → `LpGeoYBridge.lean` — retires `LocalFan/{InteriorAngle,CircularFan,LunarAngleMono}` + `PolarFan/CircularLunar` (`-4` mods / `-4,450` tracked LOC / `-15 MiB` `.olean.private`) |
| `w1-m2-t2` | **M2 + T2** | Upgrade `Tri` to `--s7a`, decouple `ArchiveData` from `StaticCert` core, unify 3 `StaticCert` stacks onto `CheckerS7A` (`-4.3k..8.8k` tracked LOC, `-3..5` mods); tune `mark_cuts` in `gen_static_peel_cert.cc` to inline tiny/low-fanout theorems (`-75k..95k` untracked LOC, `-20..35` files) |
| `w1-m1-1` | **M1.1** | Retire legacy `RestCompact` DAG/Flat56 stack (`-10` tracked + `1` untracked / `-7,881` LOC) and legacy `Masters` `RestDag*` stack (`-9` tracked / `-4,472` LOC) via minimal symbol hoisting |
| `w1-s3-w1` | **S3 (Wave 1 + Wave 2 Ablation)** | Land `7931207804` (`ineq93`) retirement across `39` LP graphs (`-22` NLI mods / `-6,802` LOC / `~-280s` replay CPU) + offline GLPK ablation on the `8` Wave-2 pure-M25+Mx NLI whales (`7863247282`, `9251360200`, `2763799127`, `9995621667`, `6725783616`, `4750199435`, `5943578801`, `7291663656`) |

### Wave 2 (Rolling Backfill + Post-Review)
- **`w2-s4` (S4 — immediate backfill)**: Unify `QuadDirect` + `PentHexDirect` Lagrange multipliers to `(33/200, -11/100)` (`B_std = 471/4000`, `B_cut = 267/2000`, `quad_pro` cut `3.05 → 3.01`), share `Ear` (`y4 ∈ [2.52, 3.01]`) + 2 unified Lagrange certs upstream in `QuadDirect` to eliminate `CertIneq2*`, `CertIneq5*`, `Cert1BQStd*`, `Cert1BQCutDiag*`, `Cert1BQProCut*` (`~-18k..21k` untracked LOC, `-18..20` shard mods).
- **`w2-m1-4` (M1.4 — after `w1-m1-1`)**: Python 56-bit precision feasibility check on `wt0`, `wt1`, `wt0sqrt8`, `wt2A`; if viable, replace 96-bit `SymK2Kernel*` + `PJet96Sound` + `Matan*` + `W6Flat56*` (`~-9.5k..11.2k` tracked LOC).
- **`w2-m3a` (M3a — after `w1-s5` + `w1-s3-w1`)**: Remove dead v1/v2 LP stack (`~-11.4k` tracked LOC), prune `56` zero-use `FamX` & `31` dead `lpIneqStatement_*` (`~-2.2k` tracked LOC), hoist duplicated Fleet `face_*_ok`/`dyn_*_ok` combinators into `DenseCore/Checker.lean` (`~-5.3k` untracked LOC).
- **`w2-s2b` (S2b — after `w1-m2-t2` review)**: Open-hole `azim_tau` Euler disk Farkas LP in `CheckerS7A` (`~+800..1,200` tracked LOC; kills `38.9%` Quad / `20.0%` Hex / `14.7%` Pent cut-roots pre-cascade and `1,212/3,129` DenseCore graphs).
- **`w2-s3-w2` (S3 Wave 2 — after `w1-s3-w1` ablation review)**: Cost-weighted GLPK drop of the verified profitable Wave-2 pure-M25+Mx NLI whales (up to `-71` NLI mods / `~-25k` LOC).

### Wave 3 (Scheduled After Wave 2)
- **`w3-s1` (S1)**: Bypass `ArchiveData` (19,715 graphs) + `S7FilterFgraph` + `S7Cover*` + `S7Lists*` + `WM*GraphsEq` + `19` `GoodList` shards + `113` dead `M3` graphs by setting `a := denseCoreHitGraphs` (`3,016` graphs) with compact 11-bit `ArchTree`s (`~-22.4k` tracked LOC, `~-5.5k` untracked LOC / `-5.1 MiB`, `~-64` mods).
- **`w3-m3b` (M3b)**: 4-layer LP bridge bypass — prove `rowSatXR P (specRowTerms ...)` directly from `modelOfReal`, retiring `Tables/LitRowsP3..P7`, `Model/{Families,SemKit}`, `SoundAlignA..F` (`~-5.5k..6.3k` tracked LOC, `-13` mods).
- **`w3-m1-2` (M1.2)**: Extract shared `AnalyticBase56/{Core,SoundBase,GeomSound}` above `FlatCoreV2` (merging `FG/FH/AJ/J3`, `AEncl`, 176-L duplicated Möbius dih, and `Δ/Δ₄/ups/eulerA` partials across `AnalyticLp`, `Analytic56`, `AnalyticTetra56`, `M2DAnalytic56`) + strip `231` L dead Spec eval in `PJet2Flat56Core` (`~-4.5k..6k` tracked LOC).
- **`w3-m1-3` (M1.3)**: Replace W5b 5 `DISJ_TAUM` `FlatJet56` shards with 2-piece smooth linear-`dih` master (`taum - 0.48·dihY > -0.29702` covers `8293`+`6404`; `taum - 0.58·dihY > -0.38644` covers `1968`+`6723`) + migrate remaining `30` `FlatCore` LP shards (incl. `1085` → `AnalyticLp cos8`) & last `45` poly leaves in `Text/Local` to retire `FlatCore*`/`FlatJet56*`/`LpCompact.Core`/`OxCompact.Core` (`~-16.5k..18k` tracked LOC + `-5k..7k` untracked LOC).

---

## 2. Deferred / Future Backlog (Not in Current `v2.3` Run)

### S2a — `S8-zero` + `S8-cyc` Single-Vertex & Cyclic Face-Order Tightening
- **Source**: Zero new geometry / zero new NLI — uses existing `StarAgg.StarData` single-vertex bounds (`(0,4,1,0)`, `(1,2,2,0)`, `(0,4,0,1)` infeasible; tighter `(0,2,2,0)→14309`, `(3,0,1,1)→13001`, `(2,3,0,0)→13039`, `(7,0,0,0)→14560`, `(5,0,0,1)→13480`, `(0,4,0,0)→9733`; `triOnly(4,1)=539` covering `91.9%` of graphs & `(5,1)=6366`) plus cyclic face-order weights already solved inside `VertexStarLP` before taking `min` (`[3,3,6,3,6]→15410` infeasible, `[3,4,5,3,5]→15364 (+972)`, `[3,3,4,3,5]→9650 (+687)`, `[3,3,5,3,5]→12408 (+589)`, `[3,3,5,3,6]→13315 (+314)`).
- **Measured impact (GLPK on `3,129` S7 graphs & `18,703` cut-roots)**: Kills `526/3,129` (`16.8%`, `+413` beyond S7's 113) DenseCore graphs and immediately prunes `5.1%` Quad / `13.9%` Pent / `7.0%` Hex cut-roots pre-cascade.
- **Note**: Largely subsumed if **S2b** (open-hole `azim_tau` LP) lands cleanly; still useful as a zero-Farkas fast-path pre-filter inside `CheckerS7A`.

### S3 Wave 3 — `19` Rare & Pure-Mx `LpCompact` Cuts + `perimZ`
- **`7` pure-Mx cuts** (`0` M3, `0` M25, `4–11` Mixed16 graphs each, `~1,418` untracked LOC): `5835568093`, `7409690040`, `1894886027`, `3872614111`, `6987934000`, `4306175952`, `2390583444`.
- **`12` low-usage cuts** (`9–102` graphs): `9229542852`, `5756588587`, `9641946727`, `1284543870`, `3636849632`, `3137600529`, `6836427086`, `4491491732`, `1550635295`, `6410081357`, `7316455966`, `6284721194`.
- **Combined**: `29` untracked shards (`6,120` LOC). Stretch goal (high leaf-explosion risk): eliminating all `19` to drop `MxD3A.lean` (`715`L) + `MxD3B.lean` (`791`L) + `SoundMxGeo.lean` (`905`L) + `SplitMixed.lean` (`681`L) = `+3,092` tracked LOC.
- Also `perimZ` (`18` graphs / `28` leaves, pure algebra in `M25CheckSoundM2Geo` + `LpModelSatXPerimZ`, no NLI shard).

### M4 — `QuadDirect` + `PentHexDirect` Engine Merge & `Flat56` Retirement in `Text/Local/`
- `QuadDirect/CertSoundDirect.lean` (`1,141`L) vs `PentHexDirect/CertSoundDirect56.lean` (`1,916`L): **60.6% exact normalized line overlap**; `CertSoundAnalytic56` (`y6 ≤ 3.01`) strictly subsumes `CertSoundAnalytic` (`y6 ≤ 2.8285`).
- **`2,224` tracked LOC already dead** in `Flat56` fold files (`CertSoundFolds` 352L dead, `CertSoundFolds56A` 405L dead, `CertSoundFolds56B` 286L dead — `14.13 MiB` `.olean.private`, largest single file in `Text/`!).
- Only 1 transcendental `Flat56` cert remains in `Text/Local/`: `dirty_y1_std3`, whose exact statement is already proved by 0-leaf Bernstein `Kepler.Nli.Tier1Diet.IntervalOmkClose.mainEstimate_OMKYNLT_3336871894_proved`! Reusing it + migrating the last `40 + 5` pure-polynomial `Flat56` leaves (`CertSmall` + top of `Cert6EarB1`) to `BernPoly` deletes all 4 `Flat56` fold/core files (`~4.5k–5.5k` tracked LOC, `~35–40 MiB` `.olean.private`).
- **Proof-term bloat**: `VarPoly5`/`VarPoly6` + `Poly5Base`/`Poly6Base` + `TrigHelpers` + `GeomTri` + `TaumMono5` (`3,710` LOC generating `69.97 MiB` `.olean.private`). Parameterizing `PolyN`/`VarPolyN` over `n : ℕ` (keeping lexMin dichotomy, respecting no-variational-rewrite no-go) saves `~800–1,000` tracked LOC and `~25–35 MiB` `.olean.private`.

### T3 — Dead Imports, Internal Dead Code, `60` Unreachable NLI Files & Unused Internal NLI Conjuncts
- **1-line dead import**: `lean/Kepler/Text/Packing/Gamma4/Gamma4Val.lean:19` imports `Kepler/Nli/Interval/*` with zero used symbols → deletes `3` tracked modules / **`3,742` LOC**.
- **Unreachable internal tracked dead code (`~9k–12k` LOC)**:
  - `Text/Fan/AzimBridge.lean` (`1,202` / `1,463`L dead — `BallAnnulusCompact` §)
  - `Text/Hypermap/Quotient.lean` (`1,118` / `1,351`L dead — loop-atom/quotient body)
  - `Text/Local/Scs/{AppendixConcl (390L), ConcreteSystems (629L/672L), Defs (394L/732L), MainEstimate (~400L)}`
  - `Text/Packing/Gamma4/Gamma4EnvNum.lean` L568–1085 (`512`L dead), `Gamma4Deriv4` (`199`L), `Gamma4Val` (`116`L)
  - `Text/Hypermap/{Defs,Moebius,Planarity}` (`616`L), `Text/Fan/{Polytope,PolyCutHelpers,Fan}` (`653`L), `Text/Packing/{ChiMsbCell,Measurability,WedgeClosedForm,Ox3q1h/Defs}` (`715`L), `Text/Trig/{TaumAtRegular,EulerAtn2Kit}` (`339`L)
  - `Graphs/ListAuxLemmas.lean` (`1,007` / `1,240`L dead), `Graphs/PlaneGraphIso.lean` (`1,116` / `1,408`L dead), `Graphs/StaticPeel/{AllClassification (184L), TameFgraphBridge §4 (175L), JordanPeel §5 (63L), Tight/Pent2BCert (33L)}`
  - `Nli/Certs/Tier1Diet/IntervalClose.lean`: `21/29` exports unused (`20` `mainEstimate_*` BernPoly certs + `IntervalOmkClose` — check reuse of `IntervalOmkClose` for `M4` `dirty_y1_std3` before deleting!)
- **`60` unreachable NLI files already on disk (`26,861` LOC)**: `Certs/Has140/*` (44f / `20,051`L — 33 shards still materialized by `materialize_certs.py`!), `Tier1Diet/L2T11_*` + `T11Poly/Taum` (`2,929`L — 5 shards still materialized), `Masters/RestDagFast*` + `RestDagGamma3fFast*` + `TM1DagCore` (`2,333`L), `OxCompact/Masters/PJet2Flat56Sound` (`859`L), `Banks/Rest/Nli8673686234` + `Backport3/Cert111` (`689`L). Removing from manifests cuts clean-clone materialization time.
- **Unused internal NLI conjuncts (internal interface, not exposed in `Kepler.Spec`/`Final`)**:
  - `pack_nonlinear_non_ox3q1h`: `bank_CJFZZDW` (slot 7/7 of `cell3_bank`, discarded in `ConvexBisector.lean:497` & `MergedIneqs.lean:457`), plus `9` truly unused `pack_nonlinear_rest` entries (`bank_BIXPCGWb`, `bank_GLFVCVK4y4crit`, `bank_GLFVCVK4y4subcrit`, `bank_MKFKQWUhalfwt`, `bank_QITNPEA3725403817`, `bank_QITNPEA4003532128a`, `bank_QITNPEA5814748276`, `bank_QITNPEAv24003532128`, `bank_ZTGIJCF0` — note `bank_RQWUDDU` & `bank_GLFVCVK4y4supercrit` have internal Pillar-5 reuses in `CloseW2.lean:482` and `RM2_RestHQB0.lean:745`).
  - `LpIneqs`: `2327525027` (0 external callers; check internal `LpTaumClose` use for `5429228381`).
  - *Verification note*: `bank_TSKAJXYGXSA` was flagged as unused in one sub-audit and as used (`Tsk034Capstone.lean:1288` passes `hyp.2.2` into `p21k_cell4_from_ineq_of_euler`) in another — verify line-by-line inside `p21k_ordered_core` before ever touching it.
- **Misc cleanup from `priority-queue.md`**: `Nli/Assembly/IneqPilot.lean` (`80`L) and `Assembly.certifiedIneqHoldsPilotCase`; `JEJTVGB_pent_pro_concl` wrapper (`~120`L, note `poly5Pro_ext_ge_0616` is reused by `std6`).

### T4 — Targeted Tail Algorithm Compressions
- **W7 Schläfli + Padé [3/2]** (`QPadeAnalyticCore`/`Sound` already in `TskCell3`) applied to `nliTskRIBCYXUsym` (`4,837`L) and `nliTskIYOUOBFsym` (`4,000`L).
- **2D `RM1/RM2` parametric master** extended to remaining `ZTGIJCF4_*` (`1_0_0_0` 2,120L, `1_1_0_0` 1,464L, `1_0_0_1` 860L, `0_0_1_1` 511L = `~5,000`L).
- **Offline strong-branching lookahead** on the top `3–5` `MxGG` graphs (`MxGG03` 1,422L, `MxGG05` 570L, `MxGG00` 441L = `21.4%` of all `11,347` LP leaves!) + top `10` `M25` graphs → `-1,000..2,000` leaves with zero Lean kernel change.
- **`M1` bonus dominance shortcuts** (if `S3 Wave 2` keeps `7863247282`): `7863247282 → 1642527039` (`832`L) and `7931207804 → 8082208587` (if not retired).

### P7 — `StaticCert` `tag 2 sub 3` Pre-Pruning Micro-Opt
- `tag 2 sub 3` (`prunePairVS7`) accounts for `80,657` words (`14.5%` of all `557,343` words, `98.0%` of all `tag 2` prunes). Extending `runSplitS7A` to check one open/contact pair witness avoids pushing and popping those frames (`-10%..14%` shard words).

### Text/Geom Definition Deduplication (Low Priority)
- Consolidate `_p2`/`_p3`/`_p4` duplicated `azimInFan`/`wedgeGe`/`azimCycle`/`crossV`/`dotV`/`arcV`/`rho`/`sol0` (`~500–800` LOC).

---

## 3. Verified NO-GOs (Do Not Re-Explore)
1. **Single-vertex `StarData` global `y1` budget & 5-branch `QuadCut`**: GLPK proved only `+4..+8` extra killed graphs; single-vertex bounds have hit their geometric ceiling.
2. **Inlining DenseCore LP certs into `StaticCert` `tag 7` leaves**: `5,750` leaves map to `3,016` unique graphs (`3.05×` dedup on Quad), so inlining nearly doubles LP size/replay.
3. **Post-hoc LP graph automorphism / leaf dedup**: Top 25 graphs have `|Aut| ≤ 2` (`MxGG03` `1,406/1,422` unique = `1.01×`).
4. **1-piece W5b linear/quadratic master**: Fails `2513405547` by `-0.0032` to `-0.0139`; must use the verified 2-piece smooth linear-`dih` master (M1.3).
5. **Rewriting `DensityBridge.lean` (`935`L) or `Geom/` (`2.7k`L)**: Total `0.004h` (`0.1%` of build/replay); Mathlib `ZLattice` would be heavier.
6. **Rewriting `PentHexDirect` back to variational calculus** (existing `priority-queue.md` stop-loss).
7. **Dir 6a 6-ctor `FlatCoreV2`** (previously tested and rejected).
