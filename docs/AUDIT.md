# Independent Audit & Reproducibility Dossier (`v2.0` — `Lean + Mathlib v4.37.0`)

> **Audited Commit**: `1d1835eda` (`Lean + Mathlib v4.37.0` Release + `module` system + 5-pillar layout + post-Track-A/B/C/B-Final + Option A RSS diet)
> **Toolchain**: `leanprover/lean4:v4.37.0` + pinned `mathlib@v4.37.0` (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, committed in `lean/lake-manifest.json`)
> **External Benchmarks**: Flyspeck (`1ce0353`), **Caltech × SAIR Mathathon P15 (`Sphere-Packing-Lean`)**, **`lean-eval`**

---

## 1. Executive Attestation & Trusted Computing Base (TCB)

The full end-to-end formal proof of the **Kepler Conjecture** in [`lean/Kepler/Final.lean`](../lean/Kepler/Final.lean) and the standalone single-page specification entrypoint [`lean/Kepler/Spec.lean`](../lean/Kepler/Spec.lean) is verified in a **single Lean 4 kernel (`v4.37.0`)** under **True Standard Three**:

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
-- 'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]

#print axioms Kepler.the_kepler_conjecture
-- 'Kepler.the_kepler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]

#print axioms Kepler.spherePackingConstant_three_eq
-- 'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]

#print axioms Kepler.leanEval_delta_three_eq
-- 'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

*(All 5 theorems in `lean/scripts/AxiomAudit.lean` and all 4 re-exported theorems in `lean/Kepler/Spec.lean` — `9 / 9` — depend strictly on `[propext, Classical.choice, Quot.sound]`.)*

### TCB Audit Checklist (`1d1835eda`, `Lean v4.37.0`)

| TCB Property | Verified Status (`1d1835eda`) | Verification Method |
|---|---|---|
| **Standard Axioms Only** | `propext`, `Classical.choice`, `Quot.sound` ONLY (`9 / 9` root theorems) | Live `#print axioms` via `lean/scripts/AxiomAudit.lean` & `lean/Kepler/Spec.lean` |
| **Zero `sorryAx` / `admit`** | **0** across all `708` tracked `lean/Kepler/**/*.lean` & `2,848`-module `Kepler.Spec` closure | `#print axioms` + `scripts/check_antipatterns.py` (`0` violations) |
| **Zero `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`)** | **0** (all 585 historical graph shards replaced by pure-kernel `StaticPeel`/`StaticCert` Iso-DAG) | `#print axioms` + `scripts/check_antipatterns.py` (`0` violations) |
| **Zero Custom / Cross-Prover Axioms** | **0** (single Lean 4 prover; no Isabelle cross-prover import axiom) | `#print axioms` + `scripts/check_antipatterns.py` (`0` violations) |
| **Zero `unsafe` / `implemented_by` / `@[extern]` Escapes** | **0** across all `708` tracked `lean/Kepler/**/*.lean` | `scripts/check_antipatterns.py` (`0` violations) + bare-kernel `leanchecker` replay |
| **Untrusted External Generators** | Generators & solvers (Python / C / C++17 / GLPK) are **100% outside TCB** | Lean 4 kernel re-checks every emitted certificate via `decide +kernel` / `rfl` / soundness proofs |
| **Independent Bare-Kernel `.olean` Replay (`leanchecker`)** | **PASS: `2,848 / 2,848` (`100%`, `0` FAIL, `0` UNCHECKED)** on `leanprover/lean4:v4.37.0` | `scripts/run_leanchecker.py --root Kepler.Spec --max-workers 6 --max-ram-gb 22` (`2h 13m 53s` wall, `13.34 CPU·h` module sum; `Kepler.Final` `4.09s / 1.71 GiB`, `Kepler.Spec` `4.07s / 1.71 GiB`; `leanchecker-paranoid Kepler.Spec` PASS `6.29s / 1.64 GiB`) |
| **Independent Statement Anti-Tampering (`SafeVerify`)** | **PASS (`rc = 0`) on both 4-theorem target & zero-`Kepler`-import pure-Mathlib target** | `GasStationManager/SafeVerify` (adapted 2 lines to `v4.37.0` `Lean.collectAxioms`, `--disallow-partial`): `KeplerSpecTarget.olean` (4/4 theorems) & `PureMathlibTarget.olean` (0 `Kepler.*` imports, `the_kepler_conjecture_e2e`) vs `Kepler/Spec.olean` |

---

## 2. Statement Fidelity (3-in-1 Audit)

1. **Flyspeck Counting Statement (`Kepler.the_kepler_conjecture_e2e`)**:
   - Fully unfolded using **only Mathlib primitives** (`EuclideanSpace ℝ (Fin 3)`, `dist`, `Metric.ball`, `Set.ncard`, `Real.pi`, `Real.sqrt 18`):
     ```lean
     ∀ V : Set (EuclideanSpace ℝ (Fin 3)),
       (∀ u ∈ V, ∀ v ∈ V, dist u v < 2 → u = v) →
       ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
         ((V ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r).ncard : ℝ) ≤
           Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2
     ```
   - Line-by-line correspondence with `reference/flyspeck` (`1ce0353`, `text_formalization/general/the_main_statement.hl:19-24`) is audited in [`docs/statement-fidelity.md`](statement-fidelity.md), including the unconditional finiteness lemma `Kepler.Packing.finite_inter_ball` ruling out any `Set.ncard`-on-infinite-set degeneracy.
2. **SAIR Mathathon P15 / `Sphere-Packing-Lean` (`Kepler.spherePackingConstant_three_eq`)**:
   - Proves `SpherePackingBridge.SpherePackingConstant 3 = ENNReal.ofReal (Real.pi / Real.sqrt 18)` ([`lean/Kepler/DensityBridge.lean`](../lean/Kepler/DensityBridge.lean)).
   - Combines the upper bound from `the_kepler_conjecture_e2e` with an **unconditional FCC lattice lower bound** (`fcc_density_ge`) proved directly without extra lattice axioms.
3. **`lean-eval` (`Kepler.leanEval_delta_three_eq`)**:
   - Proves `LeanEvalBridge.Δ 3 = Real.pi / Real.sqrt 18` directly from `the_kepler_conjecture_e2e` + `fcc_density_ge`.

---

## 3. Clean-Clone 100% Deterministic Reproduction

### Prerequisites
- [elan](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.37.0` from `lean/lean-toolchain`)
- Python `>= 3.11` (stdlib only — zero pip dependencies)
- C / C++17 compiler (`clang`/`clang++` or `gcc`/`g++`) + **GLPK** (`brew install glpk` on macOS / `apt install libglpk-dev` on Ubuntu/Debian) for regenerating `StaticPeel` and `PentHexDirect` certificate shards
- Recommended hardware: `>= 16 GiB` RAM (32–36 GiB for 5–6 concurrent workers), ~20 GiB free disk (including Mathlib `.olean` cache)

### Step-by-Step Verification Protocol

```bash
# 1. Clone and check out the release commit/tag
git clone <REPO_URL> kepler-conjecture-lean4
cd kepler-conjecture-lean4

# 2. Fetch prebuilt v4.37.0 Mathlib .olean cache (deterministic via committed lean/lake-manifest.json)
(cd lean && lake exe cache get)

# 3. Materialize ALL 24 active gitignored certificate families from compact in-git seeds (39.3 MiB dedup / 41.3 MiB codegen/)
#    and verify 100% bit-for-bit SHA-256 compliance against every manifest*.sha256 (< 2 min)
python3 scripts/materialize_certs.py --all --verify

# 4. Run all 3 static governance & trust-hygiene gates (0 Lean, < 2s)
python3 scripts/check_codegen.py
python3 scripts/check_acceptance_targets.py
python3 scripts/check_antipatterns.py

# 5. Compile the complete Kepler.Spec DAG (2,848 modules) under bounded RAM & run Standard-Three axiom gate
#    (NOTE: do NOT run raw `lake build`, which spawns unrestricted workers and can OOM 32 GiB machines)
#    Measured on v4.37.0: 13.40 CPU·h (~2h 50m wall on 5 slots), global single-file peak RSS <= 3.35 GiB
python3 scripts/verify.py --max-jobs 5 --max-ram-gb 24 --check-axioms \
  --theorem Kepler.the_kepler_conjecture_e2e \
  --theorem Kepler.the_kepler_conjecture \
  --theorem Kepler.spherePackingConstant_three_eq \
  --theorem Kepler.leanEval_delta_three_eq \
  --log-tsv verify_build.tsv

# 6. Independent bare-kernel replay of 100% of Kepler.Spec .olean modules via leanchecker
#    Measured on v4.37.0: 2,848 / 2,848 PASS (0 FAIL) in 2h 13m 53s wall (13.34 CPU·h on 6 workers)
python3 scripts/run_leanchecker.py --root Kepler.Spec --max-workers 6 --max-ram-gb 22 --resume \
  --state-file leanchecker_state.json \
  --progress-jsonl leanchecker_progress.jsonl \
  --report-tsv leanchecker_report.tsv \
  --report-json leanchecker_summary.json
```

---

## 4. Certificate Seed Inventory (100% In-Git, `39.3 MiB` Dedup Seeds)

All `2,152` `.gitignore`d Lean certificate shards in `Kepler.Spec` (`2,170` total manifest entries incl. `18` tracked files) are regenerated offline by `scripts/materialize_certs.py --all --verify` from compact in-git seeds (`39.3 MiB` deduplicated across `24` active families; `41.26 MiB` total tracked `codegen/`):

| Pillar | Family | Manifest Entries | In-Git Seed Size | Manifest |
|---|---|---:|---:|---|
| Graphs | `graphs_static_peel_s7` | `170` | `309.3 KiB` | `codegen/static_peel/manifest_tri_quad_static_s7.sha256` |
| Graphs | `graphs_static_peel_hex_s7` | `119` | `555.4 KiB` | `codegen/static_peel/manifest_hex_static_s7.sha256` |
| Graphs | `graphs_static_peel_pent_s7` | `240` | `3.7 MiB` | `codegen/static_peel/manifest_pent_static_s7.sha256` |
| hLP | `lp_densecore_s7` | `282` | `28.4 MiB` | `codegen/lp_densecore/manifest_dense_s7.sha256` |
| NLI | `nli_has140` / `nli_has140_has1` | `18 + 15` | `26.9 KiB` | `codegen/nli_has140/manifest_has140{,_has1}.sha256` |
| NLI | `nli_t11_direct` | `122` | `60.1 KiB` | `codegen/nli_t11_direct/manifest_t11_direct.sha256` |
| NLI | `nli_ox_4masters` | `151` | `1.2 MiB` | `codegen/nli_ox_4masters/manifest_ox_4masters.sha256` |
| NLI | `nli_tier1_diet` | `72` *(54 ign + 18 trk)* | `222.4 KiB` | `codegen/nli_tier1_diet/manifest_tier1_diet.sha256` |
| NLI | `nli_tier1_w64b5b` | `47` | `651.7 KiB` | `codegen/nli_tier1_w64b5b/manifest_tier1_w64b5b.sha256` |
| NLI | `nli_masters_rest_t11` | `83` | `883.7 KiB` | `codegen/nli_masters/manifest_nli_masters.sha256` |
| NLI | `nli_backport3` | `17` | `1.1 MiB` | `codegen/nli_backport3/manifest_backport3.sha256` |
| NLI | `nli_tsk_cell3` | `26` | `58.8 KiB` | `codegen/nli_tsk_cell3/manifest_tsk_cell3.sha256` |
| NLI | `nli_lp_w1` / `w2` / `w3` | `52 + 78 + 49` | `1.4 MiB` *(shared)* | `codegen/nli_lp_compact/manifest_lp_w{1,2,3}.sha256` |
| NLI | `nli_lp_fermat_{r3,nextwave,w3_7863}` | `21 + 3 + 2` | `28.7 KiB` | `codegen/nli_lp_compact/manifest_lp_{r3,nextwave,w3_7863_fermat}.sha256` |
| NLI | `nli_lp_w3_7863_flat56` | `19` | `75.3 KiB` | `codegen/nli_lp_compact/manifest_lp_w3_7863_flat56.sha256` |
| NLI | `nli_rest_compact` / `nli_rest_fhb_m0` | `153 + 26` | `328.5 KiB` | `codegen/nli_rest_compact/manifest_rest_{all36,fhb_m0}.sha256` |
| Local | `local_quad_direct` | `90` | `425.4 KiB` | `codegen/quad_direct/manifest_quad_direct.sha256` |
| Local | `penthex_direct` | `315` | `56.3 KiB` | `codegen/penthex_direct/manifest_penthex_direct.sha256` |
| **Total** | **24 active families** | **`2,170`** (`2,152` ign + `18` trk) | **`39.3 MiB`** *(dedup)* | **100% SHA-256 PASS (`2,170 / 2,170`)** |

---

## 5. Measured `Lean + Mathlib v4.37.0` Attestation Telemetry (`1d1835eda`)

### Cold-Build Telemetry (100% From Scratch, 5-Slot Guarded)

| Pillar | Tracked Files / LOC | Total Modules (incl. Shards) | `v4.37.0` Cold Build (`CPU·h`) | Share |
|---|---:|---:|---:|---:|
| **`Kepler/Nli/`** | `277` / `165,371` | `1,203` | **`7.181 CPU·h`** | `53.6%` |
| **`Kepler/Graphs/`** | `84` / `52,189` | `612` | **`3.423 CPU·h`** | `25.5%` |
| **`Kepler/Text/`** | `211` / `199,931` | `616` *(incl. `405` `QuadDirect`/`PentHexDirect` shards)* | **`1.720 CPU·h`** *(core Text: `0.28 CPU·h`)* | `12.8%` |
| **`Kepler/LP/`** | `121` / `75,301` | `402` *(incl. `282` `DenseCore` shards)* | **`1.062 CPU·h`** | `7.9%` |
| **`Kepler/Geom/`** | `10` / `5,645` | `10` | **`0.009 CPU·h`** (`33.4s`) | `0.1%` |
| **Apex (`Final`/`Spec`/Bridges)** | `5` / `1,338` | `5` | **`0.003 CPU·h`** (`12.3s`) | `<0.1%` |
| **Total (`Kepler.Spec` DAG)** | **`708` / `499,775` LOC** | **`2,848` modules** *(+ `935,374` LOC shards)* | **`13.399 CPU·h`** (`~2h 50m` on 5 slots) | **`100%`** |

### Full-DAG Bare C++ `leanchecker` Replay Telemetry (`v4.37.0`)

- **Checker**: `leanprover/lean4:v4.37.0` `bin/leanchecker` (`Lean.Environment.replay`)
- **Coverage**: **`2,848 / 2,848` PASS (`100.00%`), `0` FAIL, `0` UNCHECKED**
- **Wall Clock / CPU**: **`2h 13m 53s`** (`8,032.94 s`) on 6 workers; sum module wall **`48,006.65 s` (`13.335 CPU·h`)**, `5.98×` effective parallel efficiency
- **Root Entrypoints**: `Kepler.Final` (`4.09s`, `1.71 GiB`), `Kepler.Spec` (`4.07s`, `1.71 GiB`), `Kepler.Assembly` (`4.12s`, `1.71 GiB`), `Kepler.Text.Capstone` (`4.12s`, `1.35 GiB`)
- **Peak RSS Notes**:
  - Single-file compile peak RSS across all `2,848` modules: **`3.35 GiB`** (`L2Omk.OmkCert`; `2,842 / 2,848` modules `< 3.0 GiB`).
  - `leanchecker` single-module peak RSS: `Has140Align` (`5.15 GiB`), `L2Omk.OmkCert` (`3.34 GiB`), `K2Align` (`3.29 GiB`), `Taud660` (`3.15 GiB`), and all remaining `2,842` single-module checks `< 2.8 GiB`.
  - Two prefix-collision modules (`Kepler.Text.Fan.ContraFan` `10.26 GiB` / `6.04s` and `Kepler.Text.Fan.Polytope` `3.49 GiB` / `5.05s`) cause `leanchecker` to replay `4` and `2` child submodules in a single process respectively; `scripts/run_leanchecker.py` automatically detects and schedules them exclusively.

### Disk Footprint & Governance Gates (`1d1835eda`)

| Metric | Verified Value |
|---|---|
| Public `.olean` (`2,848` modules, excl. Mathlib) | **`530.66 MiB`** (down `7.0×` from pre-`module` `3.70 GiB`) |
| Private `.olean.private` (`2,848` modules) | **`2,715.64 MiB`** (`2.65 GiB`) |
| `scripts/materialize_certs.py --list` | **`2,170 / 2,170` OK** across `24` active families (`39.3 MiB` dedup seeds) |
| `scripts/check_codegen.py` | **PASS** (`58` registered families, `0` failures) |
| `scripts/check_acceptance_targets.py` | **PASS** (`Kepler.Final = 2,847`, `Kepler.Spec = 2,848`, `0` missing) |
| `scripts/check_antipatterns.py` (`708` tracked files) | **PASS** (`0` violations across all 6 static gates; `0` `*Auto*`, `0` `Text/*Part*`, `0` `LP/Legacy`, `0` `*Dirty*`/`*Legacy*`, `0` blanket `import Mathlib`, `0` non-table files `> 2,000` LOC) |

### Independent Multi-Kernel & `SafeVerify` Status (`Lean v4.37.0`)
- **`SafeVerify` (`GasStationManager/SafeVerify`, adapted to `v4.37.0` `Lean.collectAxioms`)**: **PASS (`--disallow-partial`)** on both:
  1. Full 4-theorem target (`the_kepler_conjecture_e2e`, `the_kepler_conjecture`, `spherePackingConstant_three_eq`, `leanEval_delta_three_eq`) vs `Kepler/Spec.olean`;
  2. **Zero-`Kepler`-import pure-Mathlib target** (`PureMathlibTarget.lean` importing only Mathlib `PiL2` / `Trigonometric.Basic` / `Set.Card`) vs `Kepler/Spec.olean`.
- **`leanchecker-paranoid` (bundled in `v4.37.0`)**: **PASS** on `Kepler.Spec` (`6.29s`, `1.64 GiB` RSS).
- **Rust `nanoda_bin 0.4.31` + `leanexport 3.1.0` (both bundled in `v4.37.0`)**: **Format & pipeline verified** (`Kepler.Statement` exported & checked `19,863` declarations with `0` typechecker errors in `5.30s` under `permitted_axioms = [propext, Classical.choice, Quot.sound]`). Full-DAG export of all `2,848` modules into a single stream requires large-RAM single-process export.
- **`lean4lean` (`digama0/lean4lean`)**: The `v4.37.0` toolchain binary reports an `incompatible header` (`4.35.0-nightly-2026-09-06`) on `v4.37.0` `.olean`s, and upstream `digama0/lean4lean` currently targets `v4.36.0`; `scripts/run_leanchecker.py --checker-bin <path>` is ready for drop-in replay once upstream bumps to `v4.37.0`.
