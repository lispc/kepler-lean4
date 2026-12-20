# Independent Audit & Reproducibility Dossier (`Lean + Mathlib v4.37.0`)

> **Latest Attested Release**: `v2.2.0` ([`lispc/kepler-lean4`](https://github.com/lispc/kepler-lean4), code commit `0248033`, `autoImplicit = false` repo-wide; `3.510 CPU·h`, `26m 59s` cold build, `1,303 / 1,303` `FastReplay`)
> **Previous Attested Releases**: `v2.1.0` (`ee4c5bd`), `v2.0.0` (`1d1835eda`)
> **Toolchain**: `leanprover/lean4:v4.37.0` + pinned `mathlib@v4.37.0` (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a` in `lean/lake-manifest.json`)

---

## 1. Executive Attestation & Trusted Computing Base (TCB)

The full end-to-end formal proof of the **Kepler Conjecture** in [`lean/Kepler/Final.lean`](../lean/Kepler/Final.lean) and the single-page specification entrypoint [`lean/Kepler/Spec.lean`](../lean/Kepler/Spec.lean) is verified in a **single Lean 4 kernel (`v4.37.0`)** under **True Standard Three**:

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

### TCB Audit Checklist

| TCB Property | Verified Status | Verification Method |
|---|---|---|
| **Standard Axioms Only** | `propext`, `Classical.choice`, `Quot.sound` ONLY | Live `#print axioms` (`lean/scripts/AxiomAudit.lean` & `lean/Kepler/Spec.lean`) |
| **Zero `sorryAx` / `admit`** | **0** across all tracked & materialized `.lean` files | `#print axioms` + `scripts/check_antipatterns.py` (`0` violations) |
| **Zero `native_decide` (`Lean.ofReduceBool`)** | **0** (all 585 historical shards retired by `StaticPeel`/`StaticCert`) | `#print axioms` + `scripts/check_antipatterns.py` (`0` violations) |
| **Zero Custom / Cross-Prover Axioms** | **0** (single Lean 4 prover) | `#print axioms` + `scripts/check_antipatterns.py` |
| **Zero `unsafe` / `implemented_by` / `@[extern]`** | **0** across all tracked `lean/Kepler/**/*.lean` | `scripts/check_antipatterns.py` + `leanchecker` replay |
| **Untrusted External Generators** | All Python / C / C++17 / GLPK emitters outside TCB | Kernel re-checks emitted certificates via `decide +kernel` / `rfl` / soundness proofs |
| **Bare-Kernel Replay (`FastReplay` / `leanchecker`)** | **`1,303 / 1,303` PASS (`0` FAIL)** at `0248033` (`v2.1.0`: `1,656/1,656`; `v2.0.0`: `2,848/2,848`) | `scripts/run_leanchecker.py --root Kepler.Spec --fast-replay` (`0248033`: **`22m 34s`** / `1,354.2s` wall, **`1.864 CPU·h`** sum module wall, peak RSS `3.68 GiB`, `0` prefix collisions; `v2.1.0` stock `leanchecker`: `48m 44s` / `4.83 CPU·h`, `leanchecker-paranoid Kepler.Spec` PASS `7.55s`) |
| **Anti-Tampering (`SafeVerify`)** | **PASS (`rc = 0`)** at `v2.0.0` (`1d1835eda`) | `GasStationManager/SafeVerify --disallow-partial` against both 4-theorem target & zero-`Kepler`-import pure-Mathlib target |

---

## 2. Post-`v2.0.0` Verified Trajectory (`1d1835eda` → `fa663d405` → `v2.1.0` → `0248033`)

Since the attested `v2.0.0` release (`13.40 CPU·h`, `2,848` modules, `499,775` tracked LOC), kernel-twinning, engine convergence, analytic `2^56` engines, and module consolidation have cut cold-build CPU by **`73.8%`** (`3.82×`) and bare-kernel replay time by **`83%`** vs `v2.0.0` (`2.16×` wall / `2.59×` sum module wall vs `v2.1.0`):

| Checkpoint | Tracked Files / LOC | `Kepler.Spec` Modules | Cold Build (`user+sys`) | Wall Clock | Notes |
|---|---:|---:|---:|---:|---|
| **`v2.0.0` (`1d1835eda`)** | `708` / `499,775` | `2,848` | `13.399 CPU·h` | `~2h 50m` | Full-DAG `2,848/2,848` `leanchecker` + `SafeVerify` PASS; `530.7 MiB` public `.olean`, `2.65 GiB` `.olean.private`, peak RSS `≤ 3.35 GiB` |
| **Mid-campaign (`fa663d405`)** | — / `404,617` | `2,317` | **`5.372 CPU·h`** (`4.977h user`) | **`1h 32m 09s`** | `Nli 2.810h` (`52.3%`), `Text 0.986h` (`18.4%`), `Graphs 0.914h` (`17.0%`), `LP 0.649h` (`12.1%`), `Geom+Apex 0.012h` (`0.3%`); 4/4 `Kepler.Spec` axioms PASS |
| **`v2.1.0` (`ee4c5bd`)** | **`708` / `382,892`** | **`1,656`** | **`5.400 CPU·h`** (`4.985h user + 0.415h sys`) | **`45m 42s`** (`2,742.13s`, `LEAN_NUM_THREADS=6 lake build`) | **`3.7×` wall / `2.48×` CPU vs `v2.0.0`**; `321.1 MiB` public `.olean`, `2.29 GiB` `.olean.private`, peak RSS `3.36 GiB` (`0` swaps); `1,656/1,656` `leanchecker` PASS (`48m 44s`, `4.83 CPU·h`), `leanchecker-paranoid` `7.55s` PASS |
| **`v2.2.0` (`0248033`)** | **`575` / `415,990`** | **`1,303`** | **`3.510 CPU·h`** (`3.165h user + 0.345h sys`) | **`26m 59s`** (`1,619.00s`, `LEAN_NUM_THREADS=6 lake build`) | **`-35.0%` CPU / `-41.0%` wall vs `v2.1.0`** (`9,379` jobs; `task-912` `1,296` + `task-953` `7` tail mods after 1-line `Cell3Certs` `@[expose]` fix); `autoImplicit = false`; `331.0 MiB` public `.olean`, `2.36 GiB` `.olean.private`, `64.1 MiB` `.ir`, peak RSS `3.88 GiB` (`max_sum_rss = 14.77 GiB`, `vm_pressure = 1`, `0` swaps); **`1,303/1,303` `FastReplay` PASS (`22m 34s`, `1.864 CPU·h`)** |

Per-pillar breakdown at `0248033` (`1,303` modules; Lake `Built` module-wall sum `2.563 h` / `FastReplay` sum `1.864 h`): `Nli` `701`m (`1.164 h` / `0.831 h`, `44.6%`), `Graphs` `268`m (`0.549 h` / `0.376 h`, `20.2%`), `Text` `164`m (`0.462 h` / `0.353 h`, `18.9%`), `LP` `160`m (`0.385 h` / `0.299 h`, `16.0%`), `Geom` `5`m (`0.002 h` / `0.002 h`), `Apex` `5`m (`0.002 h` / `0.003 h`).

---

## 3. Statement Fidelity (3-in-1 Audit)

1. **Flyspeck Counting Statement (`Kepler.the_kepler_conjecture_e2e`)**:
   ```lean
   ∀ V : Set (EuclideanSpace ℝ (Fin 3)),
     (∀ u ∈ V, ∀ v ∈ V, dist u v < 2 → u = v) →
     ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
       ((V ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r).ncard : ℝ) ≤
         Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2
   ```
   Audited line-by-line against `reference/flyspeck` (`text_formalization/general/the_main_statement.hl:19-24`) in [`docs/statement-fidelity.md`](statement-fidelity.md), including `Kepler.Packing.finite_inter_ball`.
2. **SAIR Mathathon P15 / `Sphere-Packing-Lean` (`Kepler.spherePackingConstant_three_eq`)**:
   Proves `SpherePackingBridge.SpherePackingConstant 3 = ENNReal.ofReal (Real.pi / Real.sqrt 18)` in [`lean/Kepler/DensityBridge.lean`](../lean/Kepler/DensityBridge.lean), pairing `the_kepler_conjecture_e2e` with an unconditional FCC lattice lower bound (`fcc_density_ge`).
3. **`lean-eval` (`Kepler.leanEval_delta_three_eq`)**:
   Proves `LeanEvalBridge.Δ 3 = Real.pi / Real.sqrt 18` from the same bridge.

---

## 4. Clean-Clone Verification

### Ordinary Verifiers (No Codegen Required)
Per the **2026-12-20** policy decision (`DECISIONS.md` ADR-10 upgrade), all active `Kepler.Spec` generated certificate `.lean` files are tracked directly in git (landing atomically once the final `v2.3` lanes merge). Ordinary verifiers do **not** need C/C++17, GLPK, or `scripts/materialize_certs.py`:
- [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.37.0` from `lean/lean-toolchain`)
- Python `>= 3.12` (stdlib only, optional — for static gates, `verify.py`, and `run_leanchecker.py`)
- Recommended hardware: `>= 16 GiB` RAM, ~20 GiB free disk (including Mathlib cache)

```sh
# 1. Clone and fetch prebuilt v4.37.0 Mathlib .olean cache
git clone https://github.com/lispc/kepler-lean4.git && cd kepler-lean4
(cd lean && lake exe cache get)

# 2. Standard Lake build (`defaultTargets = ["KeplerSpec"]`) + `#print axioms` audit
(cd lean && LEAN_NUM_THREADS=6 lake build && lake env lean scripts/AxiomAudit.lean)
# (Optional RAM-bounded DAG build with per-module TSV telemetry:)
# python3 scripts/verify.py --max-jobs 5 --max-ram-gb 24 --check-axioms --log-tsv verify_build.tsv

# 3. Optional static governance & trust-hygiene gates (0 Lean, < 2s)
python3 scripts/check_acceptance_targets.py
python3 scripts/check_antipatterns.py
python3 scripts/check_codegen.py

# 4. Independent bare-kernel replay across 100% of Kepler.Spec modules (`FastReplay`, zero `unsafe`)
python3 scripts/run_leanchecker.py --root Kepler.Spec --fast-replay --max-workers 5 --max-ram-gb 24 --resume --state-file /tmp/lc_final.json
# (Stock C++ `leanchecker`: drop `--fast-replay`.)
```

### Developer / Maintainer: Certificate Regeneration (`codegen/`)
Only maintainers regenerating or auditing certificate emitters need a C/C++17 compiler and **GLPK** (`brew install glpk` / `apt install libglpk-dev`):
```sh
python3 scripts/materialize_certs.py --all --verify-only   # fast SHA-256 check (< 0.2s, no GLPK)
python3 scripts/materialize_certs.py --all --verify        # full offline regeneration & SHA-256 check
```

---

## 5. Certificate Seed & Manifest Inventory (`v2.2.0` / `0248033` Historical Baseline)

At the attested `v2.2.0` release (`0248033`), all `807` active manifest entries across `24` certificate families were verified bit-for-bit from `43.0 MiB` of deduplicated in-git seeds under `codegen/` via `scripts/materialize_certs.py --all --verify` (exact per-family manifests listed in [`codegen/REGISTRY.tsv`](../codegen/REGISTRY.tsv)). Starting with `v2.3` (2026-12-20 decision), `codegen/` remains for maintainer-side regeneration and audit while all active generated `.lean` files are committed directly in git.

---

## 6. Independent Multi-Kernel Notes (`v4.37.0`)

- **`FastReplay` (`lean/scripts/FastReplay.lean`, zero `unsafe`, bundled `v4.37.0` C++ kernel)**: Full-DAG replay verified at **`0248033`** with **`1,303 / 1,303` PASS (`0` FAIL, `0` unchecked, `0` prefix collisions)** in **`22m 34s`** (`1,354.2s` wall, **`1.864 CPU·h`** sum module wall, peak single-module RSS **`3.68 GiB`** / `3,771.4 MiB`).
- **`leanchecker` & `leanchecker-paranoid` (C++, bundled in `v4.37.0`)**: Historical full-DAG replay attested at **`v2.1.0` (`ee4c5bd`)** with **`1,656 / 1,656` PASS (`0` FAIL)** in `48m 44s` (`2,923.64s` wall, `4.83 CPU·h` sum module wall; regular modules peak RSS `3.36 GiB`, isolated exclusive umbrella `Kepler.Text.Fan.ContraFan` `10.05 GiB`), plus `leanchecker-paranoid Kepler.Spec` PASS in `7.55s` (prior `v2.0.0` baseline: `2,848/2,848` PASS in `2h 13m 53s` / `13.34 CPU·h`).
- **`SafeVerify` (`GasStationManager/SafeVerify`, `--disallow-partial`)**: Passed against both the 4-theorem `Kepler.Spec` surface and a zero-`Kepler`-import pure-Mathlib target (`v2.0.0`).
- **`lean4lean` (`digama0/lean4lean`)**: Upstream currently targets `v4.36.0` (bundled `v4.37.0` binary reports `incompatible header` on `v4.37.0` `.olean`s); `scripts/run_leanchecker.py --checker-bin <path>` is ready once upstream bumps to `v4.37.0`.
