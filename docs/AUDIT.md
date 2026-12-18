# Independent Audit & Reproducibility Dossier (`Lean + Mathlib v4.37.0`)

> **Latest Attested Release**: `v2.1.0` ([`lispc/kepler-lean4`](https://github.com/lispc/kepler-lean4), attested code commit `ee4c5bd`)
> **Previous Attested Release**: `v2.0.0` (commit `1d1835eda`)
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
| **Bare-Kernel Replay (`leanchecker`)** | **`1,656 / 1,656` PASS (`0` FAIL)** at `v2.1.0` (`ee4c5bd`; `v2.0.0`: `2,848 / 2,848` PASS) | `scripts/run_leanchecker.py --root Kepler.Spec` (`v2.1.0`: `48m 44s` / `2,923.64s` wall, `4.83 CPU·h` sum module wall; `leanchecker-paranoid Kepler.Spec` PASS `7.55s`) |
| **Anti-Tampering (`SafeVerify`)** | **PASS (`rc = 0`)** at `v2.0.0` (`1d1835eda`) | `GasStationManager/SafeVerify --disallow-partial` against both 4-theorem target & zero-`Kepler`-import pure-Mathlib target |

---

## 2. Post-`v2.0.0` Verified Trajectory (`1d1835eda` → `fa663d405` → `v2.1.0` / `ee4c5bd`)

Since the attested `v2.0.0` release (`13.40 CPU·h`, `2,848` modules, `499,775` tracked LOC), kernel-twinning, engine convergence (`6 → 2` NLI stacks), and Mathlib modernization have cut build cost and codebase size by more than half:

| Checkpoint | Tracked Files / LOC | `Kepler.Spec` Modules | Cold Build (`user+sys`) | 5-Slot Wall Clock | Notes |
|---|---:|---:|---:|---:|---|
| **`v2.0.0` (`1d1835eda`)** | `708` / `499,775` | `2,848` | `13.399 CPU·h` | `~2h 50m` | Full-DAG `2,848/2,848` `leanchecker` + `SafeVerify` PASS; `530.7 MiB` public `.olean`, `2.65 GiB` `.olean.private`, peak RSS `≤ 3.35 GiB` |
| **Mid-campaign (`fa663d405`)** | — / `404,617` | `2,317` | **`5.372 CPU·h`** (`4.977h user`) | **`1h 32m 09s`** | `Nli 2.810h` (`52.3%`), `Text 0.986h` (`18.4%`), `Graphs 0.914h` (`17.0%`), `LP 0.649h` (`12.1%`), `Geom+Apex 0.012h` (`0.3%`); 4/4 `Kepler.Spec` axioms PASS |
| **`v2.1.0` (`ee4c5bd`)** | **`708` / `382,892`** | **`1,656`** | **`5.400 CPU·h`** (`4.985h user + 0.415h sys`) | **`45m 42s`** (`2,742.13s`, `LEAN_NUM_THREADS=6 lake build`) | **`3.7×` wall / `2.48×` CPU vs `v2.0.0`**; `321.1 MiB` public `.olean`, `2.29 GiB` `.olean.private`, peak RSS `3.36 GiB` (`0` swaps); `1,656/1,656` `leanchecker` PASS (`48m 44s`, `4.83 CPU·h`), `leanchecker-paranoid` `7.55s` PASS |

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

## 4. Clean-Clone Deterministic Reproduction

### Prerequisites
- [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.37.0` from `lean/lean-toolchain`)
- Python `>= 3.12` (stdlib only), C/C++17 compiler, and **GLPK** (`brew install glpk` / `apt install libglpk-dev`)
- Recommended hardware: `>= 16 GiB` RAM, ~20 GiB free disk (including Mathlib cache)

### Verification Commands

```sh
# 1. Clone and fetch prebuilt v4.37.0 Mathlib .olean cache
git clone https://github.com/lispc/kepler-lean4.git && cd kepler-lean4
(cd lean && lake exe cache get)

# 2. Materialize all 24 active certificate families from in-git seeds (39.3 MiB dedup, < 2 min)
python3 scripts/materialize_certs.py --all --verify

# 3. Run all static governance & trust-hygiene gates (0 Lean, < 2s)
python3 scripts/check_codegen.py
python3 scripts/check_acceptance_targets.py
python3 scripts/check_antipatterns.py

# 4. Standard Lake build (`defaultTargets = ["KeplerSpec"]`) + `#print axioms` audit
(cd lean && LEAN_NUM_THREADS=6 lake build && lake env lean scripts/AxiomAudit.lean)
# (Optional RAM-bounded DAG build with per-module TSV telemetry:)
# python3 scripts/verify.py --max-jobs 5 --max-ram-gb 24 --check-axioms --log-tsv verify_build.tsv

# 5. Independent bare-kernel replay across 100% of Kepler.Spec modules
python3 scripts/run_leanchecker.py --root Kepler.Spec --max-workers 6 --max-ram-gb 22 --resume --state-file /tmp/lc_final.json
```

---

## 5. Active Certificate Seed Inventory (`v2.1.0` / `ee4c5bd`, `1,022 / 1,022` SHA-256)

All `1,022` active manifest entries across `24` certificate families are regenerated offline from `42.7 MiB` of deduplicated in-git seeds under `codegen/` and verified bit-for-bit by `scripts/materialize_certs.py --all --verify` (exact per-family manifests listed in [`codegen/REGISTRY.tsv`](../codegen/REGISTRY.tsv)).

---

## 6. Independent Multi-Kernel Notes (`v4.37.0`)

- **`leanchecker` & `leanchecker-paranoid` (C++, bundled in `v4.37.0`)**: Full-DAG replay attested at **`v2.1.0` (`ee4c5bd`)** with **`1,656 / 1,656` PASS (`0` FAIL)** in `48m 44s` (`2,923.64s` wall, `4.83 CPU·h` sum module wall; regular modules peak RSS `3.36 GiB`, isolated exclusive umbrella `Kepler.Text.Fan.ContraFan` `10.05 GiB`), plus `leanchecker-paranoid Kepler.Spec` PASS in `7.55s` (prior `v2.0.0` baseline: `2,848/2,848` PASS in `2h 13m 53s` / `13.34 CPU·h`).
- **`SafeVerify` (`GasStationManager/SafeVerify`, `--disallow-partial`)**: Passed against both the 4-theorem `Kepler.Spec` surface and a zero-`Kepler`-import pure-Mathlib target (`v2.0.0`).
- **`lean4lean` (`digama0/lean4lean`)**: Upstream currently targets `v4.36.0` (bundled `v4.37.0` binary reports `incompatible header` on `v4.37.0` `.olean`s); `scripts/run_leanchecker.py --checker-bin <path>` is ready once upstream bumps to `v4.37.0`.
