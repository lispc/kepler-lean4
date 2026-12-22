# Independent Audit & Reproducibility Dossier (`Lean + Mathlib v4.37.0`)

> **Latest Attested Release / Verified Checkpoint**: `v2.4` (proof/cert anchor `b3f15c8`; **`2.631 CPU·h`**, **`19m 33s`** `-j6` / **`17m 07s`** `-j9` 0-cache cold build, `788` `Kepler.Spec` modules, `788 / 788` `FastReplay` PASS in `15m 19s` / `1.257 CPU·h` / peak RSS `1.99 GiB`, 4-kernel cross-check PASS at `a39b1d6`: `con-ron` `7m 12s`, `con-leche` `11m 02s`, `nanoda_bin` `13m 16s` — all `0` errors / Std3, `358 / 358` tracked generated certs bit-exact, `0/0` grandfathered `>2,000` LOC)
> **Post-`v2.4` `main` Checkpoint (`fb3026c`)**: `793` tracked files / `586,940` LOC (`435` hw `334,966` + `358` gen `251,974`), `782` `Kepler.Spec` modules (`781` `Final`, `200` `Text`), `-10,657` net LOC, 100% legacy signed-`Int` `FQI` LP engine extinction, `-57.26 MB` (`-97.0%`) lane-measured LCNF `.c` sweep (`verify.py` `782/782` incremental PASS + `AxiomAudit.lean` 5/5 Std3 + `358/358` manifests OK; full 0-cache cold build & `FastReplay` remain anchored at `v2.4` / `b3f15c8` until next release).
> **Previous Attested Checkpoints / Releases**: `v2.3` (`8facb18`, `4d881ee`; `3.065 CPU·h`, `24m 17s`, `1,019` modules, `1,019/1,019` `FastReplay` `20m 18s`), `v2.2.0` (`0248033`; `3.510 CPU·h`, `26m 59s`, `1,303` modules), `v2.1.0` (`ee4c5bd`), `v2.0.0` (`1d1835eda`)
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
| **Bare-Kernel Replay (`FastReplay` / `leanchecker`)** | **`788 / 788` PASS (`0` FAIL)** at `b3f15c8` (`v2.3`: `1,019/1,019`; `v2.2.0`: `1,303/1,303`; `v2.1.0`: `1,656/1,656`; `v2.0.0`: `2,848/2,848`) | `scripts/run_leanchecker.py --root Kepler.Spec --fast-replay` (`b3f15c8`: **`15m 19s`** / `918.80s` wall, **`1.257 CPU·h`** sum module wall, peak RSS **`1.99 GiB`** [`2,040.3 MiB` on `LpNodesS7`], slowest `34.62s` [`Pent2BCert`], `0` prefix collisions; `8facb18`: `20m 18s` / `1.675 CPU·h`, peak RSS `5.04 GiB`; `0248033`: `22m 34s` / `1.864 CPU·h`, peak RSS `3.68 GiB`; `v2.1.0` stock `leanchecker`: `48m 44s` / `4.83 CPU·h`, `leanchecker-paranoid Kepler.Spec` PASS `7.55s`) |
| **External Multi-Kernel Check (`con-leche` / `con-ron` / `nanoda_bin`)** | **3/3 PASS (`RC = 0`, `0` swaps)** at `a39b1d6` (Std3 only) | Single `leanexport 3.1.0` closure (`2.8 GiB` / `55,359,692` lines, only `[propext, Classical.choice, Quot.sound]`): `con-leche --verified` **`224,890`** decls (`11m 02s`, `1.098 CPU·h`, `4.46 GiB` RSS); `con-ron --verified` **`224,890`** decls (`7m 12s`, `0.699 CPU·h`, `5.15 GiB` RSS); `nanoda_bin 0.4.31` **`227,975`** decls (`13m 16s`, `1.295 CPU·h`, `10.98 GiB` RSS, `unpermitted_axiom_hard_error: true`, pretty-printed all 3 target theorems) |
| **Anti-Tampering (`SafeVerify`)** | **PASS (`rc = 0`)** at `v2.0.0` (`1d1835eda`) | `GasStationManager/SafeVerify --disallow-partial` against both 4-theorem target & zero-`Kepler`-import pure-Mathlib target |

---

## 2. Post-`v2.0.0` Verified Trajectory (`1d1835eda` → `fa663d405` → `v2.1.0` → `0248033` → `8facb18` → `b3f15c8`)

Since the attested `v2.0.0` release (`13.40 CPU·h`, `2,848` modules, `499,775` tracked LOC), kernel-twinning, engine convergence, analytic `2^56` engines, pure-`Nat` flat fastjets, LCNF `noncomputable` core cleanup, mathematical shortcuts, and module consolidation have reduced `Kepler.Spec` to **`788` modules** (`-72.3%` vs `v2.0.0`, `-22.7%` vs `v2.3`), cold-build CPU by **`80.4%`** (**`5.09×`**, `13.399 → 2.631 CPU·h`), `-j6` wall clock to **`19m 33s`** (`-j9` **`17m 07s`**), and bare-kernel replay time to **`1.257 CPU·h` / `15m 19s`** with peak RSS **`1.99 GiB`** (`-60.5%` vs `v2.3`):

| Checkpoint | Tracked Files / LOC | `Kepler.Spec` Modules | Cold Build (`user+sys`) | Wall Clock | Notes |
|---|---:|---:|---:|---:|---|
| **`v2.0.0` (`1d1835eda`)** | `708` / `499,775` | `2,848` | `13.399 CPU·h` | `~2h 50m` | Full-DAG `2,848/2,848` `leanchecker` + `SafeVerify` PASS; `530.7 MiB` public `.olean`, `2.65 GiB` `.olean.private`, peak RSS `≤ 3.35 GiB` |
| **Mid-campaign (`fa663d405`)** | — / `404,617` | `2,317` | **`5.372 CPU·h`** (`4.977h user`) | **`1h 32m 09s`** | `Nli 2.810h` (`52.3%`), `Text 0.986h` (`18.4%`), `Graphs 0.914h` (`17.0%`), `LP 0.649h` (`12.1%`), `Geom+Apex 0.012h` (`0.3%`); 4/4 `Kepler.Spec` axioms PASS |
| **`v2.1.0` (`ee4c5bd`)** | **`708` / `382,892`** | **`1,656`** | **`5.400 CPU·h`** (`4.985h user + 0.415h sys`) | **`45m 42s`** (`2,742.13s`, `LEAN_NUM_THREADS=6 lake build`) | **`3.7×` wall / `2.48×` CPU vs `v2.0.0`**; `321.1 MiB` public `.olean`, `2.29 GiB` `.olean.private`, peak RSS `3.36 GiB` (`0` swaps); `1,656/1,656` `leanchecker` PASS (`48m 44s`, `4.83 CPU·h`), `leanchecker-paranoid` `7.55s` PASS |
| **`v2.2.0` (`0248033`)** | **`575` / `415,990`** | **`1,303`** | **`3.510 CPU·h`** (`3.165h user + 0.345h sys`) | **`26m 59s`** (`1,619.00s`, `LEAN_NUM_THREADS=6 lake build`) | **`-35.0%` CPU / `-41.0%` wall vs `v2.1.0`** (`9,379` jobs; `task-912` `1,296` + `task-953` `7` tail mods after 1-line `Cell3Certs` `@[expose]` fix); `autoImplicit = false`; `331.0 MiB` public `.olean`, `2.36 GiB` `.olean.private`, `64.1 MiB` `.ir`, peak RSS `3.88 GiB` (`max_sum_rss = 14.77 GiB`, `vm_pressure = 1`, `0` swaps); **`1,303/1,303` `FastReplay` PASS (`22m 34s`, `1.864 CPU·h`)** |
| **`v2.3` (`8facb18` / `c483c8b`)** | **`1,030` / `609,777`** (`431` hw `327,422` + `599` gen `282,355`) | **`1,019`** | **`3.065 CPU·h`** (`2.844h user + 0.221h sys`) | **`24m 17s`** (`1,456.85s`, `LEAN_NUM_THREADS=6 lake build`) | **`-12.7%` CPU / `-10.0%` wall vs `v2.2.0`** (`-43.2%` / `-46.9%` vs `v2.1.0`, **`4.37×` CPU vs `v2.0.0`**; `8,803` jobs, clean-clone 0-cache with zero codegen/GLPK, `AxiomAudit.lean` 5/5 Std3); `576` tame graphs (`-81.6%`), `7,125` LP leaves (`-37.2%`); `0/0` grandfathered `>2,000` LOC; **`221.3 MiB`** public `.olean` (`-33.1%`), **`1.99 GiB`** `.olean.private` (`-15.6%`), **`63.6 MiB`** `.ir` (`-0.8%`), peak RSS **`5.83 GiB`** (`max_sum_rss = 11.95 GiB`, `vm_pressure = 1`, `0` swaps); **`1,019/1,019` `FastReplay` PASS (`20m 18s`, `1.675 CPU·h`, peak RSS `5.04 GiB`)**; **`599/599` `materialize_certs --all --verify` bit-exact** |
| **`v2.4` (`b3f15c8`)** | **`799` / `597,597`** (`441` hw `345,623` + `358` gen `251,974`) | **`788`** | **`2.631 CPU·h`** (`2.418h user + 0.213h sys`) | **`19m 33s`** (`1,172.73s`, `-j6`) / **`17m 07s`** (`1,026.99s`, `-j9`) | **`-14.2%` CPU / `-19.5%` `-j6` wall vs `v2.3`** (**`-29.5%` `-j9` wall**, **`5.09×` CPU vs `v2.0.0`**; `8,341` jobs, `95.2%` `-j6` core eff., clean-clone 0-cache, `AxiomAudit.lean` 5/5 Std3); `0/0` grandfathered `>2,000` LOC; **`242.3 MiB`** public `.olean`, **`2.01 GiB`** `.olean.private`, **`71.9 MiB`** `.c` (`631.2 MiB` full `ir/` incl. `.json`), peak RSS **`2.95 GiB`** (`-49.4%`, `max_sum_rss = 9.07 GiB` `-j6` / `13.15 GiB` `-j9`, `vm_pressure = 1`, `0` swaps); **`788/788` `FastReplay` PASS (`15m 19s`, `1.257 CPU·h`, peak RSS `1.99 GiB` [`-60.5%`], slowest `34.62s`)**; **`358/358` `materialize_certs --all --verify` bit-exact** |
| **Post-`v2.4` NLI convergence (`fb3026c`)** | **`793` / `586,940`** (`435` hw `334,966` + `358` gen `251,974`) | **`782`** | `—` *(not re-run)* | `—` *(incremental)* | Wave 1+2 (`9ea2007..fb3026c`): `-10,657` net LOC, `-6` mods (`Final 781`, `Text 200`), 100% signed-`Int` `FQI` LP engine extinction, `-57.26 MB` (`-97.0%`) lane-measured LCNF `.c` sweep; `verify.py` `782/782` incremental PASS + `AxiomAudit.lean` 5/5 Std3 + `358/358` manifests OK (0 diff) |

Per-pillar breakdown at `0248033` (`1,303` modules; Lake `Built` module-wall sum `2.563 h` / `FastReplay` sum `1.864 h`): `Nli` `701`m (`1.164 h` / `0.831 h`, `44.6%`), `Graphs` `268`m (`0.549 h` / `0.376 h`, `20.2%`), `Text` `164`m (`0.462 h` / `0.353 h`, `18.9%`), `LP` `160`m (`0.385 h` / `0.299 h`, `16.0%`), `Geom` `5`m (`0.002 h` / `0.002 h`), `Apex` `5`m (`0.002 h` / `0.003 h`).

Per-pillar breakdown at `8facb18` / `c483c8b` (`1,019` modules; Lake `Built` module-wall sum `2.288 h`, `8,237.92s` / `FastReplay` sum `1.675 h`, `6,029.64s`): `Nli` `609`m (`1.068 h` / `0.726 h`), `Graphs` `180`m (`0.575 h` / `0.478 h`), `Text` `137`m (`0.444 h` / `0.314 h`), `LP` `83`m (`0.195 h` / `0.152 h`), `Geom` `5`m (`0.003 h` / `0.002 h`), `Apex` `5`m (`0.002 h` / `0.003 h`).

Per-pillar breakdown at `b3f15c8` (`788` modules; Lake `Built` module-wall sum **`1.861 h`**, `6,697.9s`, **`-18.7%`** vs `v2.3` / `FastReplay` sum **`1.257 h`**, `4,525.97s`, **`-25.0%`**): `Nli` `378`m (**`0.928 h`** / **`0.588 h`**, `49.9%` / `46.8%`), `Graphs` `181`m (**`0.477 h`** / **`0.397 h`**, `25.7%` / `31.6%`), `Text` `132`m (**`0.273 h`** / **`0.153 h`**, `14.7%` / `12.2%`, **`-38.4%` build / `-51.3%` replay**), `LP` `87`m (**`0.175 h`** / **`0.113 h`**, `9.4%` / `9.0%`, **`-10.1%` build / `-25.4%` replay**), `Geom` `5`m (`0.003 h` / `0.003 h`), `Apex` `5`m (`0.002 h` / `0.003 h`). Slowest single build modules are now smoothly balanced (`Pent2BCert` **`44.0s`**, `AnalyticLpSoundGeom` `40.0s`, `CertSoundLeaf56` `39.0s`); slowest `FastReplay` module is `Pent2BCert` **`34.62s`** (down `7.4×` from `v2.3`'s `257.7s` `ConcavCerts`).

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
Per the **2026-12-20** policy decision (`DECISIONS.md` ADR-10 upgrade, landed at `8facb18`), all active `Kepler.Spec` generated certificate `.lean` files (`358` files at `v2.4` / `b3f15c8`; `599` at `v2.3`) are tracked directly in git (`0` untracked `.lean` files under `lean/Kepler/`). Ordinary verifiers do **not** need C/C++17, GLPK, or `scripts/materialize_certs.py`:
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

# 5. Optional independent external kernels via `leanexport` NDJSON (bundled in Lean v4.37.0)
(cd lean && lake env leanexport Kepler.Spec -- \
  Kepler.Spec.the_kepler_conjecture_e2e Kepler.Spec.the_kepler_conjecture \
  Kepler.Spec.spherePackingConstant_three_eq Kepler.Spec.leanEval_delta_three_eq \
  > /tmp/kepler_spec.ndjson)
con-leche --verified --jobs=6 /tmp/kepler_spec.ndjson   # ~11m 02s, ~4.5 GiB RSS
con-ron --verified --jobs=6 /tmp/kepler_spec.ndjson     # ~7m 12s,  ~5.2 GiB RSS
# nanoda_bin 0.4.31: pass JSON config with export_file_path="/tmp/kepler_spec.ndjson",
#   permitted_axioms=["propext","Classical.choice","Quot.sound"], unpermitted_axiom_hard_error=true,
#   nat_extension=true, string_extension=true, num_threads=6, stack_size_bytes=134217728
```

### Developer / Maintainer: Certificate Regeneration (`codegen/`)
Only maintainers regenerating or auditing certificate emitters need a C/C++17 compiler and **GLPK** (`brew install glpk` / `apt install libglpk-dev`):
```sh
python3 scripts/materialize_certs.py --all --verify-only   # fast SHA-256 check (< 0.2s, no GLPK)
python3 scripts/materialize_certs.py --all --verify        # full offline regeneration & SHA-256 check
```

---

## 5. Certificate Seed & Manifest Inventory (`v2.4` / `b3f15c8`)

At `v2.4` (`b3f15c8`), all **`358 / 358`** active manifest entries across **`21` SHA-256 manifests** under `codegen/` were verified bit-for-bit from **`34.90 MiB`** of compressed seeds (`290` tracked files / `41.85 MiB` total under `codegen/`) via `scripts/materialize_certs.py --all --verify` with zero diff against git (exact per-family manifests listed in [`codegen/REGISTRY.tsv`](../codegen/REGISTRY.tsv)). Historical baselines: `v2.3` (`8facb18`) `599` entries / `35.10 MiB` seeds; `v2.2.0` (`0248033`) `807` entries / `43.0 MiB` seeds. All active generated `.lean` files (`251,974` LOC / `56.94 MB`) are committed directly in git so `codegen/` serves purely as a maintainer-side regeneration and audit suite.

---

## 6. Independent Multi-Kernel Notes (`v4.37.0`)

At `v2.4` (`b3f15c8` / `a39b1d6`), `Kepler.Spec` passed cross-verification across **four independent kernels** (all `RC = 0`, `0` swaps, strictly `[propext, Classical.choice, Quot.sound]`):

| Kernel / Verifier | Implementation & Trust Boundary | Scope Verified | Wall Clock | CPU Time | Peak RSS (Footprint) | Outcome |
|---|---|---|---:|---:|---:|---|
| **`Lean v4.37.0`** (`-j6` baseline) | Official C++ kernel (full cold build) | `788` modules | `19m 33s` | `2.631 CPU·h` | `2.95 GiB` (single) | **PASS** (Std3) |
| **`FastReplay`** | Bare C++ kernel replay (zero `unsafe`) | `788 / 788` modules | `15m 19s` | `1.257 CPU·h` | `1.99 GiB` | **PASS** (Std3) |
| **`con-leche --verified`** | Formally verified Lean kernel (`--jobs=6`, set-theoretic soundness) | `224,890` decls | **`11m 02s`** (`662.27s`) | `1.098 CPU·h` | `4.46 GiB` (`4.11 GiB`) | **PASS** (`RC = 0`, `99.9%` util.) |
| **`con-ron --verified`** | Independent Rust + mimalloc port of `con-leche` (`--jobs=6`) | `224,890` decls\* | **`7m 12s`** (`431.71s`) | **`0.699 CPU·h`** | `5.15 GiB` (`4.04 GiB`) | **PASS** (`RC = 0`) |
| **`nanoda_bin 0.4.31`** | Independent Rust type checker (`num_threads=6`) | `227,975` decls\*\* | **`13m 16s`** (`796.38s`) | `1.295 CPU·h` | `10.98 GiB` (`10.79 GiB`) | **PASS** (`RC = 0`, Std3 allowlist) |

- **Export (`leanexport 3.1.0`)**: Filtering `Kepler.Spec` to the 4 exported theorems took `106.04s` (`100.38s` user + `4.17s` sys, max RSS `8.68 GiB`), emitting `2.8 GiB` (`55,359,692` lines) containing strictly 3 non-unsafe axiom records: `propext`, `Classical.choice`, and `Quot.sound`. (`con-leche`/`con-ron` decline `.olean` format v4 directly, so NDJSON is the sanctioned path.)
- \* `con-ron` parsed the file in `13.42s` and checked in `418.24s` (`54,062,963` expression nodes, `3,116` level nodes, `1,104,587` name nodes); `con-leche` parsed in `3.6s` and checked in `658.5s`.
- \*\* `nanoda_bin` counts expanded inductive constructors/recursors individually (`227,975` vs `224,890` fold records), ran with `stack_size_bytes = 134217728`, `unpermitted_axiom_hard_error = true`, `nat_extension = true`, `string_extension = true`, and independently pretty-printed `the_kepler_conjecture_e2e`, `spherePackingConstant_three_eq`, and `leanEval_delta_three_eq` alongside the 3 standard axioms.
- **`FastReplay` historical baselines**: `8facb18` (`v2.3`): `1,019 / 1,019` PASS in `20m 18s` (`1,218.27s`, `1.675 CPU·h`, peak RSS `5.04 GiB`); `0248033` (`v2.2.0`): `1,303 / 1,303` PASS in `22m 34s` (`1.864 CPU·h`, peak RSS `3.68 GiB`).
- **`leanchecker` & `leanchecker-paranoid` (C++, bundled in `v4.37.0`)**: Historical full-DAG replay attested at `v2.1.0` (`ee4c5bd`) with `1,656 / 1,656` PASS (`0` FAIL) in `48m 44s` (`2,923.64s` wall, `4.83 CPU·h` sum module wall; regular modules peak RSS `3.36 GiB`, isolated exclusive umbrella `Kepler.Text.Fan.ContraFan` `10.05 GiB`), plus `leanchecker-paranoid Kepler.Spec` PASS in `7.55s` (`v2.0.0`: `2,848/2,848` PASS in `2h 13m 53s` / `13.34 CPU·h`).
- **`SafeVerify` (`GasStationManager/SafeVerify`, `--disallow-partial`)**: Passed against both the 4-theorem `Kepler.Spec` surface and a zero-`Kepler`-import pure-Mathlib target (`v2.0.0`).
- **`lean4lean` (`digama0/lean4lean`)**: Upstream currently targets `v4.36.0` (bundled `v4.37.0` binary reports `incompatible header` on `v4.37.0` `.olean`s); `scripts/run_leanchecker.py --checker-bin <path>` is ready once upstream bumps to `v4.37.0`.
