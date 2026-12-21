# The Kepler Conjecture in Lean 4

[中文版](README.zh.md) · [`lean-eval` Accepted](https://lean-lang.org/eval/problems/kepler_conjecture/) · [Paper (`PDF`)](paper/kepler_lean4.pdf) · [Audit (`docs/AUDIT.md`)](docs/AUDIT.md)

An unconditional, single-kernel formal proof of the **Kepler conjecture** in **Lean 4 + Mathlib** (`v4.37.0`): the supremum of congruent sphere-packing density in $\mathbb{R}^3$ is **$\pi / \sqrt{18} \approx 0.74048$**.

Every theorem in [`lean/Kepler/Final.lean`](lean/Kepler/Final.lean) and [`lean/Kepler/Spec.lean`](lean/Kepler/Spec.lean) depends strictly on **Standard Three** axioms — zero `sorryAx`, zero `native_decide`, zero custom or cross-prover axioms:

```lean
#print axioms Kepler.the_kepler_conjecture_e2e        -- [propext, Classical.choice, Quot.sound]
#print axioms Kepler.spherePackingConstant_three_eq   -- [propext, Classical.choice, Quot.sound]
#print axioms Kepler.leanEval_delta_three_eq          -- [propext, Classical.choice, Quot.sound]
```

## Flyspeck vs. `kepler-lean4` (`v2.4.0`)

| Metric | Flyspeck (2014/2017) | `kepler-lean4` | Advantage |
|---|---|---|---:|
| **Prover & TCB** | HOL Light + Isabelle + `by eval` | Single Lean 4 (`v4.37.0`), Std. Three | Single kernel |
| **Top-Level Statement** | Counting upper bound only | Flyspeck + SAIR P15 + `lean-eval` | + FCC lower bound |
| **Hand-Written LOC** | ~701.6k (`.hl` + `.thy`) | **345.6k** (`441` files; + `252.0k` tracked gen) | **2.03× smaller** |
| **Phase 2: Tame Graphs** | 19,715 (`by eval`) | **576** (`StaticPeel` + `StaticCert`) | **34.2× fewer** |
| **Phase 3: Linear Programs** | ~50,000 LPs (30–100+ h) | **7,125** leaves (`DenseCore`, `0.113 h` replay) | **>260× faster** |
| **Phase 4: Nonlinear Ineqs** | ~985 (millions of leaves) | **0.928 h** build / **0.588 h** replay | Pure-`Nat` / Bernstein |
| **Cold Build (`CPU·h`)** | ~5,000+ (Azure cluster) | **2.631** (`19m 33s` `-j6` / `17m 07s` `-j9`) | **~1,900× less CPU** |
| **Peak RAM** | Multi-GB prover images | **2.95 GiB** build (`9.07 GiB` sum) / **1.99 GiB** replay | Fits 16 GiB RAM |
| **Multi-Kernel Check** | OCaml + SML kernels | **`FastReplay`** (`15m 19s`) + **`con-ron`** (`7m 12s`) + **`con-leche`** (`11m 02s`) + **`nanoda`** (`13m 16s`) | **4 independent kernels** |

## 5-Pillar Architecture (`788` Modules in `Kepler.Spec`)

| Pillar | Scope | Tracked (`799`f / `597.6k`) | Build Wall | `FastReplay` |
|---|---|---:|---:|---:|
| **Apex** | `Statement`, `DensityBridge`, `Assembly`, `Final`, `Spec` | `5` / `1.3k` | `0.002 h` | `0.003 h` |
| **`Kepler/Geom/`** | Volumes, solid/dihedral angles, Cayley–Menger | `5` / `2.8k` | `0.003 h` | `0.003 h` |
| **`Kepler/Text/`** | Hypermaps, fans, packing, `Quad/PentHexDirect` | `132` / `123.0k` | `0.273 h` | `0.153 h` |
| **`Kepler/Graphs/`** | `StaticPeel` Jordan peeling + `StaticCert` Iso-DAG | `182` / `157.6k` | `0.477 h` | `0.397 h` |
| **`Kepler/LP/`** | `DenseCore` Farkas dual + `GeoCore` + `Model` | `88` / `63.0k` | `0.175 h` | `0.113 h` |
| **`Kepler/Nli/`** | `Analytic56/Lp/Ext`, `Fermat5D`, `BernPoly`, Masters | `387` / `249.9k` | `0.928 h` | `0.588 h` |

All `358` generated certificate `.lean` files (`252.0k` LOC / `56.94 MB`) are tracked directly in git, so **ordinary verifiers need no C/C++17, GLPK, or codegen**. All external emitters stay strictly outside the TCB.

## Verify From a Clean Clone

Requires only [elan](https://github.com/leanprover/elan) (selects `leanprover/lean4:v4.37.0`); optional scripts use Python `≥ 3.12`. Do **not** run `lake build Kepler` (wildcard glob).

```sh
# Build full proof (`defaultTargets = ["KeplerSpec"]`) and check axioms (~19m 33s -j6 / ~17m 07s -j9)
(cd lean && lake exe cache get && LEAN_NUM_THREADS=6 lake build && lake env lean scripts/AxiomAudit.lean)

# Optional static trust & closure guards (0 Lean)
python3 scripts/check_acceptance_targets.py && python3 scripts/check_antipatterns.py && python3 scripts/check_codegen.py

# Independent bare-kernel replay across all 788 modules (~15m 19s, ~2 GiB peak RSS)
python3 scripts/run_leanchecker.py --root Kepler.Spec --fast-replay --max-workers 5 --max-ram-gb 24 --state-file /tmp/lc_final.json

# External NDJSON kernels (con-leche 11m 02s, con-ron 7m 12s, nanoda_bin 13m 16s; Std. Three only)
(cd lean && lake env leanexport Kepler.Spec -- Kepler.Spec.the_kepler_conjecture_e2e Kepler.Spec.the_kepler_conjecture Kepler.Spec.spherePackingConstant_three_eq Kepler.Spec.leanEval_delta_three_eq > /tmp/spec.ndjson)
con-leche --verified --jobs=6 /tmp/spec.ndjson && con-ron --verified --jobs=6 /tmp/spec.ndjson
# nanoda_bin: set permitted_axioms=["propext","Classical.choice","Quot.sound"], unpermitted_axiom_hard_error=true
```

Maintainers editing generators can verify bit-exact regeneration from the `34.90 MiB` seeds under `codegen/` with `python3 scripts/materialize_certs.py --all --verify` (requires C/C++17 + GLPK; `--verify-only` checks SHA-256 in `< 0.2s`).

## Docs & References

- **Docs**: [`docs/AUDIT.md`](docs/AUDIT.md) · [`docs/architecture.md`](docs/architecture.md) · [`docs/statement-fidelity.md`](docs/statement-fidelity.md) · [`docs/tools.md`](docs/tools.md) · [`AGENTS.md`](AGENTS.md) · [`LICENSE`](LICENSE)
- **Archive**: [`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4) (read-only development history)
- **References**: T. Hales, *Dense Sphere Packings* (2012); T. Hales et al., *A Formal Proof of the Kepler Conjecture* (2017); `mathlib4`
