# The Kepler Conjecture in Lean 4

[中文版 README](README.zh.md) · **Official `lean-eval`**: [Accepted (`kepler_conjecture`)](https://lean-lang.org/eval/problems/kepler_conjecture/) · **Technical Paper**: [`paper/kepler_lean4.pdf`](paper/kepler_lean4.pdf) · **Development history archive**: [`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4) (archived)

An end-to-end, unconditional formal proof of the **Kepler conjecture** in **Lean 4 + Mathlib** (`v4.37.0`), rebuilt around **kernel-verified certificates**:

> The supremum of the density of congruent sphere packings in $\mathbb{R}^3$ is **$\pi / \sqrt{18} \approx 0.74048$**.

All exported top-level theorems in [`lean/Kepler/Final.lean`](lean/Kepler/Final.lean) and the single-page standalone audit entrypoint [`lean/Kepler/Spec.lean`](lean/Kepler/Spec.lean) depend **strictly on Lean 4's Standard Three axioms** (`[propext, Classical.choice, Quot.sound]`) — **zero `sorryAx`**, **zero `native_decide`**, and **zero custom or cross-prover axioms**:

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
-- 'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Kepler.spherePackingConstant_three_eq
-- 'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Kepler.leanEval_delta_three_eq
-- 'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The mathematical blueprint is Hales' *Dense Sphere Packings* (Cambridge, 2012), using original Flyspeck strictly as a read-only reference. All generators and solvers remain outside the trusted computing base (TCB).

---

## Original Flyspeck vs. This Lean 4 Proof

| Metric | Flyspeck (2014) | Lean 4 Proof (`v2.2.0`) |
|---|---|---|
| **Proof Assistant** | HOL Light + Isabelle/HOL | Lean 4 + Mathlib |
| **Axioms / TCB** | Cross-prover + `by eval` | Standard Three only |
| **Independent Check** | OCaml + SML kernels | `FastReplay` (`22m 34s` / `1.86 h`) |
| **Hand-Written LOC** | ~701.6k | 416.0k (`575` files) |
| **Cold Build (`CPU·h`)** | ~5,000+ | 3.51 (`26m 59s` wall) |
| **Peak RAM** | Multi-GB | 3.88 GiB |
| **Tame Graphs (Phase 2)** | 19,715 | 3,129 |
| **Linear Programs (Phase 3)** | ~50,000 LPs | 11,347 leaves |
| **Nonlinear Ineqs (Phase 4)** | ~985 (millions of leaves) | 1.16 h build / 0.83 h replay |
| **Top-Level Statement** | Flyspeck bound | Flyspeck + SAIR + [`lean-eval` (Accepted)](https://lean-lang.org/eval/problems/kepler_conjecture/) |

---

## 5-Pillar Architecture (`v2.2.0` / `0248033`, `1,303` Modules in `Kepler.Spec`)

| Pillar | Scope | Tracked (`575` / `416.0k`) | Lake Mod-Wall | `FastReplay` |
|---|---|---:|---:|---:|
| **Apex & Bridges** | `Statement`, `DensityBridge`, `Assembly`, `Final`, `Spec` | `5` / `1.3k` | `0.002 h` | `0.003 h` |
| **1. `Kepler/Geom/`** | Volumes, solid/dihedral angles, Cayley–Menger | `5` / `2.8k` | `0.002 h` | `0.002 h` |
| **2. `Kepler/Text/`** | Hypermaps, fans, trig, packing, `Quad/PentHexDirect` | `113` / `109.5k` | `0.462 h` | `0.353 h` |
| **3. `Kepler/Graphs/`** | `StaticPeel` Jordan-peeling + `StaticCert` Iso-DAG | `86` / `67.8k` | `0.549 h` | `0.376 h` |
| **4. `Kepler/LP/`** | `DenseCore` Farkas dual + `GeoCore` + `Tables` + `Model` | `88` / `57.6k` | `0.385 h` | `0.299 h` |
| **5. `Kepler/Nli/`** | `Analytic56/Lp/Tetra/Ext`, `Fermat5D`, `BernPoly`, Masters | `278` / `177.0k` | `1.164 h` | `0.831 h` |

Per the 2026-12-20 decision, all active generated certificate `.lean` files (~600k total Lean LOC across handwritten + generated) are tracked directly in git so ordinary verifiers need no code generation step; `codegen/` seeds and `manifest*.sha256` files are retained as developer/maintainer regeneration & SHA-256 audit tools (at `v2.2.0` / `0248033`, `807 / 807` active manifest entries reproduced bit-for-bit from `43.0 MiB` of seeds).

---

## Repository Layout

```text
kepler-lean4/
├── README.md / README.zh.md
├── LICENSE / CITATION.cff           # MIT License & citation metadata
├── AGENTS.md                        # Hard build, hygiene & verification rules
├── DECISIONS.md                     # Architectural decision log (ADRs)
├── paper/kepler_lean4.pdf           # arXiv-style technical paper & LaTeX source
├── codegen/                         # Developer certificate emitters + seeds + SHA-256 manifests
├── scripts/
│   ├── materialize_certs.py         # Developer tool: regenerate & SHA-256-verify active cert families
│   ├── verify.py                    # RAM-bounded DAG build & Standard-Three axiom audit
│   ├── run_leanchecker.py           # RAM-guarded bare C++ `leanchecker` replay
│   ├── check_acceptance_targets.py  # Static closure & entry-point guard
│   ├── check_antipatterns.py        # Trust-hygiene static guard (0 sorry/axiom/native_decide)
│   └── check_codegen.py             # Codegen registry & manifest check
├── lean/
│   ├── lean-toolchain               # Pinned Lean release (leanprover/lean4:v4.37.0)
│   ├── lakefile.toml / lake-manifest.json
│   ├── Kepler/{Statement,DensityBridge,Spec,Assembly,Final}.lean
│   ├── Kepler/{Geom,Text,Graphs,LP,Nli}/
│   └── scripts/{AxiomAudit,FastReplay}.lean # Standard-Three audit & zero-`unsafe` bare-kernel replay
└── docs/
    ├── AUDIT.md                     # Reproducibility & attested audit dossier
    ├── priority-queue.md            # Live engineering ledger & v2.1 roadmap
    ├── architecture.md              # 5-pillar certificate architecture & TCB
    ├── statement-fidelity.md        # Flyspeck & 3-in-1 statement audit
    ├── submission-readiness.md        # External platform & Mathlib/OSS roadmap
    └── tools.md                     # Build, check & replay manual
```

---

## Verifying & Reproducing From a Clean Clone

Requirements: [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.37.0`) and Python `≥ 3.12` (optional, for static gates / `verify.py` / `run_leanchecker.py`). **No C/C++17, GLPK, or `codegen/` step is required for ordinary verification** — active generated certificate `.lean` files are tracked directly in git (2026-12-20 decision; finalized in-git commit lands with the `v2.3` wave completion).

> `defaultTargets = ["KeplerSpec"]` builds the full proof. On machines with `≤ 36 GB` RAM, pass `LEAN_NUM_THREADS=6`; do NOT invoke `lake build Kepler` (wildcard glob).

```sh
# 1. Standard Lake build (`KeplerSpec`, covering Kepler.Final) + Standard-Three `#print axioms`
(cd lean && lake exe cache get && LEAN_NUM_THREADS=6 lake build && lake env lean scripts/AxiomAudit.lean)
# (Optional RAM-bounded verifier with per-module TSV telemetry:)
# python3 scripts/verify.py --max-jobs 5 --max-ram-gb 24 --check-axioms

# 2. Optional static governance & trust-hygiene gates (0 Lean)
python3 scripts/check_acceptance_targets.py
python3 scripts/check_antipatterns.py
python3 scripts/check_codegen.py

# 3. Independent bare C++ kernel replay across all Kepler.Spec modules (`FastReplay`, ~22m 34s)
python3 scripts/run_leanchecker.py --root Kepler.Spec --fast-replay --max-workers 5 --max-ram-gb 24 --resume --state-file /tmp/lc_final.json
```

### Developer / Maintainer: Regenerating Certificates (`codegen/`)

Only maintainers modifying certificate emitters or seeds need a C/C++17 compiler and GLPK:

```sh
# Fast hash audit of checked-in generated files (< 0.2s, no GLPK needed)
python3 scripts/materialize_certs.py --all --verify-only

# Full offline regeneration & bit-for-bit SHA-256 verification (requires C/C++17 + GLPK)
python3 scripts/materialize_certs.py --all --verify
```

See [`docs/AUDIT.md`](docs/AUDIT.md) for the latest `v2.2.0` release (`0248033`: `3.510 CPU·h`, `26m 59s` cold build, `1,303 / 1,303` `FastReplay` in `22m 34s` / `1.864 CPU·h`, plus official [`lean-eval`](https://lean-lang.org/eval/problems/kepler_conjecture/) acceptance on `2026-12-19` in `5h 19m` on the standard 6h runner), historical `v2.1.0` (`45m 42s`, `1,656 / 1,656` `leanchecker`) and `v2.0.0` audits (`2,848 / 2,848`, `SafeVerify`), [`docs/priority-queue.md`](docs/priority-queue.md) for live roadmap tracking, [`paper/kepler_lean4.pdf`](paper/kepler_lean4.pdf) for the technical paper, and [`AGENTS.md`](AGENTS.md) §4–5 for the slot/memory compilation protocol.

---

## References

- T. Hales, *Dense Sphere Packings: A Blueprint for Formal Proofs*, Cambridge University Press, 2012
- T. Hales et al., *A Formal Proof of the Kepler Conjecture*, Forum of Mathematics, Pi, 2017
- Original Flyspeck (`flyspeck/flyspeck`, `flyspeck/kepler98`), Isabelle AFP `Flyspeck-Tame`, and `mathlib4`
