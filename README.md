# The Kepler Conjecture in Lean 4

[中文版 README](README.zh.md) · **Technical Paper**: [`paper/kepler_lean4.pdf`](paper/kepler_lean4.pdf) · **Development history archive**: [`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4) (archived)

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

| Metric | Flyspeck (2014) | Lean 4 Proof (`v2.1.0`) |
|---|---|---|
| **Proof Assistant** | `HOL Light + Isabelle/HOL` | `Single Lean 4 + Mathlib` |
| **Axioms / TCB** | `Cross-prover import + by eval` | `Standard Three only` |
| **Independent Check** | `OCaml + Isabelle SML` | `1,656/1,656 leanchecker (48m)` |
| **Hand-Written LOC** | `~701.6k (.hl + .thy)` | `382.9k tracked (v2.0: 499.8k)` |
| **Cold Build (`CPU·h`)** | `~5,000+ (Azure)` | `5.40 (45m 42s, 3.7×)` |
| **Peak RAM / `.olean`** | `Multi-GB images` | `3.36 GiB / 321 MiB public` |
| **Tame Graphs (Phase 2)** | `19,715 graphs` | `3,129 S7 graphs (StaticPeel)` |
| **Linear Programs (Phase 3)** | `~50,000 LPs (30–100+ h)` | `11,347 leaves (DenseCore, Tier-3)` |
| **Nonlinear Ineqs (Phase 4)** | `~985 ineqs, millions of leaves` | `Multi-engine certs (2.81 h)` |
| **Top-Level Scope** | `Flyspeck counting bound` | `3-in-1 (Flyspeck + SAIR + lean-eval)` |

---

## 5-Pillar Architecture (`v2.1.0` / `ee4c5bd`, `1,656` Modules in `Kepler.Spec`)

| Pillar | Scope | Tracked (`708` / `382.9k`) | Cold CPU (`fa663d4`) |
|---|---|---:|---:|
| **Apex & Bridges** | `Statement`, `DensityBridge`, `Assembly`, `Final`, `Spec` | `5` / `1.3k` | `0.003 h` |
| **1. `Kepler/Geom/`** | Volumes, solid/dihedral angles, Cayley–Menger | `10` / `4.1k` | `0.009 h` |
| **2. `Kepler/Text/`** | Hypermaps, fans, trig, packing, `Quad/PentHexDirect` | `211` / `109.4k` | `0.986 h` |
| **3. `Kepler/Graphs/`** | `StaticPeel` Jordan-peeling + `StaticCert` Iso-DAG | `95` / `63.6k` | `0.914 h` |
| **4. `Kepler/LP/`** | `DenseCore` Farkas dual + `GeoCore` + `Tables` + `Model` | `126` / `59.4k` | `0.649 h` |
| **5. `Kepler/Nli/`** | `FlatCoreV2`, `FermatPoly`, `BernPoly`, `FlatJet56`, Masters | `261` / `145.1k` | `2.810 h` |

All `1,022` `.gitignore`d certificate shards are regenerated deterministically from `42.7 MiB` of in-git `codegen/` seeds (`1,022 / 1,022` SHA-256 verified).

---

## Repository Layout

```text
kepler-lean4/
├── README.md / README.zh.md
├── LICENSE / CITATION.cff           # MIT License & citation metadata
├── AGENTS.md                        # Hard build, hygiene & verification rules
├── DECISIONS.md                     # Architectural decision log (ADRs)
├── paper/kepler_lean4.pdf           # arXiv-style technical paper & LaTeX source
├── codegen/                         # Certificate emitters + seeds + SHA-256 manifests
├── scripts/
│   ├── materialize_certs.py         # Regenerate & SHA-256-verify all 24 active shard families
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
│   └── scripts/AxiomAudit.lean      # Standard-Three `#print axioms` audit script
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

Requirements: [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.37.0`) and Python `≥ 3.12`.

> `defaultTargets = ["KeplerSpec"]` builds the full proof. On machines with `≤ 36 GB` RAM, pass `LEAN_NUM_THREADS=6`; do NOT invoke `lake build Kepler` (wildcard glob).

```sh
# 1. Materialize all 24 active certificate families from in-git seeds (< 2 min)
python3 scripts/materialize_certs.py --all --verify

# 2. Run all static governance & trust-hygiene gates (0 Lean)
python3 scripts/check_codegen.py
python3 scripts/check_acceptance_targets.py
python3 scripts/check_antipatterns.py

# 3. Standard Lake build (`KeplerSpec`, covering Kepler.Final) + Standard-Three `#print axioms`
(cd lean && lake exe cache get && LEAN_NUM_THREADS=6 lake build && lake env lean scripts/AxiomAudit.lean)
# (Optional RAM-bounded verifier with per-module TSV telemetry:)
# python3 scripts/verify.py --max-jobs 5 --max-ram-gb 24 --check-axioms

# 4. Independent bare C++ kernel replay across all Kepler.Spec modules
python3 scripts/run_leanchecker.py --root Kepler.Spec --max-workers 6 --max-ram-gb 22 --resume --state-file /tmp/lc_final.json
```

See [`docs/AUDIT.md`](docs/AUDIT.md) for the full attested `v2.1.0` cold build (`45m 42s`, `1,656 / 1,656` `leanchecker`) and `v2.0.0` audit (`2,848 / 2,848`, `SafeVerify`), [`docs/priority-queue.md`](docs/priority-queue.md) for live roadmap tracking, [`paper/kepler_lean4.pdf`](paper/kepler_lean4.pdf) for the technical paper, and [`AGENTS.md`](AGENTS.md) §4–5 for the slot/memory compilation protocol.

---

## References

- T. Hales, *Dense Sphere Packings: A Blueprint for Formal Proofs*, Cambridge University Press, 2012
- T. Hales et al., *A Formal Proof of the Kepler Conjecture*, Forum of Mathematics, Pi, 2017
- Original Flyspeck (`flyspeck/flyspeck`, `flyspeck/kepler98`), Isabelle AFP `Flyspeck-Tame`, and `mathlib4`
