# The Kepler Conjecture in Lean 4

[中文版 README](README.zh.md) · **Development history archive**: [`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4)

An end-to-end, unconditional formal proof of the **Kepler conjecture** in **Lean 4 + Mathlib (`v4.37.0`)**, rebuilt from the ground up around **kernel-verified certificates**:

> The supremum of the density of congruent sphere packings in $\mathbb{R}^3$ is **$\pi / \sqrt{18} \approx 0.74048$**.

All exported top-level theorems in [`lean/Kepler/Final.lean`](lean/Kepler/Final.lean) and the single-page standalone audit entrypoint [`lean/Kepler/Spec.lean`](lean/Kepler/Spec.lean) depend **strictly on Lean 4's Standard Three axioms** — **zero `sorryAx`**, **zero `native_decide` (`Lean.ofReduceBool`)**, and **zero custom or cross-prover axioms**:

```lean
#print axioms Kepler.the_kepler_conjecture_e2e
-- 'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Kepler.spherePackingConstant_three_eq
-- 'Kepler.spherePackingConstant_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms Kepler.leanEval_delta_three_eq
-- 'Kepler.leanEval_delta_three_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The mathematical blueprint is Hales' *Dense Sphere Packings* (Cambridge, 2012), with the original Flyspeck repository (HOL Light / Isabelle, 2014) used strictly as a read-only reference. Every computational pillar — tame plane graph classification, linear programs, and nonlinear inequalities — is checked inside a **single Lean 4 kernel** by small, sound checkers; no external solver, generator, or second proof assistant is in the trusted computing base (TCB).

---

## Comparison: Original Flyspeck vs. This Lean 4 Proof

| Dimension | Original Flyspeck (Hales et al., 2014 / *Forum Math. Pi* 2017) | This Lean 4 Proof (`kepler-lean4`, 2026) |
|---|---|---|
| **Proof Assistant & Architecture** | Split across **two** provers: **HOL Light** (text, LP, NLI) + **Isabelle/HOL** (tame graph enumeration `Flyspeck-Tame`) | **Single unified prover (Lean 4 + Mathlib, `module` system, 5-pillar layout)** covering all 4 pillars (Text, Graphs, LP, NLI) + 3-in-1 external statement bridges |
| **Soundness / TCB** | • HOL Light OCaml kernel + Isabelle/HOL kernel<br>• **Cross-prover interface assumption** (`import_tame_classification`) importing Isabelle's result into HOL Light<br>• Isabelle archive check relies on reflection / SML code evaluation | • **Single Lean 4 kernel (`v4.37.0`)**: `[propext, Classical.choice, Quot.sound]`<br>• **Zero `sorryAx`**, **zero `native_decide`**, **zero custom or cross-prover axioms**<br>• **100% (`2,848 / 2,848`) bare C++ `leanchecker` full-DAG replay PASS (`0` FAIL)** in `2h 14m` (`13.34 CPU·h` on 6 workers; `Kepler.Final` & `Kepler.Spec` `~4.1s / 1.71 GiB`) |
| **Codebase Size (LOC)** | • **~701.6k LOC** hand-written formal code (`686.4k` LOC HOL Light `.hl` across `403` core files: `text_formalization` `620.0k` + `formal_ineqs` `43.3k` + `formal_lp` `21.2k` + `formal_graph` `1.9k`; plus `15.1k` LOC Isabelle `Flyspeck-Tame` `.thy` across `35` files)<br>• Plus `~586.7k` LOC `.ml` archive/cloud glue (`formal_graph` `404.8k`, `azure` `178.4k`) & external C++/GLPK scripts | • **499.8k LOC** tracked Lean 4 proof (`708` files: `Text` `199.9k`, `Nli` `165.4k`, `LP` `75.3k`, `Graphs` `52.2k`, `Geom` `5.6k`, `Apex` `1.3k` — **`~29%` smaller** than Flyspeck's hand-written formal codebase)<br>• **`0`** `*Auto*` / `LP/Legacy` / `*Dirty*` files, **`0`** blanket `import Mathlib`, **`0`** non-table files `> 2,000` LOC<br>• Materializes **935.4k LOC** (`2,152` gitignored zero-Mathlib shards; `2,170/2,170` manifest SHA-256 verified) from **`41.3 MiB`** in-git `codegen/` (`39.3 MiB` dedup seeds) in `< 2 min` |
| **Total Verification Speed (Cold Build)** | **~5,000+ CPU·hours** (dominated by nonlinear inequalities on Microsoft Azure) | **`13.40 CPU·hours` exact measured** on formal **`Lean + Mathlib v4.37.0`** *(excl. prebuilt Mathlib; `~2h 50m` wall on 5 slots — **>370× faster** than Flyspeck; **3.38× faster** than our initial `v4.36.0` baseline `45.24 CPU·h`)* |
| **Peak Single-File RAM & `.olean`** | Multi-GB HOL Light / Isabelle images | **Global single-file compile peak RSS `≤ 3.35 GiB`** across all `2,848` modules (`2,842/2,848 < 3.0 GiB`, down from `17.9 GiB`, cleanly runnable on 16–32 GB workstations); **`530.7 MiB`** public `.olean` (down `7.0×` from pre-`module` `3.70 GiB`) |
| **Phase 2: Tame Graph Enumeration** | Bauer–Nipkow `PlaneGraphs` executable generator in Isabelle/HOL (`19,715` tame graphs; `23,509` pre-symmetry) | Pure-kernel Route B2 **`StaticPeel`** Iso-DAG + **`TameTight S7`** tighter admissibility filter (**`19,715 → 3,129` graphs, `6.3×` fewer**; `529` zero-Mathlib shards with O(1) `minVertexWeight` tables + fused pruning in **`3.29 CPU·h`** on `v4.37.0`), 0 `native_decide`, 0 `PlaneGraphs`/`JCAJYDU` imports |
| **Phase 3: Linear Programming (`hLP`)** | ~50,000 GLPK LPs verified in HOL Light over `19,715` tame graphs (~30–100+ CPU·h) | Zero-Mathlib **`DenseCore`** limb-aligned `BigNat` exact integer Farkas dual checker + Strong Branching (`Mixed16` Track 2A): all **`3,129` `S7` graphs / `8,603` leaves** (`282` shards) verified in **`0.82 CPU·h`** (`LP` pillar total `1.06 CPU·h`, peak `≤ 1.02 GiB`, 0 `native_decide`) |
| **Phase 4: Nonlinear Inequalities (`NLI`)** | Uniform **1st-order affine Taylor intervals** (`m_taylor_interval`) with full-box Hessian bounds in HOL Light (~985 inequalities, millions of subdivision leaves, ~5,000 CPU·h) | **Multi-paradigm certificate stack** (`Nli` pillar **`7.18 CPU·h`** on `v4.37.0`), matched to mathematical structure:<br>• **`FlatCoreV2`**: sign-tagged pure-`Nat` `SI` + 3-tier sparse `SJet56` + 4-ary radix `Tree4` + half-range `atan` (`3.27×` over v1)<br>• **`FermatPoly` v2**: sparse flat-`Int` pre-shifted polynomial certifier (`26` shards, `6.24×`, peak `1.00 GiB`)<br>• **`BernPoly` + `CertTaud687Core`**: exact integer multivariate Bernstein positivity (`0.033 CPU·h`)<br>• **Parametric Master Theorems**: collapse `230` `OXLZLEZ` cases → **`4` masters**, `31` `Rest+T11` cases → `7` masters; **Direct `SJet56` `QuadDirect` / `PentHexDirect`** (`405` shards in **`1.44 CPU·h`**, replacing ~190k LOC of legacy variational code) |
| **Representative NLI Head-to-Head** | • `8293089898`: `598.3 CPU·h` / `2.79M` leaves<br>• `WKGUESB`: `383.3 CPU·h` / `636,861` leaves<br>• `OXLZLEZ` (230 cases): `1.60M` leaves<br>• `QITNPEA3725403817`: `1.17M` leaves | • `8293089898`: **`~7 min`** / `1,356` leaves (**`>5,000×` faster**)<br>• `WKGUESB`: **`< 15 s`** / `330` leaves (**`>90,000×` faster**)<br>• `OXLZLEZ`: **4 parametric masters** (all `M2D_*` & `Wing_*` on `FlatCoreV2`)<br>• `QITNPEA3725403817` + `FWGKMBZ`: **`2` `BernPoly` leaves** |
| **Top-Level Statement Coverage** | Flyspeck counting inequality (`the_kepler_conjecture`) | **3-in-1** ([`lean/Kepler/Spec.lean`](lean/Kepler/Spec.lean)): Flyspeck `the_kepler_conjecture_e2e` + **SAIR / `Sphere-Packing-Lean`** (`SpherePackingConstant 3 = ENNReal.ofReal (π / √18)`, with unconditional FCC lower bound) + **`lean-eval`** (`Δ 3 = π / √18`) |

---

## Proof Architecture & 5-Pillar Status

| Pillar | Scope | Verified Implementation (`main`, `2,848` modules) |
|---|---|---|
| **Apex & Bridges** | Core statement & external benchmarks | [`Kepler/Statement.lean`](lean/Kepler/Statement.lean) (Flyspeck-aligned, audited in [`docs/statement-fidelity.md`](docs/statement-fidelity.md)), [`Kepler/DensityBridge.lean`](lean/Kepler/DensityBridge.lean) (SAIR + `lean-eval` + unconditional FCC lower bound), [`Kepler/Assembly.lean`](lean/Kepler/Assembly.lean), [`Kepler/Final.lean`](lean/Kepler/Final.lean), and single-page [`Kepler/Spec.lean`](lean/Kepler/Spec.lean) (`rfl`-checked) |
| **1. `Kepler/Geom/`** | 3D Euclidean & spherical geometry | `10` modules (`5.6k` LOC): volumes, solid angles, dihedral angles, lunes, wedges, Cayley–Menger simplices |
| **2. `Kepler/Text/`** | Hypermaps, fans, trig, packing, local optimality | `211` tracked modules (`199.9k` LOC): clean thematic chapters (`Hypermap/`, `Fan/GaussBonnet/`, `Trig/`, `Packing/`, `Local/{LocalFan,TameLp,QuadDirect,PentHexDirect}/`), `0` `*Auto*`/`*Part*` files, `0` files `> 2,000` LOC |
| **3. `Kepler/Graphs/`** | Tame plane graph classification | Pure-kernel Route B2 `StaticPeel` Jordan-peeling + `StaticCert` Iso-DAG (`529` shards, `3.29 CPU·h` on `v4.37.0`) + zero-Mathlib `GoodList` (`19` shards, `0.049 CPU·h`), 0 `native_decide` |
| **4. `Kepler/LP/`** | Linear programming contradiction | Zero-Mathlib `DenseCore` exact integer Farkas dual checker (`282` shards, `0.82 CPU·h` on `v4.37.0`, `≤ 1.02 GiB`) + clean `Model/`, `Tables/`, `Farkas/`, `GeoCore/`, `StaticBridge/` (`0` `LP/Legacy/`) |
| **5. `Kepler/Nli/`** | Nonlinear inequalities | Unified zero-Mathlib engines (`FlatCoreV2`, `FermatPoly` v2, `BernPoly`, `FlatJet56`, `Has140`), Parametric Masters, and certificate shards (`7.18 CPU·h` total on `v4.37.0`; `0` legacy `2^-96` stragglers, `0` `Taylor*` engines) |

---

## Repository Layout

```text
kepler-lean4/
├── README.md / README.zh.md
├── LICENSE / CITATION.cff           # MIT License & citation metadata
├── AGENTS.md                        # Contributor & verification rules
├── codegen/                         # Certificate emitters + 39.3 MiB dedup seeds + SHA-256 manifests
├── scripts/
│   ├── materialize_certs.py         # Regenerate & SHA-256-verify all 24 active shard families
│   ├── verify.py                    # RAM-bounded DAG builder & axiom audit
│   ├── run_leanchecker.py           # 3-tier bin-packed RAM-guarded bare C++ `leanchecker` replay
│   ├── check_acceptance_targets.py  # Static acceptance closure check (2,847 Final / 2,848 Spec)
│   ├── check_antipatterns.py        # Trust-hygiene static gate (0 sorry/axiom/native_decide)
│   └── check_codegen.py             # Codegen registry & manifest check
├── lean/
│   ├── lean-toolchain               # Pinned formal Lean release (leanprover/lean4:v4.37.0)
│   ├── lakefile.toml / lake-manifest.json
│   ├── Kepler/
│   │   ├── Statement.lean           # Flyspeck counting statement
│   │   ├── DensityBridge.lean       # 3-in-1 bridge (SAIR / lean-eval / FCC lower bound)
│   │   ├── Spec.lean                # Single-page human-auditable specification
│   │   ├── Assembly.lean / Final.lean
│   │   ├── Geom/                    # 3D Euclidean & spherical geometry foundations
│   │   ├── Text/                    # Hypermap, Fan, Trig, Packing, Local (QuadDirect/PentHexDirect)
│   │   ├── Graphs/                  # StaticPeel Jordan-peeling, StaticCert Iso-DAG, GoodList
│   │   ├── LP/                      # DenseCore Farkas dual checker, Model, Tables, GeoCore, StaticBridge
│   │   └── Nli/                     # Engines (FlatCoreV2/FermatPoly/BernPoly/Has140), Masters, Certs, Banks
│   └── scripts/AxiomAudit.lean      # Standard-Three `#print axioms` audit script
└── docs/
    ├── AUDIT.md                     # Clean-clone audit dossier & reproducibility evidence
    ├── statement-fidelity.md        # Flyspeck line-by-line statement audit
    └── tools.md                     # Verification & compilation protocol reference
```

---

## Verifying & Reproducing From a Clean Clone

Requirements: [elan](https://github.com/leanprover/elan) (reads `lean/lean-toolchain` automatically) and Python 3.

> **Do NOT run raw `lake build` on workstations with ≤ 36 GB RAM.** `lake` fans out across all cores without a memory cap; `make build` / `make check` are intentionally gated. Use the RAM-bounded DAG scripts below instead.

```sh
# 1. Materialize all 24 active certificate families from 41.3 MiB in-git seeds (< 2 min)
#    and verify 2,170 / 2,170 SHA-256 digests
python3 scripts/materialize_certs.py --all --verify

# 2. Run all static governance & trust-hygiene gates (0 Lean)
python3 scripts/check_codegen.py
python3 scripts/check_acceptance_targets.py
python3 scripts/check_antipatterns.py

# 3. RAM-bounded DAG build (13.40 CPU·h on v4.37.0, peak ≤ 3.35 GiB/proc) + Standard-Three `#print axioms` audit
python3 scripts/verify.py --max-jobs 5 --max-ram-gb 24 --check-axioms

# 4. Independent bare C++ kernel replay across all 2,848 modules (2h 14m on 6 workers; 2,848/2,848 PASS)
python3 scripts/run_leanchecker.py --root Kepler.Spec --max-workers 6 --max-ram-gb 22 --resume --state-file /tmp/lc_final.json
```

See [`docs/AUDIT.md`](docs/AUDIT.md) for the clean-clone verification dossier and [`AGENTS.md`](AGENTS.md) §4–5 for the slot/memory compilation protocol.

---

## Toolchain & Verification Status (`Lean + Mathlib v4.37.0`)

- **Verified `main` (`Lean v4.37.0` + `mathlib4 v4.37.0` + `module` system + 5-pillar layout)**:
  - **100% Cold-Build Verified**: All **`2,848 / 2,848`** modules (`Kepler.Final` `2,847` + `Kepler.Spec`) compiled cleanly from scratch on formal `v4.37.0` in **`13.40 CPU·h`** (`~2h 50m` wall on 5 slots), with global single-file compile peak RSS **`≤ 3.35 GiB`** (`2,842 / 2,848 < 3.0 GiB`, down from `17.9 GiB`) and **`530.7 MiB`** public `.olean` (`2.65 GiB` `.olean.private`).
  - **100% Independent Kernel & Anti-Tampering Verified**: Bare C++ **`leanchecker` (`v4.37.0`)** passed **`2,848 / 2,848` (`100%`, `0` FAIL)** in **`2h 13m 53s`** (`13.34 CPU·h` across 6 workers; `Kepler.Final` & `Kepler.Spec` each `~4.1s / 1.71 GiB`; `leanchecker-paranoid Kepler.Spec` PASS); **`SafeVerify`** (`--disallow-partial`) **PASSED** against both a 4-theorem target and a **zero-`Kepler`-import pure-Mathlib target**; Rust **`nanoda_bin 0.4.31` + `leanexport 3.1.0`** (`v4.37.0`) pipeline verified (`Kepler.Statement`, `19,863` decls, `0` errors).
  - **Zero-Trust-Leak Hygiene**: `9 / 9` exported root theorems satisfy True Standard Three (`[propext, Classical.choice, Quot.sound]`), `2,170 / 2,170` manifest SHA-256 checks pass, `6 / 6` static antipattern gates pass (`0` violations), MIT [`LICENSE`](LICENSE), [`CITATION.cff`](CITATION.cff), and automated zero-Lean static-gate CI are in place.
- **Development History Archive**:
  - This repository (`lispc/kepler-lean4`) is the clean, self-contained release containing only the verified proof, certificate emitters, and audit scripts. The full commit history, campaign logs, and engineering notes are archived at [`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4).

---

## References

- T. Hales, *Dense Sphere Packings: A Blueprint for Formal Proofs*, Cambridge University Press, 2012
- T. Hales et al., *A Formal Proof of the Kepler Conjecture*, Forum of Mathematics, Pi, 2017
- Original Flyspeck (`flyspeck/flyspeck`, `flyspeck/kepler98`), Isabelle AFP `Flyspeck-Tame`, and `mathlib4`
