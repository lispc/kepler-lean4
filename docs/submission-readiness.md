# Public Evaluation & Community Release Readiness

> **Updated**: `v2.1.0` (`Lean + Mathlib v4.37.0`, code commit `ee4c5bd`). Clean release repo [`lispc/kepler-lean4`](https://github.com/lispc/kepler-lean4) is published and audited in [`docs/AUDIT.md`](AUDIT.md).

---

## 1. Completed Foundation (`v2.1.0` Attested)

- **True Standard Three**: `Kepler.the_kepler_conjecture_e2e`, `Kepler.the_kepler_conjecture`, `Kepler.spherePackingConstant_three_eq`, and `Kepler.leanEval_delta_three_eq` depend strictly on `[propext, Classical.choice, Quot.sound]` (0 `sorryAx`, 0 `native_decide`, 0 custom axioms).
- **Standalone Spec & Independent Replay**: [`lean/Kepler/Spec.lean`](../lean/Kepler/Spec.lean), `1,656/1,656` bare C++ `leanchecker` replay (`48m 44s` / `4.83 CPU·h`), `leanchecker-paranoid Kepler.Spec` (`7.55s`), and `SafeVerify --disallow-partial` (`v2.0.0`, against a zero-`Kepler`-import pure-Mathlib target) all PASSED.
- **Clean-Clone Packaging & Build**: `lean/lean-toolchain` (`v4.37.0`), `lean/lake-manifest.json`, `scripts/materialize_certs.py`, `defaultTargets = ["KeplerSpec"]`, `LICENSE`, `CITATION.cff`; 0-cache `LEAN_NUM_THREADS=6 lake build` finishes in **`45m 42s`** (`5.400 CPU·h`), with `321.1 MiB` public `.olean` and regular-module peak RSS `3.36 GiB` (`0` swaps).

---

## 2. Platform-by-Platform Submission Matrix

| Platform | Target Statement | Readiness | Remaining External Action |
|---|---|---|---|
| **1. Caltech × SAIR Mathathon (P15)** *(Round 2: `2026-12-02`–`2027-01-31` AoE, invitation-only)* | `SpherePackingConstant 3 = ENNReal.ofReal (π / √18)` | **Ready (`v2.1.0`)** | Validate thin adapter against SAIR's exact `MathathonProblems/P15_Kepler.lean` revision & submit repo + writeup |
| **2. `leanprover/lean-eval`** | `Δ 3 = Real.pi / Real.sqrt 18` | **Ready (`v4.37.0` + `mathlib@b19a33db`)** | Verify `autoImplicit = false` + `nanoda_bin` and submit dedicated repo `lispc/kepler-lean-eval` |
| **3. `Sphere-Packing-Lean`** | $d = 3$ joins $d \in \{1, 2, 8, 24\}$ | **Bridge proved (`DensityBridge.lean`)** | Upstream $d=3$ bridge alignment PR (**U05**) |
| **4. `Prove2Me`** | Multi-file DAG Mission | **Toolchain pinned upstream** | Upstream currently targets `v4.33.1`/`v4.30.0` (pre-`module`); resubmit once upstream bumps to `v4.37.0+` |

---

## 3. High-Impact Community & Mathlib Spin-Offs (Post-`v2.1.0`)

1. **`v2.1.0` Release Sync**: Run full 0-cache `verify.py` + `100%` `run_leanchecker.py` + `SafeVerify` on `main`, refresh [`docs/AUDIT.md`](AUDIT.md), and publish `lispc/kepler-lean4 v2.1.0` (with optional `.olean` cache & Zenodo DOI).
2. **`leanblueprint` + `doc-gen4`**: Deploy clickable dependency blueprint site using `docs/text-hol-index.tsv` (preserved in [`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4)).
3. **Mathlib 4 PRs**:
   - `AtanHalf` + Padé `[3/2]` `arctan` bounds (~200 LOC, fastest win)
   - 3D Cayley–Menger simplex volume & Girard spherical triangle area
   - Spherical discrete Gauss–Bonnet (`Kepler/Text/Fan/GaussBonnet/`)
4. **Standalone Zero-Mathlib Reservoir Libraries**: `lean-bernpoly` (Bernstein tensor positivity), `lean-farkas-lp` (`BigNat` Farkas dual checker), `lean-flatjet` (pure-`Nat` sparse 2nd-order AD).
5. **Dual-Kernel Replay**: Plug `digama0/lean4lean` into `scripts/run_leanchecker.py --checker-bin` once upstream updates to `v4.37.0`.
