# Public Evaluation & Community Release Readiness

> **Updated**: Post-`v2.0.0` (`Lean + Mathlib v4.37.0`). Clean release repo [`lispc/kepler-lean4`](https://github.com/lispc/kepler-lean4) (`v2.0.0`, `~38 MiB` clone) is already published and audited in [`docs/AUDIT.md`](AUDIT.md).

---

## 1. Completed Foundation (`v2.0.0` Attested)

- **True Standard Three**: `Kepler.the_kepler_conjecture_e2e`, `Kepler.the_kepler_conjecture`, `Kepler.spherePackingConstant_three_eq`, and `Kepler.leanEval_delta_three_eq` depend strictly on `[propext, Classical.choice, Quot.sound]` (0 `sorryAx`, 0 `native_decide`, 0 custom axioms).
- **Standalone Spec & Anti-Tampering**: [`lean/Kepler/Spec.lean`](../lean/Kepler/Spec.lean), `SafeVerify --disallow-partial` (against a zero-`Kepler`-import pure-Mathlib target), and 100% (`2,848/2,848`) bare C++ `leanchecker` replay all PASSED at `v2.0.0`.
- **Clean-Clone Packaging**: `lean/lean-toolchain` (`v4.37.0`), `lean/lake-manifest.json`, `scripts/materialize_certs.py`, `scripts/verify.py`, `LICENSE`, `CITATION.cff`, and single-file RSS `≤ 3.35 GiB` (no RAM bombs).
- **Continuous Slimming (`v2.1.0` in progress)**: Post-`v2.0.0` cold build already measured at **`5.37 CPU·h`** (`1h 32m` wall on 5 slots at `fa663d405`), heading toward **`~3.0–3.5 CPU·h`** (`< 45 min` wall) and **`~1,300–1,500` modules** prior to `v2.1.0`.

---

## 2. Platform-by-Platform Submission Matrix

| Platform | Target Statement | Readiness | Remaining External Action |
|---|---|---|---|
| **1. Caltech × SAIR Mathathon (P15)** *(Round 2 deadline `2027-01-31`)* | `SpherePackingConstant 3 = ENNReal.ofReal (π / √18)` | **Ready (`v2.0.0` / `v2.1.0`)** | Validate thin adapter against SAIR's exact `MathathonProblems/P15_Kepler.lean` revision & submit repo + writeup |
| **2. `leanprover/lean-eval`** | `Δ 3 = Real.pi / Real.sqrt 18` | **Ready (`v4.37.0` + `≤ 3.35 GiB` RSS)** | Verify `lean-eval` comparator against pinned `Mathlib` version & submit |
| **3. `Sphere-Packing-Lean`** | $d = 3$ joins $d \in \{1, 2, 8, 24\}$ | **Bridge proved (`DensityBridge.lean`)** | Upstream $d=3$ bridge alignment PR (**U05**) |
| **4. `Prove2Me`** | Multi-file DAG Mission | **Compatible (all shards `< 180s`)** | Package mission manifest if submitting as a multi-node DAG |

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
