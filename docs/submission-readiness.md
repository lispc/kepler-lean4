# Public Evaluation & Community Release Readiness

> **Updated**: `v2.4.0` attested release (`b3f15c8` / `a39b1d6`) + post-`v2.4` NLI convergence checkpoint (`fb3026c`, `782` `Kepler.Spec` modules, `Lean + Mathlib v4.37.0`). Clean release repo [`lispc/kepler-lean4`](https://github.com/lispc/kepler-lean4) is published and audited in [`docs/AUDIT.md`](AUDIT.md).

---

## 1. Completed Foundation (`v2.4.0` Attested + Post-`v2.4` `fb3026c`)

- **True Standard Three**: `Kepler.the_kepler_conjecture_e2e`, `Kepler.the_kepler_conjecture`, `Kepler.spherePackingConstant_three_eq`, and `Kepler.leanEval_delta_three_eq` depend strictly on `[propext, Classical.choice, Quot.sound]` (0 `sorryAx`, 0 `native_decide`, 0 custom axioms).
- **Standalone Spec & Multi-Kernel Cross-Check**: [`lean/Kepler/Spec.lean`](../lean/Kepler/Spec.lean), `788/788` `FastReplay` (`15m 19s`, peak RSS `1.99 GiB`), `con-ron --verified` (`7m 12s`), `con-leche --verified` (`11m 02s`), and `nanoda_bin 0.4.31` (`13m 16s`) all PASSED at `v2.4.0` (`b3f15c8` / `a39b1d6`); historical `leanchecker-paranoid Kepler.Spec` (`7.55s`, `v2.1.0`) and `SafeVerify --disallow-partial` (`v2.0.0`, zero-`Kepler`-import pure-Mathlib target) also PASSED.
- **Clean-Clone Packaging & Build**: `lean/lean-toolchain` (`v4.37.0`), `lean/lake-manifest.json`, `defaultTargets = ["KeplerSpec"]`, `autoImplicit = false`, all `358/358` active generated certs tracked directly in git (no C/C++17 or GLPK required), `LICENSE`, `CITATION.cff`; at `v2.4.0` (`b3f15c8`), 0-cache `LEAN_NUM_THREADS=6 lake build` finishes in **`19m 33s`** (`2.631 CPU·h`; **`17m 07s`** at `-j9`), peak single-process RSS `2.95 GiB` (`0` swaps).
- **Post-`v2.4` Convergence (`fb3026c`)**: Retired `6` more modules (`788 → 782` `Kepler.Spec`, `787 → 781` `Kepler.Final`), removed `-10,657` net LOC, eradicated the legacy signed-`Int` `FQI` LP stack, and ran a `-57.26 MB` (`-97.0%`) `noncomputable def` LCNF `.c` sweep (`verify.py` `782/782` PASS + `AxiomAudit.lean` 5/5 Std3 + `358/358` manifests OK).

---

## 2. Platform-by-Platform Submission Matrix

| Platform | Target Statement | Readiness | Remaining External Action |
|---|---|---|---|
| **1. Caltech × SAIR Mathathon (P15)** *(Round 2: `2026-12-02`–`2027-01-31` AoE)* | `SpherePackingConstant 3 = ENNReal.ofReal (π / √18)` | **Closed / Not Applicable (Round 2)** | Round 2 (`competition.sair.foundation`) is **strictly invitation-only** (Caltech onsite Round 1 participants) and registration/team/problem selection closed on `2026-12-18`. Official `SAIRcompetition/mathathon-judge` pins **`Lean v4.35.0` / `Mathlib v4.35.0`** (`problems_ai/lean/lean-toolchain`, `rules/submission-guidelines.md` §5), whereas `kepler-lean4` uses `v4.37.0`; moreover Mathathon judges an original expository/alternative-proof report + slides (Lean is optional and earns no credit by itself; prior work does not count). `Kepler.spherePackingConstant_three_eq` still matches `Mathathon.P15.kepler` / `Sphere-Packing-Lean` verbatim. |
| **2. `leanprover/lean-eval`** | `Δ 3 = Real.pi / Real.sqrt 18` | **Accepted (`2026-12-19`)** | Official result in `results/lispc.json` ([`kepler_conjecture`](https://lean-lang.org/eval/problems/kepler_conjecture/)); private repo `lispc/kepler-lean-eval` synced to `v2.4.0` (`4e64ed6e`, `2026-12-21`) |
| **3. `Sphere-Packing-Lean`** | $d = 3$ joins $d \in \{1, 2, 8, 24\}$ | **Bridge proved (`DensityBridge.lean`)** | Upstream $d=3$ bridge alignment PR (**U05**) |
| **4. `Prove2Me`** | Multi-file DAG Mission | **Toolchain pinned upstream** | Upstream currently targets `v4.33.1`/`v4.30.0` (pre-`module`); resubmit once upstream bumps to `v4.37.0+` |

---

## 3. High-Impact Community & Mathlib Spin-Offs (Post-`v2.4.0`)

1. **Refresh Full Benchmarks on `fb3026c`**: Run 0-cache `lake build` (measuring the `-57.26 MB` LCNF `.c` sweep), `782/782` `FastReplay`, `SafeVerify`, and `leanchecker-paranoid` before the next tagged release (with optional `.olean` cache & Zenodo DOI).
2. **`leanblueprint` + `doc-gen4`**: Deploy clickable dependency blueprint site using `docs/text-hol-index.tsv` (preserved in [`lispc/kepler-conjecture-lean4`](https://github.com/lispc/kepler-conjecture-lean4)).
3. **Mathlib 4 PRs**:
   - `AtanHalf` + Padé `[3/2]` `arctan` bounds (~200 LOC, fastest win)
   - 3D Cayley–Menger simplex volume & Girard spherical triangle area
   - Spherical discrete Gauss–Bonnet (`Kepler/Text/Fan/GaussBonnet/`)
4. **Standalone Zero-Mathlib Reservoir Libraries**: `lean-bernpoly` (Bernstein tensor positivity), `lean-farkas-lp` (`BigNat` Farkas dual checker), `lean-flatjet` (pure-`Nat` sparse 2nd-order AD).
5. **Dual-Kernel Replay**: Plug `digama0/lean4lean` into `scripts/run_leanchecker.py --checker-bin` once upstream updates to `v4.37.0`.
