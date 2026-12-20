/-
  Stage M3.4: Pure-Kernel Zero-Mathlib Negative Controls (`Kepler.Graphs.StaticCert.NegCtl`).
  8 adversarial negative-control theorems (Pinched 2-Sphere, `tame10` n=12 Icosahedron,
  `tgt=15410` threshold boundary, `S7` vs `S0` tightening, malformed Farkas duals,
  non-isomorphic archive rejection, invalid Iso-DAG merge rejection, truncated stream rejection),
  ALL proved in pure kernel `by decide +kernel` with ZERO Mathlib and ZERO `native_decide`!
-/
import Kepler.Graphs.StaticCert.CheckerS7A
import Kepler.Graphs.StaticCert.TriCertArchTree
import Kepler.Graphs.StaticCert.QuadCertArchTree

namespace Kepler.Graphs.StaticCert

open Kepler.Graphs.StaticCert.TriArchTree
open Kepler.Graphs.StaticCert.QuadArchTree

/-- Control 1 (Pinched 2-Sphere): Two tetrahedra pinched at vertex `0` (`nv = 7`).
Must NOT match any `TriData` archive entry, and its `nv = 7 < 13` is rejected by `tame10`. -/
def pinched2SphereState : PeelState :=
  { nv := 7
    finals := [
      [0, 1, 2], [0, 2, 3], [0, 3, 1], [1, 3, 2],
      [0, 4, 5], [0, 5, 6], [0, 6, 4], [4, 6, 5]
    ]
    holes := [] }

theorem negctl_pinched_2sphere_not_arch :
    checkArchLeaf triArchTree triArchDepth pinched2SphereState 0
      [0, 1, 2, 3, 4, 5, 6] [0, 1, 2, 3, 4, 5, 6, 7] false = false := by
  decide +kernel

theorem negctl_pinched_2sphere_tame10_prune :
    checkPackedStaticDagS7A 3 triArchTree triArchDepth [] pinched2SphereState [2 + 8 * 1] = true := by
  decide +kernel

/-- Control 2 (`tame10` `n = 12` Icosahedron boundary): 12 vertices, 20 triangles, every vertex
degree 5 (`vertextype = (5, 0, 0)`). Total vertex squander < 15410, so ONLY `tame10` (`nv < 13`)
rules it out; `pruneSingleV` MUST NOT prune it, `checkArchLeaf` MUST reject it, and `tame10`
(`tag 2, sub 1`) MUST prune it! -/
def icosahedronState : PeelState :=
  { nv := 12
    finals := [
      [0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5], [0, 5, 1],
      [1, 6, 2], [2, 6, 7], [2, 7, 3], [3, 7, 8], [3, 8, 4],
      [4, 8, 9], [4, 9, 5], [5, 9, 10], [5, 10, 1], [1, 10, 6],
      [11, 7, 6], [11, 8, 7], [11, 9, 8], [11, 10, 9], [11, 6, 10]
    ]
    holes := [] }

theorem negctl_icosahedron_not_pruned_by_singleV :
    pruneSingleVS7 3 icosahedronState 0 = false := by
  decide +kernel

theorem negctl_icosahedron_not_arch :
    checkArchLeaf triArchTree triArchDepth icosahedronState 0
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] false = false := by
  decide +kernel

theorem negctl_icosahedron_pruned_by_tame10 :
    checkPackedStaticDagS7A 3 triArchTree triArchDepth [] icosahedronState [2 + 8 * 1] = true := by
  decide +kernel

/-- Control 3 (`tgt = 15410` exact threshold boundary):
7 quads = `7 * 2058 = 14406 < 15410` must NOT be pruned by `faceSqSum`, whereas
8 quads = `8 * 2058 = 16464 ≥ 15410` MUST be pruned; and a closed `(4, 0, 0)` vertex on `fsq = 14406`
(`14406 + 3466 = 17872 ≥ 15410`) MUST be pruned while a closed `(5, 0, 0)` vertex
(`14406 + 395 = 14801 < 15410`) MUST NOT be pruned! -/
def sevenQuadsPlusClosed40 : PeelState :=
  { nv := 10
    finals := [
      [0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 1],
      [5, 6, 7, 8], [5, 6, 7, 8], [5, 6, 7, 8], [5, 6, 7, 8],
      [5, 6, 7, 8], [5, 6, 7, 8], [5, 6, 7, 8]
    ]
    holes := [] }

theorem negctl_tgt_15410_faceSq_false :
    Nat.ble squanderTarget (faceSqSum sevenQuadsPlusClosed40.finals) = false := by
  decide +kernel

theorem negctl_tgt_15410_singleV_true :
    pruneSingleVS7 4 sevenQuadsPlusClosed40 0 = true := by
  decide +kernel

def sevenQuadsPlusClosed50 : PeelState :=
  { nv := 11
    finals := [
      [0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5], [0, 5, 1],
      [6, 7, 8, 9], [6, 7, 8, 9], [6, 7, 8, 9], [6, 7, 8, 9],
      [6, 7, 8, 9], [6, 7, 8, 9], [6, 7, 8, 9]
    ]
    holes := [] }

theorem negctl_tgt_15410_singleV_below_false :
    pruneSingleVS7 4 sevenQuadsPlusClosed50 0 = false := by
  decide +kernel

/-- Control 4 (`S7` vs `S0` tightening): Closed vertex of type `(t=5, q=0, r5=1, r6=0)`
has `squanderVertexS7 5 0 1 0 = 12160` (excess `12160 - 4819 = 7341` above pentagon weight `4819`).
With 1 extra pentagon (`fsq = 9638 < 15410`), `faceSqSum` does NOT prune, while `S7` `pruneSingleV`
gives `9638 - 4819 + 12160 = 16979 ≥ 15410` and PRUNES! -/
def s7Vertex501State : PeelState :=
  { nv := 12
    finals := [
      [0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5], [0, 5, 6], [0, 6, 7, 8, 1],
      [7, 8, 9, 10, 11]
    ]
    holes := [] }

theorem negctl_s7_vs_s0_faceSq_false :
    Nat.ble squanderTarget (faceSqSum s7Vertex501State.finals) = false := by
  decide +kernel

theorem negctl_s7_vs_s0_prune_true :
    pruneSingleV 5 s7Vertex501State 0 = true := by
  decide +kernel

/-- Control 5 (Malformed Farkas dual rejection):
(a) `D = 0` rejected; (b) column sum exceeding `D` (`(0, 1)` + `(1, 1)` sharing face `[0, 1, 2]`
with `D = 1`) rejected; (c) out-of-range vertex `v ≥ P.nv` rejected! -/
theorem negctl_farkas_zero_D :
    pruneFarkasS7 4 sevenQuadsPlusClosed40 0 [(0, 0, 1)] = false := by
  decide +kernel

theorem negctl_farkas_col_overflow :
    pruneFarkasS7 4 sevenQuadsPlusClosed40 1 [(0, 0, 1), (0, 1, 1)] = false := by
  decide +kernel

theorem negctl_farkas_oob_vertex :
    pruneFarkasS7 4 sevenQuadsPlusClosed40 1 [(0, 10, 1)] = false := by
  decide +kernel

/-- Control 6 (Non-isomorphic archive & non-bijective vertex map rejection):
`triArchTree[0]` (the sole surviving `Tri` S2b graph: 13 vertices, 22 faces) must NOT match
out-of-bounds index `1` (empty leaf in depth-1 `triArchTree`), and must NOT match index `0`
under a non-injective `perm`! -/
noncomputable def triArch0State : PeelState :=
  { nv := 13
    finals := (triArchTree.toListAux []).getD 0 []
    holes := [] }

theorem negctl_arch_wrong_index :
    checkArchLeaf triArchTree triArchDepth triArch0State 1
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] false = false := by
  decide +kernel

theorem negctl_arch_non_inj_perm :
    checkArchLeaf triArchTree triArchDepth triArch0State 0
      [0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] false = false := by
  decide +kernel

/-- Control 7 (Invalid Iso-DAG merge rejection):
`seedState 3` must NOT merge with `seedState 4`, nor with `seedState 3` under a non-bijective `perm`! -/
theorem negctl_peel_iso_mismatch :
    checkPeelIso (seedState 3) (seedState 4) [0, 1, 2] [0] [0] false = false := by
  decide +kernel

theorem negctl_peel_iso_non_bij :
    checkPeelIso (seedState 3) (seedState 3) [0, 0, 2] [0] [0] false = false := by
  decide +kernel

/-- Control 8 (Truncated certificate stream rejection):
An empty stream `[]` on `seedState 3` leaves `.todo (seedState 3)` unclosed and MUST return `false`! -/
theorem negctl_truncated_stream :
    checkPackedStaticDagS7A 3 triArchTree triArchDepth [] (seedState 3) [] = false := by
  decide +kernel

/-- Control 9 (`CheckerS7A` strong-prune kernel twin negative controls):
(a) Truncated stream on `seedState 4` rejected;
(b) `tag 0` / `tag 1` out-of-bounds `holeIdx` rejected;
(c) `tag 0` uncommitted split with unclosed children (even with tampered `vcl`/`veff`/`veff2` witnesses) rejected;
(d) `tag 1` committed split with unclosed children rejected;
(e) `tag 2` bogus `faceSqSum` prune on `seedState 5` (`fsq = 4819 < 15410`) rejected;
(f) `tag 2` `tame10` prune on `pinched2SphereState` accepted. -/
theorem negctl_s7a_truncated_stream :
    checkPackedStaticDagS7A 4 quadArchTree quadArchDepth [] (seedState 4) [] = false := by
  decide +kernel

theorem negctl_s7a_tag0_oob_hole :
    checkPackedStaticDagS7A 4 quadArchTree quadArchDepth [] (seedState 4) [0 + 8 * 1] = false := by
  decide +kernel

theorem negctl_s7a_tag1_oob_hole :
    checkPackedStaticDagS7A 4 quadArchTree quadArchDepth [] (seedState 4) [1 + 8 * 1] = false := by
  decide +kernel

theorem negctl_s7a_tag0_unclosed_children :
    checkPackedStaticDagS7A 4 quadArchTree quadArchDepth [] (seedState 4)
      [0 + 8 * (0 + 16 * (0 + 16 * (16 + 32 * (16 + 32 * 0))))] = false := by
  decide +kernel

theorem negctl_s7a_tag0_tampered_witness_unclosed :
    checkPackedStaticDagS7A 4 quadArchTree quadArchDepth [] (seedState 4)
      [0 + 8 * (0 + 16 * (0 + 16 * (0 + 32 * (0 + 32 * 1))))] = false := by
  decide +kernel

theorem negctl_s7a_tag1_unclosed_children :
    checkPackedStaticDagS7A 4 quadArchTree quadArchDepth [] (seedState 4)
      [1 + 8 * (0 + 16 * (0 + 16 * (16 + 32 * (16 + 32 * (0 + 32 * 0)))))] = false := by
  decide +kernel

theorem negctl_s7a_bogus_facesq_prune :
    checkPackedStaticDagS7A 5 quadArchTree quadArchDepth [] (seedState 5) [2 + 8 * 0] = false := by
  decide +kernel

theorem negctl_s7a_tame10_prune :
    checkPackedStaticDagS7A 4 quadArchTree quadArchDepth [] pinched2SphereState [2 + 8 * 1] = true := by
  decide +kernel

/-- Control 10 (`pruneAzimTauS7A` `tag = 5, D = 0` corrupted Farkas certificate rejection):
(a) `D = 0` payload rejected;
(b) empty dual stream with `D = 1, mb = 1` through the `CheckerS7A` `tag = 5, D = 0` escape rejected;
(c) invalid row `kind = 23` rejected. -/
theorem negctl_azim_zero_D :
    pruneAzimTauS7A 4 (seedState 4) 0 = false := by
  decide +kernel

theorem negctl_s7a_azim_empty_stream :
    checkPackedStaticDagS7A 4 quadArchTree quadArchDepth [] (seedState 4)
      [5 + 8 * (0 + 4294967296 * (1 + 4294967296 * 1))] = false := by
  decide +kernel

theorem negctl_azim_invalid_kind :
    pruneAzimTauS7A 4 (seedState 4)
      (1 + 4294967296 * (1 + 64 * (23 + 32 * (0 + 256 * 1)))) = false := by
  decide +kernel

end Kepler.Graphs.StaticCert
