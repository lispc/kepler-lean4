/-
  Pure-Kernel Zero-Mathlib Extended `StaticPeel` S7A Iso-DAG Certificate Checker (`maxFace ≤ 6`)
  (`Kepler.Graphs.StaticCert.CheckerS7A`).
  Re-exports `CheckerS7`, `CheckerS7ASpec`, and `CheckerS7AKernel`, and binds
  `checkPackedStaticDagS7A` to the kernel-specialized engine `checkPackedStaticDagS7AK`
  (proved sound against `checkPackedStaticDagS7ASpec` in `SoundS7AKernel.lean`).
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticCert.CheckerS7
public import Kepler.Graphs.StaticCert.CheckerS7ASpec
public import Kepler.Graphs.StaticCert.CheckerS7AKernel

@[expose] public section

namespace Kepler.Graphs.StaticCert

noncomputable def checkPackedStaticDagS7A (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (seedEntries : List (Nat × PeelState)) (root : PeelState) (ps : List Nat) : Bool :=
  checkPackedStaticDagS7AK maxFace arch archDepth seedEntries root ps

end Kepler.Graphs.StaticCert
