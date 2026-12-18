/-
  Stage M3.4: Pure-Kernel Zero-Mathlib `StaticPeel` Iso-DAG Certificate Checker
  (`Kepler.Graphs.StaticCert.Checker`).
  Re-exports `CheckerSpec` (all data structures, spec functions, and utilities) and
  binds `checkPackedStaticDag` to the kernel-specialized engine `checkPackedStaticDagK`
  (proved sound against `checkPackedStaticDagSpec` in `SoundKernel.lean`).
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticCert.CheckerSpec
public import Kepler.Graphs.StaticCert.CheckerKernel

@[expose] public section

namespace Kepler.Graphs.StaticCert

noncomputable def checkPackedStaticDag (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (seedEntries : List (Nat × PeelState)) (root : PeelState) (ps : List Nat) : Bool :=
  checkPackedStaticDagK maxFace arch archDepth seedEntries root ps

end Kepler.Graphs.StaticCert
