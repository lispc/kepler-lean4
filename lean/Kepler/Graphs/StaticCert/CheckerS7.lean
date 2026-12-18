/-
  Pure-Kernel Zero-Mathlib `StaticPeel` S7 Iso-DAG Certificate Checker (`maxFace ≤ 6`)
  (`Kepler.Graphs.StaticCert.CheckerS7`).
  Re-exports `Checker`, `CheckerS7Spec`, and `CheckerS7Kernel`, and binds
  `checkPackedStaticDagS7` to the kernel-specialized engine `checkPackedStaticDagS7K`
  (proved sound against `checkPackedStaticDagS7Spec` in `SoundS7Kernel.lean`).
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticCert.Checker
public import Kepler.Graphs.StaticCert.CheckerS7Spec
public import Kepler.Graphs.StaticCert.CheckerS7Kernel

@[expose] public section

namespace Kepler.Graphs.StaticCert

noncomputable def checkPackedStaticDagS7 (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (seedEntries : List (Nat × PeelState)) (root : PeelState) (ps : List Nat) : Bool :=
  checkPackedStaticDagS7K maxFace arch archDepth seedEntries root ps

end Kepler.Graphs.StaticCert
