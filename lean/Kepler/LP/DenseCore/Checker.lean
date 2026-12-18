-- Wave 3A LP DenseCore public facade (signatures identical to the pre-split Checker)
-- NOTE: Public facade preserving 100% of Kepler.Text.LP.DenseCore.Core signatures while routing buildDenseCache + checkDenseLeaf through kernel twins
module

public import Kepler.LP.DenseCore.CheckerSpec
public import Kepler.LP.DenseCore.CheckerKernel

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.unusedVariables false

namespace Kepler.Text.LP.DenseCore.Core

@[inline] noncomputable def buildDenseCache (fs : DenseFaceState) : Option DenseGraphCache :=
  buildDenseCacheK fs

@[inline] noncomputable def checkDenseLeaf (dgc : DenseGraphCache) (dps : DenseDynState)
    (infeas : Bool) (p : Nat) (rows : List Nat) : Bool :=
  checkDenseLeafK dgc dps infeas p rows

/-! ## §9 Unified 9-Split-Type `DenseTreeCert` & Shared-Cache Tree Checker -/

inductive DenseTreeCert where
  | leaf (infeas : Bool) (p : Nat) (rows : List Nat)
  | quad (v0 v1 v2 v3 : Nat) (k0 k1 k2 k3 k4 : DenseTreeCert)
  | pent (v0 v1 v2 v3 v4 : Nat)
      (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : DenseTreeCert)
  | tri (v0 v1 v2 : Nat) (k0 k1 : DenseTreeCert)
  | s218 (v : Nat) (k0 k1 : DenseTreeCert)
  | s236 (v : Nat) (k0 k1 : DenseTreeCert)
  | edge (v0 v1 v2 : Nat) (k0 k1 : DenseTreeCert)
  | addBig (v0 v1 v2 : Nat) (k0 : DenseTreeCert)
  | mid (vi vj : Nat) (k0 : DenseTreeCert)
  | high (vi : Nat) (k0 : DenseTreeCert)

def findTriFace (dgc : DenseGraphCache) (v0 v1 v2 : Nat) : Option Nat :=
  if Nat.blt v0 32 && Nat.blt v1 32 && Nat.blt v2 32 then
    let w := getRawPairWord dgc.rawPairNat v0 v1
    if Nat.beq (Nat.land w 1) 1 &&
       Nat.beq (Nat.land (Nat.shiftRight w 13) 127) 3 &&
       Nat.beq (Nat.land (Nat.shiftRight w 20) 31) v2 &&
       Nat.beq (Nat.land (Nat.shiftRight w 25) 31) v2 then
      some (Nat.land (Nat.shiftRight w 8) 31)
    else none
  else none

def findEdgeIdx (dgc : DenseGraphCache) (v0 v1 : Nat) : Option Nat :=
  if Nat.blt v0 32 && Nat.blt v1 32 then
    let v := Nat.land (Nat.shiftRight dgc.edgeIdxNat (Nat.shiftLeft (pairKey v0 v1) 3)) 255
    if Nat.beq v 0 then none else some (Nat.sub v 1)
  else none

noncomputable def checkDenseTreeAux (fs : DenseFaceState) (dgc : DenseGraphCache) (dps : DenseDynState) :
    DenseTreeCert → Bool
  | .leaf infeas p rows => checkDenseLeaf dgc dps infeas p rows
  | .quad v0 v1 v2 v3 k0 k1 k2 k3 k4 =>
      dps.isEmpty && checkQuadNode fs v0 v1 v2 v3 &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 0) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 0) d DenseDynState.empty k0) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 1) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 1) d DenseDynState.empty k1) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 2) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 2) d DenseDynState.empty k2) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 3) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 3) d DenseDynState.empty k3) &&
      (match buildDenseCache (fs.stepQuad v0 v1 v2 v3 4) with | none => false | some d => checkDenseTreeAux (fs.stepQuad v0 v1 v2 v3 4) d DenseDynState.empty k4)
  | .pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 =>
      dps.isEmpty && checkPentNode fs v0 v1 v2 v3 v4 &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 0) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 0) d DenseDynState.empty k0) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 1) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 1) d DenseDynState.empty k1) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 2) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 2) d DenseDynState.empty k2) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 3) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 3) d DenseDynState.empty k3) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 4) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 4) d DenseDynState.empty k4) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 5) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 5) d DenseDynState.empty k5) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 6) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 6) d DenseDynState.empty k6) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 7) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 7) d DenseDynState.empty k7) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 8) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 8) d DenseDynState.empty k8) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 9) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 9) d DenseDynState.empty k9) &&
      (match buildDenseCache (fs.stepPent v0 v1 v2 v3 v4 10) with | none => false | some d => checkDenseTreeAux (fs.stepPent v0 v1 v2 v3 v4 10) d DenseDynState.empty k10)
  | .tri v0 v1 v2 k0 k1 =>
      match findTriFace dgc v0 v1 v2, findEdgeIdx dgc v0 v1, findEdgeIdx dgc v1 v2, findEdgeIdx dgc v2 v0 with
      | some fi, some e01, some e12, some e20 =>
          checkDenseTreeAux fs dgc (dps.addTriBig fi) k0 &&
          checkDenseTreeAux fs dgc (dps.addTriSmall fi e01 e12 e20) k1
      | _, _, _, _ => false
  | .s218 v k0 k1 =>
      Nat.blt v 32 &&
      checkDenseTreeAux fs dgc (dps.addYnGe218 v) k0 &&
      checkDenseTreeAux fs dgc (dps.addYnLe218 v) k1
  | .s236 v k0 k1 =>
      Nat.blt v 32 &&
      checkDenseTreeAux fs dgc (dps.addYnLe236 v) k0 &&
      checkDenseTreeAux fs dgc (dps.addYnGe236 v) k1
  | .edge v0 v1 _v2 k0 k1 =>
      match findEdgeIdx dgc v0 v1 with
      | none => false
      | some e01 =>
          checkDenseTreeAux fs dgc (dps.addYeGe225 e01) k0 &&
          checkDenseTreeAux fs dgc (dps.addYeLe225 e01) k1
  | .addBig v0 v1 v2 k0 =>
      match findTriFace dgc v0 v1 v2, findEdgeIdx dgc v0 v1 with
      | some fi, some e01 =>
          bitTest dps.yeGe225 e01 &&
          checkDenseTreeAux fs dgc (dps.addTriBig fi) k0
      | _, _ => false
  | .mid vi vj k0 =>
      Nat.beq dgc.nE 13 && !Nat.beq vi vj &&
      bitTest dgc.elemMask vi && bitTest dgc.elemMask vj &&
      bitTest dps.ynGe218 vi && bitTest dps.ynGe218 vj &&
      checkDenseTreeAux fs dgc (dps.addMid dgc.elemMask vi vj) k0
  | .high vi k0 =>
      Nat.beq dgc.nE 13 && bitTest dgc.elemMask vi &&
      bitTest dps.ynGe236 vi &&
      checkDenseTreeAux fs dgc (dps.addHigh dgc.elemMask vi) k0

noncomputable def checkDenseFace (fs : DenseFaceState) (cert : DenseTreeCert) : Bool :=
  match buildDenseCache fs with
  | none => false
  | some d => checkDenseTreeAux fs d DenseDynState.empty cert

noncomputable def checkDenseTree (rootFaces : List (List Nat)) (cert : DenseTreeCert) : Bool :=
  checkDenseFace (DenseFaceState.root rootFaces) cert

/-- Fast batch checker for single-terminal M3 graphs (0 splits, 0 tree wrapping overhead). -/
noncomputable def checkDenseM3Leaf (rootFaces : List (List Nat)) (p : Nat) (rows : List Nat) : Bool :=
  checkDenseTree rootFaces (.leaf false p rows)

noncomputable def checkDenseM3Batch : List (List (List Nat) × Nat × List Nat) → Bool
  | [] => true
  | (faces, p, rows) :: rest => checkDenseM3Leaf faces p rows && checkDenseM3Batch rest

theorem checkDenseM3Batch_mem :
    ∀ (xs : List (List (List Nat) × Nat × List Nat)),
      checkDenseM3Batch xs = true →
      ∀ x ∈ xs, checkDenseTree x.1 (.leaf false x.2.1 x.2.2) = true
  | [], _, _, h => by cases h
  | (faces, p, rows) :: rest, hchk, x, hx => by
      simp only [checkDenseM3Batch, Bool.and_eq_true] at hchk
      cases hx with
      | head => exact hchk.1
      | tail _ hm => exact checkDenseM3Batch_mem rest hchk.2 x hm

/-! ## §10 Term-Mode Hierarchical Assembly Combinators (for multi-leaf trees) -/

theorem checkDenseFace_of_dgc (fs : DenseFaceState) (dgc : DenseGraphCache) (cert : DenseTreeCert)
    (hgc : buildDenseCache fs = some dgc)
    (haux : checkDenseTreeAux fs dgc DenseDynState.empty cert = true) :
    checkDenseFace fs cert = true := by
  unfold checkDenseFace; rw [hgc]; exact haux

theorem checkDenseFace_quad (fs : DenseFaceState) (dgc : DenseGraphCache)
    (v0 v1 v2 v3 : Nat) (k0 k1 k2 k3 k4 : DenseTreeCert)
    (hgc : buildDenseCache fs = some dgc)
    (hn : checkQuadNode fs v0 v1 v2 v3 = true)
    (h0 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 0) k0 = true)
    (h1 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 1) k1 = true)
    (h2 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 2) k2 = true)
    (h3 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 3) k3 = true)
    (h4 : checkDenseFace (fs.stepQuad v0 v1 v2 v3 4) k4 = true) :
    checkDenseFace fs (.quad v0 v1 v2 v3 k0 k1 k2 k3 k4) = true := by
  have he : DenseDynState.empty.isEmpty = true := rfl
  unfold checkDenseFace at h0 h1 h2 h3 h4 ⊢
  rw [hgc]
  simp only [checkDenseTreeAux, he, hn, h0, h1, h2, h3, h4, Bool.and_self]

theorem checkDenseFace_pent (fs : DenseFaceState) (dgc : DenseGraphCache)
    (v0 v1 v2 v3 v4 : Nat) (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 : DenseTreeCert)
    (hgc : buildDenseCache fs = some dgc)
    (hn : checkPentNode fs v0 v1 v2 v3 v4 = true)
    (h0 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 0) k0 = true)
    (h1 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 1) k1 = true)
    (h2 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 2) k2 = true)
    (h3 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 3) k3 = true)
    (h4 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 4) k4 = true)
    (h5 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 5) k5 = true)
    (h6 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 6) k6 = true)
    (h7 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 7) k7 = true)
    (h8 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 8) k8 = true)
    (h9 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 9) k9 = true)
    (h10 : checkDenseFace (fs.stepPent v0 v1 v2 v3 v4 10) k10 = true) :
    checkDenseFace fs (.pent v0 v1 v2 v3 v4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10) = true := by
  have he : DenseDynState.empty.isEmpty = true := rfl
  unfold checkDenseFace at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  rw [hgc]
  simp only [checkDenseTreeAux, he, hn, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.and_self]

end Kepler.Text.LP.DenseCore.Core
