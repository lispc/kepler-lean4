/-
Kepler.Nli.RestCompact.ConcavCerts2 — RIBCYXU V4 orbits 0111, 1111 + 64 corners.

Zero-Mathlib pure-`Nat` `AA1` explicit `SplitTree` certificate shard (zero wasted internal evals).
Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.RestCompact.ConcavAA1Core

@[expose] public section

namespace Kepler.Nli.RestCompact.ConcavCerts2

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6)
open Kepler.Nli.RestCompact.ConcavAA1

set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 0

def qG1 : QR := ⟨1, 0⟩
def q0 : QR := ⟨0, 0⟩
def ribLm : Fin 6 → Bool := vec6 true true true true true true
def ribCfg : ConcavAA1Cfg := packConcavAA1Cfg qG1 ribLm q0 q0
def iyoLm : Fin 6 → Bool := vec6 false true true true true true
def iyoCfg : ConcavAA1Cfg := packConcavAA1Cfg qG1 iyoLm q0 q0

noncomputable def rib_0111_t : SplitTree := (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨52897, 24999⟩ (.node 3 ⟨58691, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 0 ⟨52897, 24999⟩ .leaf .leaf) (.node 4 ⟨202897, 99999⟩ .leaf .leaf)) (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨202897, 99999⟩ (.node 1 ⟨202897, 99999⟩ .leaf .leaf) (.node 1 ⟨202897, 99999⟩ .leaf .leaf)) .leaf)) (.node 1 ⟨108691, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf))) (.node 1 ⟨52897, 24999⟩ (.node 3 ⟨58691, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 0 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨102897, 49999⟩ (.node 4 ⟨208691, 99999⟩ .leaf .leaf) .leaf)) (.node 1 ⟨108691, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) .leaf))) (.node 4 ⟨108691, 49999⟩ (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨58691, 24999⟩ (.node 4 ⟨42897, 19999⟩ (.node 0 ⟨52897, 24999⟩ .leaf .leaf) .leaf) .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨108691, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) .leaf)) (.node 1 ⟨52897, 24999⟩ (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨58691, 24999⟩ (.node 4 ⟨220279, 99999⟩ .leaf .leaf) .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨108691, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) .leaf)))) (.node 4 ⟨52897, 24999⟩ (.node 4 ⟨102897, 49999⟩ (.node 1 ⟨58691, 24999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf) .leaf) (.node 1 ⟨58691, 24999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf) .leaf)) (.node 4 ⟨108691, 49999⟩ (.node 1 ⟨58691, 24999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf) .leaf) (.node 1 ⟨58691, 24999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf) .leaf)))) (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨58691, 24999⟩ (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨22897, 9999⟩ (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf))) (.node 4 ⟨22897, 9999⟩ (.node 1 ⟨108691, 49999⟩ .leaf .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf))) (.node 1 ⟨52897, 24999⟩ (.node 4 ⟨120279, 49999⟩ (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf)) (.node 1 ⟨102897, 49999⟩ (.node 3 ⟨58691, 24999⟩ .leaf .leaf) (.node 3 ⟨58691, 24999⟩ .leaf .leaf))) (.node 4 ⟨120279, 49999⟩ (.node 1 ⟨108691, 49999⟩ .leaf .leaf) (.node 1 ⟨108691, 49999⟩ .leaf .leaf)))) (.node 4 ⟨58691, 24999⟩ (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨22897, 9999⟩ (.node 1 ⟨22897, 9999⟩ .leaf .leaf) .leaf) .leaf) (.node 1 ⟨58691, 24999⟩ (.node 4 ⟨120279, 49999⟩ .leaf .leaf) .leaf))))
theorem rib_0111 : checkD2Slot1Tree ribCfg ribLm 1 rib_0111_t ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨27897, 12499⟩, vec6 ⟨27897, 12499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 82 leaves
noncomputable def rib_1111_0000_t : SplitTree := (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_1111_0000 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_0000_t ⟨vec6 ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨27897, 12499⟩, vec6 ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨58691, 24999⟩ ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨58691, 24999⟩⟩ = true := by decide +kernel  -- 5 leaves
noncomputable def rib_1111_0001_t : SplitTree := (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_1111_0001 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_0001_t ⟨vec6 ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨58691, 24999⟩, vec6 ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨58691, 24999⟩ ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 5 leaves
noncomputable def rib_1111_0011_t : SplitTree := (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_1111_0011 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_0011_t ⟨vec6 ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨27897, 12499⟩ ⟨58691, 24999⟩ ⟨2, 0⟩ ⟨58691, 24999⟩, vec6 ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 5 leaves
noncomputable def rib_1111_0101_t : SplitTree := (.node 4 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ (.node 1 ⟨27897, 12499⟩ .leaf .leaf) (.node 1 ⟨27897, 12499⟩ .leaf .leaf)) (.node 1 ⟨27897, 12499⟩ (.node 1 ⟨52897, 24999⟩ .leaf .leaf) .leaf))
theorem rib_1111_0101 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_0101_t ⟨vec6 ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨58691, 24999⟩ ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨58691, 24999⟩, vec6 ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 7 leaves
noncomputable def rib_1111_0110_t : SplitTree := (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_1111_0110 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_0110_t ⟨vec6 ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨58691, 24999⟩ ⟨58691, 24999⟩ ⟨2, 0⟩ ⟨27897, 12499⟩, vec6 ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨58691, 24999⟩⟩ = true := by decide +kernel  -- 5 leaves
noncomputable def rib_1111_0111_t : SplitTree := (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_1111_0111 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_0111_t ⟨vec6 ⟨27897, 12499⟩ ⟨2, 0⟩ ⟨58691, 24999⟩ ⟨58691, 24999⟩ ⟨2, 0⟩ ⟨58691, 24999⟩, vec6 ⟨58691, 24999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 5 leaves
noncomputable def rib_1111_1111_t : SplitTree := (.node 4 ⟨27897, 12499⟩ (.node 1 ⟨27897, 12499⟩ (.node 4 ⟨52897, 24999⟩ .leaf .leaf) .leaf) (.node 1 ⟨27897, 12499⟩ .leaf .leaf))
theorem rib_1111_1111 : checkD2Slot1Tree ribCfg ribLm 1 rib_1111_1111_t ⟨vec6 ⟨58691, 24999⟩ ⟨2, 0⟩ ⟨58691, 24999⟩ ⟨58691, 24999⟩ ⟨2, 0⟩ ⟨58691, 24999⟩, vec6 ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel  -- 5 leaves
theorem rib_corners_ok : checkCornersOnly qG1 ribLm q0 q0 [0, 1, 2, 3, 4, 5] ⟨vec6 ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ = true := by decide +kernel
end Kepler.Nli.RestCompact.ConcavCerts2
