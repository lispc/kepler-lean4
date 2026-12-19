/-
Kepler.Nli.LpCompact.W2.S8Fast — Zero-Mathlib Exact-`√8` Prelude Patcher for Pinned `s8` Faces.

Replaces prelude nodes `4`/`5` (`y5`/`y6`) with `mk7 6` (`√8` exact `2^-56` constant jet) and
`10`/`11` (`x5`/`x6`) with `mkc ⟨8, 0⟩` (exact `8`), eliminating 1–2 active jet dimensions on
`252_s8` (5D→4D, 4D→3D) and `s8_s8` (6D→4D, 5D→3D) shards without modifying any engine file.

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCore

@[expose] public section

namespace Kepler.Nli.LpCompact.W2

open OxI
open Kepler.Nli.Engines.OxCompact (mkc mk7)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false

def patchS8Nodes (pinY5 pinY6 : Bool) (ns : List (NNode 6)) : List (NNode 6) :=
  match ns with
  | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: n7 :: n8 :: n9 :: n10 :: n11 :: rest =>
      n0 :: n1 :: n2 :: n3 ::
      (if pinY5 then mk7 6 else n4) :: (if pinY6 then mk7 6 else n5) ::
      n6 :: n7 :: n8 :: n9 ::
      (if pinY5 then mkc ⟨8, 0⟩ else n10) :: (if pinY6 then mkc ⟨8, 0⟩ else n11) :: rest
  | _ => ns

def patchS8Adapter (pinY5 pinY6 : Bool) (mk : Nat → List QR → List (NNode 6)) :
    Nat → List QR → List (NNode 6) :=
  fun tags sqrts => patchS8Nodes pinY5 pinY6 (mk tags sqrts)

end Kepler.Nli.LpCompact.W2
