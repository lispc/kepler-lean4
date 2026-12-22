/-
Kepler.Nli.Engines.FlatJet56.Core — Compatibility Shim for Tracked Generated Shards.

Re-exports `Kepler.Nli.Engines.LpCompact.FlatCore` and provides `fj56ForallMem_{nil,cons}`
so tracked generated shards (`L2Lp_4652_2/Certs`, `L2Lp_5429/Certs`,
`RM2_Wing_H_HH_B0_Tree`, `RM2_Wing_H_LH_B0_Tree`) compile with zero diff.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCore

@[expose] public section

namespace Kepler.Nli.Engines.FlatJet56

set_option autoImplicit false

theorem fj56ForallMem_nil {α : Type} {P : α → Prop} : ∀ b ∈ ([] : List α), P b :=
  fun _ h => nomatch h

theorem fj56ForallMem_cons {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ b ∈ l, P b) : ∀ b ∈ a :: l, P b :=
  fun _ h => by cases h with | head => exact ha | tail _ h' => exact hl _ h'

end Kepler.Nli.Engines.FlatJet56
