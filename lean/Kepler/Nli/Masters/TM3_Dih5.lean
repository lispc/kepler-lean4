/-
Kepler.Nli.Masters.TM3_Dih5 — Master TM3 (`T11-DIH5` Pure `BernPoly` `CosElim`/`tan²` Closure).

Exports all 5 verbatim `T11-DIH5` `Nli.lean` theorems (`6789182745`, `1348932091`, `4887115291`,
`5550839403`, `5557288534`) via exact integer `BernPoly` (replacing `836 MiB` of legacy `T11Pilot`
with `15` total `BernPoly` leaves via `Kepler.Nli.Tier1Diet.T11PolyClose`).

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.T11PolyClose

@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.Masters.TM3_Dih5

open Kepler.Text

theorem mainEstimate_6789182745_proved : mainEstimate_6789182745 :=
  Kepler.Nli.Tier1Diet.T11PolyClose.mainEstimate_6789182745_proved

theorem mainEstimate_1348932091_proved : mainEstimate_1348932091 :=
  Kepler.Nli.Tier1Diet.T11PolyClose.mainEstimate_1348932091_proved

theorem mainEstimate_4887115291_proved : mainEstimate_4887115291 :=
  Kepler.Nli.Tier1Diet.T11PolyClose.mainEstimate_4887115291_proved

theorem mainEstimate_5550839403_proved : mainEstimate_5550839403 :=
  Kepler.Nli.Tier1Diet.T11PolyClose.mainEstimate_5550839403_proved

theorem mainEstimate_5557288534_proved : mainEstimate_5557288534 :=
  Kepler.Nli.Tier1Diet.T11PolyClose.mainEstimate_5557288534_proved

end Kepler.Nli.Masters.TM3_Dih5
