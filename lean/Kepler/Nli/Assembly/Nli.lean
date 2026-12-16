/-
  Kepler/Nli/Assembly/Nli — Stage 1 Thin Facade (Wave 3B `B7`: 5-Component NLI Assembly).

  Re-exports all 5 components of `TheNonlinearInequalities` under `namespace Kepler.Assembly`
  with 100% preserved theorem names and types:
  - `Kepler.Nli.Assembly.NliTskCell3` (Component 1a/1b/1c: Cell3 + Tsk + Grk)
  - `Kepler.Nli.Assembly.NliRest`     (Component 1d: 62 Rest inequalities)
  - `Kepler.Nli.Assembly.NliOx`       (Component 2/5: 230/230 OXLZLEZ via 4 Parametric Masters)
  - `Kepler.Nli.Assembly.NliT11`      (Component 3/5: 109 `main_nonlinear_terminal_v11`)
  - `Kepler.Nli.Assembly.NliLp`       (Component 4/5: 127 `LpIneqs`)
  - Component 5/5 `PackIneqDefA` assembled below (legacy `KcblrqcIneqDef` eliminated by Wave 3B `B7`).

  Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`, 0 `native_decide`.
-/
module

public import Kepler.Text.Packing.PA21.Tsk034Capstone

public import Kepler.Text.Packing.CountSpheres.Assembly

public import Kepler.Text.Capstone
public import Kepler.LP.StaticBridge.IdLists
public import Kepler.Nli.Certs.Tier1Diet.IntervalClose
public import Kepler.Nli.Assembly.NliTskCell3
public import Kepler.Nli.Assembly.NliRest
public import Kepler.Nli.Assembly.NliOx
public import Kepler.Nli.Assembly.NliT11
public import Kepler.Nli.Assembly.NliLp

@[expose] public section

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan

namespace Kepler.Assembly

/-- 中层骨架 1：HOL `pack_nonlinear_non_ox3q1h`（merge_ineq.hl:118-122）分量本体。 -/
theorem nliPackNonlinearNonOx3q1h : pack_nonlinear_non_ox3q1h :=
  ⟨nliCell3Bank, nliTskBank, nliGrkBank, nliPackNonlinearRest⟩

/-! #### Component 5/5 `PackIneqDefA` (5 entries; `YSSKQOY.hl:24-28`) -/

/-- 中层骨架 5：HOL `pack_ineq_def_a` 接口分量（三项组件全部在库真证，纯接线）。 -/
theorem nliPackIneqDefA : PackIneqDefA :=
  ⟨⟨nliRest6096597438b, nliRest6096597438a⟩,
    Kepler.Nli.Tier1Diet.IntervalClose.packIneqAWAZLDCD_proved,
    ⟨nliRest1965189142a, nliRest1965189142x34⟩⟩

/-- 注册表侧 `kcblrqcIneqDefIds ⊆ idsLpIneqs` 投影。 -/
theorem nliKcblrqcIneqDefIds : AllCertified kcblrqcIneqDefIds := fun id hid =>
  nliLpIneqs id (by
    have hsub : ∀ s ∈ kcblrqcIneqDefIds, s ∈ idsLpIneqs := by decide
    exact hsub id hid)

end Kepler.Assembly
