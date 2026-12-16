/-
  Kepler/Nli/Assembly/NliT11 — Stage 1 Split (Component 3/6: all 109 `main_nonlinear_terminal_v11`).
  Wires Tier1Diet D2/D3 + Kepler 2.0 Masters (TM1_BoxB13, TM3_Dih5, TM4_4010_7881) + Backport3
  (`Has140.Close222`, `Backport3.Close111`) + Has140 + BernP1 + T11Direct (True Standard Three).
-/
module

public import Kepler.Text.Local.Scs.MainEstimate

public import Kepler.Text.Local.Scs.AppendixConcl

public import Kepler.Nli.Banks.Rest.Nli5691615370
public import Kepler.Nli.Banks.Rest.Nli8673686234
public import Kepler.Nli.Certs.Tier1Diet.IntervalClose
public import Kepler.Nli.Certs.Tier1Diet.T11PolyClose
public import Kepler.Nli.Certs.Tier1Diet.T11TaumClose
public import Kepler.Nli.Masters.TM1_BoxB13
public import Kepler.Nli.Masters.TM3_Dih5
public import Kepler.Nli.Masters.TM4_4010_7881
public import Kepler.Nli.Certs.T11Direct.CloseAll
public import Kepler.Nli.Certs.Slim.T11_4680581274_1x
public import Kepler.Nli.Certs.Has140.Close222
public import Kepler.Nli.Certs.Has140.Close444
public import Kepler.Nli.Certs.Has140.CloseW1
public import Kepler.Nli.Certs.Has140.CloseW2
public import Kepler.Nli.Certs.Has140.CloseW3
public import Kepler.Nli.Certs.Has140.CloseHas1
public import Kepler.Nli.Certs.Backport3.Close111
public import Kepler.Nli.Certs.Slim.T11_7823243247S3
public import Kepler.Nli.Engines.BernPoly.GroupAT11
public import Kepler.Nli.Engines.BernPoly.CayleyR468
public import Kepler.Nli.Engines.BernPoly.Taud660
public import Kepler.Nli.Engines.BernPoly.Taud969

@[expose] public section

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan

namespace Kepler.Assembly

/-! #### Component 3/6 `main_nonlinear_terminal_v11` (109 `Main_estimate` entries) -/

/-! Per-ID decomposition of Component 3/6 `nliMainNonlinearTerminalV11` (109 inequalities).
Each theorem proves the corresponding named `mainEstimate_*` statement (`LocalAuto1`),
matching the 109 branches of `get_main_nonlinear` and `IdLists.mainNonlinearTerminalV11Ids`
in exact 1-to-1 bijection (with 9 IDs also shared with `lpIneqTable`). All 109 entries
are proved unconditionally under True Standard Three. -/
/-- mainEstimate 支 1/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2125338128 : mainEstimate_2125338128 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_2125338128_proved

/-- mainEstimate 支 2/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2445657182 : mainEstimate_2445657182 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_2445657182_proved

/-- mainEstimate 支 3/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_9096461391 : mainEstimate_9096461391 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_9096461391_proved

/-- mainEstimate 支 4/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_8495326405 : mainEstimate_8495326405 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_8495326405_proved

/-- mainEstimate 支 5/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_OMKYNLT_3336871894 : mainEstimate_OMKYNLT_3336871894 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_OMKYNLT_3336871894_proved

/-- mainEstimate 支 6/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5541487347 : mainEstimate_5541487347 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_5541487347_proved

/-- mainEstimate 支 7/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_6833979866 : mainEstimate_6833979866 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_6833979866_proved

/-- mainEstimate 支 8/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4010906068 : mainEstimate_4010906068 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_4010906068_proved

/-- mainEstimate 支 9/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7881254908 : mainEstimate_7881254908 :=
  Kepler.Nli.Masters.TM4_4010_7881.mainEstimate_7881254908_proved

/-- mainEstimate 支 10/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5026777310a : mainEstimate_5026777310a :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_5026777310a_proved

/-- mainEstimate 支 11/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5405130650 : mainEstimate_5405130650 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_5405130650_proved

/-- mainEstimate 支 12/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_3603097872 : mainEstimate_3603097872 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_3603097872_proved

/-- mainEstimate 支 13/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2468307358 : mainEstimate_2468307358 :=
  Kepler.Nli.Tier1Diet.T11TaumClose.mainEstimate_2468307358_proved

/-- mainEstimate 支 14/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2171548893 : mainEstimate_2171548893 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_2171548893_proved

/-- mainEstimate 支 15/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4680581274_delta_top_issue : mainEstimate_4680581274_delta_top_issue :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_4680581274_delta_top_issue_proved

/-- mainEstimate 支 16/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4680581274_delta_issue_cayleyR : mainEstimate_4680581274_delta_issue_cayleyR :=
  Kepler.Nli.Engines.BernPoly.CayleyR468.mainEstimate_4680581274_delta_issue_cayleyR_proved

/-- mainEstimate 支 17/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4680581274_delta_issue_cayleytr : mainEstimate_4680581274_delta_issue_cayleytr :=
  Kepler.Nli.Tier1Diet.T11PolyClose.mainEstimate_4680581274_delta_issue_cayleytr_proved








/-- mainEstimate 支 18/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4680581274_delta_issue_cayleytr0 : mainEstimate_4680581274_delta_issue_cayleytr0 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_4680581274_delta_issue_cayleytr0_proved

/-- mainEstimate 支 19/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4680581274_2x : mainEstimate_4680581274_2x :=
  Kepler.Nli.Masters.TM1_BoxB13.mainEstimate_4680581274_2x_proved

/-- mainEstimate 支 20/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4680581274_1x : mainEstimate_4680581274_1x :=
  Kepler.Nli.Slim.T11_4680581274_1x.mainEstimate_4680581274_1x_proved

/-- mainEstimate 支 21/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5550839403_delta : mainEstimate_5550839403_delta :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_5550839403_delta_proved

/-- mainEstimate 支 22/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5550839403 : mainEstimate_5550839403 :=
  Kepler.Nli.Masters.TM3_Dih5.mainEstimate_5550839403_proved

/-- mainEstimate 支 23/109（terminal.hl 清单序）；接口预留 补粘：证书在库 40,785 叶/498 分片（未粘，接线即用）. -/
theorem nliT11_8405387449 : mainEstimate_8405387449 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_8405387449_proved

/-- mainEstimate 支 24/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_9368433105 : mainEstimate_9368433105 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_9368433105_proved

/-- mainEstimate 支 25/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5557288534_delta : mainEstimate_5557288534_delta :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_5557288534_delta_proved

/-- mainEstimate 支 26/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5557288534 : mainEstimate_5557288534 :=
  Kepler.Nli.Masters.TM3_Dih5.mainEstimate_5557288534_proved

/-- mainEstimate 支 27/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1348932091_delta : mainEstimate_1348932091_delta :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_1348932091_delta_proved

/-- mainEstimate 支 28/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1348932091 : mainEstimate_1348932091 :=
  Kepler.Nli.Masters.TM3_Dih5.mainEstimate_1348932091_proved

/-- mainEstimate 支 29/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2073661826 : mainEstimate_2073661826 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_2073661826_proved

/-- mainEstimate 支 30/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_6184614449 : mainEstimate_6184614449 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_6184614449_proved

/-- mainEstimate 支 31/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5202826650_a : mainEstimate_5202826650_a :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_5202826650_a_proved

/-- mainEstimate 支 32/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_4821120729 : mainEstimate_4821120729 :=
  Kepler.Nli.Tier1Diet.T11PolyClose.mainEstimate_4821120729_proved

/-- mainEstimate 支 33/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_8631418063 : mainEstimate_8631418063 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_8631418063_proved






/-- mainEstimate 支 34/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_8346775862 : mainEstimate_8346775862 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_8346775862_proved

/-- mainEstimate 支 35/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_6762190381 : mainEstimate_6762190381 :=
  Kepler.Nli.Tier1Diet.T11TaumClose.mainEstimate_6762190381_proved

/-- mainEstimate 支 36/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_4_4_4 : mainEstimate_7550003505_4_4_4 :=
  Kepler.Nli.Has140.Close444.mainEstimate_7550003505_4_4_4_proved

/-- mainEstimate 支 37/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_3_4_4 : mainEstimate_7550003505_3_4_4 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_3_4_4_proved

/-- mainEstimate 支 38/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_3_3_4 : mainEstimate_7550003505_3_3_4 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_3_3_4_proved

/-- mainEstimate 支 39/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_3_3_3 : mainEstimate_7550003505_3_3_3 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_3_3_3_proved

/-- mainEstimate 支 40/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_2_4_4 : mainEstimate_7550003505_2_4_4 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_2_4_4_proved

/-- mainEstimate 支 41/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_2_3_4 : mainEstimate_7550003505_2_3_4 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_2_3_4_proved

/-- mainEstimate 支 42/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_2_3_3 : mainEstimate_7550003505_2_3_3 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_2_3_3_proved

/-- mainEstimate 支 43/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_2_2_4 : mainEstimate_7550003505_2_2_4 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_2_2_4_proved

/-- mainEstimate 支 44/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_2_2_3 : mainEstimate_7550003505_2_2_3 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_2_2_3_proved

/-- mainEstimate 支 45/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_2_2_2 : mainEstimate_7550003505_2_2_2 :=
  Kepler.Nli.Has140.Close222.mainEstimate_7550003505_2_2_2_proved

/-- mainEstimate 支 46/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_4_4 : mainEstimate_7550003505_1_4_4 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_4_4_proved

/-- mainEstimate 支 47/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_3_4 : mainEstimate_7550003505_1_3_4 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_3_4_proved

/-- mainEstimate 支 48/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_3_3 : mainEstimate_7550003505_1_3_3 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_3_3_proved

/-- mainEstimate 支 49/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_2_4 : mainEstimate_7550003505_1_2_4 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_2_4_proved

/-- mainEstimate 支 50/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_2_3 : mainEstimate_7550003505_1_2_3 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_2_3_proved

/-- mainEstimate 支 51/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_2_2 : mainEstimate_7550003505_1_2_2 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_2_2_proved

/-- mainEstimate 支 52/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_1_4 : mainEstimate_7550003505_1_1_4 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_1_4_proved

/-- mainEstimate 支 53/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_1_3 : mainEstimate_7550003505_1_1_3 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_1_3_proved

/-- mainEstimate 支 54/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_1_1_2 : mainEstimate_7550003505_1_1_2 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_1_1_2_proved


/-- mainEstimate 支 55/109（terminal.hl 清单序）；真证接线（`t11-has1-wave0-mono-and-111-w1` + `t11-782-close-bern-w1`，标准三）. -/
theorem nliT11_7550003505_1_1_1 : mainEstimate_7550003505_1_1_1 :=
  Kepler.Nli.Backport3.Close111.mainEstimate_7550003505_1_1_1_proved

/-- mainEstimate 支 56/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_4_4 : mainEstimate_7550003505_0_4_4 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_0_4_4_proved

/-- mainEstimate 支 57/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_3_4 : mainEstimate_7550003505_0_3_4 :=
  Kepler.Nli.Has140.CloseW1.mainEstimate_7550003505_0_3_4_proved

/-- mainEstimate 支 58/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_3_3 : mainEstimate_7550003505_0_3_3 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_0_3_3_proved

/-- mainEstimate 支 59/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_2_4 : mainEstimate_7550003505_0_2_4 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_0_2_4_proved

/-- mainEstimate 支 60/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_2_3 : mainEstimate_7550003505_0_2_3 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_0_2_3_proved

/-- mainEstimate 支 61/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_2_2 : mainEstimate_7550003505_0_2_2 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_0_2_2_proved

/-- mainEstimate 支 62/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_1_4 : mainEstimate_7550003505_0_1_4 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_0_1_4_proved

/-- mainEstimate 支 63/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_1_3 : mainEstimate_7550003505_0_1_3 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_0_1_3_proved

/-- mainEstimate 支 64/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_1_2 : mainEstimate_7550003505_0_1_2 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_0_1_2_proved

/-- mainEstimate 支 65/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_1_1 : mainEstimate_7550003505_0_1_1 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_0_1_1_proved

/-- mainEstimate 支 66/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_0_4 : mainEstimate_7550003505_0_0_4 :=
  Kepler.Nli.Has140.CloseW2.mainEstimate_7550003505_0_0_4_proved

/-- mainEstimate 支 67/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_0_3 : mainEstimate_7550003505_0_0_3 :=
  Kepler.Nli.Has140.CloseW3.mainEstimate_7550003505_0_0_3_proved

/-- mainEstimate 支 68/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_0_2 : mainEstimate_7550003505_0_0_2 :=
  Kepler.Nli.Has140.CloseW3.mainEstimate_7550003505_0_0_2_proved

/-- mainEstimate 支 69/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_0_1 : mainEstimate_7550003505_0_0_1 :=
  Kepler.Nli.Has140.CloseHas1.mainEstimate_7550003505_0_0_1_proved

/-- mainEstimate 支 70/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7550003505_0_0_0 : mainEstimate_7550003505_0_0_0 :=
  Kepler.Nli.Has140.CloseW3.mainEstimate_7550003505_0_0_0_proved

set_option maxHeartbeats 1000000 in
/-- mainEstimate 支 71/109（terminal.hl 清单序）；纯代数真证（lane
`t11-poly-math2-w1`，2026-12-01）：Gram 恒等式
`4·x1·deltaX + deltaX4² = upsX(x1,x2,x6)·upsX(x1,x3,x5)` + `upsX ≥ 48`
角点证书 ⇒ `deltaX4 = 0` 支取 `deltaX > 0`，否则 `deltaX4² > 0`. -/
theorem nliT11_5744538693 : mainEstimate_5744538693 := by
  intro x1 x2 x3 x4 x5 x6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hups : ∀ a b c : ℝ, 4 ≤ a → a ≤ 8 → 4 ≤ b → b ≤ 7 → 4 ≤ c → c ≤ 7 →
      (48 : ℝ) ≤ upsX a b c := by
    intro a b c ha ha' hb hb' hc hc'
    have hcert : upsX a b c - 48
        = (a - 4) * (2 * b + 2 * c - a - 4) + 5 * (b - 4) + (b - 4) * (7 - b)
          + 5 * (c - 4) + (c - 4) * (7 - c) + 2 * (b - 4) * (c - 4) := by
      unfold upsX; ring
    have l1 : (0 : ℝ) ≤ a - 4 := by linarith
    have l2 : (0 : ℝ) ≤ 2 * b + 2 * c - a - 4 := by linarith
    have l3 : (0 : ℝ) ≤ b - 4 := by linarith
    have l4 : (0 : ℝ) ≤ 7 - b := by linarith
    have l5 : (0 : ℝ) ≤ c - 4 := by linarith
    have l6 : (0 : ℝ) ≤ 7 - c := by linarith
    have t1 : (0 : ℝ) ≤ (a - 4) * (2 * b + 2 * c - a - 4) := mul_nonneg l1 l2
    have t2 : (0 : ℝ) ≤ (b - 4) * (7 - b) := mul_nonneg l3 l4
    have t3 : (0 : ℝ) ≤ (c - 4) * (7 - c) := mul_nonneg l5 l6
    have t4 : (0 : ℝ) ≤ (b - 4) * (c - 4) := mul_nonneg l3 l5
    linarith
  by_cases hD4 : deltaX4 x1 x2 x3 x4 x5 x6 = 0
  · -- deltaX4 = 0：Gram 恒等式 ⇒ 4·x1·deltaX = upsX·upsX ≥ 48² > 0 ⇒ deltaX > 0
    refine Or.inr ?_
    have hgram : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6
        + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2
        = upsX x1 x2 x6 * upsX x1 x3 x5 := by
      unfold deltaX deltaX4 upsX; ring
    have hz2 : deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 = 0 := by rw [hD4]; norm_num
    rw [hz2, add_zero] at hgram
    have hu1 := hups x1 x2 x6 h1 h1' h2 h2' h6 h6'
    have hu2 := hups x1 x3 x5 h1 h1' h3 h3' h5 h5'
    have hprod : (0 : ℝ) < upsX x1 x2 x6 * upsX x1 x3 x5 :=
      mul_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 48) hu1)
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 48) hu2)
    have hkey : (0 : ℝ) < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
      rw [hgram]; exact hprod
    rcases lt_trichotomy (deltaX x1 x2 x3 x4 x5 x6) 0 with hd | hd0 | hd
    · exfalso
      have hle : (4 : ℝ) * x1 * deltaX x1 x2 x3 x4 x5 x6 ≤ 0 := by
        nlinarith [hd, h1]
      linarith
    · exfalso
      rw [hd0, mul_zero] at hkey
      linarith
    · exact hd
  · -- deltaX4 ≠ 0 ⇒ 0 < deltaX4² = delta4SquaredX
    refine Or.inl ?_
    unfold delta4SquaredX_t11
    exact sq_pos_of_ne_zero hD4

/-- mainEstimate 支 72/109（terminal.hl 清单序）；真证接线（`t11-782-close-bern-w1`，7 叶 Bernstein + S3，标准三）. -/
theorem nliT11_7823243247 : mainEstimate_7823243247 :=
  Kepler.Nli.Slim.T11_7823243247S3.mainEstimate_7823243247S3

/-- mainEstimate 支 73/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_9692636487 : mainEstimate_9692636487 :=
  Kepler.Nli.Engines.BernPoly.Taud969.mainEstimate_9692636487_proved

/-- mainEstimate 支 74/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_6877738680 : mainEstimate_6877738680 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_6877738680_proved

/-- mainEstimate 支 75/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7439076204 : mainEstimate_7439076204 :=
  Kepler.Nli.Engines.BernPoly.GroupAT11.mainEstimate_7439076204_proved

set_option maxHeartbeats 1000000 in
/-- mainEstimate 支 76/109（terminal.hl 清单序）；接口预留 MATH-REDUCE：645 slab deltaY（64 顶点枚举，campaign §1.9 MATH-REDUCE）. -/
theorem nliT11_6459846571 : mainEstimate_6459846571 := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  by_cases h4lt : y4 < (3.915 : ℝ)
  · exact Or.inl h4lt
  · push_neg at h4lt
    right
    have hy5 : y5 = 2 := le_antisymm h5' h5
    have hy6 : y6 = 2 := le_antisymm h6' h6
    have hx1lo : (4 : ℝ) ≤ y1 * y1 := by nlinarith
    have hx2hi : y2 * y2 ≤ 6.3504 := by
      have hp1 : (0 : ℝ) ≤ 2.52 - y2 := by linarith
      have hp2 : (0 : ℝ) ≤ 2.52 + y2 := by linarith
      have hprod := mul_nonneg hp1 hp2
      have hexp : (2.52 - y2) * (2.52 + y2) = 6.3504 - y2 * y2 := by ring
      rw [hexp] at hprod; linarith
    have hx3hi : y3 * y3 ≤ 6.3504 := by
      have hp1 : (0 : ℝ) ≤ 2.52 - y3 := by linarith
      have hp2 : (0 : ℝ) ≤ 2.52 + y3 := by linarith
      have hprod := mul_nonneg hp1 hp2
      have hexp : (2.52 - y3) * (2.52 + y3) = 6.3504 - y3 * y3 := by ring
      rw [hexp] at hprod; linarith
    have hx4ge : (3.915 : ℝ) * 3.915 ≤ y4 * y4 := by nlinarith [h4lt]
    have hid : deltaY y1 y2 y3 y4 y5 y6
        = (y4 * y4) * (-(y1 * y1) * (y1 * y1) + (y1 * y1) * (y2 * y2)
            + (y1 * y1) * (y3 * y3) + 8 * (y1 * y1) + 4 * (y2 * y2) + 4 * (y3 * y3)
            + (-(y2 * y2) * (y3 * y3) + (-16 : ℝ)) + (-(y1 * y1) * (y4 * y4)))
          + (-(4 : ℝ)) * (y2 * y2 - y3 * y3) ^ 2 := by
      rw [hy5, hy6]
      unfold deltaY deltaX
      ring
    have hx2sum : y2 * y2 + y3 * y3 ≤ 12.7008 := by linarith
    have hPlin : y2 * y2 + y3 * y3 - y1 * y1 - y4 * y4 + 4 ≤ (-(13 / 5) : ℝ) := by
      have hx4ge' : (15.3272 : ℝ) ≤ y4 * y4 := by linarith
      linarith
    have hP1 : (y1 * y1 - 4) * (y2 * y2 + y3 * y3 - y1 * y1 - y4 * y4 + 4) ≤ 0 := by
      nlinarith [hx1lo, hPlin]
    have hxx : (y2 * y2) * (y3 * y3)
        ≥ (6.3504 : ℝ) * (y2 * y2) + 6.3504 * (y3 * y3) - 40.32758016 := by
      nlinarith [hx2hi, hx3hi]
    have hP2 : (8 : ℝ) * (y2 * y2) + 8 * (y3 * y3) - (y2 * y2) * (y3 * y3)
        - 4 * (y4 * y4) ≤ (-(3 / 100) : ℝ) := by
      have hx4ge' : (15.327225 : ℝ) ≤ y4 * y4 := by linarith
      linarith
    have hP : (-(y1 * y1) * (y1 * y1) + (y1 * y1) * (y2 * y2)
        + (y1 * y1) * (y3 * y3) + 8 * (y1 * y1) + 4 * (y2 * y2) + 4 * (y3 * y3)
        + (-(y2 * y2) * (y3 * y3) + (-16 : ℝ)) + (-(y1 * y1) * (y4 * y4)))
        ≤ (-(3 / 100) : ℝ) := by
      have hsplit : (-(y1 * y1) * (y1 * y1) + (y1 * y1) * (y2 * y2)
          + (y1 * y1) * (y3 * y3) + 8 * (y1 * y1) + 4 * (y2 * y2) + 4 * (y3 * y3)
          + (-(y2 * y2) * (y3 * y3) + (-16 : ℝ)) + (-(y1 * y1) * (y4 * y4)))
          = ((8 : ℝ) * (y2 * y2) + 8 * (y3 * y3) - (y2 * y2) * (y3 * y3) - 4 * (y4 * y4))
            + ((y1 * y1 - 4) * (y2 * y2 + y3 * y3 - y1 * y1 - y4 * y4 + 4)) := by ring
      rw [hsplit]; linarith
    rw [hid]
    have hQ : (0 : ℝ) ≤ (4 : ℝ) * (y2 * y2 - y3 * y3) ^ 2 := by positivity
    have hx4pos : (0 : ℝ) < y4 * y4 := by nlinarith [h4]
    have hpneg := mul_pos hx4pos (show (0 : ℝ) < (3 / 100 : ℝ) by norm_num)
    have hpbound := mul_le_mul_of_nonneg_right hP hx4pos.le
    linarith

/-- mainEstimate 支 77/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1008824382 : mainEstimate_1008824382 :=
  Kepler.Nli.Masters.TM1_BoxB13.mainEstimate_1008824382_proved

/-- mainEstimate 支 78/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_8875146520 : mainEstimate_8875146520 :=
  Kepler.Nli.Masters.TM1_BoxB13.mainEstimate_8875146520_proved

/-- mainEstimate 支 79/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1586903463 : mainEstimate_1586903463 :=
  Kepler.Nli.Masters.TM1_BoxB13.mainEstimate_1586903463_proved

/-- mainEstimate 支 80/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1948775510 : mainEstimate_1948775510 :=
  Kepler.Nli.Masters.TM1_BoxB13.mainEstimate_1948775510_proved

/-- mainEstimate 支 81/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5708641738 : mainEstimate_5708641738 :=
  Kepler.Nli.Masters.TM1_BoxB13.mainEstimate_5708641738_proved

/-- mainEstimate 支 82/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2565248885 : mainEstimate_2565248885 :=
  Kepler.Nli.Masters.TM1_BoxB13.mainEstimate_2565248885_proved

/-- mainEstimate 支 83/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5429238960 : mainEstimate_5429238960 :=
  Kepler.Nli.Masters.TM1_BoxB13.mainEstimate_5429238960_proved

/-- mainEstimate 支 84/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2320951108 : mainEstimate_2320951108 :=
  Kepler.Nli.Masters.TM1_BoxB13.mainEstimate_2320951108_proved

/-- mainEstimate 支 85/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7997589055 : mainEstimate_7997589055 :=
  Kepler.Nli.Masters.TM1_BoxB13.mainEstimate_7997589055_proved

/-- mainEstimate 支 86/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_5546286427 : mainEstimate_5546286427 :=
  Kepler.Nli.Masters.TM1_BoxB13.mainEstimate_5546286427_proved

/-- mainEstimate 支 87/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7903347843 : mainEstimate_7903347843 :=
  Kepler.Nli.Masters.TM1_BoxB13.mainEstimate_7903347843_proved

/-- mainEstimate 支 88/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_3665919985 : mainEstimate_3665919985 :=
  Kepler.Nli.Masters.TM1_BoxB13.mainEstimate_3665919985_proved

/-- mainEstimate 支 89/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_6601228004 : mainEstimate_6601228004 :=
  Kepler.Nli.Engines.BernPoly.Taud660.mainEstimate_6601228004_proved






/-- mainEstimate 支 90/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_3078028960 : mainEstimate_3078028960 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_3078028960_proved

/-- mainEstimate 支 91/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1347067436 : mainEstimate_1347067436 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_1347067436_proved

/-- mainEstimate 支 92/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2314572187 : mainEstimate_2314572187 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_2314572187_proved

/-- mainEstimate 支 93/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7796879304 : mainEstimate_7796879304 :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_7796879304_proved

/-- mainEstimate 支 94/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_6789182745 : mainEstimate_6789182745 :=
  Kepler.Nli.Masters.TM3_Dih5.mainEstimate_6789182745_proved

/-- mainEstimate 支 95/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4887115291 : mainEstimate_4887115291 :=
  Kepler.Nli.Masters.TM3_Dih5.mainEstimate_4887115291_proved

/-- mainEstimate 支 96/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_7175074394 : mainEstimate_7175074394 :=
  Kepler.Nli.Engines.BernPoly.GroupAT11.mainEstimate_7175074394_proved






/-- mainEstimate 支 97/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2485876245b : mainEstimate_2485876245b :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_2485876245b_proved

/-- mainEstimate 支 98/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_2485876245a : mainEstimate_2485876245a :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_2485876245a_proved

/-- mainEstimate 支 99/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4559601669b : mainEstimate_4559601669b :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_4559601669b_proved

/-- mainEstimate 支 100/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_4559601669 : mainEstimate_4559601669 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_4559601669_proved

/-- mainEstimate 支 101/109（terminal.hl 清单序）；FARM-EMIT/ENGINE-LEAF 候选（census §1.9）. -/
theorem nliT11_1117202051 : mainEstimate_1117202051 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_1117202051_proved
set_option maxHeartbeats 2000000 in
/-- mainEstimate 支 102/109（terminal.hl 清单序）；接口预留 MATH-REDUCE：num1 顶点极小 +52.512319（campaign §1.9 MATH-REDUCE）. -/
theorem nliT11_6843920790 : mainEstimate_6843920790 := by
  intro e1 e2 e3 a2 b2 c2 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have harc : Real.arccos (1 / 3 : ℝ) < Real.pi / 2 - 0.32 := by
    have ht : Real.cos (Real.pi / 2 - 0.32) = Real.sin 0.32 := by
      rw [Real.cos_pi_div_two_sub]
    have hsin : Real.sin 0.32 < (1 / 3 : ℝ) := by
      have h1s : Real.sin 0.32 < 0.32 := Real.sin_lt (by norm_num)
      linarith
    have harg : Real.cos (Real.pi / 2 - 0.32) < (1 / 3 : ℝ) := by rw [ht]; exact hsin
    have hlt : Real.arccos (1 / 3 : ℝ) < Real.arccos (Real.cos (Real.pi / 2 - 0.32)) :=
      Real.arccos_lt_arccos (Real.neg_one_le_cos _) harg (by norm_num)
    rwa [Real.arccos_cos (by linarith [Real.pi_gt_d2]) (by linarith [Real.pi_pos])] at hlt
  have hsol : sol0 / Real.pi < 1 / 5 := by
    have h1 : sol0 < 0.615 := by
      have h2 : Real.arccos (1 / 3 : ℝ) < Real.pi / 2 - 0.32 := harc
      unfold sol0
      linarith [Real.pi_lt_d2]
    have h3 : (0.615 : ℝ) / Real.pi < 1 / 5 := by
      rw [div_lt_iff₀ hpi0]
      nlinarith [Real.pi_gt_d2]
    exact lt_trans (div_lt_div_of_pos_right h1 hpi0) h3
  have h1u : e1 ≤ 1.2 := by linarith
  have h2u : e2 ≤ 1.2 := by linarith
  have h3u : e3 ≤ 1.2 := by linarith
  have h4lo : (2.5 : ℝ) ≤ a2 := by
    have hh : (2.5 : ℝ) ≤ ((2 : ℝ) / h0) ^ 2 := by norm_num [h0]
    linarith
  have h4hi : a2 ≤ 9.0601 := by
    have hh : (((3.01 : ℝ) ^ 2) : ℝ) = 9.0601 := by norm_num
    linarith
  have h5lo : (5.66 : ℝ) ≤ b2 := by
    have hh : (((2.38 : ℝ) ^ 2) : ℝ) = 5.6644 := by norm_num
    linarith
  have h6lo : (5.66 : ℝ) ≤ c2 := by
    have hh : (((2.38 : ℝ) ^ 2) : ℝ) = 5.6644 := by norm_num
    linarith
  set A : ℝ := a2 * (16 - a2) with hAdef
  set C : ℝ := a2 * (b2 + c2 - 16) with hCdef
  set D : ℝ := a2 * (b2 - 8) - 8 * (b2 - c2) with hDdef
  have hdecomp : num1 e1 e2 e3 a2 b2 c2
      = 4 * (A * e1 + C * e3 + D * (e2 - e3)) := by
    rw [hAdef, hCdef, hDdef]; unfold num1; ring
  have hA : 0 < A := by rw [hAdef]; nlinarith
  have hdlo : (-1 / 5 : ℝ) ≤ e2 - e3 := by linarith
  have hdhi : e2 - e3 ≤ 1 / 5 := by linarith
  have hq1 : 0 ≤ C → 0 < A + C - (1 / 5) * D := by
    intro hC
    rw [hCdef, hDdef] at *
    nlinarith [h4lo, h4hi, h5lo, h5', h6lo, h6']
  have hq2 : 0 ≤ C → D < 0 → 0 < A + C + (1 / 5) * D := by
    intro hC hD
    rw [hCdef, hDdef] at *
    nlinarith [h4lo, h4hi, h5lo, h5', h6lo, h6']
  have hq3 : C < 0 → 0 ≤ D → 0 < A + (6 / 5) * C - (1 / 5) * D := by
    intro hC hD
    rw [hCdef, hDdef] at *
    nlinarith [h4lo, h4hi, h5lo, h5', h6lo, h6']
  have hq4 : C < 0 → D < 0 → 0 < A + (6 / 5) * C + (1 / 5) * D := by
    intro hC hD
    rw [hCdef, hDdef] at *
    nlinarith [h4lo, h4hi, h5lo, h5', h6lo, h6']
  rw [hdecomp]
  by_cases hC : 0 ≤ C
  · by_cases hD : 0 ≤ D
    · have := hq1 hC; nlinarith [h1, h1u, h2, h2u, h3, h3u, hdlo, hdhi, hD]
    · push_neg at hD
      have := hq2 hC hD; nlinarith [h1, h1u, h2, h2u, h3, h3u, hdlo, hdhi, hD.le]
  · push_neg at hC
    by_cases hD : 0 ≤ D
    · have := hq3 hC hD; nlinarith [h1, h1u, h2, h2u, h3, h3u, hdlo, hdhi, hD]
    · push_neg at hD
      have := hq4 hC hD; nlinarith [h1, h1u, h2, h2u, h3, h3u, hdlo, hdhi, hD.le]

set_option maxHeartbeats 1000000 in
/-- mainEstimate 支 103/109（terminal.hl 清单序）；接口预留 MATH-REDUCE：num1 顶点极小 +11.734635（campaign §1.9 MATH-REDUCE）. -/
theorem nliT11_4828966562 : mainEstimate_4828966562 := by
  intro e1 e2 e3 a2 b2 c2 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have harc : Real.arccos (1 / 3 : ℝ) < Real.pi / 2 - 0.32 := by
    have ht : Real.cos (Real.pi / 2 - 0.32) = Real.sin 0.32 := by
      rw [Real.cos_pi_div_two_sub]
    have hsin : Real.sin 0.32 < (1 / 3 : ℝ) := by
      have h1s : Real.sin 0.32 < 0.32 := Real.sin_lt (by norm_num)
      linarith
    have harg : Real.cos (Real.pi / 2 - 0.32) < (1 / 3 : ℝ) := by rw [ht]; exact hsin
    have hlt : Real.arccos (1 / 3 : ℝ) < Real.arccos (Real.cos (Real.pi / 2 - 0.32)) :=
      Real.arccos_lt_arccos (Real.neg_one_le_cos _) harg (by norm_num)
    rwa [Real.arccos_cos (by linarith [Real.pi_gt_d2]) (by linarith [Real.pi_pos])] at hlt
  have hsol : sol0 / Real.pi < 1 / 5 := by
    have h1 : sol0 < 0.615 := by
      have h2 : Real.arccos (1 / 3 : ℝ) < Real.pi / 2 - 0.32 := harc
      unfold sol0
      linarith [Real.pi_lt_d2]
    have h3 : (0.615 : ℝ) / Real.pi < 1 / 5 := by
      rw [div_lt_iff₀ hpi0]
      nlinarith [Real.pi_gt_d2]
    exact lt_trans (div_lt_div_of_pos_right h1 hpi0) h3
  have h1u : e1 ≤ 1.2 := by linarith
  have h2u : e2 ≤ 1.2 := by linarith
  have h3u : e3 ≤ 1.2 := by linarith
  have h4lo : (2.5 : ℝ) ≤ a2 := by
    have hh : (2.5 : ℝ) ≤ ((2 : ℝ) / h0) ^ 2 := by norm_num [h0]
    linarith
  have h4hi : a2 ≤ 6.3504 := by
    have hh : (((2 : ℝ) * h0) ^ 2 : ℝ) = 6.3504 := by norm_num [h0]
    rw [hh] at h4'; exact h4'
  have h5lo : (2.5 : ℝ) ≤ b2 := by
    have hh : (2.5 : ℝ) ≤ ((2 : ℝ) / h0) ^ 2 := by norm_num [h0]
    linarith
  have h5hi : b2 ≤ 9.0601 := by
    have hh : (((3.01 : ℝ) ^ 2) : ℝ) = 9.0601 := by norm_num
    rw [hh] at h5'; exact h5'
  have h6lo : (5.6644 : ℝ) ≤ c2 := by
    have hh : (((2.38 : ℝ) ^ 2) : ℝ) = 5.6644 := by norm_num
    rw [hh] at h6; exact h6
  have h6hi : c2 ≤ (16.0 : ℝ) := h6'
  have hdecomp : num1 e1 e2 e3 a2 b2 c2
      = 4 * (a2 * (16 - a2) * e1
             + (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
             + (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3) := by
    unfold num1; ring
  have hA : 0 < a2 * (16 - a2) := by nlinarith
  -- G4 : A + (6/5)·C > 0 on the whole box (pure linear separation).
  have hG4 : (0 : ℝ) < a2 * (16 - a2) + (6 / 5) * (a2 * (b2 + c2 - 16)) := by
    have hinner : (0 : ℝ) < 6 * b2 + 6 * c2 - 5 * a2 - 16 := by linarith
    have hprod := mul_pos (show (0 : ℝ) < a2 by linarith) hinner
    have hconv : (5 : ℝ) * (a2 * (16 - a2) + (6 / 5) * (a2 * (b2 + c2 - 16)))
        = a2 * (6 * b2 + 6 * c2 - 5 * a2 - 16) := by ring
    linarith
  -- G2 : A + (6/5)·C − (1/5)·D > 0 on the whole box.
  have hG2 : (0 : ℝ) < a2 * (16 - a2) + (6 / 5) * (a2 * (b2 + c2 - 16))
      - (1 / 5) * (a2 * (b2 - 8) - 8 * (b2 - c2)) := by
    nlinarith [h4lo, h4hi, h5lo, h5hi, h6lo, h6hi]
  -- G3 : A + C + (1/5)·D > 0 on the whole box.
  have hG3 : (0 : ℝ) < a2 * (16 - a2) + (a2 * (b2 + c2 - 16))
      + (1 / 5) * (a2 * (b2 - 8) - 8 * (b2 - c2)) := by
    nlinarith [h4lo, h4hi, h5lo, h5hi, h6lo, h6hi]
  -- case split on sign of D, then on sign of (C − D); num1 is affine in the
  -- e's, so the e-box minimum sits at the case-appropriate vertex
  by_cases hD : (0 : ℝ) ≤ a2 * (b2 - 8) - 8 * (b2 - c2)
  · by_cases hDC : (a2 * (b2 - 8) - 8 * (b2 - c2)) ≤ (a2 * (b2 + c2 - 16))
    · -- D ≥ 0, C ≥ D: A·e1 ≥ A, D·e2 ≥ 0, (C−D)·e3 ≥ 0; sum ≥ A > 0
      have hp0 : a2 * (16 - a2) * e1 ≥ a2 * (16 - a2) := by nlinarith [hA.le, h1]
      have hp1 : (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2 ≥ 0 := by nlinarith [hD, h2]
      have hp2 : (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3 ≥ 0 := by
        nlinarith [hDC, h3]
      have hkey : 0 < a2 * (16 - a2) * e1
          + (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          + (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3 := by
        linarith
      rw [hdecomp]; linarith
    · -- D ≥ 0, C < D: A·e1 ≥ A, D·e2 ≥ D, (C−D)·e3 ≥ (6/5)(C−D); sum ≥ G2
      push_neg at hDC
      have hp0 : a2 * (16 - a2) * e1 ≥ a2 * (16 - a2) := by nlinarith [hA.le, h1]
      have hp1 : (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          ≥ a2 * (b2 - 8) - 8 * (b2 - c2) := by nlinarith [hD, h2]
      have hp2 : (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3
          ≥ (6 / 5) * (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) := by
        nlinarith [hDC, h3u]
      have hkey : 0 < a2 * (16 - a2) * e1
          + (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          + (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3 := by
        linarith
      rw [hdecomp]; linarith
  · push_neg at hD
    by_cases hDC : (a2 * (b2 - 8) - 8 * (b2 - c2)) ≤ (a2 * (b2 + c2 - 16))
    · -- D < 0, C ≥ D: A·e1 ≥ A, D·e2 ≥ (6/5)D, (C−D)·e3 ≥ C−D; sum ≥ G3
      have hp0 : a2 * (16 - a2) * e1 ≥ a2 * (16 - a2) := by nlinarith [hA.le, h1]
      have hp1 : (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          ≥ (6 / 5) * (a2 * (b2 - 8) - 8 * (b2 - c2)) := by nlinarith [hD, h2u]
      have hp2 : (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3
          ≥ a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2)) := by nlinarith [hDC, h3]
      have hkey : 0 < a2 * (16 - a2) * e1
          + (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          + (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3 := by
        linarith
      rw [hdecomp]; linarith
    · -- D < 0, C < D: A·e1 ≥ A, D·e2 ≥ (6/5)D, (C−D)·e3 ≥ (6/5)(C−D); sum ≥ G4
      push_neg at hDC
      have hp0 : a2 * (16 - a2) * e1 ≥ a2 * (16 - a2) := by nlinarith [hA.le, h1]
      have hp1 : (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          ≥ (6 / 5) * (a2 * (b2 - 8) - 8 * (b2 - c2)) := by nlinarith [hD, h2u]
      have hp2 : (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3
          ≥ (6 / 5) * (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) := by
        nlinarith [hDC, h3u]
      have hkey : 0 < a2 * (16 - a2) * e1
          + (a2 * (b2 - 8) - 8 * (b2 - c2)) * e2
          + (a2 * (b2 + c2 - 16) - (a2 * (b2 - 8) - 8 * (b2 - c2))) * e3 := by
        linarith
      rw [hdecomp]; linarith

set_option maxHeartbeats 1000000 in
/-- mainEstimate 支 104/109（terminal.hl 清单序）；纯代数真证（lane
`t11-poly-math2-w1`，2026-12-01）：`lt_trichotomy` 消去 `num1 = 0`——恒等式
`(x4 − a_lo)·dnum1 = (num1(x4) − num1(a_lo))/4 − e1·(x4 − a_lo)²` 配
`num1(a_lo) > 0`（`num1(a_lo)` 对 `x5,x6` 单调下降 + e-顶点界 5.508，
保守 `e ≤ 1.2`）⇒ `dnum1 < 0`. -/
theorem nliT11_1834976363 : mainEstimate_1834976363 := by
  intro x1 x2 x3 x4 x5 x6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  rcases lt_trichotomy (num1 x1 x2 x3 x4 x5 x6) 0 with hn | hz | hp
  · exact Or.inr (Or.inl hn)
  · right; right
    set A : ℝ := ((2 : ℝ) / h0) ^ 2 with hAdef
    -- sol0 / π < 1/5（同文件 nliT11_6843920790 已证模板，逐字复用）
    have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
    have harc : Real.arccos (1 / 3 : ℝ) < Real.pi / 2 - 0.32 := by
      have ht : Real.cos (Real.pi / 2 - 0.32) = Real.sin 0.32 := by
        rw [Real.cos_pi_div_two_sub]
      have hsin : Real.sin 0.32 < (1 / 3 : ℝ) := by
        have h1s : Real.sin 0.32 < 0.32 := Real.sin_lt (by norm_num)
        linarith
      have harg : Real.cos (Real.pi / 2 - 0.32) < (1 / 3 : ℝ) := by rw [ht]; exact hsin
      have hlt : Real.arccos (1 / 3 : ℝ) < Real.arccos (Real.cos (Real.pi / 2 - 0.32)) :=
        Real.arccos_lt_arccos (Real.neg_one_le_cos _) harg (by norm_num)
      rwa [Real.arccos_cos (by linarith [Real.pi_gt_d2]) (by linarith [Real.pi_pos])] at hlt
    have hsol : sol0 / Real.pi < 1 / 5 := by
      have h1 : sol0 < 0.615 := by
        have h2 : Real.arccos (1 / 3 : ℝ) < Real.pi / 2 - 0.32 := harc
        unfold sol0
        linarith [Real.pi_lt_d2]
      have h3 : (0.615 : ℝ) / Real.pi < 1 / 5 := by
        rw [div_lt_iff₀ hpi0]
        nlinarith [Real.pi_gt_d2]
      exact lt_trans (div_lt_div_of_pos_right h1 hpi0) h3
    have h1u : x1 ≤ 1.2 := by linarith
    have h2u : x2 ≤ 1.2 := by linarith
    have h3u : x3 ≤ 1.2 := by linarith
    -- (i) num1 在 a_lo 处恒正：对 (x5,x6) 偏差单调下降 + e-顶点负常数
    have hApos : (0 : ℝ) < num1 x1 x2 x3 A x5 x6 := by
      have hdec : num1 x1 x2 x3 A x5 x6
          = -4 * (x1 * (A * A - 16 * A)
            + x2 * (x5 * (8 - A) - 8 * x6 + 8 * A)
            + x3 * (-8 * x5 + (8 - A) * x6 + 8 * A)) := by
        unfold num1; ring
      have hmono : x1 * (A * A - 16 * A)
            + x2 * (x5 * (8 - A) - 8 * x6 + 8 * A)
            + x3 * (-8 * x5 + (8 - A) * x6 + 8 * A)
          = x1 * (A * A - 16 * A) + A * (8 - A) * (x2 + x3)
            + (x5 - A) * (x2 * (8 - A) - 8 * x3)
            + (x6 - A) * ((8 - A) * x3 - 8 * x2) := by
        ring
      have hA8nn : (0 : ℝ) ≤ 8 - A := by rw [hAdef]; norm_num [h0]
      have hA16p : (0 : ℝ) < 16 * A - A * A := by rw [hAdef]; norm_num [h0]
      have hA8p : (0 : ℝ) < A * (8 - A) := by rw [hAdef]; norm_num [h0]
      have habr : (8 - A) * 1.2 - 8 < 0 := by rw [hAdef]; norm_num [h0]
      have hfin : A * A - 16 * A + A * (8 - A) * 2.4 < 0 := by
        rw [hAdef]; norm_num [h0]
      have hb5 : x2 * (8 - A) - 8 * x3 ≤ 0 := by
        have m2 : x2 * (8 - A) ≤ 1.2 * (8 - A) :=
          mul_le_mul_of_nonneg_right h2u hA8nn
        linarith
      have hb6 : (8 - A) * x3 - 8 * x2 ≤ 0 := by
        have m3 : (8 - A) * x3 ≤ (8 - A) * 1.2 :=
          mul_le_mul_of_nonneg_left h3u hA8nn
        linarith
      have hp5 : (x5 - A) * (x2 * (8 - A) - 8 * x3) ≤ 0 := by
        have n5 : (0 : ℝ) ≤ x5 - A := sub_nonneg.mpr h5
        have n6 : (0 : ℝ) ≤ -(x2 * (8 - A) - 8 * x3) := by linarith [hb5]
        have hmul := mul_nonneg n5 n6
        nlinarith [hmul]
      have hp6 : (x6 - A) * ((8 - A) * x3 - 8 * x2) ≤ 0 := by
        have n5 : (0 : ℝ) ≤ x6 - A := sub_nonneg.mpr h6
        have n6 : (0 : ℝ) ≤ -((8 - A) * x3 - 8 * x2) := by linarith [hb6]
        have hmul := mul_nonneg n5 n6
        nlinarith [hmul]
      have p1 : x1 * (A * A - 16 * A) ≤ A * A - 16 * A := by
        have hp0 : (0 : ℝ) ≤ (x1 - 1) * (16 * A - A * A) :=
          mul_nonneg (sub_nonneg.mpr h1) (le_of_lt hA16p)
        linarith [hp0]
      have h23 : x2 + x3 ≤ 2.4 := by linarith
      have p2 : A * (8 - A) * (x2 + x3) ≤ A * (8 - A) * 2.4 :=
        mul_le_mul_of_nonneg_left h23 (le_of_lt hA8p)
      have hneg : x1 * (A * A - 16 * A)
          + x2 * (x5 * (8 - A) - 8 * x6 + 8 * A)
          + x3 * (-8 * x5 + (8 - A) * x6 + 8 * A) < 0 := by
        rw [hmono]
        linarith [p1, p2, hp5, hp6, hfin]
      rw [hdec]
      linarith
    -- (ii) 恒等式 + num1(a_lo) > 0 ⇒ num1 = 0 时 dnum1 < 0
    have hid : (x4 - A) * dnum1 x1 x2 x3 x4 x5 x6
        = (num1 x1 x2 x3 x4 x5 x6 - num1 x1 x2 x3 A x5 x6) / 4
          - x1 * (x4 - A) ^ 2 := by
      unfold num1 dnum1; ring
    rw [hz] at hid
    have hU : (0 : ℝ) ≤ x1 * (x4 - A) ^ 2 := by
      have h1p : (0 : ℝ) ≤ x1 := by linarith
      exact mul_nonneg h1p (sq_nonneg (x4 - A))
    have hprod : (x4 - A) * dnum1 x1 x2 x3 x4 x5 x6 < 0 := by
      linarith [hid, hApos, hU]
    have hxgt : (0 : ℝ) < x4 - A := by
      rcases lt_trichotomy (x4 - A) 0 with hc | hc0 | hc
      · exact absurd hc (by linarith)
      · exact absurd hc0 (by intro he; rw [he] at hprod; linarith)
      · exact hc
    rcases lt_trichotomy (dnum1 x1 x2 x3 x4 x5 x6) 0 with hd1 | hd0 | hd2
    · exact hd1
    · exfalso
      rw [hd0, mul_zero] at hprod
      linarith
    · exfalso
      have hpnn : (0 : ℝ) ≤ (x4 - A) * dnum1 x1 x2 x3 x4 x5 x6 :=
        mul_nonneg (le_of_lt hxgt) (le_of_lt hd2)
      linarith
  · exact Or.inl hp

/-- mainEstimate 支 105/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_9563139965_f : mainEstimate_9563139965_f :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_9563139965_f_proved

/-- mainEstimate 支 106/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_9563139965_e : mainEstimate_9563139965_e :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_9563139965_e_proved

/-- mainEstimate 支 107/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_9563139965_d : mainEstimate_9563139965_d :=
  Kepler.Nli.T11Direct.CloseAll.mainEstimate_9563139965_d_proved

/-- mainEstimate 支 108/109（terminal.hl 清单序）；LP 共享 id（lpIneqTable 命中）. -/
theorem nliT11_5691615370 : mainEstimate_5691615370 :=
  Kepler.Nli5691615370.mainEstimate_5691615370_proved

/-- mainEstimate 支 109/109（terminal.hl 清单序）；接口预留 补粘：证书在库 Cases.C4717061266（补粘合引理）. -/
theorem nliT11_4717061266 : mainEstimate_4717061266 :=
  Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_4717061266_proved

/-- 中层骨架 3：HOL `main_nonlinear_terminal_v11`（terminal.hl:24-44；
LocalAuto1.lean:975 `sorry` 型 opaque def）接口分量本体。
可见盒形锚 = `LocalAnchors.MainNonlinearTerminalV11`（`2 ≤ y1..y3 ≤ 2*h0 ∧
cstab ≤ y4 ≤ 3.915 ∧ y5 = y6 = 2`）；消费链 `JEJTVGB_p16_discharged`（装配层出口）→
`lp_main_estimate`（LocalAuto16.lean:180-195）已就位。
资产状态：**真缺口（语句级）** + deferred-compute（证书级）——155 定义
闭包 B=112/124 为展开式资产。
-- NEEDS: ①terminal.hl 本体按 109 条清单展开（取代 LA1 opaque def）；
②109 条逐条证书（`4717061266` 在库 Cases.C4717061266，补粘合）。 -/
theorem nliMainNonlinearTerminalV11 : main_nonlinear_terminal_v11 := by
  intro id hid
  unfold mainNonlinearTerminalV11Ids_t11 at hid
  simp only [List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact nliT11_2125338128
  rcases hid with rfl | hid
  · exact nliT11_2445657182
  rcases hid with rfl | hid
  · exact nliT11_9096461391
  rcases hid with rfl | hid
  · exact nliT11_8495326405
  rcases hid with rfl | hid
  · exact nliT11_OMKYNLT_3336871894
  rcases hid with rfl | hid
  · exact nliT11_5541487347
  rcases hid with rfl | hid
  · exact nliT11_6833979866
  rcases hid with rfl | hid
  · exact nliT11_4010906068
  rcases hid with rfl | hid
  · exact nliT11_7881254908
  rcases hid with rfl | hid
  · exact nliT11_5026777310a
  rcases hid with rfl | hid
  · exact nliT11_5405130650
  rcases hid with rfl | hid
  · exact nliT11_3603097872
  rcases hid with rfl | hid
  · exact nliT11_2468307358
  rcases hid with rfl | hid
  · exact nliT11_2171548893
  rcases hid with rfl | hid
  · exact nliT11_4680581274_delta_top_issue
  rcases hid with rfl | hid
  · exact nliT11_4680581274_delta_issue_cayleyR
  rcases hid with rfl | hid
  · exact nliT11_4680581274_delta_issue_cayleytr
  rcases hid with rfl | hid
  · exact nliT11_4680581274_delta_issue_cayleytr0
  rcases hid with rfl | hid
  · exact nliT11_4680581274_2x
  rcases hid with rfl | hid
  · exact nliT11_4680581274_1x
  rcases hid with rfl | hid
  · exact nliT11_5550839403_delta
  rcases hid with rfl | hid
  · exact nliT11_5550839403
  rcases hid with rfl | hid
  · exact nliT11_8405387449
  rcases hid with rfl | hid
  · exact nliT11_9368433105
  rcases hid with rfl | hid
  · exact nliT11_5557288534_delta
  rcases hid with rfl | hid
  · exact nliT11_5557288534
  rcases hid with rfl | hid
  · exact nliT11_1348932091_delta
  rcases hid with rfl | hid
  · exact nliT11_1348932091
  rcases hid with rfl | hid
  · exact nliT11_2073661826
  rcases hid with rfl | hid
  · exact nliT11_6184614449
  rcases hid with rfl | hid
  · exact nliT11_5202826650_a
  rcases hid with rfl | hid
  · exact nliT11_4821120729
  rcases hid with rfl | hid
  · exact nliT11_8631418063
  rcases hid with rfl | hid
  · exact nliT11_8346775862
  rcases hid with rfl | hid
  · exact nliT11_6762190381
  rcases hid with rfl | hid
  · exact nliT11_7550003505_4_4_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_3_4_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_3_3_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_3_3_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_2_4_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_2_3_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_2_3_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_2_2_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_2_2_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_2_2_2
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_4_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_3_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_3_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_2_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_2_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_2_2
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_1_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_1_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_1_2
  rcases hid with rfl | hid
  · exact nliT11_7550003505_1_1_1
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_4_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_3_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_3_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_2_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_2_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_2_2
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_1_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_1_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_1_2
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_1_1
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_0_4
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_0_3
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_0_2
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_0_1
  rcases hid with rfl | hid
  · exact nliT11_7550003505_0_0_0
  rcases hid with rfl | hid
  · exact nliT11_5744538693
  rcases hid with rfl | hid
  · exact nliT11_7823243247
  rcases hid with rfl | hid
  · exact nliT11_9692636487
  rcases hid with rfl | hid
  · exact nliT11_6877738680
  rcases hid with rfl | hid
  · exact nliT11_7439076204
  rcases hid with rfl | hid
  · exact nliT11_6459846571
  rcases hid with rfl | hid
  · exact nliT11_1008824382
  rcases hid with rfl | hid
  · exact nliT11_8875146520
  rcases hid with rfl | hid
  · exact nliT11_1586903463
  rcases hid with rfl | hid
  · exact nliT11_1948775510
  rcases hid with rfl | hid
  · exact nliT11_5708641738
  rcases hid with rfl | hid
  · exact nliT11_2565248885
  rcases hid with rfl | hid
  · exact nliT11_5429238960
  rcases hid with rfl | hid
  · exact nliT11_2320951108
  rcases hid with rfl | hid
  · exact nliT11_7997589055
  rcases hid with rfl | hid
  · exact nliT11_5546286427
  rcases hid with rfl | hid
  · exact nliT11_7903347843
  rcases hid with rfl | hid
  · exact nliT11_3665919985
  rcases hid with rfl | hid
  · exact nliT11_6601228004
  rcases hid with rfl | hid
  · exact nliT11_3078028960
  rcases hid with rfl | hid
  · exact nliT11_1347067436
  rcases hid with rfl | hid
  · exact nliT11_2314572187
  rcases hid with rfl | hid
  · exact nliT11_7796879304
  rcases hid with rfl | hid
  · exact nliT11_6789182745
  rcases hid with rfl | hid
  · exact nliT11_4887115291
  rcases hid with rfl | hid
  · exact nliT11_7175074394
  rcases hid with rfl | hid
  · exact nliT11_2485876245b
  rcases hid with rfl | hid
  · exact nliT11_2485876245a
  rcases hid with rfl | hid
  · exact nliT11_4559601669b
  rcases hid with rfl | hid
  · exact nliT11_4559601669
  rcases hid with rfl | hid
  · exact nliT11_1117202051
  rcases hid with rfl | hid
  · exact nliT11_6843920790
  rcases hid with rfl | hid
  · exact nliT11_4828966562
  rcases hid with rfl | hid
  · exact nliT11_1834976363
  rcases hid with rfl | hid
  · exact nliT11_9563139965_f
  rcases hid with rfl | hid
  · exact nliT11_9563139965_e
  rcases hid with rfl | hid
  · exact nliT11_9563139965_d
  rcases hid with rfl | hid
  · exact nliT11_5691615370
  rcases hid with rfl | hid
  · exact nliT11_4717061266
  cases hid

end Kepler.Assembly
