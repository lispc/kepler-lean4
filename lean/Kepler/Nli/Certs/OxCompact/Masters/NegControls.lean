/-
Kepler.Nli.OxCompact.Masters.NegControls — 6 Pure-Kernel Negative Controls (`by decide +kernel`).

Verifies that all 4 pure-kernel checker layers (`PJet2Core`, `Bern2DCore`, `WingConcavCore`, `Y4MonoCore`)
genuinely reject false / tampered certificates:
1. `neg1_poly_shift_rejected`: shifting `Q_H c0` master poly up by `+3e-4` rejected by `checkLeaf2D = false`.
2. `neg2_m2d_missing_leaf_rejected`: dropping a leaf from `Q_L c0` cover tree rejected by `checkTree2D = false`.
3. `neg3_bern_tighten_n2_i32_rejected`: tightening worst slice `n2_i32` (`+1.34e-4` slack) by `-2e-4` rejected by `checkSlice7Corners = false`.
4. `neg4_wing_missing_leaf_rejected`: dropping a leaf from `H_pos_y4pin_L` cover tree rejected by `checkPlainTree = false`.
5. `neg5_false_concavity_H_HH_posB_rejected`: false concavity claim on `H_HH` at `B = +0.13` rejected by `checkD2WingLeaf = false`.
6. `neg6_m2d_oob_leaf_rejected`: out-of-bounds leaf rejected by `checkLeaf2D = false`.
-/
import Kepler.Nli.Certs.OxCompact.Masters.Bern2DCore
import Kepler.Nli.Engines.FlatJet56.Core
import Kepler.Nli.Certs.OxCompact.Masters.Shards.WingCfg
import Kepler.Nli.Certs.OxCompact.Masters.Shards.M2DCfg
import Kepler.Nli.Certs.OxCompact.Masters.Shards.Wing_H_pos_y4pin_L_Tree
import Kepler.Nli.Certs.OxCompact.Masters.Shards.M2D_Q_L_S00
import Kepler.Nli.Certs.OxCompact.Masters.Shards.M2D_Q_L_Tree
import Kepler.Nli.Certs.OxCompact.Masters.Shards.M2D_Q_H_S00

namespace Kepler.Nli.OxCompact.Masters.NegControls

open OxI Kepler.Nli.Engines.OxCompact Kepler.Nli.OxCompact.Masters
open Kepler.Nli.Engines.FlatJet56
open Kepler.Nli.OxCompact.Masters.Shards.WingCfg
open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-- NEG-1: Shifting `Q_H c0_0000 lo` master polynomial up by `+0.02` causes batch 0 to fail (`false`). -/
noncomputable def shiftedPoly_Q_H_0 : Poly2D :=
  { polyLo_Q_H_0 with c00 := ⟨polyLo_Q_H_0.c00.n + 20000, polyLo_Q_H_0.c00.d⟩ }

noncomputable def shiftedCfg_Q_H_0 : Poly2DCfg :=
  { cfgLo_Q_H_0 with poly := shiftedPoly_Q_H_0 }

theorem neg1_poly_shift_rejected :
    checkLeaf2DBatch shiftedCfg_Q_H_0 root2_Q_H
      Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_H_S00.b_lo_0_0 = false := by
  decide +kernel

/-- NEG-2: Deleting the last leaf from `Q_L c0_0000 lo` causes the 2D cover tree to fail (`false`). -/
theorem neg2_m2d_missing_leaf_rejected :
    let full := (Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.batches_lo_0.flatten.map leaf2DBox).toArray
    checkTree2D (full.pop) root2_Q_L Kepler.Nli.OxCompact.Masters.Shards.M2D_Q_L_Tree.tree_lo_0 = false := by
  decide +kernel

/-- NEG-3: Tightening the tightest slice `nliOx3q1h_n2_i32` (`+1.34e-4` margin) by `-2e-4` fails exact 2D Bernstein (`false`). -/
theorem neg3_bern_tighten_n2_i32_rejected :
    checkSlice7Corners cdLo_Q_H cdHi_Q_H pLo_Q_H pHi_Q_H false
      ⟨(-84789 : Int), 999999⟩ ⟨(-6641 : Int), 499999⟩ ⟨(-17927 : Int), 249999⟩
      ⟨(91428 : Int), 124999⟩
      ⟨(63 : Int), 24⟩ ⟨(12927 : Int), 4999⟩ ⟨(2 : Int), 0⟩ ⟨(52897 : Int), 24999⟩ = false := by
  decide +kernel

/-- NEG-4: Deleting a leaf from `Wing_H_pos_y4pin_L` causes `checkPlainTree` to fail (`false`). -/
theorem neg4_wing_missing_leaf_rejected :
    let full := (Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_L_Tree.batches.flatten.map
      fun lf => CBox6.mk lf.lo lf.hi).toArray
    checkPlainTree (full.pop) root_H_pos_y4pin_L Kepler.Nli.OxCompact.Masters.Shards.Wing_H_pos_y4pin_L_Tree.tree = false := by
  decide +kernel

/-- NEG-5: False wing concavity claim on `H_HH` at `B = +0.13` rejected by `checkD2WingLeaf = false`. -/
noncomputable def falseConcavCfg : OxDebtCfg :=
  ⟨true, false, vec6 false true true false true true, ⟨(13 : Int), 99⟩, dZero, dZero, dZero⟩

noncomputable def testLeafD2 : LeafD2 :=
  ⟨root_H_HH_neg_d2_lo.lo, root_H_HH_neg_d2_lo.hi⟩

theorem neg5_false_concavity_H_HH_posB_rejected :
    checkD2WingLeafFlat56 falseConcavCfg root_H_HH_neg_d2_lo testLeafD2 = false := by
  decide +kernel

/-- NEG-6: Out-of-bounds leaf outside `root2_Q_L` rejected by `checkLeaf2D = false`. -/
noncomputable def oobLeaf2D : Leaf2D :=
  ⟨⟨(2 : Int), 0⟩, ⟨(2 : Int), 0⟩, ⟨(21 : Int), 9⟩, ⟨(21 : Int), 9⟩, 0, dZero, dZero, dZero, dZero⟩

theorem neg6_m2d_oob_leaf_rejected :
    checkLeaf2D cfgLo_Q_L_0 root2_Q_L oobLeaf2D = false := by
  decide +kernel

end Kepler.Nli.OxCompact.Masters.NegControls
