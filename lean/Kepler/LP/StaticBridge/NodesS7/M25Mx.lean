module

public import Kepler.LP.StaticBridge.NodesS7.Base
public import Kepler.LP.DenseCore.Fleet.S7ListsB

@[expose] public section

set_option Elab.async false

namespace Kepler.LP.StaticBridge.NodesS7.M25Mx

open Kepler.Text.LP.DenseCore.Fleet.S7ListsB (wM25_00 wM25_01 wM25_02 wM25_03 m25All mxAll)

theorem ok_m25_00 : wM25_00.all nodesWheelB = true := by decide +kernel
theorem ok_m25_01 : wM25_01.all nodesWheelB = true := by decide +kernel
theorem ok_m25_02 : wM25_02.all nodesWheelB = true := by decide +kernel
theorem ok_m25_03 : wM25_03.all nodesWheelB = true := by decide +kernel

theorem ok_m25All : m25All.all nodesWheelB = true := by
  unfold m25All
  simp only [List.all_append, ok_m25_00, ok_m25_01, ok_m25_02, ok_m25_03]
  rfl

theorem ok_mxAll : mxAll.all nodesWheelB = true := by decide +kernel

end Kepler.LP.StaticBridge.NodesS7.M25Mx
