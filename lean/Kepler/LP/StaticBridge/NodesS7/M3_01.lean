module

public import Kepler.LP.StaticBridge.NodesS7.Base
public import Kepler.LP.DenseCore.Fleet.S7ListsA

@[expose] public section

set_option Elab.async false

namespace Kepler.LP.StaticBridge.NodesS7.M3_01

open Kepler.Text.LP.DenseCore.Fleet.S7ListsA (wM3_01)

theorem ok : wM3_01.all nodesWheelB = true := by decide +kernel

end Kepler.LP.StaticBridge.NodesS7.M3_01
