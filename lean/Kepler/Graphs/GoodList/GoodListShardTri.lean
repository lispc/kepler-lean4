/-
  Kepler/Graphs/GoodList/GoodListShardTri — Zero-Mathlib `goodListBK` kernel shard for `TriData` (9 graphs).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.ArchiveData.Tri

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListTriBK_00 : allGoodListBK TriData = true := by
  decide +kernel

theorem goodListTriBK : TriData.all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; exact goodListTriBK_00

end Kepler.Assembly
