/-
  Kepler/Graphs/GoodList/GoodListShardQuad — Zero-Mathlib `goodListBK` kernel shard for `QuadData` (200-graph batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.Quad

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadBK_00 : (QuadData.take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadBK_01 : ((QuadData.drop 200).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadBK_02 : ((QuadData.drop 400).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadBK_03 : ((QuadData.drop 600).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadBK_04 : ((QuadData.drop 800).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadBK_05 : ((QuadData.drop 1000).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadBK_06 : (QuadData.drop 1200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

theorem goodListQuadBK : QuadData.all goodListBK = true :=
  all_of_take_drop_fn goodListQuadBK_00 (all_drop_of_split goodListQuadBK_01 (all_drop_of_split goodListQuadBK_02 (all_drop_of_split goodListQuadBK_03 (all_drop_of_split goodListQuadBK_04 (all_drop_of_split goodListQuadBK_05 goodListQuadBK_06)))))

end Kepler.Assembly
