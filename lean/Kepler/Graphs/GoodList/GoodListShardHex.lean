/-
  Kepler/Graphs/GoodList/GoodListShardHex — Zero-Mathlib `goodListBK` kernel shard for `HexData` (200-graph batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.Hex

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexBK_00 : (HexData.take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexBK_01 : ((HexData.drop 200).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexBK_02 : ((HexData.drop 400).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexBK_03 : ((HexData.drop 600).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexBK_04 : ((HexData.drop 800).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexBK_05 : ((HexData.drop 1000).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexBK_06 : ((HexData.drop 1200).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexBK_07 : ((HexData.drop 1400).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexBK_08 : ((HexData.drop 1600).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexBK_09 : ((HexData.drop 1800).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexBK_10 : ((HexData.drop 2000).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexBK_11 : (HexData.drop 2200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

theorem goodListHexBK : HexData.all goodListBK = true :=
  all_of_take_drop_fn goodListHexBK_00 (all_drop_of_split goodListHexBK_01 (all_drop_of_split goodListHexBK_02 (all_drop_of_split goodListHexBK_03 (all_drop_of_split goodListHexBK_04 (all_drop_of_split goodListHexBK_05 (all_drop_of_split goodListHexBK_06 (all_drop_of_split goodListHexBK_07 (all_drop_of_split goodListHexBK_08 (all_drop_of_split goodListHexBK_09 (all_drop_of_split goodListHexBK_10 goodListHexBK_11))))))))))

end Kepler.Assembly
