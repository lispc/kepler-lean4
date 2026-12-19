/-
  Kepler/Graphs/GoodList/GoodListShardPentC09 — Zero-Mathlib `goodListBK` kernel shard for `PentChunks.chunk09` (200-graph batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.PentChunks.Chunk09

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC09BK_00 : (PentChunks.chunk09.take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC09BK_01 : ((PentChunks.chunk09.drop 200).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC09BK_02 : ((PentChunks.chunk09.drop 400).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC09BK_03 : ((PentChunks.chunk09.drop 600).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC09BK_04 : ((PentChunks.chunk09.drop 800).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC09BK_05 : (PentChunks.chunk09.drop 1000).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

theorem goodListPentC09BK : PentChunks.chunk09.all goodListBK = true :=
  all_of_take_drop_fn goodListPentC09BK_00 (all_drop_of_split goodListPentC09BK_01 (all_drop_of_split goodListPentC09BK_02 (all_drop_of_split goodListPentC09BK_03 (all_drop_of_split goodListPentC09BK_04 goodListPentC09BK_05))))

end Kepler.Assembly
