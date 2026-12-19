/-
  Kepler/Graphs/GoodList/GoodListShardPentC13 — Zero-Mathlib `goodListBK` kernel shard for `PentChunks.chunk13` (200-graph batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.PentChunks.Chunk13

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC13BK_00 : (PentChunks.chunk13.take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC13BK_01 : ((PentChunks.chunk13.drop 200).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC13BK_02 : ((PentChunks.chunk13.drop 400).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC13BK_03 : ((PentChunks.chunk13.drop 600).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC13BK_04 : ((PentChunks.chunk13.drop 800).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC13BK_05 : (PentChunks.chunk13.drop 1000).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

theorem goodListPentC13BK : PentChunks.chunk13.all goodListBK = true :=
  all_of_take_drop_fn goodListPentC13BK_00 (all_drop_of_split goodListPentC13BK_01 (all_drop_of_split goodListPentC13BK_02 (all_drop_of_split goodListPentC13BK_03 (all_drop_of_split goodListPentC13BK_04 goodListPentC13BK_05))))

end Kepler.Assembly
