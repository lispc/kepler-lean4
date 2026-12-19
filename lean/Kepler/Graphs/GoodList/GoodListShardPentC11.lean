/-
  Kepler/Graphs/GoodList/GoodListShardPentC11 — Zero-Mathlib `goodListBK` kernel shard for `PentChunks.chunk11` (200-graph batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.PentChunks.Chunk11

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC11BK_00 : (PentChunks.chunk11.take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC11BK_01 : ((PentChunks.chunk11.drop 200).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC11BK_02 : ((PentChunks.chunk11.drop 400).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC11BK_03 : ((PentChunks.chunk11.drop 600).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC11BK_04 : ((PentChunks.chunk11.drop 800).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC11BK_05 : (PentChunks.chunk11.drop 1000).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

theorem goodListPentC11BK : PentChunks.chunk11.all goodListBK = true :=
  all_of_take_drop_fn goodListPentC11BK_00 (all_drop_of_split goodListPentC11BK_01 (all_drop_of_split goodListPentC11BK_02 (all_drop_of_split goodListPentC11BK_03 (all_drop_of_split goodListPentC11BK_04 goodListPentC11BK_05))))

end Kepler.Assembly
