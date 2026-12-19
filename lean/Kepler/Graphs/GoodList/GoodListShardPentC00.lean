/-
  Kepler/Graphs/GoodList/GoodListShardPentC00 — Zero-Mathlib `goodListBK` kernel shard for `PentChunks.chunk00` (200-graph batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.PentChunks.Chunk00

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00BK_00 : (PentChunks.chunk00.take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00BK_01 : ((PentChunks.chunk00.drop 200).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00BK_02 : ((PentChunks.chunk00.drop 400).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00BK_03 : ((PentChunks.chunk00.drop 600).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00BK_04 : ((PentChunks.chunk00.drop 800).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00BK_05 : (PentChunks.chunk00.drop 1000).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

theorem goodListPentC00BK : PentChunks.chunk00.all goodListBK = true :=
  all_of_take_drop_fn goodListPentC00BK_00 (all_drop_of_split goodListPentC00BK_01 (all_drop_of_split goodListPentC00BK_02 (all_drop_of_split goodListPentC00BK_03 (all_drop_of_split goodListPentC00BK_04 goodListPentC00BK_05))))

end Kepler.Assembly
