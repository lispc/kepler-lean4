/-
  Kepler/Graphs/GoodList/GoodListShardPentC04 — Zero-Mathlib `goodListBK` kernel shard for `PentChunks.chunk04` (200-graph batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.PentChunks.Chunk04

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04BK_00 : (PentChunks.chunk04.take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04BK_01 : ((PentChunks.chunk04.drop 200).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04BK_02 : ((PentChunks.chunk04.drop 400).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04BK_03 : ((PentChunks.chunk04.drop 600).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04BK_04 : ((PentChunks.chunk04.drop 800).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04BK_05 : (PentChunks.chunk04.drop 1000).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

theorem goodListPentC04BK : PentChunks.chunk04.all goodListBK = true :=
  all_of_take_drop_fn goodListPentC04BK_00 (all_drop_of_split goodListPentC04BK_01 (all_drop_of_split goodListPentC04BK_02 (all_drop_of_split goodListPentC04BK_03 (all_drop_of_split goodListPentC04BK_04 goodListPentC04BK_05))))

end Kepler.Assembly
