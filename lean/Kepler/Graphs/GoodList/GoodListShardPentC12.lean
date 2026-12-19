/-
  Kepler/Graphs/GoodList/GoodListShardPentC12 — Zero-Mathlib `goodListBK` kernel shard for `PentChunks.chunk12` (200-graph batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.PentChunks.Chunk12

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC12BK_00 : (PentChunks.chunk12.take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC12BK_01 : ((PentChunks.chunk12.drop 200).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC12BK_02 : ((PentChunks.chunk12.drop 400).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC12BK_03 : ((PentChunks.chunk12.drop 600).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC12BK_04 : ((PentChunks.chunk12.drop 800).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC12BK_05 : (PentChunks.chunk12.drop 1000).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

theorem goodListPentC12BK : PentChunks.chunk12.all goodListBK = true :=
  all_of_take_drop_fn goodListPentC12BK_00 (all_drop_of_split goodListPentC12BK_01 (all_drop_of_split goodListPentC12BK_02 (all_drop_of_split goodListPentC12BK_03 (all_drop_of_split goodListPentC12BK_04 goodListPentC12BK_05))))

end Kepler.Assembly
