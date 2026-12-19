/-
  Kepler/Graphs/GoodList/GoodListShardPentC03 — Zero-Mathlib `goodListBK` kernel shard for `PentChunks.chunk03` (200-graph batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.PentChunks.Chunk03

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC03BK_00 : (PentChunks.chunk03.take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC03BK_01 : ((PentChunks.chunk03.drop 200).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC03BK_02 : ((PentChunks.chunk03.drop 400).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC03BK_03 : ((PentChunks.chunk03.drop 600).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC03BK_04 : ((PentChunks.chunk03.drop 800).take 200).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC03BK_05 : (PentChunks.chunk03.drop 1000).all goodListBK = true := by
  rw [← allGoodListBK_eq_all]; decide +kernel

theorem goodListPentC03BK : PentChunks.chunk03.all goodListBK = true :=
  all_of_take_drop_fn goodListPentC03BK_00 (all_drop_of_split goodListPentC03BK_01 (all_drop_of_split goodListPentC03BK_02 (all_drop_of_split goodListPentC03BK_03 (all_drop_of_split goodListPentC03BK_04 goodListPentC03BK_05))))

end Kepler.Assembly
