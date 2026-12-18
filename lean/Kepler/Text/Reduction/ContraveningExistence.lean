module

public import Kepler.Text.Reduction.SurroundedECTC

@[expose] public section

/-!
# Existence of a Contravening Packing (`FNJLBXS` & `FCDJDOT`)

Proves Flyspeck `FNJLBXS` (`FNJLBXS-compiled.hl:1324-1537`) and `FCDJDOT`
(`fcdjdot`, `FNJLBXS-compiled.hl:1766`): if there exists a packing
`W ⊆ ballAnnulus` with `scriptL W > 12`, then (assuming `PackIneqDefA`)
there exists a `Contravening` packing `V`.
-/

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

namespace Kepler.Assembly

/-! ## 1. Lexicographic Order-Statistic Normalization (`FNJLBXS`) -/

section
variable {k : ℕ}

private noncomputable def fnxFinSup (s : Finset (Fin k)) (d : Fin k → ℝ) : ℝ :=
  if hs : s.Nonempty then s.sup' hs d else 0

private theorem fnxContSup' {ι X : Type*} [TopologicalSpace X] (P : Finset ι) :
    ∀ (h : P.Nonempty) (g : ι → X → ℝ), (∀ i, Continuous (g i)) →
      Continuous (fun x => P.sup' h (fun i => g i x)) := by
  classical
  induction P using Finset.cons_induction_on with
  | empty => intro h; exact absurd h (by simp)
  | @cons a P hpa ih =>
    intro h g hg
    rcases P.eq_empty_or_nonempty with rfl | hPne
    · simpa using hg a
    · exact ((hg a).max (ih hPne g hg)).congr fun x => (Finset.sup'_cons hPne (fun i => g i x)).symm

private theorem fnxContInf' {ι X : Type*} [TopologicalSpace X] (P : Finset ι) :
    ∀ (h : P.Nonempty) (g : ι → X → ℝ), (∀ i, Continuous (g i)) →
      Continuous (fun x => P.inf' h (fun i => g i x)) := by
  classical
  induction P using Finset.cons_induction_on with
  | empty => intro h; exact absurd h (by simp)
  | @cons a P hpa ih =>
    intro h g hg
    rcases P.eq_empty_or_nonempty with rfl | hPne
    · simpa using hg a
    · exact ((hg a).min (ih hPne g hg)).congr fun x => (Finset.inf'_cons hPne (fun i => g i x)).symm

private theorem fnxFinSupCont (s : Finset (Fin k)) :
    Continuous (fun d : Fin k → ℝ => fnxFinSup s d) := by
  unfold fnxFinSup
  split_ifs with hs
  · exact fnxContSup' s hs (fun i (d : Fin k → ℝ) => d i) continuous_apply
  · exact continuous_const

/-- 阶次统计量：`d` 的第 `j` 小值 = 各 `j+1` 元子集最大值的最小值。 -/
private noncomputable def fnxOrdStat (j : ℕ) (d : Fin k → ℝ) : ℝ :=
  if h : ((Finset.univ : Finset (Fin k)).powersetCard (j + 1)).Nonempty then
    (Finset.univ.powersetCard (j + 1)).inf' h (fun s => fnxFinSup s d)
  else 0

private theorem fnxOrdStatNonempty {j : ℕ} (hj : j < k) :
    ((Finset.univ : Finset (Fin k)).powersetCard (j + 1)).Nonempty :=
  Finset.powersetCard_nonempty.mpr (by simpa using hj)

private theorem fnxOrdStatCont (j : ℕ) :
    Continuous (fun d : Fin k → ℝ => fnxOrdStat j d) := by
  unfold fnxOrdStat
  split_ifs with h
  · exact fnxContInf' _ h (fun s d => fnxFinSup s d) fnxFinSupCont
  · exact continuous_const

/-- Master 刻画：第 `j` 小值 ≤ t ⟺ 至少 `j+1` 项 ≤ t。 -/
private theorem fnxOrdStatLeIff {j : ℕ} (hj : j < k) (d : Fin k → ℝ) (t : ℝ) :
    fnxOrdStat j d ≤ t ↔ j + 1 ≤ (Finset.univ.filter (fun i => d i ≤ t)).card := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have hall : ∀ S ∈ Finset.univ.powersetCard (j + 1), t < fnxFinSup S d := by
      intro S hS
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
      have hex : ∃ i ∈ S, t < d i := by
        by_contra hcon2
        push Not at hcon2
        have hcard := Finset.card_le_card
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcon2 i hi⟩ :
            S ⊆ Finset.univ.filter (fun i => d i ≤ t))
        omega
      obtain ⟨i, hi, hlt⟩ := hex
      exact hlt.trans_le (by
        have hSne : S.Nonempty := ⟨i, hi⟩
        simp only [fnxFinSup, hSne, ↓reduceDIte]
        exact Finset.le_sup' d hi)
    have hgt : t < fnxOrdStat j d := by
      have hne := fnxOrdStatNonempty hj
      simp only [fnxOrdStat, hne, ↓reduceDIte]
      exact (Finset.lt_inf'_iff _).mpr hall
    linarith
  · intro h
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    calc fnxOrdStat j d ≤ fnxFinSup S d := by
          have hne := fnxOrdStatNonempty hj
          simp only [fnxOrdStat, hne, ↓reduceDIte]
          exact Finset.inf'_le (fun s => fnxFinSup s d)
            (Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.subset_univ _), hScard⟩)
      _ ≤ t := by
          simp only [fnxFinSup, hSne, ↓reduceDIte]
          exact Finset.sup'_le hSne d fun i hi => (Finset.mem_filter.mp (hSsub hi)).2

private theorem fnxOrdStatEqOfCount {j : ℕ} (hj : j < k) {d₁ d₂ : Fin k → ℝ}
    (h : ∀ t, (j + 1 ≤ (Finset.univ.filter (fun i => d₁ i ≤ t)).card ↔
      j + 1 ≤ (Finset.univ.filter (fun i => d₂ i ≤ t)).card)) :
    fnxOrdStat j d₁ = fnxOrdStat j d₂ :=
  le_antisymm
    ((fnxOrdStatLeIff hj d₁ _).2 ((h _).2 ((fnxOrdStatLeIff hj d₂ _).1 le_rfl)))
    ((fnxOrdStatLeIff hj d₂ _).2 ((h _).1 ((fnxOrdStatLeIff hj d₁ _).1 le_rfl)))

/-- 最近邻距离。 -/
private noncomputable def fnxNnDist {k : ℕ} (f : Fin k → V3) (i : Fin k) : ℝ :=
  if h : (Finset.univ.erase i).Nonempty then
    (Finset.univ.erase i).inf' h (fun j => dist (f i) (f j))
  else 0

private theorem fnxNnDistLe {k : ℕ} {f : Fin k → V3} {i : Fin k} {t : ℝ}
    (h : ∃ j₀, j₀ ≠ i ∧ dist (f i) (f j₀) ≤ t) : fnxNnDist f i ≤ t := by
  obtain ⟨j₀, hj₀, hle⟩ := h
  have hj₀m : j₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩
  have hne : (Finset.univ.erase i).Nonempty := ⟨j₀, hj₀m⟩
  simp only [fnxNnDist, hne, ↓reduceDIte]
  exact (Finset.inf'_le (fun j => dist (f i) (f j)) hj₀m).trans hle

private theorem fnxNnDistGe {k : ℕ} {f : Fin k → V3} {i : Fin k} {t : ℝ}
    (hne : (Finset.univ.erase i).Nonempty) (h : ∀ j, j ≠ i → t ≤ dist (f i) (f j)) :
    t ≤ fnxNnDist f i := by
  simp only [fnxNnDist, hne, ↓reduceDIte]
  exact Finset.le_inf' hne _ fun j hj => h j (Finset.ne_of_mem_erase hj)

private theorem fnxNnDistAttained {k : ℕ} {f : Fin k → V3} {i : Fin k}
    (hne : (Finset.univ.erase i).Nonempty) :
    ∃ j₀, j₀ ≠ i ∧ dist (f i) (f j₀) = fnxNnDist f i := by
  obtain ⟨x, hx, hxg⟩ := Finset.exists_mem_eq_inf' hne (fun j => dist (f i) (f j))
  refine ⟨x, Finset.ne_of_mem_erase hx, ?_⟩
  simp only [fnxNnDist, hne, ↓reduceDIte]
  exact hxg.symm

private theorem fnxUpdNnDistLe {k : ℕ} {f : Fin k → V3} {r : Fin k} {u : V3} {i : Fin k}
    {t : ℝ} (hir : i ≠ r) (h : ∃ j₀, j₀ ≠ i ∧ j₀ ≠ r ∧ dist (f i) (f j₀) ≤ t) :
    fnxNnDist (Function.update f r u) i ≤ t := by
  obtain ⟨j₀, hji, hjr, hle⟩ := h
  exact fnxNnDistLe ⟨j₀, hji, by rwa [Function.update_of_ne hir, Function.update_of_ne hjr]⟩

private theorem fnxNnDistCont {k : ℕ} (i : Fin k) :
    Continuous (fun f : Fin k → V3 => fnxNnDist f i) := by
  unfold fnxNnDist
  split_ifs with h
  · exact fnxContInf' _ h (fun j (f : Fin k → V3) => dist (f i) (f j))
      fun j => (continuous_apply i).dist (continuous_apply j)
  · exact continuous_const

/-- 链集：`C 0 = R`，`C (j+1) = C j ∩ argmax (c j) (C j)`。 -/
private noncomputable def fnxChain {k : ℕ} (R : Set (Fin k → V3))
    (c : ℕ → (Fin k → V3) → ℝ) : ℕ → Set (Fin k → V3)
  | 0 => R
  | j + 1 => {x | x ∈ fnxChain R c j ∧ ∀ y ∈ fnxChain R c j, c j y ≤ c j x}

private theorem fnxChainSubOfLe {k : ℕ} {R : Set (Fin k → V3)} {c : ℕ → (Fin k → V3) → ℝ} :
    ∀ j m, m ≤ j → fnxChain R c j ⊆ fnxChain R c m := by
  intro j
  induction j with
  | zero => intro m hm x hx; cases hm; exact hx
  | succ j ih =>
    intro m hm x hx
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · exact hx
    · exact ih m (Nat.le_of_lt_succ hlt) hx.1

private theorem fnxChainProps {k : ℕ} {R : Set (Fin k → V3)} {c : ℕ → (Fin k → V3) → ℝ}
    (hR : IsCompact R) (hRne : R.Nonempty) (hc : ∀ j, Continuous (c j)) (j : ℕ) :
    (fnxChain R c j).Nonempty ∧ IsCompact (fnxChain R c j) := by
  induction j with
  | zero => exact ⟨hRne, hR⟩
  | succ j ih =>
    obtain ⟨hne, hcpt⟩ := ih
    obtain ⟨x, hx, hxmax⟩ := hcpt.exists_isMaxOn hne (hc j).continuousOn
    refine ⟨⟨x, hx, hxmax⟩, ?_⟩
    have hclosed : IsClosed (fnxChain R c (j + 1)) := by
      have heq : fnxChain R c (j + 1)
          = fnxChain R c j ∩ ⋂ y ∈ fnxChain R c j, (c j) ⁻¹' Set.Ici (c j y) := by
        ext z
        simp only [fnxChain, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici]
        rfl
      rw [heq]
      exact hcpt.isClosed.inter
        (isClosed_iInter fun y => isClosed_iInter fun _ => (isClosed_Ici (a := c j y)).preimage (hc j))
    exact hcpt.of_isClosed_subset hclosed fun _ hz => hz.1

private theorem fnxPairEnds {a b x y : V3} (hab : ({a, b} : Set V3) = {x, y})
    (hne : a ≠ b) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hx : x ∈ ({a, b} : Set V3) := hab ▸ (by simp : x ∈ ({x, y} : Set V3))
  have hy : y ∈ ({a, b} : Set V3) := hab ▸ (by simp : y ∈ ({x, y} : Set V3))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hmem : b ∈ ({x, y} : Set V3) := hab ▸ (by simp : b ∈ ({a, b} : Set V3))
    rw [hx, hy] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hmem
    exact absurd hmem.symm hne
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · have hmem : a ∈ ({x, y} : Set V3) := hab ▸ (by simp : a ∈ ({a, b} : Set V3))
    rw [hx, hy] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hmem
    exact absurd hmem hne

end

/-- 余量存在（HOL `FNJLBXS:1411` `e_cond` 的指标形式）。 -/
private theorem fnxMarginExists {k : ℕ} (xst : Fin k → V3) (r : Fin k) (dy : ℝ)
    (hdy : ∀ j : Fin k, j ≠ r → dy ≤ dist (xst j) (xst r)) :
    ∃ e : ℝ, 0 < e ∧ ∀ i : Fin k, i ≠ r → dist (xst i) (xst r) ≠ dy →
      dy + e ≤ dist (xst i) (xst r) := by
  let S := (Finset.univ : Finset (Fin k)).filter fun j => j ≠ r ∧ dist (xst j) (xst r) ≠ dy
  let D := S.image fun j => dist (xst j) (xst r) - dy
  by_cases hE : D.Nonempty
  · refine ⟨D.min' hE, ?_, ?_⟩
    · obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem D hE)
      obtain ⟨-, hjr, hne⟩ := Finset.mem_filter.mp hj
      have hlt : dy < dist (xst j) (xst r) := lt_of_le_of_ne (hdy j hjr) hne.symm
      linarith
    · intro i hir hdne
      have hmem : dist (xst i) (xst r) - dy ∈ D :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hir, hdne⟩, rfl⟩
      linarith [Finset.min'_le D _ hmem]
  · refine ⟨1, one_pos, fun i hir hdne => ?_⟩
    exact (hE ⟨dist (xst i) (xst r) - dy,
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hir, hdne⟩, rfl⟩⟩).elim

/-! ### Main Normalization Theorem (`fnjlbxsCore`) and `fcdjdot` -/

private theorem fnjlbxsCore {V : Set V3} (hpack : Packing V) (hsub : V ⊆ ballAnnulus) :
    ∃ W : Set V3, ∃ φ : V3 → V3, Set.BijOn φ V W ∧ Packing W ∧ W ⊆ ballAnnulus ∧
      (∀ v ∈ V, ‖v‖ = ‖φ v‖) ∧
      ∀ w ∈ W, setOfEdge w W (ESTD W) = ∅ ∨ surroundedNode W (ESTD W) w := by
  classical
  have hfin : V.Finite := packingFiniteOfBallAnnulus hpack hsub
  by_cases hk0 : V.ncard = 0
  · obtain rfl : V = ∅ := (Set.ncard_eq_zero (s := V) (hs := hfin)).mp hk0
    exact ⟨∅, id, ⟨fun _ hx => hx.elim, fun _ _ _ _ h => h, fun _ hx => hx.elim⟩,
      fun _ ha _ _ _ => ha.elim, fun _ hx => hx.elim, fun _ hv => hv.elim, fun _ hw => hw.elim⟩
  by_cases hk1 : V.ncard = 1
  · obtain ⟨v, hV⟩ := (Set.ncard_eq_one (s := V)).mp hk1
    refine ⟨V, id, Set.bijOn_id V, hpack, hsub, fun _ _ => rfl, fun w _ => Or.inl ?_⟩
    refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨⟨a, b, _, haV, hbV, hne, _⟩, _⟩ => ?_
    rw [hV] at haV hbV
    exact hne (haV.trans hbV.symm)
  have hk2 : 2 ≤ V.ncard := by omega
  set k := V.ncard
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨enum, henumrange, henuminj, -⟩ := packingConfigEnumerate hpack hsub rfl
  set R : Set (Fin k → V3) :=
    {f | (∀ i, f i ∈ ballAnnulus) ∧ (∀ i j, i ≠ j → 2 ≤ dist (f i) (f j)) ∧
      ∃ σ : Equiv.Perm (Fin k), ∀ i, ‖f (σ i)‖ = ‖enum i‖}
  have hRsub : R ⊆ {f : Fin k → V3 | (∀ i, f i ∈ ballAnnulus) ∧
      ∀ i j, i ≠ j → 2 ≤ dist (f i) (f j)} := fun f hf => ⟨hf.1, hf.2.1⟩
  have hRclosed : IsClosed R := by
    have heq : R = {f : Fin k → V3 | (∀ i, f i ∈ ballAnnulus) ∧
        ∀ i j, i ≠ j → 2 ≤ dist (f i) (f j)} ∩
        ⋃ σ ∈ (Set.univ : Set (Equiv.Perm (Fin k))),
          {f : Fin k → V3 | ∀ i, ‖f (σ i)‖ = ‖enum i‖} := by
      ext f; simp [R, and_assoc]
    have hbij : ∀ σ : Equiv.Perm (Fin k),
        IsClosed {f : Fin k → V3 | ∀ i, ‖f (σ i)‖ = ‖enum i‖} := fun σ => by
      have heq2 : {f : Fin k → V3 | ∀ i, ‖f (σ i)‖ = ‖enum i‖} =
          ⋂ i : Fin k, (fun f : Fin k → V3 => ‖f (σ i)‖) ⁻¹' {‖enum i‖} := by
        ext f; simp
      rw [heq2]
      exact isClosed_iInter fun i =>
        isClosed_singleton.preimage (continuous_norm.comp (continuous_apply (σ i)))
    rw [heq]
    exact (packingConfigCompact k).isClosed.inter
      ((Set.finite_univ (α := Equiv.Perm (Fin k))).isClosed_biUnion fun σ _ => hbij σ)
  have hRcpt : IsCompact R := (packingConfigCompact k).of_isClosed_subset hRclosed hRsub
  have hRne : R.Nonempty := by
    have hmem : ∀ i, enum i ∈ V := fun i => henumrange ▸ Set.mem_range_self i
    exact ⟨enum, fun i => hsub (hmem i),
      fun i j hij => hpack.dist_ge_two (hmem i) (hmem j) fun h => hij (henuminj h),
      ⟨Equiv.refl (Fin k), fun _ => rfl⟩⟩
  set c : ℕ → (Fin k → V3) → ℝ := fun j f => fnxOrdStat j (fun i => fnxNnDist f i)
  have hcd : ∀ j, Continuous (c j) := fun j =>
    (fnxOrdStatCont j).comp (continuous_pi fun i => fnxNnDistCont i)
  obtain ⟨⟨xst, hxst⟩, _⟩ := fnxChainProps hRcpt hRne hcd k
  obtain ⟨hann, hpair, σ, hnorm⟩ := fnxChainSubOfLe k 0 (Nat.zero_le _) hxst
  have hxinj : Function.Injective xst := fun i j hij => by
    by_contra hne
    have h2 := hpair i j hne
    rw [hij, dist_self] at h2
    norm_num at h2
  have hWpack : Packing (Set.range xst) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hd
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact absurd hd (not_lt.2 (hpair i j hij))
  have hWsub : Set.range xst ⊆ ballAnnulus := by rintro _ ⟨i, rfl⟩; exact hann i
  have hWne : Set.range xst ≠ ∅ := by
    intro hcon
    have hw : xst ⟨0, by omega⟩ ∈ Set.range xst := Set.mem_range_self _
    rw [hcon] at hw; exact hw
  refine ⟨Set.range xst, fun v => xst (σ (Function.invFun enum v)), ?_, hWpack, hWsub, ?_, ?_⟩
  · refine ⟨fun _ _ => Set.mem_range_self _, ?_, ?_⟩
    · intro u hu v hv huv
      have h2 : Function.invFun enum u = Function.invFun enum v :=
        σ.injective (hxinj huv)
      rw [← henumrange] at hu hv
      calc u = enum (Function.invFun enum u) := (Function.invFun_eq (Set.mem_range.mp hu)).symm
        _ = enum (Function.invFun enum v) := by rw [h2]
        _ = v := Function.invFun_eq (Set.mem_range.mp hv)
    · rintro _ ⟨i, rfl⟩
      refine ⟨enum (σ.symm i), henumrange ▸ Set.mem_range_self _, ?_⟩
      have hinv : Function.invFun enum (enum (σ.symm i)) = σ.symm i :=
        henuminj (Function.invFun_eq ⟨σ.symm i, rfl⟩)
      change xst (σ (Function.invFun enum (enum (σ.symm i)))) = xst i
      rw [hinv, Equiv.apply_symm_apply]
  · intro v hv
    rw [← henumrange] at hv
    have hv' : enum (Function.invFun enum v) = v := Function.invFun_eq (Set.mem_range.mp hv)
    calc ‖v‖ = ‖enum (Function.invFun enum v)‖ := by rw [hv']
      _ = ‖xst (σ (Function.invFun enum v))‖ := (hnorm _).symm
  · rintro _ ⟨r, rfl⟩
    by_cases hiso : setOfEdge (xst r) (Set.range xst) (ESTD (Set.range xst)) = ∅
    · exact Or.inl hiso
    by_cases hsurr : surroundedNode (Set.range xst) (ESTD (Set.range xst)) (xst r)
    · exact Or.inr hsurr
    exfalso
    set W : Set V3 := Set.range xst
    have hfanW' : FAN 0 W (ESTD W) := ContraFan.contraveningFanTl W hWpack hWsub hWne
    obtain ⟨nrm, hn0, hydot, hwnle⟩ :=
      notSurroundedImpOnOneSideOfPlane hfanW' (Set.mem_range_self r) hiso hsurr
    set S : Set V3 := setOfEdge (xst r) W (ESTD W)
    have hEstDMem : ∀ z ∈ W, xst r ≠ z → dist z (xst r) ≤ 2 * h0 → z ∈ S :=
      fun z hzW hzne hdle => ⟨⟨xst r, z, rfl, Set.mem_range_self r, hzW, hzne, by rwa [dist_comm]⟩, hzW⟩
    have hSsub : ∀ z ∈ S, z ∈ W ∧ z ≠ xst r ∧ dist z (xst r) ≤ 2 * h0 := by
      rintro z ⟨⟨a, b, hab, _, _, hne, hd⟩, hzW⟩
      refine ⟨hzW, ?_, ?_⟩
      · rcases fnxPairEnds (x := xst r) (y := z) hab.symm hne with ⟨hzc, hvc⟩ | ⟨hzc, hvc⟩
        · exact fun h => hne ((hzc.symm.trans h.symm).trans hvc)
        · exact fun h => hne.symm ((hzc.symm.trans h.symm).trans hvc)
      · rcases fnxPairEnds (x := xst r) (y := z) hab.symm hne with ⟨hzc, hvc⟩ | ⟨hzc, hvc⟩
        · rw [hvc, hzc, dist_comm b a]; exact hd
        · rw [hvc, hzc]; exact hd
    have hSip : ∀ z ∈ S, inner ℝ z nrm ≤ 0 ∧ (0 : ℝ) < inner ℝ z (xst r) := fun z hz => by
      obtain ⟨hzW, -, hdle⟩ := hSsub z hz
      exact ⟨hwnle z hz, ContraFan.dot_pos_lemma (hWsub hzW) (hann r) hdle⟩
    have hneEr : ∀ i : Fin k, (Finset.univ.erase i).Nonempty := fun i => by
      by_cases hi0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr
          ⟨fun hc => by have h : (1 : ℕ) = Fin.val i := congrArg Fin.val hc; omega, Finset.mem_univ _⟩⟩
      · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr
          ⟨fun hc => by have h : (0 : ℕ) = Fin.val i := congrArg Fin.val hc; omega, Finset.mem_univ _⟩⟩
    set dy : ℝ := fnxNnDist xst r
    have hdyh0 : dy ≤ 2 * h0 := by
      obtain ⟨z, ⟨⟨a, b, hab, _, _, hne, hd⟩, hzW⟩⟩ := Set.ne_empty_iff_nonempty.mp hiso
      have hzne : z ≠ xst r := by
        rcases fnxPairEnds (x := xst r) (y := z) hab.symm hne with ⟨hzc, hvc⟩ | ⟨hzc, hvc⟩
        · exact fun h => hne ((hzc.symm.trans h.symm).trans hvc)
        · exact fun h => hne.symm ((hzc.symm.trans h.symm).trans hvc)
      obtain ⟨j₀, rfl⟩ := hzW
      have j₀ne : j₀ ≠ r := fun hc => hzne (by rw [hc])
      have hdle : dist (xst r) (xst j₀) ≤ 2 * h0 := by
        rcases fnxPairEnds (x := xst r) (y := xst j₀) hab.symm hne with ⟨hzc, hvc⟩ | ⟨hzc, hvc⟩
        · rw [hzc, hvc]; exact hd
        · rw [hzc, hvc, dist_comm b a]; exact hd
      exact (fnxNnDistLe ⟨j₀, j₀ne, le_rfl⟩).trans hdle
    have hdyGe2 : (2 : ℝ) ≤ dy := fnxNnDistGe (hneEr r) fun j hj => hpair r j hj.symm
    obtain ⟨e, he0, hem⟩ := fnxMarginExists xst r dy fun j hj =>
      fnxNnDistLe ⟨j, hj, by rw [dist_comm]⟩
    obtain ⟨u, hunorm, haway, hdur⟩ := perturbationLemma e he0 hn0 hydot S hSip
    have hK : ∀ i, i ≠ r → dy < dist (xst i) u := by
      intro i hir
      by_cases hiD : dist (xst i) (xst r) = dy
      · have hiS := hEstDMem (xst i) (Set.mem_range_self i) (fun h => hir (hxinj h.symm))
          (hiD ▸ hdyh0)
        have h1 := haway (xst i) hiS
        rwa [dist_comm (xst r) (xst i), hiD, dist_comm u (xst i)] at h1
      · have hm := hem i hir hiD
        have htri := dist_triangle (xst i) u (xst r)
        have hdur' : dist u (xst r) < e := by rwa [dist_comm]
        linarith
    have hPa : dy < fnxNnDist (Function.update xst r u) r := by
      obtain ⟨j₀, hj₀r, hd0⟩ := fnxNnDistAttained (f := Function.update xst r u) (i := r) (hneEr r)
      rw [Function.update_self, Function.update_of_ne hj₀r, dist_comm u (xst j₀)] at hd0
      exact hd0 ▸ hK j₀ hj₀r
    have hD : ∀ i : Fin k, i ≠ r → dy < fnxNnDist xst i →
        dy < fnxNnDist (Function.update xst r u) i := by
      intro i hir hgt
      by_contra hcon
      push Not at hcon
      obtain ⟨j₀, hj₀i, hd0⟩ := fnxNnDistAttained (f := Function.update xst r u) (i := i) (hneEr i)
      rcases eq_or_ne j₀ r with rfl | hj₀r
      · rw [Function.update_of_ne hir, Function.update_self] at hd0
        exact absurd (hK i hir) (not_lt.mpr (hd0 ▸ hcon))
      · rw [Function.update_of_ne hir, Function.update_of_ne hj₀r] at hd0
        have hle := fnxNnDistLe (f := xst) (i := i) (t := dist (xst i) (xst j₀)) ⟨j₀, hj₀i, le_rfl⟩
        linarith
    have hfpAnn : ∀ i, Function.update xst r u i ∈ ballAnnulus := fun i => by
      by_cases hir : i = r
      · subst hir; rw [Function.update_self]
        have hv := hann i
        simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
          dist_zero_right] at hv ⊢
        rwa [hunorm]
      · rw [Function.update_of_ne hir]; exact hann i
    have hfpPair : ∀ i j : Fin k, i ≠ j →
        2 ≤ dist (Function.update xst r u i) (Function.update xst r u j) := by
      intro i j hij
      by_cases hir : i = r
      · have hjr : j ≠ r := fun hc => hij (hir.trans hc.symm)
        rw [hir, Function.update_self, Function.update_of_ne hjr, dist_comm u (xst j)]
        exact hdyGe2.trans (hK j hjr).le
      · by_cases hjr : j = r
        · rw [Function.update_of_ne hir, hjr, Function.update_self]
          exact hdyGe2.trans (hK i hir).le
        · rw [Function.update_of_ne hir, Function.update_of_ne hjr]
          exact hpair i j hij
    have hfpR : Function.update xst r u ∈ R :=
      ⟨hfpAnn, hfpPair, σ, fun i => by
        by_cases hir : σ i = r
        · rw [hir, Function.update_self, hunorm]; exact hir ▸ hnorm i
        · rw [Function.update_of_ne hir]; exact hnorm i⟩
    have hfrnotin : r ∉ Finset.univ.filter
        (fun i => fnxNnDist (Function.update xst r u) i ≤ dy) := fun hmem => by
      linarith [(Finset.mem_filter.mp hmem).2]
    set n0 : ℕ := (Finset.univ.filter
      (fun i => fnxNnDist (Function.update xst r u) i ≤ dy)).card with hn0def
    have hn0lt : n0 < k := by
      have hsub : Finset.univ.filter (fun i => fnxNnDist (Function.update xst r u) i ≤ dy)
          ⊆ Finset.univ.erase r := fun i hi =>
        Finset.mem_erase.mpr ⟨fun hc => hfrnotin (hc ▸ hi), Finset.mem_univ i⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_of_mem (Finset.mem_univ (α := Fin k) r)
      have h3 : (Finset.univ : Finset (Fin k)).card = k := by simp
      omega
    have hDsub : ∀ i : Fin k, fnxNnDist (Function.update xst r u) i ≤ dy →
        fnxNnDist xst i ≤ dy := by
      intro i hi
      by_cases hir : i = r
      · rw [hir]
      · rcases lt_or_ge dy (fnxNnDist xst i) with hlt | hle'
        · exfalso; linarith [hD i hir hlt]
        · exact hle'
    have hcntxdy : n0 + 1 ≤ (Finset.univ.filter (fun i => fnxNnDist xst i ≤ dy)).card := by
      have hsub : insert r (Finset.univ.filter
          (fun i => fnxNnDist (Function.update xst r u) i ≤ dy))
          ⊆ Finset.univ.filter (fun i => fnxNnDist xst i ≤ dy) := by
        intro i hi
        rcases Finset.mem_insert.mp hi with hc | hi
        · rw [hc]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hDsub i (Finset.mem_filter.mp hi).2⟩
      have hcard := Finset.card_insert_of_notMem hfrnotin
      have hle := Finset.card_le_card hsub
      omega
    have hLowSetEq : ∀ t : ℝ, t < dy →
        (Finset.univ.filter (fun i => fnxNnDist xst i ≤ t))
          = Finset.univ.filter (fun i => fnxNnDist (Function.update xst r u) i ≤ t) := by
      intro t htlt
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hir : i = r
      · subst hir
        constructor
        · intro hx; exact absurd (hx : dy ≤ t) (not_le.mpr htlt)
        · intro hf; linarith [htlt.trans hPa]
      · constructor
        · intro hx
          obtain ⟨j₀, hj₀i, hd0⟩ := fnxNnDistAttained (f := xst) (i := i) (hneEr i)
          rcases eq_or_ne j₀ r with hj₀r | hj₀r
          · rw [hj₀r] at hd0
            have hdy := fnxNnDistLe (f := xst) (i := r) (t := dist (xst r) (xst i)) ⟨i, hir, le_rfl⟩
            rw [dist_comm (xst r) (xst i), hd0] at hdy
            linarith
          · exact fnxUpdNnDistLe hir ⟨j₀, hj₀i, hj₀r, hd0 ▸ hx⟩
        · intro hf
          obtain ⟨j₀, hj₀i, hd0⟩ := fnxNnDistAttained
            (f := Function.update xst r u) (i := i) (hneEr i)
          rcases eq_or_ne j₀ r with hj₀r | hj₀r
          · rw [hj₀r, Function.update_of_ne hir, Function.update_self] at hd0
            linarith [htlt.trans (hK i hir)]
          · rw [Function.update_of_ne hir, Function.update_of_ne hj₀r] at hd0
            exact fnxNnDistLe ⟨j₀, hj₀i, hd0 ▸ hf⟩
    have hCntMono : ∀ (d : Fin k → V3) (s t : ℝ), s ≤ t →
        (Finset.univ.filter (fun i => fnxNnDist d i ≤ s)).card ≤
          (Finset.univ.filter (fun i => fnxNnDist d i ≤ t)).card := fun d s t hst =>
      Finset.card_le_card fun i hi => Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans hst⟩
    have hcEq : ∀ j : ℕ, j < n0 →
        fnxOrdStat j (fun i => fnxNnDist (Function.update xst r u) i)
          = fnxOrdStat j (fun i => fnxNnDist xst i) := by
      intro j hj
      refine fnxOrdStatEqOfCount (by omega) fun t => ?_
      by_cases ht : t < dy
      · rw [hLowSetEq t ht]
      · push Not at ht
        have h2 := hCntMono (Function.update xst r u) dy t ht
        have h3 := hCntMono xst dy t ht
        rw [← hn0def] at h2
        exact ⟨fun _ => by omega, fun _ => by omega⟩
    have hF2b : fnxOrdStat n0 (fun i => fnxNnDist xst i) ≤ dy :=
      (fnxOrdStatLeIff hn0lt _ dy).2 hcntxdy
    have hF2a : dy < fnxOrdStat n0 (fun i => fnxNnDist (Function.update xst r u) i) := by
      by_contra hcon
      push Not at hcon
      have hle := (fnxOrdStatLeIff hn0lt _ dy).1 hcon
      omega
    have hfpChain : ∀ j : ℕ, j ≤ n0 → Function.update xst r u ∈ fnxChain R c j := by
      intro j
      induction j with
      | zero => intro _; exact hfpR
      | succ j ih =>
        intro hj
        refine ⟨ih (by omega), fun y hy => ?_⟩
        have hxs := fnxChainSubOfLe k (j + 1) (by omega) hxst
        have hmax := hxs.2 y hy
        change fnxOrdStat j (fun i => fnxNnDist (Function.update xst r u) i) ≥ _
        rw [hcEq j (by omega)]
        exact hmax
    have hxsC := fnxChainSubOfLe k (n0 + 1) (by omega) hxst
    have hcon : c n0 (Function.update xst r u) ≤ c n0 xst :=
      hxsC.2 (Function.update xst r u) (hfpChain n0 le_rfl)
    linarith [hF2a, hF2b]

/-- **FCDJDOT**（`FNJLBXS-compiled.hl:1766-1797`；前提 `pack_ineq_def_a`
显式化）。 -/
theorem fcdjdot (hpa : PackIneqDefA)
    (h : ∃ W : Set V3, Packing W ∧ W ⊆ ballAnnulus ∧ scriptL W > 12) :
    ∃ V : Set V3, Contravening V := by
  classical
  obtain ⟨W0, hW0p, hW0s, hW0gt⟩ := h
  obtain ⟨W1, hW1p, hW1s, hW1max⟩ := scriptLAttainsMaxInBallAnnulus
  have hW1gt : 12 < scriptL W1 := hW0gt.trans_le (hW1max W0 hW0p hW0s)
  obtain ⟨V, φ, hbij, hVp, hVs, hnorm, hVestd⟩ := fnjlbxsCore hW1p hW1s
  have hLV : scriptL W1 = scriptL V := bijScriptL (packingFiniteOfBallAnnulus hW1p hW1s) φ hbij hnorm
  have hVgt : 12 < scriptL V := hLV ▸ hW1gt
  have hVmax : ∀ U : Set V3, Packing U → U ⊆ ballAnnulus → scriptL U ≤ scriptL V :=
    fun U hUp hUs => hLV ▸ hW1max U hUp hUs
  have hloc : ¬ localAnnulusInequality V := fun hli => by
    linarith [(localAnnulusInequalityScriptL V).mp hli]
  refine ⟨V, hVp, hVs, hVgt, hVmax, DLWCHEM_full V hVp hpa hVs hloc, ?_, ?_⟩
  · intro v hv
    rcases hVestd v hv with hiso | hsur
    · exfalso
      have hECTCsub : ECTC V ⊆ ESTD V := by
        rintro e ⟨a, b, rfl, ha, hb, hne, hd⟩
        exact ⟨a, b, rfl, ha, hb, hne, by rw [hd]; norm_num [ContraFan.two_h0]⟩
      have hsetC : setOfEdge v V (ECTC V) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw1, hw2⟩ => by
          have h1 : w ∈ setOfEdge v V (ESTD V) := ⟨hECTCsub hw1, hw2⟩
          rw [hiso] at h1
          exact h1
      have hvn : ‖v‖ = 2 := isolatedNodeNormECTC hVp hVs hVmax hv hsetC
      have hfar : ∀ u ∈ V, u ≠ v → 2 * h0 ≤ dist u v := fun u hu huv => by
        by_contra hlt
        have hmem : u ∈ setOfEdge v V (ESTD V) :=
          ⟨⟨v, u, rfl, hv, hu, huv.symm, by rw [dist_comm]; exact (not_le.mp hlt).le⟩, hu⟩
        rw [hiso] at hmem
        exact hmem
      exact hloc (XULJEPR_full V hVp hVs hpa ⟨v, hv, hvn, hfar⟩)
    · exact hsur
  · intro v hv
    by_cases hns : surroundedNode V (ECTC V) v
    · exact Or.inl hns
    · exact Or.inr (notSurroundedNodeNormECTC hVp hVs hVmax hv hns)

end Kepler.Assembly
