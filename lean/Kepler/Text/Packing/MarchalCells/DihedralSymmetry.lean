module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.Symmetry
public import Kepler.Text.Packing.MarchalCells.Measurability
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Packing.MarchalCells.EventuallyRadial
public import Kepler.Text.Packing.MarchalCells.NullBoundary
public import Kepler.Text.Packing.MarchalCells.QzksykgCover
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Fan.Polytope
public import Kepler.Geom.LuneVolume
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Iterate
public import Mathlib.Data.List.Nodup
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Function.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.List.GetD
public import Kepler.Text.Packing.MarchalCells.AnnulusBoundary
public import Kepler.Text.Packing.MarchalCells.SmallestAngle
public import Kepler.Text.Packing.MarchalCells.CellRigidity

@[expose] public section

/-!
# Marchal Cells: Pattern-Pair Calculus, Left Actions, and Dihedral Symmetry

Flyspeck source: `packing/marchal3.hl` (lines 3608–5832).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Pattern-lambda calculus and `dihX` range bounds -/

/-- marchal3.hl:3635 `BETA_PAIR_THM`. -/
theorem BETA_PAIR_THM {β : Type*} [Nonempty β] (g : V3 → V3 → β) (u' v' : V3)
    (h : ∀ u v : V3, g u v = g v u) : patternPair g {u', v'} = g u' v' := by
  obtain ⟨u, v, he, hg⟩ := Classical.epsilon_spec
    (p := fun x : β => ∃ a b : V3, {u', v'} = ({a, b} : Set V3) ∧ g a b = x)
    ⟨g u' v', u', v', rfl, rfl⟩
  rcases Set.pair_eq_pair_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hg.symm
  · exact hg.symm.trans (h _ _)

/-- marchal3.hl:3608 `pre_beta`. -/
theorem pre_beta {β : Type*} [Nonempty β] (g : V3 → V3 → β) (u' v' : V3)
    (h : ∃ f : Set V3 → β, ∀ u v : V3, f {u, v} = g u v) :
    patternPair g {u', v'} = g u' v' := by
  obtain ⟨f, hf⟩ := h
  exact BETA_PAIR_THM g u' v' fun u v => by rw [← hf u v, ← hf v u, Set.pair_comm]

/-- marchal3.hl:3615 `WELLDEFINED_FUNCTION_2`. -/
theorem WELLDEFINED_FUNCTION_2 {A B C D : Type*} [Nonempty D] (s : A → B → C)
    (t : A → B → D) :
    (∃ f : C → D, ∀ x y, f (s x y) = t x y) ↔
      ∀ x x' y y', s x y = s x' y' → t x y = t x' y' := by
  refine ⟨fun ⟨f, hf⟩ x x' y y' hxy => by rw [← hf, ← hf, hxy], fun h =>
    ⟨fun z => Classical.epsilon fun d : D => ∃ p q, s p q = z ∧ t p q = d, fun x y => ?_⟩⟩
  obtain ⟨p0, q0, hp0, ht0⟩ := Classical.epsilon_spec
    (p := fun d : D => ∃ p q, s p q = s x y ∧ t p q = d) ⟨t x y, x, y, rfl, rfl⟩
  exact ht0.symm.trans (h p0 x q0 y hp0)

/-- marchal3.hl:3625 `well_defined_unordered_pair`. -/
theorem well_defined_unordered_pair {β : Type*} [Nonempty β] (g : V3 → V3 → β) :
    (∃ f : Set V3 → β, ∀ u v : V3, f {u, v} = g u v) ↔ ∀ u v : V3, g u v = g v u :=
  ⟨fun ⟨f, hf⟩ u v => by rw [← hf u v, ← hf v u, Set.pair_comm],
   fun hsym => ⟨patternPair g, fun u v => BETA_PAIR_THM g u v hsym⟩⟩

/-- marchal3.hl:3646 `DIHX_RANGE`. -/
theorem DIHX_RANGE (V : Set V3) (X : Set V3) (u v : V3) :
    0 ≤ dihX V X (u, v) ∧ dihX V X (u, v) ≤ Real.pi := by
  simp only [dihX]
  split_ifs
  · exact ⟨le_rfl, Real.pi_pos.le⟩
  · exact p15_dihV_range _ _ _ _
  · exact p15_dihV_range _ _ _ _
  · exact p15_dihV_range _ _ _ _
  · exact ⟨le_rfl, Real.pi_pos.le⟩

/-- marchal3.hl:3659 `DIHX_LE_PI`. -/
theorem DIHX_LE_PI (V : Set V3) (X : Set V3) (u v : V3) : dihX V X (u, v) ≤ Real.pi :=
  (DIHX_RANGE V X u v).2

/-! ## Permutation realization on short lists -/

private theorem p15_natPerm_symm_apply_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (p15_natPerm σ).symm (i : ℕ) = (σ.symm i : ℕ) := by
  have h1 : p15_natPerm σ ((σ.symm i : Fin n) : ℕ) = (i : ℕ) := by
    rw [p15_natPerm_apply_lt, Equiv.apply_symm_apply]
  simpa using (congrArg (p15_natPerm σ).symm h1).symm

private theorem p15_card4_distinct {α : Type*} {a b c d : α}
    (h4 : Nat.card ({a, b, c, d} : Set α) = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hle3 : ∀ (q r s : α), Nat.card ({q, r, s} : Set α) ≤ 3 := fun q r s => by
    have := Set.ncard_insert_le q ({r, s} : Set α)
    have := Set.ncard_insert_le r ({s} : Set α)
    have := Set.ncard_singleton s
    change ({q, r, s} : Set α).ncard ≤ 3; omega
  have hne : ∀ (p q r s : α), ({a, b, c, d} : Set α) = {p, q, r, s} → p ≠ q := by
    intro p q r s heq hcon
    have hset : ({a, b, c, d} : Set α) = {q, r, s} := by
      rw [heq, hcon]; ext t; simp
    have := hle3 q r s; rw [← hset, h4] at this; omega
  exact ⟨hne a b c d rfl, hne a c b d (by ext; simp; tauto), hne a d b c (by ext; simp; tauto),
    hne b c a d (by ext; simp; tauto), hne b d a c (by ext; simp; tauto),
    hne c d a b (by ext; simp; tauto)⟩

private theorem p15_permutes_swap {s : Set ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) :
    permutes (Equiv.swap a b) s := by
  intro x
  by_cases hxa : x = a
  · subst hxa; simp [ha, hb]
  · by_cases hxb : x = b
    · subst hxb; simp [ha, hb]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]

private theorem p15_permutes_mul {s : Set ℕ} {p q : Equiv.Perm ℕ}
    (hp : permutes p s) (hq : permutes q s) : permutes (p * q) s := fun x =>
  (hq x).trans (hp (q x))

private theorem p15_leftActionList_getD {α : Type*} [Inhabited α] (p : Equiv.Perm ℕ)
    (ul : List α) {i : ℕ} (hi : i < ul.length) :
    (leftActionList p ul).getD i default = ul.getD (p.symm i) default := by
  rw [List.getD_eq_getElem (leftActionList p ul) default (by simpa [leftActionList] using hi)]
  simp [leftActionList]

private theorem p15_leftActionList_of_nodup {α : Type*} [Inhabited α] {ul vl : List α}
    (hul : ul.Nodup) (hlen : vl.length = ul.length)
    (hset : (vl.toFinset : Set α) = (ul.toFinset : Set α)) :
    ∃ p : Equiv.Perm ℕ, (∀ j : ℕ, ul.length ≤ j → p j = j) ∧
      permutes p {j : ℕ | j < ul.length} ∧ vl = leftActionList p ul := by
  have hex : ∀ i : Fin ul.length, ∃ j : Fin ul.length, vl[j.1]'(by omega) = ul[i.1] := by
    intro i
    have hmem : ul[i.1] ∈ vl := by
      have : ul[i.1] ∈ (vl.toFinset : Set α) :=
        hset ▸ Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem i.2))
      simpa using this
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    exact ⟨⟨j.1, by omega⟩, hj⟩
  choose g hg using hex
  have hg_inj : Function.Injective g := fun i j hij =>
    Fin.ext <| hul.getElem_inj_iff.mp <| (hg i).symm.trans <| by rw [hij]; exact hg j
  let σ : Equiv.Perm (Fin ul.length) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  let p : Equiv.Perm ℕ := p15_natPerm σ
  refine ⟨p, fun j hj => p15_natPerm_apply_ge σ hj, p15_natPerm_permutes σ, ?_⟩
  refine List.ext_getElem (by simp [leftActionList, hlen]) fun n hnv hnl => ?_
  have hnu : n < ul.length := hlen ▸ hnv
  rw [← List.getD_eq_getElem (leftActionList p ul) default hnl, p15_leftActionList_getD p ul hnu,
    p15_natPerm_symm_apply_lt σ ⟨n, hnu⟩,
    List.getD_eq_getElem ul default (σ.symm ⟨n, hnu⟩).2, ← hg (σ.symm ⟨n, hnu⟩)]
  congr 1
  exact congrArg Fin.val (Equiv.apply_symm_apply σ ⟨n, hnu⟩).symm

private theorem p15_leftActionList_append {α : Type*} [Inhabited α] (p : Equiv.Perm ℕ)
    (ul : List α) (d : α) (hfix : ∀ j : ℕ, ul.length ≤ j → p j = j) :
    leftActionList p (ul ++ [d]) = leftActionList p ul ++ [d] := by
  have hsymm : ∀ j, ul.length ≤ j → p.symm j = j := fun j hj => by
    conv_lhs => rw [← hfix j hj]
    exact Equiv.symm_apply_apply p j
  refine List.ext_getElem (by simp [leftActionList]) fun n h1 h2 => ?_
  have hnu : n < (ul ++ [d]).length := by simpa [leftActionList] using h1
  rw [← List.getD_eq_getElem (leftActionList p (ul ++ [d])) default h1,
    p15_leftActionList_getD p (ul ++ [d]) hnu,
    ← List.getD_eq_getElem (leftActionList p ul ++ [d]) default h2]
  by_cases hn : n < ul.length
  · have hps : p.symm n < ul.length := by
      by_contra hcon
      have := hfix _ (Nat.le_of_not_lt hcon)
      rw [Equiv.apply_symm_apply] at this; omega
    rw [List.getD_append ul [d] default _ hps,
      List.getD_append (leftActionList p ul) [d] default _ (by simpa [leftActionList] using hn),
      p15_leftActionList_getD p ul hn]
  · have hne : n = ul.length := by simp at hnu; omega
    subst hne
    rw [hsymm _ le_rfl, List.getD_append_right ul [d] default _ le_rfl,
      List.getD_append_right (leftActionList p ul) [d] default _ (by simp [leftActionList])]
    simp [leftActionList]

/-- marchal3.hl:3670 `LEFT_ACTION_LIST_2_EXISTS`. -/
theorem LEFT_ACTION_LIST_2_EXISTS {α : Type*} [Inhabited α] (u0 u1 u2 d x y z : α)
    (hcard : Nat.card ({u0, u1, u2, d} : Set α) = 4) (hset : ({x, y, z} : Set α) = {u0, u1, u2}) :
    ∃ p : Equiv.Perm ℕ, permutes p (Set.Iic 2) ∧
      [x, y, z, d] = leftActionList p [u0, u1, u2, d] := by
  obtain ⟨h01, h02, _, h12, _, _⟩ := p15_card4_distinct hcard
  have hnodu : ([u0, u1, u2] : List α).Nodup := by simp [h01, h02, h12]
  have hsetL : ([x, y, z].toFinset : Set α) = ([u0, u1, u2].toFinset : Set α) := by
    have : ∀ (a b c : α), ([a, b, c].toFinset : Set α) = ({a, b, c} : Set α) := fun a b c => by
      ext w; simp
    rw [this, this, hset]
  obtain ⟨p, hpfix, hpperm, hpeq⟩ :=
    p15_leftActionList_of_nodup (ul := [u0, u1, u2]) (vl := [x, y, z]) hnodu rfl hsetL
  refine ⟨p, ?_, ?_⟩
  · convert hpperm using 1; ext j; simp; omega
  · calc [x, y, z, d] = [x, y, z] ++ [d] := rfl
      _ = leftActionList p [u0, u1, u2] ++ [d] := by rw [hpeq]
      _ = leftActionList p [u0, u1, u2, d] := (p15_leftActionList_append p [u0, u1, u2] d hpfix).symm

/-- marchal3.hl:3838 `LEFT_ACTION_LIST_3_EXISTS`. -/
theorem LEFT_ACTION_LIST_3_EXISTS {α : Type*} [Inhabited α] (u0 u1 u2 u3 x y z t : α)
    (hcard : Nat.card ({u0, u1, u2, u3} : Set α) = 4)
    (hset : ({x, y, z, t} : Set α) = {u0, u1, u2, u3}) :
    ∃ p : Equiv.Perm ℕ, permutes p (Set.Iic 3) ∧
      [x, y, z, t] = leftActionList p [u0, u1, u2, u3] := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := p15_card4_distinct hcard
  have hnodu : ([u0, u1, u2, u3] : List α).Nodup := by simp [h01, h02, h03, h12, h13, h23]
  have hsetL : ([x, y, z, t].toFinset : Set α) = ([u0, u1, u2, u3].toFinset : Set α) := by
    have : ∀ (a b c d : α), ([a, b, c, d].toFinset : Set α) = ({a, b, c, d} : Set α) := fun a b c d => by
      ext w; simp
    rw [this, this, hset]
  obtain ⟨p, _, hpperm, hpeq⟩ :=
    p15_leftActionList_of_nodup (ul := [u0, u1, u2, u3]) (vl := [x, y, z, t]) hnodu rfl hsetL
  exact ⟨p, by convert hpperm using 1; ext j; simp; omega, hpeq⟩

/-! ## `lmfun` bounds -/

/-- marchal3.hl:4135 `lmfun_bounded`. -/
theorem lmfun_bounded {h : ℝ} (hh : 0 ≤ h) : lmfun h ≤ h0 / (h0 - 1) := by
  unfold lmfun
  split_ifs
  · exact div_le_div_of_nonneg_right (by linarith) (by norm_num [h0])
  · exact div_nonneg (by norm_num [h0]) (by norm_num [h0])

/-- marchal3.hl:4148 `lmfun_pos_le`. -/
theorem lmfun_pos_le (h : ℝ) : 0 ≤ lmfun h := by
  unfold lmfun
  split_ifs
  · exact div_nonneg (by linarith) (by norm_num [h0])
  · exact le_rfl

/-! ## Dihedral symmetry (`DIHX_SYM`) -/

private theorem p15_perm_two {k iu iv : ℕ} (hiu : iu < k) (hiv : iv < k) (hne : iu ≠ iv) :
    ∃ p : Equiv.Perm ℕ, p.symm 0 = iu ∧ p.symm 1 = iv ∧
      permutes p (Set.Icc 0 (k - 1)) ∧ ∀ j : ℕ, k ≤ j → p j = j := by
  have hmem : ∀ z : ℕ, z < k → z ∈ Set.Icc 0 (k - 1) := fun z hz => by simp; omega
  have hfix : ∀ a b : ℕ, a < k → b < k → ∀ j : ℕ, k ≤ j → Equiv.swap a b j = j :=
    fun a b ha hb j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  let s1 := Equiv.swap 0 iu
  let iv' := s1 iv
  have hiv'_lt : iv' < k := by
    dsimp [iv', s1]; rw [Equiv.swap_apply_def]; split_ifs <;> omega
  have hiv'_ne0 : iv' ≠ 0 := fun h0 => hne (s1.injective (by simp [s1, iv', h0]))
  let p := Equiv.swap 1 iv' * s1
  have hp0 : p iu = 0 := by
    simp only [p, Equiv.Perm.mul_apply, s1, Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) hiv'_ne0.symm
  have hp1 : p iv = 1 := by simp [p, iv']
  refine ⟨p, by rw [← hp0, Equiv.symm_apply_apply], by rw [← hp1, Equiv.symm_apply_apply],
    p15_permutes_mul (p15_permutes_swap (hmem 1 (by omega)) (hmem iv' hiv'_lt))
      (p15_permutes_swap (hmem 0 (by omega)) (hmem iu hiu)), fun j hj => by
      simp only [p, Equiv.Perm.mul_apply, s1]
      rw [hfix 0 iu (by omega) hiu j hj, hfix 1 iv' (by omega) hiv'_lt j hj]⟩

private theorem p15_init_eq_uv {u v : V3} {ul : List V3}
    (hinit : initialSublist [u, v] ul) (hlen : ul.length = 4) :
    ul = [u, v, elV ul 2, elV ul 3] := by
  obtain ⟨yl, rfl⟩ := hinit
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (by simp at hlen; omega)
  rfl

private theorem p15_elV_ne_of_barV {V : Set V3} {ul : List V3} (hp : Packing V)
    (hbar : barV V 3 ul) {i j : ℕ} (hi : i < ul.length) (hj : j < ul.length)
    (hij : i ≠ j) : elV ul i ≠ elV ul j :=
  CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT ul
    ((BARV_IMP_LENGTH_EQ_CARD V ul 3 hp hbar).2.trans hbar.1.symm) i j hi hj hij

private theorem p15_leftActionList_initialSublist (p : Equiv.Perm ℕ) (ul : List V3)
    {u v : V3} {iu iv : ℕ} (hlen : ul.length = 4)
    (h0 : p.symm 0 = iu) (h1 : p.symm 1 = iv)
    (hu : elV ul iu = u) (hv : elV ul iv = v) :
    initialSublist [u, v] (leftActionList p ul) := by
  have hlenlap : (leftActionList p ul).length = 4 := by rw [LENGTH_LEFT_ACTION_LIST]; exact hlen
  have get_eq : ∀ i (hi : i < 4), (leftActionList p ul)[i]'(by omega) = elV ul (p.symm i) := by
    intro i hi
    rw [← List.getD_eq_getElem (leftActionList p ul) default (by omega),
      p15_leftActionList_getD p ul (by omega)]
    rfl
  rcases h : leftActionList p ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
    simp [h] at hlenlap
  have ha : a = u := by
    have := get_eq 0 (by omega); simp only [h, h0, hu] at this; exact this
  have hb : b = v := by
    have := get_eq 1 (by omega); simp only [h, h1, hv] at this; exact this
  exact ⟨[c, d], by rw [ha, hb]; rfl⟩

private theorem p15_mcell4_verts_eq (V : Set V3) (ul vl : List V3)
    (hp : Packing V) (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hcell : mcell 4 V ul = mcell 4 V vl) (hnull : ¬nullSet (mcell 4 V ul)) :
    (ul.toFinset : Set V3) = (vl.toFinset : Set V3) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hul
  obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hvl
  have hltu' : hl [u0, u1, u2, u3] < Real.sqrt 2 := by
    by_contra hc
    apply hnull
    have : mcell 4 V [u0, u1, u2, u3] = ∅ := by
      rw [(MCELL_EXPLICIT 4 V [u0, u1, u2, u3]).2.2.2.2 le_rfl, mcell4]
      simp [hc]
    rw [this]; exact measure_empty
  obtain ⟨p, q, hperm_p, _, hperm_q, _, hbar_p, hbar_q, hrog, hdim⟩ :=
    p15_rogers_common V 4 [u0, u1, u2, u3] [v0, v1, v2, v3] hp hs hul hvl hcell hnull (by simp)
  rw [p15_Icc_eq_Iio 4 (by norm_num)] at hperm_p hperm_q
  have hsetp := SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p hperm_p
  have hsetq := SET_OF_LIST_LEFT_ACTION_LIST [v0, v1, v2, v3] q hperm_q
  have htrp := TRUNCATE_SIMPLEX_REFL 3 (leftActionList p [u0, u1, u2, u3])
    (by rw [LENGTH_LEFT_ACTION_LIST]; exact hul.1)
  have htrq := TRUNCATE_SIMPLEX_REFL 3 (leftActionList q [v0, v1, v2, v3])
    (by rw [LENGTH_LEFT_ACTION_LIST]; exact hvl.1)
  have htr := TEZFFSK V (leftActionList p [u0, u1, u2, u3])
    (leftActionList q [v0, v1, v2, v3]) 3 hs hp hbar_p hbar_q hrog hdim (by norm_num)
    (by rw [htrp]; change radV ((leftActionList p [u0, u1, u2, u3]).toFinset : Set V3) < _; rw [hsetp]; exact hltu')
  have hsetpq := congrArg (fun l : List V3 => (l.toFinset : Set V3)) htr
  rw [htrp, htrq] at hsetpq
  rw [← hsetp, hsetpq, hsetq]

theorem p15_cellParams_exists_of_mcellSet (V X : Set V3) (hm : X ∈ mcellSet V) :
    (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧
      X = mcell (cellParams V X).1 V (cellParams V X).2 := by
  refine Classical.epsilon_spec (p := fun q : ℕ × List V3 =>
    q.1 ≤ 4 ∧ barV V 3 q.2 ∧ X = mcell q.1 V q.2) ?_
  obtain ⟨i, ul, rfl, hbar⟩ := hm
  refine ⟨(min i 4, ul), min_le_right i 4, hbar, ?_⟩
  rcases Nat.lt_or_ge i 4 with hlt | hle
  · rw [min_eq_left hlt.le]
  · rw [min_eq_right hle, (MCELL_EXPLICIT i V ul).2.2.2.2 hle,
      (MCELL_EXPLICIT 4 V ul).2.2.2.2 le_rfl]

private theorem p15_cellParamsD_exists_of_VX (V X : Set V3) (u v : V3)
    (hp : Packing V) (hs : saturated V) (hm : X ∈ mcellSet V)
    (hn : ¬ nullSet X) (hu : u ∈ VX V X) (hv : v ∈ VX V X) (huv : u ≠ v) :
    ∃ q : ℕ × List V3, q.1 ≤ 4 ∧ barV V 3 q.2 ∧ X = mcell q.1 V q.2 ∧
      initialSublist [u, v] q.2 := by
  have hcp := p15_cellParams_exists_of_mcellSet V X hm
  set k := (cellParams V X).1
  set ul := (cellParams V X).2
  have hk0 : k ≠ 0 := fun h0 => by
    unfold VX at hu; simp only [hn, ite_false] at hu; exact absurd h0 (by simp [k] at *; grind)
  have hu' : u ∈ truncateSimplex (k - 1) ul := by
    unfold VX at hu; simp only [hn, ite_false] at hu
    change u ∈ if k = 0 then ∅ else ((truncateSimplex (k - 1) ul).toFinset : Set V3) at hu
    simpa [hk0] using hu
  have hv' : v ∈ truncateSimplex (k - 1) ul := by
    unfold VX at hv; simp only [hn, ite_false] at hv
    change v ∈ if k = 0 then ∅ else ((truncateSimplex (k - 1) ul).toFinset : Set V3) at hv
    simpa [hk0] using hv
  have htrlen : (truncateSimplex (k - 1) ul).length = k := by
    have := LENGTH_TRUNCATE_SIMPLEX (k - 1) ul (by have := hcp.1; have := hcp.2.1.1; omega)
    omega
  have hk1 : k ≠ 1 := fun h1 => by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu'
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hv'
    have hij : i = j := Fin.ext (by omega)
    exact huv (hi.symm.trans (hij ▸ hj))
  have get_idx : ∀ w ∈ truncateSimplex (k - 1) ul, ∃ i < k, elV ul i = w := fun w hw => by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hw
    refine ⟨i.1, by have := i.2; omega, ?_⟩
    rw [← EL_TRUNCATE_SIMPLEX ul (k - 1) i.1 (by have := hcp.1; have := hcp.2.1.1; omega)
      (by have := i.2; omega)]
    rw [elV, List.getD_eq_get (truncateSimplex (k - 1) ul) (0 : V3) i, hi]
  obtain ⟨iu, hiu_lt, hiu_eq⟩ := get_idx u hu'
  obtain ⟨iv, hiv_lt, hiv_eq⟩ := get_idx v hv'
  have hiuv : iu ≠ iv := fun h => huv (hiu_eq.symm.trans (h ▸ hiv_eq))
  obtain ⟨p, hp0, hp1, hpperm, hpfix⟩ := p15_perm_two hiu_lt hiv_lt hiuv
  have hkmem : k ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by have := hcp.1; simp; omega
  have hne : mcell k V ul ≠ ∅ := fun hc => hn (by rw [hcp.2.2, hc]; exact measure_empty)
  exact ⟨(k, leftActionList p ul), hcp.1,
    QZKSYKG1 hs hp hcp.2.1 hkmem hne hpperm hpfix rfl,
    hcp.2.2.trans (RVFXZBU_p14 hkmem hs hp hcp.2.1 hpperm hpfix).symm,
    p15_leftActionList_initialSublist p ul hcp.2.1.1 hp0 hp1 hiu_eq hiv_eq⟩

/-- marchal3.hl:4942 `DIHX_SYM`. -/
theorem DIHX_SYM (V : Set V3) (X : Set V3) (u v : V3) (hp : Packing V) (hs : saturated V)
    (hm : X ∈ mcellSet V) (he : {u, v} ∈ edgeX V X) :
    dihX V X (u, v) = dihX V X (v, u) := by
  by_cases hn : nullSet X
  · simp [dihX, hn]
  obtain ⟨huVX, hvVX, huv⟩ : u ∈ VX V X ∧ v ∈ VX V X ∧ u ≠ v := by
    obtain ⟨a, b, hab_eq, ha, hb, hab⟩ := he
    rcases Set.pair_eq_pair_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  set q1 := cellParamsD V X [u, v]
  set q2 := cellParamsD V X [v, u]
  have hq1 : q1.1 ≤ 4 ∧ barV V 3 q1.2 ∧ X = mcell q1.1 V q1.2 ∧ initialSublist [u, v] q1.2 :=
    Classical.epsilon_spec (p := fun q : ℕ × List V3 =>
      q.1 ≤ 4 ∧ barV V 3 q.2 ∧ X = mcell q.1 V q.2 ∧ initialSublist [u, v] q.2)
      (p15_cellParamsD_exists_of_VX V X u v hp hs hm hn huVX hvVX huv)
  have hq2 : q2.1 ≤ 4 ∧ barV V 3 q2.2 ∧ X = mcell q2.1 V q2.2 ∧ initialSublist [v, u] q2.2 :=
    Classical.epsilon_spec (p := fun q : ℕ × List V3 =>
      q.1 ≤ 4 ∧ barV V 3 q.2 ∧ X = mcell q.1 V q.2 ∧ initialSublist [v, u] q.2)
      (p15_cellParamsD_exists_of_VX V X v u hp hs hm hn hvVX huVX huv.symm)
  have hcp := p15_cellParams_exists_of_mcellSet V X hm
  set k := (cellParams V X).1
  have hmem4 : ∀ n, n ≤ 4 → n ∈ ({0, 1, 2, 3, 4} : Set ℕ) := fun n hn => by simp; omega
  have hvol1 : ¬nullSet (mcell q1.1 V q1.2 ∩ mcell k V (cellParams V X).2) := by
    rw [← hq1.2.2.1, ← hcp.2.2, Set.inter_self]; exact hn
  have hvol2 : ¬nullSet (mcell q2.1 V q2.2 ∩ mcell k V (cellParams V X).2) := by
    rw [← hq2.2.2.1, ← hcp.2.2, Set.inter_self]; exact hn
  have hq1eq : q1.1 = k := (AJRIPQN V q1.2 (cellParams V X).2 q1.1 k hs hp hq1.2.1 hcp.2.1
    (hmem4 _ hq1.1) (hmem4 _ hcp.1) hvol1).1
  have hq2eq : q2.1 = k := (AJRIPQN V q2.2 (cellParams V X).2 q2.1 k hs hp hq2.2.1 hcp.2.1
    (hmem4 _ hq2.1) (hmem4 _ hcp.1) hvol2).1
  have heq12 : mcell k V q1.2 = mcell k V q2.2 := by
    rw [← hq1eq, ← hq1.2.2.1, hq2.2.2.1, hq2eq, hq1eq]
  have hnel : ¬nullSet (mcell k V q1.2) := by rwa [← hq1eq, ← hq1.2.2.1]
  have hel1 : elV q1.2 0 = u ∧ elV q1.2 1 = v := by
    obtain ⟨yl, hyl⟩ := hq1.2.2.2; rw [hyl]; exact ⟨rfl, rfl⟩
  have hel2 : elV q2.2 0 = v ∧ elV q2.2 1 = u := by
    obtain ⟨yl, hyl⟩ := hq2.2.2.2; rw [hyl]; exact ⟨rfl, rfl⟩
  have hne_el : ∀ {ul : List V3}, barV V 3 ul → ∀ {i j}, i < 4 → j < 4 → i ≠ j →
      elV ul i ≠ elV ul j := fun {_} hbar {_ _} hi hj hij =>
    p15_elV_ne_of_barV hp hbar (by rw [hbar.1]; exact hi) (by rw [hbar.1]; exact hj) hij
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by have := hcp.1; omega
  have hdih : ∀ a b, dihX V X (a, b) =
      if (cellParamsD V X [a, b]).1 = 2 then dihu2 V (cellParamsD V X [a, b]).2
      else if (cellParamsD V X [a, b]).1 = 3 then dihu3 V (cellParamsD V X [a, b]).2
      else if (cellParamsD V X [a, b]).1 = 4 then dihu4 (cellParamsD V X [a, b]).2
      else 0 := fun a b => by simp [dihX, hn]
  rw [hdih u v, hdih v u]
  change (if q1.1 = 2 then dihu2 V q1.2 else if q1.1 = 3 then dihu3 V q1.2
    else if q1.1 = 4 then dihu4 q1.2 else 0) =
    (if q2.1 = 2 then dihu2 V q2.2 else if q2.1 = 3 then dihu3 V q2.2
    else if q2.1 = 4 then dihu4 q2.2 else 0)
  rw [hq1eq, hq2eq]
  rcases hk_cases with hk | hk | hk | hk | hk <;> rw [hk]
  · simp
  · simp
  · simp only [ite_true, dihu2, hel1.1, hel1.2, hel2.1, hel2.2]
    rw [hk] at heq12 hnel
    rw [MCELL_ID_MXI_2 V 2 2 q1.2 q2.2 hp hs hq1.2.1 hq2.2.1 heq12 hnel (by simp) (by simp),
      (MCELL_ID_OMEGA_LIST_N V 2 2 q1.2 q2.2 hp hs hq1.2.1 hq2.2.1 heq12 hnel
        (by simp) (by simp)).2 3 ⟨by norm_num, by norm_num⟩]
    exact DIHV_SYM u v _ _
  · simp only [Nat.reduceEqDiff, ite_false, ite_true, dihu3, hel1.1, hel1.2, hel2.1, hel2.2]
    rw [hk] at heq12 hnel
    have hmxi := MCELL_ID_MXI_2 V 3 3 q1.2 q2.2 hp hs hq1.2.1 hq2.2.1 heq12 hnel (by simp) (by simp)
    have htrunc := p15w1_trunc_set_eq V 3 q1.2 q2.2 hp hs hq1.2.1 hq2.2.1 heq12 hnel (by simp)
    have hset1 : ((truncateSimplex 2 q1.2).toFinset : Set V3) = ({u, v, elV q1.2 2} : Set V3) := by
      conv_lhs => rw [p15_init_eq_uv hq1.2.2.2 hq1.2.1.1]
      rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2]; ext x; simp
    have hset2 : ((truncateSimplex 2 q2.2).toFinset : Set V3) = ({v, u, elV q2.2 2} : Set V3) := by
      conv_lhs => rw [p15_init_eq_uv hq2.2.2.2 hq2.2.1.1]
      rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2]; ext x; simp
    have hbu : elV q2.2 2 ≠ u := hel2.2 ▸ hne_el hq2.2.1 (by omega) (by omega) (by omega)
    have hbv : elV q2.2 2 ≠ v := hel2.1 ▸ hne_el hq2.2.1 (by omega) (by omega) (by omega)
    have hmem : elV q2.2 2 ∈ ({u, v, elV q1.2 2} : Set V3) := by
      rw [← hset1, htrunc, hset2]; simp
    have haeq : elV q1.2 2 = elV q2.2 2 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      grind
    rw [haeq, hmxi]
    exact DIHV_SYM u v _ _
  · simp only [Nat.reduceEqDiff, ite_false, ite_true, dihu4, hel1.1, hel1.2, hel2.1, hel2.2]
    rw [hk] at heq12 hnel
    have hverts := p15_mcell4_verts_eq V q1.2 q2.2 hp hs hq1.2.1 hq2.2.1 heq12 hnel
    have hset1 : (q1.2.toFinset : Set V3) = ({u, v, elV q1.2 2, elV q1.2 3} : Set V3) := by
      conv_lhs => rw [p15_init_eq_uv hq1.2.2.2 hq1.2.1.1]
      ext x; simp
    have hset2 : (q2.2.toFinset : Set V3) = ({v, u, elV q2.2 2, elV q2.2 3} : Set V3) := by
      conv_lhs => rw [p15_init_eq_uv hq2.2.2.2 hq2.2.1.1]
      ext x; simp
    have hfull : ({u, v, elV q1.2 2, elV q1.2 3} : Set V3) = {u, v, elV q2.2 2, elV q2.2 3} := by
      rw [← hset1, hverts, hset2, Set.insert_comm v u]
    have hau : elV q1.2 2 ≠ u := hel1.1 ▸ hne_el hq1.2.1 (by omega) (by omega) (by omega)
    have hav : elV q1.2 2 ≠ v := hel1.2 ▸ hne_el hq1.2.1 (by omega) (by omega) (by omega)
    have hbu : elV q1.2 3 ≠ u := hel1.1 ▸ hne_el hq1.2.1 (by omega) (by omega) (by omega)
    have hbv : elV q1.2 3 ≠ v := hel1.2 ▸ hne_el hq1.2.1 (by omega) (by omega) (by omega)
    have hcu : elV q2.2 2 ≠ u := hel2.2 ▸ hne_el hq2.2.1 (by omega) (by omega) (by omega)
    have hcv : elV q2.2 2 ≠ v := hel2.1 ▸ hne_el hq2.2.1 (by omega) (by omega) (by omega)
    have hdu : elV q2.2 3 ≠ u := hel2.2 ▸ hne_el hq2.2.1 (by omega) (by omega) (by omega)
    have hdv : elV q2.2 3 ≠ v := hel2.1 ▸ hne_el hq2.2.1 (by omega) (by omega) (by omega)
    have hpair : ({elV q1.2 2, elV q1.2 3} : Set V3) = {elV q2.2 2, elV q2.2 3} := by
      ext x
      have hx := Set.ext_iff.mp hfull x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      grind
    rw [DIHV_SYM u v]
    rcases Set.pair_eq_pair_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact DIHV_SYM_2 v u _ _

end Kepler.Text
