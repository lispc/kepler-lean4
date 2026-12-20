-- Consolidated from: PackedCheck, PinKit, ColMajorRealSound
module

public import Kepler.LP.ColMajor
public import Kepler.LP.LPSchema
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! ### Section: `PackedCheck` -/
section
namespace LpSparseCheck

open Kepler.Text.LP

/-! ## §1 Data carrier (column-major sparse; chunked multipliers) -/

/-! ## §2 Sortedness lemmas -/

/-! ## §3 Lookup lemmas -/

/-! ## §4 Core dot product in Finset form -/

/-! ## §5 Support identity: sparse column dot = dense column dot -/

/-! ## §6 Sparse checker and bridge to the landed checker -/

/-! ## §7 Soundness of the sparse system (standard three) -/

end LpSparseCheck

/-! ## Packed Sparse Farkas Checker (`LpPackedCheck`) -/

namespace LpPackedCheck

open LpSparseCheck

/-- Zigzag decode: `2k ↦ k`, `2k+1 ↦ -(k+1)`. -/
def unzig (u : Nat) : Int :=
  if u % 2 = 0 then Int.ofNat (u / 2) else Int.negSucc (u / 2)

/-- One-pass entry decoder: `k × (row, coef)` (`Wc = 2^coef-width`). -/
def decEntries (Wc : Nat) (s : Nat) (k : Nat) : List (Nat × Int) × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let r := s % 65536
      let s1 := s / 65536
      let u := s1 % Wc
      let s2 := s1 / Wc
      let (rest, s3) := decEntries Wc s2 k
      ((r, unzig u) :: rest, s3)

/-- One-pass rhs decoder (`k` zigzag fields, `Wr = 2^rhs-width`). -/
def decRhss (Wr : Nat) (s : Nat) (k : Nat) : List Int × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let u := s % Wr
      let s1 := s / Wr
      let (rest, s2) := decRhss Wr s1 k
      (unzig u :: rest, s2)

end LpPackedCheck
end

/-! ### Section: `PinKit` -/
section
set_option maxRecDepth 100000

namespace Kepler.LP.M05

open Kepler.LP

/-- Decode `k` columns directly as `(objective, column)` pairs with the
objective coefficient given by the `ln` block `[lnStart, lnStart+lnLen)`. -/
def decCsObj (Wc lnStart lnLen : Nat) (j : Nat) (s : Nat) (k : Nat) :
    List (Int × ColI) × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let c := s % 65536
      let s1 := s / 65536
      let (es, s2) := LpPackedCheck.decEntries Wc s1 c
      let (rest, s3) := decCsObj Wc lnStart lnLen (j + 1) s2 k
      ((if lnStart ≤ j ∧ j < lnStart + lnLen then (1 : Int) else 0, es) :: rest, s3)

end Kepler.LP.M05
end

/-! ### Section: `ColMajorRealSound` -/
section
/-- The spike-sum identity over `ℝ` (mirror of `sum_ite_mul_getD`). -/
theorem sum_ite_mul_getDR (n k : ℕ) (b : ℝ) (x : List ℝ) (hk : k < n) :
    ∑ j ∈ Finset.range n, (if j = k then b else 0) * x.getD j 0 = b * x.getD k 0 := by
  have h : ∀ j ∈ Finset.range n, (if j = k then b else 0) * x.getD j 0 =
      if j = k then b * x.getD j 0 else 0 := fun j _ => by
    by_cases hjk : j = k <;> simp [hjk]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hk)]

namespace Kepler.LP

/-- Real-valued dot product of a sparse (integer) vector with a dense real
vector (the ℝ analogue of `SparseI.dotRat`; declared in the landed
`Kepler.LP.SparseI` namespace). -/
def SparseI.dotR (s : SparseI) (x : List ℝ) : ℝ :=
  s.foldr (fun p acc => (p.2 : ℝ) * x.getD p.1 0 + acc) 0

end Kepler.LP

namespace Kepler.LP

/-- Bridge: the real sparse dot product equals the dense `Finset` sum
(mirror of `SparseI.dotRat_eq_sum`). -/
theorem SparseI.dotR_eq_sum (s : SparseI) (x : List ℝ)
    (hwf : ∀ p ∈ s, p.1 < x.length) :
    SparseI.dotR s x = ∑ j ∈ Finset.range x.length, ((s.get j : Int) : ℝ) * x.getD j 0 := by
  induction s with
  | nil => simp [SparseI.dotR, SparseI.get]
  | cons p s ih =>
    obtain ⟨k, b⟩ := p
    have hk : k < x.length := hwf (k, b) List.mem_cons_self
    have hwf' : ∀ q ∈ s, q.1 < x.length := fun q hq => hwf q (List.mem_cons_of_mem _ hq)
    have hget : ∀ j, ((SparseI.get ((k, b) :: s) j : Int) : ℝ) =
        (if j = k then ((b : Int) : ℝ) else 0) + ((SparseI.get s j : Int) : ℝ) := by
      intro j
      by_cases hjk : j = k
      · simp [SparseI.get, List.foldr_cons, hjk, Int.cast_add]
      · have hkj : k ≠ j := fun h => hjk h.symm
        simp [SparseI.get, List.foldr_cons, hjk, hkj]
    show ((b : Int) : ℝ) * x.getD k 0 + SparseI.dotR s x = _
    rw [ih hwf']
    have h2 : ∀ j ∈ Finset.range x.length,
        ((SparseI.get ((k, b) :: s) j : Int) : ℝ) * x.getD j 0 =
          (if j = k then ((b : Int) : ℝ) else 0) * x.getD j 0 +
            ((SparseI.get s j : Int) : ℝ) * x.getD j 0 := by
      intro j _
      rw [hget j, add_mul]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, sum_ite_mul_getDR _ k _ x hk]

end Kepler.LP

namespace Kepler.Text.LP

open Kepler.LP

/-! ## §1 ℝ evaluations of the column-major LP data -/

/-- Real evaluation of constraint row `i` at `x`: `(A·x)ᵢ = Σⱼ A_ij·xⱼ`. -/
def cmRowEvalR (lp : LPCM) (i : ℕ) (x : List ℝ) : ℝ :=
  ∑ j ∈ Finset.range lp.cs.length, ((cmEntry lp i j : Int) : ℝ) * x.getD j 0

/-- Real objective value `cᵀx`. -/
def cmObjR (lp : LPCM) (x : List ℝ) : ℝ :=
  ∑ j ∈ Finset.range lp.cs.length, ((objCoeff lp j : Int) : ℝ) * x.getD j 0

/-- The canonical cast of an integer vector to a real vector. -/
def castLR (x : List Int) : List ℝ := x.map Int.cast

/-- `getD` commutes with the ℝ cast map (specialization of `getD_map'`). -/
theorem getD_castLR (x : List Int) (i : ℕ) :
    (castLR x).getD i 0 = ((x.getD i 0 : Int) : ℝ) := by
  simp only [castLR]
  exact getD_map' (f := Int.cast) (dα := 0) (dβ := 0) Int.cast_zero x i

/-! ## §2 Tree↔vector bridges over ℝ -/

/-- Casting the column·tree product yields the sparse real dot product
against the semantic dual vector (mirror of `dotCTP_cast`). -/
theorem dotCTP_castR (d n : ℕ) (t : ITree)
    (hf : ITree.fullB d t = true) (hn : n ≤ 2 ^ d) :
    ∀ col : ColI, (∀ p ∈ col, p.1 < n) →
      (dotCTP d n col t : ℝ) = SparseI.dotR col (castLR (padTake d n t)) := by
  intro col
  induction col with
  | nil => intro _; simp [dotCTP, SparseI.dotR]
  | cons p col ih =>
    intro hwf
    obtain ⟨k, a⟩ := p
    have hk : k < n := hwf (k, a) List.mem_cons_self
    have hwf' : ∀ q ∈ col, q.1 < n :=
      fun q hq => hwf q (List.mem_cons_of_mem _ hq)
    have hbk : ITree.getPad d t n k = t.toList.getD k 0 := by
      rw [ITree.getPad, ite_eq_left hk]
      exact (ITree.getF_bridge d t hf k (lt_of_lt_of_le hk hn)).symm
    have hto : (castLR (padTake d n t)).getD k 0 =
        ((t.toList.getD k 0 : Int) : ℝ) := by
      rw [getD_castLR]
      rw [padTake_get d n t k (lt_of_lt_of_le hk hn), ITree.getPad, ite_eq_left hk,
        ← ITree.getF_bridge d t hf k (lt_of_lt_of_le hk hn)]
    show ((a * ITree.getPad d t n k + dotCTP d n col t : Int) : ℝ) = _
    rw [Int.cast_add, Int.cast_mul, ih hwf', hbk]
    simp only [SparseI.dotR, List.foldr_cons, hto]

/-- Casting the rhs·tree product yields the dense pairwise sum against the
semantic dual vector (mirror of `bDotTP_cast`). -/
theorem bDotTP_castR (d n : ℕ) (t : ITree) (hf : ITree.fullB d t = true)
    (hn : n ≤ 2 ^ d) :
    ∀ (b : List Int) (s : ℕ), s + b.length ≤ n →
      ((bDotTP d n b t s : Int) : ℝ) =
        ∑ k ∈ Finset.range b.length,
          (((b.getD k 0 : Int) : ℝ)) *
            ((((padTake d n t).getD (s + k) 0 : Int) : ℝ)) := by
  intro b
  induction b with
  | nil => intro s _; simp [bDotTP]
  | cons x bs ih =>
    intro s hs
    have hlen : (x :: bs).length = bs.length + 1 := rfl
    have hs' : s + 1 + bs.length ≤ n := by
      have h1 : s + (bs.length + 1) ≤ n := by rw [← hlen]; exact hs
      omega
    show (((x * ITree.getPad d t n s + bDotTP d n bs t (s + 1) : Int)) : ℝ) = _
    rw [Int.cast_add, Int.cast_mul, ih (s + 1) hs']
    rw [getPad_eq d n t hf hn s]
    rw [hlen, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, Nat.add_zero]
    have hsum : ∀ k ∈ Finset.range bs.length,
        (((bs.getD k 0 : Int) : ℝ)) *
          (((padTake d n t).getD (s + 1 + k) 0 : Int) : ℝ) =
        (((x :: bs).getD (k + 1) 0 : Int) : ℝ) *
          (((padTake d n t).getD (s + (k + 1)) 0 : Int) : ℝ) := by
      intro k hkmem
      have hk1 : (s + 1) + k < n := by
        have h5 := Finset.mem_range.mp hkmem
        omega
      have hb2 : (padTake d n t).getD ((s + 1) + k) 0 =
          ITree.getPad d t n ((s + 1) + k) :=
        padTake_get d n t ((s + 1) + k) (by have := hn; omega)
      have hidx : s + (k + 1) = s + 1 + k := by omega
      rw [List.getD_cons_succ, hidx, hb2]
    rw [Finset.sum_congr rfl hsum, add_comm]

/-! ## §3 Soundness of the (flat) column-major dual checker over ℝ -/

/-- **Soundness of the column-major dual checker over ℝ (weak duality).**
A passing integerized certificate `(Y, D, G)` bounds the objective value of
every real primal-feasible point by `G/D`.  Mirror of `checkDualCMT_sound`
(`ColMajor.lean:440`) with `ℝ` in place of `ℚ`. -/
theorem checkDualCMT_soundR (lp : LPCM) (d : ℕ) (yt : ITree) (D : ℕ) (G : Int)
    (h : checkDualCMT lp d yt D G = true) (x : List ℝ)
    (hxlen : x.length = lp.cs.length)
    (hx0 : ∀ j < lp.cs.length, 0 ≤ x.getD j 0)
    (hxrows : ∀ i < lp.b.length, cmRowEvalR lp i x ≤ (lp.b.getD i 0 : ℝ)) :
    cmObjR lp x ≤ (G : ℝ) / (D : ℝ) := by
  simp only [checkDualCMT, checkDualCMTBase, checkDualCMTCols, Bool.and_eq_true,
    List.all_eq_true, SparseI.wf] at h
  obtain ⟨⟨⟨⟨⟨⟨hD, hcov⟩, hfull⟩, hwf⟩, hpos⟩, hbT⟩, hcols⟩ := h
  have hD' : 0 < D := of_decide_eq_true hD
  have hn : lp.b.length ≤ 2 ^ d := of_decide_eq_true hcov
  have hfull : ITree.fullB d yt = true := of_decide_eq_true hfull
  have hflen : yt.toList.length = 2 ^ d :=
    ITree.fullB_iff_toList_len d yt hfull
  have htlen : (padTake d lp.b.length yt).length = 2 ^ d := padTake_len _ _ _
  have hclen : (castLR (padTake d lp.b.length yt)).length = 2 ^ d := by
    simp only [castLR, List.length_map, htlen]
  have hgetD : ∀ i : ℕ, (castLR (padTake d lp.b.length yt)).getD i 0 =
      (((padTake d lp.b.length yt).getD i 0 : Int) : ℝ) := fun i =>
    getD_castLR _ i
  have hY0' : ∀ i < 2 ^ d, 0 ≤ ((padTake d lp.b.length yt).getD i 0 : ℝ) := by
    intro i hi
    rw [padTake_get d lp.b.length yt i hi]
    rcases Nat.lt_or_ge i lp.b.length with hlt | hge
    · have hmem : yt.toList.getD i 0 ∈ yt.toList :=
        getD_mem_of_lt (by rw [hflen]; exact hi)
      rw [ITree.getPad, ite_eq_left hlt, ← ITree.getF_bridge d yt hfull i hi]
      exact Int.cast_nonneg (ITree.allPos_list yt hpos _ hmem)
    · rw [ITree.getPad, ite_eq_right (by omega)]
      norm_num
  have hpwf : ∀ (j : ℕ) (p : ℕ × Int), p ∈ lp.col j → p.1 < lp.b.length := by
    intro j p hp
    by_cases hj : j < lp.cs.length
    · have hmem : lp.cs.getD j default ∈ lp.cs := getD_mem_of_lt hj
      exact of_decide_eq_true (hwf (lp.cs.getD j default) hmem p hp)
    · exfalso
      have hnil : lp.col j = ([] : ColI) := by
        show (lp.cs.getD j default).2 = []
        rw [getD_eq_default_of_le _ _ (Nat.not_lt.mp hj)]
        rfl
      rw [hnil] at hp
      cases hp
  have hpwf' : ∀ (j : ℕ) (p : ℕ × Int), p ∈ lp.col j →
      p.1 < (castLR (padTake d lp.b.length yt)).length := by
    intro j p hp
    have h2 := hpwf j p hp
    rw [hclen]
    exact lt_of_lt_of_le h2 hn
  have hcolI : ∀ j < lp.cs.length,
      (D : Int) * objCoeff lp j ≤ dotCTP d lp.b.length (lp.col j) yt := by
    intro j hj
    have hmem : lp.cs.getD j default ∈ lp.cs := getD_mem_of_lt hj
    exact rleI_true (hcols (lp.cs.getD j default) hmem)
  have hx0' : ∀ j < x.length, 0 ≤ x.getD j 0 :=
    fun j hj => hx0 j (by rwa [hxlen] at hj)
  have key : (D : ℝ) * cmObjR lp x ≤ (G : ℝ) := by
    calc (D : ℝ) * cmObjR lp x
        = ∑ j ∈ Finset.range x.length,
            (((D : Int) * objCoeff lp j : Int) : ℝ) * x.getD j 0 := by
          rw [hxlen, cmObjR, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          ring
      _ ≤ ∑ j ∈ Finset.range x.length,
            ((dotCTP d lp.b.length (lp.col j) yt : Int) : ℝ) * x.getD j 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjx : j < x.length := Finset.mem_range.mp hj
          have hjn : j < lp.cs.length := by rw [← hxlen]; exact hjx
          exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (hcolI j hjn))
            (hx0' j hjx)
      _ = ∑ j ∈ Finset.range x.length,
            (SparseI.dotR (lp.col j) (castLR (padTake d lp.b.length yt))) *
              x.getD j 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [dotCTP_castR d lp.b.length yt hfull hn (lp.col j) (hpwf j)]
      _ = ∑ j ∈ Finset.range x.length,
            (∑ i ∈ Finset.range (castLR (padTake d lp.b.length yt)).length,
              (((lp.col j).get i : Int) : ℝ) *
                (castLR (padTake d lp.b.length yt)).getD i 0) *
              x.getD j 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [SparseI.dotR_eq_sum (lp.col j)
            (castLR (padTake d lp.b.length yt)) (hpwf' j)]
      _ = ∑ j ∈ Finset.range x.length,
            ∑ i ∈ Finset.range (castLR (padTake d lp.b.length yt)).length,
              ((((lp.col j).get i : Int) : ℝ) *
                (castLR (padTake d lp.b.length yt)).getD i 0) *
                x.getD j 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Finset.sum_mul _ _ _
      _ = ∑ i ∈ Finset.range (castLR (padTake d lp.b.length yt)).length,
            ∑ j ∈ Finset.range x.length,
              ((((lp.col j).get i : Int) : ℝ) *
                (castLR (padTake d lp.b.length yt)).getD i 0) *
                x.getD j 0 :=
          Finset.sum_comm
      _ = ∑ i ∈ Finset.range (castLR (padTake d lp.b.length yt)).length,
            ((castLR (padTake d lp.b.length yt)).getD i 0) *
              ∑ j ∈ Finset.range x.length,
                (((lp.col j).get i : Int) : ℝ) * x.getD j 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ i ∈ Finset.range (castLR (padTake d lp.b.length yt)).length,
            ((castLR (padTake d lp.b.length yt)).getD i 0) * cmRowEvalR lp i x := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hxlen]
          rfl
      _ ≤ ∑ i ∈ Finset.range (castLR (padTake d lp.b.length yt)).length,
            (((padTake d lp.b.length yt).getD i 0 : Int) : ℝ) *
              (lp.b.getD i 0 : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid : i < (castLR (padTake d lp.b.length yt)).length :=
            Finset.mem_range.mp hi
          have hid2 : i < 2 ^ d := by rwa [hclen] at hid
          rcases Nat.lt_or_ge i lp.b.length with hlt | hge
          · rw [hgetD i, padTake_get d lp.b.length yt i hid2,
              ITree.getPad, ite_eq_left hlt, ← ITree.getF_bridge d yt hfull i hid2]
            have hmem : yt.toList.getD i 0 ∈ yt.toList :=
              getD_mem_of_lt (by rw [hflen]; exact hid2)
            exact mul_le_mul_of_nonneg_left (hxrows i hlt)
              (Int.cast_nonneg (ITree.allPos_list yt hpos _ hmem))
          · rw [hgetD i, padTake_get d lp.b.length yt i hid2,
              ITree.getPad, ite_eq_right (by omega)]
            norm_num
      _ = ((bDotTP d lp.b.length lp.b yt 0 : Int) : ℝ) := by
          have hbcast := bDotTP_castR d lp.b.length yt hfull hn lp.b 0 (by omega)
          rw [hbcast]
          rw [hclen, show (2 ^ d) = lp.b.length + (2 ^ d - lp.b.length) from by omega,
            Finset.sum_range_add]
          have hpad : ∀ i ∈ Finset.range (2 ^ d - lp.b.length),
              (((padTake d lp.b.length yt).getD (lp.b.length + i) 0 : Int) : ℝ) *
                ((lp.b.getD (lp.b.length + i) 0 : Int) : ℝ) = 0 := by
            intro i himem
            have him : i < 2 ^ d - lp.b.length := Finset.mem_range.mp himem
            have hi2 : lp.b.length + i < 2 ^ d := by omega
            rw [padTake_get d lp.b.length yt (lp.b.length + i) hi2,
              ITree.getPad, ite_eq_right (by omega)]
            norm_num
          rw [Finset.sum_eq_zero hpad, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.zero_add]
          exact mul_comm _ _
      _ ≤ (G : ℝ) := Int.cast_le.mpr (rleI_true hbT)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD'
  rw [le_div_iff₀ hDpos]
  rwa [mul_comm] at key

/-- **Soundness of the flat-base checker over ℝ.**  Mirror of
`checkDualCMTF_sound` (`ColMajor.lean:809`) — reduces to
`checkDualCMT_soundR` on the transient tree. -/
theorem checkDualCMTF_soundR (lp : LPCM) (d : ℕ) (certY : List Int)
    (D : ℕ) (G : Int) (h : checkDualCMTF lp d (ITree.ofList certY d) certY D G = true)
    (x : List ℝ) (hxlen : x.length = lp.cs.length)
    (hx0 : ∀ j < lp.cs.length, 0 ≤ x.getD j 0)
    (hxrows : ∀ i < lp.b.length, cmRowEvalR lp i x ≤ (lp.b.getD i 0 : ℝ)) :
    cmObjR lp x ≤ (G : ℝ) / (D : ℝ) := by
  have hsplit : checkDualCMTBaseFlat lp d certY D G = true ∧
      checkDualCMTCols lp d (ITree.ofList certY d) D = true := by
    simpa [checkDualCMTF] using (Bool.and_eq_true_iff.mp (by simpa [checkDualCMTF] using h))
  have hb : checkDualCMTBase lp d (ITree.ofList certY d) D G = true :=
    checkDualCMTBaseFlat_implies_tree lp d certY D G hsplit.1
  exact checkDualCMT_soundR lp d (ITree.ofList certY d) D G
    (Bool.and_eq_true_iff.mpr ⟨hb, hsplit.2⟩) x hxlen hx0 hxrows

/-! ## §4 Farkas soundness over ℝ (direct ℝ cast bridges) -/

end Kepler.Text.LP
end
