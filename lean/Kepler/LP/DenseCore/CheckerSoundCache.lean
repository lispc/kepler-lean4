-- Wave 3A LP DenseCore kernel-twin soundness bridge (cache half)
-- NOTE: Pure-Init exact equivalence proof `buildDenseCache_eq_spec` (zero Mathlib)
module

public import Kepler.LP.DenseCore.Checker

@[expose] public section

set_option Elab.async false

namespace Kepler.Text.LP.DenseCore.Core

-- Shared kernel-twin bridge lemmas (namespaced to avoid downstream name clashes).
namespace KSound

/-! ## §1 Pure-Init Bit & Arithmetic Bridges -/

theorem ble_31_eq_blt_32 (a : Nat) : Nat.ble a 31 = Nat.blt a 32 := by
  apply Bool.eq_iff_iff.mpr; simp only [Nat.ble_eq, Nat.blt_eq]; omega

theorem ble_eq_not_blt (a b : Nat) : Nat.ble a b = !Nat.blt b a := by
  by_cases h : a ≤ b
  · have h1 : Nat.ble a b = true := Nat.ble_eq.mpr h
    have h2 : Nat.blt b a = false := by
      cases hh : Nat.blt b a
      · rfl
      · have := Nat.blt_eq.mp hh; omega
    rw [h1, h2]; rfl
  · have h1 : Nat.ble a b = false := by
      cases hh : Nat.ble a b
      · rfl
      · have := Nat.ble_eq.mp hh; omega
    have h2 : Nat.blt b a = true := Nat.blt_eq.mpr (by omega)
    rw [h1, h2]; rfl

theorem pairKey_eq_shl5 (u v : Nat) :
    Nat.add u (Nat.shiftLeft v 5) = pairKey u v := by
  show u + v <<< 5 = u + 32 * v
  rw [Nat.shiftLeft_eq]; omega

theorem bitTest_eq_casesOn (m i : Nat) :
    Bool.casesOn (Nat.beq (Nat.land m (Nat.shiftLeft 1 i)) 0) true false = bitTest m i := by
  unfold bitTest; cases Nat.beq (Nat.land m (Nat.shiftLeft 1 i)) 0 <;> rfl

/-! ## §2 `L8` Kernel Twin Equivalence -/

theorem l8_take8K_eq {α : Type} (xs : List α) : L8.take8K xs = L8.take8 xs := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, r7⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

theorem l8_take64K_eq {α : Type} (xs : List α) : L8.take64K xs = L8.take64 xs := by
  iterate 64 (rcases xs with _ | ⟨_, xs⟩; · rfl)
  rfl

theorem l8_ofList2K_eq {α : Type} (l : List α) : L8.ofList2K l = L8.ofList 2 l := by
  show (L8.take64K l).1 = (L8.take64 l).1
  rw [l8_take64K_eq]

theorem l8_ofList3K_eq {α : Type} (l : List α) : L8.ofList3K l = L8.ofList 3 l := by
  cases l with
  | nil => rfl
  | cons a r =>
    simp only [L8.ofList3K, L8.ofList, l8_take64K_eq]
    generalize L8.take64 (a :: r) = q
    obtain ⟨c0, _ | ⟨b0, r0⟩⟩ := q; · rfl
    dsimp only
    generalize L8.take64 (b0 :: r0) = q
    obtain ⟨c1, _ | ⟨b1, r1⟩⟩ := q; · rfl
    dsimp only
    generalize L8.take64 (b1 :: r1) = q
    obtain ⟨c2, _ | ⟨b2, r2⟩⟩ := q; · rfl
    dsimp only
    generalize L8.take64 (b2 :: r2) = q
    obtain ⟨c3, _ | ⟨b3, r3⟩⟩ := q; · rfl
    dsimp only
    generalize L8.take64 (b3 :: r3) = q
    obtain ⟨c4, _ | ⟨b4, r4⟩⟩ := q; · rfl
    dsimp only
    generalize L8.take64 (b4 :: r4) = q
    obtain ⟨c5, _ | ⟨b5, r5⟩⟩ := q; · rfl
    dsimp only
    generalize L8.take64 (b5 :: r5) = q
    obtain ⟨c6, _ | ⟨b6, r6⟩⟩ := q; · rfl
    rfl

theorem l8_pickClamp {α : Type} (i : Nat) (c0 c1 c2 c3 c4 c5 c6 c7 : α) :
    Bool.casesOn (Nat.ble i 7) c7 (L8.pick8 i c0 c1 c2 c3 c4 c5 c6 c7) =
    (match i with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | m + 8 =>
    have h : Nat.ble (m + 8) 7 = false := by
      cases hb : Nat.ble (m + 8) 7
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    rw [h]; rfl

theorem land7_lt8 (k : Nat) : Nat.land k 7 < 8 := by
  have h : Nat.land k 7 = k % 8 := Nat.and_two_pow_sub_one_eq_mod k 3
  rw [h]; exact Nat.mod_lt k (by decide)

theorem l8_pick_land7 {α : Type} (j : Nat) (c0 c1 c2 c3 c4 c5 c6 c7 : α) :
    L8.pick8 (Nat.land j 7) c0 c1 c2 c3 c4 c5 c6 c7 =
    (match Nat.land j 7 with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7) := by
  have hi := land7_lt8 j
  generalize Nat.land j 7 = i at hi ⊢
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | m + 8, h => exact absurd h (by omega)

theorem l8_get1K_eq {α : Type} (i : Nat) (hi : i < 8) (defv : α) (t : L8 α) :
    L8.get1K i defv t = L8.get1D i defv t := by
  cases t with
  | e => rfl
  | l _ => rfl
  | n c0 c1 c2 c3 c4 c5 c6 c7 =>
    match i, hi with
    | 0, _ => cases c0 <;> rfl
    | 1, _ => cases c1 <;> rfl
    | 2, _ => cases c2 <;> rfl
    | 3, _ => cases c3 <;> rfl
    | 4, _ => cases c4 <;> rfl
    | 5, _ => cases c5 <;> rfl
    | 6, _ => cases c6 <;> rfl
    | 7, _ => cases c7 <;> rfl
    | m + 8, h => exact absurd h (by omega)

theorem l8_get2K_eq {α : Type} (k : Nat) (defv : α) (t : L8 α) :
    L8.get2K k defv t = L8.getD 2 k defv t := by
  cases t with
  | e => rfl
  | l _ => rfl
  | n c0 c1 c2 c3 c4 c5 c6 c7 =>
    show L8.get1K (Nat.land k 7) defv
        (Bool.casesOn (Nat.ble (Nat.shiftRight k 3) 7) c7
          (L8.pick8 (Nat.shiftRight k 3) c0 c1 c2 c3 c4 c5 c6 c7)) =
      L8.get1D (Nat.land k 7) defv
        (match Nat.shiftRight k 3 with
          | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7)
    rw [l8_pickClamp, l8_get1K_eq _ (land7_lt8 k)]

theorem l8_get3K_eq {α : Type} (k : Nat) (defv : α) (t : L8 α) :
    L8.get3K k defv t = L8.getD 3 k defv t := by
  cases t with
  | e => rfl
  | l _ => rfl
  | n c0 c1 c2 c3 c4 c5 c6 c7 =>
    show L8.casesOn (Bool.casesOn (Nat.ble (Nat.shiftRight k 6) 7) c7
          (L8.pick8 (Nat.shiftRight k 6) c0 c1 c2 c3 c4 c5 c6 c7)) defv (fun _ => defv)
          (fun d0 d1 d2 d3 d4 d5 d6 d7 =>
            L8.get1K (Nat.land k 7) defv
              (L8.pick8 (Nat.land (Nat.shiftRight k 3) 7) d0 d1 d2 d3 d4 d5 d6 d7)) =
      L8.get2D (Nat.land (Nat.shiftRight k 3) 7) (Nat.land k 7) defv
        (match Nat.shiftRight k 6 with
          | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7)
    rw [l8_pickClamp]
    generalize (match Nat.shiftRight k 6 with
          | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7) = s
    cases s with
    | e => rfl
    | l _ => rfl
    | n d0 d1 d2 d3 d4 d5 d6 d7 =>
      show L8.get1K (Nat.land k 7) defv
          (L8.pick8 (Nat.land (Nat.shiftRight k 3) 7) d0 d1 d2 d3 d4 d5 d6 d7) =
        L8.get1D (Nat.land k 7) defv
          (match Nat.land (Nat.shiftRight k 3) 7 with
            | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | 4 => d4 | 5 => d5 | 6 => d6 | _ => d7)
      rw [l8_pick_land7, l8_get1K_eq _ (land7_lt8 k)]

end KSound

open KSound

/-! ## §3 `buildDenseCache` helper equivalences -/

private theorem listLenK_eq {α : Type} (xs : List α) : listLenK xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => show Nat.succ (listLenK _) = _; rw [ih]; rfl

private theorem faceVertsOkK_eq (f : List Nat) : faceVertsOkK f = f.all (fun x => Nat.blt x 32) := by
  induction f with
  | nil => rfl
  | cons x xs ih =>
    show Bool.casesOn (Nat.ble x 31) false (faceVertsOkK xs) = (Nat.blt x 32 && xs.all (fun x => Nat.blt x 32))
    rw [ble_31_eq_blt_32, ih]; cases Nat.blt x 32 <;> rfl

private noncomputable def fbAux (faces : List (List Nat)) : Nat → Bool :=
  List.rec (fun n => Nat.ble n 31)
    (fun f _ ih n => List.casesOn f false fun _ _ => Bool.casesOn (faceVertsOkK f) false (ih (Nat.succ n)))
    faces

private theorem fbAux_eq (faces : List (List Nat)) (n : Nat) :
    fbAux faces n =
    (Nat.blt (n + faces.length) 32 && faces.all (fun f => Nat.blt 0 f.length && f.all (fun x => Nat.blt x 32))) := by
  induction faces generalizing n with
  | nil =>
    show Nat.ble n 31 = _
    simp only [List.length_nil, Nat.add_zero, List.all_nil, Bool.and_true]
    exact ble_31_eq_blt_32 n
  | cons f fs ih =>
    cases f with
    | nil =>
      show false = _
      simp only [List.all_cons, List.length_nil]
      have h0 : Nat.blt 0 0 = false := rfl
      rw [h0]; simp
    | cons a as =>
      show (Bool.casesOn (motive := fun _ => Bool) (faceVertsOkK (a :: as)) false (fbAux fs (Nat.succ n))) = _
      rw [faceVertsOkK_eq, ih (Nat.succ n)]
      have hl : n + ((a :: as) :: fs).length = Nat.succ n + fs.length := by
        simp only [List.length_cons]; omega
      have hp : Nat.blt 0 (a :: as).length = true := rfl
      simp only [hl, List.all_cons, hp, Bool.true_and]
      generalize (Nat.blt a 32 && as.all fun x => Nat.blt x 32) = c
      cases c <;> simp

private theorem facesBoundOkK_eq (faces : List (List Nat)) : facesBoundOkK faces = facesBoundOk faces := by
  show fbAux faces 0 = _
  rw [fbAux_eq faces 0, Nat.zero_add]; rfl

private theorem checkNodupDartsNatK_eq (rds : List RawDart) (seen : Nat) :
    checkNodupDartsNatK rds seen = checkNodupDartsNat rds seen := by
  induction rds generalizing seen with
  | nil => rfl
  | cons rd rds ih =>
    unfold checkNodupDartsNatK at ih ⊢
    dsimp only
    rw [pairKey_eq_shl5]
    simp only [checkNodupDartsNat]
    cases Nat.beq (Nat.land seen (Nat.shiftLeft 1 (pairKey rd.d.1 rd.d.2))) 0
    · rfl
    · exact ih _

private theorem buildRawDartsAllK_eq (fs : List (List Nat)) (fi di : Nat) :
    buildRawDartsAllK fs fi di = buildRawDartsAll fi di fs := by
  induction fs generalizing fi di with
  | nil => rfl
  | cons f fs ih =>
    unfold buildRawDartsAllK at ih ⊢
    rcases f with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨x, r6⟩⟩⟩⟩⟩⟩
    · dsimp only; rw [ih]; rfl
    · dsimp only; rw [ih]; rfl
    · dsimp only; rw [ih]; rfl
    · dsimp only; rw [ih]; rfl
    · dsimp only; rw [ih]; rfl
    · dsimp only; rw [ih]; rfl
    · dsimp only; rw [ih, listLenK_eq, listLenK_eq]; rfl

private theorem revAuxK_eq {α : Type} (xs acc : List α) : revAuxK xs acc = xs.reverseAux acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (x :: acc)

private theorem flattenRevK_eq (fs : List (List Nat)) (acc : List Nat) :
    flattenRevK fs acc = flattenRev fs acc := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f fs ih =>
    show flattenRevK fs (revAuxK f acc) = flattenRev fs (f.reverseAux acc)
    rw [revAuxK_eq]; exact ih _

private theorem elementsGoFastK_eq (xs : List Nat) (seen : Nat) (acc : List Nat) :
    elementsGoFastK xs seen acc = elementsGoFast xs seen acc := by
  induction xs generalizing seen acc with
  | nil => rfl
  | cons x xs ih =>
    unfold elementsGoFastK at ih ⊢
    dsimp only
    simp only [elementsGoFast]
    cases Nat.beq (Nat.land seen (Nat.shiftLeft 1 x)) 0
    · exact ih _ _
    · exact ih _ _

private theorem dedupEdgesAndIdxK_eq (rds : List RawDart) (seen ei idxNat : Nat) :
    dedupEdgesAndIdxK rds seen ei idxNat = dedupEdgesAndIdx rds seen ei idxNat := by
  induction rds generalizing seen ei idxNat with
  | nil => rfl
  | cons rd rds ih =>
    rcases rd with ⟨⟨u, v⟩, di, fi, fl, nd, pd, ndi, pdi⟩
    unfold dedupEdgesAndIdxK at ih ⊢
    dsimp only at ih ⊢
    simp only [dedupEdgesAndIdx, canonPair, pairKey_eq_shl5] at ih ⊢
    cases hb : Nat.ble u v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.beq (Nat.land seen (Nat.shiftLeft 1 (pairKey v u))) 0
      · simp only [Bool.not_false, ↓reduceIte]; exact ih _ _ _
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [ih]
    · simp only [↓reduceIte]
      cases Nat.beq (Nat.land seen (Nat.shiftLeft 1 (pairKey u v))) 0
      · simp only [Bool.not_false, ↓reduceIte]; exact ih _ _ _
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [ih]

private theorem buildNodeIdxAndMaskK_eq (vs : List Nat) (ni idxNat m : Nat) :
    buildNodeIdxAndMaskK vs ni idxNat m = buildNodeIdxAndMask ni vs idxNat m := by
  induction vs generalizing ni idxNat m with
  | nil => rfl
  | cons v vs ih => exact ih (Nat.succ ni) _ _

private theorem buildPairListMaskK_eq (ps : List (Nat × Nat)) (m : Nat) :
    buildPairListMaskK ps m = buildPairListMask ps m := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    unfold buildPairListMaskK at ih ⊢
    dsimp only
    simp only [buildPairListMask, setBit]
    rw [ble_31_eq_blt_32 p.1, ble_31_eq_blt_32 p.2, pairKey_eq_shl5 p.1 p.2, pairKey_eq_shl5 p.2 p.1]
    cases Nat.blt p.1 32 <;> cases Nat.blt p.2 32 <;> exact ih _

private theorem buildBoolMaskK_eq (bs : List Bool) (i m : Nat) :
    buildBoolMaskK bs i m = buildBoolMask i bs m := by
  induction bs generalizing i m with
  | nil => rfl
  | cons b bs ih =>
    unfold buildBoolMaskK at ih ⊢
    dsimp only
    simp only [buildBoolMask, setBit]
    cases b <;> exact ih _ _

private theorem buildRawPairNatK_eq (rds : List RawDart) (acc : Nat) :
    buildRawPairNatK rds acc = buildRawPairNat rds acc := by
  induction rds generalizing acc with
  | nil => rfl
  | cons rd rds ih =>
    unfold buildRawPairNatK at ih ⊢
    dsimp only
    rw [pairKey_eq_shl5]; exact ih _

private theorem collectNodeDartsK_eq (v baseAz baseRh : Nat) (rds : List RawDart) :
    collectNodeDartsK v baseAz baseRh rds = collectNodeDarts v baseAz baseRh rds := by
  induction rds with
  | nil => rfl
  | cons rd rds ih =>
    unfold collectNodeDartsK at ih ⊢
    dsimp only
    rw [ih]
    simp only [collectNodeDarts]
    cases Nat.beq rd.d.1 v <;> rfl

private theorem buildNodeInfosAuxK_eq (rawDarts : List RawDart) (baseLn baseRho baseAz baseRh : Nat)
    (vs : List Nat) (ni : Nat) :
    buildNodeInfosAuxK rawDarts baseLn baseRho baseAz baseRh vs ni =
    buildNodeInfosAux rawDarts baseLn baseRho baseAz baseRh ni vs := by
  induction vs generalizing ni with
  | nil => rfl
  | cons v vs ih =>
    unfold buildNodeInfosAuxK at ih ⊢
    dsimp only
    rw [collectNodeDartsK_eq, ih]; rfl

private theorem flenSel_eq (fl x0 : Nat) :
    Bool.casesOn (Nat.beq fl 3)
      (Bool.casesOn (Nat.beq fl 4)
        (Bool.casesOn (Nat.beq fl 5) (rangeAdd x0 fl)
          [x0, Nat.add x0 1, Nat.add x0 2, Nat.add x0 3, Nat.add x0 4])
        [x0, Nat.add x0 1, Nat.add x0 2, Nat.add x0 3])
      [x0, Nat.add x0 1, Nat.add x0 2] =
    (match fl with
     | 3 => [x0, Nat.add x0 1, Nat.add x0 2]
     | 4 => [x0, Nat.add x0 1, Nat.add x0 2, Nat.add x0 3]
     | 5 => [x0, Nat.add x0 1, Nat.add x0 2, Nat.add x0 3, Nat.add x0 4]
     | _ => rangeAdd x0 fl) := by
  match fl with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | m + 6 =>
    have h3 : Nat.beq (m + 6) 3 = false := by
      cases h : Nat.beq (m + 6) 3
      · rfl
      · have := Nat.beq_eq.mp h; omega
    have h4 : Nat.beq (m + 6) 4 = false := by
      cases h : Nat.beq (m + 6) 4
      · rfl
      · have := Nat.beq_eq.mp h; omega
    have h5 : Nat.beq (m + 6) 5 = false := by
      cases h : Nat.beq (m + 6) 5
      · rfl
      · have := Nat.beq_eq.mp h; omega
    rw [h3, h4, h5]; rfl

private theorem buildFaceInfosAuxK_eq (oldMask baseSol baseTau baseAz baseRh : Nat)
    (fs : List (List Nat)) (fi di : Nat) :
    buildFaceInfosAuxK oldMask baseSol baseTau baseAz baseRh fs fi di =
    buildFaceInfosAux oldMask baseSol baseTau baseAz baseRh fi di fs := by
  induction fs generalizing fi di with
  | nil => rfl
  | cons f fs ih =>
    unfold buildFaceInfosAuxK at ih ⊢
    dsimp only
    rw [ih, listLenK_eq]
    simp only [buildFaceInfosAux]
    congr 1
    congr 1
    all_goals first | rfl | exact bitTest_eq_casesOn _ _ | exact flenSel_eq _ _

private theorem mapK_eq {α β : Type} (f : α → β) (xs : List α) : mapK f xs = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => show f x :: mapK f xs = _; rw [ih]; rfl

private theorem filterMapK_eq {α β : Type} (p : α → Bool) (f : α → β) (xs : List α) :
    filterMapK p f xs = (xs.filter p).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show (Bool.casesOn (motive := fun _ => List β) (p x) (filterMapK p f xs) (f x :: filterMapK p f xs)) = _
    rw [ih]; cases hp : p x <;> simp [hp]

/-! ## §4 `Bool.rec` normal-form rewriting & `buildDenseCache_eq_spec` -/

private theorem nf_rec_tf (c : Bool) : Bool.rec (motive := fun _ => Bool) true false c = !c := by
  cases c <;> rfl

private theorem nf_ite {α : Type} (c : Bool) [inst : Decidable (c = true)] (a b : α) :
    @ite α (c = true) inst a b = Bool.rec (motive := fun _ => α) b a c := by
  cases c
  · exact ite_eq_right Bool.false_ne_true
  · exact ite_eq_left rfl

private theorem nf_rec_not {α : Type} (c : Bool) (f t : α) :
    Bool.rec (motive := fun _ => α) f t (!c) = Bool.rec (motive := fun _ => α) t f c := by
  cases c <;> rfl

private theorem nf_or (a b : Bool) : (a || b) = Bool.rec (motive := fun _ => Bool) b true a := by
  cases a <;> rfl

private theorem nf_rec_rec {α : Type} (c x y : Bool) (f t : α) :
    Bool.rec (motive := fun _ => α) f t (Bool.rec (motive := fun _ => Bool) x y c) =
    Bool.rec (motive := fun _ => α) (Bool.rec (motive := fun _ => α) f t x)
      (Bool.rec (motive := fun _ => α) f t y) c := by
  cases c <;> rfl

private theorem nf_isEmpty {β : Type} (q : List β) :
    (!q.isEmpty) = List.rec (motive := fun _ => Bool) false (fun _ _ _ => true) q := by
  cases q <;> rfl

public theorem buildDenseCache_eq_spec (fs : DenseFaceState) :
    buildDenseCache fs = buildDenseCacheSpec fs := by
  show buildDenseCacheK fs = _
  unfold buildDenseCacheK buildDenseCacheSpec elementsOfFacesFast
  simp only [nf_ite]
  simp only [facesBoundOkK_eq, buildRawDartsAllK_eq, checkNodupDartsNatK_eq, flattenRevK_eq,
    elementsGoFastK_eq, dedupEdgesAndIdxK_eq, listLenK_eq, buildNodeIdxAndMaskK_eq,
    buildRawPairNatK_eq, buildBoolMaskK_eq, buildPairListMaskK_eq, buildNodeInfosAuxK_eq,
    buildFaceInfosAuxK_eq, mapK_eq, filterMapK_eq, l8_ofList2K_eq, l8_ofList3K_eq, l8_get2K_eq,
    pairKey_eq_shl5, bitTest, getRawPairWord, ble_eq_not_blt,
    nf_rec_tf, nf_rec_not, nf_or, nf_rec_rec, nf_isEmpty]

end Kepler.Text.LP.DenseCore.Core
