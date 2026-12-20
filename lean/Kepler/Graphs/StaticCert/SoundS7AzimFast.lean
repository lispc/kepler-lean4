/-
  Pure-`Init` Soundness Equivalence for `CheckerS7AzimFast.pruneAzimTauS7AFast` (v2)
  (`Kepler.Graphs.StaticCert.SoundS7AzimFast`).

  Proves `pruneAzimTauS7AFast_imp : pruneAzimTauS7AFast maxFace P pay = true → pruneAzimTauS7A maxFace P pay = true`
  with ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticCert.CheckerS7AzimFast

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Basic Pure-`Init` Arithmetic & `Bool.rec` Helpers -/

private theorem nzero_add (a : Nat) : Nat.add 0 a = a := Nat.zero_add a
private theorem nadd_zero (a : Nat) : Nat.add a 0 = a := Nat.add_zero a
private theorem nadd_assoc (a b c : Nat) : Nat.add (Nat.add a b) c = Nat.add a (Nat.add b c) := Nat.add_assoc a b c
private theorem nmul_one (a : Nat) : Nat.mul a 1 = a := Nat.mul_one a

private theorem bool_rec_eq_ite' {α : Type} (c : Bool) (t f : α) :
    Bool.rec f t c = if c = true then t else f := by cases c <;> rfl

private theorem option_rec_eq_match {α β : Type} (o : Option α) (n : β) (s : α → β) :
    Option.rec n s o = match o with | none => n | some a => s a := by cases o <;> rfl

private theorem az_ble_eq_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · have := Nat.ble_eq.mp hb; omega

private theorem az_ble_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases hb : Nat.ble a b
  · symm; exact decide_eq_false fun h => by rw [Nat.ble_eq.mpr h] at hb; cases hb
  · symm; exact decide_eq_true (Nat.ble_eq.mp hb)

private theorem az_beq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  cases hb : Nat.beq a b
  · symm; exact decide_eq_false fun h => by rw [Nat.beq_eq.mpr h] at hb; cases hb
  · symm; exact decide_eq_true (Nat.beq_eq.mp hb)

private theorem nat_mul_shiftLeft_one (c s : Nat) : Nat.mul c (Nat.shiftLeft 1 s) = Nat.shiftLeft c s := by
  change c * (1 <<< s) = c <<< s
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]

private theorem nat_shl_add_shl (x a b : Nat) :
    Nat.shiftLeft (Nat.shiftLeft x (Nat.shiftLeft a 6)) (Nat.shiftLeft b 6) =
    Nat.shiftLeft x (Nat.shiftLeft (Nat.add a b) 6) := by
  change (x <<< (a <<< 6)) <<< (b <<< 6) = x <<< ((a + b) <<< 6)
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul, Nat.pow_add, Nat.mul_assoc]

private theorem nat_blt_add_eq (a b : Nat) (h : Bool) :
    ((h || Nat.blt 0 a) || Nat.blt 0 b) = (h || Nat.blt 0 (Nat.add a b)) := by
  cases h
  · cases a <;> cases b <;> rfl
  · rfl

private theorem nat_land_mask_eq_mod (x s : Nat) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 s) 1) = x % 2 ^ s := by
  change x &&& ((1 <<< s) - 1) = x % 2 ^ s
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

private theorem two_pow_add_lt {a b : Nat} (ha : a < 2 ^ b) : a + 2 ^ b < 2 ^ (b + 1) := by
  rw [Nat.pow_succ]; omega

private theorem pow_le_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

private theorem listLenAux_eq_len {α : Type} (l : List α) (acc : Nat) :
    listLenAux l acc = acc + l.length := by
  induction l generalizing acc with
  | nil => simp [listLenAux]
  | cons _ xs ih =>
    simp only [listLenAux, List.length_cons]
    rw [ih]; omega

private theorem shl_1_64_eq (col : Nat) :
    Nat.shiftLeft 1 (Nat.shiftLeft col 6) = 2 ^ (col * 64) := by
  change 1 <<< (col <<< 6) = 2 ^ (col * 64)
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq]

private theorem shl_u_add_col (u sM col : Nat) :
    Nat.shiftLeft (Nat.shiftLeft 1 (Nat.shiftLeft col 6)) (Nat.mul u sM) =
    Nat.shiftLeft 1 (Nat.add (Nat.mul u sM) (Nat.shiftLeft col 6)) := by
  change (1 <<< (col <<< 6)) <<< (u * sM) = 1 <<< (u * sM + col <<< 6)
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_add, Nat.mul_comm]

/-! ## §2 `azRep64` & `azFinishFast` Equivalence -/

private theorem azAddRangeP_eq_rep (base c n a t : Nat) (cont : Nat → Nat → Bool) :
    azAddRangeP base c n a t cont =
    cont (Nat.add a (Nat.shiftLeft (Nat.mul c (azRep64 n)) (Nat.shiftLeft base 6)))
         (Nat.add t (Nat.mul c n)) := by
  induction n generalizing base a t with
  | zero =>
    unfold azAddRangeP azRep64
    rw [show Nat.mul c 0 = 0 from Nat.mul_zero c, show Nat.shiftLeft 0 (Nat.shiftLeft base 6) = 0 from by
      change 0 <<< _ = 0; rw [Nat.shiftLeft_eq, Nat.zero_mul], nadd_zero, nadd_zero]
  | succ n ih =>
    simp only [azAddRangeP, azAddSlot]
    rw [ih]
    congr 1
    · change a + c <<< (base <<< 6) + (c * azRep64 n) <<< ((base + 1) <<< 6) =
        a + (c * (1 + azRep64 n <<< 64)) <<< (base <<< 6)
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_assoc]
      congr 1; congr 1
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, show (2 : Nat) ^ 6 = 64 from rfl]
    · change t + c + c * n = t + c * (n + 1)
      rw [Nat.mul_succ]; omega

private theorem azCloseOneFast_eq (lo hi : Nat) (hasHi : Bool) (dShift aP aN gp gn : Nat)
    (cont : Nat → Nat → Nat → Nat → Bool) :
    azCloseOneFast lo hi hasHi dShift aP aN gp gn cont =
    azCloseOne lo hi hasHi dShift aP aN gp gn cont := by
  unfold azCloseOneFast azCloseOne
  dsimp only
  cases h0 : (Nat.beq (Nat.land aP azMask64) 0 && Nat.beq (Nat.add (Nat.land aN azMask64) dShift) 0) with
  | false =>
    cases Nat.ble (Nat.land aP azMask64) (Nat.add (Nat.land aN azMask64) dShift) <;>
      cases hasHi <;> rfl
  | true =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at h0
    simp only [h0.1, h0.2, show Nat.ble 0 0 = true from rfl, show Nat.sub 0 0 = 0 from rfl,
      show Nat.mul 0 lo = 0 from Nat.zero_mul lo, nadd_zero, ↓reduceIte]

private theorem azCloseConstFast_eq (n lo hi : Nat) (hasHi : Bool) (dShift aP aN gp gn : Nat)
    (cont : Nat → Nat → Nat → Nat → Bool) :
    azCloseConstFast n lo hi hasHi dShift aP aN gp gn cont =
    azCloseConst n lo hi hasHi dShift aP aN gp gn cont := by
  induction n generalizing aP aN gp gn with
  | zero => rfl
  | succ n ih =>
    unfold azCloseConstFast azCloseConst
    dsimp only
    cases hg : (Nat.beq dShift 0 && Nat.beq aP 0 && Nat.beq aN 0) with
    | false =>
      rw [azCloseOneFast_eq]
      dsimp only
      congr 1; funext aP' aN' gp' gn'; exact ih _ _ _ _
    | true =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at hg
      obtain ⟨⟨hd, hp⟩, hn⟩ := hg
      subst hd; subst hp; subst hn
      simp only [azCloseOne, show Nat.land 0 azMask64 = 0 from rfl, show Nat.shiftRight 0 64 = 0 from rfl,
        nadd_zero, show Nat.ble 0 0 = true from rfl, show Nat.sub 0 0 = 0 from rfl,
        show Nat.mul 0 lo = 0 from Nat.zero_mul lo, ↓reduceIte]
      have hzero : ∀ (m gp' gn' : Nat), azCloseConst m lo hi hasHi 0 0 0 gp' gn' cont = cont 0 0 gp' gn' := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m ihm =>
          intro gp' gn'
          simp only [azCloseConst, azCloseOne, show Nat.land 0 azMask64 = 0 from rfl,
            show Nat.shiftRight 0 64 = 0 from rfl, nadd_zero, show Nat.ble 0 0 = true from rfl,
            show Nat.sub 0 0 = 0 from rfl, show Nat.mul 0 lo = 0 from Nat.zero_mul lo, ↓reduceIte]
          exact ihm gp' gn'
      exact (hzero n gp gn).symm

private theorem azCloseTauFFast_eq (dShift : Nat) (fs : List (List Nat)) (aP aN gp gn : Nat)
    (cont : Nat → Nat → Nat → Nat → Bool) :
    azCloseTauFFast dShift fs aP aN gp gn cont =
    azCloseTauF dShift fs aP aN gp gn cont := by
  induction fs generalizing aP aN gp gn with
  | nil => rfl
  | cons f fs ih =>
    unfold azCloseTauFFast azCloseTauF
    rw [azCloseOneFast_eq]
    congr 1; funext aP' aN' gp' gn'; exact ih _ _ _ _

private theorem azCloseFaceDartsFast_eq (isR : Bool) (fs : List (List Nat)) (aP aN gp gn : Nat)
    (cont : Nat → Nat → Nat → Nat → Bool) :
    azCloseFaceDartsFast isR fs aP aN gp gn cont =
    azCloseFaceDarts isR fs aP aN gp gn cont := by
  induction fs generalizing aP aN gp gn with
  | nil => rfl
  | cons f fs ih =>
    unfold azCloseFaceDartsFast azCloseFaceDarts
    dsimp only
    have hlo : Bool.rec 1150000 852000 (Nat.beq (listLenAux f 0) 3) =
        if Nat.beq (listLenAux f 0) 3 = true then 852000 else 1150000 := by
      cases Nat.beq (listLenAux f 0) 3 <;> rfl
    have hhi : Bool.rec (Bool.rec 3141593 1893000 (Nat.beq (listLenAux f 0) 3))
        (Bool.rec 3693000 2226000 (Nat.beq (listLenAux f 0) 3)) isR =
        if isR = true then if Nat.beq (listLenAux f 0) 3 = true then 2226000 else 3693000
        else if Nat.beq (listLenAux f 0) 3 = true then 1893000 else 3141593 := by
      cases isR <;> cases Nat.beq (listLenAux f 0) 3 <;> rfl
    rw [hlo, hhi, azCloseConstFast_eq]
    congr 1; funext aP' aN' gp' gn'; exact ih _ _ _ _

private theorem azFinishFast_eq (P : PeelState) (m : AzMeta) (D aP aN tP tN gp gn : Nat) :
    azFinishFast P m D aP aN tP tN gp gn = azFinish P m D aP aN tP tN gp gn := by
  unfold azFinishFast azFinish
  cases (Nat.ble (Nat.succ tP) azLim64 && Nat.ble (Nat.succ tN) azLim64)
  · rfl
  · dsimp only
    rw [azCloseTauFFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseConstFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseConstFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseConstFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseConstFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseFaceDartsFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseFaceDartsFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseConstFast_eq]; congr 1; funext aP aN gp gn
    rw [azCloseConstFast_eq]

/-! ## §3 Bit-Packed Slice Representation -/

private def PackedRep (s : Nat) (f : Nat → Nat) (p : Nat) : Prop :=
  (∀ v, f v < 2 ^ s) ∧
  (∀ v, (p / 2 ^ (v * s)) % 2 ^ s = f v)

private theorem packedRep_zero (s : Nat) : PackedRep s (fun _ => 0) 0 :=
  ⟨fun _ => Nat.two_pow_pos s, fun _ => by simp⟩

private theorem packedRep_getSlice {s : Nat} {f : Nat → Nat} {p : Nat} (h : PackedRep s f p) (v : Nat) :
    azGetSlice p v s (Nat.sub (Nat.shiftLeft 1 s) 1) = f v := by
  unfold azGetSlice
  rw [nat_land_mask_eq_mod]
  change (p >>> (v * s)) % 2 ^ s = f v
  rw [Nat.shiftRight_eq_div_pow]
  exact h.2 v

private theorem packedRep_getCnt {f : Nat → Nat} {p : Nat} (h : PackedRep 9 f p) (v : Nat) :
    azGetCnt p v = f v := by
  unfold azGetCnt
  change (p >>> (v * 9)) &&& 511 = f v
  rw [Nat.shiftRight_eq_div_pow, show (511 : Nat) = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact h.2 v

private theorem packedRep_add {s : Nat} {f : Nat → Nat} {p : Nat} (h : PackedRep s f p)
    (u bit : Nat) (hbit : f u + bit < 2 ^ s) :
    PackedRep s (fun v => if v = u then f v + bit else f v)
      (Nat.add p (Nat.shiftLeft bit (Nat.mul u s))) := by
  change PackedRep s _ (p + bit <<< (u * s))
  rw [Nat.shiftLeft_eq]
  have hS : 0 < 2 ^ s := Nat.two_pow_pos s
  refine ⟨fun v => by by_cases hvu : v = u; subst hvu; simp [hbit]; simp [hvu, h.1 v], fun v => ?_⟩
  by_cases hvu : v = u
  · subst hvu
    simp only [↓reduceIte]
    rw [Nat.add_mul_div_right p bit (Nat.two_pow_pos (v * s))]
    rw [Nat.add_mod, h.2 v, Nat.mod_eq_of_lt (by omega : bit < 2 ^ s), Nat.mod_eq_of_lt hbit]
  · simp only [hvu, ↓reduceIte]
    by_cases hlt : v < u
    · have hgap : u * s = v * s + (s + (u - v - 1) * s) := by
        have : u = v + (1 + (u - v - 1)) := by omega
        calc u * s = (v + (1 + (u - v - 1))) * s := by rw [← this]
          _ = v * s + (1 * s + (u - v - 1) * s) := by rw [Nat.add_mul, Nat.add_mul]
          _ = v * s + (s + (u - v - 1) * s) := by rw [Nat.one_mul]
      have hpow : 2 ^ (u * s) = 2 ^ ((u - v - 1) * s) * 2 ^ s * 2 ^ (v * s) := by
        rw [hgap, Nat.pow_add, Nat.pow_add, Nat.mul_comm (2 ^ s) (2 ^ ((u - v - 1) * s))]
        exact Nat.mul_comm (2 ^ (v * s)) _
      rw [hpow, show bit * (2 ^ ((u - v - 1) * s) * 2 ^ s * 2 ^ (v * s)) =
        (bit * 2 ^ ((u - v - 1) * s) * 2 ^ s) * 2 ^ (v * s) by simp only [Nat.mul_assoc]]
      rw [Nat.add_mul_div_right p _ (Nat.two_pow_pos (v * s))]
      rw [Nat.add_mul_mod_self_right]
      exact h.2 v
    · have hgt : u < v := by omega
      have hgap : v * s = (u + 1) * s + (v - u - 1) * s := by
        have : v = (u + 1) + (v - u - 1) := by omega
        calc v * s = ((u + 1) + (v - u - 1)) * s := by rw [← this]
          _ = (u + 1) * s + (v - u - 1) * s := Nat.add_mul _ _ _
      have hsplit : (p + bit * 2 ^ (u * s)) / 2 ^ ((u + 1) * s) = p / 2 ^ ((u + 1) * s) := by
        have hpu : 2 ^ ((u + 1) * s) = 2 ^ s * 2 ^ (u * s) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        have hdiv : p / 2 ^ ((u + 1) * s) = (p / 2 ^ (u * s)) / 2 ^ s := by
          rw [hpu, Nat.mul_comm (2 ^ s), Nat.div_div_eq_div_mul]
        have hdiv' : (p + bit * 2 ^ (u * s)) / 2 ^ ((u + 1) * s) =
            ((p + bit * 2 ^ (u * s)) / 2 ^ (u * s)) / 2 ^ s := by
          rw [hpu, Nat.mul_comm (2 ^ s), Nat.div_div_eq_div_mul]
        rw [hdiv, hdiv', Nat.add_mul_div_right p bit (Nat.two_pow_pos (u * s))]
        have hq := Nat.div_add_mod (p / 2 ^ (u * s)) (2 ^ s)
        rw [h.2 u] at hq
        calc (p / 2 ^ (u * s) + bit) / 2 ^ s
            = ((2 ^ s * (p / 2 ^ (u * s) / 2 ^ s) + f u) + bit) / 2 ^ s := by rw [hq]
          _ = ((f u + bit) + 2 ^ s * (p / 2 ^ (u * s) / 2 ^ s)) / 2 ^ s := by
              rw [Nat.add_assoc, Nat.add_comm]
          _ = p / 2 ^ (u * s) / 2 ^ s := by
              rw [Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt hbit, Nat.zero_add]
      have hdiv_v : ∀ x, x / 2 ^ (v * s) = (x / 2 ^ ((u + 1) * s)) / 2 ^ ((v - u - 1) * s) := by
        intro x; rw [hgap, Nat.pow_add, Nat.div_div_eq_div_mul]
      rw [hdiv_v (p + bit * 2 ^ (u * s)), hsplit, ← hdiv_v p]
      exact h.2 v

private theorem packedRep_ext {s : Nat} {f g : Nat → Nat} {p : Nat}
    (h : PackedRep s f p) (heq : ∀ v, f v = g v) : PackedRep s g p :=
  ⟨fun v => heq v ▸ h.1 v, fun v => heq v ▸ h.2 v⟩

/-! ## §4 Packing Specifications for Darts, Dedup Tau, Finals, and Holes -/

private theorem azPackDarts_spec (sM : Nat) (us : List Nat) (col : Nat)
    (hcol : (col + us.length) * 64 ≤ sM)
    (fD fC : Nat → Nat) (dM aC cBound : Nat)
    (hrepD : PackedRep sM fD dM) (hrepC : PackedRep 9 fC aC)
    (hDbd : ∀ v, fD v < 2 ^ (col * 64))
    (hCbd : ∀ v, fC v ≤ cBound) (hcCap : cBound + us.length ≤ 511)
    (cont : Nat → Nat → Bool) :
    ∃ (gD gC : Nat → Nat) (dM' aC' : Nat),
      azPackDarts col sM us dM aC cont = cont dM' aC' ∧
      PackedRep sM (fun v => fD v + gD v) dM' ∧
      PackedRep 9 (fun v => fC v + gC v) aC' ∧
      (∀ v, fD v + gD v < 2 ^ ((col + us.length) * 64)) ∧
      (∀ v, fC v + gC v ≤ cBound + us.length) ∧
      ∀ (v base mult a0 t0 : Nat) (hit : Bool) (k : Nat → Nat → Bool → Bool),
        let c := Nat.mul mult azSC
        azAddFaceVertSlot v (Nat.add base 0) col mult us a0 t0 hit k =
        k (Nat.add a0 (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft base 6)))
          (Nat.add t0 (Nat.mul c (gC v)))
          (hit || Nat.blt 0 (gC v)) := by
  induction us generalizing col fD fC dM aC cBound with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, dM, aC, rfl,
      packedRep_ext hrepD fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrepC fun _ => (Nat.add_zero _).symm,
      by simpa using hDbd, by simpa using hCbd, fun _ _ _ _ _ _ _ => ?_⟩
    simp [azAddFaceVertSlot, show Nat.blt 0 0 = false from rfl]
  | cons u us ih =>
    have hbit_lt : fD u + Nat.shiftLeft 1 (Nat.shiftLeft col 6) < 2 ^ ((col + 1) * 64) := by
      have h1 : fD u + 2 ^ (col * 64) < 2 ^ (col * 64 + 1) := two_pow_add_lt (hDbd u)
      have h2 : 2 ^ (col * 64 + 1) ≤ 2 ^ ((col + 1) * 64) := pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega)
      rw [shl_1_64_eq]; omega
    have hltS : fD u + Nat.shiftLeft 1 (Nat.shiftLeft col 6) < 2 ^ sM :=
      Nat.lt_of_lt_of_le hbit_lt (pow_le_pow (by simp only [List.length_cons] at hcol; omega))
    have hltC : fC u + 1 < 2 ^ 9 := by
      have := hCbd u; simp only [List.length_cons] at hcCap; omega
    have hrepD1 := packedRep_add hrepD u (Nat.shiftLeft 1 (Nat.shiftLeft col 6)) hltS
    have hrepC1 := packedRep_add hrepC u 1 hltC
    have hDbd1 : ∀ v, (if v = u then fD v + Nat.shiftLeft 1 (Nat.shiftLeft col 6) else fD v) < 2 ^ ((col + 1) * 64) := by
      intro v; by_cases hvu : v = u
      · subst hvu; simpa using hbit_lt
      · simp only [hvu, ↓reduceIte]
        exact Nat.lt_of_lt_of_le (hDbd v) (pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
    have hCbd1 : ∀ v, (if v = u then fC v + 1 else fC v) ≤ cBound + 1 := by
      intro v; by_cases hvu : v = u
      · subst hvu; simp only [↓reduceIte]; have := hCbd v; omega
      · simp only [hvu, ↓reduceIte]; have := hCbd v; omega
    have hcol' : (Nat.add col 1 + us.length) * 64 ≤ sM := by
      simp only [List.length_cons] at hcol; change (col + 1 + us.length) * 64 ≤ sM; omega
    have hcCap' : cBound + 1 + us.length ≤ 511 := by
      simp only [List.length_cons] at hcCap; omega
    obtain ⟨gD, gC, dM', aC', hstep, hrD', hrC', hDb', hCb', hk⟩ :=
      ih (Nat.add col 1) hcol'
        (fun v => if v = u then fD v + Nat.shiftLeft 1 (Nat.shiftLeft col 6) else fD v)
        (fun v => if v = u then fC v + 1 else fC v)
        (Nat.add dM (Nat.shiftLeft (Nat.shiftLeft 1 (Nat.shiftLeft col 6)) (Nat.mul u sM)))
        (Nat.add aC (Nat.shiftLeft 1 (Nat.mul u 9)))
        (cBound + 1) hrepD1 hrepC1 hDbd1 hCbd1 hcCap'
    refine ⟨fun v => (if v = u then Nat.shiftLeft 1 (Nat.shiftLeft col 6) else 0) + gD v,
            fun v => (if v = u then 1 else 0) + gC v,
            dM', aC', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [azPackDarts, ← shl_u_add_col]; exact hstep
    · exact packedRep_ext hrD' fun v => by by_cases hvu : v = u <;> simp [hvu, Nat.add_assoc]
    · exact packedRep_ext hrC' fun v => by by_cases hvu : v = u <;> simp [hvu, Nat.add_assoc]
    · intro v; have := hDb' v
      have he : Nat.add col 1 + us.length = col + (u :: us).length := by simp [List.length_cons]; omega
      rw [he] at this; by_cases hvu : v = u <;> simp [hvu] at this ⊢ <;> omega
    · intro v; have := hCb' v
      simp only [List.length_cons] at this ⊢; by_cases hvu : v = u <;> simp [hvu] at this ⊢ <;> omega
    · intro v base mult a0 t0 hit k
      dsimp only
      have huv_eq : (Nat.beq u v = true) ↔ (v = u) := by rw [Nat.beq_eq]; exact eq_comm
      simp only [azAddFaceVertSlot]
      by_cases hvu : v = u
      · subst hvu
        have hbt : Nat.beq v v = true := Nat.beq_refl v
        simp only [hbt, ↓reduceIte, azAddSlot]
        rw [hk v base mult _ _ true k]
        congr 1
        · change a0 + (mult * azSC) <<< ((base + 0 + col) <<< 6) +
            (mult * azSC * gD v) <<< (base <<< 6) =
            a0 + (mult * azSC * (1 <<< (col <<< 6) + gD v)) <<< (base <<< 6)
          have h1 : (mult * azSC) <<< ((base + 0 + col) <<< 6) =
              (mult * azSC * (1 <<< (col <<< 6))) <<< (base <<< 6) := by
            simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.add_zero, Nat.add_mul, Nat.pow_add,
              Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, show (2 : Nat) ^ 6 = 64 from rfl]
          rw [h1]
          simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.add_assoc]
        · change t0 + mult * azSC + mult * azSC * gC v = t0 + mult * azSC * (1 + gC v)
          rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        · rw [show Nat.blt 0 (1 + gC v) = true from Nat.blt_eq.mpr (by omega), Bool.or_true, Bool.true_or]
      · have hbf : Nat.beq u v = false := by
          cases hh : Nat.beq u v
          · rfl
          · exact absurd (huv_eq.mp hh) hvu
        simp only [hbf, hvu, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact hk v base mult a0 t0 hit k

private theorem azAddFaceVertSlot_base (v base off col mult : Nat) (us : List Nat) (a0 t0 : Nat) (hit : Bool)
    (k : Nat → Nat → Bool → Bool) :
    azAddFaceVertSlot v (Nat.add base off) col mult us a0 t0 hit k =
    azAddFaceVertSlot v (Nat.add base 0) (Nat.add off col) mult us a0 t0 hit k := by
  induction us generalizing col a0 t0 hit with
  | nil => rfl
  | cons u us ih =>
    simp only [azAddFaceVertSlot, show Nat.add (Nat.add base off) col = Nat.add (Nat.add base 0) (Nat.add off col) by
      change base + off + col = base + 0 + (off + col); omega]
    have hstep : ∀ a' t' h',
        azAddFaceVertSlot v (Nat.add base off) (Nat.add col 1) mult us a' t' h' k =
        azAddFaceVertSlot v (Nat.add base 0) (Nat.add (Nat.add off col) 1) mult us a' t' h' k := by
      intro a' t' h'
      rw [ih (Nat.add col 1) a' t' h',
        show Nat.add off (Nat.add col 1) = Nat.add (Nat.add off col) 1 by change off + (col + 1) = off + col + 1; omega]
    cases Nat.beq u v <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact hstep _ _ _

private theorem azPackTauDedup_spec (col sT sTF : Nat) (isTri isTQ : Bool)
    (hcolT : (col + 1) * 64 ≤ sT) (hcolTF : (col + 1) * 64 ≤ sTF)
    (f : List Nat) (fT fTC fR fRC fQ fQC : Nat → Nat)
    (tM tC triM triC tqM tqC cBound : Nat)
    (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC)
    (hrR : PackedRep sTF fR triM) (hrRC : PackedRep 9 fRC triC)
    (hrQ : PackedRep sTF fQ tqM) (hrQC : PackedRep 9 fQC tqC)
    (hbT : ∀ v, fT v < 2 ^ (col * 64)) (hbR : ∀ v, fR v < 2 ^ (col * 64)) (hbQ : ∀ v, fQ v < 2 ^ (col * 64))
    (hcT : ∀ v, fTC v ≤ cBound) (hcR : ∀ v, fRC v ≤ cBound) (hcQ : ∀ v, fQC v ≤ cBound)
    (hcCap : cBound + 1 ≤ 511)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    let bit := Nat.shiftLeft 1 (Nat.shiftLeft col 6)
    ∃ tM' tC' triM' triC' tqM' tqC',
      azPackTauDedup col sT sTF isTri isTQ f [] tM tC triM triC tqM tqC cont =
        cont tM' tC' triM' triC' tqM' tqC' ∧
      PackedRep sT (fun v => fT v + if natContains v f then bit else 0) tM' ∧
      PackedRep 9 (fun v => fTC v + if natContains v f then 1 else 0) tC' ∧
      PackedRep sTF (fun v => fR v + if isTri && natContains v f then bit else 0) triM' ∧
      PackedRep 9 (fun v => fRC v + if isTri && natContains v f then 1 else 0) triC' ∧
      PackedRep sTF (fun v => fQ v + if isTQ && natContains v f then bit else 0) tqM' ∧
      PackedRep 9 (fun v => fQC v + if isTQ && natContains v f then 1 else 0) tqC' ∧
      (∀ v, (fT v + if natContains v f then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
      (∀ v, (fR v + if isTri && natContains v f then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
      (∀ v, (fQ v + if isTQ && natContains v f then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
      (∀ v, (fTC v + if natContains v f then 1 else 0) ≤ cBound + 1) ∧
      (∀ v, (fRC v + if isTri && natContains v f then 1 else 0) ≤ cBound + 1) ∧
      (∀ v, (fQC v + if isTQ && natContains v f then 1 else 0) ≤ cBound + 1) := by
  dsimp only
  let bit := Nat.shiftLeft 1 (Nat.shiftLeft col 6)
  have hgen : ∀ (us seen : List Nat) (fT fTC fR fRC fQ fQC : Nat → Nat)
      (tM tC triM triC tqM tqC : Nat),
      PackedRep sT fT tM → PackedRep 9 fTC tC →
      PackedRep sTF fR triM → PackedRep 9 fRC triC →
      PackedRep sTF fQ tqM → PackedRep 9 fQC tqC →
      (∀ v, if natContains v seen then fT v < 2 ^ ((col + 1) * 64) else fT v < 2 ^ (col * 64)) →
      (∀ v, if natContains v seen then fR v < 2 ^ ((col + 1) * 64) else fR v < 2 ^ (col * 64)) →
      (∀ v, if natContains v seen then fQ v < 2 ^ ((col + 1) * 64) else fQ v < 2 ^ (col * 64)) →
      (∀ v, if natContains v seen then fTC v ≤ cBound + 1 else fTC v ≤ cBound) →
      (∀ v, if natContains v seen then fRC v ≤ cBound + 1 else fRC v ≤ cBound) →
      (∀ v, if natContains v seen then fQC v ≤ cBound + 1 else fQC v ≤ cBound) →
      ∃ tM' tC' triM' triC' tqM' tqC',
        azPackTauDedup col sT sTF isTri isTQ us seen tM tC triM triC tqM tqC cont =
          cont tM' tC' triM' triC' tqM' tqC' ∧
        PackedRep sT (fun v => fT v + if natContains v us && !natContains v seen then bit else 0) tM' ∧
        PackedRep 9 (fun v => fTC v + if natContains v us && !natContains v seen then 1 else 0) tC' ∧
        PackedRep sTF (fun v => fR v + if isTri && (natContains v us && !natContains v seen) then bit else 0) triM' ∧
        PackedRep 9 (fun v => fRC v + if isTri && (natContains v us && !natContains v seen) then 1 else 0) triC' ∧
        PackedRep sTF (fun v => fQ v + if isTQ && (natContains v us && !natContains v seen) then bit else 0) tqM' ∧
        PackedRep 9 (fun v => fQC v + if isTQ && (natContains v us && !natContains v seen) then 1 else 0) tqC' ∧
        (∀ v, (fT v + if natContains v us && !natContains v seen then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
        (∀ v, (fR v + if isTri && (natContains v us && !natContains v seen) then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
        (∀ v, (fQ v + if isTQ && (natContains v us && !natContains v seen) then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
        (∀ v, (fTC v + if natContains v us && !natContains v seen then 1 else 0) ≤ cBound + 1) ∧
        (∀ v, (fRC v + if isTri && (natContains v us && !natContains v seen) then 1 else 0) ≤ cBound + 1) ∧
        (∀ v, (fQC v + if isTQ && (natContains v us && !natContains v seen) then 1 else 0) ≤ cBound + 1) := by
    intro us; induction us with
    | nil =>
      intro seen fT fTC fR fRC fQ fQC tM tC triM triC tqM tqC
        p1 p2 p3 p4 p5 p6 b1 b2 b3 c1 c2 c3
      refine ⟨tM, tC, triM, triC, tqM, tqC, rfl,
        packedRep_ext p1 fun _ => by simp [natContains],
        packedRep_ext p2 fun _ => by simp [natContains],
        packedRep_ext p3 fun _ => by simp [natContains],
        packedRep_ext p4 fun _ => by simp [natContains],
        packedRep_ext p5 fun _ => by simp [natContains],
        packedRep_ext p6 fun _ => by simp [natContains],
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals intro v
      · have h := b1 v; simp only [natContains, Bool.false_and, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h
        · exact Nat.lt_of_lt_of_le h (pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
        · exact h
      · have h := b2 v; simp only [natContains, Bool.false_and, Bool.and_false, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h
        · exact Nat.lt_of_lt_of_le h (pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
        · exact h
      · have h := b3 v; simp only [natContains, Bool.false_and, Bool.and_false, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h
        · exact Nat.lt_of_lt_of_le h (pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
        · exact h
      · have h := c1 v; simp only [natContains, Bool.false_and, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> omega
      · have h := c2 v; simp only [natContains, Bool.false_and, Bool.and_false, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> omega
      · have h := c3 v; simp only [natContains, Bool.false_and, Bool.and_false, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> omega
    | cons u us ih =>
      intro seen fT fTC fR fRC fQ fQC tM tC triM triC tqM tqC
        p1 p2 p3 p4 p5 p6 b1 b2 b3 c1 c2 c3
      cases hs : natContains u seen with
      | true =>
        obtain ⟨tM', tC', triM', triC', tqM', tqC', hstep, r1, r2, r3, r4, r5, r6,
          q1, q2, q3, q4, q5, q6⟩ := ih seen fT fTC fR fRC fQ fQC tM tC triM triC tqM tqC
            p1 p2 p3 p4 p5 p6 b1 b2 b3 c1 c2 c3
        have hinc : ∀ v, (natContains v (u :: us) && !natContains v seen) =
            (natContains v us && !natContains v seen) := by
          intro v; simp only [natContains]
          by_cases hvu : Nat.beq v u = true
          · have heq : v = u := Nat.beq_eq.mp hvu; subst heq; simp [hs]
          · simp [Bool.eq_false_iff.mpr hvu]
        refine ⟨tM', tC', triM', triC', tqM', tqC',
          by unfold azPackTauDedup; rw [hs]; exact hstep,
          packedRep_ext r1 fun v => by simp [hinc v],
          packedRep_ext r2 fun v => by simp [hinc v],
          packedRep_ext r3 fun v => by simp [hinc v],
          packedRep_ext r4 fun v => by simp [hinc v],
          packedRep_ext r5 fun v => by simp [hinc v],
          packedRep_ext r6 fun v => by simp [hinc v],
          fun v => by simpa [hinc v] using q1 v,
          fun v => by simpa [hinc v] using q2 v,
          fun v => by simpa [hinc v] using q3 v,
          fun v => by simpa [hinc v] using q4 v,
          fun v => by simpa [hinc v] using q5 v,
          fun v => by simpa [hinc v] using q6 v⟩
      | false =>
        have hbTu : fT u < 2 ^ (col * 64) := by have := b1 u; simp [hs] at this; exact this
        have hbRu : fR u < 2 ^ (col * 64) := by have := b2 u; simp [hs] at this; exact this
        have hbQu : fQ u < 2 ^ (col * 64) := by have := b3 u; simp [hs] at this; exact this
        have hcTu : fTC u ≤ cBound := by have := c1 u; simp [hs] at this; exact this
        have hcRu : fRC u ≤ cBound := by have := c2 u; simp [hs] at this; exact this
        have hcQu : fQC u ≤ cBound := by have := c3 u; simp [hs] at this; exact this
        have hstep_lt : ∀ x, x < 2 ^ (col * 64) → x + bit < 2 ^ ((col + 1) * 64) := fun x hx => by
          have h1 := two_pow_add_lt hx
          have h2 := pow_le_pow (show col * 64 + 1 ≤ (col + 1) * 64 by rw [Nat.add_mul, Nat.one_mul]; omega)
          dsimp only [bit]; rw [shl_1_64_eq]; omega
        have p1' := packedRep_add p1 u bit (Nat.lt_of_lt_of_le (hstep_lt _ hbTu) (pow_le_pow hcolT))
        have p2' := packedRep_add p2 u 1 (by omega : fTC u + 1 < 2 ^ 9)
        let fR1 := fun v => if isTri && decide (v = u) then fR v + bit else fR v
        let fRC1 := fun v => if isTri && decide (v = u) then fRC v + 1 else fRC v
        let fQ1 := fun v => if isTQ && decide (v = u) then fQ v + bit else fQ v
        let fQC1 := fun v => if isTQ && decide (v = u) then fQC v + 1 else fQC v
        let triM1 : Nat := Bool.rec triM (Nat.add triM (Nat.shiftLeft bit (Nat.mul u sTF))) isTri
        let triC1 : Nat := Bool.rec triC (Nat.add triC (Nat.shiftLeft 1 (Nat.mul u 9))) isTri
        let tqM1 : Nat := Bool.rec tqM (Nat.add tqM (Nat.shiftLeft bit (Nat.mul u sTF))) isTQ
        let tqC1 : Nat := Bool.rec tqC (Nat.add tqC (Nat.shiftLeft 1 (Nat.mul u 9))) isTQ
        have p3' : PackedRep sTF fR1 triM1 := by
          cases ht : isTri
          · simp only [triM1, ht]
            exact packedRep_ext p3 fun v => by simp [fR1, ht]
          · simp only [triM1, ht]
            exact packedRep_ext (packedRep_add p3 u bit (Nat.lt_of_lt_of_le (hstep_lt _ hbRu) (pow_le_pow hcolTF)))
              fun v => by by_cases hvu : v = u <;> simp [fR1, ht, hvu]
        have p4' : PackedRep 9 fRC1 triC1 := by
          cases ht : isTri
          · simp only [triC1, ht]
            exact packedRep_ext p4 fun v => by simp [fRC1, ht]
          · simp only [triC1, ht]
            exact packedRep_ext (packedRep_add p4 u 1 (by omega : fRC u + 1 < 2 ^ 9))
              fun v => by by_cases hvu : v = u <;> simp [fRC1, ht, hvu]
        have p5' : PackedRep sTF fQ1 tqM1 := by
          cases ht : isTQ
          · simp only [tqM1, ht]
            exact packedRep_ext p5 fun v => by simp [fQ1, ht]
          · simp only [tqM1, ht]
            exact packedRep_ext (packedRep_add p5 u bit (Nat.lt_of_lt_of_le (hstep_lt _ hbQu) (pow_le_pow hcolTF)))
              fun v => by by_cases hvu : v = u <;> simp [fQ1, ht, hvu]
        have p6' : PackedRep 9 fQC1 tqC1 := by
          cases ht : isTQ
          · simp only [tqC1, ht]
            exact packedRep_ext p6 fun v => by simp [fQC1, ht]
          · simp only [tqC1, ht]
            exact packedRep_ext (packedRep_add p6 u 1 (by omega : fQC u + 1 < 2 ^ 9))
              fun v => by by_cases hvu : v = u <;> simp [fQC1, ht, hvu]
        have hseen_step : ∀ v, natContains v (u :: seen) = (decide (v = u) || natContains v seen) := by
          intro v; simp only [natContains, az_beq_decide]
          by_cases h : v = u <;> simp [h, eq_comm]
        have b1' : ∀ v, if natContains v (u :: seen) then (if v = u then fT v + bit else fT v) < 2 ^ ((col + 1) * 64)
            else (if v = u then fT v + bit else fT v) < 2 ^ (col * 64) := by
          intro v; rw [hseen_step]; have := b1 v
          by_cases hvu : v = u
          · subst hvu; simp [hstep_lt _ hbTu]
          · simpa [hvu] using this
        have b2' : ∀ v, if natContains v (u :: seen) then fR1 v < 2 ^ ((col + 1) * 64) else fR1 v < 2 ^ (col * 64) := by
          intro v; rw [hseen_step]; have := b2 v
          by_cases hvu : v = u
          · subst hvu; cases isTri <;> simp [fR1]
            · exact Nat.lt_of_lt_of_le hbRu (pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
            · exact hstep_lt _ hbRu
          · simpa [fR1, hvu] using this
        have b3' : ∀ v, if natContains v (u :: seen) then fQ1 v < 2 ^ ((col + 1) * 64) else fQ1 v < 2 ^ (col * 64) := by
          intro v; rw [hseen_step]; have := b3 v
          by_cases hvu : v = u
          · subst hvu; cases isTQ <;> simp [fQ1]
            · exact Nat.lt_of_lt_of_le hbQu (pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
            · exact hstep_lt _ hbQu
          · simpa [fQ1, hvu] using this
        have c1' : ∀ v, if natContains v (u :: seen) then (if v = u then fTC v + 1 else fTC v) ≤ cBound + 1
            else (if v = u then fTC v + 1 else fTC v) ≤ cBound := by
          intro v; rw [hseen_step]; have := c1 v
          by_cases hvu : v = u; subst hvu; simp; omega; simpa [hvu] using this
        have c2' : ∀ v, if natContains v (u :: seen) then fRC1 v ≤ cBound + 1 else fRC1 v ≤ cBound := by
          intro v; rw [hseen_step]; have := c2 v
          by_cases hvu : v = u; subst hvu; cases isTri <;> simp [fRC1] <;> omega; simpa [fRC1, hvu] using this
        have c3' : ∀ v, if natContains v (u :: seen) then fQC1 v ≤ cBound + 1 else fQC1 v ≤ cBound := by
          intro v; rw [hseen_step]; have := c3 v
          by_cases hvu : v = u; subst hvu; cases isTQ <;> simp [fQC1] <;> omega; simpa [fQC1, hvu] using this
        obtain ⟨tM', tC', triM', triC', tqM', tqC', hstep, r1, r2, r3, r4, r5, r6,
          q1, q2, q3, q4, q5, q6⟩ := ih (u :: seen) _ _ fR1 fRC1 fQ1 fQC1
            (Nat.add tM (Nat.shiftLeft bit (Nat.mul u sT)))
            (Nat.add tC (Nat.shiftLeft 1 (Nat.mul u 9)))
            triM1 triC1 tqM1 tqC1 p1' p2' p3' p4' p5' p6' b1' b2' b3' c1' c2' c3'
        have hstep_eq : azPackTauDedup col sT sTF isTri isTQ (u :: us) seen tM tC triM triC tqM tqC cont =
            cont tM' tC' triM' triC' tqM' tqC' := by
          unfold azPackTauDedup; rw [hs]
          have h1 : Nat.shiftLeft 1 (Nat.add (Nat.mul u sT) (Nat.shiftLeft col 6)) =
              Nat.shiftLeft bit (Nat.mul u sT) := (shl_u_add_col u sT col).symm
          have h2 : Nat.shiftLeft 1 (Nat.add (Nat.mul u sTF) (Nat.shiftLeft col 6)) =
              Nat.shiftLeft bit (Nat.mul u sTF) := (shl_u_add_col u sTF col).symm
          dsimp only [triM1, triC1, tqM1, tqC1] at hstep
          rw [h1, h2]; exact hstep
        have heq_inc : ∀ v, (if v = u then (1 : Nat) else 0) + (if natContains v us && !natContains v (u :: seen) then 1 else 0) =
            (if natContains v (u :: us) && !natContains v seen then 1 else 0) := by
          intro v; by_cases hvu : v = u
          · subst hvu; simp [natContains, Nat.beq_refl, hs]
          · have hvf : Nat.beq v u = false := by cases hh : Nat.beq v u; rfl; exact absurd (Nat.beq_eq.mp hh) hvu
            simp [hvu, natContains, hvf]
        have heq_incb : ∀ v, (if v = u then bit else 0) + (if natContains v us && !natContains v (u :: seen) then bit else 0) =
            (if natContains v (u :: us) && !natContains v seen then bit else 0) := by
          intro v; by_cases hvu : v = u
          · subst hvu; simp [natContains, Nat.beq_refl, hs]
          · have hvf : Nat.beq v u = false := by cases hh : Nat.beq v u; rfl; exact absurd (Nat.beq_eq.mp hh) hvu
            simp [hvu, natContains, hvf]
        have heq_f : ∀ (fl : Bool) (x : Nat) (v : Nat),
            ((if fl && decide (v = u) then x else 0) + (if fl && (natContains v us && !natContains v (u :: seen)) then x else 0)) =
            (if fl && (natContains v (u :: us) && !natContains v seen) then x else 0) := by
          intro fl x v; cases fl
          · simp
          · by_cases hvu : v = u
            · subst hvu; simp [natContains, Nat.beq_refl, hs]
            · have hvf : Nat.beq v u = false := by cases hh : Nat.beq v u; rfl; exact absurd (Nat.beq_eq.mp hh) hvu
              simp [hvu, natContains, hvf]
        refine ⟨tM', tC', triM', triC', tqM', tqC', hstep_eq,
          packedRep_ext r1 fun v => by rw [← heq_incb v]; by_cases hvu : v = u <;> simp [hvu, Nat.add_assoc],
          packedRep_ext r2 fun v => by rw [← heq_inc v]; by_cases hvu : v = u <;> simp [hvu, Nat.add_assoc],
          packedRep_ext r3 fun v => by rw [← heq_f isTri bit v]; simp only [fR1]; by_cases hvu : v = u <;> cases isTri <;> simp [hvu, Nat.add_assoc],
          packedRep_ext r4 fun v => by rw [← heq_f isTri 1 v]; simp only [fRC1]; by_cases hvu : v = u <;> cases isTri <;> simp [hvu, Nat.add_assoc],
          packedRep_ext r5 fun v => by rw [← heq_f isTQ bit v]; simp only [fQ1]; by_cases hvu : v = u <;> cases isTQ <;> simp [hvu, Nat.add_assoc],
          packedRep_ext r6 fun v => by rw [← heq_f isTQ 1 v]; simp only [fQC1]; by_cases hvu : v = u <;> cases isTQ <;> simp [hvu, Nat.add_assoc],
          fun v => by have := q1 v; rw [← heq_incb v]; by_cases hvu : v = u <;> simp [hvu] at this ⊢ <;> omega,
          fun v => by have := q2 v; rw [← heq_f isTri bit v]; simp only [fR1] at this; by_cases hvu : v = u <;> cases isTri <;> simp [hvu] at this ⊢ <;> omega,
          fun v => by have := q3 v; rw [← heq_f isTQ bit v]; simp only [fQ1] at this; by_cases hvu : v = u <;> cases isTQ <;> simp [hvu] at this ⊢ <;> omega,
          fun v => by have := q4 v; rw [← heq_inc v]; by_cases hvu : v = u <;> simp [hvu] at this ⊢ <;> omega,
          fun v => by have := q5 v; rw [← heq_f isTri 1 v]; simp only [fRC1] at this; by_cases hvu : v = u <;> cases isTri <;> simp [hvu] at this ⊢ <;> omega,
          fun v => by have := q6 v; rw [← heq_f isTQ 1 v]; simp only [fQC1] at this; by_cases hvu : v = u <;> cases isTQ <;> simp [hvu] at this ⊢ <;> omega⟩
  obtain ⟨tM', tC', triM', triC', tqM', tqC', hstep, r1, r2, r3, r4, r5, r6, q1, q2, q3, q4, q5, q6⟩ :=
    hgen f [] fT fTC fR fRC fQ fQC tM tC triM triC tqM tqC hrT hrTC hrR hrRC hrQ hrQC
      (by simpa [natContains] using hbT) (by simpa [natContains] using hbR) (by simpa [natContains] using hbQ)
      (by simpa [natContains] using hcT) (by simpa [natContains] using hcR) (by simpa [natContains] using hcQ)
  exact ⟨tM', tC', triM', triC', tqM', tqC', hstep,
    packedRep_ext r1 fun v => by simp [natContains, bit],
    packedRep_ext r2 fun v => by simp [natContains],
    packedRep_ext r3 fun v => by simp [natContains, bit],
    packedRep_ext r4 fun v => by simp [natContains],
    packedRep_ext r5 fun v => by simp [natContains, bit],
    packedRep_ext r6 fun v => by simp [natContains],
    fun v => by simpa [natContains, bit] using q1 v,
    fun v => by simpa [natContains, bit] using q2 v,
    fun v => by simpa [natContains, bit] using q3 v,
    fun v => by simpa [natContains] using q4 v,
    fun v => by simpa [natContains] using q5 v,
    fun v => by simpa [natContains] using q6 v⟩

private theorem azPackHoleTauDedup_spec (col sT : Nat) (hcolT : (col + 1) * 64 ≤ sT)
    (h : List Nat) (fT fTC : Nat → Nat) (tM tC cBound : Nat)
    (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC)
    (hbT : ∀ v, fT v < 2 ^ (col * 64)) (hcT : ∀ v, fTC v ≤ cBound) (hcCap : cBound + 1 ≤ 511)
    (cont : Nat → Nat → Bool) :
    let bit := Nat.shiftLeft 1 (Nat.shiftLeft col 6)
    ∃ tM' tC',
      azPackHoleTauDedup col sT h [] tM tC cont = cont tM' tC' ∧
      PackedRep sT (fun v => fT v + if natContains v h then bit else 0) tM' ∧
      PackedRep 9 (fun v => fTC v + if natContains v h then 1 else 0) tC' ∧
      (∀ v, (fT v + if natContains v h then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
      (∀ v, (fTC v + if natContains v h then 1 else 0) ≤ cBound + 1) := by
  dsimp only
  let bit := Nat.shiftLeft 1 (Nat.shiftLeft col 6)
  have hgen : ∀ (us seen : List Nat) (fT fTC : Nat → Nat) (tM tC : Nat),
      PackedRep sT fT tM → PackedRep 9 fTC tC →
      (∀ v, if natContains v seen then fT v < 2 ^ ((col + 1) * 64) else fT v < 2 ^ (col * 64)) →
      (∀ v, if natContains v seen then fTC v ≤ cBound + 1 else fTC v ≤ cBound) →
      ∃ tM' tC',
        azPackHoleTauDedup col sT us seen tM tC cont = cont tM' tC' ∧
        PackedRep sT (fun v => fT v + if natContains v us && !natContains v seen then bit else 0) tM' ∧
        PackedRep 9 (fun v => fTC v + if natContains v us && !natContains v seen then 1 else 0) tC' ∧
        (∀ v, (fT v + if natContains v us && !natContains v seen then bit else 0) < 2 ^ ((col + 1) * 64)) ∧
        (∀ v, (fTC v + if natContains v us && !natContains v seen then 1 else 0) ≤ cBound + 1) := by
    intro us; induction us with
    | nil =>
      intro seen fT fTC tM tC p1 p2 b1 c1
      refine ⟨tM, tC, rfl,
        packedRep_ext p1 fun _ => by simp [natContains],
        packedRep_ext p2 fun _ => by simp [natContains], ?_, ?_⟩
      · intro v; have := b1 v; simp only [natContains, Bool.false_and, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at this
        · exact Nat.lt_of_lt_of_le this (pow_le_pow (by rw [Nat.add_mul, Nat.one_mul]; omega))
        · exact this
      · intro v; have := c1 v; simp only [natContains, Bool.false_and, ↓reduceIte, Nat.add_zero]
        cases hs : natContains v seen <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at this ⊢ <;> omega
    | cons u us ih =>
      intro seen fT fTC tM tC p1 p2 b1 c1
      cases hs : natContains u seen with
      | true =>
        obtain ⟨tM', tC', hstep, r1, r2, q1, q2⟩ := ih seen fT fTC tM tC p1 p2 b1 c1
        have hinc : ∀ v, (natContains v (u :: us) && !natContains v seen) =
            (natContains v us && !natContains v seen) := by
          intro v; simp only [natContains]
          by_cases hvu : Nat.beq v u = true
          · have heq : v = u := Nat.beq_eq.mp hvu; subst heq; simp [hs]
          · simp [Bool.eq_false_iff.mpr hvu]
        exact ⟨tM', tC', by unfold azPackHoleTauDedup; rw [hs]; exact hstep,
          packedRep_ext r1 fun v => by simp [hinc v],
          packedRep_ext r2 fun v => by simp [hinc v],
          fun v => by simpa [hinc v] using q1 v,
          fun v => by simpa [hinc v] using q2 v⟩
      | false =>
        have hbTu : fT u < 2 ^ (col * 64) := by have := b1 u; simp [hs] at this; exact this
        have hcTu : fTC u ≤ cBound := by have := c1 u; simp [hs] at this; exact this
        have hstep_lt : fT u + bit < 2 ^ ((col + 1) * 64) := by
          have h1 := two_pow_add_lt hbTu
          have h2 := pow_le_pow (show col * 64 + 1 ≤ (col + 1) * 64 by rw [Nat.add_mul, Nat.one_mul]; omega)
          dsimp only [bit]; rw [shl_1_64_eq]; omega
        have p1' := packedRep_add p1 u bit (Nat.lt_of_lt_of_le hstep_lt (pow_le_pow hcolT))
        have p2' := packedRep_add p2 u 1 (by omega : fTC u + 1 < 2 ^ 9)
        have hseen_step : ∀ v, natContains v (u :: seen) = (decide (v = u) || natContains v seen) := by
          intro v; simp only [natContains, az_beq_decide]
          by_cases h : v = u <;> simp [h, eq_comm]
        have b1' : ∀ v, if natContains v (u :: seen) then (if v = u then fT v + bit else fT v) < 2 ^ ((col + 1) * 64)
            else (if v = u then fT v + bit else fT v) < 2 ^ (col * 64) := by
          intro v; rw [hseen_step]; have := b1 v
          by_cases hvu : v = u; subst hvu; simp [hstep_lt]; simpa [hvu] using this
        have c1' : ∀ v, if natContains v (u :: seen) then (if v = u then fTC v + 1 else fTC v) ≤ cBound + 1
            else (if v = u then fTC v + 1 else fTC v) ≤ cBound := by
          intro v; rw [hseen_step]; have := c1 v
          by_cases hvu : v = u; subst hvu; simp; omega; simpa [hvu] using this
        obtain ⟨tM', tC', hstep, r1, r2, q1, q2⟩ := ih (u :: seen) _ _
          (Nat.add tM (Nat.shiftLeft bit (Nat.mul u sT)))
          (Nat.add tC (Nat.shiftLeft 1 (Nat.mul u 9))) p1' p2' b1' c1'
        have hstep_eq : azPackHoleTauDedup col sT (u :: us) seen tM tC cont = cont tM' tC' := by
          unfold azPackHoleTauDedup; rw [hs]
          rw [show Nat.shiftLeft 1 (Nat.add (Nat.mul u sT) (Nat.shiftLeft col 6)) =
            Nat.shiftLeft bit (Nat.mul u sT) from (shl_u_add_col u sT col).symm]
          exact hstep
        have heq_inc : ∀ v, (if v = u then (1 : Nat) else 0) + (if natContains v us && !natContains v (u :: seen) then 1 else 0) =
            (if natContains v (u :: us) && !natContains v seen then 1 else 0) := by
          intro v; by_cases hvu : v = u
          · subst hvu; simp [natContains, Nat.beq_refl, hs]
          · have hvf : Nat.beq v u = false := by cases hh : Nat.beq v u; rfl; exact absurd (Nat.beq_eq.mp hh) hvu
            simp [hvu, natContains, hvf]
        have heq_incb : ∀ v, (if v = u then bit else 0) + (if natContains v us && !natContains v (u :: seen) then bit else 0) =
            (if natContains v (u :: us) && !natContains v seen then bit else 0) := by
          intro v; by_cases hvu : v = u
          · subst hvu; simp [natContains, Nat.beq_refl, hs]
          · have hvf : Nat.beq v u = false := by cases hh : Nat.beq v u; rfl; exact absurd (Nat.beq_eq.mp hh) hvu
            simp [hvu, natContains, hvf]
        exact ⟨tM', tC', hstep_eq,
          packedRep_ext r1 fun v => by rw [← heq_incb v]; by_cases hvu : v = u <;> simp [hvu, Nat.add_assoc],
          packedRep_ext r2 fun v => by rw [← heq_inc v]; by_cases hvu : v = u <;> simp [hvu, Nat.add_assoc],
          fun v => by have := q1 v; rw [← heq_incb v]; by_cases hvu : v = u <;> simp [hvu] at this ⊢ <;> omega,
          fun v => by have := q2 v; rw [← heq_inc v]; by_cases hvu : v = u <;> simp [hvu] at this ⊢ <;> omega⟩
  obtain ⟨tM', tC', hstep, r1, r2, q1, q2⟩ := hgen h [] fT fTC tM tC hrT hrTC
    (by simpa [natContains] using hbT) (by simpa [natContains] using hcT)
  exact ⟨tM', tC', hstep,
    packedRep_ext r1 fun v => by simp [natContains, bit],
    packedRep_ext r2 fun v => by simp [natContains],
    fun v => by simpa [natContains, bit] using q1 v,
    fun v => by simpa [natContains] using q2 v⟩

private theorem tau_step_eq (flag : Bool) (col mult a0 t0 : Nat) (h0 : Bool)
    (dM dC : Nat) (k : Nat → Nat → Bool → Bool) :
    let bit := Nat.shiftLeft 1 (Nat.shiftLeft col 6)
    let c := Nat.mul mult azSC
    (if flag then
       let (a1, t1) := azAddSlot a0 t0 col c
       k (Nat.add a1 (Nat.mul c dM)) (Nat.add t1 (Nat.mul c dC)) (true || Nat.blt 0 dC)
     else
       k (Nat.add a0 (Nat.mul c dM)) (Nat.add t0 (Nat.mul c dC)) (h0 || Nat.blt 0 dC)) =
    k (Nat.add a0 (Nat.mul c (Nat.add (if flag then bit else 0) dM)))
      (Nat.add t0 (Nat.mul c (Nat.add (if flag then 1 else 0) dC)))
      (h0 || Nat.blt 0 (Nat.add (if flag then 1 else 0) dC)) := by
  dsimp only
  cases flag
  · simp only [Bool.false_eq_true, ↓reduceIte, nzero_add]
  · simp only [↓reduceIte, azAddSlot, Bool.true_or]
    have h1 : Nat.add (Nat.add a0 (Nat.shiftLeft (Nat.mul mult azSC) (Nat.shiftLeft col 6))) (Nat.mul (Nat.mul mult azSC) dM) =
        Nat.add a0 (Nat.mul (Nat.mul mult azSC) (Nat.add (Nat.shiftLeft 1 (Nat.shiftLeft col 6)) dM)) := by
      rw [← nat_mul_shiftLeft_one (Nat.mul mult azSC) (Nat.shiftLeft col 6), nadd_assoc]
      exact congrArg (Nat.add a0) (Nat.mul_add _ _ _).symm
    have h2 : Nat.add (Nat.add t0 (Nat.mul mult azSC)) (Nat.mul (Nat.mul mult azSC) dC) =
        Nat.add t0 (Nat.mul (Nat.mul mult azSC) (Nat.add 1 dC)) := by
      rw [nadd_assoc]; refine congrArg (Nat.add t0) ?_
      calc Nat.add (Nat.mul mult azSC) (Nat.mul (Nat.mul mult azSC) dC)
          = Nat.add (Nat.mul (Nat.mul mult azSC) 1) (Nat.mul (Nat.mul mult azSC) dC) := by rw [nmul_one]
        _ = Nat.mul (Nat.mul mult azSC) (Nat.add 1 dC) := (Nat.mul_add _ _ _).symm
    have h3 : Nat.blt 0 (Nat.add 1 dC) = true := Nat.blt_eq.mpr (by change 0 < 1 + dC; omega)
    rw [h1, h2, h3, Bool.or_true]

private theorem azBuildOff_props (ls : List (List Nat)) (acc : Nat) :
    (azBuildOff ls acc).1 = acc + (ls.map List.length).sum ∧
    (azBuildOff ls acc).2.length = ls.length := by
  induction ls generalizing acc with
  | nil => simp [azBuildOff]
  | cons x xs ih =>
    have h := ih (Nat.add acc (listLenAux x 0))
    rw [listLenAux_eq_len, Nat.zero_add] at h
    simp only [azBuildOff, listLenAux_eq_len, Nat.zero_add, List.map_cons, List.sum_cons, List.length_cons]
    exact ⟨by rw [h.1]; change acc + x.length + _ = acc + (x.length + _); omega, congrArg Nat.succ h.2⟩

private theorem azBuildOff_head (x : List Nat) (xs : List (List Nat)) (acc : Nat) :
    (azBuildOff (x :: xs) acc).2 = acc :: (azBuildOff xs (acc + x.length)).2 := by
  simp only [azBuildOff, listLenAux_eq_len, Nat.zero_add]; rfl

private theorem azPackFinals_spec (m : AzMeta) (sF sT sTF : Nat)
    (fs : List (List Nat)) (offs : List Nat) (fi acc : Nat)
    (hoffs : offs = (azBuildOff fs acc).2)
    (hcolF : (acc + (fs.map List.length).sum) * 64 ≤ sF)
    (hcolT : (fi + fs.length) * 64 ≤ sT)
    (hcolTF : (fi + fs.length) * 64 ≤ sTF)
    (fD fC fT fTC fR fRC fQ fQC : Nat → Nat)
    (fM aC tM tC triM triC tqM tqC cBound cTBound : Nat)
    (hrD : PackedRep sF fD fM) (hrC : PackedRep 9 fC aC)
    (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC)
    (hrR : PackedRep sTF fR triM) (hrRC : PackedRep 9 fRC triC)
    (hrQ : PackedRep sTF fQ tqM) (hrQC : PackedRep 9 fQC tqC)
    (hbD : ∀ v, fD v < 2 ^ (acc * 64))
    (hbT : ∀ v, fT v < 2 ^ (fi * 64)) (hbR : ∀ v, fR v < 2 ^ (fi * 64)) (hbQ : ∀ v, fQ v < 2 ^ (fi * 64))
    (hcC : ∀ v, fC v ≤ cBound) (hcCap : cBound + (fs.map List.length).sum ≤ 511)
    (hcT : ∀ v, fTC v ≤ cTBound) (hcR : ∀ v, fRC v ≤ cTBound) (hcQ : ∀ v, fQC v ≤ cTBound)
    (hcTCap : cTBound + fs.length ≤ 511)
    (cont : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) :
    ∃ (gD gC gT gTC gR gRC gQ gQC : Nat → Nat) (fM' aC' tM' tC' triM' triC' tqM' tqC' : Nat),
      azPackFinals sF sT sTF fs offs fi fM aC tM tC triM triC tqM tqC cont =
        cont fM' aC' tM' tC' triM' triC' tqM' tqC' ∧
      PackedRep sF (fun v => fD v + gD v) fM' ∧
      PackedRep 9 (fun v => fC v + gC v) aC' ∧
      (∀ v, fC v + gC v ≤ cBound + (fs.map List.length).sum) ∧
      PackedRep sT (fun v => fT v + gT v) tM' ∧
      PackedRep 9 (fun v => fTC v + gTC v) tC' ∧
      (∀ v, fT v + gT v < 2 ^ ((fi + fs.length) * 64)) ∧
      (∀ v, fTC v + gTC v ≤ cTBound + fs.length) ∧
      PackedRep sTF (fun v => fR v + gR v) triM' ∧
      PackedRep 9 (fun v => fRC v + gRC v) triC' ∧
      PackedRep sTF (fun v => fQ v + gQ v) tqM' ∧
      PackedRep 9 (fun v => fQC v + gQC v) tqC' ∧
      ∀ (v mult aP aN tP tN gp gn : Nat) (hit : Bool)
        (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool),
        let c := Nat.mul mult azSC
        azAccumFinalsV m 0 v mult fs offs fi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.afBase 6))) aN
            (Nat.add tP (Nat.mul c (gC v))) tN gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumFinalsV m 1 v mult fs offs fi aP aN tP tN gp gn hit k =
          k aP (Nat.add aN (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.afBase 6))) tP
            (Nat.add tN (Nat.mul c (gC v))) gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumFinalsV m 2 v mult fs offs fi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.rfBase 6))) aN
            (Nat.add tP (Nat.mul c (gC v))) tN gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumFinalsV m 3 v mult fs offs fi aP aN tP tN gp gn hit k =
          k aP (Nat.add aN (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.rfBase 6))) tP
            (Nat.add tN (Nat.mul c (gC v))) gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumFinalsV m 4 v mult fs offs fi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.mul c (gT v))) aN (Nat.add tP (Nat.mul c (gTC v))) tN gp gn (hit || Nat.blt 0 (gTC v)) ∧
        azAccumFinalsV m 5 v mult fs offs fi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.mul c (gR v))) aN (Nat.add tP (Nat.mul c (gRC v))) tN gp gn (hit || Nat.blt 0 (gRC v)) ∧
        azAccumFinalsV m 6 v mult fs offs fi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.mul c (gQ v))) aN (Nat.add tP (Nat.mul c (gQC v))) tN gp gn (hit || Nat.blt 0 (gQC v)) := by
  induction fs generalizing offs fi acc fD fC fT fTC fR fRC fQ fQC fM aC tM tC triM triC tqM tqC cBound cTBound with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      fM, aC, tM, tC, triM, triC, tqM, tqC, rfl,
      packedRep_ext hrD fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrC fun _ => (Nat.add_zero _).symm,
      by simpa using hcC,
      packedRep_ext hrT fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrTC fun _ => (Nat.add_zero _).symm,
      by simpa using hbT,
      by simpa using hcT,
      packedRep_ext hrR fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrRC fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrQ fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrQC fun _ => (Nat.add_zero _).symm,
      fun _ _ _ _ _ _ _ _ _ _ => by simp [azAccumFinalsV, show Nat.blt 0 0 = false from rfl]⟩
  | cons f fs ih =>
    rw [azBuildOff_head] at hoffs; subst hoffs
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hcolF hcolT hcolTF hcCap hcTCap
    obtain ⟨gD1, gC1, fM1, aC1, hd_eq, hrD1, hrC1, hDb1, hCb1, hdk⟩ :=
      azPackDarts_spec sF f acc (by omega) fD fC fM aC cBound hrD hrC hbD hcC (by omega) _
    let isTri := Nat.beq (listLenAux f 0) 3
    let isTQ := Nat.ble (listLenAux f 0) 4
    let bit := Nat.shiftLeft 1 (Nat.shiftLeft fi 6)
    obtain ⟨tM1, tC1, triM1, triC1, tqM1, tqC1, ht_eq, hrT1, hrTC1, hrR1, hrRC1, hrQ1, hrQC1,
      hbT1, hbR1, hbQ1, hcT1, hcR1, hcQ1⟩ :=
      azPackTauDedup_spec fi sT sTF isTri isTQ (by omega) (by omega) f
        fT fTC fR fRC fQ fQC tM tC triM triC tqM tqC cTBound
        hrT hrTC hrR hrRC hrQ hrQC hbT hbR hbQ hcT hcR hcQ (by omega) _
    obtain ⟨gD2, gC2, gT2, gTC2, gR2, gRC2, gQ2, gQC2,
      fM', aC', tM', tC', triM', triC', tqM', tqC', hrest_eq,
      hrD', hrC', hCb', hrT', hrTC', hTb', hTCb', hrR', hrRC', hrQ', hrQC', hrestk⟩ :=
      ih _ (Nat.add fi 1) (acc + f.length) rfl
        (by rw [Nat.add_assoc]; exact hcolF)
        (by rw [show Nat.add fi 1 + fs.length = fi + (fs.length + 1) by change fi + 1 + fs.length = _; omega]; exact hcolT)
        (by rw [show Nat.add fi 1 + fs.length = fi + (fs.length + 1) by change fi + 1 + fs.length = _; omega]; exact hcolTF)
        _ _ _ _ _ _ _ _ fM1 aC1 tM1 tC1 triM1 triC1 tqM1 tqC1 (cBound + f.length) (cTBound + 1)
        hrD1 hrC1 hrT1 hrTC1 hrR1 hrRC1 hrQ1 hrQC1 hDb1 hbT1 hbR1 hbQ1
        hCb1 (by omega) hcT1 hcR1 hcQ1 (by omega)
    refine ⟨fun v => gD1 v + gD2 v, fun v => gC1 v + gC2 v,
      fun v => (if natContains v f then bit else 0) + gT2 v,
      fun v => (if natContains v f then 1 else 0) + gTC2 v,
      fun v => (if isTri && natContains v f then bit else 0) + gR2 v,
      fun v => (if isTri && natContains v f then 1 else 0) + gRC2 v,
      fun v => (if isTQ && natContains v f then bit else 0) + gQ2 v,
      fun v => (if isTQ && natContains v f then 1 else 0) + gQC2 v,
      fM', aC', tM', tC', triM', triC', tqM', tqC',
      by unfold azPackFinals; rw [hd_eq, ht_eq]; exact hrest_eq,
      packedRep_ext hrD' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrC' fun v => Nat.add_assoc _ _ _,
      fun v => by have := hCb' v; change fC v + (gC1 v + gC2 v) ≤ cBound + (f.length + (fs.map List.length).sum); omega,
      packedRep_ext hrT' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrTC' fun v => Nat.add_assoc _ _ _,
      fun v => by
        have := hTb' v
        rw [show Nat.add fi 1 + fs.length = fi + (fs.length + 1) by change fi + 1 + fs.length = _; omega] at this
        dsimp only [bit]
        change fT v + ((if natContains v f = true then Nat.shiftLeft 1 (fi.shiftLeft 6) else 0) + gT2 v) < 2 ^ ((fi + (fs.length + 1)) * 64)
        rw [← Nat.add_assoc]; exact this,
      fun v => by
        have := hTCb' v
        change fTC v + ((if natContains v f = true then 1 else 0) + gTC2 v) ≤ cTBound + (fs.length + 1)
        rw [← Nat.add_assoc, show cTBound + (fs.length + 1) = cTBound + 1 + fs.length by omega]
        exact this,
      packedRep_ext hrR' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrRC' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrQ' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrQC' fun v => Nat.add_assoc _ _ _,
      fun v mult aP aN tP tN gp gn hit k => ?_⟩
    have hcomb_shl : ∀ (base x y z : Nat),
        Nat.add (Nat.add x (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) y) (Nat.shiftLeft base 6)))
          (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) z) (Nat.shiftLeft base 6)) =
        Nat.add x (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) (y + z)) (Nat.shiftLeft base 6)) := by
      intro base x y z
      change x + (mult * azSC * y) <<< (base <<< 6) + (mult * azSC * z) <<< (base <<< 6) =
        x + (mult * azSC * (y + z)) <<< (base <<< 6)
      simp only [Nat.shiftLeft_eq, Nat.mul_add, Nat.add_mul, Nat.add_assoc]
    have hcomb_c : ∀ (x y z : Nat),
        Nat.add (Nat.add x (Nat.mul (Nat.mul mult azSC) y)) (Nat.mul (Nat.mul mult azSC) z) =
        Nat.add x (Nat.mul (Nat.mul mult azSC) (y + z)) := fun x y z => by
      change x + mult * azSC * y + mult * azSC * z = x + mult * azSC * (y + z)
      rw [Nat.mul_add, Nat.add_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [azAccumFinalsV, show Nat.beq 0 4 = false from rfl, show Nat.beq 0 5 = false from rfl,
        show Nat.beq 0 6 = false from rfl, show Nat.beq 0 0 = true from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.afBase mult aP tP hit _, (hrestk v mult _ aN _ tN gp gn _ k).1,
        hcomb_shl, hcomb_c, nat_blt_add_eq]; rfl
    · simp only [azAccumFinalsV, show Nat.beq 1 4 = false from rfl, show Nat.beq 1 5 = false from rfl,
        show Nat.beq 1 6 = false from rfl, show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl,
        Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.afBase mult aN tN hit _, (hrestk v mult aP _ tP _ gp gn _ k).2.1,
        hcomb_shl, hcomb_c, nat_blt_add_eq]; rfl
    · simp only [azAccumFinalsV, show Nat.beq 2 4 = false from rfl, show Nat.beq 2 5 = false from rfl,
        show Nat.beq 2 6 = false from rfl, show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl,
        show Nat.beq 2 2 = true from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.rfBase mult aP tP hit _, (hrestk v mult _ aN _ tN gp gn _ k).2.2.1,
        hcomb_shl, hcomb_c, nat_blt_add_eq]; rfl
    · simp only [azAccumFinalsV, show Nat.beq 3 4 = false from rfl, show Nat.beq 3 5 = false from rfl,
        show Nat.beq 3 6 = false from rfl, show Nat.beq 3 0 = false from rfl, show Nat.beq 3 1 = false from rfl,
        show Nat.beq 3 2 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.rfBase mult aN tN hit _, (hrestk v mult aP _ tP _ gp gn _ k).2.2.2.1,
        hcomb_shl, hcomb_c, nat_blt_add_eq]; rfl
    · simp only [azAccumFinalsV, show Nat.beq 4 4 = true from rfl, ↓reduceIte]
      have heq := tau_step_eq (natContains v f) fi mult aP tP hit (gT2 v) (gTC2 v) (fun a t h => k a aN t tN gp gn h)
      cases hfT : natContains v f <;> simp only [hfT, Bool.false_eq_true, ↓reduceIte] at heq ⊢
      · rw [(hrestk v mult aP aN tP tN gp gn hit k).2.2.2.2.1]; simp
      · rw [(hrestk v mult _ aN _ tN gp gn true k).2.2.2.2.1]; exact heq
    · simp only [azAccumFinalsV, show Nat.beq 5 4 = false from rfl, show Nat.beq 5 5 = true from rfl,
        Bool.false_eq_true, ↓reduceIte]
      have heq := tau_step_eq (isTri && natContains v f) fi mult aP tP hit (gR2 v) (gRC2 v) (fun a t h => k a aN t tN gp gn h)
      cases hfR : isTri && natContains v f <;> simp only [hfR, isTri, Bool.false_eq_true, ↓reduceIte] at heq ⊢
      · rw [(hrestk v mult aP aN tP tN gp gn hit k).2.2.2.2.2.1]; simp
      · rw [(hrestk v mult _ aN _ tN gp gn true k).2.2.2.2.2.1]; exact heq
    · simp only [azAccumFinalsV, show Nat.beq 6 4 = false from rfl, show Nat.beq 6 5 = false from rfl,
        show Nat.beq 6 6 = true from rfl, Bool.false_eq_true, ↓reduceIte]
      have heq := tau_step_eq (isTQ && natContains v f) fi mult aP tP hit (gQ2 v) (gQC2 v) (fun a t h => k a aN t tN gp gn h)
      cases hfQ : isTQ && natContains v f <;> simp only [hfQ, isTQ, Bool.false_eq_true, ↓reduceIte] at heq ⊢
      · rw [(hrestk v mult aP aN tP tN gp gn hit k).2.2.2.2.2.2]; simp
      · rw [(hrestk v mult _ aN _ tN gp gn true k).2.2.2.2.2.2]; exact heq

private theorem azPackHoles_spec (m : AzMeta) (nf sH sT : Nat) (hnf : m.nf = nf)
    (hs : List (List Nat)) (offs : List Nat) (hi acc : Nat)
    (hoffs : offs = (azBuildOff hs acc).2)
    (hcolH : (acc + (hs.map List.length).sum) * 64 ≤ sH)
    (hcolT : (nf + hi + hs.length) * 64 ≤ sT)
    (fD fC fT fTC : Nat → Nat) (hM aC tM tC cBound cTBound : Nat)
    (hrD : PackedRep sH fD hM) (hrC : PackedRep 9 fC aC)
    (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC)
    (hbD : ∀ v, fD v < 2 ^ (acc * 64)) (hbT : ∀ v, fT v < 2 ^ ((nf + hi) * 64))
    (hcC : ∀ v, fC v ≤ cBound) (hcCap : cBound + (hs.map List.length).sum ≤ 511)
    (hcT : ∀ v, fTC v ≤ cTBound) (hcTCap : cTBound + hs.length ≤ 511)
    (cont : Nat → Nat → Nat → Nat → Bool) :
    ∃ (gD gC gT gTC : Nat → Nat) (hM' aC' tM' tC' : Nat),
      azPackHoles nf sH sT hs offs hi hM aC tM tC cont = cont hM' aC' tM' tC' ∧
      PackedRep sH (fun v => fD v + gD v) hM' ∧
      PackedRep 9 (fun v => fC v + gC v) aC' ∧
      PackedRep sT (fun v => fT v + gT v) tM' ∧
      PackedRep 9 (fun v => fTC v + gTC v) tC' ∧
      ∀ (v mult aP aN tP tN gp gn : Nat) (hit : Bool)
        (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool),
        let c := Nat.mul mult azSC
        azAccumHolesV m 0 v mult hs offs hi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.ahBase 6))) aN
            (Nat.add tP (Nat.mul c (gC v))) tN gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumHolesV m 1 v mult hs offs hi aP aN tP tN gp gn hit k =
          k aP (Nat.add aN (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.ahBase 6))) tP
            (Nat.add tN (Nat.mul c (gC v))) gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumHolesV m 2 v mult hs offs hi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.rhBase 6))) aN
            (Nat.add tP (Nat.mul c (gC v))) tN gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumHolesV m 3 v mult hs offs hi aP aN tP tN gp gn hit k =
          k aP (Nat.add aN (Nat.shiftLeft (Nat.mul c (gD v)) (Nat.shiftLeft m.rhBase 6))) tP
            (Nat.add tN (Nat.mul c (gC v))) gp gn (hit || Nat.blt 0 (gC v)) ∧
        azAccumHolesV m 4 v mult hs offs hi aP aN tP tN gp gn hit k =
          k (Nat.add aP (Nat.mul c (gT v))) aN (Nat.add tP (Nat.mul c (gTC v))) tN gp gn (hit || Nat.blt 0 (gTC v)) := by
  induction hs generalizing offs hi acc fD fC fT fTC hM aC tM tC cBound cTBound with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, hM, aC, tM, tC, rfl,
      packedRep_ext hrD fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrC fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrT fun _ => (Nat.add_zero _).symm,
      packedRep_ext hrTC fun _ => (Nat.add_zero _).symm,
      fun _ _ _ _ _ _ _ _ _ _ => by simp [azAccumHolesV, show Nat.blt 0 0 = false from rfl]⟩
  | cons h hs ih =>
    rw [azBuildOff_head] at hoffs; subst hoffs
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hcolH hcolT hcCap hcTCap
    obtain ⟨gD1, gC1, hM1, aC1, hd_eq, hrD1, hrC1, hDb1, hCb1, hdk⟩ :=
      azPackDarts_spec sH h acc (by omega) fD fC hM aC cBound hrD hrC hbD hcC (by omega) _
    let bit := Nat.shiftLeft 1 (Nat.shiftLeft (Nat.add nf hi) 6)
    obtain ⟨tM1, tC1, ht_eq, hrT1, hrTC1, hbT1, hcT1⟩ :=
      azPackHoleTauDedup_spec (Nat.add nf hi) sT
        (Nat.le_trans (Nat.mul_le_mul_right 64 (by change nf + hi + 1 ≤ _; omega)) hcolT) h fT fTC tM tC cTBound
        hrT hrTC hbT hcT (by omega) _
    obtain ⟨gD2, gC2, gT2, gTC2, hM', aC', tM', tC', hrest_eq, hrD', hrC', hrT', hrTC', hrestk⟩ :=
      ih _ (Nat.add hi 1) (acc + h.length) rfl
        (by rw [Nat.add_assoc]; exact hcolH)
        (by rw [show nf + Nat.add hi 1 + hs.length = nf + hi + (hs.length + 1) by change nf + (hi + 1) + hs.length = _; omega]; exact hcolT)
        _ _ _ _ hM1 aC1 tM1 tC1 (cBound + h.length) (cTBound + 1)
        hrD1 hrC1 hrT1 hrTC1 hDb1
        (fun v => by rw [show nf + Nat.add hi 1 = Nat.add nf hi + 1 by change nf + (hi + 1) = nf + hi + 1; omega]; exact hbT1 v)
        hCb1 (by omega) hcT1 (by omega)
    refine ⟨fun v => gD1 v + gD2 v, fun v => gC1 v + gC2 v,
      fun v => (if natContains v h then bit else 0) + gT2 v,
      fun v => (if natContains v h then 1 else 0) + gTC2 v,
      hM', aC', tM', tC',
      by unfold azPackHoles; rw [hd_eq, ht_eq]; exact hrest_eq,
      packedRep_ext hrD' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrC' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrT' fun v => Nat.add_assoc _ _ _,
      packedRep_ext hrTC' fun v => Nat.add_assoc _ _ _,
      fun v mult aP aN tP tN gp gn hit k => ?_⟩
    have hcomb_shl : ∀ (base x y z : Nat),
        Nat.add (Nat.add x (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) y) (Nat.shiftLeft base 6)))
          (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) z) (Nat.shiftLeft base 6)) =
        Nat.add x (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) (y + z)) (Nat.shiftLeft base 6)) := by
      intro base x y z
      change x + (mult * azSC * y) <<< (base <<< 6) + (mult * azSC * z) <<< (base <<< 6) =
        x + (mult * azSC * (y + z)) <<< (base <<< 6)
      simp only [Nat.shiftLeft_eq, Nat.mul_add, Nat.add_mul, Nat.add_assoc]
    have hcomb_c : ∀ (x y z : Nat),
        Nat.add (Nat.add x (Nat.mul (Nat.mul mult azSC) y)) (Nat.mul (Nat.mul mult azSC) z) =
        Nat.add x (Nat.mul (Nat.mul mult azSC) (y + z)) := fun x y z => by
      change x + mult * azSC * y + mult * azSC * z = x + mult * azSC * (y + z)
      rw [Nat.mul_add, Nat.add_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [azAccumHolesV, show Nat.beq 0 4 = false from rfl, show Nat.beq 0 0 = true from rfl,
        Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.ahBase mult aP tP hit _, (hrestk v mult _ aN _ tN gp gn _ k).1,
        hcomb_shl, hcomb_c, nat_blt_add_eq]; rfl
    · simp only [azAccumHolesV, show Nat.beq 1 4 = false from rfl, show Nat.beq 1 0 = false from rfl,
        show Nat.beq 1 1 = true from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.ahBase mult aN tN hit _, (hrestk v mult aP _ tP _ gp gn _ k).2.1,
        hcomb_shl, hcomb_c, nat_blt_add_eq]; rfl
    · simp only [azAccumHolesV, show Nat.beq 2 4 = false from rfl, show Nat.beq 2 0 = false from rfl,
        show Nat.beq 2 1 = false from rfl, show Nat.beq 2 2 = true from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.rhBase mult aP tP hit _, (hrestk v mult _ aN _ tN gp gn _ k).2.2.1,
        hcomb_shl, hcomb_c, nat_blt_add_eq]; rfl
    · simp only [azAccumHolesV, show Nat.beq 3 4 = false from rfl, show Nat.beq 3 0 = false from rfl,
        show Nat.beq 3 1 = false from rfl, show Nat.beq 3 2 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [azAddFaceVertSlot_base, show Nat.add acc 0 = acc from Nat.add_zero acc, hdk v m.rhBase mult aN tN hit _, (hrestk v mult aP _ tP _ gp gn _ k).2.2.2.1,
        hcomb_shl, hcomb_c, nat_blt_add_eq]; rfl
    · simp only [azAccumHolesV, show Nat.beq 4 4 = true from rfl, ↓reduceIte]
      have heq := tau_step_eq (natContains v h) (Nat.add m.nf hi) mult aP tP hit (gT2 v) (gTC2 v) (fun a t h => k a aN t tN gp gn h)
      cases hfT : natContains v h <;> simp only [hfT, Bool.false_eq_true, ↓reduceIte] at heq ⊢
      · rw [(hrestk v mult aP aN tP tN gp gn hit k).2.2.2.2]; simp
      · rw [(hrestk v mult _ aN _ tN gp gn true k).2.2.2.2]; dsimp only [bit]; rw [← hnf]; exact heq

/-! ## §5 Main Stream Equivalence & Public Theorem -/

private theorem azRunStreamFast_eq (P : PeelState) (m : AzMeta)
    (sF sH sT sTF : Nat)
    (fD fH fC fT fTC fR fRC fQ fQC : Nat → Nat)
    (fM hM aC tM tC triM triC tqM tqC : Nat)
    (hrF : PackedRep sF fD fM) (hrH : PackedRep sH fH hM)
    (hrC : PackedRep 9 fC aC) (hrT : PackedRep sT fT tM) (hrTC : PackedRep 9 fTC tC)
    (hrR : PackedRep sTF fR triM) (hrRC : PackedRep 9 fRC triC)
    (hrQ : PackedRep sTF fQ tqM) (hrQC : PackedRep 9 fQC tqC)
    (hacc : ∀ (v mult aP aN tP tN gp gn : Nat) (hit : Bool)
      (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool),
      let c := Nat.mul mult azSC
      let am := Nat.add (Nat.shiftLeft (fD v) (Nat.shiftLeft m.afBase 6)) (Nat.shiftLeft (fH v) (Nat.shiftLeft m.ahBase 6))
      let rm := Nat.add (Nat.shiftLeft (fD v) (Nat.shiftLeft m.rfBase 6)) (Nat.shiftLeft (fH v) (Nat.shiftLeft m.rhBase 6))
      (azAccumFinalsV m 0 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 0 v mult P.holes m.hOff 0 aP aN tP tN gp gn h1 k) =
       k (Nat.add aP (Nat.mul c am)) aN (Nat.add tP (Nat.mul c (fC v))) tN gp gn (hit || Nat.blt 0 (fC v))) ∧
      (azAccumFinalsV m 1 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 1 v mult P.holes m.hOff 0 aP aN tP tN gp gn h1 k) =
       k aP (Nat.add aN (Nat.mul c am)) tP (Nat.add tN (Nat.mul c (fC v))) gp gn (hit || Nat.blt 0 (fC v))) ∧
      (azAccumFinalsV m 2 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 2 v mult P.holes m.hOff 0 aP aN tP tN gp gn h1 k) =
       k (Nat.add aP (Nat.mul c rm)) aN (Nat.add tP (Nat.mul c (fC v))) tN gp gn (hit || Nat.blt 0 (fC v))) ∧
      (azAccumFinalsV m 3 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 3 v mult P.holes m.hOff 0 aP aN tP tN gp gn h1 k) =
       k aP (Nat.add aN (Nat.mul c rm)) tP (Nat.add tN (Nat.mul c (fC v))) gp gn (hit || Nat.blt 0 (fC v))) ∧
      (azAccumFinalsV m 4 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit
        (fun aP aN tP tN gp gn h1 => azAccumHolesV m 4 v mult P.holes m.hOff 0 aP aN tP tN gp gn h1 k) =
       k (Nat.add aP (Nat.mul c (fT v))) aN (Nat.add tP (Nat.mul c (fTC v))) tN gp gn (hit || Nat.blt 0 (fTC v))) ∧
      (azAccumFinalsV m 5 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k =
       k (Nat.add aP (Nat.mul c (fR v))) aN (Nat.add tP (Nat.mul c (fRC v))) tN gp gn (hit || Nat.blt 0 (fRC v))) ∧
      (azAccumFinalsV m 6 v mult P.finals m.fOff 0 aP aN tP tN gp gn hit k =
       k (Nat.add aP (Nat.mul c (fQ v))) aN (Nat.add tP (Nat.mul c (fQC v))) tN gp gn (hit || Nat.blt 0 (fQC v))))
    (fuel D mb mMask : Nat) :
    ∀ stream aP aN tP tN gp gn,
      azRunStreamFast fuel P m
        sF (Nat.sub (Nat.shiftLeft 1 sF) 1)
        sH (Nat.sub (Nat.shiftLeft 1 sH) 1)
        sT (Nat.sub (Nat.shiftLeft 1 sT) 1)
        sTF (Nat.sub (Nat.shiftLeft 1 sTF) 1)
        fM hM aC tM tC triM triC tqM tqC D mb mMask stream aP aN tP tN gp gn =
      azRunStream fuel P m D mb mMask stream aP aN tP tN gp gn := by
  induction fuel with
  | zero =>
    intro stream aP aN tP tN gp gn
    unfold azRunStreamFast azRunStream
    cases Nat.beq stream 0
    · rfl
    · exact azFinishFast_eq P m D aP aN tP tN gp gn
  | succ fuel ih =>
    intro stream aP aN tP tN gp gn
    unfold azRunStreamFast azRunStream
    cases hs : Nat.beq stream 0 with
    | true => exact azFinishFast_eq P m D aP aN tP tN gp gn
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, azApplyRow, bool_rec_eq_ite']
      generalize hkind_g : Nat.land stream 31 = kind
      generalize harg_g : Nat.land (Nat.shiftRight stream 5) 255 = arg
      generalize hmult_g : Nat.land (Nat.shiftRight (Nat.shiftRight stream 5) 8) mMask = mult
      generalize hs3_g : Nat.shiftRight (Nat.shiftRight (Nat.shiftRight stream 5) 8) mb = s3
      have hih : ∀ aP' aN' tP' tN' gp' gn',
          azRunStreamFast fuel P m
            sF (Nat.sub (Nat.shiftLeft 1 sF) 1) sH (Nat.sub (Nat.shiftLeft 1 sH) 1)
            sT (Nat.sub (Nat.shiftLeft 1 sT) 1) sTF (Nat.sub (Nat.shiftLeft 1 sTF) 1)
            fM hM aC tM tC triM triC tqM tqC D mb mMask s3 aP' aN' tP' tN' gp' gn' =
          azRunStream fuel P m D mb mMask s3 aP' aN' tP' tN' gp' gn' :=
        fun _ _ _ _ _ _ => ih _ _ _ _ _ _ _
      simp only [hih]
      by_cases hm : Nat.beq mult 0 = true
      · have hm0 : mult = 0 := Nat.beq_eq.mp hm
        simp [hm0]
      have hmf : Nat.beq mult 0 = false := Bool.eq_false_iff.mpr hm
      have hmd : decide (mult = 0) = false := by rw [← az_beq_decide]; exact hmf
      simp only [hmf, hmd, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      have hF : azGetSlice fM arg sF (Nat.sub (Nat.shiftLeft 1 sF) 1) = fD arg := packedRep_getSlice hrF arg
      have hH : azGetSlice hM arg sH (Nat.sub (Nat.shiftLeft 1 sH) 1) = fH arg := packedRep_getSlice hrH arg
      have hC : azGetCnt aC arg = fC arg := packedRep_getCnt hrC arg
      have hT : azGetSlice tM arg sT (Nat.sub (Nat.shiftLeft 1 sT) 1) = fT arg := packedRep_getSlice hrT arg
      have hTC : azGetCnt tC arg = fTC arg := packedRep_getCnt hrTC arg
      have hR : azGetSlice triM arg sTF (Nat.sub (Nat.shiftLeft 1 sTF) 1) = fR arg := packedRep_getSlice hrR arg
      have hRC : azGetCnt triC arg = fRC arg := packedRep_getCnt hrRC arg
      have hQ : azGetSlice tqM arg sTF (Nat.sub (Nat.shiftLeft 1 sTF) 1) = fQ arg := packedRep_getSlice hrQ arg
      have hQC : azGetCnt tqC arg = fQC arg := packedRep_getCnt hrQC arg
      have ha := hacc arg mult aP aN tP tN gp gn false
      dsimp only at ha
      by_cases hk0 : kind ≤ 22
      · have : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 ∨ kind = 6 ∨
            kind = 7 ∨ kind = 8 ∨ kind = 9 ∨ kind = 10 ∨ kind = 11 ∨ kind = 12 ∨ kind = 13 ∨
            kind = 14 ∨ kind = 15 ∨ kind = 16 ∨ kind = 17 ∨ kind = 18 ∨ kind = 19 ∨ kind = 20 ∨
            kind = 21 ∨ kind = 22 := by omega
        rcases this with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk |
          hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk <;>
          simp +decide only [hk, az_ble_decide, az_beq_decide, bool_rec_eq_ite', Bool.false_eq_true, ↓reduceIte, option_rec_eq_match]
        · -- kind = 0
          cases Nat.blt arg m.nv
          · rfl
          · simp only [↓reduceIte, hF, hH, hC]
            rw [(ha _).1]; cases Nat.blt 0 (fC arg) <;> rfl
        · -- kind = 1
          cases Nat.blt arg m.nv
          · rfl
          · simp only [↓reduceIte, hF, hH, hC]
            rw [(ha _).2.1]; cases Nat.blt 0 (fC arg) <;> rfl
        · -- kind = 2
          cases Nat.blt arg m.nv
          · rfl
          · simp only [↓reduceIte, hF, hH, hC]
            rw [(ha _).2.2.1]; cases Nat.blt 0 (fC arg) <;> rfl
        · -- kind = 3
          cases Nat.blt arg m.nv
          · rfl
          · simp only [↓reduceIte, hF, hH, hC]
            rw [(ha _).2.2.2.1]; cases Nat.blt 0 (fC arg) <;> rfl
        · -- kind = 4
          cases Nat.blt arg m.nv
          · rfl
          · simp only [↓reduceIte, hT, hTC]
            cases Nat.blt (placedFaceSq (vCountFinals P arg))
                (minVertexWeightS7 m.effMaxF (vCountFinals P arg) (vCountHoles P arg))
            · rfl
            · simp only [↓reduceIte]; rw [(ha _).2.2.2.2.1]; cases Nat.blt 0 (fTC arg) <;> rfl
        · -- kind = 5
          cases Nat.blt arg m.nv
          · rfl
          · simp only [↓reduceIte, hR, hRC]
            cases (Nat.beq (vCountHoles P arg) 0 && Nat.blt 0 (Nat.add (vCountFinals P arg).r5 (vCountFinals P arg).r6) &&
              Nat.blt 0 (azTriExcessS7 (vCountFinals P arg).t (vCountFinals P arg).q (vCountFinals P arg).r5 (vCountFinals P arg).r6))
            · rfl
            · simp only [↓reduceIte]; rw [(ha _).2.2.2.2.2.1]; cases Nat.blt 0 (fRC arg) <;> rfl
        · -- kind = 6
          cases Nat.blt arg m.nv
          · rfl
          · simp only [↓reduceIte, hQ, hQC]
            cases (Nat.beq (vCountHoles P arg) 0 && Nat.blt 0 (Nat.add (vCountFinals P arg).r5 (vCountFinals P arg).r6) &&
              Nat.blt 0 (azTQExcessS7 (vCountFinals P arg).t (vCountFinals P arg).q (vCountFinals P arg).r5 (vCountFinals P arg).r6))
            · rfl
            · simp only [↓reduceIte]; rw [(ha _).2.2.2.2.2.2]; cases Nat.blt 0 (fQC arg) <;> rfl
        · -- kind = 7
          cases azGetOpt P.finals arg with
          | none => rfl
          | some f => simp only [azAddRangeP_eq_rep, azAddSlot, azSC]
        · -- kind = 8
          cases azGetOpt P.finals arg with
          | none => rfl
          | some f => simp only [azAddRangeP_eq_rep, azAddSlot, azSC]
        · -- kind = 9
          cases azGetOpt P.finals (Nat.shiftRight arg 3) with
          | none => rfl
          | some f => cases Nat.blt (Nat.land arg 7) (listLenAux f 0) <;> cases Nat.beq (listLenAux f 0) 3 <;> simp [azAddSlot, azSC, nadd_assoc]
        · -- kind = 10
          cases azGetOpt P.finals (Nat.shiftRight arg 3) with
          | none => rfl
          | some f => cases Nat.blt (Nat.land arg 7) (listLenAux f 0) <;> cases Nat.beq (listLenAux f 0) 3 <;> simp [azAddSlot, azSC, nadd_assoc]
        · -- kind = 11
          cases azGetOpt P.finals (Nat.shiftRight arg 3) with
          | none => rfl
          | some f => cases Nat.blt (Nat.land arg 7) (listLenAux f 0) <;> cases Nat.beq (listLenAux f 0) 3 <;> simp [azAddSlot, azSC, nadd_assoc]
        · -- kind = 12
          cases azGetOpt P.finals (Nat.shiftRight arg 3) with
          | none => rfl
          | some f => cases Nat.blt (Nat.land arg 7) (listLenAux f 0) <;> cases Nat.beq (listLenAux f 0) 3 <;> simp [azAddSlot, azSC, nadd_assoc]
        · -- kind = 13
          cases azGetOpt P.finals (Nat.shiftRight arg 3) with
          | none => rfl
          | some f => cases Nat.blt (Nat.land arg 7) (listLenAux f 0) <;> cases Nat.beq (listLenAux f 0) 3 <;> simp [azAddSlot, azSC, nadd_assoc]
        · -- kind = 14
          cases azGetOpt P.finals (Nat.shiftRight arg 3) with
          | none => rfl
          | some f => cases Nat.blt (Nat.land arg 7) (listLenAux f 0) <;> cases Nat.beq (listLenAux f 0) 3 <;> simp [azAddSlot, azSC, nadd_assoc]
        · -- kind = 15
          cases azGetOpt P.finals (Nat.shiftRight arg 3) with
          | none => rfl
          | some f => cases Nat.blt (Nat.land arg 7) (listLenAux f 0) <;> cases Nat.beq (listLenAux f 0) 3 <;> simp [azAddSlot, azSC, nadd_assoc]
        · -- kind = 16
          cases azGetOpt P.finals (Nat.shiftRight arg 3) with
          | none => rfl
          | some f => cases Nat.blt (Nat.land arg 7) (listLenAux f 0) <;> cases Nat.beq (listLenAux f 0) 4 <;> simp [azAddSlot, azSC, nadd_assoc]
        · -- kind = 17
          cases azGetOpt P.finals (Nat.shiftRight arg 3) with
          | none => rfl
          | some f => cases Nat.blt (Nat.land arg 7) (listLenAux f 0) <;> cases Nat.beq (listLenAux f 0) 4 <;> simp [azAddSlot, azSC, nadd_assoc]
        · -- kind = 18
          cases azGetOpt P.finals (Nat.shiftRight arg 3) with
          | none => rfl
          | some f => cases Nat.blt (Nat.land arg 7) (listLenAux f 0) <;> cases Nat.blt 3 (listLenAux f 0) <;> simp [azAddSlot, azSC, nadd_assoc]
        · -- kind = 19
          cases azGetOpt P.holes arg with
          | none => rfl
          | some h => simp only [azAddRangeP_eq_rep, azAddSlot, azSC, azTwoS0Hi, nadd_assoc]
        · -- kind = 20
          cases azGetOpt P.holes (Nat.shiftRight arg 4) with
          | none => rfl
          | some h => cases Nat.blt (Nat.land arg 15) (listLenAux h 0) <;> simp [azAddSlot, azSC, nadd_assoc]
        · -- kind = 21
          cases azGetOpt P.holes (Nat.shiftRight arg 4) with
          | none => rfl
          | some h => cases Nat.blt (Nat.land arg 15) (listLenAux h 0) <;> simp [azAddSlot, azSC, nadd_assoc]
        · -- kind = 22
          cases (Nat.blt 0 m.nh && Nat.ble m.nv 15) <;> simp [azAddRangeP_eq_rep, azSC]
      · have h1 : Nat.ble kind 6 = false := az_ble_eq_false (by omega)
        have h2 : Nat.ble kind 18 = false := az_ble_eq_false (by omega)
        have h3 : Nat.ble kind 20 = false := az_ble_eq_false (by omega)
        have hne : ∀ n, n ≤ 22 → Nat.beq kind n = false := fun n hn => by
          cases hb : Nat.beq kind n; rfl; have := Nat.beq_eq.mp hb; omega
        simp [h1, h2, h3, hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
          hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), hne 8 (by omega),
          hne 19 (by omega), hne 20 (by omega), hne 21 (by omega), hne 22 (by omega)]

/-- Exact kernel equivalence: `pruneAzimTauS7AFast = true → pruneAzimTauS7A = true`. -/
theorem pruneAzimTauS7AFast_imp {maxFace : Nat} {P : PeelState} {payload : Nat}
    (h : pruneAzimTauS7AFast maxFace P payload = true) :
    pruneAzimTauS7A maxFace P payload = true := by
  unfold pruneAzimTauS7AFast at h
  unfold pruneAzimTauS7A
  dsimp only at h ⊢
  let cond := Nat.blt 0 (Nat.land payload 4294967295) &&
    Nat.blt 0 (Nat.land (Nat.shiftRight payload 32) 63) &&
    Nat.ble (Nat.land (Nat.shiftRight payload 32) 63) 32 &&
    azValidState P
  cases hc : cond with
  | false =>
    change Bool.rec false _ cond = true at h
    rw [hc] at h; cases h
  | true =>
    change Bool.rec false _ cond = true at h
    change (if cond = true then _ else false) = true
    rw [hc] at h ⊢
    simp only [cond, Bool.and_eq_true, azValidState, Nat.ble_eq, listLenAux_eq_len, Nat.zero_add] at hc
    obtain ⟨⟨⟨_, _⟩, _⟩, ⟨⟨⟨⟨⟨_, _⟩, hnf_le⟩, hnh_le⟩, hvf⟩, hvh⟩⟩ := hc
    have hnd_eq : (azBuildMeta maxFace P).nd = (P.finals.map List.length).sum := by
      simp [azBuildMeta, (azBuildOff_props P.finals 0).1]
    have hnhv_eq : (azBuildMeta maxFace P).nhv = (P.holes.map List.length).sum := by
      simp [azBuildMeta, (azBuildOff_props P.holes 0).1]
    have hnf_eq : (azBuildMeta maxFace P).nf = P.finals.length := by
      simp [azBuildMeta, listLenAux_eq_len]
    have hnh_eq : (azBuildMeta maxFace P).nh = P.holes.length := by
      simp [azBuildMeta, listLenAux_eq_len]
    have hfin_bd : (P.finals.map List.length).sum ≤ 186 := by
      have haux : ∀ fs, azValidFinals P.nv fs = true → (fs.map List.length).sum ≤ fs.length * 6 := by
        intro fs; induction fs with
        | nil => intro _; simp
        | cons f rest ih =>
          intro hvf'
          cases f with | nil => cases hvf' | cons x xs =>
            simp only [azValidFinals, Bool.and_eq_true, Nat.ble_eq, listLenAux_eq_len, Nat.zero_add, List.length_cons] at hvf'
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have := ih hvf'.2; omega
      have := haux P.finals hvf; omega
    have hhol_bd : (P.holes.map List.length).sum ≤ 225 := by
      have haux : ∀ hs, azValidHoles P.nv hs = true → (hs.map List.length).sum ≤ hs.length * 15 := by
        intro hs; induction hs with
        | nil => intro _; simp
        | cons h0 rest ih =>
          intro hvh'
          simp only [azValidHoles, Bool.and_eq_true, Nat.ble_eq, listLenAux_eq_len, Nat.zero_add] at hvh'
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have := ih hvh'.2; omega
      have := haux P.holes hvh; omega
    let m := azBuildMeta maxFace P
    let sF := Nat.shiftLeft m.nd 6
    let sH := Nat.shiftLeft m.nhv 6
    let sT := Nat.shiftLeft (Nat.add m.nf m.nh) 6
    let sTF := Nat.shiftLeft m.nf 6
    have hsF : sF = (P.finals.map List.length).sum * 64 := by
      dsimp only [sF, m]; change m.nd <<< 6 = _; rw [Nat.shiftLeft_eq, hnd_eq]
    have hsH : sH = (P.holes.map List.length).sum * 64 := by
      dsimp only [sH, m]; change m.nhv <<< 6 = _; rw [Nat.shiftLeft_eq, hnhv_eq]
    have hsT : sT = (P.finals.length + P.holes.length) * 64 := by
      dsimp only [sT, m]; change (m.nf + m.nh) <<< 6 = _; rw [Nat.shiftLeft_eq, hnf_eq, hnh_eq]
    have hsTF : sTF = P.finals.length * 64 := by
      dsimp only [sTF, m]; change m.nf <<< 6 = _; rw [Nat.shiftLeft_eq, hnf_eq]
    obtain ⟨gD, gC, gT, gTC, gR, gRC, gQ, gQC, fM, aC1, tM1, tC1, triM, triC, tqM, tqC,
      hpf_eq, hrF, hrC1, hCb1, hrT1, hrTC1, hTb1, hTCb1, hrR, hrRC, hrQ, hrQC, hfk⟩ :=
      azPackFinals_spec m sF sT sTF P.finals m.fOff 0 0 rfl
        (by rw [hsF]; omega) (by rw [hsT]; omega) (by rw [hsTF]; omega)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        0 0 0 0 0 0 0 0 0 0
        (packedRep_zero sF) (packedRep_zero 9) (packedRep_zero sT) (packedRep_zero 9)
        (packedRep_zero sTF) (packedRep_zero 9) (packedRep_zero sTF) (packedRep_zero 9)
        (fun _ => Nat.two_pow_pos 0) (fun _ => Nat.two_pow_pos 0) (fun _ => Nat.two_pow_pos 0) (fun _ => Nat.two_pow_pos 0)
        (fun _ => Nat.le_refl 0) (by omega)
        (fun _ => Nat.le_refl 0) (fun _ => Nat.le_refl 0) (fun _ => Nat.le_refl 0) (by omega) _
    obtain ⟨gH, gHC, gHT, gHTC, hM, aC, tM, tC, hph_eq, hrH, hrC, hrT, hrTC, hhk⟩ :=
      azPackHoles_spec m m.nf sH sT rfl P.holes m.hOff 0 0 rfl
        (by rw [hsH]; omega) (by rw [hsT, hnf_eq]; omega)
        (fun _ => 0) (fun v => 0 + gC v) (fun v => 0 + gT v) (fun v => 0 + gTC v)
        0 aC1 tM1 tC1 (0 + (P.finals.map List.length).sum) (0 + P.finals.length)
        (packedRep_zero sH) hrC1 hrT1 hrTC1
        (fun _ => Nat.two_pow_pos 0) (by rw [hnf_eq]; simpa using hTb1)
        hCb1 (by omega) hTCb1 (by omega) _
    simp only [Nat.zero_add] at hrF hrH hrC hrT hrTC hrR hrRC hrQ hrQC
    rw [hpf_eq, hph_eq] at h
    rw [azRunStreamFast_eq P m sF sH sT sTF
      gD gH (fun v => gC v + gHC v) (fun v => gT v + gHT v) (fun v => gTC v + gHTC v)
      gR gRC gQ gQC fM hM aC tM tC triM triC tqM tqC
      hrF hrH hrC hrT hrTC hrR hrRC hrQ hrQC _] at h
    · exact h
    · intro v mult aP aN tP tN gp gn hit k
      have hcomb_2 : ∀ (b1 b2 x y z : Nat),
          Nat.add (Nat.add x (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) y) (Nat.shiftLeft b1 6)))
            (Nat.shiftLeft (Nat.mul (Nat.mul mult azSC) z) (Nat.shiftLeft b2 6)) =
          Nat.add x (Nat.mul (Nat.mul mult azSC) (Nat.add (Nat.shiftLeft y (Nat.shiftLeft b1 6)) (Nat.shiftLeft z (Nat.shiftLeft b2 6)))) := by
        intro b1 b2 x y z
        change x + (mult * azSC * y) <<< (b1 <<< 6) + (mult * azSC * z) <<< (b2 <<< 6) =
          x + mult * azSC * (y <<< (b1 <<< 6) + z <<< (b2 <<< 6))
        simp only [Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      have hcomb_c : ∀ (x y z : Nat),
          Nat.add (Nat.add x (Nat.mul (Nat.mul mult azSC) y)) (Nat.mul (Nat.mul mult azSC) z) =
          Nat.add x (Nat.mul (Nat.mul mult azSC) (y + z)) := fun x y z => by
        change x + mult * azSC * y + mult * azSC * z = x + mult * azSC * (y + z)
        rw [Nat.mul_add, Nat.add_assoc]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [(hfk v mult aP aN tP tN gp gn hit _).1, (hhk v mult _ aN _ tN gp gn _ k).1,
          hcomb_2, hcomb_c, nat_blt_add_eq]; rfl
      · rw [(hfk v mult aP aN tP tN gp gn hit _).2.1, (hhk v mult aP _ tP _ gp gn _ k).2.1,
          hcomb_2, hcomb_c, nat_blt_add_eq]; rfl
      · rw [(hfk v mult aP aN tP tN gp gn hit _).2.2.1, (hhk v mult _ aN _ tN gp gn _ k).2.2.1,
          hcomb_2, hcomb_c, nat_blt_add_eq]; rfl
      · rw [(hfk v mult aP aN tP tN gp gn hit _).2.2.2.1, (hhk v mult aP _ tP _ gp gn _ k).2.2.2.1,
          hcomb_2, hcomb_c, nat_blt_add_eq]; rfl
      · rw [(hfk v mult aP aN tP tN gp gn hit _).2.2.2.2.1, (hhk v mult _ aN _ tN gp gn _ k).2.2.2.2,
          hcomb_c, hcomb_c, nat_blt_add_eq]; rfl
      · exact (hfk v mult aP aN tP tN gp gn hit k).2.2.2.2.2.1
      · exact (hfk v mult aP aN tP tN gp gn hit k).2.2.2.2.2.2

end Kepler.Graphs.StaticCert
