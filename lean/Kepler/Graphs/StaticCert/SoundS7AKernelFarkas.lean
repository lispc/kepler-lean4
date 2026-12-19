/-
  Pure-Kernel Zero-Mathlib Farkas, Contact-Kill & S2 Helper Soundness for `CheckerS7AKernel`
  (`Kepler.Graphs.StaticCert.SoundS7AKernelFarkas`).

  Split from `SoundS7AKernel.lean` to stay under the 2,000 LOC module limit.
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticCert.SoundS7AKernel

@[expose] public section

namespace Kepler.Graphs.StaticCert

private theorem placedFaceSq_bit_eq (vc v : Nat) :
    let x := Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535
    Nat.add (Nat.add (Nat.mul 2058 (Nat.land (Nat.shiftRight x 4) 15))
      (Nat.mul 4819 (Nat.land (Nat.shiftRight x 8) 15)))
      (Nat.mul 7120 (Nat.shiftRight x 12)) = placedFaceSq (getVCGmp vc v) := by
  have hvc := getVCGmp_bit_eq vc v; dsimp only at hvc; rw [← hvc]; rfl

theorem prunePairVS7AFast_imp {maxFace : Nat} {P : PeelState} {nf fsq vc adj fmask u v : Nat}
    (hinv : StateInv P nf fsq vc adj fmask)
    (h : prunePairVS7AFast maxFace P fsq vc fmask u v = true) :
    prunePairVS7 maxFace P u v = true := by
  unfold prunePairVS7AFast at h; unfold prunePairVS7
  by_cases hu : Nat.ble P.nv u = true
  · simp only [hu] at h; cases h
  by_cases hv : Nat.ble P.nv v = true
  · simp only [Bool.eq_false_iff.mpr hu, hv] at h; cases h
  by_cases huv : Nat.beq u v = true
  · simp only [Bool.eq_false_iff.mpr hu, Bool.eq_false_iff.mpr hv, huv] at h; cases h
  have hub := Bool.eq_false_iff.mpr hu; have hvb := Bool.eq_false_iff.mpr hv; have huvb := Bool.eq_false_iff.mpr huv
  simp only [hub, hvb, huvb, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h ⊢
  have hu16 : u < 16 := Nat.lt_trans (Nat.lt_of_not_le fun hl => hu (Nat.ble_eq.mpr hl)) hinv.1
  have hv16 : v < 16 := Nat.lt_trans (Nat.lt_of_not_le fun hl => hv (Nat.ble_eq.mpr hl)) hinv.1
  by_cases hfm : fmaskDisjointS7A fmask u v = true
  · simp only [hfm] at h
    have hnb : noListContainsBoth u v P.finals = true := by rw [← hinv.2.2.2.2.2.2.2.2.2.2 u v hu16 hv16]; exact hfm
    have hnb_f : ∀ f ∈ P.finals, ¬(u ∈ f ∧ v ∈ f) := by
      have hmem_nc : ∀ x l, natContains x l = true ↔ x ∈ l := fun x l => by
        induction l with | nil => simp [natContains] | cons y _ ih =>
          unfold natContains; cases hb : Nat.beq x y
          · simp [ih]; exact fun h => by subst h; simp at hb
          · simp [Nat.eq_of_beq_eq_true hb]
      have hgo : ∀ fs, noListContainsBoth u v fs = true → ∀ f ∈ fs, ¬(u ∈ f ∧ v ∈ f) := fun fs => by
        induction fs with | nil => intro _ _ hf; cases hf | cons f _ ihf =>
          intro hnl g hg; unfold noListContainsBoth at hnl
          rcases List.mem_cons.mp hg with rfl | hg'
          · rintro ⟨hu', hv'⟩; rw [(hmem_nc u g).mpr hu', (hmem_nc v g).mpr hv'] at hnl; cases hnl
          · cases hc : natContains u f && natContains v f
            · rw [hc] at hnl; exact ihf hnl g hg'
            · rw [hc] at hnl; cases hnl
      exact hgo P.finals hnb
    rw [pairVScanHolesK_eq] at h
    cases hph : pairVScanHoles u v P.holes 0 0
    · rw [hph] at h; cases h
    · rw [hph] at h; dsimp only at h; rw [pairVScanFinals_eq_of_noBoth u v P.finals hinv.2.2.2.1 hnb_f]; dsimp only
      have hfsq_a : fsq = faceSqSumAux P.finals 0 := hinv.2.2.2.2.1
      have hvcU := getVCGmp_bit_eq vc u; dsimp only at hvcU
      have hvcV := getVCGmp_bit_eq vc v; dsimp only at hvcV
      have hplU := placedFaceSq_bit_eq vc u; dsimp only at hplU
      have hplV := placedFaceSq_bit_eq vc v; dsimp only at hplV
      rw [hfsq_a, effSplitMaxFaceS7K_eq, minVertexWeightS7K_eq, minVertexWeightS7K_eq, shiftLeft_4_eq_mul16, shiftLeft_4_eq_mul16, hvcU, hvcV, hplU, hplV, hinv.2.2.2.2.2.2.2.1 u, hinv.2.2.2.2.2.2.2.1 v] at h
      exact h
  · simp only [Bool.eq_false_iff.mpr hfm] at h; cases h

private theorem farkasPassS7A_eq (effMaxF : Nat) (P : PeelState) (vc : Nat) (hnv16 : P.nv < 16)
    (ds : List (Nat × Nat × Nat)) (rhs0 y3 y4 yA y0 y0Sum : Nat)
    (st6 : Nat × Nat × Nat × Nat × Nat × Nat)
    (h : farkasPassS7A effMaxF P vc ds rhs0 y3 y4 yA y0 y0Sum = some st6) :
    sumDualRhsGmpS7 effMaxF P vc ds rhs0 = some st6.1 ∧
    buildDualGmpS7 ds y3 y4 yA = (st6.2.1, st6.2.2.1, st6.2.2.2.1) ∧
    y0BuildSpec ds y0 = st6.2.2.2.2.1 ∧ y0Sum + y0SumSpec ds = st6.2.2.2.2.2 ∧
    (∀ d ∈ ds, d.1 = 0 → d.2.1 < 16) := by
  induction ds generalizing rhs0 y3 y4 yA y0 y0Sum with
  | nil => cases h; exact ⟨rfl, rfl, rfl, by simp [y0SumSpec], fun _ hm => by cases hm⟩
  | cons d rest ih =>
    rcases d with ⟨kind, v, y⟩
    have hfp_step : farkasPassS7A effMaxF P vc ((kind, v, y) :: rest) rhs0 y3 y4 yA y0 y0Sum =
        Bool.rec (let x := Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535
          let t := Nat.land x 15; let q := Nat.land (Nat.shiftRight x 4) 15
          let r5 := Nat.land (Nat.shiftRight x 8) 15; let r6 := Nat.shiftRight x 12
          let h := vCountHolesAuxK v P.holes 0; let dy := Nat.shiftLeft y (Nat.mul 16 v)
          Bool.rec (Bool.rec none (Bool.rec (Bool.rec none
            (farkasPassS7A effMaxF P vc rest (Nat.add rhs0 (Nat.mul y (tqExcessS7K t q r5 r6))) (Nat.add y3 dy) (Nat.add y4 dy) yA y0 y0Sum) (Nat.beq kind 2))
            (farkasPassS7A effMaxF P vc rest (Nat.add rhs0 (Nat.mul y (triExcessS7K t q r5 r6))) (Nat.add y3 dy) y4 yA y0 y0Sum) (Nat.beq kind 1)) (Nat.beq h 0))
            (farkasPassS7A effMaxF P vc rest (Nat.add rhs0 (Nat.mul y (minVertexWeightS7K effMaxF t q r5 r6 h))) (Nat.add y3 dy) (Nat.add y4 dy) (Nat.add yA dy) (Nat.add y0 dy) (Nat.add y0Sum y)) (Nat.beq kind 0))
          none (Nat.ble P.nv v) := by
      unfold farkasPassS7A; dsimp only; rw [shiftLeft_4_eq_mul16 v]
    rw [hfp_step] at h; dsimp only at h
    unfold sumDualRhsGmpS7 buildDualGmpS7 y0BuildSpec y0SumSpec
    by_cases hnv : Nat.ble P.nv v = true; simp only [hnv] at h; cases h
    simp only [Bool.eq_false_iff.mpr hnv, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hv16 : v < 16 := Nat.lt_trans (Nat.lt_of_not_le fun hl => hnv (Nat.ble_eq.mpr hl)) hnv16
    rw [vCountHolesAuxK_eq, minVertexWeightS7K_eq, triExcessS7K_eq, tqExcessS7K_eq] at h
    have hvc := getVCGmp_bit_eq vc v
    have hdy : Nat.shiftLeft y (Nat.mul 16 v) = y * pow16v v := by rw [pow16v_eq_shift, nat_shiftLeft_eq, nat_shiftLeft_eq, Nat.one_mul]
    by_cases hk0 : Nat.beq kind 0 = true
    · simp only [hk0, ↓reduceIte] at h ⊢; rcases ih _ _ _ _ _ _ h with ⟨hr, hb, hy0, hys, hd16⟩
      refine ⟨by rw [← hvc]; exact hr, by rw [← hdy]; exact hb, by rw [← hdy]; exact hy0, by change y0Sum + y + y0SumSpec rest = _ at hys; omega, fun d' hm hk' => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm'; exact hv16; exact hd16 d' hm' hk'
    · have hk0b := Bool.eq_false_iff.mpr hk0; simp only [hk0b, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hh0 : Nat.beq (vCountHolesAux v P.holes 0) 0 = true
      · have hh0c : Nat.beq (vCountHoles P v) 0 = true := hh0
        simp only [hh0] at h; simp only [hh0c, ↓reduceIte]
        have hk0b := Bool.eq_false_iff.mpr hk0
        have hnot0 : (kind = 1 ∨ kind = 2) → (∀ d'' ∈ rest, d''.1 = 0 → d''.2.1 < 16) → ∀ d' ∈ (kind, v, y) :: rest, d'.1 = 0 → d'.2.1 < 16 := by
          intro _ hd16 d' hm hk'; rcases List.mem_cons.mp hm with rfl | hm'; (exfalso; dsimp only at hk'; rw [hk'] at hk0b; cases hk0b); exact hd16 d' hm' hk'
        by_cases hk1 : Nat.beq kind 1 = true
        · simp only [hk1, ↓reduceIte] at h ⊢; rcases ih _ _ _ _ _ _ h with ⟨hr, hb, hy0, hys, hd16⟩
          exact ⟨by rw [← hvc]; exact hr, by rw [← hdy]; exact hb, hy0, hys, hnot0 (Or.inl (Nat.eq_of_beq_eq_true hk1)) hd16⟩
        · simp only [Bool.eq_false_iff.mpr hk1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hk2 : Nat.beq kind 2 = true
          · simp only [hk2, ↓reduceIte] at h ⊢; rcases ih _ _ _ _ _ _ h with ⟨hr, hb, hy0, hys, hd16⟩
            exact ⟨by rw [← hvc]; exact hr, by rw [← hdy]; exact hb, hy0, hys, hnot0 (Or.inr (Nat.eq_of_beq_eq_true hk2)) hd16⟩
          · simp only [Bool.eq_false_iff.mpr hk2] at h; cases h
      · simp only [Bool.eq_false_iff.mpr hh0] at h; cases h

theorem checkHolesDualY0S7A_imp (D : Nat) (ds : List (Nat × Nat × Nat)) (hs : List (List Nat))
    (h16 : ∀ d ∈ ds, d.1 = 0 → d.2.1 < 16) (hys : y0SumSpec ds < 65536)
    (h : checkHolesDualY0S7A D (y0BuildSpec ds 0) hs = true) :
    checkHolesDualS7 D ds hs = true := by
  have hget : ∀ v, getDual16K (y0BuildSpec ds 0) v = laneY0Spec v ds := fun v => by
    rw [getDual16K_eq]
    have haux := getDual16_y0BuildSpec_aux ds 0 0 h16 (by decide)
      (fun _ => by unfold getDual16; change (0 / _) % 65536 ≤ 0; rw [Nat.zero_div, Nat.zero_mod]; exact Nat.zero_le 0) ((Nat.zero_add _).symm ▸ hys) v
    change getDual16 (y0BuildSpec ds 0) v = getDual16 0 v + laneY0Spec v ds at haux
    have h0 : getDual16 0 v = 0 := by unfold getDual16; change (0 / _) % 65536 = 0; rw [Nat.zero_div, Nat.zero_mod]
    rw [h0, Nat.zero_add] at haux; exact haux
  have hsum : ∀ l acc, holeSumY0S7A (y0BuildSpec ds 0) l acc = acc + (l.map (fun v => laneY0Spec v ds)).sum := fun l => by
    induction l with | nil => intro acc; simp [holeSumY0S7A] | cons x xs ih =>
      intro acc; unfold holeSumY0S7A; dsimp only; rw [hget x]
      change holeSumY0S7A (y0BuildSpec ds 0) xs (acc + laneY0Spec x ds) = _
      rw [ih (acc + laneY0Spec x ds)]; simp [List.map_cons, List.sum_cons, Nat.add_assoc]
  induction hs with
  | nil => rfl
  | cons hole rest ih =>
    unfold checkHolesDualY0S7A at h; dsimp only at h; unfold checkHolesDualS7; dsimp only
    have hcs : List.rec (holeSumY0S7A (y0BuildSpec ds 0) hole 0) (fun a r1 _ => List.rec (holeSumY0S7A (y0BuildSpec ds 0) hole 0) (fun b r2 _ =>
        List.rec (holeSumY0S7A (y0BuildSpec ds 0) hole 0) (fun c r3 _ =>
        List.rec (Nat.add (Nat.add (getDual16K (y0BuildSpec ds 0) a) (getDual16K (y0BuildSpec ds 0) b)) (getDual16K (y0BuildSpec ds 0) c)) (fun d r4 _ =>
        List.rec (Nat.add (Nat.add (getDual16K (y0BuildSpec ds 0) a) (getDual16K (y0BuildSpec ds 0) b)) (Nat.add (getDual16K (y0BuildSpec ds 0) c) (getDual16K (y0BuildSpec ds 0) d))) (fun e r5 _ =>
        List.rec (Nat.add (Nat.add (Nat.add (getDual16K (y0BuildSpec ds 0) a) (getDual16K (y0BuildSpec ds 0) b)) (Nat.add (getDual16K (y0BuildSpec ds 0) c) (getDual16K (y0BuildSpec ds 0) d))) (getDual16K (y0BuildSpec ds 0) e))
          (fun _ _ _ => holeSumY0S7A (y0BuildSpec ds 0) hole 0) r5) r4) r3) r2) r1) hole = (hole.map (fun v => laneY0Spec v ds)).sum := by
      rcases hole with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩ <;> simp [hsum, hget, Nat.add_assoc]
    rw [hcs] at h
    cases hle : Nat.ble (hole.map (fun v => laneY0Spec v ds)).sum D
    · rw [hle] at h; cases h
    · rw [hle] at h; dsimp only at h
      have hle_d := Nat.le_trans (dualSumOnHoleS7_le_laneY0 hole ds) (Nat.ble_eq.mp hle)
      have hblt : Nat.blt D (dualSumOnHoleS7 hole ds 0) = false := by
        cases hb : Nat.blt D (dualSumOnHoleS7 hole ds 0); rfl; exfalso; exact Nat.not_lt.mpr hle_d (Nat.blt_eq.mp hb)
      rw [hblt]; exact ih h

theorem pruneFarkasGmpS7AFast_imp {maxFace : Nat} {P : PeelState} {nf fsq vc adj fmask D : Nat}
    {duals : List (Nat × Nat × Nat)} (hinv : StateInv P nf fsq vc adj fmask)
    (h : pruneFarkasGmpS7AFast maxFace P fsq vc D duals = true) :
    pruneFarkasGmpS7 maxFace P D duals = true := by
  unfold pruneFarkasGmpS7AFast at h; unfold pruneFarkasGmpS7
  by_cases hD : Nat.beq D 0 = true; simp only [hD] at h; cases h
  simp only [Bool.eq_false_iff.mpr hD, Bool.false_eq_true, ↓reduceIte] at h ⊢
  rw [hinv.2.2.2.2.1] at h
  have hsq : faceSqSum P.finals = (scanFinalsGmp P.finals 0 0).1 := (faceSqSum_eq_scanFinalsGmp P.finals 0 0).symm
  rw [hsq, hinv.2.2.2.2.2.2.1, effSplitMaxFaceS7K_eq] at h
  cases hfp : farkasPassS7A (effSplitMaxFaceS7 maxFace (scanFinalsGmp P.finals 0 0).1) P (scanFinalsGmp P.finals 0 0).2 duals 0 0 0 0 0 0
  · rw [hfp] at h; cases h
  · rw [hfp] at h; dsimp only at h; rename_i val
    rcases farkasPassS7A_eq _ P _ hinv.1 duals 0 0 0 0 0 0 _ hfp with ⟨hr, hb, hy0, hys, hd16⟩
    rw [hr, hb]; dsimp only; rw [checkFinalsDualGmpS7K_eq] at h
    cases hcf : checkFinalsDualGmpS7 D val.2.1 val.2.2.1 val.2.2.2.1 P.finals val.1
    · rw [hcf] at h; cases h
    · rw [hcf] at h; dsimp only at h ⊢
      have hb_and : ∀ b c : Bool, Bool.rec false c b = true → b = true ∧ c = true := fun b c hb => by cases b <;> cases c <;> simp_all
      by_cases hbig : Nat.ble 65536 val.2.2.2.2.2 = true
      · simp only [hbig] at h; rcases hb_and _ _ h with ⟨hh, hble⟩; rw [checkHolesDualS7K_eq] at hh; rw [hh]; exact hble
      · simp only [Bool.eq_false_iff.mpr hbig] at h; rcases hb_and _ _ h with ⟨hh, hble⟩
        have hlt : y0SumSpec duals < 65536 := by have := Nat.lt_of_not_le fun hl => hbig (Nat.ble_eq.mpr hl); omega
        rw [← hy0] at hh; rw [checkHolesDualY0S7A_imp D duals P.holes hd16 hlt hh]; exact hble

private theorem dropFast_len_s7a (n : Nat) (l : List Nat) : (dropFast n l).length = l.length - n := by
  induction n generalizing l with | zero => simp [dropFast] | succ n ih => cases l with | nil => simp [dropFast] | cons _ xs => simpa [dropFast] using ih xs

private theorem natGet_dropFast_s7a (n i : Nat) (l : List Nat) : natGet (dropFast n l) i = natGet l (n + i) := by
  induction n generalizing l with
  | zero => exact congrArg (natGet l) (Nat.zero_add i).symm
  | succ n ih => cases l with | nil => simp [dropFast, natGet] | cons _ xs =>
    rw [show n + 1 + i = (n + i) + 1 by omega]; exact ih xs

private theorem getCInfo_buildCInfoList_s7a (nv vc hRestGmp vclExc adjVcl : Nat) (vclOk : Bool)
    (l : List Nat) (i : Nat) (hi : i < l.length) :
    getCInfo (buildCInfoList nv vc hRestGmp vclExc adjVcl vclOk l) i =
      let v := natGet l i
      if Nat.blt v nv then ⟨true, getVCGmp vc v, permBitsGet hRestGmp v, if vclOk && adjBitZero adjVcl v then vclExc else 0⟩
      else ⟨false, ⟨0, 0, 0, 0⟩, 0, 0⟩ := by
  induction l generalizing i with | nil => cases hi | cons x xs ih => cases i with | zero => rfl | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

theorem revAccK_cons_s7a (x : Nat × Nat) (xs acc : List (Nat × Nat)) :
    revAccK (x :: xs) acc = revAccK xs [] ++ (x :: acc) := by
  rw [revAccK_eq, revAccK_eq]; change revAcc xs (x :: acc) = revAcc xs [] ++ (x :: acc)
  have h : ∀ l a b : List (Nat × Nat), revAcc l (a ++ b) = revAcc l a ++ b := fun l => by
    induction l with | nil => intro _ _; rfl | cons y ys ih => intro a b; exact ih (y :: a) b
  simpa using h xs [] (x :: acc)

private theorem specInfo_fst_acc (cs : List (Nat × Nat)) (p a1 a2 : Nat) :
    (specInfo cs p a1).1 = (specInfo cs p a2).1 := by
  induction cs generalizing p a1 a2 with | nil => rfl | cons cp tl ih => exact ih cp.1 _ _

theorem specInfo_append_fst (cs1 cs2 : List (Nat × Nat)) (prev acc : Nat) :
    (specInfo (cs1 ++ cs2) prev acc).1 = (specInfo cs2 (specInfo cs1 prev 0).1 0).1 := by
  induction cs1 generalizing prev acc with
  | nil => exact specInfo_fst_acc cs2 prev acc 0
  | cons cp tl ih =>
    have h := ih cp.1 (acc + cp.2 + 1)
    rw [show (specInfo (cp :: tl) prev 0).1 = (specInfo tl cp.1 (0 + cp.2 + 1)).1 from rfl, specInfo_fst_acc tl cp.1 (0 + cp.2 + 1) 0]
    exact h

theorem specInfo_append_snd (cs1 cs2 : List (Nat × Nat)) (prev acc : Nat) :
    (specInfo (cs1 ++ cs2) prev acc).2 =
      (specInfo cs1 prev acc).2 + (specInfo cs2 (specInfo cs1 prev 0).1 0).2 := by
  have hshift : ∀ (cs : List (Nat × Nat)) p a b, (specInfo cs p (a + b)).2 = a + (specInfo cs p b).2 := fun cs => by
    induction cs with | nil => intro _ _ _; rfl | cons cp tl ih =>
      intro p a b; unfold specInfo; rw [show a + b + cp.2 + 1 = a + (b + cp.2 + 1) by omega]; exact ih cp.1 a _
  induction cs1 generalizing prev acc with
  | nil => change (specInfo cs2 prev acc).2 = acc + (specInfo cs2 prev 0).2; simpa using hshift cs2 prev acc 0
  | cons cp tl ih =>
    change (specInfo (tl ++ cs2) cp.1 (acc + cp.2 + 1)).2 =
      (specInfo tl cp.1 (acc + cp.2 + 1)).2 + (specInfo cs2 (specInfo tl cp.1 (0 + cp.2 + 1)).1 0).2
    rw [ih cp.1 (acc + cp.2 + 1), specInfo_fst_acc tl cp.1 (0 + cp.2 + 1) 0]

private theorem checkContactsKilledS7A_append (cInfos : List CVertInfo) (cs1 : List (Nat × Nat))
    (ci p nextCi : Nat) (nextPZero : Bool) (k fsqk effk prevCi : Nat) :
    checkContactsKilledS7A cInfos nextCi (if nextPZero then 0 else 1) k fsqk effk prevCi (cs1 ++ [(ci, p)]) =
      (checkContactsKilledS7A cInfos ci (if Nat.beq p 0 then 0 else 1) k fsqk effk prevCi cs1 ||
       checkContactsKilledS7A cInfos nextCi (if nextPZero then 0 else 1) k fsqk effk (specInfo cs1 prevCi 0).1 [(ci, p)]) := by
  induction cs1 generalizing prevCi with
  | nil => rfl
  | cons cp tl ih =>
    rcases cp with ⟨a, pa⟩
    have hsf : (specInfo ((a, pa) :: tl) prevCi 0).1 = (specInfo tl a 0).1 := specInfo_fst_acc tl a (0 + pa + 1) 0
    have hro : (if (!(Nat.beq (if Nat.beq p 0 then 0 else 1) 0 && Nat.beq ci (a + 1))) = true then 1 else 0) =
        (if (!(Nat.beq p 0 && Nat.beq ci (a + 1))) = true then 1 else 0) := by cases Nat.beq p 0 <;> rfl
    cases tl with
    | nil =>
      rw [List.cons_append, List.nil_append]
      conv => lhs; unfold checkContactsKilledS7A
      conv => rhs; arg 1; unfold checkContactsKilledS7A
      dsimp only [specInfo]; rw [hro]
      cases (getCInfo cInfos (a - 2)).ok
      · have hnil : checkContactsKilledS7A cInfos ci (if Nat.beq p 0 then 0 else 1) k fsqk effk a [] = false := rfl
        rw [hnil]; rfl
      · have hnil : checkContactsKilledS7A cInfos ci (if Nat.beq p 0 then 0 else 1) k fsqk effk a [] = false := rfl
        rw [hnil]
        cases checkPruneKnownS7 effk (fsqk + (getCInfo cInfos (a - 2)).boost) (addFaceToVCount k (getCInfo cInfos (a - 2)).cnt)
          ((getCInfo cInfos (a - 2)).hRest + (if (!(Nat.beq 0 0 && Nat.beq a (prevCi + 1))) = true then 1 else 0) +
            if (!(Nat.beq p 0 && Nat.beq ci (a + 1))) = true then 1 else 0) <;> simp
    | cons b bs =>
      rw [List.cons_append]
      conv => lhs; unfold checkContactsKilledS7A
      conv => rhs; arg 1; unfold checkContactsKilledS7A
      dsimp only; rw [ih a, hsf]
      cases (getCInfo cInfos (a - 2)).ok
      · rfl
      · cases checkPruneKnownS7 effk (fsqk + (getCInfo cInfos (a - 2)).boost) (addFaceToVCount k (getCInfo cInfos (a - 2)).cnt)
          ((getCInfo cInfos (a - 2)).hRest + (if (!(Nat.beq 0 0 && Nat.beq a (prevCi + 1))) = true then 1 else 0) +
            if (!(Nat.beq b.2 0 && Nat.beq b.1 (a + 1))) = true then 1 else 0) <;> simp [Bool.or_assoc]

theorem placed_add_q (q r5 r6 : Nat) :
    Nat.add (Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)) 2058 =
    Nat.add (Nat.add (Nat.mul 2058 (q + 1)) (Nat.mul 4819 r5)) (Nat.mul 7120 r6) := by
  rw [nat_add_eq, nat_add_eq, nat_add_eq, nat_add_eq, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq]; omega

theorem placed_add_r5 (q r5 r6 : Nat) :
    Nat.add (Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)) 4819 =
    Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 (r5 + 1))) (Nat.mul 7120 r6) := by
  rw [nat_add_eq, nat_add_eq, nat_add_eq, nat_add_eq, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq]; omega

theorem placed_add_r6 (q r5 r6 : Nat) :
    Nat.add (Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)) 7120 =
    Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 (r6 + 1)) := by
  rw [nat_add_eq, nat_add_eq, nat_add_eq, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq]; omega

private theorem checkPruneKnownPfsqS7K_match (effk fsqB nh t q r5 r6 k : Nat) :
    let pl := Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)
    Bool.rec (Bool.rec (Bool.rec
      (checkPruneKnownPfsqS7K effk fsqB t q r5 (Nat.add r6 1) nh (Nat.add pl 7120))
      (checkPruneKnownPfsqS7K effk fsqB t q (Nat.add r5 1) r6 nh (Nat.add pl 4819)) (Nat.beq k 5))
      (checkPruneKnownPfsqS7K effk fsqB t (Nat.add q 1) r5 r6 nh (Nat.add pl 2058)) (Nat.beq k 4))
      (checkPruneKnownPfsqS7K effk fsqB (Nat.add t 1) q r5 r6 nh pl) (Nat.beq k 3) =
      checkPruneKnownS7 effk fsqB (addFaceToVCount k ⟨t, q, r5, r6⟩) nh := by
  intro pl
  match k with
  | 0 | 1 | 2 => dsimp only [addFaceToVCount, pl]; rw [placed_add_r6, ← checkPruneKnownPfsqS7K_eq]; rfl
  | 3 => dsimp only [addFaceToVCount, pl]; rw [← checkPruneKnownPfsqS7K_eq]; rfl
  | 4 => dsimp only [addFaceToVCount, pl]; rw [placed_add_q, ← checkPruneKnownPfsqS7K_eq]; rfl
  | 5 => dsimp only [addFaceToVCount, pl]; rw [placed_add_r5, ← checkPruneKnownPfsqS7K_eq]; rfl
  | k' + 6 =>
    have h3 : Nat.beq (k' + 6) 3 = false := by cases k' <;> rfl
    have h4 : Nat.beq (k' + 6) 4 = false := by cases k' <;> rfl
    have h5 : Nat.beq (k' + 6) 5 = false := by cases k' <;> rfl
    dsimp only [addFaceToVCount, pl]
    rw [h3, h4, h5, placed_add_r6, ← checkPruneKnownPfsqS7K_eq]; rfl

theorem checkContactsKilledS7A_pClose_congr (cInfos : List CVertInfo) (m p1 p2 k fsqk effk : Nat)
    (hp : Nat.beq p1 0 = Nat.beq p2 0) : ∀ prevCi cs,
    checkContactsKilledS7A cInfos m p1 k fsqk effk prevCi cs = checkContactsKilledS7A cInfos m p2 k fsqk effk prevCi cs
  | _, [] => rfl
  | prevCi, (ci, p) :: rest => by
    unfold checkContactsKilledS7A
    cases rest with
    | nil =>
      simp only [hp]
      cases (getCInfo cInfos (ci - 2)).ok <;>
        (try rfl) <;> cases checkPruneKnownS7 effk (fsqk + (getCInfo cInfos (ci - 2)).boost) (addFaceToVCount k (getCInfo cInfos (ci - 2)).cnt) _ <;> rfl
    | cons nxt tl =>
      cases nxt with
      | mk nextCi nextP =>
        simp only [checkContactsKilledS7A_pClose_congr cInfos m p1 p2 k fsqk effk hp ci ((nextCi, nextP) :: tl)]

theorem checkContactsKilledRevS7A_eq (ctx : SplitCtxS7A) (C : List Nat) (fsqk effk k : Nat)
    (contactsRev : List (Nat × Nat)) (nextCi : Nat) (nextPZero : Bool)
    (hinv : StateInv ctx.P ctx.nf ctx.fsq ctx.vc ctx.adj ctx.fmask)
    (hc : ∀ i, cGet4S7A ctx.cBits i = natGet C i) (hm : ctx.m = C.length)
    (hvcl : ctx.vclOk = true → ctx.vcl < 16)
    (hmem : ∀ cp ∈ contactsRev, 2 ≤ cp.1 ∧ cp.1 < ctx.m) :
    checkContactsKilledRevS7A ctx fsqk effk k contactsRev nextCi nextPZero =
      checkContactsKilledS7A (buildCInfoList ctx.P.nv ctx.vc ctx.hRestGmp ctx.vclExc (scanFinalsGmpAdj ctx.vcl ctx.P.finals).2.2 ctx.vclOk (dropFast 2 C))
        nextCi (if nextPZero then 0 else 1) k fsqk effk 1 (revAccK contactsRev []) := by
  induction contactsRev generalizing nextCi nextPZero with
  | nil => rfl
  | cons cp rest ih =>
    rcases cp with ⟨ci, p⟩; have hci := hmem (ci, p) (by simp)
    have hstep : checkContactsKilledRevS7A ctx fsqk effk k ((ci, p) :: rest) nextCi nextPZero =
        (let v := cGet4S7A ctx.cBits ci; let pZero := Nat.beq p 0
         Bool.rec (let prevCi := List.rec 1 (fun nxt _ _ => nxt.1) rest
           let lc := Bool.rec false (Nat.beq ci (Nat.add prevCi 1)) pZero; let rc := Bool.rec false (Nat.beq nextCi (Nat.add ci 1)) nextPZero
           let h0 := permBitsGetS7AK ctx.hRestGmp v
           let newH := Bool.rec (Nat.add (Bool.rec (Nat.add h0 1) h0 lc) 1) (Bool.rec (Nat.add h0 1) h0 lc) rc
           let fsqB := Nat.add fsqk (Bool.rec 0 (Bool.rec 0 ctx.vclExc (fmaskDisjointS7A ctx.fmask ctx.vcl v)) ctx.vclOk)
           let x := Nat.land (Nat.shiftRight ctx.vc (Nat.shiftLeft v 4)) 65535
           let t := Nat.land x 15; let q := Nat.land (Nat.shiftRight x 4) 15; let r5 := Nat.land (Nat.shiftRight x 8) 15; let r6 := Nat.shiftRight x 12
           let pl := Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)
           let killed := Bool.rec (Bool.rec (Bool.rec
             (checkPruneKnownPfsqS7K effk fsqB t q r5 (Nat.add r6 1) newH (Nat.add pl 7120))
             (checkPruneKnownPfsqS7K effk fsqB t q (Nat.add r5 1) r6 newH (Nat.add pl 4819)) (Nat.beq k 5))
             (checkPruneKnownPfsqS7K effk fsqB t (Nat.add q 1) r5 r6 newH (Nat.add pl 2058)) (Nat.beq k 4))
             (checkPruneKnownPfsqS7K effk fsqB (Nat.add t 1) q r5 r6 newH pl) (Nat.beq k 3)
           Bool.rec (checkContactsKilledRevS7A ctx fsqk effk k rest ci pZero) true killed)
          (checkContactsKilledRevS7A ctx fsqk effk k rest ci pZero) (Nat.ble ctx.P.nv v)) := rfl
    rw [hstep]; dsimp only
    simp only [shiftLeft_4_eq_mul16]
    rw [revAccK_cons_s7a, checkContactsKilledS7A_append, ih ci (Nat.beq p 0) (fun x hx => hmem x (by simp [hx])), hc ci]
    have hinfo := getCInfo_buildCInfoList_s7a ctx.P.nv ctx.vc ctx.hRestGmp ctx.vclExc (scanFinalsGmpAdj ctx.vcl ctx.P.finals).2.2 ctx.vclOk
      (dropFast 2 C) (ci - 2) (by rw [dropFast_len_s7a]; omega)
    rw [natGet_dropFast_s7a, show 2 + (ci - 2) = ci by omega] at hinfo
    have hprev : List.rec 1 (fun nxt _ _ => nxt.1) rest = (specInfo (revAccK rest []) 1 0).1 := by
      cases rest with | nil => rfl | cons nxt tl => rw [revAccK_cons_s7a, specInfo_append_fst]; rfl
    unfold checkContactsKilledS7A; dsimp only; rw [hinfo]; dsimp only
    have hnil : checkContactsKilledS7A (buildCInfoList ctx.P.nv ctx.vc ctx.hRestGmp ctx.vclExc (scanFinalsGmpAdj ctx.vcl ctx.P.finals).2.2 ctx.vclOk (dropFast 2 C))
        nextCi (if nextPZero then 0 else 1) k fsqk effk ci [] = false := rfl
    cases hble : Nat.ble ctx.P.nv (natGet C ci)
    · have hlt : Nat.blt (natGet C ci) ctx.P.nv = true := Nat.blt_eq.mpr (Nat.lt_of_not_le fun hl => by rw [Nat.ble_eq.mpr hl] at hble; cases hble)
      have hv16 : natGet C ci < 16 := Nat.lt_trans (Nat.blt_eq.mp hlt) hinv.1
      rw [← hprev, permBitsGetS7AK_eq]; simp only [hlt]
      have hb_eq : Bool.rec 0 (Bool.rec 0 ctx.vclExc (fmaskDisjointS7A ctx.fmask ctx.vcl (natGet C ci))) ctx.vclOk =
          if (ctx.vclOk && adjBitZero (scanFinalsGmpAdj ctx.vcl ctx.P.finals).2.2 (natGet C ci)) = true then ctx.vclExc else 0 := by
        cases hvok : ctx.vclOk; rfl; rw [(adjBitZero_scanFinalsGmpAdj hinv (hvcl hvok) hv16).2.2]; cases fmaskDisjointS7A ctx.fmask ctx.vcl (natGet C ci) <;> rfl
      have hvc := getVCGmp_bit_eq ctx.vc (natGet C ci); dsimp only at hvc; rw [hb_eq]
      have hnh : ∀ h0 : Nat, Bool.rec (Nat.add (Bool.rec (Nat.add h0 1) h0 (Bool.rec false (Nat.beq ci (Nat.add (List.rec 1 (fun nxt _ _ => nxt.1) rest) 1)) (Nat.beq p 0))) 1)
          (Bool.rec (Nat.add h0 1) h0 (Bool.rec false (Nat.beq ci (Nat.add (List.rec 1 (fun nxt _ _ => nxt.1) rest) 1)) (Nat.beq p 0)))
          (Bool.rec false (Nat.beq nextCi (Nat.add ci 1)) nextPZero) =
          h0 + (if !(Nat.beq p 0 && Nat.beq ci (List.rec 1 (fun nxt _ _ => nxt.1) rest + 1)) = true then 1 else 0) +
               (if !(Nat.beq (if nextPZero then 0 else 1) 0 && Nat.beq nextCi (ci + 1)) = true then 1 else 0) := fun h0 => by
        cases Nat.beq p 0 <;> cases Nat.beq ci (List.rec 1 (fun nxt _ _ => nxt.1) rest + 1) <;> cases nextPZero <;> cases Nat.beq nextCi (ci + 1) <;> rfl
      have hbool_or : ∀ a b : Bool, Bool.rec a true b = (a || if b = true then true else false) := fun a b => by cases a <;> cases b <;> rfl
      let x := Nat.land (Nat.shiftRight ctx.vc (Nat.mul 16 (natGet C ci))) 65535
      rw [← hvc, checkPruneKnownPfsqS7K_match _ _ _ (Nat.land x 15) (Nat.land (Nat.shiftRight x 4) 15) (Nat.land (Nat.shiftRight x 8) 15) (Nat.shiftRight x 12) k, hnh, hnil]
      exact hbool_or _ _
    · have hlt : Nat.blt (natGet C ci) ctx.P.nv = false := by cases hb : Nat.blt (natGet C ci) ctx.P.nv; rfl; exfalso; have := Nat.blt_eq.mp hb; have := Nat.ble_eq.mp hble; omega
      simp only [hlt, Bool.false_eq_true, ↓reduceIte, hnil, Bool.or_false]

noncomputable def kMask4Bits (a0c a0o a1c a1o : Bool) : Nat :=
  Bool.rec (Bool.rec (Nat.lor (Nat.lor (Bool.rec 0 3 a0c) (Bool.rec 0 12 a0o))
    (Nat.lor (Bool.rec 0 10 a1c) (Bool.rec 0 5 a1o))) 15 (Bool.rec false a1o a1c)) 15 (Bool.rec false a0o a0c)

theorem kMask4Bits_lt16 (a0c a0o a1c a1o : Bool) : kMask4Bits a0c a0o a1c a1o < 16 := by
  cases a0c <;> cases a0o <;> cases a1c <;> cases a1o <;> decide

theorem kMask4Bits_eq15 (a0c a0o a1c a1o : Bool) :
    Nat.beq (kMask4Bits a0c a0o a1c a1o) 15 = ((a0c && a0o) || (a1c && a1o)) := by
  cases a0c <;> cases a0o <;> cases a1c <;> cases a1o <;> rfl

theorem kMask4Bits_bit (a0c a0o a1c a1o c0Cl c1Op : Bool) :
    Nat.beq (Nat.land (Nat.shiftRight (kMask4Bits a0c a0o a1c a1o) (Nat.add (Bool.rec 2 0 c0Cl) (Bool.rec 1 0 c1Op))) 1) 1 =
      ((Bool.rec a0c a0o (!c0Cl)) || (Bool.rec a1c a1o c1Op)) := by
  cases a0c <;> cases a0o <;> cases a1c <;> cases a1o <;> cases c0Cl <;> cases c1Op <;> rfl

private theorem nibbleBit_add16 (a b j : Nat) (_ha : a < 16) (hj : j < 4) :
    Nat.land (Nat.shiftRight (a + 16 * b) j) 1 = Nat.land (Nat.shiftRight a j) 1 := by
  rw [land_1_eq_mod2, land_1_eq_mod2, shiftRight_eq_div_shift, shiftRight_eq_div_shift, nat_shiftLeft_eq, Nat.one_mul]
  have hp : 16 = 2 ^ (4 - j) * 2 ^ j := by rw [← Nat.pow_add, show 4 - j + j = 4 by omega]
  have h2 : 2 ∣ 2 ^ (4 - j) := by
    have h1 : 4 - j = 1 + (3 - j) := by omega
    rw [h1, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_right 2 _
  rcases h2 with ⟨q, hq⟩
  rw [hp, Nat.mul_right_comm]
  change ((a + 2 ^ (4 - j) * b * 2 ^ j) / 2 ^ j) % 2 = (a / 2 ^ j) % 2
  rw [Nat.add_mul_div_right a _ (Nat.pow_pos (by decide)), hq, Nat.mul_assoc]
  change (a / 2 ^ j + 2 * (q * b)) % 2 = (a / 2 ^ j) % 2
  rw [Nat.add_mul_mod_self_left]

private theorem testBit_kMask4 (m3 m4 m5 m6 : Nat) (hm3 : m3 < 16) (hm4 : m4 < 16) (hm5 : m5 < 16) (hm6 : m6 < 16)
    (k j : Nat) (hk3 : 3 ≤ k) (hk6 : k ≤ 6) (hj : j < 4) :
    Nat.land (Nat.shiftRight (Nat.add m3 (Nat.add (Nat.shiftLeft m4 4) (Nat.add (Nat.shiftLeft m5 8) (Nat.shiftLeft m6 12)))) (Nat.add (Nat.mul 4 (Nat.sub k 3)) j)) 1 =
      match k with
      | 3 => Nat.land (Nat.shiftRight m3 j) 1
      | 4 => Nat.land (Nat.shiftRight m4 j) 1
      | 5 => Nat.land (Nat.shiftRight m5 j) 1
      | 6 => Nat.land (Nat.shiftRight m6 j) 1
      | _ => Nat.land (Nat.shiftRight m3 j) 1 := by
  have hkm : Nat.add m3 (Nat.add (Nat.shiftLeft m4 4) (Nat.add (Nat.shiftLeft m5 8) (Nat.shiftLeft m6 12))) =
      m3 + 16 * (m4 + 16 * (m5 + 16 * m6)) := by
    rw [nat_shiftLeft_eq, nat_shiftLeft_eq, nat_shiftLeft_eq]; change m3 + (m4 * 16 + (m5 * 256 + m6 * 4096)) = _; omega
  have hshr4 : ∀ x s, Nat.shiftRight (Nat.shiftRight x 4) s = Nat.shiftRight x (4 + s) := fun x s => by
    rw [shiftRight_eq_div_shift, shiftRight_eq_div_shift, shiftRight_eq_div_shift, nat_shiftLeft_eq, nat_shiftLeft_eq, nat_shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.one_mul]
    change (x / 2 ^ 4) / 2 ^ s = x / 2 ^ (4 + s); rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hdiv16 : ∀ a b, a < 16 → Nat.shiftRight (a + 16 * b) 4 = b := fun a b ha => by
    rw [shiftRight_eq_div_shift, nat_shiftLeft_eq, Nat.one_mul]; change (a + 16 * b) / 16 = b
    rw [Nat.mul_comm 16 b, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [hkm]
  match k with
  | 3 => rw [show Nat.add (Nat.mul 4 (Nat.sub 3 3)) j = j by change 4 * (3 - 3) + j = j; omega]; exact nibbleBit_add16 m3 _ j hm3 hj
  | 4 => rw [show Nat.add (Nat.mul 4 (Nat.sub 4 3)) j = 4 + j by change 4 * (4 - 3) + j = 4 + j; omega, ← hshr4, hdiv16 m3 _ hm3]; exact nibbleBit_add16 m4 _ j hm4 hj
  | 5 => rw [show Nat.add (Nat.mul 4 (Nat.sub 5 3)) j = 4 + (4 + j) by change 4 * (5 - 3) + j = 4 + (4 + j); omega, ← hshr4, hdiv16 m3 _ hm3, ← hshr4, hdiv16 m4 _ hm4]; exact nibbleBit_add16 m5 _ j hm5 hj
  | 6 => rw [show Nat.add (Nat.mul 4 (Nat.sub 6 3)) j = 4 + (4 + (4 + j)) by change 4 * (6 - 3) + j = 4 + (4 + (4 + j)); omega, ← hshr4, hdiv16 m3 _ hm3, ← hshr4, hdiv16 m4 _ hm4, ← hshr4, hdiv16 m5 _ hm5]; exact nibbleBit_add16 m6 0 j hm6 hj
  | 0 | 1 | 2 | _ + 7 => omega

theorem testBit_kMask4_3 (m3 m4 m5 m6 : Nat) (hm3 : m3 < 16) (hm4 : m4 < 16) (hm5 : m5 < 16) (hm6 : m6 < 16) (j : Nat) (hj : j < 4) :
    Nat.land (Nat.shiftRight (Nat.add m3 (Nat.add (Nat.shiftLeft m4 4) (Nat.add (Nat.shiftLeft m5 8) (Nat.shiftLeft m6 12)))) (Nat.add (Nat.mul 4 (Nat.sub 3 3)) j)) 1 = Nat.land (Nat.shiftRight m3 j) 1 :=
  testBit_kMask4 m3 m4 m5 m6 hm3 hm4 hm5 hm6 3 j (by decide) (by decide) hj

theorem testBit_kMask4_4 (m3 m4 m5 m6 : Nat) (hm3 : m3 < 16) (hm4 : m4 < 16) (hm5 : m5 < 16) (hm6 : m6 < 16) (j : Nat) (hj : j < 4) :
    Nat.land (Nat.shiftRight (Nat.add m3 (Nat.add (Nat.shiftLeft m4 4) (Nat.add (Nat.shiftLeft m5 8) (Nat.shiftLeft m6 12)))) (Nat.add (Nat.mul 4 (Nat.sub 4 3)) j)) 1 = Nat.land (Nat.shiftRight m4 j) 1 :=
  testBit_kMask4 m3 m4 m5 m6 hm3 hm4 hm5 hm6 4 j (by decide) (by decide) hj

theorem testBit_kMask4_5 (m3 m4 m5 m6 : Nat) (hm3 : m3 < 16) (hm4 : m4 < 16) (hm5 : m5 < 16) (hm6 : m6 < 16) (j : Nat) (hj : j < 4) :
    Nat.land (Nat.shiftRight (Nat.add m3 (Nat.add (Nat.shiftLeft m4 4) (Nat.add (Nat.shiftLeft m5 8) (Nat.shiftLeft m6 12)))) (Nat.add (Nat.mul 4 (Nat.sub 5 3)) j)) 1 = Nat.land (Nat.shiftRight m5 j) 1 :=
  testBit_kMask4 m3 m4 m5 m6 hm3 hm4 hm5 hm6 5 j (by decide) (by decide) hj

theorem testBit_kMask4_6 (m3 m4 m5 m6 : Nat) (hm3 : m3 < 16) (hm4 : m4 < 16) (hm5 : m5 < 16) (hm6 : m6 < 16) (j : Nat) (hj : j < 4) :
    Nat.land (Nat.shiftRight (Nat.add m3 (Nat.add (Nat.shiftLeft m4 4) (Nat.add (Nat.shiftLeft m5 8) (Nat.shiftLeft m6 12)))) (Nat.add (Nat.mul 4 (Nat.sub 6 3)) j)) 1 = Nat.land (Nat.shiftRight m6 j) 1 :=
  testBit_kMask4 m3 m4 m5 m6 hm3 hm4 hm5 hm6 6 j (by decide) (by decide) hj

theorem outKillFastS7A_eq (maxFace fsqk vc hRestGmp veff veff2 : Nat)
    (vclOk veffOk pairOk : Bool) (vclExc : Nat) (hpair : pairOk = true → veffOk = true) :
    outKillFastS7A maxFace fsqk vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc =
      outKillS7A maxFace fsqk vclOk vclExc
        veffOk (if veffOk then getVCGmp vc veff else ⟨0, 0, 0, 0⟩) (if veffOk then permBitsGet hRestGmp veff else 0)
        (if veffOk then placedFaceSq (getVCGmp vc veff) else 0)
        pairOk (if pairOk then getVCGmp vc (veff2 - 1) else ⟨0, 0, 0, 0⟩) (if pairOk then permBitsGet hRestGmp (veff2 - 1) else 0)
        (if pairOk then placedFaceSq (getVCGmp vc (veff2 - 1)) else 0) 3 := by
  unfold outKillFastS7A outKillS7A squanderTarget; dsimp only
  have hfsq : fsqk + squanderFaceFast 3 = fsqk := by
    have h0 : squanderFaceFast 3 = 0 := by unfold squanderFaceFast; rfl
    rw [h0, Nat.add_zero]
  have hvc1 := getVCGmp_bit_eq vc veff; have hvc2 := getVCGmp_bit_eq vc (veff2 - 1)
  have hpl1 := placedFaceSq_bit_eq vc veff; have hpl2 := placedFaceSq_bit_eq vc (veff2 - 1)
  dsimp only at hvc1 hvc2 hpl1 hpl2
  rw [hfsq, effSplitMaxFaceS7K_eq, minVertexWeightS7K_eq, minVertexWeightS7K_eq, permBitsGetS7AK_eq, permBitsGetS7AK_eq,
    shiftLeft_4_eq_mul16, shiftLeft_4_eq_mul16, show veff2.sub 1 = veff2 - 1 from rfl, hvc1, hvc2, hpl1, hpl2]
  have hfalse : veffOk = false → pairOk = false := fun hv => by cases h : pairOk; rfl; exfalso; rw [hpair h] at hv; cases hv
  cases hvcl : vclOk <;> cases hble_v : Nat.ble 15410 (fsqk + vclExc)
  · cases hve : veffOk; simp [hfalse hve]; simp only [Bool.false_and, Bool.false_or, ↓reduceIte]; cases Nat.ble (15410 + placedFaceSq (getVCGmp vc veff)) (fsqk + minVertexWeightS7 (effSplitMaxFaceS7 maxFace fsqk) (getVCGmp vc veff) (permBitsGet hRestGmp veff)); (cases pairOk <;> rfl); simp
  · cases hve : veffOk; simp [hfalse hve]; simp only [Bool.false_and, Bool.false_or, ↓reduceIte]; cases Nat.ble (15410 + placedFaceSq (getVCGmp vc veff)) (fsqk + minVertexWeightS7 (effSplitMaxFaceS7 maxFace fsqk) (getVCGmp vc veff) (permBitsGet hRestGmp veff)); (cases pairOk <;> rfl); simp
  · cases hve : veffOk; simp [hfalse hve]; simp only [Bool.true_and, Bool.false_or, ↓reduceIte]; cases Nat.ble (15410 + placedFaceSq (getVCGmp vc veff)) (fsqk + minVertexWeightS7 (effSplitMaxFaceS7 maxFace fsqk) (getVCGmp vc veff) (permBitsGet hRestGmp veff)); (cases pairOk <;> rfl); simp
  · rfl

theorem StateInvList_mono_nv {nv1 nv2 : Nat} {fs : List (List Nat)} {nf fsq vc adj fmask : Nat}
    (h : StateInvList nv1 fs nf fsq vc adj fmask) (hnv : nv2 < 16) : StateInvList nv2 fs nf fsq vc adj fmask :=
  ⟨hnv, h.2⟩

private theorem ite3_cons_eq {α : Type} (c1 c2 c3 : Bool) (x : α) (a b : List α) (h : a = b) :
    (if c1 = true then a else if c2 = true then a else if c3 = true then a else x :: a) =
    (if c1 = true then b else if c2 = true then b else if c3 = true then b else x :: b) := by
  subst h; rfl

theorem ite3_cons_append {α : Type} (c1 c2 c3 : Bool) (x : α) (a st b : List α) (h : a ++ st = b) :
    (if c1 = true then a else if c2 = true then a else if c3 = true then a else x :: a) ++ st =
    (if c1 = true then b else if c2 = true then b else if c3 = true then b else x :: b) := by
  cases c1 <;> cases c2 <;> cases c3 <;> simp [h]

theorem pushSpecsPrePrunedS7A_append (maxFace : Nat) (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 fsqP : Nat) (cInfos : List CVertInfo)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
     k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o : Bool)
    (sps1 sps2 : List PeelSpec) (st : List StaticDagFrame) :
    pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos
      k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o (sps1 ++ sps2) st =
    pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos
      k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps1
      (pushSpecsPrePrunedS7A maxFace P C m holesRest c0 c1 fsqP cInfos
        k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o sps2 st) := by
  induction sps1 with
  | nil => rfl
  | cons sp _ ih =>
    rw [List.cons_append, pushSpecsPrePrunedS7A.eq_2, pushSpecsPrePrunedS7A.eq_2]
    exact ite3_cons_eq _ _ _ _ _ _ ih

theorem closeLoopGmp_acc (adj : Nat) (C : List Nat) (m lastCi count p : Nat) (acc : List PeelSpec) :
    closeLoopGmp adj C m lastCi count p acc = closeLoopGmp adj C m lastCi count p [] ++ acc := by
  induction count generalizing p with
  | zero => rfl
  | succ _ ih =>
    unfold closeLoopGmp; dsimp only; rw [ih (p + 1)]
    split; rfl; rfl

theorem contPLoopGmp_acc (adj : Nat) (C : List Nat) (lastCi nextCi curLen curFresh : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) (count p : Nat) (acc : List PeelSpec) :
    contPLoopGmp adj C lastCi nextCi curLen curFresh rec count p acc =
      contPLoopGmp adj C lastCi nextCi curLen curFresh rec count p [] ++ acc := by
  induction count generalizing p with
  | zero => rfl
  | succ _ ih =>
    unfold contPLoopGmp; dsimp only; rw [ih (p + 1)]
    split; rfl
    have hp : ∀ c xs a b, prependContact c xs (a ++ b) = prependContact c xs a ++ b := fun c xs a b => by
      induction xs with | nil => rfl | cons sp _ ihs => exact congrArg (_ :: ·) ihs
    exact hp _ _ _ _

theorem contCiLoopGmp_acc (adj : Nat) (C : List Nat) (lastCi curLen curFresh maxP2 : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) (count nextCi : Nat) (acc : List PeelSpec) :
    contCiLoopGmp adj C lastCi curLen curFresh maxP2 rec count nextCi acc =
      contCiLoopGmp adj C lastCi curLen curFresh maxP2 rec count nextCi [] ++ acc := by
  induction count generalizing nextCi with
  | zero => rfl
  | succ c ih =>
    unfold contCiLoopGmp; dsimp only; rw [ih (nextCi + 1), contPLoopGmp_acc]
    conv => rhs; arg 1; rw [contPLoopGmp_acc]
    rw [List.append_assoc]

theorem revAccK_mem (xs acc : List (Nat × Nat)) (x : Nat × Nat) : x ∈ revAccK xs acc ↔ x ∈ xs ∨ x ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [revAccK]
  | cons h t ih =>
    change x ∈ revAccK t (h :: acc) ↔ _; rw [ih]; simp only [List.mem_cons]; constructor
    · rintro (hm | rfl | hm); exact Or.inl (Or.inr hm); exact Or.inl (Or.inl rfl); exact Or.inr hm
    · rintro ((rfl | hm) | hm); exact Or.inr (Or.inl rfl); exact Or.inl hm; exact Or.inr (Or.inr hm)

/-! ## §6 S2 Split/Peel Helper Equivalences & `h ≥ 1` Monotonicity -/

theorem applyPeelSpecExtFastS7A_eq (P : PeelState) (Cext : List Nat) (cBits m : Nat)
    (holesRest : List (List Nat)) (c0 c1 : Nat) (contactsRev : List (Nat × Nat)) (pClose : Nat) :
    applyPeelSpecExtFastS7A P Cext cBits m holesRest c0 c1 contactsRev pClose =
      applyPeelSpecExtS7A P Cext cBits m holesRest c0 c1 (revAccK contactsRev []) pClose := by
  have hfr0 : ∀ v, freshRangeK 0 v = [] := fun _ => rfl
  have hafeq : ∀ {α : Type} (xs ys : List α), appendFast xs ys = xs ++ ys := fun xs ys => by
    induction xs with | nil => rfl | cons x xr ih => change x :: appendFast xr ys = x :: (xr ++ ys); exact congrArg (x :: ·) ih
  rcases contactsRev with _ | ⟨⟨ci, p1⟩, _ | ⟨cp2, rest2⟩⟩
  · unfold applyPeelSpecExtFastS7A applyPeelSpecExtS7A; dsimp only [revAccK, applyContactsExtS7A]
    simp only [appendS7AK_eq, hafeq]
    cases hp : Nat.beq pClose 0
    · cases Nat.beq m 2 <;> simp [List.cons_append]
    · have := Nat.eq_of_beq_eq_true hp; subst this; cases Nat.beq m 2 <;> simp [List.append_nil]
  · unfold applyPeelSpecExtFastS7A applyPeelSpecExtS7A; dsimp only [revAccK, applyContactsExtS7A]
    simp only [appendS7AK_eq, hafeq]
    cases hp1 : Nat.beq p1 0 <;> cases hp : Nat.beq pClose 0
    · cases Nat.beq ci 2 <;> cases Nat.beq m (Nat.add ci 1) <;> simp [List.append_assoc, List.cons_append, List.nil_append]
    · have := Nat.eq_of_beq_eq_true hp; subst this
      cases Nat.beq ci 2 <;> cases Nat.beq m (Nat.add ci 1) <;> simp [hfr0, List.cons_append, List.nil_append]
    · have := Nat.eq_of_beq_eq_true hp1; subst this
      cases Nat.beq ci 2 <;> cases Nat.beq m (Nat.add ci 1) <;> simp [List.cons_append, List.nil_append]
    · have := Nat.eq_of_beq_eq_true hp1; subst this; have := Nat.eq_of_beq_eq_true hp; subst this
      cases Nat.beq ci 2 <;> cases Nat.beq m (Nat.add ci 1) <;> simp [hfr0, List.cons_append, List.nil_append]
  · rfl

theorem extractHoleScanS7A_eq (hs : List (List Nat)) (idx : Nat) :
    extractHoleScanS7A hs idx =
      if Nat.blt idx (listLenAux hs 0) then
        let h0 := Option.rec [] (fun h => h) (listGetOpt hs idx)
        let hr := eraseIdxFast hs idx
        some (h0, hr, scanHolesGmp hr 0)
      else none := by
  have hlen_eq : ∀ (l : List (List Nat)), listLenAux l 0 = l.length := fun l => by
    rw [← listLenS7AK_eq]; have : ∀ (xs : List (List Nat)) a, listLenS7AK xs a = a + xs.length := fun xs => by
      induction xs with | nil => intro a; simp [listLenS7AK] | cons _ _ ih => intro a; change listLenS7AK _ (a.add 1) = _; rw [ih]; simp [List.length_cons]; omega
    exact (this l 0).trans (Nat.zero_add _)
  have hsc1 : ∀ (y : List Nat) (z : Nat), scanHole1Gmp y z = z + scanHole1Gmp y 0 := fun y => by
    induction y with
    | nil => intro z; simp [scanHole1Gmp]
    | cons v vr ihv => intro z; unfold scanHole1Gmp; rw [ihv (z + pow4v v), ihv (0 + pow4v v)]; omega
  have hsc_add : ∀ (xs : List (List Nat)) (acc : Nat), scanHolesGmp xs acc = acc + scanHolesGmp xs 0 := fun xs => by
    induction xs with
    | nil => intro acc; simp [scanHolesGmp]
    | cons x xr ihr =>
      intro acc
      rcases x with _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, tl⟩⟩⟩⟩⟩⟩⟩
      · exact ihr acc
      · change scanHolesGmp xr (scanHole1Gmp [u1] acc) = acc + scanHolesGmp xr (scanHole1Gmp [u1] 0)
        rw [ihr, ihr (scanHole1Gmp [u1] 0), hsc1 [u1] acc]; omega
      · change scanHolesGmp xr (scanHole1Gmp [u1, u2] acc) = acc + scanHolesGmp xr (scanHole1Gmp [u1, u2] 0)
        rw [ihr, ihr (scanHole1Gmp [u1, u2] 0), hsc1 [u1, u2] acc]; omega
      · change scanHolesGmp xr (acc + pow4v u1 + pow4v u2 + pow4v u3) = acc + scanHolesGmp xr (0 + pow4v u1 + pow4v u2 + pow4v u3)
        rw [ihr, ihr (0 + pow4v u1 + pow4v u2 + pow4v u3)]; omega
      · change scanHolesGmp xr (acc + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4) = acc + scanHolesGmp xr (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4)
        rw [ihr, ihr (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4)]; omega
      · change scanHolesGmp xr (acc + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5) = acc + scanHolesGmp xr (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5)
        rw [ihr, ihr (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5)]; omega
      · change scanHolesGmp xr (acc + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 + pow4v u6) = acc + scanHolesGmp xr (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 + pow4v u6)
        rw [ihr, ihr (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 + pow4v u6)]; omega
      · change scanHolesGmp xr (scanHole1Gmp (u1 :: u2 :: u3 :: u4 :: u5 :: u6 :: u7 :: tl) acc) = acc + scanHolesGmp xr (scanHole1Gmp (u1 :: u2 :: u3 :: u4 :: u5 :: u6 :: u7 :: tl) 0)
        rw [ihr, ihr (scanHole1Gmp _ 0), hsc1 _ acc]; omega
  have hsc : ∀ (a : List Nat) (l : List (List Nat)),
      scanHolesGmpS7AK [a] (scanHolesGmp l 0) = scanHolesGmp (a :: l) 0 := fun a l => by
    rw [scanHolesGmpS7AK_eq]
    rcases a with _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, tl⟩⟩⟩⟩⟩⟩⟩
    · rfl
    · change scanHole1Gmp [u1] (scanHolesGmp l 0) = scanHolesGmp l (scanHole1Gmp [u1] 0)
      rw [hsc_add l (scanHole1Gmp [u1] 0), hsc1 [u1] (scanHolesGmp l 0)]; omega
    · change scanHole1Gmp [u1, u2] (scanHolesGmp l 0) = scanHolesGmp l (scanHole1Gmp [u1, u2] 0)
      rw [hsc_add l (scanHole1Gmp [u1, u2] 0), hsc1 [u1, u2] (scanHolesGmp l 0)]; omega
    · change scanHolesGmp l 0 + pow4v u1 + pow4v u2 + pow4v u3 = scanHolesGmp l (0 + pow4v u1 + pow4v u2 + pow4v u3)
      rw [hsc_add l (0 + pow4v u1 + pow4v u2 + pow4v u3)]; omega
    · change scanHolesGmp l 0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 = scanHolesGmp l (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4)
      rw [hsc_add l (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4)]; omega
    · change scanHolesGmp l 0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 = scanHolesGmp l (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5)
      rw [hsc_add l (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5)]; omega
    · change scanHolesGmp l 0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 + pow4v u6 = scanHolesGmp l (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 + pow4v u6)
      rw [hsc_add l (0 + pow4v u1 + pow4v u2 + pow4v u3 + pow4v u4 + pow4v u5 + pow4v u6)]; omega
    · change scanHole1Gmp (u1 :: u2 :: u3 :: u4 :: u5 :: u6 :: u7 :: tl) (scanHolesGmp l 0) = scanHolesGmp l (scanHole1Gmp (u1 :: u2 :: u3 :: u4 :: u5 :: u6 :: u7 :: tl) 0)
      rw [hsc_add l (scanHole1Gmp _ 0), hsc1 _ (scanHolesGmp l 0)]; omega
  induction hs generalizing idx with
  | nil =>
    change none = if Nat.blt idx 0 = true then _ else none
    have hb : Nat.blt idx 0 = false := by cases idx <;> rfl
    rw [hb]; rfl
  | cons h rest ih =>
    unfold extractHoleScanS7A; dsimp only
    cases idx with
    | zero =>
      simp only [show Nat.beq 0 0 = true from rfl, scanHolesGmpS7AK_eq]
      have hblt : Nat.blt 0 (listLenAux (h :: rest) 0) = true := by
        rw [hlen_eq]; exact Nat.blt_eq.mpr (by simp)
      rw [hblt]; rfl
    | succ k =>
      simp only [show Nat.beq (k + 1) 0 = false from rfl, show (k + 1).sub 1 = k from rfl]
      have hlen : Nat.blt (k + 1) (listLenAux (h :: rest) 0) = Nat.blt k (listLenAux rest 0) := by
        rw [hlen_eq, hlen_eq]; simp only [List.length_cons]
        cases h1 : Nat.blt (k + 1) (rest.length + 1) <;> cases h2 : Nat.blt k rest.length
        · rfl
        · exfalso; have h2' := Nat.blt_eq.mp h2; rw [Nat.blt_eq.mpr (Nat.succ_lt_succ h2')] at h1; cases h1
        · exfalso; have h1' := Nat.blt_eq.mp h1; rw [Nat.blt_eq.mpr (Nat.lt_of_succ_lt_succ h1')] at h2; cases h2
        · rfl
      rw [hlen]
      change Option.rec (motive := fun _ => Option (List Nat × List (List Nat) × Nat)) none (fun r => some (r.1, h :: r.2.1, scanHolesGmpS7AK [h] r.2.2)) (extractHoleScanS7A rest k) = _
      rw [ih k]
      cases hb : Nat.blt k (listLenAux rest 0)
      · rfl
      · change some (Option.rec (motive := fun _ => List Nat) [] (fun x => x) (listGetOpt rest k), h :: eraseIdxFast rest k,
            scanHolesGmpS7AK [h] (scanHolesGmp (eraseIdxFast rest k) 0)) =
            some (Option.rec (motive := fun _ => List Nat) [] (fun x => x) (listGetOpt rest k), h :: eraseIdxFast rest k,
            scanHolesGmp (h :: eraseIdxFast rest k) 0)
        rw [hsc h (eraseIdxFast rest k)]

theorem bitMemS7A_eq (mask v : Nat) : bitMemS7A mask v = mask.testBit v := by
  unfold bitMemS7A
  rw [shiftRight_eq_div_shift, land_1_eq_mod2, nat_shiftLeft_eq, Nat.one_mul, Nat.testBit_eq_decide_div_mod_eq]
  cases h : (mask / 2 ^ v) % 2 with
  | zero => change Nat.beq ((mask.div (2 ^ v)).mod 2) 1 = _; rw [show (mask.div (2 ^ v)).mod 2 = 0 from h]; rfl
  | succ k =>
    have hlt : (mask / 2 ^ v) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk; change Nat.beq ((mask.div (2 ^ v)).mod 2) 1 = _; rw [show (mask.div (2 ^ v)).mod 2 = 1 from h]; rfl

theorem packC4MaskLenS7A_eq (vs : List Nat) (sh acc cm len : Nat) :
    packC4MaskLenS7A vs sh acc cm len =
      match packC4CheckedS7A vs sh acc with
      | some cBits => some (cBits, vs.foldl (fun m v => Nat.lor m (Nat.shiftLeft 1 v)) cm, len + vs.length)
      | none => none := by
  induction vs generalizing sh acc cm len with
  | nil => simp [packC4MaskLenS7A, packC4CheckedS7A]
  | cons v rest ih =>
    have hs1 : packC4MaskLenS7A (v :: rest) sh acc cm len =
        Bool.rec (packC4MaskLenS7A rest (Nat.add sh 4) (Nat.add acc (Nat.shiftLeft v sh)) (Nat.lor cm (Nat.shiftLeft 1 v)) (Nat.add len 1)) none (Nat.ble 16 v) := rfl
    have hs2 : packC4CheckedS7A (v :: rest) sh acc =
        Bool.rec (packC4CheckedS7A rest (Nat.add sh 4) (Nat.add acc (Nat.shiftLeft v sh))) none (Nat.ble 16 v) := rfl
    rw [hs1, hs2]
    cases hb : Nat.ble 16 v
    · dsimp only; rw [ih]; simp only [List.foldl_cons, List.length_cons]
      cases packC4CheckedS7A rest (Nat.add sh 4) (Nat.add acc (Nat.shiftLeft v sh))
      · rfl
      · dsimp only; congr 1; congr 1; rw [nat_add_eq, Nat.add_assoc, Nat.add_comm 1 rest.length]
    · rfl

theorem foldl_lor_bit_iff (vs : List Nat) (cm v : Nat) :
    (vs.foldl (fun m x => Nat.lor m (Nat.shiftLeft 1 x)) cm).testBit v =
      (cm.testBit v || natContains v vs) := by
  induction vs generalizing cm with
  | nil => simp [natContains]
  | cons x rest ih =>
    have hnc : natContains v (x :: rest) = (Nat.beq v x || natContains v rest) := by
      change (if Nat.beq v x = true then true else natContains v rest) = (Nat.beq v x || natContains v rest)
      cases Nat.beq v x <;> rfl
    rw [List.foldl_cons, ih, testBit_lor_nat, nat_shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, hnc]
    cases hbx : Nat.beq v x with
    | true =>
      have hvx : x = v := (Nat.eq_of_beq_eq_true hbx).symm
      rw [hvx]; simp
    | false =>
      have hne : x ≠ v := fun h => by subst h; simp at hbx
      simp [hne]

theorem outKillHoistedS7A_eq (maxFace fsqk vc hRestGmp veff veff2 : Nat)
    (vclOk veffOk pairOk : Bool) (vclExc : Nat) :
    let veffEx := Bool.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat) (0, 0, 0, 0, 0, 0)
      (let xe := Nat.land (Nat.shiftRight vc (Nat.shiftLeft veff 4)) 65535
       (Nat.land xe 15, Nat.land (Nat.shiftRight xe 4) 15, Nat.land (Nat.shiftRight xe 8) 15,
        Nat.shiftRight xe 12, permBitsGetS7AK hRestGmp veff,
        Nat.add (Nat.add (Nat.mul 2058 (Nat.land (Nat.shiftRight xe 4) 15))
          (Nat.mul 4819 (Nat.land (Nat.shiftRight xe 8) 15))) (Nat.mul 7120 (Nat.shiftRight xe 12)))) veffOk
    let u2 := Nat.sub veff2 1
    let pairEx := Bool.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat) (0, 0, 0, 0, 0, 0)
      (let x2 := Nat.land (Nat.shiftRight vc (Nat.shiftLeft u2 4)) 65535
       (Nat.land x2 15, Nat.land (Nat.shiftRight x2 4) 15, Nat.land (Nat.shiftRight x2 8) 15,
        Nat.shiftRight x2 12, permBitsGetS7AK hRestGmp u2,
        Nat.add (Nat.add (Nat.mul 2058 (Nat.land (Nat.shiftRight x2 4) 15))
          (Nat.mul 4819 (Nat.land (Nat.shiftRight x2 8) 15))) (Nat.mul 7120 (Nat.shiftRight x2 12)))) pairOk
    outKillHoistedS7A maxFace fsqk vclOk vclExc veffOk
      veffEx.1 veffEx.2.1 veffEx.2.2.1 veffEx.2.2.2.1 veffEx.2.2.2.2.1 veffEx.2.2.2.2.2
      pairOk pairEx.1 pairEx.2.1 pairEx.2.2.1 pairEx.2.2.2.1 pairEx.2.2.2.2.1 pairEx.2.2.2.2.2 =
    outKillFastS7A maxFace fsqk vc hRestGmp veff veff2 vclOk veffOk pairOk vclExc := by
  dsimp only; unfold outKillHoistedS7A outKillFastS7A
  cases vclOk <;> cases veffOk <;> cases pairOk <;> rfl

theorem minVertexWeightS7_mono_h (effk : Nat) (c : VCountP) (h : Nat) (hh : 1 ≤ h) :
    minVertexWeightS7 effk c h ≤ minVertexWeightS7 effk c (h + 1) := by
  have hble_m : ∀ {a b : Nat}, Nat.ble a b = false → Nat.ble (a + 1) b = false := fun h => by
    cases hb : Nat.ble _ _
    · rfl
    · exfalso; have h1 := Nat.ble_eq.mp hb
      have h2 : ¬(_ ≤ _) := fun hl => by rw [Nat.ble_eq.mpr hl] at h; cases h
      exact h2 (Nat.le_of_succ_le h1)
  have hstep3 : ∀ (d x y z k1 : Nat), x ≤ y → y ≤ z → z ≤ 15410 →
      (if Nat.ble d k1 = true then x else if Nat.beq d (k1 + 1) = true then y else if Nat.beq d (k1 + 2) = true then z else 15410) ≤
      (if Nat.ble (d + 1) k1 = true then x else if Nat.beq (d + 1) (k1 + 1) = true then y else if Nat.beq (d + 1) (k1 + 2) = true then z else 15410) := by
    intro d x y z k1 hxy hyz hz
    split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
      first | exact Nat.le_refl _ | exact hxy | exact hyz | exact hz | exact Nat.le_trans hxy hyz |
        (exfalso; simp only [Nat.ble_eq, Nat.beq_eq] at *; omega)
  have hstep2 : ∀ (d x y k1 : Nat), x ≤ y → y ≤ 15410 →
      (if Nat.ble d k1 = true then x else if Nat.beq d (k1 + 1) = true then y else 15410) ≤
      (if Nat.ble (d + 1) k1 = true then x else if Nat.beq (d + 1) (k1 + 1) = true then y else 15410) := by
    intro d x y k1 hxy hy
    split <;> split <;> (try split) <;> (try split) <;>
      first | exact Nat.le_refl _ | exact hxy | exact hy | exact Nat.le_trans hxy hy |
        (exfalso; simp only [Nat.ble_eq, Nat.beq_eq] at *; omega)
  have hstep1_ble : ∀ (d x k1 : Nat), x ≤ 15410 →
      (if Nat.ble d k1 = true then x else 15410) ≤ (if Nat.ble (d + 1) k1 = true then x else 15410) := by
    intro d x k1 hx
    split <;> split <;> first | exact Nat.le_refl _ | exact hx | (exfalso; simp only [Nat.ble_eq] at *; omega)
  have hge5_eq5 : ∀ (d x : Nat) (f : Bool), 5 ≤ d → x ≤ 15410 →
      (if (Nat.beq d 5 && f) = true then x else 15410) ≤
      (if (Nat.beq (d + 1) 5 && f) = true then x else 15410) := by
    intro d x f hd hx
    have hne : Nat.beq (d + 1) 5 = false := by
      cases hb : Nat.beq (d + 1) 5; rfl; have := Nat.eq_of_beq_eq_true hb; omega
    simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; split <;> omega
  have htq_mono : ∀ qq d, minVWeightTQFast qq d ≤ minVWeightTQFast qq (d + 1) := by
    intro qq d; unfold minVWeightTQFast
    match qq with
    | 0 =>
      change (if Nat.ble d 5 = true then 395 else if Nat.beq d 6 = true then 6854 else 14493) ≤
        (if Nat.ble (d + 1) 5 = true then 395 else if Nat.beq (d + 1) 6 = true then 6854 else 14493)
      split <;> split <;> (try split) <;> (try split) <;>
        first | exact Nat.le_refl _ | decide | (exfalso; simp only [Nat.ble_eq, Nat.beq_eq] at *; omega)
    | 1 => exact hstep3 d 3106 3655 11354 4 (by decide) (by decide) (by decide)
    | 2 => exact hstep2 d 4116 8165 4 (by decide) (by decide)
    | 3 => exact hstep2 d 6176 12846 4 (by decide) (by decide)
    | _ + 4 => exact Nat.le_refl _
  have htq_le : ∀ qq d, minVWeightTQFast qq d ≤ 15410 := by
    intro qq d; unfold minVWeightTQFast
    match qq with | 0 | 1 | 2 | 3 | _ + 4 => repeat (first | exact Nat.le_refl _ | decide | split)
  have hopen_le : ∀ e tt qq rr5 rr6 d, minVWeightS7Open e tt qq rr5 rr6 d ≤ 15410 := by
    intro e tt qq rr5 rr6 d; unfold minVWeightS7Open
    repeat (first | exact htq_le _ _ | exact Nat.le_refl _ | decide | omega | split)
  have hopen_mono : ∀ e tt qq rr5 rr6 d, qq + rr5 + rr6 + 1 ≤ d →
      minVWeightS7Open e tt qq rr5 rr6 d ≤ minVWeightS7Open e tt qq rr5 rr6 (d + 1) := by
    intro e tt qq rr5 rr6 d hlb
    have ho00 : ∀ q dd, minVWeightS7Open e tt q 0 0 dd =
        if (Nat.beq q 4 && Nat.beq tt 0 && Nat.beq dd 5 && Nat.ble 5 e) = true then 13051 else minVWeightTQFast q dd := fun _ _ => rfl
    have ho10_0 : ∀ dd, minVWeightS7Open e tt 0 1 0 dd = if Nat.ble dd 4 then 4819 else if Nat.beq dd 5 then 5915 else 12160 := fun _ => rfl
    have ho10_1 : ∀ dd, minVWeightS7Open e tt 1 1 0 dd = if Nat.ble dd 4 then 6877 else if Nat.beq dd 5 then 8963 else 15410 := fun _ => rfl
    have ho10_2 : ∀ dd, minVWeightS7Open e tt 2 1 0 dd = if Nat.ble dd 4 then 8935 else if Nat.beq dd 5 then (if Nat.beq tt 0 && Nat.ble 4 e then 13051 else 13466) else 15410 := fun _ => rfl
    have ho10_3 : ∀ dd, minVWeightS7Open e tt 3 1 0 dd = if Nat.beq dd 5 && Nat.ble 4 e then 13051 else 15410 := fun _ => rfl
    have ho10_ge : ∀ q dd, minVWeightS7Open e tt (q + 4) 1 0 dd = 15410 := fun _ _ => rfl
    have ho01_0 : ∀ dd, minVWeightS7Open e tt 0 0 1 dd = if Nat.ble dd 4 then 7120 else if Nat.beq dd 5 then 7655 else 13415 := fun _ => rfl
    have ho01_1 : ∀ dd, minVWeightS7Open e tt 1 0 1 dd = if Nat.ble dd 4 then 9178 else if Nat.beq dd 5 then 10284 else 15410 := fun _ => rfl
    have ho01_2 : ∀ dd, minVWeightS7Open e tt 2 0 1 dd = if Nat.ble dd 4 then 11236 else if Nat.beq dd 5 then 14787 else 15410 := fun _ => rfl
    have ho01_3 : ∀ dd, minVWeightS7Open e tt 3 0 1 dd = if Nat.beq dd 5 && Nat.ble 4 e then 15352 else 15410 := fun _ => rfl
    have ho01_ge : ∀ q dd, minVWeightS7Open e tt (q + 4) 0 1 dd = 15410 := fun _ _ => rfl
    have ho20_0 : ∀ dd, minVWeightS7Open e tt 0 2 0 dd = if Nat.ble dd 3 then 9638 else if Nat.beq dd 4 then 9916 else if Nat.beq dd 5 then 11819 else 15410 := fun _ => rfl
    have ho20_1 : ∀ dd, minVWeightS7Open e tt 1 2 0 dd = if Nat.ble dd 4 then 11696 else if Nat.beq dd 5 then (if Nat.ble 4 e then 13754 else 14392) else 15410 := fun _ => rfl
    have ho20_2 : ∀ dd, minVWeightS7Open e tt 2 2 0 dd = if Nat.beq dd 5 then 13754 else 15410 := fun _ => rfl
    have ho20_ge : ∀ q dd, minVWeightS7Open e tt (q + 3) 2 0 dd = 15410 := fun _ _ => rfl
    have ho11_0 : ∀ dd, minVWeightS7Open e tt 0 1 1 dd = if Nat.ble dd 4 then 11939 else if Nat.beq dd 5 then 12714 else 15410 := fun _ => rfl
    have ho11_1 : ∀ dd, minVWeightS7Open e tt 1 1 1 dd = if Nat.ble dd 4 then 13997 else 15410 := fun _ => rfl
    have ho11_ge : ∀ q dd, minVWeightS7Open e tt (q + 2) 1 1 dd = 15410 := fun _ _ => rfl
    have ho02 : ∀ q dd, minVWeightS7Open e tt q 0 2 dd = if Nat.beq q 0 && Nat.ble dd 5 then 14240 else 15410 := fun _ _ => rfl
    have ho30 : ∀ q dd, minVWeightS7Open e tt q 3 0 dd = if Nat.beq q 0 && Nat.ble dd 4 then 14457 else 15410 := fun _ _ => rfl
    cases rr5 with
    | zero => cases rr6 with
      | zero =>
        rw [ho00 qq d, ho00 qq (d + 1)]
        by_cases hq4 : Nat.beq qq 4 = true
        · have hq : qq = 4 := Nat.eq_of_beq_eq_true hq4; subst hq
          have hne : Nat.beq (d + 1) 5 = false := by cases hb : Nat.beq (d + 1) 5; rfl; have := Nat.eq_of_beq_eq_true hb; omega
          simp only [hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have hgt : minVWeightTQFast 4 (d + 1) = 15410 := rfl
          rw [hgt]; split; decide; exact htq_le 4 d
        · simp only [hq4, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact htq_mono qq d
      | succ rr6 => cases rr6 with
        | zero => cases qq with
          | zero =>
            rw [ho01_0 d, ho01_0 (d + 1)]
            split <;> split <;> (try split) <;> (try split) <;>
              first | exact Nat.le_refl _ | decide | (exfalso; simp only [Nat.ble_eq, Nat.beq_eq] at *; omega)
          | succ qq => cases qq with
            | zero => rw [ho01_1 d, ho01_1 (d + 1)]; exact hstep2 d 9178 10284 4 (by decide) (by decide)
            | succ qq => cases qq with
              | zero => rw [ho01_2 d, ho01_2 (d + 1)]; exact hstep2 d 11236 14787 4 (by decide) (by decide)
              | succ qq => cases qq with
                | zero => rw [ho01_3 d, ho01_3 (d + 1)]; exact hge5_eq5 d 15352 (Nat.ble 4 e) (by omega) (by decide)
                | succ qq => rw [ho01_ge qq d, ho01_ge qq (d + 1)]; exact Nat.le_refl _
        | succ rr6 => cases rr6 with
          | zero =>
            rw [ho02 qq d, ho02 qq (d + 1)]
            cases Nat.beq qq 0
            · simp
            · simp only [Bool.true_and]; exact hstep1_ble d 14240 5 (by decide)
          | succ _ => exact Nat.le_refl _
    | succ rr5 => cases rr5 with
      | zero => cases rr6 with
        | zero => cases qq with
          | zero =>
            rw [ho10_0 d, ho10_0 (d + 1)]
            split <;> split <;> (try split) <;> (try split) <;>
              first | exact Nat.le_refl _ | decide | (exfalso; simp only [Nat.ble_eq, Nat.beq_eq] at *; omega)
          | succ qq => cases qq with
            | zero => rw [ho10_1 d, ho10_1 (d + 1)]; exact hstep2 d 6877 8963 4 (by decide) (by decide)
            | succ qq => cases qq with
              | zero => rw [ho10_2 d, ho10_2 (d + 1)]; exact hstep2 d 8935 (if (Nat.beq tt 0 && Nat.ble 4 e) = true then 13051 else 13466) 4 (by split <;> decide) (by split <;> decide)
              | succ qq => cases qq with
                | zero => rw [ho10_3 d, ho10_3 (d + 1)]; exact hge5_eq5 d 13051 (Nat.ble 4 e) (by omega) (by decide)
                | succ qq => rw [ho10_ge qq d, ho10_ge qq (d + 1)]; exact Nat.le_refl _
        | succ rr6 => cases rr6 with
          | zero => cases qq with
            | zero => rw [ho11_0 d, ho11_0 (d + 1)]; exact hstep2 d 11939 12714 4 (by decide) (by decide)
            | succ qq => cases qq with
              | zero => rw [ho11_1 d, ho11_1 (d + 1)]; exact hstep1_ble d 13997 4 (by decide)
              | succ qq => rw [ho11_ge qq d, ho11_ge qq (d + 1)]; exact Nat.le_refl _
          | succ _ => exact Nat.le_refl _
      | succ rr5 => cases rr5 with
        | zero => cases rr6 with
          | zero => cases qq with
            | zero => rw [ho20_0 d, ho20_0 (d + 1)]; exact hstep3 d 9638 9916 11819 3 (by decide) (by decide) (by decide)
            | succ qq => cases qq with
              | zero => rw [ho20_1 d, ho20_1 (d + 1)]; exact hstep2 d 11696 (if Nat.ble 4 e = true then 13754 else 14392) 4 (by split <;> decide) (by split <;> decide)
              | succ qq => cases qq with
                | zero =>
                  have hne : Nat.beq (d + 1) 5 = false := by cases hb : Nat.beq (d + 1) 5; rfl; have := Nat.eq_of_beq_eq_true hb; omega
                  rw [ho20_2 d, ho20_2 (d + 1), hne]; split <;> decide
                | succ qq => rw [ho20_ge qq d, ho20_ge qq (d + 1)]; exact Nat.le_refl _
          | succ _ => exact Nat.le_refl _
        | succ rr5 => cases rr5 with
          | zero => cases rr6 with
            | zero =>
              rw [ho30 qq d, ho30 qq (d + 1)]
              cases Nat.beq qq 0
              · simp
              · simp only [Bool.true_and]; exact hstep1_ble d 14457 4 (by decide)
            | succ _ => exact Nat.le_refl _
          | succ _ => exact Nat.le_refl _
  unfold minVertexWeightS7; dsimp only
  have hh0 : Nat.beq h 0 = false := by cases h; omega; rfl
  have hh1 : Nat.beq (h + 1) 0 = false := rfl
  simp only [hh0, hh1, Bool.false_eq_true, ↓reduceIte]
  have hd_eq : c.t + c.q + c.r5 + c.r6 + (h + 1) = (c.t + c.q + c.r5 + c.r6 + h) + 1 := by omega
  have hlb : c.q + c.r5 + c.r6 + 1 ≤ c.t + c.q + c.r5 + c.r6 + h := by omega
  rw [hd_eq]
  generalize c.t + c.q + c.r5 + c.r6 + h = d at hlb ⊢
  by_cases h7 : Nat.blt 7 d = true
  · have h7' : Nat.blt 7 (d + 1) = true := Nat.blt_eq.mpr (by have := Nat.blt_eq.mp h7; omega)
    simp only [h7, h7', ↓reduceIte]; exact Nat.le_refl _
  · simp only [h7, Bool.false_eq_true, ↓reduceIte]
    by_cases h7' : Nat.blt 7 (d + 1) = true
    · simp only [h7', ↓reduceIte]; by_cases hr : (Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 d) = true
      · simp [hr, squanderTarget]
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]; exact hopen_le _ _ _ _ _ _
    · simp only [h7', Bool.false_eq_true, ↓reduceIte]
      by_cases hr : (Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 d) = true
      · obtain ⟨hr0, h6⟩ := Bool.and_eq_true_iff.mp hr
        have hr' : (Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 (d + 1)) = true :=
          Bool.and_eq_true_iff.mpr ⟨hr0, Nat.blt_eq.mpr (by have := Nat.blt_eq.mp h6; omega)⟩
        simp only [hr, hr', ↓reduceIte]; exact Nat.le_refl _
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        by_cases hr' : (Nat.blt 0 (c.r5 + c.r6) && Nat.blt 6 (d + 1)) = true
        · simp only [hr', ↓reduceIte]; exact hopen_le _ _ _ _ _ _
        · simp only [hr', Bool.false_eq_true, ↓reduceIte]; exact hopen_mono _ _ _ _ _ _ hlb

theorem evalKMaskRowFastS7A_eq (effk fsqk_0 fsqk_1 : Nat) (c0Ok c1Ok : Bool)
    (t0 q0 r50 r60 h0 p0 t1 q1 r51 r61 h1 p1 : Nat) :
    evalKMaskRowFastS7A effk fsqk_0 fsqk_1 c0Ok c1Ok t0 q0 r50 r60 h0 p0 t1 q1 r51 r61 h1 p1 =
      evalKMaskRowS7A effk fsqk_0 fsqk_1 c0Ok c1Ok t0 q0 r50 r60 h0 p0 t1 q1 r51 r61 h1 p1 := by
  have hmono : ∀ fsq tt qq rr5 rr6 hh pp,
      Nat.ble 1 hh = true →
      checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 hh pp = true →
      checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 (Nat.add hh 1) pp = true := by
    intro fsq tt qq rr5 rr6 hh pp h1 hc
    unfold checkPruneKnownPfsqS7K at hc ⊢
    rw [minVertexWeightS7K_eq] at hc ⊢
    have hle := Nat.ble_eq.mp hc
    have hm := minVertexWeightS7_mono_h effk ⟨tt, qq, rr5, rr6⟩ hh (Nat.ble_eq.mp h1)
    exact Nat.ble_eq.mpr (by simp only [nat_add_eq] at hle ⊢; omega)
  unfold evalKMaskRowFastS7A evalKMaskRowS7A; dsimp only
  have ha : ∀ (ok : Bool) (fsq tt qq rr5 rr6 hh pp : Nat),
      Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool)
        (checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 (Nat.add hh 1) pp)
        (Bool.rec (motive := fun _ => Bool)
          (checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 (Nat.add hh 1) pp) true
          (Bool.rec (motive := fun _ => Bool) false (checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 hh pp) ok))
        (Nat.ble 1 hh)) ok =
      Bool.rec (motive := fun _ => Bool) false (checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 (Nat.add hh 1) pp) ok := by
    intro ok fsq tt qq rr5 rr6 hh pp
    cases ok; rfl
    cases h1 : Nat.ble 1 hh; rfl
    cases hc : checkPruneKnownPfsqS7K effk fsq tt qq rr5 rr6 hh pp; rfl
    exact (hmono fsq tt qq rr5 rr6 hh pp h1 hc).symm
  rw [ha c0Ok fsqk_0 t0 q0 r50 r60 h0 p0, ha c1Ok fsqk_1 t1 q1 r51 r61 h1 p1]

end Kepler.Graphs.StaticCert
