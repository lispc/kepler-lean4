/-
  Fast Kernel-Equivalent `azim_tau + y,e,r` Euler Disk Farkas Checker (v3.1 — Closed-Only Fast Path)
  (`Kepler.Graphs.StaticCert.CheckerS7AzimFast`).

  Pure-`Init` drop-in replacement for `CheckerS7Azim.pruneAzimTauS7A` inside
  `CheckerS7AKernel`:
  1. Dedicated zero-hole fast path (`List.casesOn P.holes`):
     - Single-pass `azScanFinalsC` packing `fTbl` (64 bits/face: `k`, pre-shifted `off*64`,
       and wrap-around 4-bit vertex ring `v_{k-1}, v_0, ..., v_{k-1}, v_0` eliminating all
       `azGetOpt`/`azGetNat`/`listLenAux`/`Nat.mod` inside the stream loop!),
       `vcPack` (32 bits/vertex: `(t, q, r5, r6)` in 8-bit lanes), `fsq`, `nf`, and `nd`.
     - Unrolled `k ∈ {3..6}` `azPackMasksC` with bitmask `seen` dedup, skipping `triM`/`tqM`
       and `azBuildOff` unless the rare `kind ∈ {5, 6}` actually appears (falls back directly
       to `azAccumFinalsV`).
     - Division-free `azEIdx64`, flat-argument `azRunStreamClosed` (zero `AzClosedCtx` projections!),
       combined `tP`/`tN` constant multipliers, frequency-ordered `Bool.casesOn` dispatch
       (`9, 14, 12, 13, 15, 10, 11, 8, 7, 3, 1, 2, 0, ...`), and flat CPS `azFinishClosed`
       (zero `AzCS` allocations, `pos == neg` skip, `aP == 0` / `aN == 0` fast exits,
       and 8-column 512-bit `pB == nB` block skip!).
  2. Open-hole fallback (`pruneAzimTauS7AOpen`) preserving full equivalence on `P.holes ≠ []`.

  `SoundS7AzimFast.lean` proves `pruneAzimTauS7AFast_imp` (`pruneAzimTauS7AFast = true → pruneAzimTauS7A = true`).
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticCert.CheckerS7Azim

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Shared Closed-Form Multiplier & Open-Hole Fast Helpers -/

noncomputable def azRep64 : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add 1 (Nat.shiftLeft (azRep64 n) 64)

noncomputable def azCloseOneFast (lo hi : Nat) (hasHi : Bool) (dShift : Nat)
    (aP aN gp gn : Nat) (cont : Nat → Nat → Nat → Nat → Bool) : Bool :=
  let pos := Nat.land aP azMask64
  let neg := Nat.add (Nat.land aN azMask64) dShift
  let aP' := Nat.shiftRight aP 64
  let aN' := Nat.shiftRight aN 64
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (cont aP' aN' gp (Nat.add gn (Nat.mul (Nat.sub pos neg) hi)))
        hasHi)
      (cont aP' aN' (Nat.add gp (Nat.mul (Nat.sub neg pos) lo)) gn)
      (Nat.ble pos neg))
    (cont aP' aN' gp gn)
    (Nat.beq pos 0 && Nat.beq neg 0)

noncomputable def azCloseConstFast (n lo hi : Nat) (hasHi : Bool) (dShift : Nat) :
    Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool
  | aP, aN, gp, gn, cont =>
    match n with
    | 0 => cont aP aN gp gn
    | n' + 1 =>
      Bool.rec
        (azCloseOneFast lo hi hasHi dShift aP aN gp gn fun aP' aN' gp' gn' =>
          azCloseConstFast n' lo hi hasHi dShift aP' aN' gp' gn' cont)
        (cont 0 0 gp gn)
        (Nat.beq dShift 0 && Nat.beq aP 0 && Nat.beq aN 0)

noncomputable def azCloseTauFFast (dShift : Nat) :
    List (List Nat) → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool
  | [], aP, aN, gp, gn, cont => cont aP aN gp gn
  | f :: fs, aP, aN, gp, gn, cont =>
    azCloseOneFast (azFaceLoSC (listLenAux f 0)) azTgtSC true dShift aP aN gp gn fun aP' aN' gp' gn' =>
      azCloseTauFFast dShift fs aP' aN' gp' gn' cont

noncomputable def azCloseFaceDartsFast (isR : Bool) :
    List (List Nat) → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool
  | [], aP, aN, gp, gn, cont => cont aP aN gp gn
  | f :: fs, aP, aN, gp, gn, cont =>
    let k := listLenAux f 0
    let lo := Bool.rec 1150000 852000 (Nat.beq k 3)
    let hi := Bool.rec
      (Bool.rec 3141593 1893000 (Nat.beq k 3))
      (Bool.rec 3693000 2226000 (Nat.beq k 3))
      isR
    azCloseConstFast k lo hi true 0 aP aN gp gn fun aP' aN' gp' gn' =>
      azCloseFaceDartsFast isR fs aP' aN' gp' gn' cont

noncomputable def azFinishFast (P : PeelState) (m : AzMeta) (D aP aN tP tN gp gn : Nat) : Bool :=
  Bool.rec false
    (let dShift := Nat.mul D azSC
     azCloseTauFFast dShift P.finals aP aN gp gn fun aP aN gp gn =>
     azCloseConstFast m.nh 0 azTgtSC true dShift aP aN gp gn fun aP aN gp gn =>
     azCloseConstFast m.nh 0 0 false 0 aP aN gp gn fun aP aN gp gn =>
     azCloseConstFast m.nv 2000000 2520000 true 0 aP aN gp gn fun aP aN gp gn =>
     azCloseConstFast m.ne 2000000 2520000 true 0 aP aN gp gn fun aP aN gp gn =>
     azCloseFaceDartsFast false P.finals aP aN gp gn fun aP aN gp gn =>
     azCloseFaceDartsFast true P.finals aP aN gp gn fun aP aN gp gn =>
     azCloseConstFast m.nhv 852000 azTwoPiHi true 0 aP aN gp gn fun aP aN gp gn =>
     azCloseConstFast m.nhv 852000 7386000 true 0 aP aN gp gn fun aP aN gp gn =>
       Nat.beq aP 0 && Nat.beq aN 0 &&
       Nat.ble (Nat.add gn (Nat.mul (Nat.mul azTgtSC D) azSC)) gp)
    (Nat.ble (Nat.succ tP) azLim64 && Nat.ble (Nat.succ tN) azLim64)

/-! ## §2 Single-`Nat` Bit-Packed Vertex Masks & Counters (Open Path) -/

@[inline] noncomputable def azGetSlice (p v s mask : Nat) : Nat :=
  Nat.land (Nat.shiftRight p (Nat.mul v s)) mask

@[inline] noncomputable def azGetCnt (p v : Nat) : Nat :=
  Nat.land (Nat.shiftRight p (Nat.mul v 9)) 511

noncomputable def azPackDarts (col sM : Nat) :
    List Nat → Nat → Nat → (Nat → Nat → Bool) → Bool
  | [], dM, aC, cont => cont dM aC
  | u :: us, dM, aC, cont =>
    azPackDarts (Nat.add col 1) sM us
      (Nat.add dM (Nat.shiftLeft 1 (Nat.add (Nat.mul u sM) (Nat.shiftLeft col 6))))
      (Nat.add aC (Nat.shiftLeft 1 (Nat.mul u 9)))
      cont

noncomputable def azPackTauDedup (col sT sTF : Nat) (isTri isTQ : Bool) :
    List Nat → List Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat → Nat → Nat → Nat → Nat → Nat → Bool) → Bool
  | [], _, tM, tC, triM, triC, tqM, tqC, cont => cont tM tC triM triC tqM tqC
  | u :: us, seen, tM, tC, triM, triC, tqM, tqC, cont =>
    Bool.rec
      (let bT := Nat.shiftLeft 1 (Nat.add (Nat.mul u sT) (Nat.shiftLeft col 6))
       let bTF := Nat.shiftLeft 1 (Nat.add (Nat.mul u sTF) (Nat.shiftLeft col 6))
       let bC := Nat.shiftLeft 1 (Nat.mul u 9)
       let triM' := Bool.rec triM (Nat.add triM bTF) isTri
       let triC' := Bool.rec triC (Nat.add triC bC) isTri
       let tqM' := Bool.rec tqM (Nat.add tqM bTF) isTQ
       let tqC' := Bool.rec tqC (Nat.add tqC bC) isTQ
       azPackTauDedup col sT sTF isTri isTQ us (u :: seen)
         (Nat.add tM bT) (Nat.add tC bC) triM' triC' tqM' tqC' cont)
      (azPackTauDedup col sT sTF isTri isTQ us seen tM tC triM triC tqM tqC cont)
      (natContains u seen)

noncomputable def azPackHoleTauDedup (col sT : Nat) :
    List Nat → List Nat → Nat → Nat → (Nat → Nat → Bool) → Bool
  | [], _, tM, tC, cont => cont tM tC
  | u :: us, seen, tM, tC, cont =>
    Bool.rec
      (azPackHoleTauDedup col sT us (u :: seen)
        (Nat.add tM (Nat.shiftLeft 1 (Nat.add (Nat.mul u sT) (Nat.shiftLeft col 6))))
        (Nat.add tC (Nat.shiftLeft 1 (Nat.mul u 9)))
        cont)
      (azPackHoleTauDedup col sT us seen tM tC cont)
      (natContains u seen)

noncomputable def azPackFinals (sF sT sTF : Nat) :
    List (List Nat) → List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) → Bool
  | [], _, _, fM, aC, tM, tC, triM, triC, tqM, tqC, cont =>
    cont fM aC tM tC triM triC tqM tqC
  | _ :: _, [], _, fM, aC, tM, tC, triM, triC, tqM, tqC, cont =>
    cont fM aC tM tC triM triC tqM tqC
  | f :: fs, off :: offs, fi, fM, aC, tM, tC, triM, triC, tqM, tqC, cont =>
    let k := listLenAux f 0
    let isTri := Nat.beq k 3
    let isTQ := Nat.ble k 4
    azPackDarts off sF f fM aC fun fM aC =>
      azPackTauDedup fi sT sTF isTri isTQ f [] tM tC triM triC tqM tqC fun tM tC triM triC tqM tqC =>
        azPackFinals sF sT sTF fs offs (Nat.add fi 1) fM aC tM tC triM triC tqM tqC cont

noncomputable def azPackHoles (nf sH sT : Nat) :
    List (List Nat) → List Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat → Nat → Nat → Nat → Bool) → Bool
  | [], _, _, hM, aC, tM, tC, cont => cont hM aC tM tC
  | _ :: _, [], _, hM, aC, tM, tC, cont => cont hM aC tM tC
  | h :: hs, off :: offs, hi, hM, aC, tM, tC, cont =>
    azPackDarts off sH h hM aC fun hM aC =>
      azPackHoleTauDedup (Nat.add nf hi) sT h [] tM tC fun tM tC =>
        azPackHoles nf sH sT hs offs (Nat.add hi 1) hM aC tM tC cont

/-! ## §3 True Closed-Only Fast Kernel (`P.holes = []`, Flat Args + Zero-`AzCS` CPS Closers) -/

@[inline] noncomputable def azEIdx64 (u v : Nat) : Nat :=
  Bool.casesOn (Nat.ble u v)
    (Nat.add (Nat.shiftLeft (Nat.mul u (Nat.sub u 1)) 5) (Nat.shiftLeft v 6))
    (Nat.add (Nat.shiftLeft (Nat.mul v (Nat.sub v 1)) 5) (Nat.shiftLeft u 6))

noncomputable def azVCAdd (vcPack v shift : Nat) : Nat :=
  Nat.add vcPack (Nat.shiftLeft 1 (Nat.add (Nat.shiftLeft v 5) shift))

noncomputable def azGetVCC (vcPack v : Nat) : VCountP :=
  let b := Nat.shiftRight vcPack (Nat.shiftLeft v 5)
  ⟨Nat.land b 255,
   Nat.land (Nat.shiftRight b 8) 255,
   Nat.land (Nat.shiftRight b 16) 255,
   Nat.land (Nat.shiftRight b 24) 255⟩

@[inline] noncomputable def azVCAddIf (dup : Bool) (vcPack v shift : Nat) : Nat :=
  Bool.casesOn dup (azVCAdd vcPack v shift) vcPack

noncomputable def azScanFinalsC : List (List Nat) → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat × Nat
  | [], fi, nd, fsq, fTbl, vcPack => (fi, nd, fsq, fTbl, vcPack)
  | f :: fs, fi, nd, fsq, fTbl, vcPack =>
    let fi64 := Nat.shiftLeft fi 6
    let offSh := Nat.shiftLeft (Nat.shiftLeft nd 6) 3
    let fb := azScanFinalsC fs (Nat.add fi 1) nd fsq fTbl vcPack
    List.casesOn f fb fun a r1 =>
    List.casesOn r1 fb fun b r2 =>
    List.casesOn r2 fb fun c r3 =>
    List.casesOn r3
      (let ring := Nat.add c (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8)
         (Nat.add (Nat.shiftLeft c 12) (Nat.shiftLeft a 16))))
       let fe := Nat.add 3 (Nat.add offSh (Nat.shiftLeft ring 20))
       let vc1 := azVCAdd (azVCAdd (azVCAdd vcPack a 0) b 0) c 0
       azScanFinalsC fs (Nat.add fi 1) (Nat.add nd 3) fsq (Nat.add fTbl (Nat.shiftLeft fe fi64)) vc1)
    fun d r4 =>
    List.casesOn r4
      (let ring := Nat.add d (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8)
         (Nat.add (Nat.shiftLeft c 12) (Nat.add (Nat.shiftLeft d 16) (Nat.shiftLeft a 20)))))
       let fe := Nat.add 4 (Nat.add offSh (Nat.shiftLeft ring 20))
       let vc1 := azVCAddIf (Nat.beq d b) (azVCAddIf (Nat.beq c a) (azVCAdd (azVCAdd vcPack a 8) b 8) c 8) d 8
       azScanFinalsC fs (Nat.add fi 1) (Nat.add nd 4) (Nat.add fsq 2058) (Nat.add fTbl (Nat.shiftLeft fe fi64)) vc1)
    fun e r5 =>
    List.casesOn r5
      (let ring := Nat.add e (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8)
         (Nat.add (Nat.shiftLeft c 12) (Nat.add (Nat.shiftLeft d 16) (Nat.add (Nat.shiftLeft e 20) (Nat.shiftLeft a 24))))))
       let fe := Nat.add 5 (Nat.add offSh (Nat.shiftLeft ring 20))
       let vc1 := azVCAddIf (Nat.beq e b || Nat.beq e c)
         (azVCAddIf (Nat.beq d a || Nat.beq d b) (azVCAddIf (Nat.beq c a) (azVCAdd (azVCAdd vcPack a 16) b 16) c 16) d 16) e 16
       azScanFinalsC fs (Nat.add fi 1) (Nat.add nd 5) (Nat.add fsq 4819) (Nat.add fTbl (Nat.shiftLeft fe fi64)) vc1)
    fun g r6 =>
    List.casesOn r6
      (let ring := Nat.add g (Nat.add (Nat.shiftLeft a 4) (Nat.add (Nat.shiftLeft b 8)
         (Nat.add (Nat.shiftLeft c 12) (Nat.add (Nat.shiftLeft d 16) (Nat.add (Nat.shiftLeft e 20)
           (Nat.add (Nat.shiftLeft g 24) (Nat.shiftLeft a 28)))))))
       let fe := Nat.add 6 (Nat.add offSh (Nat.shiftLeft ring 20))
       let vc1 := azVCAddIf (Nat.beq g b || Nat.beq g c || Nat.beq g d)
         (azVCAddIf (Nat.beq e a || Nat.beq e b || Nat.beq e c)
           (azVCAddIf (Nat.beq d a || Nat.beq d b) (azVCAddIf (Nat.beq c a) (azVCAdd (azVCAdd vcPack a 24) b 24) c 24) d 24) e 24) g 24
       azScanFinalsC fs (Nat.add fi 1) (Nat.add nd 6) (Nat.add fsq 7120) (Nat.add fTbl (Nat.shiftLeft fe fi64)) vc1)
    fun _ _ => fb

@[inline] noncomputable def azAddDartC (sF : Nat) (u col64 fM aC : Nat) : Nat × Nat :=
  (Nat.add fM (Nat.shiftLeft 1 (Nat.add (Nat.mul u sF) col64)),
   Nat.add aC (Nat.shiftLeft 1 (Nat.mul u 9)))

@[inline] noncomputable def azAddTau1C (sT : Nat) (u fi64 seen tM tC : Nat) : Nat × Nat × Nat :=
  let bit := Nat.shiftLeft 1 u
  Bool.casesOn (Nat.beq (Nat.land seen bit) 0)
    (seen, tM, tC)
    (Nat.add seen bit,
     Nat.add tM (Nat.shiftLeft 1 (Nat.add (Nat.mul u sT) fi64)),
     Nat.add tC (Nat.shiftLeft 1 (Nat.mul u 9)))

noncomputable def azPackMasksC (sF sT : Nat) :
    List (List Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | [], _, _, fM, aC, tM, tC => (fM, aC, tM, tC)
  | f :: fs, fi64, off64, fM, aC, tM, tC =>
    let fb := azPackMasksC sF sT fs (Nat.add fi64 64) off64 fM aC tM tC
    List.casesOn f fb fun a r1 =>
    List.casesOn r1 fb fun b r2 =>
    List.casesOn r2 fb fun c r3 =>
    List.casesOn r3
      (let p1 := azAddDartC sF a off64 fM aC
       let p2 := azAddDartC sF b (Nat.add off64 64) p1.1 p1.2
       let p3 := azAddDartC sF c (Nat.add off64 128) p2.1 p2.2
       let t1 := Nat.add tM (Nat.shiftLeft 1 (Nat.add (Nat.mul a sT) fi64))
       let t2 := Nat.add t1 (Nat.shiftLeft 1 (Nat.add (Nat.mul b sT) fi64))
       let t3 := Nat.add t2 (Nat.shiftLeft 1 (Nat.add (Nat.mul c sT) fi64))
       let tc1 := Nat.add tC (Nat.shiftLeft 1 (Nat.mul a 9))
       let tc2 := Nat.add tc1 (Nat.shiftLeft 1 (Nat.mul b 9))
       let tc3 := Nat.add tc2 (Nat.shiftLeft 1 (Nat.mul c 9))
       azPackMasksC sF sT fs (Nat.add fi64 64) (Nat.add off64 192) p3.1 p3.2 t3 tc3)
    fun d r4 =>
    List.casesOn r4
      (let p1 := azAddDartC sF a off64 fM aC
       let p2 := azAddDartC sF b (Nat.add off64 64) p1.1 p1.2
       let p3 := azAddDartC sF c (Nat.add off64 128) p2.1 p2.2
       let p4 := azAddDartC sF d (Nat.add off64 192) p3.1 p3.2
       let s1 := azAddTau1C sT a fi64 0 tM tC
       let s2 := azAddTau1C sT b fi64 s1.1 s1.2.1 s1.2.2
       let s3 := azAddTau1C sT c fi64 s2.1 s2.2.1 s2.2.2
       let s4 := azAddTau1C sT d fi64 s3.1 s3.2.1 s3.2.2
       azPackMasksC sF sT fs (Nat.add fi64 64) (Nat.add off64 256) p4.1 p4.2 s4.2.1 s4.2.2)
    fun e r5 =>
    List.casesOn r5
      (let p1 := azAddDartC sF a off64 fM aC
       let p2 := azAddDartC sF b (Nat.add off64 64) p1.1 p1.2
       let p3 := azAddDartC sF c (Nat.add off64 128) p2.1 p2.2
       let p4 := azAddDartC sF d (Nat.add off64 192) p3.1 p3.2
       let p5 := azAddDartC sF e (Nat.add off64 256) p4.1 p4.2
       let s1 := azAddTau1C sT a fi64 0 tM tC
       let s2 := azAddTau1C sT b fi64 s1.1 s1.2.1 s1.2.2
       let s3 := azAddTau1C sT c fi64 s2.1 s2.2.1 s2.2.2
       let s4 := azAddTau1C sT d fi64 s3.1 s3.2.1 s3.2.2
       let s5 := azAddTau1C sT e fi64 s4.1 s4.2.1 s4.2.2
       azPackMasksC sF sT fs (Nat.add fi64 64) (Nat.add off64 320) p5.1 p5.2 s5.2.1 s5.2.2)
    fun g r6 =>
    List.casesOn r6
      (let p1 := azAddDartC sF a off64 fM aC
       let p2 := azAddDartC sF b (Nat.add off64 64) p1.1 p1.2
       let p3 := azAddDartC sF c (Nat.add off64 128) p2.1 p2.2
       let p4 := azAddDartC sF d (Nat.add off64 192) p3.1 p3.2
       let p5 := azAddDartC sF e (Nat.add off64 256) p4.1 p4.2
       let p6 := azAddDartC sF g (Nat.add off64 320) p5.1 p5.2
       let s1 := azAddTau1C sT a fi64 0 tM tC
       let s2 := azAddTau1C sT b fi64 s1.1 s1.2.1 s1.2.2
       let s3 := azAddTau1C sT c fi64 s2.1 s2.2.1 s2.2.2
       let s4 := azAddTau1C sT d fi64 s3.1 s3.2.1 s3.2.2
       let s5 := azAddTau1C sT e fi64 s4.1 s4.2.1 s4.2.2
       let s6 := azAddTau1C sT g fi64 s5.1 s5.2.1 s5.2.2
       azPackMasksC sF sT fs (Nat.add fi64 64) (Nat.add off64 384) p6.1 p6.2 s6.2.1 s6.2.2)
    fun _ _ => fb

def azMask512 : Nat := Nat.sub (Nat.shiftLeft 1 512) 1

noncomputable def azCloseConstC (lo hi n aP aN gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    k
    (fun _ ih aP aN gp gn =>
      Bool.casesOn (Nat.beq aP 0)
        (let pos := Nat.land aP azMask64
         let neg := Nat.land aN azMask64
         Bool.casesOn (Nat.beq pos neg)
           (Bool.casesOn (Nat.ble pos neg)
             (ih (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) gp (Nat.add gn (Nat.mul (Nat.sub pos neg) hi)))
             (ih (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) (Nat.add gp (Nat.mul (Nat.sub neg pos) lo)) gn))
           (ih (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) gp gn))
        (Bool.casesOn (Nat.beq aN 0)
          (let neg := Nat.land aN azMask64
           Bool.casesOn (Nat.beq neg 0)
             (ih 0 (Nat.shiftRight aN 64) (Nat.add gp (Nat.mul neg lo)) gn)
             (ih 0 (Nat.shiftRight aN 64) gp gn))
          (k 0 0 gp gn)))
    n aP aN gp gn

noncomputable def azCloseConstBlkC (lo hi n aP aN gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun aP aN gp gn => azCloseConstC lo hi (Nat.land n 7) aP aN gp gn k)
    (fun _ ih aP aN gp gn =>
      Bool.casesOn (Nat.beq aP 0)
        (Bool.casesOn (Nat.beq (Nat.land aP azMask512) (Nat.land aN azMask512))
          (azCloseConstC lo hi 8 aP aN gp gn ih)
          (ih (Nat.shiftRight aP 512) (Nat.shiftRight aN 512) gp gn))
        (Bool.casesOn (Nat.beq aN 0)
          (azCloseConstC lo hi 8 0 aN gp gn ih)
          (k 0 0 gp gn)))
    (Nat.shiftRight n 3) aP aN gp gn

noncomputable def azCloseTauFTblC (dSh nf fTbl aP aN gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ aP aN gp gn => k aP aN gp gn)
    (fun _ ih fTbl aP aN gp gn =>
      let pos := Nat.land aP azMask64
      let neg := Nat.add (Nat.land aN azMask64) dSh
      Bool.casesOn (Nat.beq pos neg)
        (Bool.casesOn (Nat.ble pos neg)
          (ih (Nat.shiftRight fTbl 64) (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) gp (Nat.add gn (Nat.mul (Nat.sub pos neg) azTgtSC)))
          (ih (Nat.shiftRight fTbl 64) (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) (Nat.add gp (Nat.mul (Nat.sub neg pos) (azFaceLoSC (Nat.land fTbl 7)))) gn))
        (ih (Nat.shiftRight fTbl 64) (Nat.shiftRight aP 64) (Nat.shiftRight aN 64) gp gn))
    nf fTbl aP aN gp gn

noncomputable def azCloseDartsTblC (isR : Bool) (nf fTbl aP aN gp gn : Nat)
    (k : Nat → Nat → Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ aP aN gp gn => k aP aN gp gn)
    (fun _ ih fTbl aP aN gp gn =>
      Bool.casesOn (Nat.beq aP 0)
        (let fk := Nat.land fTbl 7
         let is3 := Nat.beq fk 3
         let lo := Bool.casesOn is3 1150000 852000
         let hi := Bool.casesOn isR (Bool.casesOn is3 3141593 1893000) (Bool.casesOn is3 3693000 2226000)
         azCloseConstC lo hi fk aP aN gp gn (ih (Nat.shiftRight fTbl 64)))
        (Bool.casesOn (Nat.beq aN 0)
          (let fk := Nat.land fTbl 7
           let is3 := Nat.beq fk 3
           let lo := Bool.casesOn is3 1150000 852000
           let hi := Bool.casesOn isR (Bool.casesOn is3 3141593 1893000) (Bool.casesOn is3 3693000 2226000)
           azCloseConstC lo hi fk 0 aN gp gn (ih (Nat.shiftRight fTbl 64)))
          (k 0 0 gp gn)))
    nf fTbl aP aN gp gn

noncomputable def azFinishClosed (D dSh nf nv ne fTbl aP aN tP tN gp gn : Nat) : Bool :=
  Bool.casesOn (Nat.ble (Nat.succ tP) azLim64) false
    (Bool.casesOn (Nat.ble (Nat.succ tN) azLim64) false
      (azCloseTauFTblC dSh nf fTbl aP aN gp gn fun aP aN gp gn =>
       azCloseConstBlkC 2000000 2520000 (Nat.add nv ne) aP aN gp gn fun aP aN gp gn =>
       azCloseDartsTblC false nf fTbl aP aN gp gn fun aP aN gp gn =>
       azCloseDartsTblC true nf fTbl aP aN gp gn fun aP aN gp gn =>
         Bool.casesOn (Nat.beq aP 0) false
           (Bool.casesOn (Nat.beq aN 0) false
             (Nat.ble (Nat.add gn (Nat.mul (Nat.mul azTgtSC D) azSC)) gp))))

/-- Flat-argument closed-only stream runner (zero `AzClosedCtx` projections, frequency-ordered dispatch). -/
noncomputable def azRunStreamClosed (P : PeelState) (nv nf effMaxF : Nat)
    (sF maskF sT maskT fM aC tM tC fTbl vcPack afB64 rfB64 yB64 eB64 D dSh ne mb mMask : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun st aP aN tP tN gp gn =>
      Bool.casesOn (Nat.beq st 0) false (azFinishClosed D dSh nf nv ne fTbl aP aN tP tN gp gn))
    (fun _ ih st aP aN tP tN gp gn =>
      Bool.casesOn (Nat.beq st 0)
        (let kind := Nat.land st 31
         let s1 := Nat.shiftRight st 5
         let arg := Nat.land s1 255
         let s2 := Nat.shiftRight s1 8
         let mult := Nat.land s2 mMask
         let s3 := Nat.shiftRight s2 mb
         Bool.casesOn (Nat.beq mult 0)
           (let c := Nat.mul mult 1000000
            Bool.casesOn (Nat.ble 9 kind && Nat.ble kind 15)
              (Bool.casesOn (Nat.ble 7 kind && Nat.ble kind 8)
                (Bool.casesOn (Nat.ble kind 3)
                  (Bool.casesOn (Nat.ble 16 kind && Nat.ble kind 18)
                    (Bool.casesOn (Nat.ble kind 6 && Nat.blt arg nv)
                      false
                      (let vc := azGetVCC vcPack arg
                       Bool.casesOn (Nat.beq kind 4)
                         (Bool.casesOn (Nat.beq kind 5)
                           (let tqe := azTQExcessS7 vc.t vc.q vc.r5 vc.r6
                            Bool.casesOn (Nat.blt 0 (Nat.add vc.r5 vc.r6) && Nat.blt 0 tqe)
                              false
                              (let m0 : AzMeta := ⟨nv, nf, 0, ne, 0, 0, nf, nf, Nat.add nf nv, Nat.add (Nat.add nf nv) ne, 0, 0, 0, effMaxF, (azBuildOff P.finals 0).2, []⟩
                               azAccumFinalsV m0 6 arg mult P.finals m0.fOff 0 aP aN tP tN gp gn false
                                 fun aP' aN' tP' tN' gp' gn' hit =>
                                   Bool.casesOn hit false
                                     (ih s3 aP' aN' tP' tN' (Nat.add gp' (Nat.mul mult (Nat.mul tqe 100000000))) gn')))
                           (let te := azTriExcessS7 vc.t vc.q vc.r5 vc.r6
                            Bool.casesOn (Nat.blt 0 (Nat.add vc.r5 vc.r6) && Nat.blt 0 te)
                              false
                              (let m0 : AzMeta := ⟨nv, nf, 0, ne, 0, 0, nf, nf, Nat.add nf nv, Nat.add (Nat.add nf nv) ne, 0, 0, 0, effMaxF, (azBuildOff P.finals 0).2, []⟩
                               azAccumFinalsV m0 5 arg mult P.finals m0.fOff 0 aP aN tP tN gp gn false
                                 fun aP' aN' tP' tN' gp' gn' hit =>
                                   Bool.casesOn hit false
                                     (ih s3 aP' aN' tP' tN' (Nat.add gp' (Nat.mul mult (Nat.mul te 100000000))) gn'))))
                         (let wv := minVertexWeightS7 effMaxF vc 0
                          Bool.casesOn (Nat.blt (placedFaceSq vc) wv)
                            false
                            (let tm := azGetSlice tM arg sT maskT
                             let cnt := azGetCnt tC arg
                             ih s3 (Nat.add aP (Nat.mul c tm)) aN (Nat.add tP (Nat.mul c cnt)) tN
                               (Nat.add gp (Nat.mul mult (Nat.mul wv 100000000))) gn))))
                    (let fi := Nat.shiftRight arg 3
                     let j := Nat.land arg 7
                     let fe := Nat.land (Nat.shiftRight fTbl (Nat.shiftLeft fi 6)) azMask64
                     let k := Nat.land fe 7
                     Bool.casesOn (Nat.blt j k)
                       false
                       (let off64 := Nat.land (Nat.shiftRight fe 3) 16383
                        let ac64 := Nat.add afB64 (Nat.add off64 (Nat.shiftLeft j 6))
                        Bool.casesOn (Nat.beq kind 16)
                          (Bool.casesOn (Nat.beq kind 17)
                            (Bool.casesOn (Nat.blt 3 k)
                              false
                              (let sh := Nat.shiftRight fe (Nat.add 20 (Nat.shiftLeft j 2))
                               let vp := Nat.land sh 15
                               let v := Nat.land (Nat.shiftRight sh 4) 15
                               let vn := Nat.land (Nat.shiftRight sh 8) 15
                               let c402 := Nat.mul mult 402000
                               let aP1 := Nat.add aP (Nat.shiftLeft c ac64)
                               let aP2 := Nat.add aP1 (Nat.shiftLeft c402 (Nat.add yB64 (Nat.shiftLeft vn 6)))
                               let aP3 := Nat.add aP2 (Nat.shiftLeft c402 (Nat.add yB64 (Nat.shiftLeft vp 6)))
                               let aP4 := Nat.add aP3 (Nat.shiftLeft c402 (Nat.add eB64 (azEIdx64 v vn)))
                               let aP5 := Nat.add aP4 (Nat.shiftLeft c402 (Nat.add eB64 (azEIdx64 v vp)))
                               let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 315000) (Nat.add yB64 (Nat.shiftLeft v 6)))
                               ih s3 aP5 aN' (Nat.add tP (Nat.mul mult 2608000)) (Nat.add tN (Nat.mul mult 315000))
                                 (Nat.add gp (Nat.mul mult 4215000000000)) gn))
                            (Bool.casesOn (Nat.beq k 4)
                              false
                              (ih s3 (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6)))
                                 (Nat.add aN (Nat.shiftLeft (Nat.mul mult 453000) ac64))
                                 (Nat.add tP c) (Nat.add tN (Nat.mul mult 453000))
                                 gp (Nat.add gn (Nat.mul mult 777000000000)))))
                          (Bool.casesOn (Nat.beq k 4)
                            false
                            (ih s3 (Nat.add (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6)))
                                      (Nat.shiftLeft (Nat.mul mult 757300) ac64))
                               aN (Nat.add tP (Nat.mul mult 1757300)) tN
                               (Nat.add gp (Nat.mul mult 1433000000000)) gn)))))
                  (Bool.casesOn (Nat.blt arg nv)
                    false
                    (let cnt := azGetCnt aC arg
                     Bool.casesOn (Nat.blt 0 cnt)
                       false
                       (let cfm := Nat.mul c (azGetSlice fM arg sF maskF)
                        Bool.casesOn (Nat.ble 2 kind)
                          (let am := Nat.shiftLeft cfm afB64
                           Bool.casesOn (Nat.beq kind 1)
                             (ih s3 (Nat.add aP am) aN (Nat.add tP (Nat.mul c cnt)) tN (Nat.add gp (Nat.mul mult 6283185000000)) gn)
                             (ih s3 aP (Nat.add aN am) tP (Nat.add tN (Nat.mul c cnt)) gp (Nat.add gn (Nat.mul mult 6283186000000))))
                          (let rm := Nat.shiftLeft cfm rfB64
                           Bool.casesOn (Nat.beq kind 3)
                             (ih s3 (Nat.add aP rm)
                                (Nat.add aN (Nat.shiftLeft (Nat.mul mult 2120329) (Nat.add yB64 (Nat.shiftLeft arg 6))))
                                (Nat.add tP (Nat.mul c cnt)) (Nat.add tN (Nat.mul mult 2120329))
                                (Nat.add gp (Nat.mul mult 2042527000000)) gn)
                             (ih s3 (Nat.add aP (Nat.shiftLeft (Nat.mul mult 2120330) (Nat.add yB64 (Nat.shiftLeft arg 6))))
                                (Nat.add aN rm) (Nat.add tP (Nat.mul mult 2120330)) (Nat.add tN (Nat.mul c cnt))
                                gp (Nat.add gn (Nat.mul mult 2042526000000))))))))
                (Bool.casesOn (Nat.blt arg nf)
                  false
                  (let fe := Nat.land (Nat.shiftRight fTbl (Nat.shiftLeft arg 6)) azMask64
                   let k := Nat.land fe 7
                   let off64 := Nat.land (Nat.shiftRight fe 3) 16383
                   let rng := Nat.shiftLeft (Nat.mul c (azRep64 k)) (Nat.add rfB64 off64)
                   let tr := Nat.mul c k
                   Bool.casesOn (Nat.beq kind 8)
                     (ih s3 (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft arg 6))) (Nat.add aN rng)
                        (Nat.add tP c) (Nat.add tN tr) gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub k 2) 3692879000000))))
                     (ih s3 (Nat.add aP rng) (Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft arg 6)))
                        (Nat.add tP tr) (Nat.add tN c) (Nat.add gp (Nat.mul mult (Nat.mul (Nat.sub k 2) 3692878000000))) gn))))
              (let fi := Nat.shiftRight arg 3
               let j := Nat.land arg 7
               let fe := Nat.land (Nat.shiftRight fTbl (Nat.shiftLeft fi 6)) azMask64
               let k := Nat.land fe 7
               Bool.casesOn (Nat.blt j k)
                 false
                 (let off64 := Nat.land (Nat.shiftRight fe 3) 16383
                  let ac64 := Nat.add afB64 (Nat.add off64 (Nat.shiftLeft j 6))
                  Bool.casesOn (Nat.beq kind 9)
                    (Bool.casesOn (Nat.beq kind 14)
                      (Bool.casesOn (Nat.beq kind 12)
                        (Bool.casesOn (Nat.beq kind 13)
                          (Bool.casesOn (Nat.beq kind 15)
                            (Bool.casesOn (Nat.beq kind 10)
                              (Bool.casesOn (Nat.beq k 3)
                                false
                                (ih s3 (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6)))
                                   (Nat.add aN (Nat.shiftLeft (Nat.mul mult 507000) ac64))
                                   (Nat.add tP c) (Nat.add tN (Nat.mul mult 507000))
                                   gp (Nat.add gn (Nat.mul mult 724000000000))))
                              (Bool.casesOn (Nat.beq k 3)
                                false
                                (ih s3 (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6)))
                                   (Nat.add aN (Nat.shiftLeft (Nat.mul mult 259000) ac64))
                                   (Nat.add tP c) (Nat.add tN (Nat.mul mult 259000))
                                   gp (Nat.add gn (Nat.mul mult 320000000000)))))
                            (let v := Nat.land (Nat.shiftRight fe (Nat.add 24 (Nat.shiftLeft j 2))) 15
                             let rc64 := Nat.add rfB64 (Nat.add off64 (Nat.shiftLeft j 6))
                             let is3 := Nat.beq k 3
                             let chi := Bool.casesOn is3 1060169 638816
                             let rhs := Bool.casesOn is3 2120338000000 1277632000000
                             let cchi := Nat.mul mult chi
                             ih s3 (Nat.add (Nat.add aP (Nat.shiftLeft c ac64)) (Nat.shiftLeft cchi (Nat.add yB64 (Nat.shiftLeft v 6))))
                                (Nat.add aN (Nat.shiftLeft c rc64)) (Nat.add tP (Nat.add c cchi)) (Nat.add tN c)
                                (Nat.add gp (Nat.mul mult rhs)) gn))
                          (Bool.casesOn (Nat.beq k 3)
                            false
                            (let sh := Nat.shiftRight fe (Nat.add 20 (Nat.shiftLeft j 2))
                             let vp := Nat.land sh 15
                             let v := Nat.land (Nat.shiftRight sh 4) 15
                             let vn := Nat.land (Nat.shiftRight sh 8) 15
                             let rc64 := Nat.add rfB64 (Nat.add off64 (Nat.shiftLeft j 6))
                             let c3639 := Nat.mul mult 363900
                             let aP1 := Nat.add aP (Nat.shiftLeft c rc64)
                             let aP2 := Nat.add aP1 (Nat.shiftLeft c3639 (Nat.add yB64 (Nat.shiftLeft vn 6)))
                             let aP3 := Nat.add aP2 (Nat.shiftLeft c3639 (Nat.add yB64 (Nat.shiftLeft vp 6)))
                             let aP4 := Nat.add aP3 (Nat.shiftLeft c3639 (Nat.add eB64 (azEIdx64 v vn)))
                             let aP5 := Nat.add aP4 (Nat.shiftLeft c3639 (Nat.add eB64 (azEIdx64 v vp)))
                             let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 600000) (Nat.add yB64 (Nat.shiftLeft v 6)))
                             ih s3 aP5 aN' (Nat.add tP (Nat.mul mult 2455600)) (Nat.add tN (Nat.mul mult 600000))
                               (Nat.add gp (Nat.mul mult 2942000000000)) gn)))
                        (Bool.casesOn (Nat.beq k 3)
                          false
                          (let sh := Nat.shiftRight fe (Nat.add 20 (Nat.shiftLeft j 2))
                           let vp := Nat.land sh 15
                           let v := Nat.land (Nat.shiftRight sh 4) 15
                           let vn := Nat.land (Nat.shiftRight sh 8) 15
                           let c180 := Nat.mul mult 180000
                           let c125 := Nat.mul mult 125000
                           let aP' := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))
                           let aN1 := Nat.add aN (Nat.shiftLeft c180 (Nat.add yB64 (Nat.shiftLeft v 6)))
                           let aN2 := Nat.add aN1 (Nat.shiftLeft c180 (Nat.add yB64 (Nat.shiftLeft vn 6)))
                           let aN3 := Nat.add aN2 (Nat.shiftLeft c180 (Nat.add yB64 (Nat.shiftLeft vp 6)))
                           let aN4 := Nat.add aN3 (Nat.shiftLeft c125 (Nat.add eB64 (azEIdx64 v vn)))
                           let aN5 := Nat.add aN4 (Nat.shiftLeft c125 (Nat.add eB64 (azEIdx64 v vp)))
                           ih s3 aP' aN5 (Nat.add tP c) (Nat.add tN (Nat.mul mult 790000))
                             gp (Nat.add gn (Nat.mul mult 1581000000000)))))
                      (let v := Nat.land (Nat.shiftRight fe (Nat.add 24 (Nat.shiftLeft j 2))) 15
                       let rc64 := Nat.add rfB64 (Nat.add off64 (Nat.shiftLeft j 6))
                       let is3 := Nat.beq k 3
                       let clo := Bool.casesOn is3 388079 287515
                       let rhs := Bool.casesOn is3 776158000000 575030000000
                       let cclo := Nat.mul mult clo
                       ih s3 (Nat.add aP (Nat.shiftLeft c rc64))
                          (Nat.add (Nat.add aN (Nat.shiftLeft c ac64)) (Nat.shiftLeft cclo (Nat.add yB64 (Nat.shiftLeft v 6))))
                          (Nat.add tP c) (Nat.add tN (Nat.add c cclo))
                          gp (Nat.add gn (Nat.mul mult rhs))))
                    (Bool.casesOn (Nat.beq k 3)
                      false
                      (ih s3 (Nat.add (Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6)))
                                (Nat.shiftLeft (Nat.mul mult 626000) ac64))
                         aN (Nat.add tP (Nat.mul mult 1626000)) tN
                         (Nat.add gp (Nat.mul mult 770000000000)) gn)))))
           false)
        (azFinishClosed D dSh nf nv ne fTbl aP aN tP tN gp gn))

noncomputable def pruneAzimTauS7AClosed (maxFace : Nat) (P : PeelState) (D mb stream : Nat) : Bool :=
  let sc := azScanFinalsC P.finals 0 0 0 0 0
  let nf := sc.1
  let nd := sc.2.1
  let fsq := sc.2.2.1
  let fTbl := sc.2.2.2.1
  let vcPack := sc.2.2.2.2
  let nv := P.nv
  let ne := Nat.div (Nat.mul nv (Nat.sub nv 1)) 2
  let yBase := nf
  let eBase := Nat.add yBase nv
  let afBase := Nat.add eBase ne
  let rfBase := Nat.add afBase nd
  let effMaxF := effSplitMaxFaceS7 maxFace fsq
  let sF := Nat.shiftLeft nd 6
  let maskF := Nat.sub (Nat.shiftLeft 1 sF) 1
  let sT := Nat.shiftLeft nf 6
  let maskT := Nat.sub (Nat.shiftLeft 1 sT) 1
  let mk := azPackMasksC sF sT P.finals 0 0 0 0 0 0
  azRunStreamClosed P nv nf effMaxF sF maskF sT maskT mk.1 mk.2.1 mk.2.2.1 mk.2.2.2
    fTbl vcPack (Nat.shiftLeft afBase 6) (Nat.shiftLeft rfBase 6)
    (Nat.shiftLeft yBase 6) (Nat.shiftLeft eBase 6)
    D (Nat.mul D azSC) ne mb (Nat.sub (Nat.shiftLeft 1 mb) 1)
    1024 stream 0 0 0 0 0 0

/-! ## §4 Open-Hole Fallback Runner (`P.holes ≠ []`) -/

noncomputable def azRunStreamFast (fuel : Nat) (P : PeelState) (m : AzMeta)
    (sF maskF sH maskH sT maskT sTF maskTF : Nat)
    (fM hM aC tM tC triM triC tqM tqC : Nat)
    (D mb mMask stream aP aN tP tN gp gn : Nat) : Bool :=
  Bool.rec
    (match fuel with
     | 0 => false
     | fuel' + 1 =>
       let kind := Nat.land stream 31
       let s1 := Nat.shiftRight stream 5
       let arg := Nat.land s1 255
       let s2 := Nat.shiftRight s1 8
       let mult := Nat.land s2 mMask
       let s3 := Nat.shiftRight s2 mb
       Bool.rec
         (Bool.rec
           (Bool.rec
             (Bool.rec
               (Bool.rec
                 (Bool.rec false
                   (Bool.rec false
                     (let c := Nat.mul mult 1000000
                      let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul c (azRep64 m.nh)) (Nat.shiftLeft m.khBase 6))
                      let tN' := Nat.add tN (Nat.mul c m.nh)
                      azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                        D mb mMask s3 aP aN' tP tN' gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub 15 m.nv) 1000000000000))))
                     (Nat.blt 0 m.nh && Nat.ble m.nv 15))
                   (Nat.beq kind 22))
                 (let hi := Nat.shiftRight arg 4
                  let j := Nat.land arg 15
                  Option.rec false (fun h =>
                    Bool.rec false
                      (let off := azGetNat m.hOff hi
                       let v := azGetNat h j
                       let ac := Nat.add (Nat.add m.ahBase off) j
                       let rc := Nat.add (Nat.add m.rhBase off) j
                       let c := Nat.mul mult 1000000
                       let aN' := Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft rc 6))
                       let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft ac 6))
                       let aP2 := Nat.add aP1 (Nat.shiftLeft (Nat.mul mult 2120330) (Nat.shiftLeft (Nat.add m.yBase v) 6))
                       azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                         D mb mMask s3 aP2 aN' (Nat.add (Nat.add tP c) (Nat.mul mult 2120330)) (Nat.add tN c)
                         (Nat.add gp (Nat.mul mult 4240660000000)) gn)
                      (Nat.blt j (listLenAux h 0)))
                    (azGetOpt P.holes hi))
                 (Nat.beq kind 21))
               (Bool.rec
                 (let hi := Nat.shiftRight arg 4
                  let j := Nat.land arg 15
                  Option.rec false (fun h =>
                    Bool.rec false
                      (let off := azGetNat m.hOff hi
                       let v := azGetNat h j
                       let ac := Nat.add (Nat.add m.ahBase off) j
                       let rc := Nat.add (Nat.add m.rhBase off) j
                       let c := Nat.mul mult 1000000
                       let aP' := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft rc 6))
                       let aN1 := Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft ac 6))
                       let aN2 := Nat.add aN1 (Nat.shiftLeft (Nat.mul mult 287515) (Nat.shiftLeft (Nat.add m.yBase v) 6))
                       azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                         D mb mMask s3 aP' aN2 (Nat.add tP c) (Nat.add (Nat.add tN c) (Nat.mul mult 287515))
                         gp (Nat.add gn (Nat.mul mult 575030000000)))
                      (Nat.blt j (listLenAux h 0)))
                    (azGetOpt P.holes hi))
                 (Option.rec false (fun h =>
                    let lh := listLenAux h 0
                    let off := azGetNat m.hOff arg
                    let c := Nat.mul mult 1000000
                    let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft (Nat.add m.nf arg) 6))
                    let aP2 := Nat.add aP1 (Nat.shiftLeft (Nat.mul mult 1102572) (Nat.shiftLeft (Nat.add m.khBase arg) 6))
                    let tP' := Nat.add (Nat.add tP c) (Nat.mul mult 1102572)
                    let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul c (azRep64 lh)) (Nat.shiftLeft (Nat.add m.rhBase off) 6))
                    let tN' := Nat.add tN (Nat.mul c lh)
                    azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                      D mb mMask s3 aP2 aN' tP' tN' gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub lh 2) 3692879000000))))
                    (azGetOpt P.holes arg))
                 (Nat.beq kind 19))
               (Nat.ble kind 20))
             (Bool.rec
               (let fi := Nat.shiftRight arg 3
                let j := Nat.land arg 7
                Option.rec false (fun f =>
                  let k := listLenAux f 0
                  Bool.rec false
                    (let off := azGetNat m.fOff fi
                     let ac := Nat.add (Nat.add m.afBase off) j
                     let c := Nat.mul mult 1000000
                     Bool.rec
                       (Bool.rec
                         (Bool.rec
                           (Bool.rec
                             (Bool.rec false
                               (let v := azGetNat f j
                                let vn := azGetNat f (Nat.mod (Nat.add j 1) k)
                                let vp := azGetNat f (Nat.mod (Nat.add j (Nat.sub k 1)) k)
                                let c402 := Nat.mul mult 402000
                                let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft ac 6))
                                let aP2 := Nat.add aP1 (Nat.shiftLeft c402 (Nat.shiftLeft (Nat.add m.yBase vn) 6))
                                let aP3 := Nat.add aP2 (Nat.shiftLeft c402 (Nat.shiftLeft (Nat.add m.yBase vp) 6))
                                let aP4 := Nat.add aP3 (Nat.shiftLeft c402 (Nat.shiftLeft (Nat.add m.eBase (azEIdx v vn)) 6))
                                let aP5 := Nat.add aP4 (Nat.shiftLeft c402 (Nat.shiftLeft (Nat.add m.eBase (azEIdx v vp)) 6))
                                let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 315000) (Nat.shiftLeft (Nat.add m.yBase v) 6))
                                let tP' := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add tP c) c402) c402) c402) c402
                                let tN' := Nat.add tN (Nat.mul mult 315000)
                                azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                  D mb mMask s3 aP5 aN' tP' tN' (Nat.add gp (Nat.mul mult 4215000000000)) gn)
                               (Nat.blt 3 k))
                             (Bool.rec false
                               (let aP' := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))
                                let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 453000) (Nat.shiftLeft ac 6))
                                azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                  D mb mMask s3 aP' aN' (Nat.add tP c) (Nat.add tN (Nat.mul mult 453000))
                                  gp (Nat.add gn (Nat.mul mult 777000000000)))
                               (Nat.beq k 4))
                             (Nat.beq kind 17))
                           (Bool.rec false
                             (let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))
                              let aP2 := Nat.add aP1 (Nat.shiftLeft (Nat.mul mult 757300) (Nat.shiftLeft ac 6))
                              azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                D mb mMask s3 aP2 aN (Nat.add (Nat.add tP c) (Nat.mul mult 757300)) tN
                                (Nat.add gp (Nat.mul mult 1433000000000)) gn)
                             (Nat.beq k 4))
                           (Nat.beq kind 16))
                         (let v := azGetNat f j
                          let rc := Nat.add (Nat.add m.rfBase off) j
                          Bool.rec
                            (let chi := Bool.rec 1060169 638816 (Nat.beq k 3)
                             let rhs := Bool.rec 2120338000000 1277632000000 (Nat.beq k 3)
                             let cchi := Nat.mul mult chi
                             let aN' := Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft rc 6))
                             let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft ac 6))
                             let aP2 := Nat.add aP1 (Nat.shiftLeft cchi (Nat.shiftLeft (Nat.add m.yBase v) 6))
                             azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                               D mb mMask s3 aP2 aN' (Nat.add (Nat.add tP c) cchi) (Nat.add tN c)
                               (Nat.add gp (Nat.mul mult rhs)) gn)
                            (let clo := Bool.rec 388079 287515 (Nat.beq k 3)
                             let rhs := Bool.rec 776158000000 575030000000 (Nat.beq k 3)
                             let cclo := Nat.mul mult clo
                             let aP' := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft rc 6))
                             let aN1 := Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft ac 6))
                             let aN2 := Nat.add aN1 (Nat.shiftLeft cclo (Nat.shiftLeft (Nat.add m.yBase v) 6))
                             azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                               D mb mMask s3 aP' aN2 (Nat.add tP c) (Nat.add (Nat.add tN c) cclo)
                               gp (Nat.add gn (Nat.mul mult rhs)))
                            (Nat.beq kind 14))
                         (Nat.ble kind 15))
                       (Bool.rec
                         (Bool.rec false
                           (let v := azGetNat f j
                            let vn := azGetNat f (Nat.mod (Nat.add j 1) k)
                            let vp := azGetNat f (Nat.mod (Nat.add j (Nat.sub k 1)) k)
                            let e1 := Nat.add m.eBase (azEIdx v vn)
                            let e2 := Nat.add m.eBase (azEIdx v vp)
                            Bool.rec
                              (let rc := Nat.add (Nat.add m.rfBase off) j
                               let c3639 := Nat.mul mult 363900
                               let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft rc 6))
                               let aP2 := Nat.add aP1 (Nat.shiftLeft c3639 (Nat.shiftLeft (Nat.add m.yBase vn) 6))
                               let aP3 := Nat.add aP2 (Nat.shiftLeft c3639 (Nat.shiftLeft (Nat.add m.yBase vp) 6))
                               let aP4 := Nat.add aP3 (Nat.shiftLeft c3639 (Nat.shiftLeft e1 6))
                               let aP5 := Nat.add aP4 (Nat.shiftLeft c3639 (Nat.shiftLeft e2 6))
                               let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 600000) (Nat.shiftLeft (Nat.add m.yBase v) 6))
                               let tP' := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add tP c) c3639) c3639) c3639) c3639
                               let tN' := Nat.add tN (Nat.mul mult 600000)
                               azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                 D mb mMask s3 aP5 aN' tP' tN' (Nat.add gp (Nat.mul mult 2942000000000)) gn)
                              (let c180 := Nat.mul mult 180000
                               let c125 := Nat.mul mult 125000
                               let aP' := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))
                               let aN1 := Nat.add aN (Nat.shiftLeft c180 (Nat.shiftLeft (Nat.add m.yBase v) 6))
                               let aN2 := Nat.add aN1 (Nat.shiftLeft c180 (Nat.shiftLeft (Nat.add m.yBase vn) 6))
                               let aN3 := Nat.add aN2 (Nat.shiftLeft c180 (Nat.shiftLeft (Nat.add m.yBase vp) 6))
                               let aN4 := Nat.add aN3 (Nat.shiftLeft c125 (Nat.shiftLeft e1 6))
                               let aN5 := Nat.add aN4 (Nat.shiftLeft c125 (Nat.shiftLeft e2 6))
                               let tN' := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add tN c180) c180) c180) c125) c125
                               azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                 D mb mMask s3 aP' aN5 (Nat.add tP c) tN' gp (Nat.add gn (Nat.mul mult 1581000000000)))
                              (Nat.beq kind 12))
                           (Nat.beq k 3))
                         (Bool.rec false
                           (let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))
                            Bool.rec
                              (Bool.rec
                                (let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 507000) (Nat.shiftLeft ac 6))
                                 azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                   D mb mMask s3 aP1 aN' (Nat.add tP c) (Nat.add tN (Nat.mul mult 507000))
                                   gp (Nat.add gn (Nat.mul mult 724000000000)))
                                (let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 259000) (Nat.shiftLeft ac 6))
                                 azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                   D mb mMask s3 aP1 aN' (Nat.add tP c) (Nat.add tN (Nat.mul mult 259000))
                                   gp (Nat.add gn (Nat.mul mult 320000000000)))
                                (Nat.beq kind 10))
                              (let aP2 := Nat.add aP1 (Nat.shiftLeft (Nat.mul mult 626000) (Nat.shiftLeft ac 6))
                               azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                 D mb mMask s3 aP2 aN (Nat.add (Nat.add tP c) (Nat.mul mult 626000)) tN
                                 (Nat.add gp (Nat.mul mult 770000000000)) gn)
                              (Nat.beq kind 9))
                           (Nat.beq k 3))
                         (Nat.ble kind 11))
                       (Nat.ble kind 13))
                    (Nat.blt j k))
                  (azGetOpt P.finals fi))
               (Option.rec false (fun f =>
                  let k := listLenAux f 0
                  let off := azGetNat m.fOff arg
                  let c := Nat.mul mult 1000000
                  let rng := Nat.shiftLeft (Nat.mul c (azRep64 k)) (Nat.shiftLeft (Nat.add m.rfBase off) 6)
                  let tr := Nat.mul c k
                  Bool.rec
                    (let aN' := Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft arg 6))
                     azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                       D mb mMask s3 (Nat.add aP rng) aN' (Nat.add tP tr) (Nat.add tN c)
                       (Nat.add gp (Nat.mul mult (Nat.mul (Nat.sub k 2) 3692878000000))) gn)
                    (let aP' := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft arg 6))
                     azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                       D mb mMask s3 aP' (Nat.add aN rng) (Nat.add tP c) (Nat.add tN tr)
                       gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub k 2) 3692879000000))))
                    (Nat.beq kind 7))
                  (azGetOpt P.finals arg))
               (Nat.ble kind 8))
             (Nat.ble kind 18))
           (Bool.rec false
             (let c := Nat.mul mult 1000000
              Bool.rec
                (Bool.rec
                  (let hOcc := vCountHoles P arg
                   let vc := vCountFinals P arg
                   Bool.rec
                     (let tqe := azTQExcessS7 vc.t vc.q vc.r5 vc.r6
                      Bool.rec false
                        (let cnt := azGetCnt tqC arg
                         Bool.rec false
                           (let tqm := azGetSlice tqM arg sTF maskTF
                            azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                              D mb mMask s3 (Nat.add aP (Nat.mul c tqm)) aN
                              (Nat.add tP (Nat.mul c cnt)) tN
                              (Nat.add gp (Nat.mul mult (Nat.mul tqe 100000000))) gn)
                           (Nat.blt 0 cnt))
                        (Nat.beq hOcc 0 && Nat.blt 0 (Nat.add vc.r5 vc.r6) && Nat.blt 0 tqe))
                     (let te := azTriExcessS7 vc.t vc.q vc.r5 vc.r6
                      Bool.rec false
                        (let cnt := azGetCnt triC arg
                         Bool.rec false
                           (let trim := azGetSlice triM arg sTF maskTF
                            azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                              D mb mMask s3 (Nat.add aP (Nat.mul c trim)) aN
                              (Nat.add tP (Nat.mul c cnt)) tN
                              (Nat.add gp (Nat.mul mult (Nat.mul te 100000000))) gn)
                           (Nat.blt 0 cnt))
                        (Nat.beq hOcc 0 && Nat.blt 0 (Nat.add vc.r5 vc.r6) && Nat.blt 0 te))
                     (Nat.beq kind 5))
                  (let vc := vCountFinals P arg
                   let hOcc := vCountHoles P arg
                   let wv := minVertexWeightS7 m.effMaxF vc hOcc
                   Bool.rec false
                     (let tm := azGetSlice tM arg sT maskT
                      let cnt := azGetCnt tC arg
                      azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                        D mb mMask s3 (Nat.add aP (Nat.mul c tm)) aN
                        (Nat.add tP (Nat.mul c cnt)) tN
                        (Nat.add gp (Nat.mul mult (Nat.mul wv 100000000))) gn)
                     (Nat.blt (placedFaceSq vc) wv))
                  (Nat.beq kind 4))
                (let cnt := azGetCnt aC arg
                 Bool.rec false
                   (let fm := azGetSlice fM arg sF maskF
                    let hm := azGetSlice hM arg sH maskH
                    Bool.rec
                      (let rm := Nat.add (Nat.shiftLeft fm (Nat.shiftLeft m.rfBase 6))
                                         (Nat.shiftLeft hm (Nat.shiftLeft m.rhBase 6))
                       Bool.rec
                         (let aN' := Nat.add aN (Nat.mul c rm)
                          let tN' := Nat.add tN (Nat.mul c cnt)
                          let aP' := Nat.add aP
                            (Nat.shiftLeft (Nat.mul mult 2120330) (Nat.shiftLeft (Nat.add m.yBase arg) 6))
                          let tP' := Nat.add tP (Nat.mul mult 2120330)
                          azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                            D mb mMask s3 aP' aN' tP' tN' gp (Nat.add gn (Nat.mul mult 2042526000000)))
                         (let aP' := Nat.add aP (Nat.mul c rm)
                          let tP' := Nat.add tP (Nat.mul c cnt)
                          let aN' := Nat.add aN
                            (Nat.shiftLeft (Nat.mul mult 2120329) (Nat.shiftLeft (Nat.add m.yBase arg) 6))
                          let tN' := Nat.add tN (Nat.mul mult 2120329)
                          azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                            D mb mMask s3 aP' aN' tP' tN' (Nat.add gp (Nat.mul mult 2042527000000)) gn)
                         (Nat.beq kind 2))
                      (let am := Nat.add (Nat.shiftLeft fm (Nat.shiftLeft m.afBase 6))
                                         (Nat.shiftLeft hm (Nat.shiftLeft m.ahBase 6))
                       Bool.rec
                         (azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                           D mb mMask s3 aP (Nat.add aN (Nat.mul c am)) tP (Nat.add tN (Nat.mul c cnt))
                           gp (Nat.add gn (Nat.mul mult 6283186000000)))
                         (azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                           D mb mMask s3 (Nat.add aP (Nat.mul c am)) aN (Nat.add tP (Nat.mul c cnt)) tN
                           (Nat.add gp (Nat.mul mult 6283185000000)) gn)
                         (Nat.beq kind 0))
                      (Nat.ble kind 1))
                   (Nat.blt 0 cnt))
                (Nat.ble kind 3))
             (Nat.blt arg m.nv))
           (Nat.ble kind 6))
         false (Nat.beq mult 0))
    (azFinishFast P m D aP aN tP tN gp gn)
    (Nat.beq stream 0)

noncomputable def pruneAzimTauS7AOpen (maxFace : Nat) (P : PeelState) (D mb stream : Nat) : Bool :=
  let m := azBuildMeta maxFace P
  let sF := Nat.shiftLeft m.nd 6
  let maskF := Nat.sub (Nat.shiftLeft 1 sF) 1
  let sH := Nat.shiftLeft m.nhv 6
  let maskH := Nat.sub (Nat.shiftLeft 1 sH) 1
  let sT := Nat.shiftLeft (Nat.add m.nf m.nh) 6
  let maskT := Nat.sub (Nat.shiftLeft 1 sT) 1
  let sTF := Nat.shiftLeft m.nf 6
  let maskTF := Nat.sub (Nat.shiftLeft 1 sTF) 1
  let mMask := Nat.sub (Nat.shiftLeft 1 mb) 1
  azPackFinals sF sT sTF P.finals m.fOff 0 0 0 0 0 0 0 0 0 fun fM aC tM tC triM triC tqM tqC =>
    azPackHoles m.nf sH sT P.holes m.hOff 0 0 aC tM tC fun hM aC tM tC =>
      azRunStreamFast 1024 P m sF maskF sH maskH sT maskT sTF maskTF
        fM hM aC tM tC triM triC tqM tqC D mb mMask stream 0 0 0 0 0 0

/-- Fast pure-`Init` kernel checker for `tag = 5, D = 0`, provably identical to `pruneAzimTauS7A`. -/
noncomputable def pruneAzimTauS7AFast (maxFace : Nat) (P : PeelState) (payload : Nat) : Bool :=
  let D := Nat.land payload 4294967295
  let r1 := Nat.shiftRight payload 32
  let mb := Nat.land r1 63
  let stream := Nat.shiftRight r1 6
  Bool.rec false
    (List.casesOn P.holes
      (pruneAzimTauS7AClosed maxFace P D mb stream)
      (fun _ _ => pruneAzimTauS7AOpen maxFace P D mb stream))
    (Nat.blt 0 D && Nat.blt 0 mb && Nat.ble mb 32 && azValidState P)

end Kepler.Graphs.StaticCert
