/-
  Fast Kernel-Equivalent `azim_tau + y,e,r` Euler Disk Farkas Checker (v2)
  (`Kepler.Graphs.StaticCert.CheckerS7AzimFast`).

  Pure-`Init` drop-in replacement for `CheckerS7Azim.pruneAzimTauS7A` inside
  `CheckerS7AKernel`:
  1. Single-`Nat` bit-packed vertex shift-masks (`fM, hM, tM, triM, tqM`) and 9-bit-stride
     occurrence counters (`aC, tC, triC, tqC`): eliminates `List` `azListAddAt` thunk chains,
     shares `fM`/`hM` across both `azim` and `rhazim`, and turns `kind ∈ {0..6}` into `O(1)`
     GMP shift/mask/mul/add;
  2. Zero-CPS direct tail-recursive `azRunStreamFast` with depth-5 `Bool.rec` dispatch;
  3. Closed-form `azRep64` turning `kind ∈ {7, 8, 19, 22}` range adds into 1 GMP `mul`/`shiftLeft`/`add`;
  4. `azCloseOneFast` / `azCloseConstFast` zero-lane and trailing-zero early exits;
  5. Lazy `vn, vp, e1, e2` evaluation (only for `kind ∈ {12, 13, 18}`).

  `SoundS7AzimFast.lean` proves `pruneAzimTauS7AFast_imp` (`pruneAzimTauS7AFast = true → pruneAzimTauS7A = true`).
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticCert.CheckerS7Azim

@[expose] public section

namespace Kepler.Graphs.StaticCert

/-! ## §1 Closed-Form Range Multiplier & Fast Column Closing -/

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

/-! ## §2 Single-`Nat` Bit-Packed Vertex Masks & Counters -/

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

/-! ## §3 Zero-CPS Stream Runner (Depth-5 `Bool.rec` Dispatch) -/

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
           -- `kind >= 7`
           (Bool.rec
             -- `kind >= 19`
             (Bool.rec
               -- `kind ∈ {21, 22}`
               (Bool.rec
                 -- `kind = 22` (`sum_k_hi`)
                 (Bool.rec false
                   (Bool.rec false
                     (let c := Nat.mul mult 1000000
                      let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul c (azRep64 m.nh)) (Nat.shiftLeft m.khBase 6))
                      let tN' := Nat.add tN (Nat.mul c m.nh)
                      azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                        D mb mMask s3 aP aN' tP tN' gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub 15 m.nv) 1000000000000))))
                     (Nat.blt 0 m.nh && Nat.ble m.nv 15))
                   (Nat.beq kind 22))
                 -- `kind = 21` (`mcc_h_hi`)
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
               -- `kind ∈ {19, 20}`
               (Bool.rec
                 -- `kind = 20` (`mcc_h_lo`)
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
                 -- `kind = 19` (`hole_euler`)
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
             -- `kind ∈ {7..18}`
             (Bool.rec
               -- `kind ∈ {9..18}`
               (let fi := Nat.shiftRight arg 3
                let j := Nat.land arg 7
                Option.rec false (fun f =>
                  let k := listLenAux f 0
                  Bool.rec false
                    (let off := azGetNat m.fOff fi
                     let ac := Nat.add (Nat.add m.afBase off) j
                     let c := Nat.mul mult 1000000
                     Bool.rec
                       -- `kind ∈ {14..18}`
                       (Bool.rec
                         -- `kind ∈ {16..18}`
                         (Bool.rec
                           -- `kind ∈ {17, 18}`
                           (Bool.rec
                             -- `kind = 18` (`nontri_106`)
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
                             -- `kind = 17` (`quad_q4`)
                             (Bool.rec false
                               (let aP' := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))
                                let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 453000) (Nat.shiftLeft ac 6))
                                azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                  D mb mMask s3 aP' aN' (Nat.add tP c) (Nat.add tN (Nat.mul mult 453000))
                                  gp (Nat.add gn (Nat.mul mult 777000000000)))
                               (Nat.beq k 4))
                             (Nat.beq kind 17))
                           -- `kind = 16` (`quad_q3`)
                           (Bool.rec false
                             (let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))
                              let aP2 := Nat.add aP1 (Nat.shiftLeft (Nat.mul mult 757300) (Nat.shiftLeft ac 6))
                              azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                D mb mMask s3 aP2 aN (Nat.add (Nat.add tP c) (Nat.mul mult 757300)) tN
                                (Nat.add gp (Nat.mul mult 1433000000000)) gn)
                             (Nat.beq k 4))
                           (Nat.beq kind 16))
                         -- `kind ∈ {14, 15}`
                         (let v := azGetNat f j
                          let rc := Nat.add (Nat.add m.rfBase off) j
                          Bool.rec
                            -- `kind = 15` (`mcc_f_hi`)
                            (let chi := Bool.rec 1060169 638816 (Nat.beq k 3)
                             let rhs := Bool.rec 2120338000000 1277632000000 (Nat.beq k 3)
                             let cchi := Nat.mul mult chi
                             let aN' := Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft rc 6))
                             let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft ac 6))
                             let aP2 := Nat.add aP1 (Nat.shiftLeft cchi (Nat.shiftLeft (Nat.add m.yBase v) 6))
                             azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                               D mb mMask s3 aP2 aN' (Nat.add (Nat.add tP c) cchi) (Nat.add tN c)
                               (Nat.add gp (Nat.mul mult rhs)) gn)
                            -- `kind = 14` (`mcc_f_lo`)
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
                       -- `kind ∈ {9..13}`
                       (Bool.rec
                         -- `kind ∈ {12, 13}`
                         (Bool.rec false
                           (let v := azGetNat f j
                            let vn := azGetNat f (Nat.mod (Nat.add j 1) k)
                            let vp := azGetNat f (Nat.mod (Nat.add j (Nat.sub k 1)) k)
                            let e1 := Nat.add m.eBase (azEIdx v vn)
                            let e2 := Nat.add m.eBase (azEIdx v vp)
                            Bool.rec
                              -- `kind = 13` (`tri_107`)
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
                              -- `kind = 12` (`tri_112`)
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
                         -- `kind ∈ {9, 10, 11}`
                         (Bool.rec false
                           (let aP1 := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft fi 6))
                            Bool.rec
                              (Bool.rec
                                -- `kind = 11` (`tri_p3`)
                                (let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 507000) (Nat.shiftLeft ac 6))
                                 azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                   D mb mMask s3 aP1 aN' (Nat.add tP c) (Nat.add tN (Nat.mul mult 507000))
                                   gp (Nat.add gn (Nat.mul mult 724000000000)))
                                -- `kind = 10` (`tri_p2`)
                                (let aN' := Nat.add aN (Nat.shiftLeft (Nat.mul mult 259000) (Nat.shiftLeft ac 6))
                                 azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                                   D mb mMask s3 aP1 aN' (Nat.add tP c) (Nat.add tN (Nat.mul mult 259000))
                                   gp (Nat.add gn (Nat.mul mult 320000000000)))
                                (Nat.beq kind 10))
                              -- `kind = 9` (`tri_p1`)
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
               -- `kind ∈ {7, 8}`
               (Option.rec false (fun f =>
                  let k := listLenAux f 0
                  let off := azGetNat m.fOff arg
                  let c := Nat.mul mult 1000000
                  let rng := Nat.shiftLeft (Nat.mul c (azRep64 k)) (Nat.shiftLeft (Nat.add m.rfBase off) 6)
                  let tr := Nat.mul c k
                  Bool.rec
                    -- `kind = 8` (`tau_f_hi`)
                    (let aN' := Nat.add aN (Nat.shiftLeft c (Nat.shiftLeft arg 6))
                     azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                       D mb mMask s3 (Nat.add aP rng) aN' (Nat.add tP tr) (Nat.add tN c)
                       (Nat.add gp (Nat.mul mult (Nat.mul (Nat.sub k 2) 3692878000000))) gn)
                    -- `kind = 7` (`tau_f_lo`)
                    (let aP' := Nat.add aP (Nat.shiftLeft c (Nat.shiftLeft arg 6))
                     azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                       D mb mMask s3 aP' (Nat.add aN rng) (Nat.add tP c) (Nat.add tN tr)
                       gp (Nat.add gn (Nat.mul mult (Nat.mul (Nat.sub k 2) 3692879000000))))
                    (Nat.beq kind 7))
                  (azGetOpt P.finals arg))
               (Nat.ble kind 8))
             (Nat.ble kind 18))
           -- `kind ∈ {0..6}` (O(1) single-`Nat` packed masks!)
           (Bool.rec false
             (let c := Nat.mul mult 1000000
              Bool.rec
                -- `kind ∈ {4, 5, 6}`
                (Bool.rec
                  -- `kind ∈ {5, 6}`
                  (let hOcc := vCountHoles P arg
                   let vc := vCountFinals P arg
                   Bool.rec
                     -- `kind = 6` (`tq_excess`)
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
                     -- `kind = 5` (`tri_excess`)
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
                  -- `kind = 4` (`v_tau`)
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
                -- `kind ∈ {0, 1, 2, 3}`
                (let cnt := azGetCnt aC arg
                 Bool.rec false
                   (let fm := azGetSlice fM arg sF maskF
                    let hm := azGetSlice hM arg sH maskH
                    Bool.rec
                      -- `kind ∈ {2, 3}` (`rhazim_lo/hi`)
                      (let rm := Nat.add (Nat.shiftLeft fm (Nat.shiftLeft m.rfBase 6))
                                         (Nat.shiftLeft hm (Nat.shiftLeft m.rhBase 6))
                       Bool.rec
                         -- `kind = 3` (`rhazim_hi`)
                         (let aN' := Nat.add aN (Nat.mul c rm)
                          let tN' := Nat.add tN (Nat.mul c cnt)
                          let aP' := Nat.add aP
                            (Nat.shiftLeft (Nat.mul mult 2120330) (Nat.shiftLeft (Nat.add m.yBase arg) 6))
                          let tP' := Nat.add tP (Nat.mul mult 2120330)
                          azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                            D mb mMask s3 aP' aN' tP' tN' gp (Nat.add gn (Nat.mul mult 2042526000000)))
                         -- `kind = 2` (`rhazim_lo`)
                         (let aP' := Nat.add aP (Nat.mul c rm)
                          let tP' := Nat.add tP (Nat.mul c cnt)
                          let aN' := Nat.add aN
                            (Nat.shiftLeft (Nat.mul mult 2120329) (Nat.shiftLeft (Nat.add m.yBase arg) 6))
                          let tN' := Nat.add tN (Nat.mul mult 2120329)
                          azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                            D mb mMask s3 aP' aN' tP' tN' (Nat.add gp (Nat.mul mult 2042527000000)) gn)
                         (Nat.beq kind 2))
                      -- `kind ∈ {0, 1}` (`azim_lo/hi`)
                      (let am := Nat.add (Nat.shiftLeft fm (Nat.shiftLeft m.afBase 6))
                                         (Nat.shiftLeft hm (Nat.shiftLeft m.ahBase 6))
                       Bool.rec
                         -- `kind = 1` (`azim_hi`)
                         (azRunStreamFast fuel' P m sF maskF sH maskH sT maskT sTF maskTF fM hM aC tM tC triM triC tqM tqC
                           D mb mMask s3 aP (Nat.add aN (Nat.mul c am)) tP (Nat.add tN (Nat.mul c cnt))
                           gp (Nat.add gn (Nat.mul mult 6283186000000)))
                         -- `kind = 0` (`azim_lo`)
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

/-- Fast pure-`Init` kernel checker for `tag = 5, D = 0`, provably identical to `pruneAzimTauS7A`. -/
noncomputable def pruneAzimTauS7AFast (maxFace : Nat) (P : PeelState) (payload : Nat) : Bool :=
  let D := Nat.land payload 4294967295
  let r1 := Nat.shiftRight payload 32
  let mb := Nat.land r1 63
  let stream := Nat.shiftRight r1 6
  Bool.rec false
    (let m := azBuildMeta maxFace P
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
           fM hM aC tM tC triM triC tqM tqC D mb mMask stream 0 0 0 0 0 0)
    (Nat.blt 0 D && Nat.blt 0 mb && Nat.ble mb 32 && azValidState P)

end Kepler.Graphs.StaticCert
