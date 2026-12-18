/-
  Pure-Kernel Zero-Mathlib Specialized `StaticPeel` S7 Iso-DAG Checker Engine (`maxFace ≤ 6`)
  (`Kepler.Graphs.StaticCert.CheckerS7Kernel`).

  Kernel-specialized twin of `Kepler.Graphs.StaticCert.CheckerS7Spec`:
  - Reuses all shared raw primitives from `CheckerKernel.lean`
  - Zero `if`/`ite`/`dite`, zero `&&`/`||`, zero `HAdd`/`HMul`/`Nat.decEq`, zero `.match_1`
  - Direct `Bool.casesOn`/`List.casesOn`/`Option.casesOn`/`Nat.rec`/`List.rec` and `Prod.1`/`Prod.2`

  Proved sound against `CheckerS7Spec.checkPackedStaticDagS7Spec` in `SoundS7Kernel.lean`.
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticCert.CheckerS7Spec
public import Kepler.Graphs.StaticCert.CheckerKernel

@[expose] public section

namespace Kepler.Graphs.StaticCert

set_option maxRecDepth 2000000

/-! ## §1 Unboxed S7 Weight Tables & Pruners (Zero `Nat.decEq`, Zero `.match_1`) -/

noncomputable def effSplitMaxFaceS7K (maxFace fsq : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) maxFace
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) maxFace
        (Bool.rec (motive := fun _ => Nat)
          (Bool.rec (motive := fun _ => Nat) maxFace
            (Bool.rec (motive := fun _ => Nat) maxFace (nat_lit 5) (Nat.ble (nat_lit 15410) (Nat.add fsq (nat_lit 7120))))
            (Nat.ble (nat_lit 6) maxFace))
          (nat_lit 4)
          (Nat.ble (nat_lit 15410) (Nat.add fsq (nat_lit 4819))))
        (Nat.ble (nat_lit 5) maxFace))
      (nat_lit 3)
      (Nat.ble (nat_lit 15410) (Nat.add fsq (nat_lit 2058))))
    (Nat.ble (nat_lit 4) maxFace)

noncomputable def squanderVertexS7ExactK (t q r5 r6 : Nat) : Nat :=
  Bool.casesOn (Bool.casesOn (Nat.beq r5 0) false (Nat.beq r6 0))
    (let r := Nat.add r5 r6
     let deg := Nat.add (Nat.add t q) r
     Bool.casesOn (Nat.ble 3 deg) 15410
       (Bool.casesOn (Nat.ble deg 6) 15410
         (Bool.casesOn (Nat.beq deg 6)
           (let dflt := Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)
            Bool.casesOn (Nat.beq r6 0)
              (Bool.casesOn (Nat.beq r6 1)
                (Bool.casesOn (Nat.beq r6 2) dflt
                  (Bool.casesOn (Nat.beq r5 0) dflt
                    (Bool.casesOn (Nat.beq q 1) dflt (Bool.casesOn (Nat.beq t 2) dflt 15410))))
                (Bool.casesOn (Nat.beq r5 0)
                  (Bool.casesOn (Nat.beq r5 1) dflt
                    (Bool.casesOn (Nat.beq q 0)
                      (Bool.casesOn (Nat.beq q 1) dflt (Bool.casesOn (Nat.beq t 2) dflt 15410))
                      (Bool.casesOn (Nat.beq t 3) dflt 12714)))
                  (Bool.casesOn (Nat.beq q 0)
                    (Bool.casesOn (Nat.beq q 1)
                      (Bool.casesOn (Nat.beq q 2)
                        (Bool.casesOn (Nat.beq q 3) dflt (Bool.casesOn (Nat.beq t 1) dflt 15410))
                        (Bool.casesOn (Nat.beq t 2) dflt 14787))
                      (Bool.casesOn (Nat.beq t 3) dflt 10284))
                    (Bool.casesOn (Nat.beq t 4) (Bool.casesOn (Nat.beq t 2) dflt 8854) 7655))))
              (Bool.casesOn (Nat.beq r5 1)
                (Bool.casesOn (Nat.beq r5 2)
                  (Bool.casesOn (Nat.beq r5 3) dflt
                    (Bool.casesOn (Nat.beq q 0) dflt (Bool.casesOn (Nat.beq t 2) dflt 15410)))
                  (Bool.casesOn (Nat.beq q 0)
                    (Bool.casesOn (Nat.beq q 1) dflt (Bool.casesOn (Nat.beq t 2) dflt 14392))
                    (Bool.casesOn (Nat.beq t 3) (Bool.casesOn (Nat.beq t 2) dflt 9916) 11819)))
                (Bool.casesOn (Nat.beq q 0)
                  (Bool.casesOn (Nat.beq q 1)
                    (Bool.casesOn (Nat.beq q 2)
                      (Bool.casesOn (Nat.beq q 3) dflt
                        (Bool.casesOn (Nat.beq t 1) (Bool.casesOn (Nat.beq t 0) dflt 11555) 15410))
                      (Bool.casesOn (Nat.beq t 2) dflt 13466))
                    (Bool.casesOn (Nat.beq t 3) dflt 8963))
                  (Bool.casesOn (Nat.beq t 4) (Bool.casesOn (Nat.beq t 2) dflt 6553) 5915))))
           (Bool.casesOn (Nat.beq t 5) 15410
             (Bool.casesOn (Nat.beq q 0) 15410
               (Bool.casesOn (Nat.beq r5 1)
                 (Bool.casesOn (Nat.beq r5 0) 15410 (Bool.casesOn (Nat.beq r6 1) 15410 13415))
                 (Bool.casesOn (Nat.beq r6 0) 15410 12160)))))))
    (squanderVertexFastK t q)

noncomputable def minVWeightS7OpenK (effMaxFace t q r5 r6 minDeg : Nat) : Nat :=
  Bool.casesOn (Nat.beq r6 0)
    (Bool.casesOn (Nat.beq r6 1)
      (Bool.casesOn (Nat.beq r6 2) 15410
        (Bool.casesOn (Nat.beq r5 0) 15410
          (Bool.casesOn (Nat.beq q 0) 15410 (Bool.casesOn (Nat.ble minDeg 5) 15410 14240))))
      (Bool.casesOn (Nat.beq r5 0)
        (Bool.casesOn (Nat.beq r5 1) 15410
          (Bool.casesOn (Nat.beq q 0)
            (Bool.casesOn (Nat.beq q 1) 15410 (Bool.casesOn (Nat.ble minDeg 4) 15410 13997))
            (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 12714) 11939)))
        (Bool.casesOn (Nat.beq q 0)
          (Bool.casesOn (Nat.beq q 1)
            (Bool.casesOn (Nat.beq q 2)
              (Bool.casesOn (Nat.beq q 3) 15410
                (Bool.casesOn (Nat.beq minDeg 5) 15410 (Bool.casesOn (Nat.ble 4 effMaxFace) 15410 15352)))
              (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 14787) 11236))
            (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 10284) 9178))
          (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 13415 7655) 7120))))
    (Bool.casesOn (Nat.beq r5 0)
      (Bool.casesOn (Nat.beq r5 1)
        (Bool.casesOn (Nat.beq r5 2)
          (Bool.casesOn (Nat.beq r5 3) 15410
            (Bool.casesOn (Nat.beq q 0) 15410 (Bool.casesOn (Nat.ble minDeg 4) 15410 14457)))
          (Bool.casesOn (Nat.beq q 0)
            (Bool.casesOn (Nat.beq q 1)
              (Bool.casesOn (Nat.beq q 2) 15410 (Bool.casesOn (Nat.beq minDeg 5) 15410 13754))
              (Bool.casesOn (Nat.ble minDeg 4)
                (Bool.casesOn (Nat.beq minDeg 5) 15410 (Bool.casesOn (Nat.ble 4 effMaxFace) 14392 13754))
                11696))
            (Bool.casesOn (Nat.ble minDeg 3)
              (Bool.casesOn (Nat.beq minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 11819) 9916)
              9638)))
        (Bool.casesOn (Nat.beq q 0)
          (Bool.casesOn (Nat.beq q 1)
            (Bool.casesOn (Nat.beq q 2)
              (Bool.casesOn (Nat.beq q 3) 15410
                (Bool.casesOn (Nat.beq minDeg 5) 15410 (Bool.casesOn (Nat.ble 4 effMaxFace) 15410 13051)))
              (Bool.casesOn (Nat.ble minDeg 4)
                (Bool.casesOn (Nat.beq minDeg 5) 15410
                  (Bool.casesOn (Nat.beq t 0) 13466 (Bool.casesOn (Nat.ble 4 effMaxFace) 13466 13051)))
                8935))
            (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 8963) 6877))
          (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 12160 5915) 4819)))
      (Bool.casesOn (Nat.beq q 4) (minVWeightTQFastK q minDeg)
        (Bool.casesOn (Nat.beq t 0) 15410
          (Bool.casesOn (Nat.beq minDeg 5) 15410 (Bool.casesOn (Nat.ble 5 effMaxFace) 15410 13051)))))

noncomputable def tblLegVS7 : Nat := nat_lit 496918679411621891368464633190623961267632408703592869416878428318679857311145378984973760037167218437205863013078476612312080658789732708530514077805772740172194668483106864516894415223096523748787483752877563589079073988922241027668169395840475198560742583409067211826
noncomputable def tblTqOpenS7 : Nat := nat_lit 3549823656625767700545831416286957432035021001221391679095587960493829055391609589153800521056725825687748728225239523177576664291451687559168001876593604503721295921547

noncomputable def squanderVertexFastS7K (t q : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Nat.land (Nat.shiftRight tblLegVS7 (Nat.mul (nat_lit 14) (Nat.add (Nat.mul (nat_lit 8) t) q))) (nat_lit 16383))
    (nat_lit 15410)
    (Nat.ble (nat_lit 8) (Nat.add t q))

noncomputable def minVWeightTQFastS7K (q minDeg : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Nat.land (Nat.shiftRight tblTqOpenS7 (Nat.mul (nat_lit 14) (Nat.add (Nat.mul (nat_lit 8) q) minDeg))) (nat_lit 16383))
      (nat_lit 15410)
      (Nat.ble (nat_lit 8) minDeg))
    (nat_lit 15410)
    (Nat.ble (nat_lit 5) q)

noncomputable def minVertexWeightS7K (effMaxFace t q r5 r6 hOcc : Nat) : Nat :=
  let r := Nat.add r5 r6
  let minDeg := Nat.add (Nat.add (Nat.add t q) r) hOcc
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat)
          (minVWeightS7OpenK effMaxFace t q r5 r6 minDeg)
          (squanderVertexS7ExactK t q r5 r6)
          (Nat.beq hOcc (nat_lit 0)))
        (nat_lit 15410)
        (Nat.ble (nat_lit 7) minDeg))
      (Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat)
          (minVWeightTQFastS7K q minDeg)
          (Bool.rec (motive := fun _ => Nat) (nat_lit 15410)
            (Bool.rec (motive := fun _ => Nat) (nat_lit 15410)
              (Bool.rec (motive := fun _ => Nat) (nat_lit 15410) (nat_lit 13051) (Nat.ble (nat_lit 5) effMaxFace))
              (Nat.beq minDeg (nat_lit 5)))
            (Nat.beq t (nat_lit 0)))
          (Nat.beq q (nat_lit 4)))
        (squanderVertexFastS7K t q)
        (Nat.beq hOcc (nat_lit 0)))
      (Nat.beq r (nat_lit 0)))
    (nat_lit 15410)
    (Nat.ble (nat_lit 8) minDeg)

noncomputable def checkPruneKnownPfsqS7K (effMaxF fsq t q r5 r6 hOcc pfsq : Nat) : Bool :=
  Nat.ble (Nat.add (nat_lit 15410) pfsq) (Nat.add fsq (minVertexWeightS7K effMaxF t q r5 r6 hOcc))

noncomputable def checkPruneKnownS7K (effMaxF fsq t q r5 r6 hOcc : Nat) : Bool :=
  let pfsq := Nat.add (Nat.add (Nat.mul (nat_lit 2058) q) (Nat.mul (nat_lit 4819) r5)) (Nat.mul (nat_lit 7120) r6)
  checkPruneKnownPfsqS7K effMaxF fsq t q r5 r6 hOcc pfsq

noncomputable def triExcessS7K (t q r5 r6 : Nat) : Nat :=
  Bool.casesOn (Nat.beq q 0) 0
    (Bool.casesOn (Nat.beq (Nat.add r5 r6) 1) 0
      (Bool.casesOn (Nat.beq t 5)
        (Bool.casesOn (Nat.beq t 2) (Bool.casesOn (Nat.beq t 4) 0 535) 1734)
        6295))

noncomputable def tqExcessS7K (t q r5 r6 : Nat) : Nat :=
  let r := Nat.add r5 r6
  Bool.casesOn (Nat.beq r 1)
    (Bool.casesOn (Nat.beq r 2) 0
      (Bool.casesOn (Nat.beq t 2) 0 (Bool.casesOn (Nat.beq q 1) 0 2664)))
    (Bool.casesOn (Nat.beq t 3)
      (Bool.casesOn (Nat.beq t 2) 0 (Bool.casesOn (Nat.beq q 2) 0 7667))
      (Bool.casesOn (Nat.beq q 1) 0 3164))

noncomputable def pruneSingleVS7K (maxFace : Nat) (P : PeelState) (v : Nat) : Bool :=
  Bool.casesOn (Nat.ble P.nv v)
    (let r := singleVScanFinalsK v P.finals 0 0 0 0 0
     let fsq := r.1
     let t := r.2.1
     let q := r.2.2.1
     let r5 := r.2.2.2.1
     let r6 := r.2.2.2.2
     let effMaxF := effSplitMaxFaceS7K maxFace fsq
     let hOcc := vCountHolesAuxK v P.holes 0
     checkPruneKnownS7K effMaxF fsq t q r5 r6 hOcc)
    false

noncomputable def prunePairVS7K (maxFace : Nat) (P : PeelState) (u v : Nat) : Bool :=
  Bool.casesOn (Nat.ble P.nv u)
    (Bool.casesOn (Nat.ble P.nv v)
      (Bool.casesOn (Nat.beq u v)
        (Option.casesOn (pairVScanHolesK u v P.holes 0 0) false fun pH =>
          Option.casesOn (pairVScanFinalsK u v P.finals 0 0 0 0 0 0 0 0 0) false fun pF =>
            let hu := pH.1
            let hv := pH.2
            let fsq := pF.1
            let tu := pF.2.1
            let qu := pF.2.2.1
            let r5u := pF.2.2.2.1
            let r6u := pF.2.2.2.2.1
            let tv := pF.2.2.2.2.2.1
            let qv := pF.2.2.2.2.2.2.1
            let r5v := pF.2.2.2.2.2.2.2.1
            let r6v := pF.2.2.2.2.2.2.2.2
            let effMaxF := effSplitMaxFaceS7K maxFace fsq
            let wu := minVertexWeightS7K effMaxF tu qu r5u r6u hu
            let wv := minVertexWeightS7K effMaxF tv qv r5v r6v hv
            let pu := Nat.add (Nat.add (Nat.mul 2058 qu) (Nat.mul 4819 r5u)) (Nat.mul 7120 r6u)
            let pv := Nat.add (Nat.add (Nat.mul 2058 qv) (Nat.mul 4819 r5v)) (Nat.mul 7120 r6v)
            Nat.ble (Nat.add (Nat.add 15410 pu) pv) (Nat.add (Nat.add fsq wu) wv))
        false)
      false)
    false

/-! ## §2 Farkas GMP S7 Pruner -/

noncomputable def buildDualGmpS7K (ds : List (Nat × Nat × Nat)) :
    Nat → Nat → Nat → Nat × Nat × Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat × Nat × Nat)
    (fun y3 y4 yA => (y3, y4, yA))
    (fun d _ ih y3 y4 yA =>
      let kind := d.1
      let v := d.2.1
      let y := d.2.2
      let dy := Nat.shiftLeft y (Nat.mul 16 v)
      Bool.casesOn (Nat.beq kind 0)
        (Bool.casesOn (Nat.beq kind 1)
          (ih (Nat.add y3 dy) (Nat.add y4 dy) yA)
          (ih (Nat.add y3 dy) y4 yA))
        (ih (Nat.add y3 dy) (Nat.add y4 dy) (Nat.add yA dy))) ds

noncomputable def checkFinalsDualGmpS7K (D y3 y4 yA : Nat) (fs : List (List Nat)) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat)
    (fun acc => some acc)
    (fun f _ ih acc =>
      let fb := ih (Nat.add acc (Nat.mul D (squanderFaceFastK (listLenK f 0))))
      List.casesOn f fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (let cs := Nat.add (Nat.add (getDual16K y3 a) (getDual16K y3 b)) (getDual16K y3 c)
         Bool.casesOn (Nat.ble cs D) none (ih acc))
      fun d r4 =>
      List.casesOn r4
        (let cs := Nat.add (Nat.add (getDual16K y4 a) (getDual16K y4 b)) (Nat.add (getDual16K y4 c) (getDual16K y4 d))
         Bool.casesOn (Nat.ble cs D) none (ih (Nat.add acc (Nat.mul (Nat.sub D cs) 2058))))
      fun e r5 =>
      List.casesOn r5
        (let cs := Nat.add (Nat.add (Nat.add (getDual16K yA a) (getDual16K yA b)) (Nat.add (getDual16K yA c) (getDual16K yA d))) (getDual16K yA e)
         Bool.casesOn (Nat.ble cs D) none (ih (Nat.add acc (Nat.mul (Nat.sub D cs) 4819))))
      fun g r6 =>
      List.casesOn r6
        (let cs := Nat.add (Nat.add (Nat.add (getDual16K yA a) (getDual16K yA b)) (Nat.add (getDual16K yA c) (getDual16K yA d)))
          (Nat.add (getDual16K yA e) (getDual16K yA g))
         Bool.casesOn (Nat.ble cs D) none (ih (Nat.add acc (Nat.mul (Nat.sub D cs) 7120))))
      fun _ _ => fb) fs

noncomputable def dualSumOnHoleS7K (h : List Nat) (ds : List (Nat × Nat × Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun d _ ih acc =>
      Bool.casesOn (Nat.beq d.1 0) (ih acc)
        (Bool.casesOn (natContainsK d.2.1 h) (ih acc) (ih (Nat.add acc d.2.2)))) ds

noncomputable def checkHolesDualS7K (D : Nat) (duals : List (Nat × Nat × Nat)) (hs : List (List Nat)) : Bool :=
  List.rec (motive := fun _ => Bool)
    true
    (fun h _ ih => Bool.casesOn (Nat.ble (dualSumOnHoleS7K h duals 0) D) false ih) hs

noncomputable def sumDualRhsGmpS7K (effMaxF : Nat) (P : PeelState) (vc : Nat)
    (ds : List (Nat × Nat × Nat)) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat)
    (fun acc => some acc)
    (fun d _ ih acc =>
      let kind := d.1
      let v := d.2.1
      let y := d.2.2
      Bool.casesOn (Nat.ble P.nv v)
        (let x := Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535
         let t := Nat.land x 15
         let q := Nat.land (Nat.shiftRight x 4) 15
         let r5 := Nat.land (Nat.shiftRight x 8) 15
         let r6 := Nat.shiftRight x 12
         let h := vCountHolesAuxK v P.holes 0
         Bool.casesOn (Nat.beq kind 0)
           (Bool.casesOn (Nat.beq h 0) none
             (Bool.casesOn (Nat.beq kind 1)
               (Bool.casesOn (Nat.beq kind 2) none (ih (Nat.add acc (Nat.mul y (tqExcessS7K t q r5 r6)))))
               (ih (Nat.add acc (Nat.mul y (triExcessS7K t q r5 r6))))))
           (ih (Nat.add acc (Nat.mul y (minVertexWeightS7K effMaxF t q r5 r6 h)))))
        none) ds

noncomputable def pruneFarkasGmpS7K (maxFace : Nat) (P : PeelState) (D : Nat)
    (duals : List (Nat × Nat × Nat)) : Bool :=
  Bool.casesOn (Nat.beq D 0)
    (let sc := scanFinalsGmpK P.finals 0 0
     let fsq := sc.1
     let vc := sc.2
     let effMaxF := effSplitMaxFaceS7K maxFace fsq
     Option.casesOn (sumDualRhsGmpS7K effMaxF P vc duals 0) false fun rhs0 =>
       let ys := buildDualGmpS7K duals 0 0 0
       Option.casesOn (checkFinalsDualGmpS7K D ys.1 ys.2.1 ys.2.2 P.finals rhs0) false fun rhs =>
         Bool.casesOn (checkHolesDualS7K D duals P.holes) false (Nat.ble (Nat.mul 15410 D) rhs))
    false

/-! ## §3 S7 Unpackers, Pre-Pruning, & Main Loop -/

noncomputable def unpackMaskDualsS7K (fuel : Nat) : Nat → Nat → List (Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → List (Nat × Nat × Nat))
    (fun _ _ => [])
    (fun _ ih v mask =>
      Bool.casesOn (Nat.beq mask 0)
        (Bool.casesOn (Nat.beq (Nat.land mask 1) 1)
          (ih (Nat.add v 1) (Nat.shiftRight mask 1))
          ((0, v, 1) :: ih (Nat.add v 1) (Nat.shiftRight mask 1)))
        []) fuel

noncomputable def unpackSmallDualsS7K (fuel : Nat) : Nat → List (Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat × Nat))
    (fun _ => [])
    (fun _ ih code =>
      Bool.casesOn (Nat.beq code 0)
        (let e := Nat.land code 16383
         let vk := Nat.land e 63
         let y := Nat.shiftRight e 6
         (Nat.shiftRight vk 4, Nat.land vk 15, y) :: ih (Nat.shiftRight code 14))
        []) fuel

noncomputable def unpackLargeDualsS7K (fuel : Nat) : Nat → List (Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat × Nat))
    (fun _ => [])
    (fun _ ih code =>
      Bool.casesOn (Nat.beq code 0)
        (let e := Nat.land code 274877906943
         let vk := Nat.land e 63
         let y := Nat.shiftRight e 6
         (Nat.shiftRight vk 4, Nat.land vk 15, y) :: ih (Nat.shiftRight code 38))
        []) fuel

noncomputable def pushSpecsPrePrunedS7K (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 : Nat)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
     k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o : Bool)
    (sps : List PeelSpec) (st : List StaticDagFrame) : List StaticDagFrame :=
  List.rec (motive := fun _ => List StaticDagFrame)
    st
    (fun sp _ ih =>
      let info := specInfoK sp.contacts 1 0
      let lastCi := info.1
      let extraLen := info.2
      let k := Nat.add (Nat.add 2 extraLen) sp.pClose
      let c0Closed := Bool.casesOn (Nat.beq sp.pClose 0) false (Nat.beq m (Nat.add lastCi 1))
      let c1Open := specC1OpenK m sp
      let killed :=
        Bool.casesOn (Nat.beq k 3)
          (Bool.casesOn (Nat.beq k 4)
            (Bool.casesOn (Nat.beq k 5)
              (Bool.casesOn (Nat.beq k 6) false
                (Bool.casesOn (Bool.casesOn c0Closed k6_0o k6_0c) (Bool.casesOn c1Open k6_1c k6_1o) true))
              (Bool.casesOn (Bool.casesOn c0Closed k5_0o k5_0c) (Bool.casesOn c1Open k5_1c k5_1o) true))
            (Bool.casesOn (Bool.casesOn c0Closed k4_0o k4_0c) (Bool.casesOn c1Open k4_1c k4_1o) true))
          (Bool.casesOn (Bool.casesOn c0Closed k3_0o k3_0c) (Bool.casesOn c1Open k3_1c k3_1o) true)
      Bool.casesOn killed
        (let child := applyPeelSpecFastCK P C m holesRest c0 c1 sp
         List.casesOn child.holes
           (Bool.casesOn (Nat.ble child.nv 12)
             (Bool.casesOn (Nat.ble 16 child.nv) (StaticDagFrame.todo child :: ih) ih)
             ih)
           (fun _ _ => StaticDagFrame.todo child :: ih))
        ih) sps

noncomputable def checkPackedStaticStepS7K (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (w : Nat) (P : PeelState) (rest : List StaticDagFrame) (tbl : StaticCertMap)
    (cont : List StaticDagFrame → StaticCertMap → Bool) : Bool :=
  let tag := Nat.land w 7
  let body := Nat.shiftRight w 3
  Bool.casesOn (Nat.ble tag 3)
    (Bool.casesOn (Nat.ble tag 5)
      (Bool.casesOn (Nat.beq tag 6)
        (let mir := Nat.beq (Nat.land body 1) 1
         let archIdx := Nat.land (Nat.shiftRight body 1) 16383
         let r0 := Nat.shiftRight body 15
         let n4 := Nat.mul 4 P.nv
         let perm := unpackNibbles4K P.nv (Nat.land r0 (Nat.sub (Nat.shiftLeft 1 n4) 1))
         let r1 := Nat.shiftRight r0 n4
         let fmF := unpackBits5K (listLenK P.finals 0) r1
         Bool.casesOn (checkArchLeafK arch archDepth P archIdx perm fmF mir) false (cont rest tbl))
        (let mir := Nat.beq (Nat.land body 1) 1
         let slot := Nat.land (Nat.shiftRight body 1) 1048575
         Option.casesOn (mapGetAuxK 20 tbl slot) false fun target =>
           let r0 := Nat.shiftRight body 21
           let n4 := Nat.mul 4 P.nv
           let permBits := Nat.land r0 (Nat.sub (Nat.shiftLeft 1 n4) 1)
           let r1 := Nat.shiftRight r0 n4
           let nh := listLenK P.holes 0
           let nh4 := Nat.mul 4 nh
           let fmH := unpackNibbles4K nh (Nat.land r1 (Nat.sub (Nat.shiftLeft 1 nh4) 1))
           let r2 := Nat.shiftRight r1 nh4
           let fmF := unpackBits5K (listLenK P.finals 0) r2
           Bool.casesOn (checkPeelIsoBitsK P target permBits fmF fmH mir) false (cont rest tbl)))
      (Bool.casesOn (Nat.beq tag 4)
        (Bool.casesOn (pruneFarkasS7 maxFace P (Nat.land body 4294967295) (unpackLargeDualsS7K 32 (Nat.shiftRight body 32)))
          false (cont rest tbl))
        (Bool.casesOn (pruneFarkasGmpS7K maxFace P (Nat.land body 63) (unpackSmallDualsS7K 32 (Nat.shiftRight body 6)))
          false (cont rest tbl))))
    (Bool.casesOn (Nat.ble tag 1)
      (Bool.casesOn (Nat.beq tag 2)
        (Bool.casesOn (pruneFarkasGmpS7K maxFace P 1 (unpackMaskDualsS7K 16 0 body)) false (cont rest tbl))
        (let sub := Nat.land body 3
         let r := Nat.shiftRight body 2
         Bool.casesOn (Nat.beq sub 2)
           (Bool.casesOn (Nat.beq sub 3)
             (Bool.casesOn (Nat.beq sub 0)
               (List.casesOn P.holes
                 (Bool.casesOn (Nat.ble P.nv 12)
                   (Bool.casesOn (Nat.ble 16 P.nv) false (cont rest tbl))
                   (cont rest tbl))
                 (fun _ _ => false))
               (Bool.casesOn (Nat.ble 15410 (faceSqSumAuxK P.finals 0)) false (cont rest tbl)))
             (Bool.casesOn (prunePairVS7K maxFace P (Nat.land r 15) (Nat.land (Nat.shiftRight r 4) 15)) false (cont rest tbl)))
           (Bool.casesOn (pruneSingleVS7K maxFace P (Nat.land r 15)) false (cont rest tbl))))
      (Bool.casesOn (Nat.beq tag 0)
        (let holeIdx := Nat.land body 15
         let rot := Nat.land (Nat.shiftRight body 4) 15
         let slot := Nat.shiftRight body 8
         Bool.casesOn (Nat.ble (listLenK P.holes 0) holeIdx)
           (let h0 := Option.casesOn (listGetOptK P.holes holeIdx) [] (fun h => h)
            let C := rotateFastK h0 rot
            let m := listLenK C 0
            let c0 := natGetK C 0
            let c1 := natGetK C 1
            let holesRest := eraseIdxK P.holes holeIdx
            let sc := twoVScanFinalsK c0 c1 P.finals 0 0 0 0 0 0 0 0 0
            let fsqP := sc.1
            let t0 := sc.2.1
            let q0 := sc.2.2.1
            let r50 := sc.2.2.2.1
            let r60 := sc.2.2.2.2.1
            let t1 := sc.2.2.2.2.2.1
            let q1 := sc.2.2.2.2.2.2.1
            let r51 := sc.2.2.2.2.2.2.2.1
            let r61 := sc.2.2.2.2.2.2.2.2
            let effMaxF := effSplitMaxFaceS7K maxFace fsqP
            let c0Ok := Nat.ble (Nat.add c0 1) P.nv
            let c1Ok := Nat.ble (Nat.add c1 1) P.nv
            let hRest0 := vCountHolesAuxK c0 holesRest 0
            let hRest1 := vCountHolesAuxK c1 holesRest 0
            let k3_0c := Bool.casesOn c0Ok false (checkPruneKnownS7K effMaxF fsqP (Nat.add t0 1) q0 r50 r60 hRest0)
            let k3_0o := Bool.casesOn c0Ok false (checkPruneKnownS7K effMaxF fsqP (Nat.add t0 1) q0 r50 r60 (Nat.add hRest0 1))
            let k3_1c := Bool.casesOn c1Ok false (checkPruneKnownS7K effMaxF fsqP (Nat.add t1 1) q1 r51 r61 hRest1)
            let k3_1o := Bool.casesOn c1Ok false (checkPruneKnownS7K effMaxF fsqP (Nat.add t1 1) q1 r51 r61 (Nat.add hRest1 1))
            let k4 : Bool × Bool × Bool × Bool := Bool.casesOn (Nat.ble 4 effMaxF) (false, false, false, false)
              (let fsq4 := Nat.add fsqP 2058
               let eff4 := effSplitMaxFaceS7K maxFace fsq4
               (Bool.casesOn c0Ok false (checkPruneKnownS7K eff4 fsq4 t0 (Nat.add q0 1) r50 r60 hRest0),
                Bool.casesOn c0Ok false (checkPruneKnownS7K eff4 fsq4 t0 (Nat.add q0 1) r50 r60 (Nat.add hRest0 1)),
                Bool.casesOn c1Ok false (checkPruneKnownS7K eff4 fsq4 t1 (Nat.add q1 1) r51 r61 hRest1),
                Bool.casesOn c1Ok false (checkPruneKnownS7K eff4 fsq4 t1 (Nat.add q1 1) r51 r61 (Nat.add hRest1 1))))
            let k4_0c := k4.1
            let k4_0o := k4.2.1
            let k4_1c := k4.2.2.1
            let k4_1o := k4.2.2.2
            let k5 : Bool × Bool × Bool × Bool := Bool.casesOn (Nat.ble 5 effMaxF) (false, false, false, false)
              (let fsq5 := Nat.add fsqP 4819
               let eff5 := effSplitMaxFaceS7K maxFace fsq5
               (Bool.casesOn c0Ok false (checkPruneKnownS7K eff5 fsq5 t0 q0 (Nat.add r50 1) r60 hRest0),
                Bool.casesOn c0Ok false (checkPruneKnownS7K eff5 fsq5 t0 q0 (Nat.add r50 1) r60 (Nat.add hRest0 1)),
                Bool.casesOn c1Ok false (checkPruneKnownS7K eff5 fsq5 t1 q1 (Nat.add r51 1) r61 hRest1),
                Bool.casesOn c1Ok false (checkPruneKnownS7K eff5 fsq5 t1 q1 (Nat.add r51 1) r61 (Nat.add hRest1 1))))
            let k5_0c := k5.1
            let k5_0o := k5.2.1
            let k5_1c := k5.2.2.1
            let k5_1o := k5.2.2.2
            let k6 : Bool × Bool × Bool × Bool := Bool.casesOn (Nat.ble 6 effMaxF) (false, false, false, false)
              (let fsq6 := Nat.add fsqP 7120
               let eff6 := effSplitMaxFaceS7K maxFace fsq6
               (Bool.casesOn c0Ok false (checkPruneKnownS7K eff6 fsq6 t0 q0 r50 (Nat.add r60 1) hRest0),
                Bool.casesOn c0Ok false (checkPruneKnownS7K eff6 fsq6 t0 q0 r50 (Nat.add r60 1) (Nat.add hRest0 1)),
                Bool.casesOn c1Ok false (checkPruneKnownS7K eff6 fsq6 t1 q1 r51 (Nat.add r61 1) hRest1),
                Bool.casesOn c1Ok false (checkPruneKnownS7K eff6 fsq6 t1 q1 r51 (Nat.add r61 1) (Nat.add hRest1 1))))
            let k6_0c := k6.1
            let k6_0o := k6.2.1
            let k6_1c := k6.2.2.1
            let k6_1o := k6.2.2.2
            let both6 := Bool.casesOn (Bool.casesOn k6_0c false k6_0o) (Bool.casesOn k6_1c false k6_1o) true
            let eff1 := Bool.casesOn (Nat.beq effMaxF 6) effMaxF (Bool.casesOn both6 6 5)
            let both5 := Bool.casesOn (Bool.casesOn k5_0c false k5_0o) (Bool.casesOn k5_1c false k5_1o) true
            let eff2 := Bool.casesOn (Nat.beq eff1 5) eff1 (Bool.casesOn both5 5 4)
            let both4 := Bool.casesOn (Bool.casesOn k4_0c false k4_0o) (Bool.casesOn k4_1c false k4_1o) true
            let eff3 := Bool.casesOn (Nat.beq eff2 4) eff2 (Bool.casesOn both4 4 3)
            let both3 := Bool.casesOn (Bool.casesOn k3_0c false k3_0o) (Bool.casesOn k3_1c false k3_1o) true
            Bool.casesOn (Bool.casesOn (Nat.beq eff3 3) false both3)
              (let adj := buildAdjGmpK P.finals 0
               let specs := validSpecsGmpK eff3 15 P.nv adj C m eff3 1 2 0 []
               cont (pushSpecsPrePrunedS7K P C m holesRest c0 c1
                 k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
                 k5_0c k5_0o k5_1c k5_1o k6_0c k6_0o k6_1c k6_1o specs (.commit slot P :: rest)) tbl)
              (cont (.commit slot P :: rest) tbl))
           false)
        (let holeIdx := Nat.land body 15
         let rot := Nat.shiftRight body 4
         Bool.casesOn (Nat.ble (listLenK P.holes 0) holeIdx)
           (let effMaxF := effSplitMaxFaceS7K maxFace (faceSqSumAuxK P.finals 0)
            cont (pushTodos (staticPeelSuccsFast effMaxF 15 P holeIdx rot) rest) tbl)
           false)))

noncomputable def checkPackedStaticLoopS7K (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (ps : List Nat) : List StaticDagFrame → StaticCertMap → Bool :=
  List.rec (motive := fun _ => List StaticDagFrame → StaticCertMap → Bool)
    (fun st tbl =>
      List.casesOn (drainCommitsK st tbl).1 true (fun _ _ => false))
    (fun w _ ih st tbl =>
      List.casesOn st false fun fr rest =>
        StaticDagFrame.casesOn fr
          (fun P => checkPackedStaticStepS7K maxFace arch archDepth w P rest tbl ih)
          (fun slot P =>
            let dr := drainCommitsK rest (mapSetAuxK 20 tbl slot P)
            List.casesOn dr.1 false fun fr' rest' =>
              StaticDagFrame.casesOn fr'
                (fun Q => checkPackedStaticStepS7K maxFace arch archDepth w Q rest' dr.2 ih)
                (fun _ _ => false))) ps

noncomputable def checkPackedStaticDagS7K (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (seedEntries : List (Nat × PeelState)) (root : PeelState) (ps : List Nat) : Bool :=
  checkPackedStaticLoopS7K maxFace arch archDepth ps [.todo root] (mapOfListK seedEntries)

end Kepler.Graphs.StaticCert
