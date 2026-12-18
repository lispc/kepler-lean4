/-
  Pure-Kernel Zero-Mathlib Specialized `StaticPeel` Iso-DAG Checker Primitives & TQ Engine
  (`Kepler.Graphs.StaticCert.CheckerKernel`).

  Kernel-specialized twin of `Kepler.Graphs.StaticCert.CheckerSpec`:
  - Raw `List.rec`/`Nat.rec`/`Bool.casesOn`/`List.casesOn`/`Option.casesOn` (zero `ite`/`dite`/`brecOn`/`.match_1`)
  - Direct `Nat.add`/`Nat.mul`/`Nat.sub`/`Nat.shiftLeft`/`Nat.shiftRight`/`Nat.land`/`Nat.lor` (zero `HAdd`/`HMul`/`Nat.decEq`)
  - Direct `Prod.1`/`Prod.2` projections, unboxed vertex counts, head-filtered cyclic rotation check,
    and binary tag dispatch.

  Proved sound against `CheckerSpec.checkPackedStaticDagSpec` in `SoundKernel.lean`.
  ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticCert.CheckerSpec

@[expose] public section

namespace Kepler.Graphs.StaticCert

set_option maxRecDepth 2000000

/-! ## §1 Raw `List.rec` / `Nat.rec` / `Bool.casesOn` Primitives -/

noncomputable def listLenK {α : Type} (xs : List α) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun _ _ ih acc => ih (Nat.add acc 1)) xs

noncomputable def natGetK (xs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun _ => 0)
    (fun x _ ih n =>
      Bool.casesOn (Nat.beq n 0) (ih (Nat.sub n 1)) x) xs

noncomputable def listGetOptK {α : Type} (xs : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α)
    (fun _ => none)
    (fun x _ ih n =>
      Bool.casesOn (Nat.beq n 0) (ih (Nat.sub n 1)) (some x)) xs

noncomputable def natContainsK (x : Nat) (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool)
    false
    (fun y _ ih => Bool.casesOn (Nat.beq x y) ih true) xs

noncomputable def listEqNatK (xs : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun ys => List.casesOn ys true (fun _ _ => false))
    (fun x _ ih ys =>
      List.casesOn ys false (fun y ys' =>
        Bool.casesOn (Nat.beq x y) false (ih ys'))) xs

noncomputable def appendK {α : Type} (xs : List α) (ys : List α) : List α :=
  List.rec (motive := fun _ => List α)
    ys
    (fun x _ ih => x :: ih) xs

noncomputable def revAccK {α : Type} (xs : List α) : List α → List α :=
  List.rec (motive := fun _ => List α → List α)
    (fun acc => acc)
    (fun x _ ih acc => ih (x :: acc)) xs

noncomputable def revFastK (xs : List Nat) : List Nat :=
  List.casesOn xs [] fun a l1 =>
  List.casesOn l1 [a] fun b l2 =>
  List.casesOn l2 [b, a] fun c l3 =>
  List.casesOn l3 [c, b, a] fun d l4 =>
  List.casesOn l4 [d, c, b, a] fun e l5 =>
  List.casesOn l5 [e, d, c, b, a] fun f l6 =>
  List.casesOn l6 [f, e, d, c, b, a] fun _ _ => revAccK xs []

noncomputable def dropK {α : Type} (n : Nat) : List α → List α :=
  Nat.rec (motive := fun _ => List α → List α)
    (fun xs => xs)
    (fun _ ih xs => List.casesOn xs [] (fun _ xs' => ih xs')) n

noncomputable def takeK {α : Type} (n : Nat) : List α → List α :=
  Nat.rec (motive := fun _ => List α → List α)
    (fun _ => [])
    (fun _ ih xs => List.casesOn xs [] (fun x xs' => x :: ih xs')) n

noncomputable def eraseIdxK {α : Type} (xs : List α) : Nat → List α :=
  List.rec (motive := fun _ => Nat → List α)
    (fun _ => [])
    (fun x xs' ih n =>
      Bool.casesOn (Nat.beq n 0) (x :: ih (Nat.sub n 1)) xs') xs

noncomputable def rotateFastK (l : List Nat) (r : Nat) : List Nat :=
  List.casesOn l [] fun _ _ =>
    let m := listLenK l 0
    let k := Nat.mod r m
    Bool.casesOn (Nat.beq k 0) (appendK (dropK k l) (takeK k l)) l

noncomputable def natMinK (a b : Nat) : Nat :=
  Bool.casesOn (Nat.ble a b) b a

noncomputable def squanderFaceFastK (k : Nat) : Nat :=
  Bool.casesOn (Nat.beq k 3)
    (Bool.casesOn (Nat.beq k 4)
      (Bool.casesOn (Nat.beq k 5)
        (Bool.casesOn (Nat.beq k 6) 15410 7120)
        4819)
      2058)
    0

/-! ## §2 Archive Tree & CertMap (`Nat.rec` + Bit Shifts + `casesOn`) -/

noncomputable def archGetAtK (d : Nat) : ArchTree → Nat → Option (List (List Nat)) :=
  Nat.rec (motive := fun _ => ArchTree → Nat → Option (List (List Nat)))
    (fun t _ => ArchTree.casesOn t none (fun g => some g) (fun _ _ => none))
    (fun d ih t idx =>
      ArchTree.casesOn t none (fun _ => none) (fun l r =>
        let half := Nat.shiftLeft 1 d
        Bool.casesOn (Nat.ble half idx) (ih l idx) (ih r (Nat.sub idx half)))) d

noncomputable def mapGetAuxK (fuel : Nat) : StaticCertMap → Nat → Option PeelState :=
  Nat.rec (motive := fun _ => StaticCertMap → Nat → Option PeelState)
    (fun _ _ => none)
    (fun _ ih m k =>
      StaticCertMap.casesOn m none fun v l r =>
        Bool.casesOn (Nat.beq k 0)
          (let k' := Nat.shiftRight (Nat.sub k 1) 1
           Bool.casesOn (Nat.beq (Nat.land k 1) 1) (ih r k') (ih l k'))
          v) fuel

noncomputable def mapSetAuxK (fuel : Nat) : StaticCertMap → Nat → PeelState → StaticCertMap :=
  Nat.rec (motive := fun _ => StaticCertMap → Nat → PeelState → StaticCertMap)
    (fun m _ _ => m)
    (fun _ ih m k P =>
      StaticCertMap.casesOn m
        (Bool.casesOn (Nat.beq k 0)
          (let k' := Nat.shiftRight (Nat.sub k 1) 1
           Bool.casesOn (Nat.beq (Nat.land k 1) 1)
             (.node none .empty (ih .empty k' P))
             (.node none (ih .empty k' P) .empty))
          (.node (some P) .empty .empty))
        (fun v l r =>
          Bool.casesOn (Nat.beq k 0)
            (let k' := Nat.shiftRight (Nat.sub k 1) 1
             Bool.casesOn (Nat.beq (Nat.land k 1) 1)
               (.node v l (ih r k' P))
               (.node v (ih l k' P) r))
            (.node (some P) l r))) fuel

noncomputable def mapOfListK (xs : List (Nat × PeelState)) : StaticCertMap :=
  List.rec (motive := fun _ => StaticCertMap)
    .empty
    (fun p _ ih => mapSetAuxK 20 ih p.1 p.2) xs

noncomputable def drainCommitsK (st : List StaticDagFrame) :
    StaticCertMap → List StaticDagFrame × StaticCertMap :=
  List.rec (motive := fun _ => StaticCertMap → List StaticDagFrame × StaticCertMap)
    (fun tbl => ([], tbl))
    (fun fr rest ih tbl =>
      StaticDagFrame.casesOn fr
        (fun _ => (fr :: rest, tbl))
        (fun slot P => ih (mapSetAuxK 20 tbl slot P))) st

/-! ## §3 Adjacency, Valid Specs, & Peel Application -/

noncomputable def buildAdjGmpK (fs : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun m => m)
    (fun f _ ih m =>
      List.casesOn f (ih m) fun a f1 =>
      List.casesOn f1 (ih m) fun b f2 =>
      List.casesOn f2 (ih m) fun c f3 =>
      List.casesOn f3
        (let e1 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) a))
         let e2 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) c)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) b))
         let e3 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) a)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) c))
         ih (Nat.lor m (Nat.lor e1 (Nat.lor e2 e3))))
      fun d f4 =>
      List.casesOn f4
        (let e1 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) a))
         let e2 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) c)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) b))
         let e3 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) d)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 d) c))
         let e4 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 d) a)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) d))
         ih (Nat.lor m (Nat.lor (Nat.lor e1 e2) (Nat.lor e3 e4))))
      fun e f5 =>
      List.casesOn f5
        (let e1 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) a))
         let e2 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) c)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) b))
         let e3 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) d)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 d) c))
         let e4 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 d) e)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 e) d))
         let e5 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 e) a)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) e))
         ih (Nat.lor m (Nat.lor (Nat.lor e1 e2) (Nat.lor e3 (Nat.lor e4 e5)))))
      fun g f6 =>
      List.casesOn f6
        (let e1 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) a))
         let e2 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 b) c)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) b))
         let e3 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 c) d)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 d) c))
         let e4 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 d) e)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 e) d))
         let e5 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 e) g)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 g) e))
         let e6 := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 g) a)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) g))
         ih (Nat.lor m (Nat.lor (Nat.lor e1 e2) (Nat.lor (Nat.lor e3 e4) (Nat.lor e5 e6)))))
      fun _ _ => ih m) fs

@[inline] def hasEdgeGmpK (adj u v : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight adj (Nat.add (Nat.mul 16 u) v)) 1) 1

noncomputable def prependContactK (c : Nat × Nat) (sps : List PeelSpec) (tail : List PeelSpec) : List PeelSpec :=
  List.rec (motive := fun _ => List PeelSpec)
    tail
    (fun sp _ ih => ⟨c :: sp.contacts, sp.pClose⟩ :: ih) sps

noncomputable def closeLoopGmpK (adj : Nat) (C : List Nat) (m lastCi : Nat) (count : Nat) :
    Nat → List PeelSpec → List PeelSpec :=
  Nat.rec (motive := fun _ => Nat → List PeelSpec → List PeelSpec)
    (fun _ acc => acc)
    (fun _ ih p acc =>
      let tail := ih (Nat.add p 1) acc
      Bool.casesOn (Nat.beq p 0)
        (⟨[], p⟩ :: tail)
        (Bool.casesOn (Nat.ble m (Nat.add lastCi 1))
          (Bool.casesOn (hasEdgeGmpK adj (natGetK C lastCi) (natGetK C 0))
            (⟨[], p⟩ :: tail)
            tail)
          (⟨[], p⟩ :: tail))) count

noncomputable def contPLoopGmpK (adj : Nat) (C : List Nat) (lastCi nextCi curLen curFresh : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) (count : Nat) :
    Nat → List PeelSpec → List PeelSpec :=
  Nat.rec (motive := fun _ => Nat → List PeelSpec → List PeelSpec)
    (fun _ tail => tail)
    (fun _ ih p tail =>
      let tail1 := ih (Nat.add p 1) tail
      Bool.casesOn (Nat.beq p 0)
        (let subs := rec nextCi (Nat.add (Nat.add curLen p) 1) (Nat.add curFresh p) []
         prependContactK (nextCi, p) subs tail1)
        (Bool.casesOn (Nat.ble nextCi (Nat.add lastCi 1))
          (Bool.casesOn (hasEdgeGmpK adj (natGetK C lastCi) (natGetK C nextCi))
            (let subs := rec nextCi (Nat.add curLen 1) curFresh []
             prependContactK (nextCi, 0) subs tail1)
            tail1)
          (let subs := rec nextCi (Nat.add curLen 1) curFresh []
           prependContactK (nextCi, 0) subs tail1))) count

noncomputable def contCiLoopGmpK (adj : Nat) (C : List Nat) (lastCi curLen curFresh maxP2 : Nat)
    (rec : Nat → Nat → Nat → List PeelSpec → List PeelSpec) (count : Nat) :
    Nat → List PeelSpec → List PeelSpec :=
  Nat.rec (motive := fun _ => Nat → List PeelSpec → List PeelSpec)
    (fun _ tail => tail)
    (fun _ ih nextCi tail =>
      let tail1 := ih (Nat.add nextCi 1) tail
      contPLoopGmpK adj C lastCi nextCi curLen curFresh rec (Nat.add maxP2 1) 0 tail1) count

noncomputable def validSpecsGmpK (maxFace maxVerts nv adj : Nat) (C : List Nat) (m : Nat) (fuel : Nat) :
    Nat → Nat → Nat → List PeelSpec → List PeelSpec :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List PeelSpec → List PeelSpec)
    (fun _ _ _ tail => tail)
    (fun _ ih lastCi curLen curFresh tail =>
      let tail1 :=
        Bool.casesOn (Nat.ble (Nat.add curLen 1) maxFace) tail
          (Bool.casesOn (Nat.ble (Nat.add nv curFresh) maxVerts) tail
            (let next0 := Nat.add lastCi 1
             Bool.casesOn (Nat.ble m next0)
               (let remF2 := Nat.sub maxFace (Nat.add curLen 1)
                let remV2 := Nat.sub maxVerts (Nat.add nv curFresh)
                let maxP2 := natMinK remF2 remV2
                contCiLoopGmpK adj C lastCi curLen curFresh maxP2 ih (Nat.sub m next0) next0 tail)
               tail))
      Bool.casesOn (Nat.ble curLen maxFace) tail1
        (Bool.casesOn (Nat.ble (Nat.add nv curFresh) maxVerts) tail1
          (let minP := Bool.casesOn (Nat.ble 3 curLen) (Nat.sub 3 curLen) 0
           let remF := Nat.sub maxFace curLen
           let remV := Nat.sub maxVerts (Nat.add nv curFresh)
           let maxP := natMinK remF remV
           Bool.casesOn (Nat.ble minP maxP) tail1
             (closeLoopGmpK adj C m lastCi (Nat.add (Nat.sub maxP minP) 1) minP tail1)))) fuel

noncomputable def freshRangeK (count : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat)
    (fun _ => [])
    (fun _ ih start => start :: ih (Nat.add start 1)) count

noncomputable def freshRangeRevK (count : Nat) : Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat)
    (fun _ acc => acc)
    (fun _ ih start acc => ih (Nat.add start 1) (start :: acc)) count

noncomputable def arcSliceK (C : List Nat) (iStart iEnd : Nat) : List Nat :=
  let ext := List.casesOn C [] (fun a _ => appendK C [a])
  takeK (Nat.add (Nat.sub iEnd iStart) 1) (dropK iStart ext)

noncomputable def applyContactsK (C : List Nat) (cs : List (Nat × Nat)) :
    Nat → Nat → List Nat → List (List Nat) → (Nat × Nat × List Nat × List (List Nat)) :=
  List.rec (motive := fun _ => Nat → Nat → List Nat → List (List Nat) → (Nat × Nat × List Nat × List (List Nat)))
    (fun lastCi nextV faceAcc holesAcc => (lastCi, nextV, faceAcc, holesAcc))
    (fun pair _ ih lastCi nextV faceAcc holesAcc =>
      let nextCi := pair.1
      let p := pair.2
      let fresh := freshRangeK p nextV
      let faceAcc' := appendK (appendK faceAcc fresh) [natGetK C nextCi]
      let holesAcc' :=
        Bool.casesOn (Nat.beq p 0)
          (appendK holesAcc [appendK (arcSliceK C lastCi nextCi) (freshRangeRevK p nextV [])])
          (Bool.casesOn (Nat.beq nextCi (Nat.add lastCi 1))
            (appendK holesAcc [arcSliceK C lastCi nextCi])
            holesAcc)
      ih nextCi (Nat.add nextV p) faceAcc' holesAcc') cs

noncomputable def applyPeelSpecFastCK (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 : Nat) (sp : PeelSpec) : PeelState :=
  let r := applyContactsK C sp.contacts 1 P.nv [c0, c1] []
  let lastCi := r.1
  let nextV := r.2.1
  let faceAcc := r.2.2.1
  let holesAcc := r.2.2.2
  let freshClose := freshRangeK sp.pClose nextV
  let newFace := appendK faceAcc freshClose
  let subHoles :=
    Bool.casesOn (Nat.beq sp.pClose 0)
      (appendK holesAcc [appendK (arcSliceK C lastCi m) (freshRangeRevK sp.pClose nextV [])])
      (Bool.casesOn (Nat.beq m (Nat.add lastCi 1))
        (appendK holesAcc [arcSliceK C lastCi m])
        holesAcc)
  { nv := Nat.add nextV sp.pClose
    finals := newFace :: P.finals
    holes := appendK holesRest subHoles }

/-! ## §4 Permutation, Rotation & Isomorphism Checkers -/

noncomputable def natNodupMaskLtK (bound : Nat) (xs : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool)
    (fun _ => true)
    (fun x _ ih mask =>
      Bool.casesOn (Nat.ble bound x)
        (let b := Nat.shiftLeft 1 x
         Bool.casesOn (Nat.beq (Nat.land mask b) 0) false (ih (Nat.add mask b)))
        false) xs

noncomputable def isPermOfRangeK (xs : List Nat) (n : Nat) : Bool :=
  Bool.casesOn (Nat.beq (listLenK xs 0) n) false (natNodupMaskLtK n xs 0)

noncomputable def listNodupNatK (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool)
    true
    (fun x xs' ih => Bool.casesOn (natContainsK x xs') ih false) xs

noncomputable def isRotEqScanK (a0 : Nat) (a b : List Nat) (suf : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool)
    (fun _ => false)
    (fun x suf' ih k =>
      Bool.casesOn (Nat.beq a0 x)
        (ih (Nat.add k 1))
        (Bool.casesOn (listEqNatK a (appendK (x :: suf') (takeK k b))) (ih (Nat.add k 1)) true)) suf

noncomputable def isRotEqK (a b : List Nat) : Bool :=
  List.casesOn a
    (List.casesOn b true (fun _ _ => false))
    (fun a0 _ =>
      Bool.casesOn (Nat.beq (listLenK a 0) (listLenK b 0)) false (isRotEqScanK a0 a b b 0))

noncomputable def isRotEq3K (a b c x y z : Nat) : Bool :=
  Bool.casesOn (Nat.beq a x)
    (Bool.casesOn (Nat.beq a y)
      (Bool.casesOn (Nat.beq a z) false (Bool.casesOn (Nat.beq b x) false (Nat.beq c y)))
      (Bool.casesOn (Nat.beq b z) false (Nat.beq c x)))
    (Bool.casesOn (Nat.beq b y) false (Nat.beq c z))

noncomputable def isRotEq4K (a b c d x y z w : Nat) : Bool :=
  Bool.casesOn (Nat.beq a x)
    (Bool.casesOn (Nat.beq a y)
      (Bool.casesOn (Nat.beq a z)
        (Bool.casesOn (Nat.beq a w) false
          (Bool.casesOn (Nat.beq b x) false (Bool.casesOn (Nat.beq c y) false (Nat.beq d z))))
        (Bool.casesOn (Nat.beq b w) false (Bool.casesOn (Nat.beq c x) false (Nat.beq d y))))
      (Bool.casesOn (Nat.beq b z) false (Bool.casesOn (Nat.beq c w) false (Nat.beq d x))))
    (Bool.casesOn (Nat.beq b y) false (Bool.casesOn (Nat.beq c z) false (Nat.beq d w)))

noncomputable def isRotEq5K (a b c d e x y z w u : Nat) : Bool :=
  Bool.casesOn (Nat.beq a x)
    (Bool.casesOn (Nat.beq a y)
      (Bool.casesOn (Nat.beq a z)
        (Bool.casesOn (Nat.beq a w)
          (Bool.casesOn (Nat.beq a u) false
            (Bool.casesOn (Nat.beq b x) false (Bool.casesOn (Nat.beq c y) false (Bool.casesOn (Nat.beq d z) false (Nat.beq e w)))))
          (Bool.casesOn (Nat.beq b u) false (Bool.casesOn (Nat.beq c x) false (Bool.casesOn (Nat.beq d y) false (Nat.beq e z)))))
        (Bool.casesOn (Nat.beq b w) false (Bool.casesOn (Nat.beq c u) false (Bool.casesOn (Nat.beq d x) false (Nat.beq e y)))))
      (Bool.casesOn (Nat.beq b z) false (Bool.casesOn (Nat.beq c w) false (Bool.casesOn (Nat.beq d u) false (Nat.beq e x)))))
    (Bool.casesOn (Nat.beq b y) false (Bool.casesOn (Nat.beq c z) false (Bool.casesOn (Nat.beq d w) false (Nat.beq e u))))

noncomputable def isRotEq6K (a b c d e g x y z w u q : Nat) : Bool :=
  Bool.casesOn (Nat.beq a x)
    (Bool.casesOn (Nat.beq a y)
      (Bool.casesOn (Nat.beq a z)
        (Bool.casesOn (Nat.beq a w)
          (Bool.casesOn (Nat.beq a u)
            (Bool.casesOn (Nat.beq a q) false
              (Bool.casesOn (Nat.beq b x) false (Bool.casesOn (Nat.beq c y) false (Bool.casesOn (Nat.beq d z) false (Bool.casesOn (Nat.beq e w) false (Nat.beq g u))))))
            (Bool.casesOn (Nat.beq b q) false (Bool.casesOn (Nat.beq c x) false (Bool.casesOn (Nat.beq d y) false (Bool.casesOn (Nat.beq e z) false (Nat.beq g w))))))
          (Bool.casesOn (Nat.beq b u) false (Bool.casesOn (Nat.beq c q) false (Bool.casesOn (Nat.beq d x) false (Bool.casesOn (Nat.beq e y) false (Nat.beq g z))))))
        (Bool.casesOn (Nat.beq b w) false (Bool.casesOn (Nat.beq c u) false (Bool.casesOn (Nat.beq d q) false (Bool.casesOn (Nat.beq e x) false (Nat.beq g y))))))
      (Bool.casesOn (Nat.beq b z) false (Bool.casesOn (Nat.beq c w) false (Bool.casesOn (Nat.beq d u) false (Bool.casesOn (Nat.beq e q) false (Nat.beq g x))))))
    (Bool.casesOn (Nat.beq b y) false (Bool.casesOn (Nat.beq c z) false (Bool.casesOn (Nat.beq d w) false (Bool.casesOn (Nat.beq e u) false (Nat.beq g q)))))

noncomputable def isRotEqFastK (l1 l2 : List Nat) : Bool :=
  List.casesOn l1 (isRotEqK l1 l2) fun a r1 =>
  List.casesOn r1 (isRotEqK l1 l2) fun b r2 =>
  List.casesOn r2 (isRotEqK l1 l2) fun c r3 =>
  List.casesOn r3
    (List.casesOn l2 false fun x s1 =>
     List.casesOn s1 false fun y s2 =>
     List.casesOn s2 false fun z s3 =>
     List.casesOn s3 (isRotEq3K a b c x y z) fun _ _ => false)
  fun d r4 =>
  List.casesOn r4
    (List.casesOn l2 false fun x s1 =>
     List.casesOn s1 false fun y s2 =>
     List.casesOn s2 false fun z s3 =>
     List.casesOn s3 false fun w s4 =>
     List.casesOn s4 (isRotEq4K a b c d x y z w) fun _ _ => false)
  fun e r5 =>
  List.casesOn r5
    (List.casesOn l2 false fun x s1 =>
     List.casesOn s1 false fun y s2 =>
     List.casesOn s2 false fun z s3 =>
     List.casesOn s3 false fun w s4 =>
     List.casesOn s4 false fun u s5 =>
     List.casesOn s5 (isRotEq5K a b c d e x y z w u) fun _ _ => false)
  fun g r6 =>
  List.casesOn r6
    (List.casesOn l2 false fun x s1 =>
     List.casesOn s1 false fun y s2 =>
     List.casesOn s2 false fun z s3 =>
     List.casesOn s3 false fun w s4 =>
     List.casesOn s4 false fun u s5 =>
     List.casesOn s5 false fun q s6 =>
     List.casesOn s6 (isRotEq6K a b c d e g x y z w u q) fun _ _ => false)
  fun _ _ => isRotEqK l1 l2

@[inline] def permBitsGetK (permBits v : Nat) : Nat :=
  Nat.land (Nat.shiftRight permBits (Nat.mul 4 v)) 15

noncomputable def isPermBitsK (bound : Nat) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun _ _ => true)
    (fun _ ih mask code =>
      let x := Nat.land code 15
      Bool.casesOn (Nat.ble bound x)
        (let b := Nat.shiftLeft 1 x
         Bool.casesOn (Nat.beq (Nat.land mask b) 0) false
           (ih (Nat.add mask b) (Nat.shiftRight code 4)))
        false) n

noncomputable def mapPermBitsRecK (permBits : Nat) (vs : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat)
    []
    (fun v _ ih => permBitsGetK permBits v :: ih) vs

noncomputable def mapPermBitsK (permBits : Nat) (xs : List Nat) : List Nat :=
  List.casesOn xs [] fun a r1 =>
  List.casesOn r1 (mapPermBitsRecK permBits xs) fun b r2 =>
  List.casesOn r2 (mapPermBitsRecK permBits xs) fun c r3 =>
  List.casesOn r3
    [permBitsGetK permBits a, permBitsGetK permBits b, permBitsGetK permBits c]
  fun d r4 =>
  List.casesOn r4
    [permBitsGetK permBits a, permBitsGetK permBits b, permBitsGetK permBits c, permBitsGetK permBits d]
  fun e r5 =>
  List.casesOn r5
    [permBitsGetK permBits a, permBitsGetK permBits b, permBitsGetK permBits c, permBitsGetK permBits d, permBitsGetK permBits e]
  fun g r6 =>
  List.casesOn r6
    [permBitsGetK permBits a, permBitsGetK permBits b, permBitsGetK permBits c, permBitsGetK permBits d, permBitsGetK permBits e, permBitsGetK permBits g]
  fun _ _ => mapPermBitsRecK permBits xs

noncomputable def checkFacesMapBitsK (permBits : Nat) (fs₂ : List (List Nat)) (mir : Bool)
    (fs₁ : List (List Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun idxs => List.casesOn idxs true (fun _ _ => false))
    (fun f₁ _ ih idxs =>
      List.casesOn idxs false fun idx restIdx =>
        Option.casesOn (listGetOptK fs₂ idx) false fun f₂ =>
          let target := Bool.casesOn mir f₂ (revFastK f₂)
          Bool.casesOn (isRotEqFastK (mapPermBitsK permBits f₁) target) false (ih restIdx)) fs₁

noncomputable def checkPeelIsoBitsK (P₁ P₂ : PeelState) (permBits : Nat) (fmF fmH : List Nat) (mir : Bool) : Bool :=
  Bool.casesOn (Nat.beq P₁.nv P₂.nv) false
    (Bool.casesOn (isPermBitsK P₁.nv P₁.nv 0 permBits) false
      (let nf := listLenK P₁.finals 0
       Bool.casesOn (Nat.beq nf (listLenK P₂.finals 0)) false
         (Bool.casesOn (isPermOfRangeK fmF nf) false
           (let nh := listLenK P₁.holes 0
            Bool.casesOn (Nat.beq nh (listLenK P₂.holes 0)) false
              (Bool.casesOn (isPermOfRangeK fmH nh) false
                (Bool.casesOn (checkFacesMapBitsK permBits P₂.finals mir P₁.finals fmF) false
                  (checkFacesMapBitsK permBits P₂.holes mir P₁.holes fmH)))))))

noncomputable def mapNatGetK (perm : List Nat) (vs : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat)
    []
    (fun v _ ih => natGetK perm v :: ih) vs

noncomputable def checkFacesMapK (perm : List Nat) (fs₂ : List (List Nat)) (mir : Bool)
    (fs₁ : List (List Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun idxs => List.casesOn idxs true (fun _ _ => false))
    (fun f₁ _ ih idxs =>
      List.casesOn idxs false fun idx restIdx =>
        Option.casesOn (listGetOptK fs₂ idx) false fun f₂ =>
          let target := Bool.casesOn mir f₂ (revFastK f₂)
          Bool.casesOn (isRotEqFastK (mapNatGetK perm f₁) target) false (ih restIdx)) fs₁

noncomputable def checkArchLeafK (arch : ArchTree) (archDepth : Nat) (P : PeelState)
    (archIdx : Nat) (perm fmF : List Nat) (mir : Bool) : Bool :=
  List.casesOn P.holes
    (Option.casesOn (archGetAtK archDepth arch archIdx) false fun a =>
      Bool.casesOn (Nat.beq (listLenK perm 0) P.nv) false
        (Bool.casesOn (listNodupNatK perm) false
          (let nf := listLenK P.finals 0
           Bool.casesOn (Nat.beq nf (listLenK a 0)) false
             (Bool.casesOn (isPermOfRangeK fmF nf) false
               (checkFacesMapK perm a mir P.finals fmF)))))
    (fun _ _ => false)

/-! ## §5 Shared Unboxed Scans Over Finals & Holes -/

noncomputable def vCountHolesAuxK (v : Nat) (hs : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun h _ ih acc =>
      let fb := Bool.casesOn (natContainsK v h) (ih acc) (ih (Nat.add acc 1))
      List.casesOn h fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (Bool.casesOn (Nat.beq v a)
          (Bool.casesOn (Nat.beq v b)
            (Bool.casesOn (Nat.beq v c) (ih acc) (ih (Nat.add acc 1)))
            (ih (Nat.add acc 1)))
          (ih (Nat.add acc 1)))
      fun d r4 =>
      List.casesOn r4
        (Bool.casesOn (Nat.beq v a)
          (Bool.casesOn (Nat.beq v b)
            (Bool.casesOn (Nat.beq v c)
              (Bool.casesOn (Nat.beq v d) (ih acc) (ih (Nat.add acc 1)))
              (ih (Nat.add acc 1)))
            (ih (Nat.add acc 1)))
          (ih (Nat.add acc 1)))
      fun e r5 =>
      List.casesOn r5
        (Bool.casesOn (Nat.beq v a)
          (Bool.casesOn (Nat.beq v b)
            (Bool.casesOn (Nat.beq v c)
              (Bool.casesOn (Nat.beq v d)
                (Bool.casesOn (Nat.beq v e) (ih acc) (ih (Nat.add acc 1)))
                (ih (Nat.add acc 1)))
              (ih (Nat.add acc 1)))
            (ih (Nat.add acc 1)))
          (ih (Nat.add acc 1)))
      fun g r6 =>
      List.casesOn r6
        (Bool.casesOn (Nat.beq v a)
          (Bool.casesOn (Nat.beq v b)
            (Bool.casesOn (Nat.beq v c)
              (Bool.casesOn (Nat.beq v d)
                (Bool.casesOn (Nat.beq v e)
                  (Bool.casesOn (Nat.beq v g) (ih acc) (ih (Nat.add acc 1)))
                  (ih (Nat.add acc 1)))
                (ih (Nat.add acc 1)))
              (ih (Nat.add acc 1)))
            (ih (Nat.add acc 1)))
          (ih (Nat.add acc 1)))
      fun _ _ => fb) hs

noncomputable def faceSqSumAuxK (fs : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun f _ ih acc =>
      let fb := ih (Nat.add acc (squanderFaceFastK (listLenK f 0)))
      List.casesOn f fb fun _ r1 =>
      List.casesOn r1 fb fun _ r2 =>
      List.casesOn r2 fb fun _ r3 =>
      List.casesOn r3 (ih acc) fun _ r4 =>
      List.casesOn r4 (ih (Nat.add acc 2058)) fun _ r5 =>
      List.casesOn r5 (ih (Nat.add acc 4819)) fun _ r6 =>
      List.casesOn r6 (ih (Nat.add acc 7120)) fun _ _ => fb) fs

noncomputable def singleVScanFinalsK (v : Nat) (fs : List (List Nat)) :
    Nat → Nat → Nat → Nat → Nat → (Nat × Nat × Nat × Nat × Nat) :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → (Nat × Nat × Nat × Nat × Nat))
    (fun fsq t q r5 r6 => (fsq, t, q, r5, r6))
    (fun f _ ih fsq t q r5 r6 =>
      let fb :=
        let k := listLenK f 0
        let fsq' := Nat.add fsq (squanderFaceFastK k)
        Bool.casesOn (natContainsK v f) (ih fsq' t q r5 r6)
          (Bool.casesOn (Nat.beq k 3)
            (Bool.casesOn (Nat.beq k 4)
              (Bool.casesOn (Nat.beq k 5)
                (Bool.casesOn (Nat.beq k 6) (ih fsq' t q r5 r6) (ih fsq' t q r5 (Nat.add r6 1)))
                (ih fsq' t q (Nat.add r5 1) r6))
              (ih fsq' t (Nat.add q 1) r5 r6))
            (ih fsq' (Nat.add t 1) q r5 r6))
      List.casesOn f fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (Bool.casesOn (Nat.beq v a)
          (Bool.casesOn (Nat.beq v b)
            (Bool.casesOn (Nat.beq v c) (ih fsq t q r5 r6) (ih fsq (Nat.add t 1) q r5 r6))
            (ih fsq (Nat.add t 1) q r5 r6))
          (ih fsq (Nat.add t 1) q r5 r6))
      fun d r4 =>
      List.casesOn r4
        (let fsq' := Nat.add fsq 2058
         Bool.casesOn (Nat.beq v a)
           (Bool.casesOn (Nat.beq v b)
             (Bool.casesOn (Nat.beq v c)
               (Bool.casesOn (Nat.beq v d) (ih fsq' t q r5 r6) (ih fsq' t (Nat.add q 1) r5 r6))
               (ih fsq' t (Nat.add q 1) r5 r6))
             (ih fsq' t (Nat.add q 1) r5 r6))
           (ih fsq' t (Nat.add q 1) r5 r6))
      fun e r5l =>
      List.casesOn r5l
        (let fsq' := Nat.add fsq 4819
         Bool.casesOn (Nat.beq v a)
           (Bool.casesOn (Nat.beq v b)
             (Bool.casesOn (Nat.beq v c)
               (Bool.casesOn (Nat.beq v d)
                 (Bool.casesOn (Nat.beq v e) (ih fsq' t q r5 r6) (ih fsq' t q (Nat.add r5 1) r6))
                 (ih fsq' t q (Nat.add r5 1) r6))
               (ih fsq' t q (Nat.add r5 1) r6))
             (ih fsq' t q (Nat.add r5 1) r6))
           (ih fsq' t q (Nat.add r5 1) r6))
      fun g r6l =>
      List.casesOn r6l
        (let fsq' := Nat.add fsq 7120
         Bool.casesOn (Nat.beq v a)
           (Bool.casesOn (Nat.beq v b)
             (Bool.casesOn (Nat.beq v c)
               (Bool.casesOn (Nat.beq v d)
                 (Bool.casesOn (Nat.beq v e)
                   (Bool.casesOn (Nat.beq v g) (ih fsq' t q r5 r6) (ih fsq' t q r5 (Nat.add r6 1)))
                   (ih fsq' t q r5 (Nat.add r6 1)))
                 (ih fsq' t q r5 (Nat.add r6 1)))
               (ih fsq' t q r5 (Nat.add r6 1)))
             (ih fsq' t q r5 (Nat.add r6 1)))
           (ih fsq' t q r5 (Nat.add r6 1)))
      fun _ _ => fb) fs

noncomputable def twoVScanFinalsK (u v : Nat) (fs : List (List Nat)) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  List.rec (motive := fun _ =>
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (fun fsq tu qu r5u r6u tv qv r5v r6v => (fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v))
    (fun f _ ih fsq tu qu r5u r6u tv qv r5v r6v =>
      let fb :=
        let k := listLenK f 0
        let fsq' := Nat.add fsq (squanderFaceFastK k)
        let bu := natContainsK u f
        let bv := natContainsK v f
        let tu' := Bool.casesOn bu tu (Bool.casesOn (Nat.beq k 3) tu (Nat.add tu 1))
        let qu' := Bool.casesOn bu qu (Bool.casesOn (Nat.beq k 4) qu (Nat.add qu 1))
        let r5u' := Bool.casesOn bu r5u (Bool.casesOn (Nat.beq k 5) r5u (Nat.add r5u 1))
        let r6u' := Bool.casesOn bu r6u (Bool.casesOn (Nat.beq k 6) r6u (Nat.add r6u 1))
        let tv' := Bool.casesOn bv tv (Bool.casesOn (Nat.beq k 3) tv (Nat.add tv 1))
        let qv' := Bool.casesOn bv qv (Bool.casesOn (Nat.beq k 4) qv (Nat.add qv 1))
        let r5v' := Bool.casesOn bv r5v (Bool.casesOn (Nat.beq k 5) r5v (Nat.add r5v 1))
        let r6v' := Bool.casesOn bv r6v (Bool.casesOn (Nat.beq k 6) r6v (Nat.add r6v 1))
        ih fsq' tu' qu' r5u' r6u' tv' qv' r5v' r6v'
      List.casesOn f fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (let tu' := Bool.casesOn (Nat.beq u a) (Bool.casesOn (Nat.beq u b) (Bool.casesOn (Nat.beq u c) tu (Nat.add tu 1)) (Nat.add tu 1)) (Nat.add tu 1)
         let tv' := Bool.casesOn (Nat.beq v a) (Bool.casesOn (Nat.beq v b) (Bool.casesOn (Nat.beq v c) tv (Nat.add tv 1)) (Nat.add tv 1)) (Nat.add tv 1)
         ih fsq tu' qu r5u r6u tv' qv r5v r6v)
      fun d r4 =>
      List.casesOn r4
        (let qu' := Bool.casesOn (Nat.beq u a) (Bool.casesOn (Nat.beq u b) (Bool.casesOn (Nat.beq u c) (Bool.casesOn (Nat.beq u d) qu (Nat.add qu 1)) (Nat.add qu 1)) (Nat.add qu 1)) (Nat.add qu 1)
         let qv' := Bool.casesOn (Nat.beq v a) (Bool.casesOn (Nat.beq v b) (Bool.casesOn (Nat.beq v c) (Bool.casesOn (Nat.beq v d) qv (Nat.add qv 1)) (Nat.add qv 1)) (Nat.add qv 1)) (Nat.add qv 1)
         ih (Nat.add fsq 2058) tu qu' r5u r6u tv qv' r5v r6v)
      fun e r5l =>
      List.casesOn r5l
        (let r5u' := Bool.casesOn (Nat.beq u a) (Bool.casesOn (Nat.beq u b) (Bool.casesOn (Nat.beq u c) (Bool.casesOn (Nat.beq u d) (Bool.casesOn (Nat.beq u e) r5u (Nat.add r5u 1)) (Nat.add r5u 1)) (Nat.add r5u 1)) (Nat.add r5u 1)) (Nat.add r5u 1)
         let r5v' := Bool.casesOn (Nat.beq v a) (Bool.casesOn (Nat.beq v b) (Bool.casesOn (Nat.beq v c) (Bool.casesOn (Nat.beq v d) (Bool.casesOn (Nat.beq v e) r5v (Nat.add r5v 1)) (Nat.add r5v 1)) (Nat.add r5v 1)) (Nat.add r5v 1)) (Nat.add r5v 1)
         ih (Nat.add fsq 4819) tu qu r5u' r6u tv qv r5v' r6v)
      fun g r6l =>
      List.casesOn r6l
        (let r6u' := Bool.casesOn (Nat.beq u a) (Bool.casesOn (Nat.beq u b) (Bool.casesOn (Nat.beq u c) (Bool.casesOn (Nat.beq u d) (Bool.casesOn (Nat.beq u e) (Bool.casesOn (Nat.beq u g) r6u (Nat.add r6u 1)) (Nat.add r6u 1)) (Nat.add r6u 1)) (Nat.add r6u 1)) (Nat.add r6u 1)) (Nat.add r6u 1)
         let r6v' := Bool.casesOn (Nat.beq v a) (Bool.casesOn (Nat.beq v b) (Bool.casesOn (Nat.beq v c) (Bool.casesOn (Nat.beq v d) (Bool.casesOn (Nat.beq v e) (Bool.casesOn (Nat.beq v g) r6v (Nat.add r6v 1)) (Nat.add r6v 1)) (Nat.add r6v 1)) (Nat.add r6v 1)) (Nat.add r6v 1)) (Nat.add r6v 1)
         ih (Nat.add fsq 7120) tu qu r5u r6u' tv qv r5v r6v')
      fun _ _ => fb) fs

noncomputable def pairVScanHolesK (u v : Nat) (hs : List (List Nat)) : Nat → Nat → Option (Nat × Nat) :=
  List.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat))
    (fun hu hv => some (hu, hv))
    (fun h _ ih hu hv =>
      Bool.casesOn (natContainsK u h)
        (Bool.casesOn (natContainsK v h) (ih hu hv) (ih hu (Nat.add hv 1)))
        (Bool.casesOn (natContainsK v h) (ih (Nat.add hu 1) hv) none)) hs

noncomputable def pairVScanFinalsK (u v : Nat) (fs : List (List Nat)) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  List.rec (motive := fun _ =>
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))
    (fun fsq tu qu r5u r6u tv qv r5v r6v => some (fsq, tu, qu, r5u, r6u, tv, qv, r5v, r6v))
    (fun f _ ih fsq tu qu r5u r6u tv qv r5v r6v =>
      let hu := natContainsK u f
      let hv := natContainsK v f
      Bool.casesOn hu
        (Bool.casesOn hv
          (let fb := ih (Nat.add fsq (squanderFaceFastK (listLenK f 0))) tu qu r5u r6u tv qv r5v r6v
           List.casesOn f fb fun _ r1 =>
           List.casesOn r1 fb fun _ r2 =>
           List.casesOn r2 fb fun _ r3 =>
           List.casesOn r3 (ih fsq tu qu r5u r6u tv qv r5v r6v) fun _ r4 =>
           List.casesOn r4 (ih (Nat.add fsq 2058) tu qu r5u r6u tv qv r5v r6v) fun _ r5 =>
           List.casesOn r5 (ih (Nat.add fsq 4819) tu qu r5u r6u tv qv r5v r6v) fun _ r6 =>
           List.casesOn r6 (ih (Nat.add fsq 7120) tu qu r5u r6u tv qv r5v r6v) fun _ _ => fb)
          (let fb :=
             let k := listLenK f 0
             let fsq' := Nat.add fsq (squanderFaceFastK k)
             Bool.casesOn (Nat.beq k 3)
               (Bool.casesOn (Nat.beq k 4)
                 (Bool.casesOn (Nat.beq k 5)
                   (Bool.casesOn (Nat.beq k 6) (ih fsq' tu qu r5u r6u tv qv r5v r6v) (ih fsq' tu qu r5u r6u tv qv r5v (Nat.add r6v 1)))
                   (ih fsq' tu qu r5u r6u tv qv (Nat.add r5v 1) r6v))
                 (ih fsq' tu qu r5u r6u tv (Nat.add qv 1) r5v r6v))
               (ih fsq' tu qu r5u r6u (Nat.add tv 1) qv r5v r6v)
           List.casesOn f fb fun _ r1 =>
           List.casesOn r1 fb fun _ r2 =>
           List.casesOn r2 fb fun _ r3 =>
           List.casesOn r3 (ih fsq tu qu r5u r6u (Nat.add tv 1) qv r5v r6v) fun _ r4 =>
           List.casesOn r4 (ih (Nat.add fsq 2058) tu qu r5u r6u tv (Nat.add qv 1) r5v r6v) fun _ r5 =>
           List.casesOn r5 (ih (Nat.add fsq 4819) tu qu r5u r6u tv qv (Nat.add r5v 1) r6v) fun _ r6 =>
           List.casesOn r6 (ih (Nat.add fsq 7120) tu qu r5u r6u tv qv r5v (Nat.add r6v 1)) fun _ _ => fb))
        (Bool.casesOn hv
          (let fb :=
             let k := listLenK f 0
             let fsq' := Nat.add fsq (squanderFaceFastK k)
             Bool.casesOn (Nat.beq k 3)
               (Bool.casesOn (Nat.beq k 4)
                 (Bool.casesOn (Nat.beq k 5)
                   (Bool.casesOn (Nat.beq k 6) (ih fsq' tu qu r5u r6u tv qv r5v r6v) (ih fsq' tu qu r5u (Nat.add r6u 1) tv qv r5v r6v))
                   (ih fsq' tu qu (Nat.add r5u 1) r6u tv qv r5v r6v))
                 (ih fsq' tu (Nat.add qu 1) r5u r6u tv qv r5v r6v))
               (ih fsq' (Nat.add tu 1) qu r5u r6u tv qv r5v r6v)
           List.casesOn f fb fun _ r1 =>
           List.casesOn r1 fb fun _ r2 =>
           List.casesOn r2 fb fun _ r3 =>
           List.casesOn r3 (ih fsq (Nat.add tu 1) qu r5u r6u tv qv r5v r6v) fun _ r4 =>
           List.casesOn r4 (ih (Nat.add fsq 2058) tu (Nat.add qu 1) r5u r6u tv qv r5v r6v) fun _ r5 =>
           List.casesOn r5 (ih (Nat.add fsq 4819) tu qu (Nat.add r5u 1) r6u tv qv r5v r6v) fun _ r6 =>
           List.casesOn r6 (ih (Nat.add fsq 7120) tu qu r5u (Nat.add r6u 1) tv qv r5v r6v) fun _ _ => fb)
          none)) fs

noncomputable def scanFinalsGmpK (fs : List (List Nat)) : Nat → Nat → Nat × Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat × Nat)
    (fun fsq acc => (fsq, acc))
    (fun f _ ih fsq acc =>
      let fb := ih (Nat.add fsq (squanderFaceFastK (listLenK f 0))) acc
      List.casesOn f fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (ih fsq (Nat.add (Nat.add (Nat.add acc (Nat.shiftLeft 1 (Nat.mul 16 a)))
          (Nat.shiftLeft 1 (Nat.mul 16 b))) (Nat.shiftLeft 1 (Nat.mul 16 c))))
      fun d r4 =>
      List.casesOn r4
        (let s := Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 a)) (Nat.shiftLeft 1 (Nat.mul 16 b)))
          (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 c)) (Nat.shiftLeft 1 (Nat.mul 16 d)))
         ih (Nat.add fsq 2058) (Nat.add acc (Nat.shiftLeft s 4)))
      fun e r5 =>
      List.casesOn r5
        (let s := Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 a)) (Nat.shiftLeft 1 (Nat.mul 16 b)))
          (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 c)) (Nat.shiftLeft 1 (Nat.mul 16 d)))
            (Nat.shiftLeft 1 (Nat.mul 16 e)))
         ih (Nat.add fsq 4819) (Nat.add acc (Nat.shiftLeft s 8)))
      fun g r6 =>
      List.casesOn r6
        (let s := Nat.add (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 a)) (Nat.shiftLeft 1 (Nat.mul 16 b)))
            (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 c)) (Nat.shiftLeft 1 (Nat.mul 16 d))))
          (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 e)) (Nat.shiftLeft 1 (Nat.mul 16 g)))
         ih (Nat.add fsq 7120) (Nat.add acc (Nat.shiftLeft s 12)))
      fun _ _ => fb) fs

@[inline] def getDual16K (tbl v : Nat) : Nat :=
  Nat.land (Nat.shiftRight tbl (Nat.mul 16 v)) 65535

noncomputable def unpackNibbles4K (n : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat)
    (fun _ => [])
    (fun _ ih code => Nat.land code 15 :: ih (Nat.shiftRight code 4)) n

noncomputable def unpackBits5K (n : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat)
    (fun _ => [])
    (fun _ ih code => Nat.land code 31 :: ih (Nat.shiftRight code 5)) n

noncomputable def specInfoK (cs : List (Nat × Nat)) : Nat → Nat → Nat × Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat × Nat)
    (fun lastCi acc => (lastCi, acc))
    (fun p _ ih _ acc => ih p.1 (Nat.add (Nat.add acc p.2) 1)) cs

noncomputable def specC1OpenK (m : Nat) (sp : PeelSpec) : Bool :=
  List.casesOn sp.contacts
    (Bool.casesOn (Nat.beq sp.pClose 0) true (Bool.casesOn (Nat.beq m 2) true false))
    (fun p _ => Bool.casesOn (Nat.beq p.1 2) true (Bool.casesOn (Nat.beq p.2 0) true false))

/-! ## §6 TQ (`maxFace ≤ 4`) Weights, Pruners, & Main Loop -/

noncomputable def squanderVertexFastK (t q : Nat) : Nat :=
  Bool.casesOn (Nat.beq q 0)
    (Bool.casesOn (Nat.beq q 1)
      (Bool.casesOn (Nat.beq q 2)
        (Bool.casesOn (Nat.beq q 3)
          (Bool.casesOn (Nat.beq q 4) 15410 (Bool.casesOn (Nat.beq t 0) 15410 9696))
          (Bool.casesOn (Nat.beq t 1)
            (Bool.casesOn (Nat.beq t 0) (Bool.casesOn (Nat.beq t 2) 15410 12846) 6177)
            6176))
        (Bool.casesOn (Nat.beq t 2)
          (Bool.casesOn (Nat.beq t 3) (Bool.casesOn (Nat.beq t 1) 15410 6557) 8165)
          4116))
      (Bool.casesOn (Nat.beq t 3)
        (Bool.casesOn (Nat.beq t 4)
          (Bool.casesOn (Nat.beq t 2) (Bool.casesOn (Nat.beq t 5) 15410 11354) 7967)
          3655)
        3106))
    (Bool.casesOn (Nat.beq t 5)
      (Bool.casesOn (Nat.beq t 4)
        (Bool.casesOn (Nat.beq t 6) (Bool.casesOn (Nat.beq t 7) 15410 14493) 6854)
        3466)
      395)

noncomputable def squanderVertexS7FastK (t q r5 r6 : Nat) : Nat :=
  Bool.casesOn (Nat.beq r5 0) (squanderVertexS7Fast t q r5 r6)
    (Bool.casesOn (Nat.beq r6 0) (squanderVertexS7Fast t q r5 r6) (squanderVertexFastK t q))

noncomputable def minVWeightTQFastK (q minDeg : Nat) : Nat :=
  Bool.casesOn (Nat.beq q 0)
    (Bool.casesOn (Nat.beq q 1)
      (Bool.casesOn (Nat.beq q 2)
        (Bool.casesOn (Nat.beq q 3)
          15410
          (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 12846) 6176))
        (Bool.casesOn (Nat.ble minDeg 4) (Bool.casesOn (Nat.beq minDeg 5) 15410 8165) 4116))
      (Bool.casesOn (Nat.ble minDeg 4)
        (Bool.casesOn (Nat.beq minDeg 5) (Bool.casesOn (Nat.beq minDeg 6) 15410 11354) 3655)
        3106))
    (Bool.casesOn (Nat.ble minDeg 5) (Bool.casesOn (Nat.beq minDeg 6) 14493 6854) 395)

noncomputable def minVertexWeightK (maxFace t q r5 r6 hOcc : Nat) (noMoreQuads : Bool) : Nat :=
  let deg0 := Nat.add (Nat.add (Nat.add t q) r5) r6
  let minDeg := Nat.add deg0 hOcc
  Bool.casesOn (Nat.ble 8 minDeg)
    (Bool.casesOn (Nat.beq hOcc 0)
      (Bool.casesOn (Nat.ble maxFace 4)
        (minVertexWeight maxFace ⟨t, q, r5, r6⟩ hOcc noMoreQuads)
        (Bool.casesOn (Nat.beq r5 0)
          (minVertexWeight maxFace ⟨t, q, r5, r6⟩ hOcc noMoreQuads)
          (Bool.casesOn (Nat.beq r6 0)
            (minVertexWeight maxFace ⟨t, q, r5, r6⟩ hOcc noMoreQuads)
            (minVWeightTQFastK q minDeg))))
      (squanderVertexS7FastK t q r5 r6))
    15410

noncomputable def checkPruneKnownK (maxFace fsq t q r5 r6 hOcc : Nat) : Bool :=
  let noMoreQuads := Nat.ble 15410 (Nat.add fsq 2058)
  let minW := minVertexWeightK maxFace t q r5 r6 hOcc noMoreQuads
  let pfsq := Nat.add (Nat.add (Nat.mul 2058 q) (Nat.mul 4819 r5)) (Nat.mul 7120 r6)
  Nat.ble (Nat.add 15410 pfsq) (Nat.add fsq minW)

noncomputable def pruneSingleVK (maxFace : Nat) (P : PeelState) (v : Nat) : Bool :=
  Bool.casesOn (Nat.ble P.nv v)
    (let r := singleVScanFinalsK v P.finals 0 0 0 0 0
     let fsq := r.1
     let t := r.2.1
     let q := r.2.2.1
     let r5 := r.2.2.2.1
     let r6 := r.2.2.2.2
     let hOcc := vCountHolesAuxK v P.holes 0
     checkPruneKnownK maxFace fsq t q r5 r6 hOcc)
    false

noncomputable def prunePairVK (maxFace : Nat) (P : PeelState) (u v : Nat) : Bool :=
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
            let nmq := Nat.ble 15410 (Nat.add fsq 2058)
            let wu := minVertexWeightK maxFace tu qu r5u r6u hu nmq
            let wv := minVertexWeightK maxFace tv qv r5v r6v hv nmq
            let pu := Nat.add (Nat.add (Nat.mul 2058 qu) (Nat.mul 4819 r5u)) (Nat.mul 7120 r6u)
            let pv := Nat.add (Nat.add (Nat.mul 2058 qv) (Nat.mul 4819 r5v)) (Nat.mul 7120 r6v)
            Nat.ble (Nat.add (Nat.add 15410 pu) pv) (Nat.add (Nat.add fsq wu) wv))
        false)
      false)
    false

noncomputable def buildDualGmpTQK (ds : List (Nat × Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun yA => yA)
    (fun d _ ih yA => ih (Nat.add yA (Nat.shiftLeft d.2 (Nat.mul 16 d.1)))) ds

noncomputable def checkFinalsDualGmpTQK (D yA : Nat) (fs : List (List Nat)) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat)
    (fun acc => some acc)
    (fun f _ ih acc =>
      let fb := ih (Nat.add acc (Nat.mul D (squanderFaceFastK (listLenK f 0))))
      List.casesOn f fb fun a r1 =>
      List.casesOn r1 fb fun b r2 =>
      List.casesOn r2 fb fun c r3 =>
      List.casesOn r3
        (let cs := Nat.add (Nat.add (getDual16K yA a) (getDual16K yA b)) (getDual16K yA c)
         Bool.casesOn (Nat.ble cs D) none (ih acc))
      fun d r4 =>
      List.casesOn r4
        (let cs := Nat.add (Nat.add (getDual16K yA a) (getDual16K yA b)) (Nat.add (getDual16K yA c) (getDual16K yA d))
         Bool.casesOn (Nat.ble cs D) none (ih (Nat.add acc (Nat.mul (Nat.sub D cs) 2058))))
      fun _ _ => fb) fs

noncomputable def dualSumOnListK (l : List Nat) (ds : List (Nat × Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat)
    (fun acc => acc)
    (fun d _ ih acc =>
      Bool.casesOn (natContainsK d.1 l) (ih acc) (ih (Nat.add acc d.2))) ds

noncomputable def checkHolesDualK (D : Nat) (duals : List (Nat × Nat)) (hs : List (List Nat)) : Bool :=
  List.rec (motive := fun _ => Bool)
    true
    (fun h _ ih =>
      Bool.casesOn (Nat.ble (dualSumOnListK h duals 0) D) false ih) hs

noncomputable def sumDualRhsGmpTQK (maxFace : Nat) (P : PeelState) (noMoreQuads : Bool) (vc : Nat)
    (ds : List (Nat × Nat)) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat)
    (fun acc => some acc)
    (fun d _ ih acc =>
      let v := d.1
      let y := d.2
      Bool.casesOn (Nat.ble P.nv v)
        (let x := Nat.land (Nat.shiftRight vc (Nat.mul 16 v)) 65535
         let t := Nat.land x 15
         let q := Nat.land (Nat.shiftRight x 4) 15
         let r5 := Nat.land (Nat.shiftRight x 8) 15
         let r6 := Nat.shiftRight x 12
         let h := vCountHolesAuxK v P.holes 0
         let wv := minVertexWeightK maxFace t q r5 r6 h noMoreQuads
         ih (Nat.add acc (Nat.mul y wv)))
        none) ds

noncomputable def pruneFarkasGmpTQK (maxFace : Nat) (P : PeelState) (D : Nat)
    (duals : List (Nat × Nat)) : Bool :=
  Bool.casesOn (Nat.beq D 0)
    (let sc := scanFinalsGmpK P.finals 0 0
     let fsq := sc.1
     let vc := sc.2
     let noMoreQuads := Nat.ble 15410 (Nat.add fsq 2058)
     Option.casesOn (sumDualRhsGmpTQK maxFace P noMoreQuads vc duals 0) false fun rhs0 =>
       let yA := buildDualGmpTQK duals 0
       Option.casesOn (checkFinalsDualGmpTQK D yA P.finals rhs0) false fun rhs =>
         Bool.casesOn (checkHolesDualK D duals P.holes) false (Nat.ble (Nat.mul 15410 D) rhs))
    false

noncomputable def unpackMaskDualsK (fuel : Nat) : Nat → Nat → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → List (Nat × Nat))
    (fun _ _ => [])
    (fun _ ih v mask =>
      Bool.casesOn (Nat.beq mask 0)
        (Bool.casesOn (Nat.beq (Nat.land mask 1) 1)
          (ih (Nat.add v 1) (Nat.shiftRight mask 1))
          ((v, 1) :: ih (Nat.add v 1) (Nat.shiftRight mask 1)))
        []) fuel

noncomputable def unpackSmallDualsK (fuel : Nat) : Nat → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat))
    (fun _ => [])
    (fun _ ih code =>
      Bool.casesOn (Nat.beq code 0)
        (let e := Nat.land code 4095
         (Nat.land e 15, Nat.shiftRight e 4) :: ih (Nat.shiftRight code 12))
        []) fuel

noncomputable def unpackLargeDualsK (fuel : Nat) : Nat → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat))
    (fun _ => [])
    (fun _ ih code =>
      Bool.casesOn (Nat.beq code 0)
        (let e := Nat.land code 68719476735
         (Nat.land e 15, Nat.shiftRight e 4) :: ih (Nat.shiftRight code 36))
        []) fuel

noncomputable def pushSpecsPrePrunedK (P : PeelState) (C : List Nat) (m : Nat)
    (holesRest : List (List Nat)) (c0 c1 : Nat)
    (k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o : Bool)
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
          (Bool.casesOn (Nat.beq k 4) false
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

noncomputable def checkPackedStaticStepK (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (w : Nat) (P : PeelState) (rest : List StaticDagFrame) (tbl : StaticCertMap)
    (cont : List StaticDagFrame → StaticCertMap → Bool) : Bool :=
  let tag := Nat.land w 7
  let body := Nat.shiftRight w 3
  Bool.casesOn (Nat.ble tag 3)
    (Bool.casesOn (Nat.ble tag 5)
      (Bool.casesOn (Nat.beq tag 6)
        (let mir := Nat.beq (Nat.land body 1) 1
         let archIdx := Nat.land (Nat.shiftRight body 1) 4095
         let r0 := Nat.shiftRight body 13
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
        (Bool.casesOn (pruneFarkas maxFace P (Nat.land body 4294967295) (unpackLargeDualsK 16 (Nat.shiftRight body 32)))
          false (cont rest tbl))
        (Bool.casesOn (pruneFarkasGmpTQK maxFace P (Nat.land body 63) (unpackSmallDualsK 16 (Nat.shiftRight body 6)))
          false (cont rest tbl))))
    (Bool.casesOn (Nat.ble tag 1)
      (Bool.casesOn (Nat.beq tag 2)
        (Bool.casesOn (pruneFarkasGmpTQK maxFace P 1 (unpackMaskDualsK 16 0 body)) false (cont rest tbl))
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
             (Bool.casesOn (prunePairVK maxFace P (Nat.land r 15) (Nat.land (Nat.shiftRight r 4) 15)) false (cont rest tbl)))
           (Bool.casesOn (pruneSingleVK maxFace P (Nat.land r 15)) false (cont rest tbl))))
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
            let effMaxF := Bool.casesOn (Nat.ble 4 maxFace) maxFace
              (Bool.casesOn (Nat.ble 15410 (Nat.add fsqP 2058)) maxFace 3)
            let c0Ok := Nat.ble (Nat.add c0 1) P.nv
            let c1Ok := Nat.ble (Nat.add c1 1) P.nv
            let hRest0 := vCountHolesAuxK c0 holesRest 0
            let hRest1 := vCountHolesAuxK c1 holesRest 0
            let k3_0c := Bool.casesOn c0Ok false (checkPruneKnownK maxFace fsqP (Nat.add t0 1) q0 r50 r60 hRest0)
            let k3_0o := Bool.casesOn c0Ok false (checkPruneKnownK maxFace fsqP (Nat.add t0 1) q0 r50 r60 (Nat.add hRest0 1))
            let k3_1c := Bool.casesOn c1Ok false (checkPruneKnownK maxFace fsqP (Nat.add t1 1) q1 r51 r61 hRest1)
            let k3_1o := Bool.casesOn c1Ok false (checkPruneKnownK maxFace fsqP (Nat.add t1 1) q1 r51 r61 (Nat.add hRest1 1))
            let k4 : Bool × Bool × Bool × Bool := Bool.casesOn (Nat.ble 4 effMaxF) (false, false, false, false)
              (let fsq4 := Nat.add fsqP 2058
               (Bool.casesOn c0Ok false (checkPruneKnownK maxFace fsq4 t0 (Nat.add q0 1) r50 r60 hRest0),
                Bool.casesOn c0Ok false (checkPruneKnownK maxFace fsq4 t0 (Nat.add q0 1) r50 r60 (Nat.add hRest0 1)),
                Bool.casesOn c1Ok false (checkPruneKnownK maxFace fsq4 t1 (Nat.add q1 1) r51 r61 hRest1),
                Bool.casesOn c1Ok false (checkPruneKnownK maxFace fsq4 t1 (Nat.add q1 1) r51 r61 (Nat.add hRest1 1))))
            let k4_0c := k4.1
            let k4_0o := k4.2.1
            let k4_1c := k4.2.2.1
            let k4_1o := k4.2.2.2
            let kill4All := Bool.casesOn (Bool.casesOn k4_0c false k4_0o) (Bool.casesOn k4_1c false k4_1o) true
            let effMaxF2 := Bool.casesOn (Nat.beq effMaxF 4) effMaxF (Bool.casesOn kill4All effMaxF 3)
            let kill3All := Bool.casesOn (Bool.casesOn k3_0c false k3_0o) (Bool.casesOn k3_1c false k3_1o) true
            Bool.casesOn (Bool.casesOn (Nat.beq effMaxF2 3) false kill3All)
              (let adj := buildAdjGmpK P.finals 0
               let specs := validSpecsGmpK effMaxF2 15 P.nv adj C m effMaxF2 1 2 0 []
               cont (pushSpecsPrePrunedK P C m holesRest c0 c1
                 k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o specs (.commit slot P :: rest)) tbl)
              (cont (.commit slot P :: rest) tbl))
           false)
        (let holeIdx := Nat.land body 15
         let rot := Nat.shiftRight body 4
         Bool.casesOn (Nat.ble (listLenK P.holes 0) holeIdx)
           (let effMaxF := Bool.casesOn (Nat.ble 4 maxFace) maxFace
              (Bool.casesOn (Nat.ble 15410 (Nat.add (faceSqSumAuxK P.finals 0) 2058)) maxFace 3)
            cont (pushTodos (staticPeelSuccsFast effMaxF 15 P holeIdx rot) rest) tbl)
           false)))

noncomputable def checkPackedStaticLoopK (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (ps : List Nat) : List StaticDagFrame → StaticCertMap → Bool :=
  List.rec (motive := fun _ => List StaticDagFrame → StaticCertMap → Bool)
    (fun st tbl =>
      List.casesOn (drainCommitsK st tbl).1 true (fun _ _ => false))
    (fun w _ ih st tbl =>
      List.casesOn st false fun fr rest =>
        StaticDagFrame.casesOn fr
          (fun P => checkPackedStaticStepK maxFace arch archDepth w P rest tbl ih)
          (fun slot P =>
            let dr := drainCommitsK rest (mapSetAuxK 20 tbl slot P)
            List.casesOn dr.1 false fun fr' rest' =>
              StaticDagFrame.casesOn fr'
                (fun Q => checkPackedStaticStepK maxFace arch archDepth w Q rest' dr.2 ih)
                (fun _ _ => false))) ps

noncomputable def checkPackedStaticDagK (maxFace : Nat) (arch : ArchTree) (archDepth : Nat)
    (seedEntries : List (Nat × PeelState)) (root : PeelState) (ps : List Nat) : Bool :=
  checkPackedStaticLoopK maxFace arch archDepth ps [.todo root] (mapOfListK seedEntries)

end Kepler.Graphs.StaticCert
