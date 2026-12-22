-- PackedFastDefs — Mathlib-free island (pruned to live OxCompact/PJet96 surface).
--
-- Verbatim copies of the executable definitions of the landed packed checker
-- (`OxI` namespace; zero Mathlib, imports only `BoxQRCore`).
-- Legacy dead `Jet`/`evalStep`/`dMatan`/`dAtan`/`pRuleWith`/`pRuleXWith`/`pFuseNodesTS`
-- paths have been removed; only the live `pCheckFuseSymK2S` + `PJet96Sound` surface remains.

module

public import Kepler.Nli.Engines.BoxQRCore

@[expose] public section

namespace OxI

/-- The `2^256` grid denominator. -/
def roundB : Nat := 2 ^ 256

def roundQI (I : QI) : QI :=
  ⟨⟨Int.ediv (I.lo.n * (roundB : Int)) ((I.lo.d : Int) + 1), roundB - 1⟩,
   ⟨-Int.ediv (-(I.hi.n * (roundB : Int))) ((I.hi.d : Int) + 1), roundB - 1⟩⟩

def dZeroI : QI := QI.const dZero

def dPos (x : QR) : Bool := decide (0 < x.n)

def dNeg (x : QR) : Bool := decide (x.n < 0)

def dInvOK (I : QI) : Bool := dPos I.lo || dNeg I.hi

def dSqrtOK (I V : QI) : Bool :=
  dPos I.lo && I.lo.le I.hi && dPos V.lo && V.lo.le V.hi
    && (QR.le dZero V.hi) && (QR.le (V.lo.mul V.lo) I.lo)
    && (QR.le I.hi (V.hi.mul V.hi))

def dZeroJet (n : Nat) : Jet n :=
  ⟨roundQI dZeroI, fun _ => roundQI dZeroI, fun _ _ => roundQI dZeroI⟩

def dRat {n : Nat} (q : QR) : Jet n where
  v := roundQI (QI.const q)
  g := fun _ => roundQI dZeroI
  e := fun _ _ => roundQI dZeroI

def dCoordK {n : Nat} (cq : QR) (gi : Fin n → QI) : Jet n where
  v := roundQI (QI.const cq)
  g := fun k => roundQI (gi k)
  e := fun _ _ => roundQI dZeroI

def atanR (V : QI) : QR :=
  QR.max (QR.max V.lo (QR.neg V.lo)) (QR.max V.hi (QR.neg V.hi))

def atanSqMax (V : QI) : QR := QR.mul (atanR V) (atanR V)

def atanSqMin (V : QI) : QR :=
  if (V.lo.le dZero && QR.le dZero V.hi) = true then dZero
  else QR.min (QR.mul V.lo V.lo) (QR.mul V.hi V.hi)

def atanFirstRaw (V : QI) : QI :=
  ⟨(QR.add dOne (atanSqMax V)).inv, (QR.add dOne (atanSqMin V)).inv⟩

def dCap : QR := ⟨13, 19⟩

structure NLICert (n : Nat) where
  lo : Fin n → QR
  hi : Fin n → QR
  cq : Fin n → QR
  wq : Fin n → QR
  nodes : List (NNode n)

def pS : Nat := 2 ^ 96

def pD : Nat := pS - 1

structure PInt where
  n : Int
  deriving DecidableEq, Repr

structure PQI where
  lo : PInt
  hi : PInt
  deriving DecidableEq, Repr

namespace PInt
def add (a b : PInt) : PInt := ⟨a.n + b.n⟩
def neg (a : PInt) : PInt := ⟨-a.n⟩
def sub (a b : PInt) : PInt := ⟨a.n - b.n⟩
def le (a b : PInt) : Bool := decide (a.n ≤ b.n)
def lt (a b : PInt) : Bool := decide (a.n < b.n)
def max (a b : PInt) : PInt := if a.le b then b else a
def min (a b : PInt) : PInt := if a.le b then a else b
def pos (a : PInt) : Bool := decide (0 < a.n)
def toQR (x : PInt) : QR := ⟨x.n, pD⟩
end PInt

namespace PQI
def toQI (I : PQI) : QI := ⟨I.lo.toQR, I.hi.toQR⟩
def pack (I : QI) : PQI :=
  ⟨⟨Int.ediv (I.lo.n * (pS : Int)) ((I.lo.d : Int) + 1)⟩,
   ⟨-Int.ediv (-(I.hi.n * (pS : Int))) ((I.hi.d : Int) + 1)⟩⟩
end PQI

def pFloor (n : Int) : Int := Int.ediv n (pS : Int)

def pCeil (n : Int) : Int := -Int.ediv (-n) (pS : Int)

structure PJet (n : Nat) where
  v : PQI
  g : Fin n → PQI
  e : Fin n → Fin n → PQI

namespace PJet
def toJet {n : Nat} (X : PJet n) : Jet n :=
  ⟨X.v.toQI, fun i => (X.g i).toQI, fun i j => (X.e i j).toQI⟩
def eL {n : Nat} (X : PJet n) (i j : Fin n) : PQI :=
  if _ : j ≤ i then X.e i j else X.e j i
end PJet

def packQI (I : QI) : PQI := PQI.pack I

def packJet {n : Nat} (X : Jet n) : PJet n :=
  ⟨packQI X.v, fun i => packQI (X.g i), fun i j => packQI (X.e i j)⟩

def cdiv2 (n : Int) : Int := -Int.ediv (-n) 2

namespace PInt
def mulUp (a b : PInt) : PInt := ⟨pCeil (a.n * b.n)⟩
def halfUp (a : PInt) : PInt := ⟨cdiv2 a.n⟩
def iabsUp (I : PQI) : PInt := if I.hi.n ≤ -I.lo.n then ⟨-I.lo.n⟩ else ⟨I.hi.n⟩
end PInt

namespace PQI
def add (I J : PQI) : PQI := ⟨I.lo.add J.lo, I.hi.add J.hi⟩
def neg (I : PQI) : PQI := ⟨I.hi.neg, I.lo.neg⟩
def sub (I J : PQI) : PQI := I.add J.neg
def mul (I J : PQI) : PQI :=
  let m := min (min (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
    (min (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))
  let M := max (max (I.lo.n * J.lo.n) (I.lo.n * J.hi.n))
    (max (I.hi.n * J.lo.n) (I.hi.n * J.hi.n))
  ⟨⟨pFloor m⟩, ⟨pCeil M⟩⟩
end PQI

def pInv (I : PQI) : PQI := packQI I.toQI.inv
def pTwo : PQI := packQI (QI.const dTwo)
def pInvFirst (I : PQI) : PQI := ((pInv I).mul (pInv I)).neg
def pInvSecond (I : PQI) : PQI := pTwo.mul (((pInv I).mul (pInv I)).mul (pInv I))
def pScaleTwoOK (V : QI) : Bool := dInvOK (packQI (QI.scale dTwo V)).toQI
def pSqFactor (V : QI) : PQI := pInv (packQI (QI.scale dTwo V))
def pSqFactorP (W : PQI) : PQI := pInv (packQI (QI.scale dTwo W.toQI))
def pScaleTwoPOK (W : PQI) : Bool := dInvOK (packQI (QI.scale dTwo W.toQI)).toQI
def pSqSecond (V : QI) (W : PQI) : PQI := ((pSqFactor V).mul (pSqFactorP W)).neg

def pSum2 {n : Nat} (w : Fin n → PInt) (X : PJet n) : PInt :=
  (List.finRange n).foldl (fun acc i => acc.add ((w i).mulUp (PInt.iabsUp (X.g i)))) ⟨0⟩

def pErr {n : Nat} (w : Fin n → PInt) (X : PJet n) : PInt :=
  (List.finRange n).foldl (fun acc i =>
    acc.add ((w i).mulUp ((List.finRange n).foldl
      (fun racc j => racc.add ((w j).mulUp (PInt.iabsUp (X.eL i j)))) ⟨0⟩))) ⟨0⟩

def pInfl {n : Nat} (w : Fin n → PInt) (X : PJet n) : PInt :=
  (pSum2 w X).add ((pErr w X).halfUp)

def pVB {n : Nat} (w : Fin n → PInt) (X : PJet n) : PQI :=
  ⟨X.v.lo.sub (pInfl w X), X.v.hi.add (pInfl w X)⟩

def pPB {n : Nat} (w : Fin n → PInt) (X : PJet n) (i : Fin n) : PQI :=
  let s : PInt := (List.finRange n).foldl
    (fun acc k => acc.add ((w k).mulUp (PInt.iabsUp (X.eL i k)))) ⟨0⟩
  ⟨(X.g i).lo.sub s, (X.g i).hi.add s⟩

def pAddJet {n : Nat} (A B : PJet n) : PJet n :=
  ⟨A.v.add B.v, fun i => (A.g i).add (B.g i), fun i j => (A.e i j).add (B.e i j)⟩

def pSubJet {n : Nat} (A B : PJet n) : PJet n :=
  ⟨A.v.sub B.v, fun i => (A.g i).sub (B.g i), fun i j => (A.e i j).sub (B.e i j)⟩

def atanCoefQI (k : Nat) : QI := QI.const ⟨(1 : Int), 2 * k⟩
def atanCoefP (k : Nat) : PQI := packQI (atanCoefQI k)

def atanPolyP (k : Nat) : Nat → PQI → PQI
  | 0, _ => ⟨⟨0⟩, ⟨0⟩⟩
  | (m + 1), U => (atanCoefP k).add ((U.neg).mul (atanPolyP (k + 1) m U))

def pOne : PInt := ⟨(pS : Int)⟩
def pNegOne : PInt := ⟨-(pS : Int)⟩

def pAtanLoPoly (s : PInt) : PInt :=
  let S : PQI := ⟨s, s⟩
  (S.mul (atanPolyP 0 10 (S.mul S))).lo

def pAtanHiPoly (s : PInt) : PInt :=
  let S : PQI := ⟨s, s⟩
  (S.mul (atanPolyP 0 9 (S.mul S))).hi

def pZero : PInt := ⟨(0 : Int)⟩

def pAtanValOK (V : PQI) : Bool := PInt.lt pNegOne V.lo && PInt.lt V.hi pOne

def pAtanValueP (V : PQI) : PQI :=
  if PInt.le pZero V.lo then ⟨pAtanLoPoly V.lo, pAtanHiPoly V.hi⟩
  else if PInt.le pZero V.hi then ⟨(pAtanHiPoly V.lo.neg).neg, pAtanHiPoly V.hi⟩
  else ⟨(pAtanHiPoly V.lo.neg).neg, (pAtanLoPoly V.hi.neg).neg⟩

def pCap2 : PInt := (packQI (QI.const dCap)).hi

def pMulLo (a b : PInt) : PInt := ⟨pFloor (a.n * b.n)⟩

def pQuotUp (a b : PInt) : PInt := ⟨-Int.ediv (-(a.n * (pS : Int))) b.n⟩

def pR (V : PQI) : PInt := (V.lo.max V.lo.neg).max (V.hi.max V.hi.neg)

def pSqMinLo (V : PQI) : PInt :=
  if V.lo.le pZero && pZero.le V.hi then pZero
  else if pZero.le V.lo then pMulLo V.lo V.lo
  else pMulLo V.hi V.hi

def pWideB (R r2 : PInt) : PInt :=
  if R.le pOne then
    PInt.min (pQuotUp (R.add R) (pMulLo (pOne.add (pMulLo R R)) (pOne.add r2))) pCap2
  else
    PInt.min (pQuotUp pOne (pOne.add r2)) pCap2

def pCapTight (V : PQI) : PQI :=
  let B := pWideB (pR V) (pSqMinLo V)
  ⟨B.neg, B⟩

def pSlackOk {n : Nat} (wp : Fin n → PInt) (X : PJet n) : Bool :=
  (pInfl wp X).lt X.v.lo

def packQRup (q : QR) : PInt := (PQI.pack (QI.const q)).hi

end OxI
