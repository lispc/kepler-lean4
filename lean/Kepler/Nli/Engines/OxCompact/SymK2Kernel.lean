/-
Kepler.Nli.Engines.OxCompact.SymK2Kernel — Pure-`Nat` `2^-96` SymK2 Kernel Twin.

Pure-`Init` `module` (`Bool.casesOn`, `Nat.casesOn`, `List.rec`, raw `Nat` arithmetic and
bit shifts `>>> 96` / `<<< 96`, zero `Int`, zero `QI`/`roundQI`, zero `Nat.gcd`, zero
`decide`, `Tree8`/`Block16` DAG cache) implementing `2^-96` interval & 6D second-order
jet arithmetic matching `OxCompact.Core` / `SymK2`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide` / `unsafe` / `@[extern]`.
-/
module

public import Kepler.Nli.Engines.OxCompact.Core

@[expose] public section

namespace Kepler.Nli.Engines.OxCompact.SymK2K

open OxI
open Kepler.Nli.Engines.OxCompact

set_option autoImplicit false

/-! ## 1. Pure-`Nat` `2^-96` Fixed-Point Interval (`SI96`) -/

def pS96 : Nat := OxI.pS
def pMask96 : Nat := pS96 - 1
def pS96Sq : Nat := pS96 * pS96

@[inline] def maxNat (a b : Nat) : Nat :=
  Bool.casesOn (Nat.ble a b) a b

@[inline] def minNat (a b : Nat) : Nat :=
  Bool.casesOn (Nat.ble a b) b a

@[inline] def floor96 (a : Nat) : Nat :=
  Nat.shiftRight a 96

@[inline] def ceil96 (a : Nat) : Nat :=
  Nat.shiftRight (Nat.add a pMask96) 96

@[inline] def ceilDivNat (a d : Nat) : Nat :=
  Nat.div (Nat.add a (Nat.sub d 1)) d

/-- Pure-`Nat` `2^-96` interval:
`zero` represents `[0, 0]`;
`pos lo hi` represents `[lo, hi] / 2^96` (`lo ≤ hi`);
`neg lo hi` represents `[-hi, -lo] / 2^96` (`lo ≤ hi`);
`mix lo hi` represents `[-lo, hi] / 2^96`. -/
inductive SI96 where
  | zero
  | pos (lo hi : Nat)
  | neg (lo hi : Nat)
  | mix (lo hi : Nat)
  deriving Repr, DecidableEq

@[inline] def SI96.negate : SI96 → SI96
  | .zero => .zero
  | .pos l h => .neg l h
  | .neg l h => .pos l h
  | .mix l h => .mix h l

def SI96.add : SI96 → SI96 → SI96
  | .zero, b => b
  | a, .zero => a
  | .pos l1 h1, .pos l2 h2 => .pos (Nat.add l1 l2) (Nat.add h1 h2)
  | .neg l1 h1, .neg l2 h2 => .neg (Nat.add l1 l2) (Nat.add h1 h2)
  | .pos l1 h1, .neg l2 h2 =>
    Bool.casesOn (Nat.ble h2 l1)
      (Bool.casesOn (Nat.ble h1 l2)
        (.mix (Nat.sub h2 l1) (Nat.sub h1 l2))
        (.neg (Nat.sub l2 h1) (Nat.sub h2 l1)))
      (.pos (Nat.sub l1 h2) (Nat.sub h1 l2))
  | .neg l1 h1, .pos l2 h2 =>
    Bool.casesOn (Nat.ble h1 l2)
      (Bool.casesOn (Nat.ble h2 l1)
        (.mix (Nat.sub h1 l2) (Nat.sub h2 l1))
        (.neg (Nat.sub l1 h2) (Nat.sub h1 l2)))
      (.pos (Nat.sub l2 h1) (Nat.sub h2 l1))
  | .pos l1 h1, .mix l2 h2 =>
    Bool.casesOn (Nat.ble l2 l1)
      (.mix (Nat.sub l2 l1) (Nat.add h1 h2))
      (.pos (Nat.sub l1 l2) (Nat.add h1 h2))
  | .mix l1 h1, .pos l2 h2 =>
    Bool.casesOn (Nat.ble l1 l2)
      (.mix (Nat.sub l1 l2) (Nat.add h1 h2))
      (.pos (Nat.sub l2 l1) (Nat.add h1 h2))
  | .neg l1 h1, .mix l2 h2 =>
    Bool.casesOn (Nat.ble h2 l1)
      (.mix (Nat.add h1 l2) (Nat.sub h2 l1))
      (.neg (Nat.sub l1 h2) (Nat.add h1 l2))
  | .mix l1 h1, .neg l2 h2 =>
    Bool.casesOn (Nat.ble h1 l2)
      (.mix (Nat.add l1 h2) (Nat.sub h1 l2))
      (.neg (Nat.sub l2 h1) (Nat.add l1 h2))
  | .mix l1 h1, .mix l2 h2 => .mix (Nat.add l1 l2) (Nat.add h1 h2)

@[inline] def SI96.sub (a b : SI96) : SI96 :=
  a.add b.negate

def SI96.mul : SI96 → SI96 → SI96
  | .zero, _ => .zero
  | _, .zero => .zero
  | .pos l1 h1, .pos l2 h2 => .pos (floor96 (Nat.mul l1 l2)) (ceil96 (Nat.mul h1 h2))
  | .pos l1 h1, .neg l2 h2 => .neg (floor96 (Nat.mul l1 l2)) (ceil96 (Nat.mul h1 h2))
  | .neg l1 h1, .pos l2 h2 => .neg (floor96 (Nat.mul l1 l2)) (ceil96 (Nat.mul h1 h2))
  | .neg l1 h1, .neg l2 h2 => .pos (floor96 (Nat.mul l1 l2)) (ceil96 (Nat.mul h1 h2))
  | .pos _ h1, .mix l2 h2 => .mix (ceil96 (Nat.mul h1 l2)) (ceil96 (Nat.mul h1 h2))
  | .mix l1 h1, .pos _ h2 => .mix (ceil96 (Nat.mul l1 h2)) (ceil96 (Nat.mul h1 h2))
  | .neg _ h1, .mix l2 h2 => .mix (ceil96 (Nat.mul h1 h2)) (ceil96 (Nat.mul h1 l2))
  | .mix l1 h1, .neg _ h2 => .mix (ceil96 (Nat.mul h1 h2)) (ceil96 (Nat.mul l1 h2))
  | .mix l1 h1, .mix l2 h2 =>
    .mix (ceil96 (maxNat (Nat.mul l1 h2) (Nat.mul h1 l2)))
         (ceil96 (maxNat (Nat.mul l1 l2) (Nat.mul h1 h2)))

@[inline] def SI96.mulPosNat (k : Nat) : SI96 → SI96
  | .zero => .zero
  | .pos l h => .pos (Nat.mul k l) (Nat.mul k h)
  | .neg l h => .neg (Nat.mul k l) (Nat.mul k h)
  | .mix l h => .mix (Nat.mul k l) (Nat.mul k h)

@[inline] def SI96.mulUpNat (w : Nat) : SI96 → Nat
  | .zero => 0
  | .pos _ h => ceil96 (Nat.mul w h)
  | .neg _ h => ceil96 (Nat.mul w h)
  | .mix l h => ceil96 (Nat.mul w (maxNat l h))

@[inline] def SI96.absMax : SI96 → Nat
  | .zero => 0
  | .pos _ h => h
  | .neg _ h => h
  | .mix l h => maxNat l h

@[inline] def SI96.loPosB : SI96 → Bool
  | .pos l _ => Nat.ble 1 l
  | _ => false

@[inline] def SI96.inv : SI96 → Option SI96
  | .pos lo hi =>
    Bool.casesOn (Nat.ble 1 lo) none (some (.pos (Nat.div pS96Sq hi) (ceilDivNat pS96Sq lo)))
  | .neg lo hi =>
    Bool.casesOn (Nat.ble 1 lo) none (some (.neg (Nat.div pS96Sq hi) (ceilDivNat pS96Sq lo)))
  | _ => none

@[inline] def SI96.gtB (a : SI96) (bound : Nat) : Bool :=
  match a with
  | .pos l _ => Nat.ble (Nat.succ bound) l
  | _ => false

def SI96.ofQR (q : OxI.QR) : SI96 :=
  let d := Nat.succ q.d
  match q.n with
  | .ofNat k =>
    Bool.casesOn (Nat.beq k 0)
      (let n := Nat.shiftLeft k 96; .pos (Nat.div n d) (ceilDivNat n d))
      .zero
  | .negSucc k =>
    let n := Nat.shiftLeft (Nat.succ k) 96
    .neg (Nat.div n d) (ceilDivNat n d)

def SI96.ofPInt : Int → SI96
  | .ofNat k => Bool.casesOn (Nat.beq k 0) (.pos k k) .zero
  | .negSucc k => .neg (Nat.succ k) (Nat.succ k)

def SI96.ofPQI (I : OxI.PQI) : SI96 :=
  match I.lo.n, I.hi.n with
  | .ofNat l, .ofNat h =>
    Bool.casesOn (Nat.beq l 0 && Nat.beq h 0) (.pos l h) .zero
  | .negSucc l, .negSucc h => .neg (Nat.succ h) (Nat.succ l)
  | .negSucc l, .ofNat h => .mix (Nat.succ l) h
  | _, _ => .zero

def SI96.toPQI : SI96 → OxI.PQI
  | .zero => ⟨⟨0⟩, ⟨0⟩⟩
  | .pos l h => ⟨⟨Int.ofNat l⟩, ⟨Int.ofNat h⟩⟩
  | .neg l h => ⟨⟨-(Int.ofNat h)⟩, ⟨-(Int.ofNat l)⟩⟩
  | .mix l h => ⟨⟨-(Int.ofNat l)⟩, ⟨Int.ofNat h⟩⟩

/-! ## 2. Pure-`Nat` 6D Box, Compact Jet (`SJet96`), and `Tree8` / `Block16` Cache -/

structure SBox96 where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  c0 : SI96
  c1 : SI96
  c2 : SI96
  c3 : SI96
  c4 : SI96
  c5 : SI96

def mkSBox96 (b : CBox6) : SBox96 :=
  let rad (lo hi : OxI.QR) : Nat :=
    let d1 := Nat.succ lo.d
    let d2 := Nat.succ hi.d
    let num : Int := (hi.n * (d1 : Int) - lo.n * (d2 : Int)) * (pS96 : Int)
    let den : Nat := Nat.mul 2 (Nat.mul d1 d2)
    match num with
    | .ofNat k => ceilDivNat k den
    | .negSucc _ => 0
  { w0 := rad (b.lo 0) (b.hi 0)
    w1 := rad (b.lo 1) (b.hi 1)
    w2 := rad (b.lo 2) (b.hi 2)
    w3 := rad (b.lo 3) (b.hi 3)
    w4 := rad (b.lo 4) (b.hi 4)
    w5 := rad (b.lo 5) (b.hi 5)
    c0 := SI96.ofQR (qrMid (b.lo 0) (b.hi 0))
    c1 := SI96.ofQR (qrMid (b.lo 1) (b.hi 1))
    c2 := SI96.ofQR (qrMid (b.lo 2) (b.hi 2))
    c3 := SI96.ofQR (qrMid (b.lo 3) (b.hi 3))
    c4 := SI96.ofQR (qrMid (b.lo 4) (b.hi 4))
    c5 := SI96.ofQR (qrMid (b.lo 5) (b.hi 5)) }

structure SGrad96 where
  g0 : SI96
  g1 : SI96
  g2 : SI96
  g3 : SI96
  g4 : SI96
  g5 : SI96

structure SRow012 where
  h00 : SI96
  h01 : SI96
  h02 : SI96
  h03 : SI96
  h04 : SI96
  h05 : SI96
  h11 : SI96
  h12 : SI96
  h13 : SI96
  h14 : SI96
  h15 : SI96
  h22 : SI96
  h23 : SI96
  h24 : SI96
  h25 : SI96

structure SRow345 where
  h33 : SI96
  h34 : SI96
  h35 : SI96
  h44 : SI96
  h45 : SI96
  h55 : SI96

structure SHess96 where
  r012 : SRow012
  r345 : SRow345

inductive SJet96 where
  | zero
  | const (v : SI96)
  | full (v : SI96) (g : SGrad96) (h : SHess96)

def sjetVal96 : SJet96 → SI96
  | .zero => .zero
  | .const v => v
  | .full v _ _ => v

def sgradMap (f : SI96 → SI96) (g : SGrad96) : SGrad96 :=
  ⟨f g.g0, f g.g1, f g.g2, f g.g3, f g.g4, f g.g5⟩

def sgradZip (f : SI96 → SI96 → SI96) (a b : SGrad96) : SGrad96 :=
  ⟨f a.g0 b.g0, f a.g1 b.g1, f a.g2 b.g2, f a.g3 b.g3, f a.g4 b.g4, f a.g5 b.g5⟩

def shessMap (f : SI96 → SI96) (h : SHess96) : SHess96 :=
  let a := h.r012
  let b := h.r345
  ⟨⟨f a.h00, f a.h01, f a.h02, f a.h03, f a.h04, f a.h05,
    f a.h11, f a.h12, f a.h13, f a.h14, f a.h15,
    f a.h22, f a.h23, f a.h24, f a.h25⟩,
   ⟨f b.h33, f b.h34, f b.h35, f b.h44, f b.h45, f b.h55⟩⟩

def shessZip (f : SI96 → SI96 → SI96) (x y : SHess96) : SHess96 :=
  let a := x.r012; let c := y.r012
  let b := x.r345; let d := y.r345
  ⟨⟨f a.h00 c.h00, f a.h01 c.h01, f a.h02 c.h02, f a.h03 c.h03, f a.h04 c.h04, f a.h05 c.h05,
    f a.h11 c.h11, f a.h12 c.h12, f a.h13 c.h13, f a.h14 c.h14, f a.h15 c.h15,
    f a.h22 c.h22, f a.h23 c.h23, f a.h24 c.h24, f a.h25 c.h25⟩,
   ⟨f b.h33 d.h33, f b.h34 d.h34, f b.h35 d.h35, f b.h44 d.h44, f b.h45 d.h45, f b.h55 d.h55⟩⟩

def sjetNeg96 : SJet96 → SJet96
  | .zero => .zero
  | .const v => .const v.negate
  | .full v g h => .full v.negate (sgradMap SI96.negate g) (shessMap SI96.negate h)

def sjetAdd96 : SJet96 → SJet96 → SJet96
  | .zero, b => b
  | a, .zero => a
  | .const v1, .const v2 => .const (v1.add v2)
  | .const v1, .full v2 g h => .full (v1.add v2) g h
  | .full v1 g h, .const v2 => .full (v1.add v2) g h
  | .full v1 g1 h1, .full v2 g2 h2 => .full (v1.add v2) (sgradZip SI96.add g1 g2) (shessZip SI96.add h1 h2)

@[inline] def sjetSub96 (a b : SJet96) : SJet96 :=
  sjetAdd96 a (sjetNeg96 b)

def sPB96 (sb : SBox96) : SJet96 → SGrad96
  | .zero => ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩
  | .const _ => ⟨.zero, .zero, .zero, .zero, .zero, .zero⟩
  | .full _ g h =>
    let a := h.r012; let b := h.r345
    let row (e0 e1 e2 e3 e4 e5 : SI96) : Nat :=
      Nat.add (e0.mulUpNat sb.w0)
        (Nat.add (e1.mulUpNat sb.w1)
          (Nat.add (e2.mulUpNat sb.w2)
            (Nat.add (e3.mulUpNat sb.w3)
              (Nat.add (e4.mulUpNat sb.w4) (e5.mulUpNat sb.w5)))))
    let band (gc : SI96) (rad : Nat) : SI96 :=
      gc.add (.mix rad rad)
    ⟨band g.g0 (row a.h00 a.h01 a.h02 a.h03 a.h04 a.h05),
     band g.g1 (row a.h01 a.h11 a.h12 a.h13 a.h14 a.h15),
     band g.g2 (row a.h02 a.h12 a.h22 a.h23 a.h24 a.h25),
     band g.g3 (row a.h03 a.h13 a.h23 b.h33 b.h34 b.h35),
     band g.g4 (row a.h04 a.h14 a.h24 b.h34 b.h44 b.h45),
     band g.g5 (row a.h05 a.h15 a.h25 b.h35 b.h45 b.h55)⟩

def sInfl96 (sb : SBox96) : SJet96 → Nat
  | .zero => 0
  | .const _ => 0
  | .full _ g h =>
    let lin :=
      Nat.add (g.g0.mulUpNat sb.w0)
        (Nat.add (g.g1.mulUpNat sb.w1)
          (Nat.add (g.g2.mulUpNat sb.w2)
            (Nat.add (g.g3.mulUpNat sb.w3)
              (Nat.add (g.g4.mulUpNat sb.w4) (g.g5.mulUpNat sb.w5)))))
    let a := h.r012; let b := h.r345
    let row (e0 e1 e2 e3 e4 e5 : SI96) : Nat :=
      Nat.add (e0.mulUpNat sb.w0)
        (Nat.add (e1.mulUpNat sb.w1)
          (Nat.add (e2.mulUpNat sb.w2)
            (Nat.add (e3.mulUpNat sb.w3)
              (Nat.add (e4.mulUpNat sb.w4) (e5.mulUpNat sb.w5)))))
    let wr (w : Nat) (s : Nat) : Nat := ceil96 (Nat.mul w s)
    let q :=
      Nat.add (wr sb.w0 (row a.h00 a.h01 a.h02 a.h03 a.h04 a.h05))
        (Nat.add (wr sb.w1 (row a.h01 a.h11 a.h12 a.h13 a.h14 a.h15))
          (Nat.add (wr sb.w2 (row a.h02 a.h12 a.h22 a.h23 a.h24 a.h25))
            (Nat.add (wr sb.w3 (row a.h03 a.h13 a.h23 b.h33 b.h34 b.h35))
              (Nat.add (wr sb.w4 (row a.h04 a.h14 a.h24 b.h34 b.h44 b.h45))
                (wr sb.w5 (row a.h05 a.h15 a.h25 b.h35 b.h45 b.h55))))))
    Nat.add lin (Nat.shiftRight (Nat.succ q) 1)

def sVB96 (sb : SBox96) (j : SJet96) : SI96 :=
  let v := sjetVal96 j
  let r := sInfl96 sb j
  Bool.casesOn (Nat.beq r 0) (v.add (.mix r r)) v

def sMulK96 (A : SJet96) (cv : SI96) : SJet96 :=
  match A with
  | .zero => .zero
  | .const v => .const (v.mul cv)
  | .full v g h => .full (v.mul cv) (sgradMap (SI96.mul cv) g) (shessMap (SI96.mul cv) h)

def sMulJet96 (sb : SBox96) : SJet96 → SJet96 → SJet96
  | .zero, _ => .zero
  | _, .zero => .zero
  | A, .const cv => sMulK96 A cv
  | .const cv, B => sMulK96 B cv
  | A@(.full av ag ah), B@(.full bv bg bh) =>
    let va := sVB96 sb A
    let vb := sVB96 sb B
    let pa := sPB96 sb A
    let pb := sPB96 sb B
    let g := sgradZip SI96.add (sgradMap (SI96.mul av) bg) (sgradMap (SI96.mul bv) ag)
    let term (eA eB gAi gAj gBi gBj : SI96) : SI96 :=
      SI96.add (SI96.add (va.mul eB) (gBi.mul gAj)) (SI96.add (vb.mul eA) (gAi.mul gBj))
    let a := ah.r012; let b := ah.r345
    let c := bh.r012; let d := bh.r345
    let r012 : SRow012 :=
      ⟨term a.h00 c.h00 pa.g0 pa.g0 pb.g0 pb.g0,
       term a.h01 c.h01 pa.g0 pa.g1 pb.g0 pb.g1,
       term a.h02 c.h02 pa.g0 pa.g2 pb.g0 pb.g2,
       term a.h03 c.h03 pa.g0 pa.g3 pb.g0 pb.g3,
       term a.h04 c.h04 pa.g0 pa.g4 pb.g0 pb.g4,
       term a.h05 c.h05 pa.g0 pa.g5 pb.g0 pb.g5,
       term a.h11 c.h11 pa.g1 pa.g1 pb.g1 pb.g1,
       term a.h12 c.h12 pa.g1 pa.g2 pb.g1 pb.g2,
       term a.h13 c.h13 pa.g1 pa.g3 pb.g1 pb.g3,
       term a.h14 c.h14 pa.g1 pa.g4 pb.g1 pb.g4,
       term a.h15 c.h15 pa.g1 pa.g5 pb.g1 pb.g5,
       term a.h22 c.h22 pa.g2 pa.g2 pb.g2 pb.g2,
       term a.h23 c.h23 pa.g2 pa.g3 pb.g2 pb.g3,
       term a.h24 c.h24 pa.g2 pa.g4 pb.g2 pb.g4,
       term a.h25 c.h25 pa.g2 pa.g5 pb.g2 pb.g5⟩
    let r345 : SRow345 :=
      ⟨term b.h33 d.h33 pa.g3 pa.g3 pb.g3 pb.g3,
       term b.h34 d.h34 pa.g3 pa.g4 pb.g3 pb.g4,
       term b.h35 d.h35 pa.g3 pa.g5 pb.g3 pb.g5,
       term b.h44 d.h44 pa.g4 pa.g4 pb.g4 pb.g4,
       term b.h45 d.h45 pa.g4 pa.g5 pb.g4 pb.g5,
       term b.h55 d.h55 pa.g5 pa.g5 pb.g5 pb.g5⟩
    .full (av.mul bv) g ⟨r012, r345⟩

def sUnaryJet96 (sb : SBox96) (A : SJet96) (fv fpv fpb fppb : SI96) : SJet96 :=
  match A with
  | .zero => .const fv
  | .const _ => .const fv
  | .full _ g h =>
    let pa := sPB96 sb A
    let g' := sgradMap (SI96.mul fpv) g
    let term (eA gAi gAj : SI96) : SI96 :=
      SI96.add (SI96.mul (SI96.mul fppb gAj) gAi) (SI96.mul fpb eA)
    let a := h.r012; let b := h.r345
    let r012 : SRow012 :=
      ⟨term a.h00 pa.g0 pa.g0, term a.h01 pa.g0 pa.g1, term a.h02 pa.g0 pa.g2,
       term a.h03 pa.g0 pa.g3, term a.h04 pa.g0 pa.g4, term a.h05 pa.g0 pa.g5,
       term a.h11 pa.g1 pa.g1, term a.h12 pa.g1 pa.g2, term a.h13 pa.g1 pa.g3,
       term a.h14 pa.g1 pa.g4, term a.h15 pa.g1 pa.g5,
       term a.h22 pa.g2 pa.g2, term a.h23 pa.g2 pa.g3, term a.h24 pa.g2 pa.g4,
       term a.h25 pa.g2 pa.g5⟩
    let r345 : SRow345 :=
      ⟨term b.h33 pa.g3 pa.g3, term b.h34 pa.g3 pa.g4, term b.h35 pa.g3 pa.g5,
       term b.h44 pa.g4 pa.g4, term b.h45 pa.g4 pa.g5,
       term b.h55 pa.g5 pa.g5⟩
    .full fv g' ⟨r012, r345⟩

def sInvJet96 (sb : SBox96) (A : SJet96) : Option SJet96 :=
  match SI96.inv (sjetVal96 A) with
  | none => none
  | some invC =>
    match SI96.inv (sVB96 sb A) with
    | none => none
    | some invB =>
      let fpv := (invC.mul invC).negate
      let fpb := (invB.mul invB).negate
      let fppb := ((invB.mul invB).mul invB).mulPosNat 2
      some (sUnaryJet96 sb A invC fpv fpb fppb)

@[inline] def sCoord96 (sb : SBox96) (dim : Nat) : Option SJet96 :=
  let z := SI96.zero
  let o := SI96.pos pS96 pS96
  let zh : SHess96 := ⟨⟨z, z, z, z, z, z, z, z, z, z, z, z, z, z, z⟩, ⟨z, z, z, z, z, z⟩⟩
  match dim with
  | 0 => some (.full sb.c0 ⟨o, z, z, z, z, z⟩ zh)
  | 1 => some (.full sb.c1 ⟨z, o, z, z, z, z⟩ zh)
  | 2 => some (.full sb.c2 ⟨z, z, o, z, z, z⟩ zh)
  | 3 => some (.full sb.c3 ⟨z, z, z, o, z, z⟩ zh)
  | 4 => some (.full sb.c4 ⟨z, z, z, z, o, z⟩ zh)
  | 5 => some (.full sb.c5 ⟨z, z, z, z, z, o⟩ zh)
  | _ => none

/-! ## 3. `Tree8` / `Block16` DAG Stack Cache (`O(1)` lookup) -/

inductive Tree8 (α : Type) where
  | empty : Tree8 α
  | leaf : α → Tree8 α
  | node : Tree8 α → Tree8 α → Tree8 α → Tree8 α → Tree8 α → Tree8 α → Tree8 α → Tree8 α → Tree8 α

def Tree8.get {α : Type} : Tree8 α → Nat → Nat → Option α
  | .empty, _, _ => none
  | .leaf v, _, _ => some v
  | .node c0 c1 c2 c3 c4 c5 c6 c7, i, shift =>
    match (i >>> shift) &&& 7 with
    | 0 => c0.get i (shift + 3)
    | 1 => c1.get i (shift + 3)
    | 2 => c2.get i (shift + 3)
    | 3 => c3.get i (shift + 3)
    | 4 => c4.get i (shift + 3)
    | 5 => c5.get i (shift + 3)
    | 6 => c6.get i (shift + 3)
    | _ => c7.get i (shift + 3)

def Tree8.set {α : Type} (t : Tree8 α) (i depth shift : Nat) (v : α) : Tree8 α :=
  match depth with
  | 0 => .leaf v
  | d + 1 =>
    let (c0, c1, c2, c3, c4, c5, c6, c7) := match t with
      | .node a0 a1 a2 a3 a4 a5 a6 a7 => (a0, a1, a2, a3, a4, a5, a6, a7)
      | _ => (.empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty)
    let dig := (i >>> shift) &&& 7
    match dig with
    | 0 => .node (c0.set i d (shift + 3) v) c1 c2 c3 c4 c5 c6 c7
    | 1 => .node c0 (c1.set i d (shift + 3) v) c2 c3 c4 c5 c6 c7
    | 2 => .node c0 c1 (c2.set i d (shift + 3) v) c3 c4 c5 c6 c7
    | 3 => .node c0 c1 c2 (c3.set i d (shift + 3) v) c4 c5 c6 c7
    | 4 => .node c0 c1 c2 c3 (c4.set i d (shift + 3) v) c5 c6 c7
    | 5 => .node c0 c1 c2 c3 c4 (c5.set i d (shift + 3) v) c6 c7
    | 6 => .node c0 c1 c2 c3 c4 c5 (c6.set i d (shift + 3) v) c7
    | _ => .node c0 c1 c2 c3 c4 c5 c6 (c7.set i d (shift + 3) v)

structure StackK96 where
  cache : Tree8 SJet96
  len : Nat
  top : Option SJet96

def StackK96.empty : StackK96 := ⟨.empty, 0, none⟩

def StackK96.push (s : StackK96) (j : SJet96) : StackK96 :=
  ⟨s.cache.set s.len 4 0 j, Nat.succ s.len, some j⟩

def StackK96.get (s : StackK96) (idx : Nat) : Option SJet96 :=
  s.cache.get idx 0

/-! ## 4. Pure-`Nat` Root Checkers (`sSlackOk96`, `sCheckMonoDir96`, `sCheckDualChol96`) -/

def sSlackOk96 (sb : SBox96) (j : SJet96) : Bool :=
  SI96.gtB (sjetVal96 j) (sInfl96 sb j)

def sCheckMonoDir96 (sb : SBox96) (j : SJet96) (dim : Fin 6) (toHi : Bool) : Bool :=
  let pb := sPB96 sb j
  let gdim := match dim.val with
    | 0 => pb.g0 | 1 => pb.g1 | 2 => pb.g2 | 3 => pb.g3 | 4 => pb.g4 | _ => pb.g5
  match gdim with
  | .zero => false
  | .pos l _ => Bool.casesOn toHi false (Nat.ble 1 l)
  | .neg l _ => Bool.casesOn toHi (Nat.ble 1 l) false
  | .mix _ _ => false

def sCheckDualChol96 (_sb : SBox96) (_j : SJet96) (_lam : Fin 6 → Nat) : Bool :=
  false

/-! ## 5. Pure-`Nat` `2^-96` `OP_MATAN` (`Matan96K`) -/

def mQuarter96 : Nat := Nat.shiftRight pS96 2
def mHalf96 : Nat := Nat.shiftRight pS96 1
def mThreeQuarter96 : Nat := Nat.mul 3 mQuarter96

def heronLoop96 (v : Nat) : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s =>
    let q := Nat.div v (maxNat 1 s)
    heronLoop96 v n (Nat.shiftRight (Nat.add s q) 1)

@[inline] def pSqrtNat96Core (a s0 : Nat) : Option (Nat × Nat) :=
  let n := Nat.shiftLeft a 96
  let sl := cond (Nat.ble (Nat.mul s0 s0) n) s0 (Nat.sub s0 1)
  let sh := cond (Nat.beq (Nat.mul sl sl) n) sl (Nat.succ sl)
  cond (Nat.ble 1 sl && Nat.ble (Nat.mul sl sl) n && Nat.ble n (Nat.mul sh sh))
    (some (sl, sh)) none

def pSqrtNat96 (a : Nat) : Option (Nat × Nat) :=
  cond (Nat.ble 1 a)
    (pSqrtNat96Core a (heronLoop96 (Nat.shiftLeft a 96) 14
      (maxNat 1 (Nat.add (Nat.shiftRight a 1) mHalf96))))
    none

@[inline] def SI96.subBand (pLo pHi nLo nHi : Nat) : SI96 :=
  (SI96.pos pLo pHi).add (.neg nLo nHi)

def SI96.divPosNat (a : SI96) (d : Nat) : SI96 :=
  match a with
  | .zero => .zero
  | .pos l h => .pos (Nat.div (Nat.shiftLeft l 96) d) (ceilDivNat (Nat.shiftLeft h 96) d)
  | .neg l h => .neg (Nat.div (Nat.shiftLeft l 96) d) (ceilDivNat (Nat.shiftLeft h 96) d)
  | .mix l h => .mix (ceilDivNat (Nat.shiftLeft l 96) d) (ceilDivNat (Nat.shiftLeft h 96) d)

def SI96.divPosSI96 (a b : SI96) : Option SI96 :=
  match b with
  | .pos bl bh =>
    Bool.casesOn (Nat.ble 1 bl) none
      (some (match a with
        | .zero => .zero
        | .pos l h => .pos (Nat.div (Nat.shiftLeft l 96) bh) (ceilDivNat (Nat.shiftLeft h 96) bl)
        | .neg l h => .neg (Nat.div (Nat.shiftLeft l 96) bh) (ceilDivNat (Nat.shiftLeft h 96) bl)
        | .mix l h => .mix (ceilDivNat (Nat.shiftLeft l 96) bl) (ceilDivNat (Nat.shiftLeft h 96) bl)))
  | _ => none

def matanPosSeries96 (x : Nat) : Nat → Nat → Bool → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) × Nat
  | 0, _, _, _, phi, e0l, e0h, o0l, o0h, e1l, e1h, o1l, o1h, e2l, e2h, o2l, o2h =>
    ((e0l, e0h, o0l, o0h), (e1l, e1h, o1l, o1h), (e2l, e2h, o2l, o2h), phi)
  | rem + 1, k, even, plo, phi, e0l, e0h, o0l, o0h, e1l, e1h, o1l, o1h, e2l, e2h, o2l, o2h =>
    let k2 := Nat.mul 2 k
    let d0 := Nat.add k2 1
    let d1 := Nat.add k2 3
    let d2 := Nat.add k2 5
    let m1 := Nat.succ k
    let m2 := Nat.mul (Nat.add k 2) m1
    let t0l := Nat.div plo d0
    let t0h := ceilDivNat phi d0
    let t1l := Nat.div (Nat.mul plo m1) d1
    let t1h := ceilDivNat (Nat.mul phi m1) d1
    let t2l := Nat.div (Nat.mul plo m2) d2
    let t2h := ceilDivNat (Nat.mul phi m2) d2
    let plo' := floor96 (Nat.mul plo x)
    let phi' := ceil96 (Nat.mul phi x)
    Bool.casesOn even
      (matanPosSeries96 x rem (Nat.succ k) true plo' phi'
        e0l e0h (Nat.add o0l t0l) (Nat.add o0h t0h)
        (Nat.add e1l t1l) (Nat.add e1h t1h) o1l o1h
        e2l e2h (Nat.add o2l t2l) (Nat.add o2h t2h))
      (matanPosSeries96 x rem (Nat.succ k) false plo' phi'
        (Nat.add e0l t0l) (Nat.add e0h t0h) o0l o0h
        e1l e1h (Nat.add o1l t1l) (Nat.add o1h t1h)
        (Nat.add e2l t2l) (Nat.add e2h t2h) o2l o2h)

def matanNegSeries96 (r : Nat) : Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × Nat
  | 0, _, _, phi, flo, fhi, fploN, fphiN, fpplo, fpphi =>
    ((flo, fhi), (fploN, fphiN), (fpplo, fpphi), phi)
  | rem + 1, k, plo, phi, flo, fhi, fploN, fphiN, fpplo, fpphi =>
    let k2 := Nat.mul 2 k
    let d0 := Nat.add k2 1
    let d1 := Nat.add k2 3
    let d2 := Nat.add k2 5
    let m1 := Nat.succ k
    let m2 := Nat.mul (Nat.add k 2) m1
    let t0l := Nat.div plo d0
    let t0h := ceilDivNat phi d0
    let t1l := Nat.div (Nat.mul plo m1) d1
    let t1h := ceilDivNat (Nat.mul phi m1) d1
    let t2l := Nat.div (Nat.mul plo m2) d2
    let t2h := ceilDivNat (Nat.mul phi m2) d2
    let plo' := floor96 (Nat.mul plo r)
    let phi' := ceil96 (Nat.mul phi r)
    matanNegSeries96 r rem (Nat.succ k) plo' phi'
      (Nat.add flo t0l) (Nat.add fhi t0h)
      (Nat.add fploN t1l) (Nat.add fphiN t1h)
      (Nat.add fpplo t2l) (Nat.add fpphi t2h)

def halfAngleStep96 (ulo uhi : Nat) : Option (Nat × Nat) :=
  cond (Nat.ble 1 ulo && Nat.ble ulo uhi)
    (Option.bind (pSqrtNat96 (Nat.add pS96 (ceil96 (Nat.mul ulo ulo)))) fun p1 =>
     Option.bind (pSqrtNat96 (Nat.add pS96 (floor96 (Nat.mul uhi uhi)))) fun p2 =>
     let tlo := Nat.div (Nat.shiftLeft ulo 96) (Nat.add pS96 p1.2)
     let thi := ceilDivNat (Nat.shiftLeft uhi 96) (Nat.add pS96 p2.1)
     cond (Nat.ble 1 tlo && Nat.ble tlo thi) (some (tlo, thi)) none)
    none

def halfAngle4_96 (slo shi : Nat) : Option (Nat × Nat) := do
  let (u1l, u1h) ← halfAngleStep96 slo shi
  let (u2l, u2h) ← halfAngleStep96 u1l u1h
  let (u3l, u3h) ← halfAngleStep96 u2l u2h
  halfAngleStep96 u3l u3h

@[inline] def atanCoef96 (k : Nat) : SI96 :=
  let d := Nat.add (Nat.mul 2 k) 1
  .pos (Nat.div pS96 d) (ceilDivNat pS96 d)

def atanPoly96 (k : Nat) : Nat → SI96 → SI96
  | 0, _ => .zero
  | m + 1, u => (atanCoef96 k).sub (u.mul (atanPoly96 (Nat.succ k) m u))

@[inline] def sMatanPt96LargeTail (mag slo shi : Nat) (pLo pHi : SI96) :
    Option (SI96 × SI96 × SI96) :=
  let atlo := Nat.shiftLeft (match pLo with | .pos l _ => l | _ => 0) 4
  let athi := Nat.shiftLeft pHi.absMax 4
  cond (Nat.ble 1 atlo && Nat.ble 1 slo && Nat.ble 1 shi)
    (let flo := Nat.div (Nat.shiftLeft atlo 96) shi
     let fhi := ceilDivNat (Nat.shiftLeft athi 96) slo
     let opx := Nat.add pS96 mag
     let invLo := Nat.div pS96Sq opx
     let invHi := ceilDivNat pS96Sq opx
     let twoX := Nat.shiftLeft mag 1
     let fp := SI96.divPosNat ((SI96.pos invLo invHi).sub (.pos flo fhi)) twoX
     let opx2Lo := floor96 (Nat.mul opx opx)
     let opx2Hi := ceil96 (Nat.mul opx opx)
     let num35 := Nat.add (Nat.mul 3 pS96) (Nat.mul 5 mag)
     let qLo := Nat.div (Nat.shiftLeft num35 96) opx2Hi
     let qHi := ceilDivNat (Nat.shiftLeft num35 96) opx2Lo
     let numDD := (SI96.pos (Nat.mul 3 flo) (Nat.mul 3 fhi)).sub (.pos qLo qHi)
     let fx2 := SI96.pos (floor96 (Nat.mul twoX twoX)) (ceil96 (Nat.mul twoX twoX))
     Option.bind (SI96.divPosSI96 numDD fx2) fun fpp =>
     some (.pos flo fhi, fp, fpp))
    none

@[inline] def sMatanPt96Large (mag slo shi ulo uhi : Nat) : Option (SI96 × SI96 × SI96) :=
  sMatanPt96LargeTail mag slo shi
    ((SI96.pos ulo ulo).mul (atanPoly96 0 10 ((SI96.pos ulo ulo).mul (SI96.pos ulo ulo))))
    ((SI96.pos uhi uhi).mul (atanPoly96 0 9 ((SI96.pos uhi uhi).mul (SI96.pos uhi uhi))))

def sMatanPt96 (isNeg : Bool) (mag : Nat) : Option (SI96 × SI96 × SI96) :=
  Bool.casesOn isNeg
    -- non-negative x = mag ≥ 0
    (Bool.casesOn (Nat.beq mag 0)
      (Bool.casesOn (Nat.ble mag mQuarter96)
        -- mag > mQuarter96
        (Option.bind (pSqrtNat96 mag) fun sp =>
         Option.bind (halfAngle4_96 sp.1 sp.2) fun up =>
         sMatanPt96Large mag sp.1 sp.2 up.1 up.2)
        -- 0 < mag ≤ mQuarter96
        (let res := matanPosSeries96 mag 41 0 true pS96 pS96 0 0 0 0 0 0 0 0 0 0 0 0
         let (s0, s1, s2, phi) := res
         let f := SI96.subBand s0.1 s0.2.1 s0.2.2.1 (Nat.add s0.2.2.2 (ceilDivNat phi 83))
         let fp := SI96.subBand s1.1 (Nat.add s1.2.1 (ceilDivNat (Nat.mul phi 42) 85)) s1.2.2.1 s1.2.2.2
         let fpp := SI96.subBand s2.1 s2.2.1 s2.2.2.1 (Nat.add s2.2.2.2 (ceilDivNat (Nat.mul phi 1806) 87))
         some (f, fp, fpp)))
      -- mag = 0
      (some (.pos pS96 pS96,
             .neg (Nat.div pS96 3) (ceilDivNat pS96 3),
             .pos (Nat.div (Nat.mul 2 pS96) 5) (ceilDivNat (Nat.mul 2 pS96) 5))))
    -- negative x = -mag < 0
    (Bool.casesOn (Nat.ble (Nat.succ mag) mThreeQuarter96) none
      (let omr := Nat.sub pS96 mag
       let nTerms : Nat := Bool.casesOn (Nat.ble mag mQuarter96)
         (Bool.casesOn (Nat.ble mag mHalf96) 190 80) 40
       let res := matanNegSeries96 mag (Nat.succ nTerms) 0 pS96 pS96 0 0 0 0 0 0
       let ((flo, fhi), (fploN, fphiN), (fpplo, fpphi), phi) := res
       let tail1 := ceilDivNat (Nat.shiftLeft phi 96) omr
       let tail2 := ceilDivNat (Nat.shiftLeft tail1 96) omr
       let tail3 := ceilDivNat (Nat.shiftLeft tail2 96) omr
       let m := Nat.succ nTerms
       let f := SI96.pos flo (Nat.add fhi (ceilDivNat tail1 (Nat.add (Nat.mul 2 m) 1)))
       let fp := SI96.neg fploN (Nat.add fphiN (ceilDivNat (Nat.mul tail2 (Nat.succ m)) (Nat.add (Nat.mul 2 m) 3)))
       let fpp := SI96.pos fpplo (Nat.add fpphi (ceilDivNat (Nat.mul (Nat.mul tail3 (Nat.add m 2)) (Nat.succ m)) (Nat.add (Nat.mul 2 m) 5)))
       some (f, fp, fpp)))

def SI96.loEndPt : SI96 → Bool × Nat
  | .zero => (false, 0)
  | .pos l _ => (false, l)
  | .neg _ h => (true, h)
  | .mix l _ => (true, l)

def SI96.hiEndPt : SI96 → Bool × Nat
  | .zero => (false, 0)
  | .pos _ h => (false, h)
  | .neg l _ => (true, l)
  | .mix _ h => (false, h)

def SI96.hull (a b : SI96) : SI96 :=
  -- returns smallest SI96 containing [a.lo, b.hi]
  let (nl, ml) := a.loEndPt
  let (nh, mh) := b.hiEndPt
  Bool.casesOn nl
    (Bool.casesOn nh (.pos ml mh) (.pos ml mh)) -- nl=false => a.lo ≥ 0 => b.hi ≥ a.lo ≥ 0
    (Bool.casesOn nh
      (.mix ml mh) -- a.lo ≤ 0 ≤ b.hi
      (.neg mh ml)) -- both negative: [-ml, -mh]

def sMatanInterval96 (V : SI96) : Option (SI96 × SI96 × SI96) :=
  let (nl, ml) := V.loEndPt
  let (nh, mh) := V.hiEndPt
  match sMatanPt96 nl ml, sMatanPt96 nh mh with
  | some (fa, fpa, fppa), some (fb, fpb, fppb) =>
    -- matan antitone: [fb.lo, fa.hi]
    -- matanD monotone: [fpa.lo, fpb.hi]
    -- matanDD antitone: [fppb.lo, fppa.hi]
    some (SI96.hull fb fa, SI96.hull fpa fpb, SI96.hull fppb fppa)
  | _, _ => none

def sMatanJet96 (sb : SBox96) (A : SJet96) : Option SJet96 :=
  match sMatanInterval96 (sjetVal96 A) with
  | none => none
  | some (Fv, Fpv, _) =>
    match sMatanInterval96 (sVB96 sb A) with
    | none => none
    | some (_, Fpb, Fppb) => some (sUnaryJet96 sb A Fv Fpv Fpb Fppb)

/-! ## 6. Pure-`Nat` DAG Evaluator & `checkMatanTreeK` -/

def pPi2K : SI96 := .pos 124451306655252223495945759180 124451306656916014908745310271
def pPi4K : SI96 := .pos 62225653327229970935401557902 62225653328893762348201108992
def p8Mm1K : SI96 := .pos 641482436764437969594622718926 641482475239218249771670341104
def p4Mm1PiK : SI96 := .pos 102095100714315126907495758233 102095106848159468761840774726
def pGchi0K : SI96 := .pos 77246689473637395805984618552 77246700829251472650463597161
def pGchi1K : SI96 := .pos 9860478578138205273617914954 9860480651856130921972687128
def pSqrt2K : SI96 := .pos 112045541949572279837463876454 112045541949572279837463876455

@[inline] def wtLit7K (nd : OxI.NNode 6) : Option SJet96 :=
  match nd.a with
  | 0 => some (.const pPi2K)
  | 1 => some (.const pPi4K)
  | 2 => some (.const p8Mm1K)
  | 3 => some (.const p4Mm1PiK)
  | 4 => some (.const pGchi0K)
  | 5 => some (.const pGchi1K)
  | 6 => some (.const pSqrt2K)
  | _ => none

@[inline] def sKidsOK (len : Nat) (nd : OxI.NNode 6) : Bool :=
  Nat.ble (Nat.succ len) 4096 &&
  match nd.op with
  | 0 => true
  | 1 => Nat.ble (Nat.succ nd.a) 6
  | 2 | 3 | 4 => Nat.ble (Nat.succ nd.a) len && Nat.ble (Nat.succ nd.b) len
  | 5 | 12 => Nat.ble (Nat.succ nd.a) len
  | 7 => true
  | _ => false

def sRuleMatan96K (sb : SBox96) (st : StackK96) (nd : OxI.NNode 6) : Option SJet96 :=
  match nd.op with
  | 0 => some (.const (SI96.ofQR nd.p0))
  | 1 => sCoord96 sb nd.a
  | 2 =>
    match st.get nd.a, st.get nd.b with
    | some A, some B => some (sjetAdd96 A B)
    | _, _ => none
  | 3 =>
    match st.get nd.a, st.get nd.b with
    | some A, some B => some (sjetSub96 A B)
    | _, _ => none
  | 4 =>
    match st.get nd.a, st.get nd.b with
    | some A, some B => some (sMulJet96 sb A B)
    | _, _ => none
  | 5 =>
    match st.get nd.a with
    | some A => sInvJet96 sb A
    | none => none
  | 7 => wtLit7K nd
  | 12 =>
    match st.get nd.a with
    | some A => sMatanJet96 sb A
    | none => none
  | _ => none

def sFuseNodesMatan96K (sb : SBox96) : List (OxI.NNode 6) → StackK96 → Option StackK96
  | [], st => some st
  | nd :: rest, st =>
    Bool.casesOn (sKidsOK st.len nd) none
      (match sRuleMatan96K sb st nd with
       | some R => sFuseNodesMatan96K sb rest (st.push R)
       | none => none)

def sEvalRootMatan96K (b : CBox6) (nodes : List (OxI.NNode 6)) : Option SJet96 :=
  let sb := mkSBox96 b
  match sFuseNodesMatan96K sb nodes StackK96.empty with
  | some st => st.top
  | none => none

def SGrad96.get (g : SGrad96) (i : Fin 6) : SI96 :=
  match i.val with
  | 0 => g.g0 | 1 => g.g1 | 2 => g.g2 | 3 => g.g3 | 4 => g.g4 | _ => g.g5

def SHess96.get (h : SHess96) (i j : Fin 6) : SI96 :=
  let a := h.r012; let b := h.r345
  let lo := minNat i.val j.val
  let hi := maxNat i.val j.val
  match lo, hi with
  | 0, 0 => a.h00 | 0, 1 => a.h01 | 0, 2 => a.h02 | 0, 3 => a.h03 | 0, 4 => a.h04 | 0, 5 => a.h05
  | 1, 1 => a.h11 | 1, 2 => a.h12 | 1, 3 => a.h13 | 1, 4 => a.h14 | 1, 5 => a.h15
  | 2, 2 => a.h22 | 2, 3 => a.h23 | 2, 4 => a.h24 | 2, 5 => a.h25
  | 3, 3 => b.h33 | 3, 4 => b.h34 | 3, 5 => b.h35
  | 4, 4 => b.h44 | 4, 5 => b.h45
  | _, _ => b.h55

def SJet96.toPJet : SJet96 → OxI.PJet 6
  | .zero => ⟨⟨⟨0⟩, ⟨0⟩⟩, fun _ => ⟨⟨0⟩, ⟨0⟩⟩, fun _ _ => ⟨⟨0⟩, ⟨0⟩⟩⟩
  | .const v => ⟨v.toPQI, fun _ => ⟨⟨0⟩, ⟨0⟩⟩, fun _ _ => ⟨⟨0⟩, ⟨0⟩⟩⟩
  | .full v g h => ⟨v.toPQI, fun i => (g.get i).toPQI, fun i j => (h.get i j).toPQI⟩

end Kepler.Nli.Engines.OxCompact.SymK2K
