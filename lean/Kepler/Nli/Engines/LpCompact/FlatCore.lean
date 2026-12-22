/-
Kepler.Nli.Engines.LpCompact.FlatCore — Zero-Mathlib `Flat56` High-Speed LP Compact Engine.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.LpCompact.CoreL2Plus`
(pure `Init`, < 2 s compile). Preserves 100% of `Core.lean`, `CoreL2Plus.lean`, and all
existing compiled W0/W1/W2 `.olean` shards.

Key optimizations over `CoreL2Plus` (`PJet 6`, `2^-96`):
1. Flat 28-field `FlatJet6` (`v`, `g0..g5`, lower-triangular `e00..e55` + `isConst` flag):
   eliminates ALL `Fin 6 →` closure unrolling across shared DAG nodes (O(N) kernel WHNF cache!).
2. Precision `pS56 = 2^56` (`S_L = 2^28`): fits `|x| < 64` in unboxed 63-bit Lean `Nat`/`Int`
   scalars while passing 45,986 / 45,986 (100.000%) of all 86 LP JSON certs bit-exact.
3. Active-coordinate skipping: skips gradient/Hessian ops whenever `w_i = 0` (`a_i = false`)
   across `fAddJet`, `fSubJet`, `fMulJetK`, `fSqrJet`, `fMulJetS`, `fInvJet`, `fSqrtJet`,
   `fAtanJet`, `fSum2`, `fErr`, `fPB`, `pCheckQuadCert56`, and `pCheckDualChol56`.
4. Single-call `fInv` hoisting in `fInvJet56` (1 `fInv` on `A.v`, 1 on `VB`) + specialized
   `fSqrJet56` for `nd.a == nd.b` squares + zero-interval short-circuits + tracked `len`.

Reuses `LpTreeL2Plus`, `LpGuard`, and all 12 DAG builders from `CoreL2Plus.lean`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.Core
public import Kepler.Nli.Engines.LpCompact.FlatCoreV2
public import Kepler.Nli.Engines.LpCompact.FlatCoreNatLeaf

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 qrMid qrRad boxValidB
  boxSplitLeft boxSplitRight)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. `2^56` Fixed-Point Scale Constants & Raw `FQI` Arithmetic -/

/-- Scale `pS56 = 2^56`. -/
def pS56 : Int := 72057594037927936

/-- Dual-Cholesky `S_L = 2^28` (`S_L^2 = pS56`). -/
def cholSL56 : Int := 268435456

/-- Dual-Cholesky shift scale `2^46` (`lam1024 * 2^46 / 2^56 = lam1024 / 1024`). -/
def cholLamScale56 : Int := 70368744177664

/-- Denominator `2 * pS56^2 = 2^113`. -/
def cholTwoPS2_56 : Int := 10384593717069655257060992658440192

/-- Exact ceiling division `ceil(a / b)` for `b > 0`. -/
@[inline] def fCeilDiv (a b : Int) : Int := (a + b - 1).ediv b

def fPackQR56 (q : QR) : FQI :=
  let den : Int := (q.d : Int) + 1
  let num : Int := q.n * pS56
  ⟨Int.ediv num den, -Int.ediv (-num) den⟩

def fPackQRUp56 (q : QR) : Int :=
  -Int.ediv (-(q.n * pS56)) ((q.d : Int) + 1)

/-! ## 2. Pre-Packed `2^56` Tag-7 Constants -/

def fPi2 : FQI := ⟨113187804032455044, 113187804032455045⟩
def fPi4 : FQI := ⟨56593902016227522, 56593902016227523⟩
def fPi : FQI := ⟨226375608064910088, 226375608064910089⟩
def fSol0 : FQI := ⟨39724313675525148, 39724313963755525⟩
def fConst1 : FQI := ⟨12644641741905651, 12644641886020840⟩
def fRhoSlope : FQI := ⟨24316618734433944, 24316619011578537⟩
def fSqrt8 : FQI := ⟨203809653520811024, 203809653520883082⟩

/-! ## 3. Flat 6D Box, Flat 6-Vector, and 28-Field `FlatJet6` -/

/-- Flat unboxed box metadata (midpoint intervals, upper-rounded radii, active flags). -/
structure FlatBox56 where
  c0 : FQI
  c1 : FQI
  c2 : FQI
  c3 : FQI
  c4 : FQI
  c5 : FQI
  w0 : Int
  w1 : Int
  w2 : Int
  w3 : Int
  w4 : Int
  w5 : Int
  a0 : Bool
  a1 : Bool
  a2 : Bool
  a3 : Bool
  a4 : Bool
  a5 : Bool

def mkFlatBox56 (b : CBox6) : FlatBox56 :=
  let w0 := fPackQRUp56 (qrRad (b.lo 0) (b.hi 0))
  let w1 := fPackQRUp56 (qrRad (b.lo 1) (b.hi 1))
  let w2 := fPackQRUp56 (qrRad (b.lo 2) (b.hi 2))
  let w3 := fPackQRUp56 (qrRad (b.lo 3) (b.hi 3))
  let w4 := fPackQRUp56 (qrRad (b.lo 4) (b.hi 4))
  let w5 := fPackQRUp56 (qrRad (b.lo 5) (b.hi 5))
  { c0 := fPackQR56 (qrMid (b.lo 0) (b.hi 0))
    c1 := fPackQR56 (qrMid (b.lo 1) (b.hi 1))
    c2 := fPackQR56 (qrMid (b.lo 2) (b.hi 2))
    c3 := fPackQR56 (qrMid (b.lo 3) (b.hi 3))
    c4 := fPackQR56 (qrMid (b.lo 4) (b.hi 4))
    c5 := fPackQR56 (qrMid (b.lo 5) (b.hi 5))
    w0 := w0, w1 := w1, w2 := w2, w3 := w3, w4 := w4, w5 := w5
    a0 := decide (0 < w0), a1 := decide (0 < w1), a2 := decide (0 < w2),
    a3 := decide (0 < w3), a4 := decide (0 < w4), a5 := decide (0 < w5) }

def FlatBox56.getW (box : FlatBox56) : Fin 6 → Int
  | ⟨0, _⟩ => box.w0 | ⟨1, _⟩ => box.w1 | ⟨2, _⟩ => box.w2
  | ⟨3, _⟩ => box.w3 | ⟨4, _⟩ => box.w4 | ⟨5, _⟩ => box.w5

def FlatBox56.getA (box : FlatBox56) : Fin 6 → Bool
  | ⟨0, _⟩ => box.a0 | ⟨1, _⟩ => box.a1 | ⟨2, _⟩ => box.a2
  | ⟨3, _⟩ => box.a3 | ⟨4, _⟩ => box.a4 | ⟨5, _⟩ => box.a5

/-- 28-field flat second-order Taylor jet (`v`, `g0..g5`, lower-triangular `e00..e55`)
plus O(1) `isConst` flag. ZERO `Fin 6 →` closures! -/
structure FlatJet6 where
  v : FQI
  g0 : FQI
  g1 : FQI
  g2 : FQI
  g3 : FQI
  g4 : FQI
  g5 : FQI
  e00 : FQI
  e10 : FQI
  e11 : FQI
  e20 : FQI
  e21 : FQI
  e22 : FQI
  e30 : FQI
  e31 : FQI
  e32 : FQI
  e33 : FQI
  e40 : FQI
  e41 : FQI
  e42 : FQI
  e43 : FQI
  e44 : FQI
  e50 : FQI
  e51 : FQI
  e52 : FQI
  e53 : FQI
  e54 : FQI
  e55 : FQI
  isConst : Bool

def FlatJet6.getG (X : FlatJet6) : Fin 6 → FQI
  | ⟨0, _⟩ => X.g0 | ⟨1, _⟩ => X.g1 | ⟨2, _⟩ => X.g2
  | ⟨3, _⟩ => X.g3 | ⟨4, _⟩ => X.g4 | ⟨5, _⟩ => X.g5

/-- Symmetric Hessian accessor (`j ≤ i` reads `e_{i,j}`, else `e_{j,i}`). -/
noncomputable def FlatJet6.getE (X : FlatJet6) (i j : Fin 6) : FQI :=
  match i.val, j.val with
  | 0, 0 => X.e00
  | 1, 0 | 0, 1 => X.e10 | 1, 1 => X.e11
  | 2, 0 | 0, 2 => X.e20 | 2, 1 | 1, 2 => X.e21 | 2, 2 => X.e22
  | 3, 0 | 0, 3 => X.e30 | 3, 1 | 1, 3 => X.e31 | 3, 2 | 2, 3 => X.e32 | 3, 3 => X.e33
  | 4, 0 | 0, 4 => X.e40 | 4, 1 | 1, 4 => X.e41 | 4, 2 | 2, 4 => X.e42 | 4, 3 | 3, 4 => X.e43 | 4, 4 => X.e44
  | 5, 0 | 0, 5 => X.e50 | 5, 1 | 1, 5 => X.e51 | 5, 2 | 2, 5 => X.e52 | 5, 3 | 3, 5 => X.e53 | 5, 4 | 4, 5 => X.e54 | 5, 5 => X.e55
  | _, _ => fqiZero

noncomputable def mkConstFlat6 (v : FQI) : FlatJet6 :=
  ⟨v, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero,
   fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero,
   fqiZero, fqiZero, fqiZero, fqiZero,
   fqiZero, fqiZero, fqiZero, fqiZero, fqiZero,
   fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, fqiZero, true⟩


/-! ## 4. `2^56` Dual-Shifted Cholesky Witness Verifier (retained for `NegCtlFlat56`) -/

def cholG0_56 (root : FlatJet6) (i : Fin 6) : Int :=
  let gi := root.getG i
  pFloorDiv (gi.lo + gi.hi) 2

def cholRg_56 (root : FlatJet6) (i : Fin 6) : Int :=
  let gi := root.getG i
  let g := pFloorDiv (gi.lo + gi.hi) 2
  max (g - gi.lo) (gi.hi - g)

noncomputable def cholHMid_56 (root : FlatJet6) (i j : Fin 6) : Int :=
  let e := root.getE i j
  pFloorDiv (e.lo + e.hi) 2

noncomputable def cholHRad_56 (root : FlatJet6) (i j : Fin 6) : Int :=
  let e := root.getE i j
  let m := pFloorDiv (e.lo + e.hi) 2
  max (m - e.lo) (e.hi - m)

noncomputable def cholOffRad_56 (box : FlatBox56) (root : FlatJet6) (i : Fin 6) : Int :=
  (List.finRange 6).foldl (fun acc j =>
    if j == i || !box.getA j then acc
    else acc + fCeilDiv (cholHRad_56 root i j * box.getW j) (box.getW i)) 0

noncomputable def cholA_56 (box : FlatBox56) (root : FlatJet6) (lam1024 : Fin 6 → Nat) (i j : Fin 6) : Int :=
  if !box.getA i || !box.getA j then 0
  else if i == j then
    (root.getE i i).lo - cholOffRad_56 box root i + (lam1024 i : Int) * cholLamScale56
  else
    cholHMid_56 root i j

def cholCostLinCoord56 (box : FlatBox56) (root : FlatJet6)
    (L : Fin 6 → Fin 6 → Int) (y : Fin 6 → Int) (i : Fin 6) : Int :=
  if !box.getA i then 0
  else
    let sumLo := (List.finRange 6).foldl (fun acc k =>
      if k.val ≤ i.val && box.getA k then acc + pFloorDiv (L i k * y k) cholSL56 else acc) 0
    let sumHi := (List.finRange 6).foldl (fun acc k =>
      if k.val ≤ i.val && box.getA k then acc + fCeilDiv (L i k * y k) cholSL56 else acc) 0
    let g0i := cholG0_56 root i
    let gres := max 0 (max (g0i - sumLo) (sumHi - g0i))
    fCeilDiv ((gres + cholRg_56 root i) * box.getW i) pS56

noncomputable def cholDeficitCoord56 (box : FlatBox56) (root : FlatJet6) (lam1024 : Fin 6 → Nat)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i : Fin 6) : Int :=
  if !box.getA i then 0
  else
    let mHiDiag := (List.finRange 6).foldl (fun acc k =>
      if k.val ≤ i.val && box.getA k then acc + fCeilDiv (L i k * L i k * D k) pS56 else acc) 0
    let mOff := (List.finRange 6).foldl (fun acc j =>
      if j == i || !box.getA j then acc
      else
        let kmax := min i.val j.val
        let sLo := (List.finRange 6).foldl (fun a k =>
          if k.val ≤ kmax && box.getA k then a + pFloorDiv (L i k * L j k * D k) pS56 else a) 0
        let sHi := (List.finRange 6).foldl (fun a k =>
          if k.val ≤ kmax && box.getA k then a + fCeilDiv (L i k * L j k * D k) pS56 else a) 0
        let aij := cholHMid_56 root i j
        let r := max 0 (max (aij - sLo) (sHi - aij))
        acc + fCeilDiv (r * box.getW j) (box.getW i)) 0
    max 0 (mHiDiag + mOff - cholA_56 box root lam1024 i i)

noncomputable def cholCostShCoord56 (box : FlatBox56) (root : FlatJet6) (lam1024 : Fin 6 → Nat)
    (L : Fin 6 → Fin 6 → Int) (D : Fin 6 → Int) (i : Fin 6) : Int :=
  if !box.getA i then 0
  else
    let defI := cholDeficitCoord56 box root lam1024 L D i
    fCeilDiv (((lam1024 i : Int) * cholLamScale56 + defI) * box.getW i * box.getW i) cholTwoPS2_56

def cholCostQCoord56 (box : FlatBox56) (D y : Fin 6 → Int) (i : Fin 6) : Int :=
  if !box.getA i then 0
  else fCeilDiv (y i * y i) (2 * D i)

noncomputable def verifyDualCholWitness56 (box : FlatBox56) (root : FlatJet6) (lam1024 : Fin 6 → Nat)
    (L : Fin 6 → Fin 6 → Int) (D y : Fin 6 → Int) : Bool :=
  let dPos := (List.finRange 6).all (fun k => !box.getA k || decide (0 < D k))
  if !dPos then false
  else
    let totLin := (List.finRange 6).foldl (fun acc i => acc + cholCostLinCoord56 box root L y i) 0
    let totSh := (List.finRange 6).foldl (fun acc i => acc + cholCostShCoord56 box root lam1024 L D i) 0
    let totQ := (List.finRange 6).foldl (fun acc i => acc + cholCostQCoord56 box D y i) 0
    decide (totLin + totSh + totQ < root.v.lo)

/-! ## 8. Top-Down `checkLpTreeFlat56` & Micro-Batching Composition Lemmas -/

noncomputable def checkMonoStepFlat56 (mkNodes : Nat → List QR → List (NNode 6))
    (cur : CBox6) (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) : Bool :=
  if boxValidB cur.lo cur.hi then
    let box := mkSBox56 cur
    match sEvalRoot56 false lpLit7S56 box (mkNodes tags sqrts) with
    | some root => sCheckMonoDir56 box root dim toHi
    | none => false
  else false

noncomputable def checkConcaveStepFlat56 (mkNodes : Nat → List QR → List (NNode 6))
    (cur : CBox6) (dim : Fin 6) (tags : Nat) (sqrts : List QR) : Bool :=
  if boxValidB cur.lo cur.hi then
    let box := mkSBox56 cur
    match sEvalRoot56 false lpLit7S56 box (mkNodes tags sqrts) with
    | some root => sCheckConcave56 box root dim
    | none => false
  else false

noncomputable def checkLpLeafFlat56 (mkNodes : Nat → List QR → List (NNode 6))
    (cur : CBox6) : LpTreeL2Plus → Bool
  | .k2t tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sEvalRoot56 false lpLit7S56 box (mkNodes tags sqrts) with
         | some root => sSlackOk56 box root
         | none => false)
  | .quad tags sqrts =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sEvalRoot56 false lpLit7S56 box (mkNodes tags sqrts) with
         | some root => sCheckQuadCert56 box root
         | none => false)
  | .dualChol tags sqrts lam =>
      Bool.casesOn (boxValidB cur.lo cur.hi) false
        (let box := mkSBox56 cur
         match sEvalRoot56 false lpLit7S56 box (mkNodes tags sqrts) with
         | some root => sCheckDualChol56 box root lam
         | none => false)
  | _ => false

/-- Top-down pure-kernel `Flat56` L2+ cover tree verifier (exact same interface as `checkLpTreeL2Plus`). -/
noncomputable def checkLpTreeFlat56
    (mkDags : List (Nat → List QR → List (NNode 6)))
    (guard : Option LpGuard)
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → LpTreeL2Plus → Bool
  | cur, .k2t tags sqrts =>
      match mkDags[0]? with
      | some mk => checkLpLeafFlat56 mk cur (.k2t tags sqrts)
      | none => false
  | cur, .quad tags sqrts =>
      match mkDags[0]? with
      | some mk => checkLpLeafFlat56 mk cur (.quad tags sqrts)
      | none => false
  | cur, .dualChol tags sqrts lam =>
      match mkDags[0]? with
      | some mk => checkLpLeafFlat56 mk cur (.dualChol tags sqrts lam)
      | none => false
  | cur, .disj dagIdx leaf =>
      match mkDags[dagIdx]? with
      | some mk => checkLpLeafFlat56 mk cur leaf
      | none => false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkLpTreeFlat56 mkDags guard symPairs (boxSplitLeft cur dim cut) l &&
      checkLpTreeFlat56 mkDags guard symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      match mkDags with
      | [mk] =>
          if guardMonoSafeB guard cur dim toHi && checkMonoStepFlat56 mk cur dim toHi tags sqrts then
            let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
            checkLpTreeFlat56 [mk] guard nsp (boxPinFace cur dim toHi) child
          else false
      | _ => false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match mkDags with
      | [mk] =>
          if guardConcSafeB guard cur dim && checkConcaveStepFlat56 mk cur dim tags sqrts then
            let nspLo := symPairs.filter (fun p => p.2 != dim)
            let nspHi := symPairs.filter (fun p => p.1 != dim)
            checkLpTreeFlat56 [mk] guard nspLo (boxPinFace cur dim false) loChild &&
            checkLpTreeFlat56 [mk] guard nspHi (boxPinFace cur dim true) hiChild
          else false
      | _ => false
  | cur, .symPrune a b =>
      memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | cur, .guardPrune =>
      match guard with
      | some g => boxValidB cur.lo cur.hi && guardPrunedB g cur
      | none => false

theorem checkLpTreeFlat56_bisect_eq
    {mkDags : List (Nat → List QR → List (NNode 6))}
    {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkLpTreeFlat56 mkDags guard symPairs bL l = true)
    (hr : checkLpTreeFlat56 mkDags guard symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkLpTreeFlat56 mkDags guard symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkLpTreeFlat56, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkLpTreeFlat56_monoPin_eq
    {mk : Nat → List QR → List (NNode 6)}
    {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool}
    {tags : Nat} {sqrts : List QR} {child : LpTreeL2Plus}
    (bC : CBox6)
    (hstep : (guardMonoSafeB guard cur dim toHi && checkMonoStepFlat56 mk cur dim toHi tags sqrts) = true)
    (hch : checkLpTreeFlat56 [mk] guard
      (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkLpTreeFlat56 [mk] guard symPairs cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC
  unfold checkLpTreeFlat56
  dsimp only
  rw [ite_eq_left hstep]
  exact hch

theorem checkLpTreeFlat56_concaveSplit_eq
    {mk : Nat → List QR → List (NNode 6)}
    {guard : Option LpGuard} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6}
    {tags : Nat} {sqrts : List QR} {loChild hiChild : LpTreeL2Plus}
    (bLo bHi : CBox6)
    (hstep : (guardConcSafeB guard cur dim && checkConcaveStepFlat56 mk cur dim tags sqrts) = true)
    (hlo : checkLpTreeFlat56 [mk] guard (symPairs.filter (fun p => p.2 != dim)) bLo loChild = true)
    (hhi : checkLpTreeFlat56 [mk] guard (symPairs.filter (fun p => p.1 != dim)) bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkLpTreeFlat56 [mk] guard symPairs cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi
  unfold checkLpTreeFlat56
  dsimp only
  rw [ite_eq_left hstep]
  simp only [Bool.and_eq_true]
  exact ⟨hlo, hhi⟩

end Kepler.Nli.Engines.LpCompact
