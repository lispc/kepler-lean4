/-
Kepler.Nli.OxCompact.Masters.PJet2Flat56Sound — Soundness Bridge for Direct 2D `SJet2` (`PJet2Flat56Core`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.OxCompact.Masters.PJet2Flat56Core
public import Kepler.Nli.Certs.OxCompact.Masters.PJet2Sound
public import Kepler.Nli.Engines.LpCompact.FlatCoreV2Sound

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false

/-! ## 1. Embedding `SBox2` / `SJet2` into `FlatCoreV2`'s `SBox56` / `SJet56` -/

private def box2To6 (b : CBox2) : CBox6 :=
  ⟨vec6 (b.lo 0) (b.lo 1) dZero dZero dZero dZero, vec6 (b.hi 0) (b.hi 1) dZero dZero dZero dZero⟩

private def embedSBox2 (sb : SBox2) : SBox56 :=
  ⟨⟨sb.c0, sb.c1, .zero, .zero, .zero, .zero⟩, ⟨sb.w0, sb.w1, 0, 0, 0, 0⟩,
   ⟨decide (0 < sb.w0), decide (0 < sb.w1), false, false, false, false⟩⟩

private def embedSJet2 : SJet2 → SJet56
  | .const v => .const v
  | .lin v g0 g1 => .lin v ⟨g0, g1, .zero, .zero, .zero, .zero⟩
  | .full v g0 g1 e00 e10 e11 =>
      .full v ⟨g0, g1, .zero, .zero, .zero, .zero⟩ ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none, none, none⟩

private def proj6To2 (x : Fin 6 → ℝ) : Fin 2 → ℝ := vec2 (x 0) (x 1)
private def pull2To6 (f : (Fin 2 → ℝ) → ℝ) : (Fin 6 → ℝ) → ℝ := fun x => f (proj6To2 x)

private def S2Encl (b : CBox2) (f : (Fin 2 → ℝ) → ℝ) (X : SJet2) : Prop :=
  V2Sound.SActiveEncl (embedSBox2 (mkSBox2 b)) (box2To6 b) (pull2To6 f) (embedSJet2 X)

private theorem boxValidB_box2To6 {b : CBox2} (hv : box2ValidB b = true) :
    boxValidB (box2To6 b).lo (box2To6 b).hi = true := by
  unfold box2ValidB at hv; simp only [Bool.and_eq_true] at hv
  unfold boxValidB; rw [List.all_eq_true]; intro i _
  fin_cases i <;> first | exact hv.1 | exact hv.2 | exact (by decide : dZero.le dZero = true)

private theorem embedSBox2_ok {b : CBox2} (hv : box2ValidB b = true) :
    V2Sound.SBoxOk (embedSBox2 (mkSBox2 b)) (box2To6 b) := by
  rw [← show mkSBox56 (box2To6 b) = embedSBox2 (mkSBox2 b) by rw [mkSBox56_eq]; rfl]
  exact V2Sound.mkSBox56_ok (boxValidB_box2To6 hv)

private theorem box2Mem_to_V2 {b : CBox2} {x : Fin 2 → ℝ} (hx : box2Mem b x) :
    V2Sound.boxMemV2 (box2To6 b) (vec6 (x 0) (x 1) 0 0 0 0) := by
  have hd0 : (V2Sound.qrToQ dZero : ℝ) = 0 := by change (qrVal dZero : ℝ) = 0; rw [qrVal_eq_div]; dsimp [dZero]; norm_num
  intro i; fin_cases i <;>
    first
    | exact hx 0
    | exact hx 1
    | exact (by change (V2Sound.qrToQ dZero : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (V2Sound.qrToQ dZero : ℝ); rw [hd0]; exact ⟨le_rfl, le_rfl⟩)

private theorem sActiveEncl_transfer {box : SBox56} {b : CBox6} {f : (Fin 6 → ℝ) → ℝ}
    {X Y : SJet56} (h : V2Sound.SActiveEncl box b f X)
    (hval : Y.val = X.val)
    (hg : ∀ i : Fin 6, box.a.get i = true → Y.getG i = X.getG i)
    (he : ∀ i j : Fin 6, box.a.get i = true → box.a.get j = true → Y.getE i j = X.getE i j)
    (hc : ∀ v, Y = .const v → ∃ v', X = .const v')
    (hl : ∀ v g, Y = .lin v g → ∃ v' g', X = .lin v' g')
    (hr : ∀ v g e, Y = .full v g e →
      (box.a.a3 = true → e.r3.isSome = true) ∧ (box.a.a4 = true → e.r4.isSome = true) ∧ (box.a.a5 = true → e.r5.isSome = true)) :
    V2Sound.SActiveEncl box b f Y where
  diff2 := h.diff2
  v_mem := by rw [hval]; exact h.v_mem
  g_mem := fun i hi => by rw [hg i hi]; exact h.g_mem i hi
  e_mem := fun i j hi hj ξ hξ => by rw [he i j hi hj]; exact h.e_mem i j hi hj ξ hξ
  const_ok := fun v hY => let ⟨v', hX⟩ := hc v hY; h.const_ok v' hX
  lin_ok := fun v g hY => let ⟨v', g', hX⟩ := hl v g hY; h.lin_ok v' g' hX
  hess_rows := hr

private theorem row0Sum_embed (sb : SBox2) (e00 e10 e11 : SI) :
    row0Sum (embedSBox2 sb).w ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none, none, none⟩ = s2Row0 sb.w0 sb.w1 e00 e10 := by
  simp [row0Sum, s2Row0, embedSBox2, wAbs]

private theorem row1Sum_embed (sb : SBox2) (e00 e10 e11 : SI) :
    row1Sum (embedSBox2 sb).w ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none, none, none⟩ = s2Row1 sb.w0 sb.w1 e10 e11 := by
  simp [row1Sum, s2Row1, embedSBox2, wAbs]

private theorem gradSum56_embed (sb : SBox2) (g0 g1 : SI) :
    gradSum56 (embedSBox2 sb).w ⟨g0, g1, .zero, .zero, .zero, .zero⟩ = natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1) := by
  simp [gradSum56, embedSBox2, wAbs]

private theorem hessErr56_embed (sb : SBox2) (e00 e10 e11 : SI) :
    hessErr56 (embedSBox2 sb) ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none, none, none⟩ =
      natCeilShift57 (sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 + sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11) := by
  have hm : ∀ (w r : Nat), (if decide (0 < w) = true then w * r else 0) = w * r := fun w r => by
    by_cases h : 0 < w
    · simp [h]
    · have : w = 0 := by omega
      simp [this]
  dsimp only [hessErr56]; rw [row0Sum_embed, row1Sum_embed]
  change natCeilShift57 ((if decide (0 < sb.w0) = true then sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 else 0) +
    (if decide (0 < sb.w1) = true then sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11 else 0) + 0) = _
  rw [hm, hm, Nat.add_zero]

private theorem sVB56_embed (sb : SBox2) (X : SJet2) :
    sVB56Spec (embedSBox2 sb) (embedSJet2 X) =
      match X with
      | .const v => v
      | .lin v g0 g1 => siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1))
      | .full v g0 g1 e00 e10 e11 =>
          siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1) +
            natCeilShift57 (sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 + sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11)) := by
  cases X <;> simp [sVB56Spec, embedSJet2, gradSum56_embed, hessErr56_embed]

private theorem s2SlackOk_pos {b : CBox2} (hv : box2ValidB b = true)
    {f : (Fin 2 → ℝ) → ℝ} {X : SJet2} (h : S2Encl b f X) (hok : s2SlackOk (mkSBox2 b) X = true) :
    ∀ x, box2Mem b x → 0 < f x := by
  have hok56 : sSlackOk56 (embedSBox2 (mkSBox2 b)) (embedSJet2 X) = true := by
    rw [sSlackOk56_eq]; unfold sSlackOk56Spec; unfold s2SlackOk at hok
    have hval : (embedSJet2 X).val = X.val := by cases X <;> rfl
    have hinfl : sInfl56 (embedSBox2 (mkSBox2 b)) (embedSJet2 X) = s2Infl (mkSBox2 b) X := by
      cases X <;> simp [sInfl56, s2Infl, embedSJet2, gradSum56_embed, hessErr56_embed]
    rw [hval, hinfl]; exact hok
  have hpos := V2Sound.sSlackOk56_pos (embedSBox2_ok hv) h hok56
  intro x hx
  have hp := hpos (vec6 (x 0) (x 1) 0 0 0 0) (box2Mem_to_V2 hx)
  have hpr : proj6To2 (vec6 (x 0) (x 1) 0 0 0 0) = x := funext fun i => by fin_cases i <;> rfl
  change 0 < f (proj6To2 (vec6 (x 0) (x 1) 0 0 0 0)) at hp; rwa [hpr] at hp

/-! ## 2. Operation Soundness Lemmas (Directly Reusing `FlatCoreV2Sound`) -/

private theorem s2_const {b : CBox2} (k : ℝ) {v : SI} (hv : V2Sound.siMem v k) : S2Encl b (fun _ => k) (.const v) :=
  V2Sound.sActiveEncl_const k hv

private theorem s2_var0 {b : CBox2} (hv : box2ValidB b = true) :
    S2Encl b (fun x => x 0) (if 0 < (mkSBox2 b).w0 then .lin (mkSBox2 b).c0 siOne56 .zero else .const (mkSBox2 b).c0) := by
  by_cases hw : 0 < (mkSBox2 b).w0 <;>
    (simp only [hw, ↓reduceIte]; exact V2Sound.sActiveEncl_coord (embedSBox2_ok hv) 0 (by simp [mkCoordS56, embedSBox2, embedSJet2, hw]))

private theorem s2_var1 {b : CBox2} (hv : box2ValidB b = true) :
    S2Encl b (fun x => x 1) (if 0 < (mkSBox2 b).w1 then .lin (mkSBox2 b).c1 .zero siOne56 else .const (mkSBox2 b).c1) := by
  by_cases hw : 0 < (mkSBox2 b).w1 <;>
    (simp only [hw, ↓reduceIte]; exact V2Sound.sActiveEncl_coord (embedSBox2_ok hv) 1 (by simp [mkCoordS56, embedSBox2, embedSJet2, hw]))

private theorem s2_add {b : CBox2} (hv : box2ValidB b = true) {f g : (Fin 2 → ℝ) → ℝ} {A B : SJet2}
    (hA : S2Encl b f A) (hB : S2Encl b g B) : S2Encl b (fun x => f x + g x) (s2Add A B) := by
  unfold S2Encl; rw [show embedSJet2 (s2Add A B) = sAddJet56 (embedSJet2 A) (embedSJet2 B) by cases A <;> cases B <;> rfl]
  exact V2Sound.sActiveEncl_add (embedSBox2_ok hv) hA hB

private theorem s2_addC {b : CBox2} (hv : box2ValidB b = true) {f : (Fin 2 → ℝ) → ℝ} {A : SJet2} {k : ℝ} {c : SI}
    (hA : S2Encl b f A) (hc : V2Sound.siMem c k) : S2Encl b (fun x => f x + k) (s2AddC A c) := by
  rw [show s2AddC A c = s2Add A (.const c) by cases A <;> rfl]; exact s2_add hv hA (s2_const k hc)

private theorem s2_sub {b : CBox2} (hv : box2ValidB b = true) {f g : (Fin 2 → ℝ) → ℝ} {A B : SJet2}
    (hA : S2Encl b f A) (hB : S2Encl b g B) : S2Encl b (fun x => f x - g x) (s2Sub A B) := by
  unfold S2Encl; rw [show embedSJet2 (s2Sub A B) = sSubJet56 (embedSJet2 A) (embedSJet2 B) by cases A <;> cases B <;> rfl]
  exact V2Sound.sActiveEncl_sub (embedSBox2_ok hv) hA hB

private theorem s2_neg {b : CBox2} (hv : box2ValidB b = true) {f : (Fin 2 → ℝ) → ℝ} {A : SJet2}
    (hA : S2Encl b f A) : S2Encl b (fun x => -f x) (s2Neg A) := by
  have hneg : ∀ x : SI, siSub .zero x = siNeg x := fun x => by cases x <;> rfl
  rw [show (fun x => -f x) = (fun x => (0 : ℝ) - f x) from funext fun _ => by ring,
      show s2Neg A = s2Sub (.const .zero) A by cases A <;> simp [s2Sub, s2Neg, hneg]]
  exact s2_sub hv (s2_const 0 V2Sound.siMem_zero) hA

private theorem s2_mulK {b : CBox2} (hv : box2ValidB b = true) {f : (Fin 2 → ℝ) → ℝ} {A : SJet2} {k : ℝ} {c : SI}
    (hA : S2Encl b f A) (hc : V2Sound.siMem c k) : S2Encl b (fun x => f x * k) (s2MulK A c) := by
  unfold S2Encl; rw [show embedSJet2 (s2MulK A c) = sMulJetK56 (embedSJet2 A) c by cases c <;> cases A <;> rfl]
  exact V2Sound.sActiveEncl_mulK (embedSBox2_ok hv) hA (s2_const (b := b) k hc)

private theorem s2_sqr {b : CBox2} (hv : box2ValidB b = true) {f : (Fin 2 → ℝ) → ℝ} {A : SJet2}
    (hA : S2Encl b f A) : S2Encl b (fun x => f x * f x) (s2Sqr (mkSBox2 b) A) := by
  have h := V2Sound.sActiveEncl_sqr (embedSBox2_ok hv) hA; set sb := mkSBox2 b
  refine sActiveEncl_transfer h (by cases A <;> rfl)
    (fun i hi => by cases A <;> fin_cases i <;> simp [embedSBox2, SBoxA.get, embedSJet2, sSqrJet56, s2Sqr, SJet56.getG, SVec6.get] at hi ⊢)
    ?_ (fun v hY => by cases A <;> simp [s2Sqr, embedSJet2] at hY; exact ⟨_, rfl⟩)
    (fun _ _ hY => by cases A <;> simp [s2Sqr, embedSJet2] at hY)
    (fun _ _ _ hY => by cases A <;> simp [s2Sqr, embedSJet2] at hY <;> (rcases hY with ⟨_, _, rfl⟩; simp [embedSBox2]))
  intro i j hi hj
  cases A with
  | const _ => rfl
  | lin _ _ _ => fin_cases i <;> fin_cases j <;> simp [embedSBox2, SBoxA.get] at hi hj <;> rfl
  | full v g0 g1 e00 e10 e11 =>
    have hvb := sVB56_embed sb (.full v g0 g1 e00 e10 e11); dsimp only [embedSJet2] at hvb
    have hr0 := row0Sum_embed sb e00 e10 e11; have hr1 := row1Sum_embed sb e00 e10 e11
    fin_cases i <;> fin_cases j <;> simp only [embedSBox2, SBoxA.get, Bool.false_eq_true] at hi hj <;>
      (dsimp only [embedSJet2, sSqrJet56, s2Sqr, sSqrFullH, SJet56.getE, SHess6.get, sPB56Spec, s2SqE, sSqE56]; rw [hvb, hr0, hr1]; simp only [sb, embedSBox2, hi, hj, ↓reduceIte])

private theorem s2_mul_lin_full {b : CBox2} {f : (Fin 6 → ℝ) → ℝ}
    (av ag0 ag1 bv bg0 bg1 b00 b10 b11 : SI)
    (h : V2Sound.SActiveEncl (embedSBox2 (mkSBox2 b)) (box2To6 b) f
      (sMulJetS56 (embedSBox2 (mkSBox2 b)) (embedSJet2 (.lin av ag0 ag1)) (embedSJet2 (.full bv bg0 bg1 b00 b10 b11)))) :
    V2Sound.SActiveEncl (embedSBox2 (mkSBox2 b)) (box2To6 b) f
      (embedSJet2 (s2Mul (mkSBox2 b) (.lin av ag0 ag1) (.full bv bg0 bg1 b00 b10 b11))) := by
  set sb := mkSBox2 b
  have hva := sVB56_embed sb (.lin av ag0 ag1); dsimp only [embedSJet2] at hva
  have hr0 := row0Sum_embed sb b00 b10 b11; have hr1 := row1Sum_embed sb b00 b10 b11
  refine sActiveEncl_transfer h rfl (fun i hi => by fin_cases i <;> simp [embedSBox2, SBoxA.get] at hi <;> rfl) ?_
    (by simp [s2Mul, embedSJet2]) (by simp [s2Mul, embedSJet2]) (fun _ _ _ hY => by simp [s2Mul, embedSJet2] at hY; rcases hY with ⟨_, _, rfl⟩; simp [embedSBox2])
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp only [embedSBox2, SBoxA.get, Bool.false_eq_true] at hi hj <;>
    (dsimp only [embedSJet2, sMulJetS56, s2Mul, sMulFullH, SJet56.getE, SHess6.get, sPB56Spec, sMulE56, sHessZero, sRow012Zero]; rw [hva, hr0, hr1]; simp only [sb, embedSBox2, hi, hj, ↓reduceIte]; rfl)

private theorem s2_mul_full_lin {b : CBox2} {f : (Fin 6 → ℝ) → ℝ}
    (av ag0 ag1 a00 a10 a11 bv bg0 bg1 : SI)
    (h : V2Sound.SActiveEncl (embedSBox2 (mkSBox2 b)) (box2To6 b) f
      (sMulJetS56 (embedSBox2 (mkSBox2 b)) (embedSJet2 (.full av ag0 ag1 a00 a10 a11)) (embedSJet2 (.lin bv bg0 bg1)))) :
    V2Sound.SActiveEncl (embedSBox2 (mkSBox2 b)) (box2To6 b) f
      (embedSJet2 (s2Mul (mkSBox2 b) (.full av ag0 ag1 a00 a10 a11) (.lin bv bg0 bg1))) := by
  set sb := mkSBox2 b
  have hvb := sVB56_embed sb (.lin bv bg0 bg1); dsimp only [embedSJet2] at hvb
  have hr0 := row0Sum_embed sb a00 a10 a11; have hr1 := row1Sum_embed sb a00 a10 a11
  refine sActiveEncl_transfer h rfl (fun i hi => by fin_cases i <;> simp [embedSBox2, SBoxA.get] at hi <;> rfl) ?_
    (by simp [s2Mul, embedSJet2]) (by simp [s2Mul, embedSJet2]) (fun _ _ _ hY => by simp [s2Mul, embedSJet2] at hY; rcases hY with ⟨_, _, rfl⟩; simp [embedSBox2])
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp only [embedSBox2, SBoxA.get, Bool.false_eq_true] at hi hj <;>
    (dsimp only [embedSJet2, sMulJetS56, s2Mul, sMulFullH, SJet56.getE, SHess6.get, sPB56Spec, sMulE56, sHessZero, sRow012Zero]; rw [hvb, hr0, hr1]; simp only [sb, embedSBox2, hi, hj, ↓reduceIte]; rfl)

private theorem s2_mul_full_full {b : CBox2} {f : (Fin 6 → ℝ) → ℝ}
    (av ag0 ag1 a00 a10 a11 bv bg0 bg1 b00 b10 b11 : SI)
    (h : V2Sound.SActiveEncl (embedSBox2 (mkSBox2 b)) (box2To6 b) f
      (sMulJetS56 (embedSBox2 (mkSBox2 b)) (embedSJet2 (.full av ag0 ag1 a00 a10 a11)) (embedSJet2 (.full bv bg0 bg1 b00 b10 b11)))) :
    V2Sound.SActiveEncl (embedSBox2 (mkSBox2 b)) (box2To6 b) f
      (embedSJet2 (s2Mul (mkSBox2 b) (.full av ag0 ag1 a00 a10 a11) (.full bv bg0 bg1 b00 b10 b11))) := by
  set sb := mkSBox2 b
  have hva := sVB56_embed sb (.full av ag0 ag1 a00 a10 a11); have hvb := sVB56_embed sb (.full bv bg0 bg1 b00 b10 b11)
  dsimp only [embedSJet2] at hva hvb
  have ha0 := row0Sum_embed sb a00 a10 a11; have ha1 := row1Sum_embed sb a00 a10 a11; have hb0 := row0Sum_embed sb b00 b10 b11; have hb1 := row1Sum_embed sb b00 b10 b11
  refine sActiveEncl_transfer h rfl (fun i hi => by fin_cases i <;> simp [embedSBox2, SBoxA.get] at hi <;> rfl) ?_
    (by simp [s2Mul, embedSJet2]) (by simp [s2Mul, embedSJet2]) (fun _ _ _ hY => by simp [s2Mul, embedSJet2] at hY; rcases hY with ⟨_, _, rfl⟩; simp [embedSBox2])
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp only [embedSBox2, SBoxA.get, Bool.false_eq_true] at hi hj <;>
    (dsimp only [embedSJet2, sMulJetS56, s2Mul, sMulFullH, SJet56.getE, SHess6.get, sPB56Spec, sMulE56, s2MulE]; rw [hva, hvb, ha0, ha1, hb0, hb1]; simp only [sb, embedSBox2, hi, hj, ↓reduceIte])

private theorem s2_mul {b : CBox2} (hv : box2ValidB b = true) {f g : (Fin 2 → ℝ) → ℝ} {A B : SJet2}
    (hA : S2Encl b f A) (hB : S2Encl b g B) : S2Encl b (fun x => f x * g x) (s2Mul (mkSBox2 b) A B) := by
  have h := V2Sound.sActiveEncl_mulS (embedSBox2_ok hv) hA hB; set sb := mkSBox2 b
  cases A with
  | const av => unfold S2Encl; rw [show embedSJet2 (s2Mul sb (.const av) B) = sMulJetS56 (embedSBox2 sb) (embedSJet2 (.const av)) (embedSJet2 B) by cases av <;> cases B <;> rfl]; exact h
  | lin av ag0 ag1 =>
    cases B with
    | const bv => unfold S2Encl; rw [show embedSJet2 (s2Mul sb (.lin av ag0 ag1) (.const bv)) = sMulJetS56 (embedSBox2 sb) (embedSJet2 (.lin av ag0 ag1)) (embedSJet2 (.const bv)) by cases bv <;> rfl]; exact h
    | lin _ _ _ => exact h
    | full bv bg0 bg1 b00 b10 b11 => exact s2_mul_lin_full av ag0 ag1 bv bg0 bg1 b00 b10 b11 h
  | full av ag0 ag1 a00 a10 a11 =>
    cases B with
    | const bv => unfold S2Encl; rw [show embedSJet2 (s2Mul sb (.full av ag0 ag1 a00 a10 a11) (.const bv)) = sMulJetS56 (embedSBox2 sb) (embedSJet2 (.full av ag0 ag1 a00 a10 a11)) (embedSJet2 (.const bv)) by cases bv <;> rfl]; exact h
    | lin bv bg0 bg1 => exact s2_mul_full_lin av ag0 ag1 a00 a10 a11 bv bg0 bg1 h
    | full bv bg0 bg1 b00 b10 b11 => exact s2_mul_full_full av ag0 ag1 a00 a10 a11 bv bg0 bg1 b00 b10 b11 h

private theorem s2_unary_transfer {b : CBox2} {f : (Fin 6 → ℝ) → ℝ} (A : SJet2) (uV uFv uFb uSb : SI)
    (h56 : V2Sound.SActiveEncl (embedSBox2 (mkSBox2 b)) (box2To6 b) f (sUnaryJet56 (embedSBox2 (mkSBox2 b)) (embedSJet2 A) uV uFv uFb uSb)) :
    V2Sound.SActiveEncl (embedSBox2 (mkSBox2 b)) (box2To6 b) f (embedSJet2
      (match A with
       | .const _ => .const uV
       | .lin _ g0 g1 => s2UnaryLin g0 g1 uV uFv uSb
       | .full _ g0 g1 e00 e10 e11 => s2UnaryFull g0 g1 e00 e10 e11 (s2Row0 (mkSBox2 b).w0 (mkSBox2 b).w1 e00 e10) (s2Row1 (mkSBox2 b).w0 (mkSBox2 b).w1 e10 e11) uV uFv uFb uSb)) := by
  set sb := mkSBox2 b
  cases A with
  | const _ => exact h56
  | lin _ _ _ =>
    refine sActiveEncl_transfer h56 rfl (fun i hi => by fin_cases i <;> simp [embedSBox2, SBoxA.get] at hi <;> rfl)
      (fun i j hi hj => by fin_cases i <;> fin_cases j <;> simp only [embedSBox2, SBoxA.get, Bool.false_eq_true] at hi hj <;> rfl)
      (by simp [s2UnaryLin, embedSJet2]) (by simp [s2UnaryLin, embedSJet2]) (fun _ _ _ hY => by simp [s2UnaryLin, embedSJet2] at hY; rcases hY with ⟨_, _, rfl⟩; simp [embedSBox2])
  | full _ _ _ e00 e10 e11 =>
    have hr0 := row0Sum_embed sb e00 e10 e11; have hr1 := row1Sum_embed sb e00 e10 e11
    refine sActiveEncl_transfer h56 rfl (fun i hi => by fin_cases i <;> simp [embedSBox2, SBoxA.get] at hi <;> rfl) ?_
      (by simp [s2UnaryFull, embedSJet2]) (by simp [s2UnaryFull, embedSJet2]) (fun _ _ _ hY => by simp [s2UnaryFull, embedSJet2] at hY; rcases hY with ⟨_, _, rfl⟩; simp [embedSBox2])
    intro i j hi hj; fin_cases i <;> fin_cases j <;> simp only [embedSBox2, SBoxA.get, Bool.false_eq_true] at hi hj <;>
      (dsimp only [embedSJet2, sUnaryJet56, s2UnaryFull, sUnaryFullH, SJet56.getE, SHess6.get, sPB56Spec, mulKG, sUEH56]; rw [hr0, hr1]; simp only [sb, embedSBox2, hi, hj, ↓reduceIte])

private theorem s2_invPos {b : CBox2} (hv : box2ValidB b = true) {f : (Fin 2 → ℝ) → ℝ} {A R : SJet2}
    (hA : S2Encl b f A) (hok : s2InvPos (mkSBox2 b) A = some R) : S2Encl b (fun x => (f x)⁻¹) R := by
  set sb := mkSBox2 b; have hvb := sVB56_embed sb A
  cases A with
  | const v =>
    simp only [s2InvPos] at hok; cases hi : siInvPos56 v with | none => simp [hi] at hok | some r =>
    simp only [hi, Option.some.injEq] at hok; subst hok
    exact (V2Sound.sActiveEncl_inv (embedSBox2_ok hv) hA (by simp [sInvJet56, embedSJet2, hi] : sInvJet56 true (embedSBox2 sb) (embedSJet2 (.const v)) = some (.const r))).2
  | lin v g0 g1 =>
    simp only [s2InvPos] at hok
    cases h1 : siInvPos56 v with | none => simp [h1] at hok | some invV =>
    cases h2 : siInvPos56 (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1))) with | none => simp [h1, h2] at hok | some invB =>
    simp only [h1, h2, Option.some.injEq] at hok; subst hok
    have h56 : sInvJet56 true (embedSBox2 sb) (embedSJet2 (.lin v g0 g1)) =
        some (sUnaryJet56 (embedSBox2 sb) (embedSJet2 (.lin v g0 g1)) invV (siNeg (siMul56 invV invV)) (siNeg (siMul56 invB invB)) (siDbl (siMul56 (siMul56 invB invB) invB))) := by
      unfold sInvJet56; rw [hvb]; simp [embedSJet2, SJet56.val, h1, h2]
    exact s2_unary_transfer (.lin v g0 g1) _ _ _ _ (V2Sound.sActiveEncl_inv (embedSBox2_ok hv) hA h56).2
  | full v g0 g1 e00 e10 e11 =>
    simp only [s2InvPos] at hok
    cases h1 : siInvPos56 v with | none => simp [h1] at hok | some invV =>
    cases h2 : siInvPos56 (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1) + natCeilShift57 (sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 + sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11))) with
    | none => simp [h1, h2] at hok
    | some invB =>
      simp only [h1, h2, Option.some.injEq] at hok; subst hok
      have h56 : sInvJet56 true (embedSBox2 sb) (embedSJet2 (.full v g0 g1 e00 e10 e11)) =
          some (sUnaryJet56 (embedSBox2 sb) (embedSJet2 (.full v g0 g1 e00 e10 e11)) invV (siNeg (siMul56 invV invV)) (siNeg (siMul56 invB invB)) (siDbl (siMul56 (siMul56 invB invB) invB))) := by
        unfold sInvJet56; rw [hvb]; simp [embedSJet2, SJet56.val, h1, h2]
      exact s2_unary_transfer (.full v g0 g1 e00 e10 e11) _ _ _ _ (V2Sound.sActiveEncl_inv (embedSBox2_ok hv) hA h56).2

private theorem s2_sqrt {b : CBox2} (hv : box2ValidB b = true) {f : (Fin 2 → ℝ) → ℝ} {p0 p1 p2 p3 : QR} {A R : SJet2}
    (hA : S2Encl b f A) (hok : s2Sqrt (mkSBox2 b) p0 p1 p2 p3 A = some R) : S2Encl b (fun x => Real.sqrt (f x)) R := by
  set sb := mkSBox2 b; have hvb := sVB56_embed sb A
  cases A with
  | const v =>
    simp only [s2Sqrt] at hok
    cases h1 : siSqrtBr56 v p0 p1 with | none => simp [h1] at hok | some uV =>
    cases h2 : siSqrtBr56 v p2 p3 with | none => simp [h1, h2] at hok | some uB =>
    cases h3 : siInvPos56 (siDbl uV) with | none => simp [h1, h2, h3] at hok | some uFv =>
    cases h4 : siInvPos56 (siDbl uB) with | none => simp [h1, h2, h3, h4] at hok | some uFb =>
    cases h5 : siInvPos56 (siDbl v) with | none => simp [h1, h2, h3, h4, h5] at hok | some inv2VB =>
    simp only [h1, h2, h3, h4, h5, Option.some.injEq] at hok; subst hok
    have h56 : sSqrtJet56 (embedSBox2 sb) p0 p1 p2 p3 (embedSJet2 (.const v)) = some (.const uV) := by
      unfold sSqrtJet56; rw [hvb]; simp [embedSJet2, SJet56.val, h1, h2, h3, h4, h5, sUnaryJet56]
    exact (V2Sound.sActiveEncl_sqrt (embedSBox2_ok hv) hA h56).2
  | lin v g0 g1 =>
    simp only [s2Sqrt] at hok
    cases h1 : siSqrtBr56 v p0 p1 with | none => simp [h1] at hok | some uV =>
    cases h2 : siSqrtBr56 (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1))) p2 p3 with | none => simp [h1, h2] at hok | some uB =>
    cases h3 : siInvPos56 (siDbl uV) with | none => simp [h1, h2, h3] at hok | some uFv =>
    cases h4 : siInvPos56 (siDbl uB) with | none => simp [h1, h2, h3, h4] at hok | some uFb =>
    cases h5 : siInvPos56 (siDbl (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1)))) with | none => simp [h1, h2, h3, h4, h5] at hok | some inv2VB =>
    simp only [h1, h2, h3, h4, h5, Option.some.injEq] at hok; subst hok
    have h56 : sSqrtJet56 (embedSBox2 sb) p0 p1 p2 p3 (embedSJet2 (.lin v g0 g1)) =
        some (sUnaryJet56 (embedSBox2 sb) (embedSJet2 (.lin v g0 g1)) uV uFv uFb (siNeg (siMul56 uFb inv2VB))) := by
      unfold sSqrtJet56; rw [hvb]; simp [embedSJet2, SJet56.val, h1, h2, h3, h4, h5]
    exact s2_unary_transfer (.lin v g0 g1) _ _ _ _ (V2Sound.sActiveEncl_sqrt (embedSBox2_ok hv) hA h56).2
  | full v g0 g1 e00 e10 e11 =>
    simp only [s2Sqrt] at hok
    set vB := siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1) + natCeilShift57 (sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 + sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11))
    cases h1 : siSqrtBr56 v p0 p1 with | none => simp [h1] at hok | some uV =>
    cases h2 : siSqrtBr56 vB p2 p3 with | none => simp [h1, h2, vB] at hok | some uB =>
    cases h3 : siInvPos56 (siDbl uV) with | none => simp [h1, h2, h3, vB] at hok | some uFv =>
    cases h4 : siInvPos56 (siDbl uB) with | none => simp [h1, h2, h3, h4, vB] at hok | some uFb =>
    cases h5 : siInvPos56 (siDbl vB) with | none => simp [h1, h2, h3, h4, h5, vB] at hok | some inv2VB =>
    simp only [h1, h2, h3, h4, h5, vB, Option.some.injEq] at hok; subst hok
    have h56 : sSqrtJet56 (embedSBox2 sb) p0 p1 p2 p3 (embedSJet2 (.full v g0 g1 e00 e10 e11)) =
        some (sUnaryJet56 (embedSBox2 sb) (embedSJet2 (.full v g0 g1 e00 e10 e11)) uV uFv uFb (siNeg (siMul56 uFb inv2VB))) := by
      unfold sSqrtJet56; rw [hvb]; simp [embedSJet2, SJet56.val, h1, h2, h3, h4, h5, vB]
    exact s2_unary_transfer (.full v g0 g1 e00 e10 e11) _ _ _ _ (V2Sound.sActiveEncl_sqrt (embedSBox2_ok hv) hA h56).2

private theorem s2_atan {b : CBox2} (hv : box2ValidB b = true) {f : (Fin 2 → ℝ) → ℝ} {A : SJet2}
    (hA : S2Encl b f A) : S2Encl b (fun x => Real.arctan (f x)) (s2Atan (mkSBox2 b) A) := by
  set sb := mkSBox2 b
  have h56 := V2Sound.sActiveEncl_atan (embedSBox2_ok hv) hA (rfl : sAtanJet56 (embedSBox2 sb) (embedSJet2 A) = some _)
  have hvb := sVB56_embed sb A
  cases A with
  | const _ => exact h56
  | lin v g0 g1 => have h := s2_unary_transfer (.lin v g0 g1) _ _ _ _ h56; dsimp only at h; rwa [hvb] at h
  | full v g0 g1 e00 e10 e11 => have h := s2_unary_transfer (.full v g0 g1 e00 e10 e11) _ _ _ _ h56; dsimp only at h; rwa [hvb] at h

private theorem s2_addMonSI {b : CBox2} (hv : box2ValidB b = true) {f g : (Fin 2 → ℝ) → ℝ} {A M : SJet2} {k : ℝ} {c : SI}
    (hA : S2Encl b f A) (hM : S2Encl b g M) (hc : V2Sound.siMem c k) : S2Encl b (fun x => f x + g x * k) (addMonSI A M c) := by
  cases c with
  | zero => subst hc; simpa [addMonSI] using hA
  | pos _ _ | neg _ _ | mix _ _ => exact s2_add hv hA (s2_mulK hv hM hc)

/-! ## 3. Constant `siMem` Enclosures -/

private theorem siMem_siPi2 : V2Sound.siMem siPi2 (Real.pi / 2) := by
  obtain ⟨h1, h2⟩ := pi_bounds_real; push_cast at h1 h2; exact ⟨by norm_num [siPi2, pSNat56]; linarith, by norm_num [siPi2, pSNat56]; linarith⟩
private theorem siMem_siPi4 : V2Sound.siMem siPi4 (Real.pi / 4) := by
  obtain ⟨h1, h2⟩ := pi_bounds_real; push_cast at h1 h2; exact ⟨by norm_num [siPi4, pSNat56]; linarith, by norm_num [siPi4, pSNat56]; linarith⟩
private theorem siMem_si8Mm1 : V2Sound.siMem si8Mm1 (8 * mm1) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real; exact ⟨by norm_num [si8Mm1, pSNat56]; linarith, by norm_num [si8Mm1, pSNat56]; linarith⟩
private theorem siMem_si4Mm1Pi : V2Sound.siMem si4Mm1Pi (4 * mm1 / Real.pi) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real; obtain ⟨hp1, hp2⟩ := pi_bounds_real; push_cast at hp1 hp2; have hpi := Real.pi_pos
  exact ⟨by rw [le_div_iff₀ hpi]; norm_num [si4Mm1Pi, pSNat56]; nlinarith, by rw [div_le_iff₀ hpi]; norm_num [si4Mm1Pi, pSNat56]; nlinarith⟩

private theorem mm2_div_pi_bounds :
    (127072521 / 5000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ mm2 / Real.pi ∧
    mm2 / Real.pi ≤ (254145093 / 10000000000 : ℝ) / (157079632679489661923 / 50000000000000000000) := by
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real; obtain ⟨hp1, hp2⟩ := pi_bounds_real; push_cast at hp1 hp2; have hpi := Real.pi_pos
  exact ⟨by rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith, by rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith⟩

private theorem siMem_siGchi0 : V2Sound.siMem siGchi0 gchi0R := by
  obtain ⟨hm1a, hm1b⟩ := mm1_bounds_real; obtain ⟨hp1, hp2⟩ := pi_bounds_real; push_cast at hp1 hp2; have hpi := Real.pi_pos
  obtain ⟨hm2pa, hm2pb⟩ := mm2_div_pi_bounds
  have h4a : 4 * (2024161663 / 2000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ 4 * mm1 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have h4b : 4 * mm1 / Real.pi ≤ 4 * (5060404461 / 5000000000 : ℝ) / (157079632679489661923 / 50000000000000000000) := by rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  unfold V2Sound.siMem gchi0R; exact ⟨by norm_num [siGchi0, pSNat56] at h4a hm2pb ⊢; linarith, by norm_num [siGchi0, pSNat56] at h4b hm2pa ⊢; linarith⟩

private theorem siMem_siGchi1 : V2Sound.siMem siGchi1 gchi1R := by
  obtain ⟨hm2pa, hm2pb⟩ := mm2_div_pi_bounds
  unfold V2Sound.siMem gchi1R; exact ⟨by norm_num [siGchi1, pSNat56] at hm2pa ⊢; linarith, by norm_num [siGchi1, pSNat56] at hm2pb ⊢; linarith⟩

private theorem siMem_siTwo : V2Sound.siMem siTwo56 (2 : ℝ) := by unfold V2Sound.siMem siTwo56 pSNat56; norm_num
private theorem siMem_siThree : V2Sound.siMem siThree56 (3 : ℝ) := by unfold V2Sound.siMem siThree56 pSNat56; norm_num
private theorem siMem_siFour : V2Sound.siMem siFour56 (4 : ℝ) := by unfold V2Sound.siMem siFour56 pSNat56; norm_num
private theorem siMem_siHalf : V2Sound.siMem siHalf56 (1 / 2 : ℝ) := by unfold V2Sound.siMem siHalf56 pSNat56; norm_num
private theorem siMem_siNegHalf : V2Sound.siMem siNegHalf56 (-(1 / 2 : ℝ)) := by unfold V2Sound.siMem siNegHalf56 pSNat56; norm_num
private theorem siMem_siNegOne : V2Sound.siMem siNegOne56 (-1 : ℝ) := by unfold V2Sound.siMem siNegOne56 pSNat56; norm_num
private theorem siMem_siOne12 : V2Sound.siMem siOne12 (1 / 12 : ℝ) := by
  have h := V2Sound.siMem_packQR56 ⟨1, 11⟩; rwa [show (V2Sound.qrToQ ⟨1, 11⟩ : ℝ) = 1 / 12 by change (qrVal ⟨1, 11⟩ : ℝ) = 1 / 12; rw [qrVal_eq_div]; norm_num] at h
private theorem siMem_siOne24 : V2Sound.siMem siOne24 (1 / 24 : ℝ) := by
  have h := V2Sound.siMem_packQR56 ⟨1, 23⟩; rwa [show (V2Sound.qrToQ ⟨1, 23⟩ : ℝ) = 1 / 24 by change (qrVal ⟨1, 23⟩ : ℝ) = 1 / 24; rw [qrVal_eq_div]; norm_num] at h
private theorem siMem_packQRVal (q : QR) : V2Sound.siMem (siPackQR56 q) (qrVal q : ℝ) := V2Sound.siMem_packQR56 q


/-! ## 3b. Kernel-Twin Pointwise Equalities (`*K = *`) -/

private theorem natCeilShift57K_eq (n : Nat) : natCeilShift57K n = natCeilShift57 n := by
  cases n <;> rfl

private theorem packQRUpNat56K_eq' (q : QR) : packQRUpNat56K q = packQRUpNat56 q := by
  have hsh : ∀ n k : Nat, Nat.shiftLeft n k = n * 2 ^ k := fun n k => Nat.shiftLeft_eq n k
  rcases q with ⟨qn, qd⟩
  cases qn with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n' =>
      cases qd with
      | zero => unfold packQRUpNat56K packQRUpNat56; simp only [hsh]; rfl
      | succ d' => unfold packQRUpNat56K packQRUpNat56; simp only [hsh]; rfl
  | negSucc _ => rfl

private theorem siAtanValue56K_eq' (I : SI) : siAtanValue56K I = siAtanValue56 I := by
  let b0 : SBox56 := ⟨⟨.zero, .zero, .zero, .zero, .zero, .zero⟩, ⟨0, 0, 0, 0, 0, 0⟩,
    ⟨false, false, false, false, false, false⟩⟩
  have h := sAtanJet56K_eq b0 (.const I)
  simp only [sAtanJet56K, sAtanJet56, sUnaryJetWithPB56K, sUnaryJet56, Option.some.injEq,
    SJet56.const.injEq] at h
  exact h

private theorem siAtanFirst56K_eq' (V : SI) : siAtanFirst56K V = siAtanFirst56 V := by
  cases V <;> simp only [siAtanFirst56K, siAtanFirst56, siAbsK_eq] <;> rfl

private theorem siCapTight56K_eq' (VB : SI) : siCapTight56K VB = siCapTight56 VB := by
  unfold siCapTight56K siCapTight56
  have h2R : siAbs VB + siAbs VB = 2 * siAbs VB := by omega
  have hsh : ∀ n k : Nat, Nat.shiftLeft n k = n * 2 ^ k := Nat.shiftLeft_eq
  have hmin : ∀ a b : Nat, natMinK a b = min a b := fun a b => by
    unfold natMinK; rw [bool_casesOn_ble]
    by_cases h : a ≤ b
    · simp [h]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]
  have hdiv : ∀ a b : Nat, natCeilDivK a b = natCeilDiv a b := fun _ _ => rfl
  have hadd : ∀ a b : Nat, Nat.add a b = a + b := fun _ _ => rfl
  have hmul : ∀ a b : Nat, Nat.mul a b = a * b := fun _ _ => rfl
  cases VB <;>
    simp only [siAbsK_eq, hsh, bool_casesOn_ble, hmin, hdiv, hadd, hmul, h2R]

private theorem s2Row0K_eq (w0 w1 : Nat) (e00 e10 : SI) : s2Row0K w0 w1 e00 e10 = s2Row0 w0 w1 e00 e10 := by
  simp only [s2Row0K, s2Row0, natCeilShift56K_eq, wAbsK_eq]; rfl

private theorem s2Row1K_eq (w0 w1 : Nat) (e10 e11 : SI) : s2Row1K w0 w1 e10 e11 = s2Row1 w0 w1 e10 e11 := by
  simp only [s2Row1K, s2Row1, natCeilShift56K_eq, wAbsK_eq]; rfl

private theorem s2InflK_eq (box : SBox2) (A : SJet2) : s2InflK box A = s2Infl box A := by
  cases A <;> simp only [s2InflK, s2Infl, natCeilShift56K_eq, natCeilShift57K_eq, wAbsK_eq, s2Row0K_eq, s2Row1K_eq] <;> rfl

private theorem s2AddCK_eq (A : SJet2) (c : SI) : s2AddCK A c = s2AddC A c := by
  cases A <;> simp only [s2AddCK, s2AddC, siAddK_eq]

private theorem s2NegK_eq (A : SJet2) : s2NegK A = s2Neg A := by
  cases A <;> simp only [s2NegK, s2Neg, siNegK_eq]

private theorem s2AddK_eq (A B : SJet2) : s2AddK A B = s2Add A B := by
  cases A <;> cases B <;> simp only [s2AddK, s2Add, siAddK_eq]

private theorem s2SubK_eq (A B : SJet2) : s2SubK A B = s2Sub A B := by
  cases A <;> cases B <;> simp only [s2SubK, s2Sub, siSubK_eq, siNegK_eq]

private theorem s2MulKK_eq (A : SJet2) (c : SI) : s2MulKK A c = s2MulK A c := by
  cases c <;> cases A <;> simp only [s2MulKK, s2MulK, siMul56K_eq]

private theorem s2SqEK_eq (VA ae pai paj : SI) : s2SqEK VA ae pai paj = s2SqE VA ae pai paj := by
  simp only [s2SqEK, s2SqE, siDblK_eq, siAddK_eq, siMul56K_eq]

private theorem s2SqrK_eq (box : SBox2) (A : SJet2) : s2SqrK box A = s2Sqr box A := by
  cases A <;> simp only [s2SqrK, s2Sqr, s2Row0K_eq, s2Row1K_eq, natCeilShift56K_eq, natCeilShift57K_eq,
    wAbsK_eq, siInflateK_eq, siMul56K_eq, siDblK_eq, s2SqEK_eq] <;> rfl

private theorem s2MulEK_eq (VA VB ae be pai paj pbi pbj : SI) :
    s2MulEK VA VB ae be pai paj pbi pbj = s2MulE VA VB ae be pai paj pbi pbj := by
  simp only [s2MulEK, s2MulE, siAddK_eq, siMul56K_eq]

private theorem s2MulELinK_eq (pai paj pbi pbj : SI) :
    s2MulELinK pai paj pbi pbj = s2MulELin pai paj pbi pbj := by
  simp only [s2MulELinK, s2MulELin, siAddK_eq, siMul56K_eq]

private theorem s2MulJetK_eq (box : SBox2) (A B : SJet2) : s2MulJetK box A B = s2Mul box A B := by
  cases A <;> cases B <;> simp only [s2MulJetK, s2Mul, s2MulKK_eq, s2MulELinK_eq, s2MulEK_eq,
    s2Row0K_eq, s2Row1K_eq, natCeilShift56K_eq, natCeilShift57K_eq, wAbsK_eq,
    siInflateK_eq, siMul56K_eq, siAddK_eq] <;> rfl

private theorem s2UnaryFullK_eq (g0 g1 e00 e10 e11 : SI) (r0 r1 : Nat) (uV uFv uFb uSb : SI) :
    s2UnaryFullK g0 g1 e00 e10 e11 r0 r1 uV uFv uFb uSb =
    s2UnaryFull g0 g1 e00 e10 e11 r0 r1 uV uFv uFb uSb := by
  simp only [s2UnaryFullK, s2UnaryFull, siInflateK_eq, siMul56K_eq, siAddK_eq]

private theorem s2UnaryLinK_eq (g0 g1 : SI) (uV uFv uSb : SI) :
    s2UnaryLinK g0 g1 uV uFv uSb = s2UnaryLin g0 g1 uV uFv uSb := by
  simp only [s2UnaryLinK, s2UnaryLin, siMul56K_eq]

private theorem s2InvPosK_eq (box : SBox2) (A : SJet2) : s2InvPosK box A = s2InvPos box A := by
  cases A <;> simp only [s2InvPosK, s2InvPos, s2Row0K_eq, s2Row1K_eq, natCeilShift56K_eq,
    natCeilShift57K_eq, wAbsK_eq, siInflateK_eq, siInvPos56K_eq]
  · cases siInvPos56 _ <;> rfl
  · cases siInvPos56 _ <;> cases siInvPos56 _ <;>
      simp only [Option.casesOn, s2UnaryLinK_eq, siNegK_eq, siDblK_eq, siMul56K_eq]
  · cases siInvPos56 _ <;> cases siInvPos56 _ <;>
      simp only [Option.casesOn, s2UnaryFullK_eq, siNegK_eq, siDblK_eq, siMul56K_eq]

private theorem s2SqrtK_eq (box : SBox2) (p0 p1 p2 p3 : QR) (A : SJet2) :
    s2SqrtK box p0 p1 p2 p3 A = s2Sqrt box p0 p1 p2 p3 A := by
  cases A <;> simp only [s2SqrtK, s2Sqrt, s2Row0K_eq, s2Row1K_eq, natCeilShift56K_eq,
    natCeilShift57K_eq, wAbsK_eq, siInflateK_eq, siSqrtBr56K_eq, siDblK_eq, siInvPos56K_eq]
  · cases siSqrtBr56 _ p0 p1 <;> cases siSqrtBr56 _ p2 p3 <;>
      simp only [Option.casesOn] <;>
      try cases siInvPos56 _ <;> try cases siInvPos56 _ <;> try cases siInvPos56 _ <;> rfl
  · cases siSqrtBr56 _ p0 p1 <;> cases siSqrtBr56 _ p2 p3 <;>
      simp only [Option.casesOn] <;>
      try (cases siInvPos56 _ <;> simp only [Option.casesOn]) <;>
      try (cases siInvPos56 _ <;> simp only [Option.casesOn]) <;>
      try (cases siInvPos56 _ <;> simp only [Option.casesOn, s2UnaryLinK_eq, siNegK_eq, siMul56K_eq])
  · cases siSqrtBr56 _ p0 p1 <;> cases siSqrtBr56 _ p2 p3 <;>
      simp only [Option.casesOn] <;>
      try cases siInvPos56 _ <;>
      try cases siInvPos56 _ <;>
      try cases siInvPos56 _ <;>
      simp only [s2UnaryFullK_eq, siNegK_eq, siMul56K_eq]

private theorem s2AtanK_eq (box : SBox2) (A : SJet2) : s2AtanK box A = s2Atan box A := by
  cases A <;> simp only [s2AtanK, s2Atan, s2Row0K_eq, s2Row1K_eq, natCeilShift56K_eq,
    natCeilShift57K_eq, wAbsK_eq, siInflateK_eq, siAtanValue56K_eq', siAtanFirst56K_eq',
    siCapTight56K_eq', s2UnaryLinK_eq, s2UnaryFullK_eq] <;> rfl

private theorem s2SlackOkK_eq (box : SBox2) (root : SJet2) :
    s2SlackOkK box root = s2SlackOk box root := by
  unfold s2SlackOkK s2SlackOk
  cases root.val with
  | zero | neg _ _ | mix _ _ => rfl
  | pos lo _ =>
    dsimp only
    rw [s2InflK_eq]
    have hble : ∀ a b : Nat, Nat.ble (Nat.add a 1) b = decide (a < b) := fun a b => by
      by_cases h : a < b
      · rw [decide_eq_true h, Nat.ble_eq.mpr (by change a + 1 ≤ b; omega)]
      · rw [decide_eq_false h]
        cases hb : Nat.ble (Nat.add a 1) b with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp hb) (by change ¬(a + 1 ≤ b); omega)
    exact hble _ _

private theorem mkSBox2K_eq (b : CBox2) : mkSBox2K b = mkSBox2 b := by
  simp only [mkSBox2K, mkSBox2, siPackQR56K_eq, packQRUpNat56K_eq']

private theorem packPoly2DCfgK_eq (cfg : Poly2DCfg) : packPoly2DCfgK cfg = packPoly2DCfg cfg := by
  simp only [packPoly2DCfgK, packPoly2DCfg, packPoly2DK, packPoly2D, siOne12K, siOne24K,
    siOne12, siOne24, siPackQR56K_eq, siMul56K_eq, siAddK_eq, bool_casesOn_ite]

private theorem evalDih2DK_eq (sb : SBox2) (S twoSqD : SJet2)
    (y1 x1 x2 x3 x4 x5 x6 : SJet2) (shifted : Bool) :
    evalDih2DK sb S twoSqD y1 x1 x2 x3 x4 x5 x6 shifted =
    evalDih2D sb S twoSqD y1 x1 x2 x3 x4 x5 x6 shifted := by
  unfold evalDih2DK evalDih2D
  simp only [s2AddK_eq, s2SubK_eq, s2MulJetK_eq, s2MulKK_eq, s2NegK_eq, s2InvPosK_eq, s2AtanK_eq, s2AddCK_eq]
  cases s2InvPos sb (s2Mul sb y1 twoSqD) with
  | none => rfl
  | some invDen =>
    cases shifted
    · rfl
    · dsimp only
      cases s2InvPos sb (s2Sub (.const siOne56) (s2Mul sb (s2Neg _) invDen)) <;> rfl

private theorem addMonSIK_eq (acc mon : SJet2) (c : SI) :
    addMonSIK acc mon c = addMonSI acc mon c := by
  cases c <;> simp only [addMonSIK, addMonSI, s2AddK_eq, s2MulKK_eq]

private theorem evalPoly2DS2K_eq (sb : SBox2) (p : PackedPoly2D) (y0 y3 : SJet2) :
    evalPoly2DS2K sb p y0 y3 = evalPoly2DS2 sb p y0 y3 := by
  simp only [evalPoly2DS2K, evalPoly2DS2, s2SubK_eq, s2AddK_eq, s2AddCK_eq, s2MulJetK_eq, addMonSIK_eq]

private theorem evalOxCorner2DPackedK_eq (pk : PackedPoly2DCfg) (sb : SBox2) (lf : Leaf2D) :
    evalOxCorner2DPackedK pk sb lf = evalOxCorner2DPacked pk sb lf := by
  have hble1 : ∀ w : Nat, Nat.ble (Nat.succ Nat.zero) w = decide (0 < w) := fun w => by cases w <;> rfl
  have hite_w : ∀ (w : Nat) (x y : SJet2), Bool.casesOn (Nat.ble (Nat.succ Nat.zero) w) x y = if 0 < w then y else x :=
    fun w x y => by rw [hble1]; cases h : decide (0 < w) <;> simp_all
  unfold evalOxCorner2DPackedK evalOxCorner2DPacked
  simp only [hite_w, s2SqrK_eq, s2SubK_eq, s2AddCK_eq, s2AddK_eq, s2MulJetK_eq, s2MulKK_eq,
    siAddK_eq, siMul56K_eq, s2SqrtK_eq, evalDih2DK_eq, evalPoly2DS2K_eq, bool_casesOn_ite]
  cases s2Sqrt sb lf.s0 lf.s1 lf.s2 lf.s3 _ with
  | none => rfl
  | some sqD =>
    dsimp only
    cases evalDih2D _ _ _ _ _ _ _ _ _ _ (sigBit lf.sig 0) <;>
      cases evalDih2D _ _ _ _ _ _ _ _ _ _ (sigBit lf.sig 1) <;>
      cases evalDih2D _ _ _ _ _ _ _ _ _ _ (sigBit lf.sig 2) <;>
      cases evalDih2D _ _ _ _ _ _ _ _ _ _ (sigBit lf.sig 3) <;>
      cases evalDih2D _ _ _ _ _ _ _ _ _ _ (sigBit lf.sig 4) <;>
      cases evalDih2D _ _ _ _ _ _ _ _ _ _ (sigBit lf.sig 5) <;>
      simp only [Option.casesOn] <;>
      cases pk.sc.lm0 <;> cases pk.sc.lm3 <;> rfl

private theorem checkLeaf2DPackedK_eq (pk : PackedPoly2DCfg) (root : CBox2) (lf : Leaf2D) :
    checkLeaf2DPackedK pk root lf = checkLeaf2DPackedSpec pk root lf := by
  unfold checkLeaf2DPackedK checkLeaf2DPackedSpec
  simp only [mkSBox2K_eq, evalOxCorner2DPackedK_eq, s2SlackOkK_eq]
  cases box2SubB (leaf2DBox lf) root <;> cases box2ValidB (leaf2DBox lf) <;>
    cases evalOxCorner2DPacked pk (mkSBox2 (leaf2DBox lf)) lf <;> rfl

/-! ## 4. Direct Soundness of `evalDih2D`, `evalPoly2DS2`, and `evalOxCorner2DPacked` -/

private theorem s2_congr {b : CBox2} {f g : (Fin 2 → ℝ) → ℝ} {X : SJet2} (h : S2Encl b f X) (heq : ∀ x, f x = g x) : S2Encl b g X := by
  rwa [← funext heq]

private theorem evalDih2D_sound {b : CBox2} (hv : box2ValidB b = true)
    {fS f2sqD fy1 fx1 fx2 fx3 fx4 fx5 fx6 : (Fin 2 → ℝ) → ℝ} {jS j2sqD jy1 jx1 jx2 jx3 jx4 jx5 jx6 R : SJet2} (shifted : Bool)
    (hS : S2Encl b fS jS) (h2sqD : S2Encl b f2sqD j2sqD) (hy1 : S2Encl b fy1 jy1)
    (hx1 : S2Encl b fx1 jx1) (hx2 : S2Encl b fx2 jx2) (hx3 : S2Encl b fx3 jx3)
    (hx4 : S2Encl b fx4 jx4) (hx5 : S2Encl b fx5 jx5) (hx6 : S2Encl b fx6 jx6)
    (hok : evalDih2D (mkSBox2 b) jS j2sqD jy1 jx1 jx2 jx3 jx4 jx5 jx6 shifted = some R) :
    let fd4 := fun x => (fx5 x - fx3 x) * (fx2 x - fx6 x) + fx1 x * (fS x - fx1 x * 2 - fx4 x * 3)
    let ft := fun x => (-fd4 x) * (fy1 x * f2sqD x)⁻¹
    S2Encl b (fun x => if !shifted then Real.arctan (ft x) + Real.pi / 2 else Real.arctan ((ft x + 1) * (1 - ft x)⁻¹) + Real.pi / 4) R := by
  unfold evalDih2D at hok
  have hd4 := s2_add hv (s2_mul hv (s2_sub hv hx5 hx3) (s2_sub hv hx2 hx6))
    (s2_mul hv hx1 (s2_sub hv (s2_sub hv hS (s2_mulK hv hx1 siMem_siTwo)) (s2_mulK hv hx4 siMem_siThree)))
  cases hinv : s2InvPos (mkSBox2 b) (s2Mul (mkSBox2 b) jy1 j2sqD) with | none => simp [hinv] at hok | some invDen =>
  simp only [hinv] at hok; have htE := s2_mul hv (s2_neg hv hd4) (s2_invPos hv (s2_mul hv hy1 h2sqD) hinv)
  cases shifted with
  | false => simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hok; subst hok; simpa only [Bool.not_false, ↓reduceIte] using s2_addC hv (s2_atan hv htE) siMem_siPi2
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    cases hinv2 : s2InvPos (mkSBox2 b) (s2Sub (.const siOne56)
        (s2Mul (mkSBox2 b) (s2Neg (s2Add (s2Mul (mkSBox2 b) (s2Sub jx5 jx3) (s2Sub jx2 jx6))
          (s2Mul (mkSBox2 b) jx1 (s2Sub (s2Sub jS (s2MulK jx1 siTwo56)) (s2MulK jx4 siThree56))))) invDen)) with
    | none => simp [hinv2] at hok
    | some inv1mt =>
      simp only [hinv2, Option.some.injEq] at hok; subst hok
      exact s2_addC hv (s2_atan hv (s2_mul hv (s2_addC hv htE V2Sound.siMem_one) (s2_invPos hv (s2_sub hv (s2_const 1 V2Sound.siMem_one) htE) hinv2))) siMem_siPi4

private theorem evalPoly2DS2_sound {b : CBox2} (hv : box2ValidB b = true) (p : Poly2D)
    {jy0 jy3 : SJet2} (hy0 : S2Encl b (fun x => x 0) jy0) (hy3 : S2Encl b (fun x => x 1) jy3) :
    S2Encl b (fun x => evalPoly2D p (x 0) (x 1)) (evalPoly2DS2 (mkSBox2 b) (packPoly2D p) jy0 jy3) := by
  unfold evalPoly2DS2 packPoly2D
  have hu1 := s2_sub hv hy0 (s2_const (b := b) _ (siMem_packQRVal p.m1))
  have hu4 := s2_sub hv hy3 (s2_const (b := b) _ (siMem_packQRVal p.m4))
  have hq5 := s2_const (b := b) _ (siMem_packQRVal p.c50)
  have hq4 := s2_addMonSI hv (s2_const (b := b) _ (siMem_packQRVal p.c40)) hu4 (siMem_packQRVal p.c41)
  have hq3 := s2_addC hv (s2_mul hv hu4 (s2_addMonSI hv (s2_const (b := b) _ (siMem_packQRVal p.c31)) hu4 (siMem_packQRVal p.c32))) (siMem_packQRVal p.c30)
  have hq2 := s2_addC hv (s2_mul hv hu4 (s2_addC hv (s2_mul hv hu4 (s2_addMonSI hv (s2_const (b := b) _ (siMem_packQRVal p.c22)) hu4 (siMem_packQRVal p.c23))) (siMem_packQRVal p.c21))) (siMem_packQRVal p.c20)
  have hq1 := s2_addC hv (s2_mul hv hu4 (s2_addC hv (s2_mul hv hu4 (s2_addC hv (s2_mul hv hu4 (s2_addMonSI hv (s2_const (b := b) _ (siMem_packQRVal p.c13)) hu4 (siMem_packQRVal p.c14))) (siMem_packQRVal p.c12))) (siMem_packQRVal p.c11))) (siMem_packQRVal p.c10)
  have hq0 := s2_addC hv (s2_mul hv hu4 (s2_addC hv (s2_mul hv hu4 (s2_addC hv (s2_mul hv hu4 (s2_addC hv (s2_mul hv hu4 (s2_addMonSI hv (s2_const (b := b) _ (siMem_packQRVal p.c04)) hu4 (siMem_packQRVal p.c05))) (siMem_packQRVal p.c03))) (siMem_packQRVal p.c02))) (siMem_packQRVal p.c01))) (siMem_packQRVal p.c00)
  exact s2_congr (s2_add hv hq0 (s2_mul hv hu1 (s2_add hv hq1 (s2_mul hv hu1 (s2_add hv hq2 (s2_mul hv hu1 (s2_add hv hq3 (s2_mul hv hu1 (s2_add hv hq4 (s2_mul hv hu1 hq5)))))))))) fun _ => by unfold evalPoly2D; ring

private theorem dih_formula_eq_gen (y1 y2 y3 y4 y5 y6 S D : ℝ) (shifted : Bool) (hy1 : 0 < y1) (hDpos : 0 < D)
    (hS : S = y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5 + y6 * y6)
    (hD : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) = D)
    (hsh : shifted = true → -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) / (2 * y1 * Real.sqrt D) < 1) :
    let d4 := (y5 * y5 - y3 * y3) * (y2 * y2 - y6 * y6) + y1 * y1 * (S - y1 * y1 * 2 - y4 * y4 * 3)
    let t := (-d4) * (y1 * (Real.sqrt D * 2))⁻¹
    (if !shifted then Real.arctan t + Real.pi / 2 else Real.arctan ((t + 1) * (1 - t)⁻¹) + Real.pi / 4) = dihY y1 y2 y3 y4 y5 y6 := by
  dsimp only
  have hsq : Real.sqrt (4 * (y1 * y1) * D) = 2 * y1 * Real.sqrt D := by rw [show (4 : ℝ) * (y1 * y1) = (2 * y1) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hd4' : (y5 * y5 - y3 * y3) * (y2 * y2 - y6 * y6) + y1 * y1 * (S - y1 * y1 * 2 - y4 * y4 * 3) = deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by rw [hS]; unfold deltaX4; ring
  have ht_eq : (-((y5 * y5 - y3 * y3) * (y2 * y2 - y6 * y6) + y1 * y1 * (S - y1 * y1 * 2 - y4 * y4 * 3))) * (y1 * (Real.sqrt D * 2))⁻¹ =
      -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) / Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) := by
    rw [hd4', div_eq_mul_inv, hD, hsq]; ring
  rw [dihY_eq_atn hy1 (by rwa [hD])]
  cases shifted with
  | false => simp only [Bool.not_false, ↓reduceIte]; rw [ht_eq]; ring
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have ht1 : (-((y5 * y5 - y3 * y3) * (y2 * y2 - y6 * y6) + y1 * y1 * (S - y1 * y1 * 2 - y4 * y4 * 3))) * (y1 * (Real.sqrt D * 2))⁻¹ < 1 := by
      rw [ht_eq, hD, hsq]; simpa [mul_assoc, mul_comm, mul_left_comm] using hsh rfl
    have hshift := arctan_shift_lo ht1
    rw [div_eq_mul_inv] at ht_eq; rw [← ht_eq]; linarith

private theorem dih_formula_eq (cfg : Poly2DCfg) (root : CBox2) (hroot : OxRootCond (cornerOxCfg cfg) (embedCornerBox6 cfg root))
    (k : Nat) (hk : k < 6) (shifted : Bool) (x : Fin 2 → ℝ) (hx : box2Mem root x) :
    let y : Fin 6 → ℝ := embedY cfg x; let (i1, i2, i3, i4, i5, i6) := dihPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then y ⟨j, h⟩ else 0
    let y1 := p i1; let y2 := p i2; let y3 := p i3; let y4 := p i4; let y5 := p i5; let y6 := p i6
    let S := y 0 * y 0 + y 3 * y 3 + (y 1 * y 1 + y 2 * y 2 + (y 4 * y 4 + y 5 * y 5))
    let d4 := (y5 * y5 - y3 * y3) * (y2 * y2 - y6 * y6) + y1 * y1 * (S - y1 * y1 * 2 - y4 * y4 * 3)
    let t := (-d4) * (y1 * (Real.sqrt (deltaXY y) * 2))⁻¹
    (if !shifted then Real.arctan t + Real.pi / 2 else Real.arctan ((t + 1) * (1 - t)⁻¹) + Real.pi / 4) = dihYPerm k y := by
  intro y; have hy_mem := embedY_mem_box6 (cfg := cfg) hx
  have hDpos : (0 : ℝ) < deltaXY y := by unfold deltaXY; linarith [hroot.delta_ge50 y hy_mem]
  have hsh := hroot.shift_ok y hy_mem k hk; have hy_pos := hroot.coord_pos y hy_mem
  match k with
  | 0 => exact dih_formula_eq_gen (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) _ (deltaXY y) shifted (hy_pos 0) hDpos (by ring) (by unfold deltaXY deltaX; ring) (fun _ => by simp [dihPerm, deltaXY, div_eq_mul_inv] at hsh ⊢; convert hsh using 4)
  | 1 => exact dih_formula_eq_gen (y 1) (y 2) (y 0) (y 4) (y 5) (y 3) _ (deltaXY y) shifted (hy_pos 1) hDpos (by ring) (by unfold deltaXY deltaX; ring) (fun _ => by simp [dihPerm, deltaXY, div_eq_mul_inv] at hsh ⊢; convert hsh using 4)
  | 2 => exact dih_formula_eq_gen (y 2) (y 0) (y 1) (y 5) (y 3) (y 4) _ (deltaXY y) shifted (hy_pos 2) hDpos (by ring) (by unfold deltaXY deltaX; ring) (fun _ => by simp [dihPerm, deltaXY, div_eq_mul_inv] at hsh ⊢; convert hsh using 4)
  | 3 => exact dih_formula_eq_gen (y 3) (y 2) (y 4) (y 0) (y 5) (y 1) _ (deltaXY y) shifted (hy_pos 3) hDpos (by ring) (by unfold deltaXY deltaX; ring) (fun _ => by simp [dihPerm, deltaXY, div_eq_mul_inv] at hsh ⊢; convert hsh using 4)
  | 4 => exact dih_formula_eq_gen (y 4) (y 0) (y 5) (y 1) (y 3) (y 2) _ (deltaXY y) shifted (hy_pos 4) hDpos (by ring) (by unfold deltaXY deltaX; ring) (fun _ => by simp [dihPerm, deltaXY, div_eq_mul_inv] at hsh ⊢; convert hsh using 4)
  | 5 => exact dih_formula_eq_gen (y 5) (y 0) (y 4) (y 2) (y 3) (y 1) _ (deltaXY y) shifted (hy_pos 5) hDpos (by ring) (by unfold deltaXY deltaX; ring) (fun _ => by simp [dihPerm, deltaXY, div_eq_mul_inv] at hsh ⊢; convert hsh using 4)
  | _ + 6 => omega

private theorem lm_weight_eq (gHalf isLin : Bool) (yv : ℝ) (hlm : isLin = true → yv ≤ 2 * h0) (hlm_gt : isLin = false → 2 * h0 ≤ yv) :
    (if !isLin then (4 * mm1 / Real.pi) * (if gHalf then -(1 / 2 : ℝ) else -1)
     else (yv * gchi1R + gchi0R) * (if gHalf then -(1 / 2 : ℝ) else -1)) =
    -(if gHalf then (1 / 2 : ℝ) else 1) * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (yv / 2)) := by
  cases isLin with
  | false =>
    rw [lmfun_eq_zero' (by linarith [hlm_gt rfl])]
    cases gHalf
    · simp
    · simp; ring
  | true =>
    have hg := gchi_eq_lin (y := yv) (by linarith [hlm rfl])
    rw [show yv * gchi1R + gchi0R = 4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (yv / 2) by rw [← hg]; unfold gchi gchi0R gchi1R; ring]
    cases gHalf
    · simp
    · simp; ring

theorem checkLeaf2DFlat56_sound {cfg : Poly2DCfg} {root : CBox2}
    (hroot : OxRootCond (cornerOxCfg cfg) (embedCornerBox6 cfg root))
    {lf : Leaf2D} (hchk : checkLeaf2DFlat56 cfg root lf = true) :
    ∀ x, box2Mem (leaf2DBox lf) x → evalPoly2D cfg.poly (x 0) (x 1) < oxGenFCfg (cornerOxCfg cfg) (embedY cfg x) := by
  unfold checkLeaf2DFlat56 at hchk; rw [packPoly2DCfgK_eq, checkLeaf2DPackedK_eq] at hchk; unfold checkLeaf2DPackedSpec at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hsub, hval⟩, hok⟩ := hchk
  set b := leaf2DBox lf; set sb := mkSBox2 b; set pk := packPoly2DCfg cfg
  cases hr : evalOxCorner2DPacked pk sb lf with | none => simp [hr] at hok | some r =>
  simp only [hr] at hok
  have hsub_mem : ∀ x, box2Mem b x → box2Mem root x := fun x hx i => by
    unfold box2SubB at hsub; simp only [Bool.and_eq_true] at hsub; have hxi := hx i
    fin_cases i
    · exact ⟨le_trans (by exact_mod_cast (qrVal_le _ _).mp hsub.1.1.1) hxi.1, le_trans hxi.2 (by exact_mod_cast (qrVal_le _ _).mp hsub.1.1.2)⟩
    · exact ⟨le_trans (by exact_mod_cast (qrVal_le _ _).mp hsub.1.2) hxi.1, le_trans hxi.2 (by exact_mod_cast (qrVal_le _ _).mp hsub.2)⟩
  unfold evalOxCorner2DPacked at hr; dsimp only [pk, packPoly2DCfg] at hr
  set w2R : ℝ := (qrVal cfg.w2 : ℝ); set w3R : ℝ := (qrVal cfg.w3 : ℝ); set w5R : ℝ := (qrVal cfg.w5 : ℝ); set w6R : ℝ := (qrVal cfg.w6 : ℝ)
  set gR : ℝ := if cfg.gHalf then 1 / 2 else 1; set negGR : ℝ := if cfg.gHalf then -(1 / 2) else -1; set cVolR : ℝ := if cfg.gHalf then 1 / 24 else 1 / 12
  have hcVol : V2Sound.siMem (if cfg.gHalf then siOne24 else siOne12) cVolR := by cases h : cfg.gHalf <;> simp only [cVolR, h, Bool.false_eq_true, ↓reduceIte]; exact siMem_siOne12; exact siMem_siOne24
  have hcG : V2Sound.siMem (if cfg.gHalf then siHalf56 else siOne56) gR := by cases h : cfg.gHalf <;> simp only [gR, h, Bool.false_eq_true, ↓reduceIte]; exact V2Sound.siMem_one; exact siMem_siHalf
  have hnegG : V2Sound.siMem (if cfg.gHalf then siNegHalf56 else siNegOne56) negGR := by cases h : cfg.gHalf <;> simp only [negGR, h, Bool.false_eq_true, ↓reduceIte]; exact siMem_siNegOne; exact siMem_siNegHalf
  have hy1m := siMem_packQRVal cfg.w2; have hy2m := siMem_packQRVal cfg.w3; have hy4m := siMem_packQRVal cfg.w5; have hy5m := siMem_packQRVal cfg.w6
  have hx1m := V2Sound.siMem_mul56 hy1m hy1m; have hx2m := V2Sound.siMem_mul56 hy2m hy2m; have hx4m := V2Sound.siMem_mul56 hy4m hy4m; have hx5m := V2Sound.siMem_mul56 hy5m hy5m
  have hy0E := s2_var0 hval; have hy1E := s2_const (b := b) w2R hy1m; have hy2E := s2_const (b := b) w3R hy2m
  have hy3E := s2_var1 hval; have hy4E := s2_const (b := b) w5R hy4m; have hy5E := s2_const (b := b) w6R hy5m
  have hx0E := s2_sqr hval hy0E; have hx1E := s2_const (b := b) (w2R * w2R) hx1m; have hx2E := s2_const (b := b) (w3R * w3R) hx2m
  have hx3E := s2_sqr hval hy3E; have hx4E := s2_const (b := b) (w5R * w5R) hx4m; have hx5E := s2_const (b := b) (w6R * w6R) hx5m
  have ha1E := s2_sub hval (s2_const (b := b) (w2R * w2R + w3R * w3R) (V2Sound.siMem_add hx1m hx2m)) hx3E
  have ha2E := s2_sub hval (s2_addC hval hx0E hx2m) hx4E; have ha3E := s2_sub hval (s2_addC hval hx0E hx1m) hx5E
  have hdeltaE' := s2_congr (s2_add hval (s2_sub hval (s2_sub hval (s2_sub hval
      (s2_mulK hval (s2_mulK hval hx0E siMem_siFour) (V2Sound.siMem_mul56 hx1m hx2m)) (s2_mul hval hx0E (s2_sqr hval ha1E)))
      (s2_mulK hval (s2_sqr hval ha2E) hx1m)) (s2_mulK hval (s2_sqr hval ha3E) hx2m))
    (s2_mul hval (s2_mul hval ha1E ha2E) ha3E)) (g := fun x => deltaXY (embedY cfg x)) fun _ => by unfold deltaXY deltaX embedY vec6; ring
  let jy0 := if 0 < sb.w0 then SJet2.lin sb.c0 siOne56 .zero else SJet2.const sb.c0
  let jy1 := SJet2.const (siPackQR56 cfg.w2); let jy2 := SJet2.const (siPackQR56 cfg.w3)
  let jy3 := if 0 < sb.w1 then SJet2.lin sb.c1 .zero siOne56 else SJet2.const sb.c1
  let jy4 := SJet2.const (siPackQR56 cfg.w5); let jy5 := SJet2.const (siPackQR56 cfg.w6)
  let jx0 := s2Sqr sb jy0; let jx1 := SJet2.const (siMul56 (siPackQR56 cfg.w2) (siPackQR56 cfg.w2))
  let jx2 := SJet2.const (siMul56 (siPackQR56 cfg.w3) (siPackQR56 cfg.w3)); let jx3 := s2Sqr sb jy3
  let jx4 := SJet2.const (siMul56 (siPackQR56 cfg.w5) (siPackQR56 cfg.w5)); let jx5 := SJet2.const (siMul56 (siPackQR56 cfg.w6) (siPackQR56 cfg.w6))
  let ja1 := s2Sub (SJet2.const (siAdd (siMul56 (siPackQR56 cfg.w2) (siPackQR56 cfg.w2)) (siMul56 (siPackQR56 cfg.w3) (siPackQR56 cfg.w3)))) jx3
  let ja2 := s2Sub (s2AddC jx0 (siMul56 (siPackQR56 cfg.w3) (siPackQR56 cfg.w3))) jx4
  let ja3 := s2Sub (s2AddC jx0 (siMul56 (siPackQR56 cfg.w2) (siPackQR56 cfg.w2))) jx5
  let jdelta := s2Add (s2Sub (s2Sub (s2Sub (s2MulK (s2MulK jx0 siFour56)
      (siMul56 (siMul56 (siPackQR56 cfg.w2) (siPackQR56 cfg.w2)) (siMul56 (siPackQR56 cfg.w3) (siPackQR56 cfg.w3))))
      (s2Mul sb jx0 (s2Sqr sb ja1))) (s2MulK (s2Sqr sb ja2) (siMul56 (siPackQR56 cfg.w2) (siPackQR56 cfg.w2))))
      (s2MulK (s2Sqr sb ja3) (siMul56 (siPackQR56 cfg.w3) (siPackQR56 cfg.w3)))) (s2Mul sb (s2Mul sb ja1 ja2) ja3)
  cases hsq : s2Sqrt sb lf.s0 lf.s1 lf.s2 lf.s3 jdelta with | none => simp only [jdelta, ja1, ja2, ja3, jx0, jx3, jx4, jx5, jy0, jy3] at hsq; simp [hsq] at hr | some sqD =>
  have hsq' : s2Sqrt sb lf.s0 lf.s1 lf.s2 lf.s3 jdelta = some sqD := hsq
  simp only [jdelta, ja1, ja2, ja3, jx0, jx3, jx4, jx5, jy0, jy3] at hsq; simp only [hsq] at hr
  have hsqE := s2_sqrt hval hdeltaE' hsq'
  have hSE := s2_addC hval (s2_add hval hx0E hx3E) (V2Sound.siMem_add (V2Sound.siMem_add hx1m hx2m) (V2Sound.siMem_add hx4m hx5m))
  have h2sqE := s2_mulK hval hsqE siMem_siTwo
  let jS := s2AddC (s2Add jx0 jx3) (siAdd (siAdd (siMul56 (siPackQR56 cfg.w2) (siPackQR56 cfg.w2)) (siMul56 (siPackQR56 cfg.w3) (siPackQR56 cfg.w3)))
    (siAdd (siMul56 (siPackQR56 cfg.w5) (siPackQR56 cfg.w5)) (siMul56 (siPackQR56 cfg.w6) (siPackQR56 cfg.w6))))
  let j2sq := s2MulK sqD siTwo56
  cases hd0 : evalDih2D sb jS j2sq jy0 jx0 jx1 jx2 jx3 jx4 jx5 (sigBit lf.sig 0) with | none => simp only [jS, j2sq, jy0, jx0, jx1, jx2, jx3, jx4, jx5, jy3] at hd0; simp [hd0] at hr | some d0 =>
  cases hd1 : evalDih2D sb jS j2sq jy1 jx1 jx2 jx0 jx4 jx5 jx3 (sigBit lf.sig 1) with | none => simp only [jS, j2sq, jy0, jy1, jx0, jx1, jx2, jx3, jx4, jx5, jy3] at hd0 hd1; simp [hd0, hd1] at hr | some d1 =>
  cases hd2 : evalDih2D sb jS j2sq jy2 jx2 jx0 jx1 jx5 jx3 jx4 (sigBit lf.sig 2) with | none => simp only [jS, j2sq, jy0, jy1, jy2, jx0, jx1, jx2, jx3, jx4, jx5, jy3] at hd0 hd1 hd2; simp [hd0, hd1, hd2] at hr | some d2 =>
  cases hd3 : evalDih2D sb jS j2sq jy3 jx3 jx2 jx4 jx0 jx5 jx1 (sigBit lf.sig 3) with | none => simp only [jS, j2sq, jy0, jy1, jy2, jy3, jx0, jx1, jx2, jx3, jx4, jx5] at hd0 hd1 hd2 hd3; simp [hd0, hd1, hd2, hd3] at hr | some d3 =>
  cases hd4 : evalDih2D sb jS j2sq jy4 jx4 jx0 jx5 jx1 jx3 jx2 (sigBit lf.sig 4) with | none => simp only [jS, j2sq, jy0, jy1, jy2, jy3, jy4, jx0, jx1, jx2, jx3, jx4, jx5] at hd0 hd1 hd2 hd3 hd4; simp [hd0, hd1, hd2, hd3, hd4] at hr | some d4 =>
  cases hd5 : evalDih2D sb jS j2sq jy5 jx5 jx0 jx4 jx2 jx3 jx1 (sigBit lf.sig 5) with | none => simp only [jS, j2sq, jy0, jy1, jy2, jy3, jy4, jy5, jx0, jx1, jx2, jx3, jx4, jx5] at hd0 hd1 hd2 hd3 hd4 hd5; simp [hd0, hd1, hd2, hd3, hd4, hd5] at hr | some d5 =>
  have hd0' := hd0; have hd1' := hd1; have hd2' := hd2; have hd3' := hd3; have hd4' := hd4; have hd5' := hd5
  simp only [jS, j2sq, jy0, jy1, jy2, jy3, jy4, jy5, jx0, jx1, jx2, jx3, jx4, jx5] at hd0 hd1 hd2 hd3 hd4 hd5
  simp only [hd0, hd1, hd2, hd3, hd4, hd5, Option.some.injEq] at hr; subst hr
  have hd0E := evalDih2D_sound hval (sigBit lf.sig 0) hSE h2sqE hy0E hx0E hx1E hx2E hx3E hx4E hx5E hd0'
  have hd1E := evalDih2D_sound hval (sigBit lf.sig 1) hSE h2sqE hy1E hx1E hx2E hx0E hx4E hx5E hx3E hd1'
  have hd2E := evalDih2D_sound hval (sigBit lf.sig 2) hSE h2sqE hy2E hx2E hx0E hx1E hx5E hx3E hx4E hd2'
  have hd3E := evalDih2D_sound hval (sigBit lf.sig 3) hSE h2sqE hy3E hx3E hx2E hx4E hx0E hx5E hx1E hd3'
  have hd4E := evalDih2D_sound hval (sigBit lf.sig 4) hSE h2sqE hy4E hx4E hx0E hx5E hx1E hx3E hx2E hd4'
  have hd5E := evalDih2D_sound hval (sigBit lf.sig 5) hSE h2sqE hy5E hx5E hx0E hx4E hx2E hx3E hx1E hd5'
  have hw0E : S2Encl b (fun x => if !cfg.lm0 then (4 * mm1 / Real.pi) * negGR + (qrVal cfg.cB : ℝ) else (x 0 * gchi1R + gchi0R) * negGR + (qrVal cfg.cB : ℝ))
      (if !cfg.lm0 then .const (siAdd (siMul56 si4Mm1Pi (if cfg.gHalf then siNegHalf56 else siNegOne56)) (siPackQR56 cfg.cB))
       else s2AddC (s2MulK (s2AddC (s2MulK jy0 siGchi1) siGchi0) (if cfg.gHalf then siNegHalf56 else siNegOne56)) (siPackQR56 cfg.cB)) := by
    cases cfg.lm0
    · simp only [Bool.not_false, ↓reduceIte]; exact s2_const _ (V2Sound.siMem_add (V2Sound.siMem_mul56 siMem_si4Mm1Pi hnegG) (siMem_packQRVal cfg.cB))
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact s2_addC hval (s2_mulK hval (s2_addC hval (s2_mulK hval hy0E siMem_siGchi1) siMem_siGchi0) hnegG) (siMem_packQRVal cfg.cB)
  have hw3E : S2Encl b (fun x => if !cfg.lm3 then (4 * mm1 / Real.pi) * negGR else (x 1 * gchi1R + gchi0R) * negGR)
      (if !cfg.lm3 then .const (siMul56 si4Mm1Pi (if cfg.gHalf then siNegHalf56 else siNegOne56))
       else s2MulK (s2AddC (s2MulK jy3 siGchi1) siGchi0) (if cfg.gHalf then siNegHalf56 else siNegOne56)) := by
    cases cfg.lm3
    · simp only [Bool.not_false, ↓reduceIte]; exact s2_const _ (V2Sound.siMem_mul56 siMem_si4Mm1Pi hnegG)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact s2_mulK hval (s2_addC hval (s2_mulK hval hy3E siMem_siGchi1) siMem_siGchi0) hnegG
  have hwm : ∀ {v : ℝ} {s : SI}, V2Sound.siMem s v → V2Sound.siMem (siMul56 (siAdd (siMul56 s siGchi1) siGchi0) (if cfg.gHalf then siNegHalf56 else siNegOne56)) ((v * gchi1R + gchi0R) * negGR) :=
    fun hm => V2Sound.siMem_mul56 (V2Sound.siMem_add (V2Sound.siMem_mul56 hm siMem_siGchi1) siMem_siGchi0) hnegG
  have hacc6 := s2_add hval (s2_add hval (s2_add hval (s2_add hval (s2_add hval (s2_add hval
    (s2_addC hval (s2_mulK hval hsqE hcVol) (V2Sound.siMem_mul56 siMem_si8Mm1 hcG))
    (s2_mul hval hd0E hw0E)) (s2_mulK hval hd1E (hwm hy1m))) (s2_mulK hval hd2E (hwm hy2m)))
    (s2_mul hval hd3E hw3E)) (s2_mulK hval hd4E (hwm hy4m))) (s2_mulK hval hd5E (hwm hy5m))
  have hpos := s2SlackOk_pos hval (s2_sub hval hacc6 (evalPoly2DS2_sound hval cfg.poly hy0E hy3E)) hok
  intro x hx; have hpx := hpos x hx; have hrx := hsub_mem x hx; have hlm_all := hroot.lm_ok (embedY cfg x) (embedY_mem_box6 hrx)
  have hd0_eq := dih_formula_eq cfg root hroot 0 (by decide) (sigBit lf.sig 0) x hrx
  have hd1_eq := dih_formula_eq cfg root hroot 1 (by decide) (sigBit lf.sig 1) x hrx
  have hd2_eq := dih_formula_eq cfg root hroot 2 (by decide) (sigBit lf.sig 2) x hrx
  have hd3_eq := dih_formula_eq cfg root hroot 3 (by decide) (sigBit lf.sig 3) x hrx
  have hd4_eq := dih_formula_eq cfg root hroot 4 (by decide) (sigBit lf.sig 4) x hrx
  have hd5_eq := dih_formula_eq cfg root hroot 5 (by decide) (sigBit lf.sig 5) x hrx
  dsimp only [dihPerm] at hd0_eq hd1_eq hd2_eq hd3_eq hd4_eq hd5_eq
  simp only [Nat.reduceLT, ↓reduceDIte] at hd0_eq hd1_eq hd2_eq hd3_eq hd4_eq hd5_eq
  dsimp only [w2R, w3R, w5R, w6R] at hpx; simp only [embedY, vec6] at hd0_eq hd1_eq hd2_eq hd3_eq hd4_eq hd5_eq hpx
  rw [hd0_eq, hd1_eq, hd2_eq, hd3_eq, hd4_eq, hd5_eq] at hpx
  have hlm0 := lm_weight_eq cfg.gHalf cfg.lm0 (x 0) (fun h => by have := hlm_all 0; simp [cornerOxCfg, embedY, vec6, h] at this; exact this) (fun h => by have := hlm_all 0; simp [cornerOxCfg, embedY, vec6, h] at this; exact this)
  have hlm1 := lm_weight_eq cfg.gHalf true w2R (fun _ => by have := hlm_all 1; simp [cornerOxCfg, embedY, vec6] at this; exact this) (fun h => by cases h)
  have hlm2 := lm_weight_eq cfg.gHalf true w3R (fun _ => by have := hlm_all 2; simp [cornerOxCfg, embedY, vec6] at this; exact this) (fun h => by cases h)
  have hlm3 := lm_weight_eq cfg.gHalf cfg.lm3 (x 1) (fun h => by have := hlm_all 3; simp [cornerOxCfg, embedY, vec6, h] at this; exact this) (fun h => by have := hlm_all 3; simp [cornerOxCfg, embedY, vec6, h] at this; exact this)
  have hlm4 := lm_weight_eq cfg.gHalf true w5R (fun _ => by have := hlm_all 4; simp [cornerOxCfg, embedY, vec6] at this; exact this) (fun h => by cases h)
  have hlm5 := lm_weight_eq cfg.gHalf true w6R (fun _ => by have := hlm_all 5; simp [cornerOxCfg, embedY, vec6] at this; exact this) (fun h => by cases h)
  have hox_eq : oxGenFCfg (cornerOxCfg cfg) (embedY cfg x) - evalPoly2D cfg.poly (x 0) (x 1) =
      Real.sqrt (deltaXY (embedY cfg x)) * cVolR + 8 * mm1 * gR +
      dihYPerm 0 (embedY cfg x) * (if !cfg.lm0 then 4 * mm1 / Real.pi * negGR + (qrVal cfg.cB : ℝ) else (x 0 * gchi1R + gchi0R) * negGR + (qrVal cfg.cB : ℝ)) +
      dihYPerm 1 (embedY cfg x) * ((w2R * gchi1R + gchi0R) * negGR) + dihYPerm 2 (embedY cfg x) * ((w3R * gchi1R + gchi0R) * negGR) +
      dihYPerm 3 (embedY cfg x) * (if !cfg.lm3 then 4 * mm1 / Real.pi * negGR else (x 1 * gchi1R + gchi0R) * negGR) +
      dihYPerm 4 (embedY cfg x) * ((w5R * gchi1R + gchi0R) * negGR) + dihYPerm 5 (embedY cfg x) * ((w6R * gchi1R + gchi0R) * negGR) - evalPoly2D cfg.poly (x 0) (x 1) := by
    have hlm0' : (if !cfg.lm0 then 4 * mm1 / Real.pi * negGR + (qrVal cfg.cB : ℝ) else (x 0 * gchi1R + gchi0R) * negGR + (qrVal cfg.cB : ℝ)) =
        -(if cfg.gHalf then (1 / 2 : ℝ) else 1) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (x 0 / 2)) + (qrVal cfg.cB : ℝ) := by
      cases h0 : cfg.lm0 <;> simp only [h0, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlm0 ⊢ <;> linarith only [hlm0]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlm1 hlm2 hlm4 hlm5
    rw [hlm0', hlm1, hlm2, hlm3, hlm4, hlm5]
    unfold oxGenFCfg cornerOxCfg oxGenF gamma4fgcy volY volXf dihYPerm; rw [vol4f_eq]
    dsimp only [w2R, w3R, w5R, w6R]
    simp only [embedY, vec6, deltaXY, dZero, Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero, Bool.false_eq_true, ↓reduceIte, qrVal_eq_div]
    push_cast; cases hg : cfg.gHalf <;> simp only [cVolR, gR, hg, Bool.false_eq_true, ↓reduceIte] <;> ring
  dsimp only [w2R, w3R, w5R, w6R, embedY, vec6] at hox_eq
  change evalPoly2D cfg.poly (x 0) (x 1) < oxGenFCfg (cornerOxCfg cfg) (vec6 (x 0) (qrVal cfg.w2 : ℝ) (qrVal cfg.w3 : ℝ) (x 1) (qrVal cfg.w5 : ℝ) (qrVal cfg.w6 : ℝ))
  linarith only [hpx, hox_eq]

/-- **MASTER ONE-SHOT 2D CORNER POLYNOMIAL THEOREM (`FlatCoreV2` Direct `SJet2`)**. -/
theorem oxCorner2D_gt_poly_flat56 (cfg : Poly2DCfg) (root : CBox2)
    (batches : List (List Leaf2D)) (tree : Tree2D)
    (hrootB : checkCornerRoot2DB cfg root = true)
    (hbatches : ∀ b ∈ batches, checkLeaf2DBatchFlat56 cfg root b = true)
    (htree : checkTree2D ((batches.flatten.map leaf2DBox).toArray) root tree = true) :
    ∀ y1 y4 : ℝ,
      (qrVal (root.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrVal (root.hi 0) : ℝ) →
      (qrVal (root.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrVal (root.hi 1) : ℝ) →
      evalPoly2D cfg.poly y1 y4 <
        oxGenFCfg (cornerOxCfg cfg)
          (vec6 y1 (qrVal cfg.w2 : ℝ) (qrVal cfg.w3 : ℝ) y4 (qrVal cfg.w5 : ℝ) (qrVal cfg.w6 : ℝ)) := by
  have hroot := oxRootCond_of_checkCornerRoot2DB cfg root hrootB
  refine fun y1 y4 h1l h1h h4l h4h =>
    checkTree2D_sound _ _ (fun idx _ x hx => by
      obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp (by simp : ((batches.flatten.map leaf2DBox).toArray)[idx] ∈ batches.flatten.map leaf2DBox)
      obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
      rw [← hbox_eq] at hx
      have hbm := hbatches b hb_mem; unfold checkLeaf2DBatchFlat56 at hbm; rw [checkLeaf2DBatchListK_eq_all] at hbm
      exact checkLeaf2DFlat56_sound hroot (by unfold checkLeaf2DFlat56; exact List.all_eq_true.mp hbm lf hlf_b) x hx)
      tree root htree (vec2 y1 y4) fun i => by fin_cases i; exact ⟨h1l, h1h⟩; exact ⟨h4l, h4h⟩

end Kepler.Nli.OxCompact.Masters
