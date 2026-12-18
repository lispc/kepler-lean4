/-
Kepler.Nli.Tier1Diet.W64b5b.W5b2608Mono — Zero-sqrt/zero-atan `y1`-monotonicity
bridge (`d1_pos_260`) for `#11 nliLp_2608321088x` (`y4 = 63/25`, `y3 ≤ y2`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Lp232Concave
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.LpExtSound
public import Kepler.Nli.Engines.FlatJet56.Sound
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5b_2608321088x

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 FoldI deltaXY boxValidB)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.FlatJet56

set_option autoImplicit false
set_option maxRecDepth 300000

private theorem sq_mem_252_m {z : ℝ} (h : 2 ≤ z ∧ z ≤ 63 / 25) :
    4 ≤ z * z ∧ z * z ≤ 3969 / 625 :=
  ⟨le_trans (by norm_num) (mul_le_mul h.1 h.1 (by norm_num) (by linarith)),
   le_trans (mul_le_mul h.2 h.2 (by linarith) (by norm_num)) (by norm_num)⟩

private theorem bern4_nonneg {a b t c0 c1 c2 c3 c4 p : ℝ} (ha : a ≤ t) (hb : t ≤ b) (hab : a < b)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (hid : (b - a) ^ 4 * p = c0 * (b - t) ^ 4 + 4 * c1 * (t - a) * (b - t) ^ 3 +
      6 * c2 * (t - a) ^ 2 * (b - t) ^ 2 + 4 * c3 * (t - a) ^ 3 * (b - t) + c4 * (t - a) ^ 4) :
    0 ≤ p := by
  have hu : 0 ≤ t - a := by linarith
  have hv : 0 ≤ b - t := by linarith
  have hpos : 0 ≤ (b - a) ^ 4 * p := by rw [hid]; positivity
  have hba : 0 < (b - a) ^ 4 := by positivity
  exact nonneg_of_mul_nonneg_right hpos hba

private theorem sqrt_ge_quad_133_513 {t : ℝ} (hlo : 133 ≤ t) (hhi : t ≤ 513) :
    57 / 10 + (231 / 5000 : ℝ) * t - (263 / 10000000 : ℝ) * t ^ 2 ≤ Real.sqrt t := by
  rw [Real.le_sqrt (by nlinarith only [hlo, hhi]) (by linarith)]
  have hP : 0 ≤ t - (57 / 10 + (231 / 5000 : ℝ) * t - (263 / 10000000 : ℝ) * t ^ 2) ^ 2 := by
    by_cases h1 : t ≤ 323
    · exact bern4_nonneg hlo h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (c0 := 350972674673151 / 10 ^ 14) (c1 := 862837786119081 / 10 ^ 14)
        (c2 := 810090506444911 / 10 ^ 14) (c3 := 546336449907641 / 10 ^ 14) (c4 := 335039498274271 / 10 ^ 14) (by ring)
    · by_cases h2 : t ≤ 418
      · exact bern4_nonneg (le_of_not_ge h1) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (c0 := 335039498274271 / 10 ^ 14) (c1 := 114695511228793 / 50000000000000)
          (c2 := 34214205716719 / 25000000000000) (c3 := 11296235590377 / 12500000000000) (c4 := 7326833435391 / 6250000000000) (by ring)
      · exact bern4_nonneg (le_of_not_ge h2) hhi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (c0 := 7326833435391 / 6250000000000) (c1 := 18011098151187 / 12500000000000)
          (c2 := 61073655959959 / 25000000000000) (c3 := 222572988898763 / 50000000000000) (c4 := 768308115742191 / 10 ^ 14) (by ring)
  linarith

private theorem arctan_taylor_bound {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x ∧ Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  have mono_ge0 : ∀ (f d : ℝ → ℝ), (∀ t, HasDerivAt f (d t) t) → (∀ t, 0 ≤ d t) → f 0 = 0 → 0 ≤ f x := fun f d hhd hd h0 => by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (hhd t).continuousAt.continuousWithinAt)
      (fun t _ => (hhd t).differentiableAt.differentiableWithinAt) (fun t _ => by rw [(hhd t).deriv]; exact hd t)
    linarith [hm Set.self_mem_Ici hx hx]
  have hd3 : ∀ t : ℝ, HasDerivAt (fun u => u ^ 3 / 3) (t ^ 2) t := fun t =>
    ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by norm_num)
  have hd5 : ∀ t : ℝ, HasDerivAt (fun u => u ^ 5 / 5) (t ^ 4) t := fun t =>
    ((hasDerivAt_pow 5 t).div_const 5).congr_deriv (by norm_num)
  constructor
  · have h := mono_ge0 (fun t => Real.arctan t - (t - t ^ 3 / 3)) (fun t => t ^ 4 / (1 + t ^ 2))
      (fun t => ((Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).sub (hd3 t))).congr_deriv (by
        field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring))
      (fun t => by positivity) (by simp)
    linarith
  · have h := mono_ge0 (fun t => (t - t ^ 3 / 3 + t ^ 5 / 5) - Real.arctan t) (fun t => t ^ 6 / (1 + t ^ 2))
      (fun t => ((((hasDerivAt_id t).sub (hd3 t)).add (hd5 t)).sub (Real.hasDerivAt_arctan t)).congr_deriv (by
        field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring))
      (fun t => by positivity) (by simp)
    linarith

private theorem atan_ge_96_sub {t : ℝ} (ht : t ≤ 7 / 20) :
    (24 / 25 : ℝ) * t - 6 / 1000 ≤ Real.arctan t := by
  let h : ℝ → ℝ := fun u => Real.arctan u - (24 / 25 : ℝ) * u + 6 / 1000
  have hhd : ∀ u : ℝ, HasDerivAt h (1 / (1 + u ^ 2) - 24 / 25) u := fun u =>
    (((Real.hasDerivAt_arctan u).sub ((hasDerivAt_id u).const_mul (24 / 25 : ℝ))).add_const _).congr_deriv (by simp [one_div])
  set s := (Real.sqrt 24)⁻¹
  have hs24_pos : (0 : ℝ) < Real.sqrt 24 := Real.sqrt_pos.mpr (by norm_num)
  have hs_pos : 0 < s := inv_pos.mpr hs24_pos
  have hs_sq : s ^ 2 = 1 / 24 := by simp only [s, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)]; ring
  have hs24_gt : (489 / 100 : ℝ) < Real.sqrt 24 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_ub : s < 100 / 489 := by simp only [s]; rw [inv_lt_comm₀ hs24_pos (by norm_num)]; linarith
  have hneg_val : 0 ≤ h (-s) := by
    have hp5 := (arctan_taylor_bound hs_pos.le).2
    have hs3 : s ^ 3 = s / 24 := by rw [show s ^ 3 = s * s ^ 2 by ring, hs_sq]; ring
    have hs5 : s ^ 5 = s / 576 := by rw [show s ^ 5 = s * (s ^ 2) ^ 2 by ring, hs_sq]; ring
    simp only [h, Real.arctan_neg]; rw [hs3, hs5] at hp5; linarith
  have htop_val : 0 ≤ h (7 / 20) := by
    have hc := (arctan_taylor_bound (x := (7 / 20 : ℝ)) (by norm_num)).1
    simp only [h]; norm_num at hc; linarith
  have hd_sign : ∀ u : ℝ, (s ^ 2 ≤ u ^ 2 → deriv h u ≤ 0) ∧ (u ^ 2 ≤ s ^ 2 → 0 ≤ deriv h u) := fun u => by
    rw [(hhd u).deriv, hs_sq]
    have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
    exact ⟨fun hu => by rw [sub_nonpos, div_le_div_iff₀ hpos (by norm_num)]; linarith,
           fun hu => by rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hpos]; linarith⟩
  have hres : 0 ≤ h t := by
    by_cases h1 : t ≤ -s
    · exact le_trans hneg_val (antitoneOn_of_deriv_nonpos (convex_Iic (-s))
        (fun u _ => (hhd u).continuousAt.continuousWithinAt) (fun u _ => (hhd u).differentiableAt.differentiableWithinAt)
        (fun u hu => (hd_sign u).1 (by have : u ≤ -s := interior_subset hu; nlinarith only [hs_pos, this])) h1 Set.self_mem_Iic h1)
    · by_cases h2 : t ≤ s
      · exact le_trans hneg_val (monotoneOn_of_deriv_nonneg (convex_Icc (-s) s)
          (fun u _ => (hhd u).continuousAt.continuousWithinAt) (fun u _ => (hhd u).differentiableAt.differentiableWithinAt)
          (fun u hu => by rw [interior_Icc] at hu; exact (hd_sign u).2 (by nlinarith only [hs_pos, hu.1, hu.2]))
          ⟨le_rfl, by linarith⟩ ⟨le_of_not_ge h1, h2⟩ (le_of_not_ge h1))
      · exact le_trans htop_val (antitoneOn_of_deriv_nonpos (convex_Icc s (7 / 20))
          (fun u _ => (hhd u).continuousAt.continuousWithinAt) (fun u _ => (hhd u).differentiableAt.differentiableWithinAt)
          (fun u hu => by rw [interior_Icc] at hu; exact (hd_sign u).1 (by nlinarith only [hs_pos, hu.1, hu.2]))
          ⟨le_of_not_ge h2, ht⟩ ⟨by linarith, le_rfl⟩ ht)
  simp only [h] at hres; linarith

private theorem nthOptG_append_left {β : Type} : ∀ (m acc : List β) (k : Nat), k < m.length →
    OxI.nthOptG (m ++ acc) k = OxI.nthOptG m k
  | [], _, _, hk => by simp at hk
  | _ :: _, _, 0, _ => rfl
  | _ :: ms, acc, k + 1, hk => nthOptG_append_left ms acc k (by simp at hk; omega)

private theorem idxGetG_new {β : Type} (m acc : List β) {b i : Nat}
    (hb : acc.length = b) (hlo : b ≤ i) (hhi : i < b + m.length) :
    OxI.idxGetG (m ++ acc) i = OxI.nthOptG m (b + m.length - 1 - i) := by
  unfold OxI.idxGetG
  rw [show (m ++ acc).length - 1 - i = b + m.length - 1 - i by simp [hb]; omega]
  exact nthOptG_append_left m acc _ (by omega)

private theorem fold_step_app {β : Type} {eval : List β → OxI.NNode 6 → Option β} {nd : OxI.NNode 6}
    {nds : List (OxI.NNode 6)} {m acc res : List β} {v : β}
    (h1 : eval (m ++ acc) nd = some v) (h2 : FoldI eval nds ((v :: m) ++ acc) = some res) :
    FoldI eval (nd :: nds) (m ++ acc) = some res :=
  Kepler.Nli.Engines.OxCompact.fold_cons_eq h1 h2

open OxI (idxGetG) in
open Kepler.Nli.Engines.OxCompact (mk2 mkc FoldI fold_cons_eq fold_append_chain idxGetG_append idxGetG_cons_old idxGetG_cons_top sumX) in
private theorem fold_mkD1AlgQuadNodes (aDih c0 c1 c2 cSlope : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (Shards.mkD1AlgQuadNodes aDih c0 c1 c2 cSlope) [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ,
        let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
        let x4 := x 3 * x 3; let x5 := x 4 * x 4; let x6 := x 5 * x 5
        let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
        let d41 := deltaX4 x1 x2 x3 x4 x5 x6
        let d42 := deltaX4 x2 x3 x1 x5 x6 x4
        let d43 := deltaX4 x3 x1 x2 x6 x4 x5
        let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) +
          d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 - x1) * u135⁻¹)
        let g2 := (x 0 * (x 1)⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
        let g3 := (x 0 * (x 2)⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
        ff x = ((rho (x 0) + (qrToQ aDih : ℝ)) * g1 + rho (x 1) * g2 + rho (x 2) * g3) +
          ((qrToQ c0 : ℝ) + deltaXY x * ((qrToQ c1 : ℝ) - deltaXY x * (qrToQ c2 : ℝ))) +
          (0 - d41) * (((25 / 13 : ℝ) * const1) * (qrToQ cSlope : ℝ)) * (x 0 * 2)⁻¹) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeNodes
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0; set X2 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * x 1
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x 2 * x 2; set X4 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * x 3
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x 4 * x 4; set X6 : (Fin 6 → ℝ) → ℝ := fun x => x 5 * x 5
  -- bHead: 11 nodes (24..34)
  obtain ⟨h0, hh0⟩ := opaque_fn (fun x => X2 x + X3 x); obtain ⟨h1, hh1⟩ := opaque_fn (fun x => h0 x - X4 x)
  obtain ⟨h2, hh2⟩ := opaque_fn (fun x => X1 x + X3 x); obtain ⟨h3, hh3⟩ := opaque_fn (fun x => h2 x - X5 x)
  obtain ⟨h4, hh4⟩ := opaque_fn (fun x => X1 x + X2 x); obtain ⟨h5, hh5⟩ := opaque_fn (fun x => h4 x - X6 x)
  obtain ⟨h7, hh7⟩ := opaque_fn (fun x => h4 x + X3 x); obtain ⟨h8, hh8⟩ := opaque_fn (fun x => X4 x + X5 x)
  obtain ⟨h9, hh9⟩ := opaque_fn (fun x => h8 x + X6 x); obtain ⟨h10, hh10⟩ := opaque_fn (fun x => h7 x + h9 x)
  set mH : List ((Fin 6 → ℝ) → ℝ) := [h10, h9, h8, h7, h4, h5, h4, h3, h2, h1, h0]
  have hfH : FoldI evalLpFunI
      [mk2 2 7 8, mk2 3 24 9, mk2 2 6 8, mk2 3 26 10, mk2 2 6 7, mk2 3 28 11,
       mk2 2 6 7, mk2 2 30 8, mk2 2 9 10, mk2 2 32 11, mk2 2 31 33] acc0 = some (mH ++ acc0) := by
    have hold : ∀ m i, i < 24 → idxGetG (m ++ acc0) i = idxGetG acc0 i := fun m i hi => idxGetG_append m acc0 i (by omega)
    have hnew : ∀ m i, 24 ≤ i → i < 24 + m.length → idxGetG (m ++ acc0) i = OxI.nthOptG m (24 + m.length - 1 - i) :=
      fun m i h1 h2 => idxGetG_new m acc0 hlen0 h1 h2
    have hx := fun j : Fin 6 => hinv0.hx j
    change FoldI evalLpFunI _ ([] ++ acc0) = some (mH ++ acc0)
    repeat' (first
      | rfl
      | (apply fold_step_app
         · simp (discharger := ((try simp only [List.length_cons, List.length_nil]); omega)) only
             [evalLpFunI, evalLpFun, mk2, hold, hnew,
              show idxGetG acc0 6 = some X1 from hx 0, show idxGetG acc0 7 = some X2 from hx 1,
              show idxGetG acc0 8 = some X3 from hx 2, show idxGetG acc0 9 = some X4 from hx 3,
              show idxGetG acc0 10 = some X5 from hx 4, show idxGetG acc0 11 = some X6 from hx 5,
              List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, OxI.nthOptG,
              ← hh0, ← hh1, ← hh2, ← hh3, ← hh4, ← hh5, ← hh7, ← hh8, ← hh9, ← hh10]; rfl))
  set accH := mH ++ acc0
  have hlenH : accH.length = 35 := by simp [accH, mH, hlen0]
  have hinvH : LpPreludeInv accH := hinv0.append mH
  have hh10_eq : h10 = sumX := funext fun x => by simp [hh10, hh9, hh8, hh7, hh4, X1, X2, X3, X4, X5, X6, sumX]; ring
  have hgetH : ∀ i, 24 ≤ i → i < 35 → idxGetG accH i = OxI.nthOptG mH (34 - i) := fun i h1 h2 =>
    idxGetG_new mH acc0 hlen0 h1 (by simpa [mH] using h2)
  have hgetS_H : idxGetG accH 34 = some sumX := by
    rw [hgetH 34 (by omega) (by omega)]; exact congrArg some hh10_eq
  -- bDel (35..49), bu1 (50..55), bu2 (56..61), bInvU (62..63)
  obtain ⟨fDel, mDel, hfDel, hlDel, hDelVal⟩ := fold_deltaFromABlock 6 7 8 25 27 29 accH X1 X2 X3 h1 h3 h5 hinvH
    (hinvH.hx 0) (by omega) (hinvH.hx 1) (by omega) (hinvH.hx 2) (by omega)
    (hgetH 25 (by omega) (by omega)) (by omega) (hgetH 27 (by omega) (by omega)) (by omega)
    (hgetH 29 (by omega) (by omega)) (by omega)
  rw [hlenH] at hfDel
  have hfDel_eq : fDel = deltaXY := funext fun x => by rw [hDelVal x]; simp only [hh1, hh0, hh3, hh2, hh5, hh4, X1, X2, X3, X4, X5, X6, deltaXY, deltaX]; ring
  set accDel := (fDel :: mDel) ++ accH; have hinvDel : LpPreludeInv accDel := hinvH.append _; have hlenDel : accDel.length = 50 := by simp [accDel, hlDel, hlenH]
  have hgetDel : idxGetG accDel 49 = some deltaXY := by rw [show (49 : Nat) = accH.length + mDel.length by omega, get_head_lp fDel mDel accH, hfDel_eq]
  have hgetS_Del : idxGetG accDel 34 = some sumX := by rw [show accDel = (fDel :: mDel) ++ accH from rfl, idxGetG_append _ accH 34 (by omega), hgetS_H]
  obtain ⟨mu1, hfu1, hlu1⟩ := fold_upsBlock 0 1 5 accDel hinvDel; rw [hlenDel] at hfu1
  set fu1 : (Fin 6 → ℝ) → ℝ := fun x => upsX (X1 x) (X2 x) (X6 x)
  set accU1 := (fu1 :: mu1) ++ accDel; have hinvU1 : LpPreludeInv accU1 := hinvDel.append _; have hlenU1 : accU1.length = 56 := by simp [accU1, hlu1, hlenDel]
  obtain ⟨mu2, hfu2, hlu2⟩ := fold_upsBlock 0 2 4 accU1 hinvU1; rw [hlenU1] at hfu2
  set fu2 : (Fin 6 → ℝ) → ℝ := fun x => upsX (X1 x) (X3 x) (X5 x)
  set accU2 := (fu2 :: mu2) ++ accU1; have hinvU2 : LpPreludeInv accU2 := hinvU1.append _; have hlenU2 : accU2.length = 62 := by simp [accU2, hlu2, hlenU1]
  set finv1 : (Fin 6 → ℝ) → ℝ := fun x => (fu1 x)⁻¹; set finv2 : (Fin 6 → ℝ) → ℝ := fun x => (fu2 x)⁻¹
  have hgu1 : idxGetG accU2 55 = some fu1 := by
    rw [idxGetG_append _ accU1 55 (by omega), show (55 : Nat) = accDel.length + mu1.length by omega]; exact get_head_lp fu1 mu1 accDel
  have hgu2 : idxGetG accU2 61 = some fu2 := by rw [show (61 : Nat) = accU1.length + mu2.length by omega]; exact get_head_lp fu2 mu2 accU1
  have hfinv : FoldI evalLpFunI [mk2 5 55 0, mk2 5 61 0] accU2 = some (finv2 :: finv1 :: accU2) :=
    fold_cons_eq (by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgu1])
      (fold_cons_eq (by simp only [evalLpFunI, evalLpFun, mk2]; rw [idxGetG_cons_old _ _ _ (by omega), hgu2]) rfl)
  set accInv := finv2 :: finv1 :: accU2; have hinvInv : LpPreludeInv accInv := hinvU2.append [finv2, finv1]; have hlenInv : accInv.length = 64 := by simp [accInv, hlenU2]
  have hInv_to_Del : ∀ i < 50, idxGetG accInv i = idxGetG accDel i := fun i hi => by
    rw [show accInv = ([finv2, finv1] ++ (fu2 :: mu2) ++ (fu1 :: mu1)) ++ accDel by simp [accInv, accU2, accU1, List.append_assoc],
        idxGetG_append _ accDel i (by omega)]
  -- bd41 (64..72), bd42 (73..81), bd43 (82..90)
  obtain ⟨md41, hfd41, hld41⟩ := fold_d4Block 0 1 2 3 4 5 34 accInv hinvInv (by rw [hInv_to_Del 34 (by omega)]; exact hgetS_Del) (by omega) (fun _ => by unfold sumX; ring)
  rw [hlenInv] at hfd41; set fd41 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (X1 x) (X2 x) (X3 x) (X4 x) (X5 x) (X6 x)
  set accD41 := (fd41 :: md41) ++ accInv; have hinvD41 : LpPreludeInv accD41 := hinvInv.append _; have hlenD41 : accD41.length = 73 := by simp [accD41, hld41, hlenInv]
  obtain ⟨md42, hfd42, hld42⟩ := fold_d4Block 1 2 0 4 5 3 34 accD41 hinvD41 (by rw [idxGetG_append _ accInv 34 (by omega), hInv_to_Del 34 (by omega)]; exact hgetS_Del) (by omega) (fun _ => by unfold sumX; ring)
  rw [hlenD41] at hfd42; set fd42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (X2 x) (X3 x) (X1 x) (X5 x) (X6 x) (X4 x)
  set accD42 := (fd42 :: md42) ++ accD41; have hinvD42 : LpPreludeInv accD42 := hinvD41.append _; have hlenD42 : accD42.length = 82 := by simp [accD42, hld42, hlenD41]
  obtain ⟨md43, hfd43, hld43⟩ := fold_d4Block 2 0 1 5 3 4 34 accD42 hinvD42
    (by rw [show accD42 = ((fd42 :: md42) ++ (fd41 :: md41)) ++ accInv by simp [accD42, accD41, List.append_assoc], idxGetG_append _ accInv 34 (by omega), hInv_to_Del 34 (by omega)]; exact hgetS_Del)
    (by omega) (fun _ => by unfold sumX; ring)
  rw [hlenD42] at hfd43; set fd43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (X3 x) (X1 x) (X2 x) (X6 x) (X4 x) (X5 x)
  set accD43 := (fd43 :: md43) ++ accD42; have hinvD43 : LpPreludeInv accD43 := hinvD42.append _; have hlenD43 : accD43.length = 91 := by simp [accD43, hld43, hlenD42]
  have hD43_to_Inv : ∀ i < 64, idxGetG accD43 i = idxGetG accInv i := fun i hi => by
    rw [show accD43 = ((fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41)) ++ accInv by simp [accD43, accD42, accD41, List.append_assoc],
        idxGetG_append _ accInv i (by omega)]
  have hgetS_d43 : idxGetG accD43 34 = some sumX := by rw [hD43_to_Inv 34 (by omega), hInv_to_Del 34 (by omega)]; exact hgetS_Del
  have hgetDel_d43 : idxGetG accD43 49 = some deltaXY := by rw [hD43_to_Inv 49 (by omega), hInv_to_Del 49 (by omega)]; exact hgetDel
  have hget_inv1 : idxGetG accD43 62 = some finv1 := by rw [hD43_to_Inv 62 (by omega), show (62 : Nat) = accU2.length + [].length by simp [hlenU2]]; exact get_in_m_lp [finv2] [] accU2 finv1
  have hget_inv2 : idxGetG accD43 63 = some finv2 := by rw [hD43_to_Inv 63 (by omega), show (63 : Nat) = accU2.length + [finv1].length by simp [hlenU2]]; exact get_head_lp finv2 [finv1] accU2
  have hget_d41 : idxGetG accD43 72 = some fd41 := by
    rw [show accD43 = ((fd43 :: md43) ++ (fd42 :: md42)) ++ accD41 by simp [accD43, accD42, List.append_assoc],
        idxGetG_append _ accD41 72 (by omega), show (72 : Nat) = accInv.length + md41.length by omega]; exact get_head_lp fd41 md41 accInv
  have hget_d42 : idxGetG accD43 81 = some fd42 := by
    rw [idxGetG_append _ accD42 81 (by omega), show (81 : Nat) = accD41.length + md42.length by omega]; exact get_head_lp fd42 md42 accD41
  have hget_d43 : idxGetG accD43 90 = some fd43 := by rw [show (90 : Nat) = accD42.length + md43.length by omega]; exact get_head_lp fd43 md43 accD42
  -- bG: 30 nodes (91..120)
  obtain ⟨g0, h_g0⟩ := opaque_fn (fun x => X1 x * 3); obtain ⟨g1, h_g1⟩ := opaque_fn (fun x => X4 x * 3)
  obtain ⟨g2, h_g2⟩ := opaque_fn (fun x => sumX x - g0 x); obtain ⟨g3, h_g3⟩ := opaque_fn (fun x => g2 x - g1 x)
  obtain ⟨g4, h_g4⟩ := opaque_fn (fun x => 0 - g3 x); obtain ⟨g5, h_g5⟩ := opaque_fn (fun x => X2 x + X6 x)
  obtain ⟨g6, h_g6⟩ := opaque_fn (fun x => g5 x - X1 x); obtain ⟨g7, h_g7⟩ := opaque_fn (fun x => g6 x * finv1 x)
  obtain ⟨g8, h_g8⟩ := opaque_fn (fun x => X3 x + X5 x); obtain ⟨g9, h_g9⟩ := opaque_fn (fun x => g8 x - X1 x)
  obtain ⟨g10, h_g10⟩ := opaque_fn (fun x => g9 x * finv2 x); obtain ⟨g11, h_g11⟩ := opaque_fn (fun x => g7 x + g10 x)
  obtain ⟨g12, h_g12⟩ := opaque_fn (fun x => fd41 x * g11 x); obtain ⟨g13, h_g13⟩ := opaque_fn (fun x => g4 x + g12 x)
  obtain ⟨g14, h_g14⟩ := opaque_fn (fun x => (x 1)⁻¹); obtain ⟨g15, h_g15⟩ := opaque_fn (fun x => x 0 * g14 x)
  obtain ⟨g16, h_g16⟩ := opaque_fn (fun x => X2 x - X3 x); obtain ⟨g17, h_g17⟩ := opaque_fn (fun x => g16 x + X4 x)
  obtain ⟨g18, h_g18⟩ := opaque_fn (fun x => 0 - g17 x); obtain ⟨g19, h_g19⟩ := opaque_fn (fun x => fd42 x * g7 x)
  obtain ⟨g20, h_g20⟩ := opaque_fn (fun x => g18 x + g19 x); obtain ⟨g21, h_g21⟩ := opaque_fn (fun x => g15 x * g20 x)
  obtain ⟨g22, h_g22⟩ := opaque_fn (fun x => (x 2)⁻¹); obtain ⟨g23, h_g23⟩ := opaque_fn (fun x => x 0 * g22 x)
  obtain ⟨g24, h_g24⟩ := opaque_fn (fun x => X3 x - X2 x); obtain ⟨g25, h_g25⟩ := opaque_fn (fun x => g24 x + X4 x)
  obtain ⟨g26, h_g26⟩ := opaque_fn (fun x => 0 - g25 x); obtain ⟨g27, h_g27⟩ := opaque_fn (fun x => fd43 x * g10 x)
  obtain ⟨g28, h_g28⟩ := opaque_fn (fun x => g26 x + g27 x); obtain ⟨g29, h_g29⟩ := opaque_fn (fun x => g23 x * g28 x)
  set mG : List ((Fin 6 → ℝ) → ℝ) :=
    [g29, g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14,
     g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0]
  have hfG : FoldI evalLpFunI
      [mk2 4 6 15, mk2 4 9 15, mk2 3 34 91, mk2 3 93 92, mk2 3 12 94,
       mk2 2 7 11, mk2 3 96 6, mk2 4 97 62, mk2 2 8 10, mk2 3 99 6, mk2 4 100 63,
       mk2 2 98 101, mk2 4 72 102, mk2 2 95 103, mk2 5 1 0, mk2 4 0 105,
       mk2 3 7 8, mk2 2 107 9, mk2 3 12 108, mk2 4 81 98, mk2 2 109 110, mk2 4 106 111,
       mk2 5 2 0, mk2 4 0 113, mk2 3 8 7, mk2 2 115 9, mk2 3 12 116, mk2 4 90 101,
       mk2 2 117 118, mk2 4 114 119] accD43 = some (mG ++ accD43) := by
    have hold : ∀ m i, i < 91 → idxGetG (m ++ accD43) i = idxGetG accD43 i := fun m i hi => idxGetG_append m accD43 i (by omega)
    have hnew : ∀ m i, 91 ≤ i → i < 91 + m.length → idxGetG (m ++ accD43) i = OxI.nthOptG m (91 + m.length - 1 - i) :=
      fun m i h1 h2 => idxGetG_new m accD43 hlenD43 h1 h2
    have hx := fun j : Fin 6 => hinvD43.hx j; have hy := fun j : Fin 6 => hinvD43.hy j
    change FoldI evalLpFunI _ ([] ++ accD43) = some (mG ++ accD43)
    repeat' (first
      | rfl
      | (apply fold_step_app
         · simp (discharger := ((try simp only [List.length_cons, List.length_nil]); omega)) only
             [evalLpFunI, evalLpFun, mk2, hold, hnew,
              show idxGetG accD43 0 = some (fun x => x 0) from hy 0, show idxGetG accD43 1 = some (fun x => x 1) from hy 1,
              show idxGetG accD43 2 = some (fun x => x 2) from hy 2,
              show idxGetG accD43 6 = some X1 from hx 0, show idxGetG accD43 7 = some X2 from hx 1,
              show idxGetG accD43 8 = some X3 from hx 2, show idxGetG accD43 9 = some X4 from hx 3,
              show idxGetG accD43 10 = some X5 from hx 4, show idxGetG accD43 11 = some X6 from hx 5,
              hinvD43.hc0, hinvD43.hc3, hgetS_d43, hget_inv1, hget_inv2, hget_d41, hget_d42, hget_d43,
              List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, OxI.nthOptG,
              ← h_g0, ← h_g1, ← h_g2, ← h_g3, ← h_g4, ← h_g5, ← h_g6, ← h_g7, ← h_g8, ← h_g9,
              ← h_g10, ← h_g11, ← h_g12, ← h_g13, ← h_g14, ← h_g15, ← h_g16, ← h_g17, ← h_g18, ← h_g19,
              ← h_g20, ← h_g21, ← h_g22, ← h_g23, ← h_g24, ← h_g25, ← h_g26, ← h_g27, ← h_g28, ← h_g29]; rfl))
  set accG := mG ++ accD43; have hinvG : LpPreludeInv accG := hinvD43.append mG; have hlenG : accG.length = 121 := by simp [accG, mG, hlenD43]
  -- br1 (121..123), br2 (124..126), br3 (127..129), ba (130..131)
  obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock 0 accG hinvG; rw [hlenG] at hfr1
  set accR1 := ((fun x => rho (x 0)) :: mr1) ++ accG; have hinvR1 : LpPreludeInv accR1 := hinvG.append _; have hlenR1 : accR1.length = 124 := by simp [accR1, hlr1, hlenG]
  obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock 1 accR1 hinvR1; rw [hlenR1] at hfr2
  set accR2 := ((fun x => rho (x 1)) :: mr2) ++ accR1; have hinvR2 : LpPreludeInv accR2 := hinvR1.append _; have hlenR2 : accR2.length = 127 := by simp [accR2, hlr2, hlenR1]
  obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock 2 accR2 hinvR2; rw [hlenR2] at hfr3
  set accR3 := ((fun x => rho (x 2)) :: mr3) ++ accR2; have hinvR3 : LpPreludeInv accR3 := hinvR2.append _; have hlenR3 : accR3.length = 130 := by simp [accR3, hlr3, hlenR2]
  set faC : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ aDih : ℝ); set fe1 : (Fin 6 → ℝ) → ℝ := fun x => rho (x 0) + (qrToQ aDih : ℝ)
  have hget_r1 : idxGetG accR3 123 = some (fun x => rho (x 0)) := by
    rw [show accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2)) ++ accR1 by simp [accR3, accR2, List.append_assoc],
        idxGetG_append _ accR1 123 (by omega), show (123 : Nat) = accG.length + mr1.length by omega]; exact get_head_lp _ mr1 accG
  have hget_r2 : idxGetG accR3 126 = some (fun x => rho (x 1)) := by
    rw [idxGetG_append _ accR2 126 (by omega), show (126 : Nat) = accR1.length + mr2.length by omega]; exact get_head_lp _ mr2 accR1
  have hget_r3 : idxGetG accR3 129 = some (fun x => rho (x 2)) := by rw [show (129 : Nat) = accR2.length + mr3.length by omega]; exact get_head_lp _ mr3 accR2
  have hfba : FoldI evalLpFunI [mkc aDih, mk2 2 123 130] accR3 = some (fe1 :: faC :: accR3) :=
    fold_cons_eq rfl (fold_cons_eq (by simp only [evalLpFunI, evalLpFun, mk2]; rw [idxGetG_cons_old _ _ _ (by omega), hget_r1, ← hlenR3, idxGetG_cons_top]; rfl) rfl)
  set accA := fe1 :: faC :: accR3; have hinvA : LpPreludeInv accA := hinvR3.append [fe1, faC]; have hlenA : accA.length = 132 := by simp [accA, hlenR3]
  have hA_to_R3 : ∀ i < 130, idxGetG accA i = idxGetG accR3 i := fun i hi => idxGetG_append [fe1, faC] accR3 i (by omega)
  have hR3_to_G : ∀ i < 121, idxGetG accR3 i = idxGetG accG i := fun i hi => by
    rw [show accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x => rho (x 0)) :: mr1)) ++ accG by simp [accR3, accR2, accR1, List.append_assoc],
        idxGetG_append _ accG i (by omega)]
  have hgetA_G : ∀ i, 91 ≤ i → i < 121 → idxGetG accA i = OxI.nthOptG mG (120 - i) := fun i h1 h2 => by
    rw [hA_to_R3 i (by omega), hR3_to_G i (by omega)]; exact idxGetG_new mG accD43 hlenD43 h1 (by simpa [mG] using h2)
  have hget_fe1 : idxGetG accA 131 = some fe1 := by rw [show (131 : Nat) = accR3.length + [faC].length by simp [hlenR3]]; exact get_head_lp fe1 [faC] accR3
  have hget_r2A : idxGetG accA 126 = some (fun x => rho (x 1)) := by rw [hA_to_R3 126 (by omega)]; exact hget_r2
  have hget_r3A : idxGetG accA 129 = some (fun x => rho (x 2)) := by rw [hA_to_R3 129 (by omega)]; exact hget_r3
  have hget_DelA : idxGetG accA 49 = some deltaXY := by rw [hA_to_R3 49 (by omega), hR3_to_G 49 (by omega), idxGetG_append _ accD43 49 (by omega)]; exact hgetDel_d43
  have hget_d41A : idxGetG accA 72 = some fd41 := by rw [hA_to_R3 72 (by omega), hR3_to_G 72 (by omega), idxGetG_append _ accD43 72 (by omega)]; exact hget_d41
  -- bFin: 21 nodes (132..152)
  obtain ⟨f0, h_f0⟩ := opaque_fn (fun x => fe1 x * g13 x); obtain ⟨f1, h_f1⟩ := opaque_fn (fun x => rho (x 1) * g21 x)
  obtain ⟨f2, h_f2⟩ := opaque_fn (fun x => f0 x + f1 x); obtain ⟨f3, h_f3⟩ := opaque_fn (fun x => rho (x 2) * g29 x)
  obtain ⟨f4, h_f4⟩ := opaque_fn (fun x => f2 x + f3 x); obtain ⟨f5, h_f5⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c0 : ℝ))
  obtain ⟨f6, h_f6⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c1 : ℝ)); obtain ⟨f7, h_f7⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c2 : ℝ))
  obtain ⟨f8, h_f8⟩ := opaque_fn (fun x => deltaXY x * f7 x); obtain ⟨f9, h_f9⟩ := opaque_fn (fun x => f6 x - f8 x)
  obtain ⟨f10, h_f10⟩ := opaque_fn (fun x => deltaXY x * f9 x); obtain ⟨f11, h_f11⟩ := opaque_fn (fun x => f5 x + f10 x)
  obtain ⟨f12, h_f12⟩ := opaque_fn (fun x => f4 x + f11 x); obtain ⟨f13, h_f13⟩ := opaque_fn (fun x => x 0 * 2)
  obtain ⟨f14, h_f14⟩ := opaque_fn (fun x => (f13 x)⁻¹); obtain ⟨f15, h_f15⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cSlope : ℝ))
  obtain ⟨f16, h_f16⟩ := opaque_fn (fun x => ((25 / 13 : ℝ) * const1) * f15 x); obtain ⟨f17, h_f17⟩ := opaque_fn (fun x => 0 - fd41 x)
  obtain ⟨f18, h_f18⟩ := opaque_fn (fun x => f17 x * f16 x); obtain ⟨f19, h_f19⟩ := opaque_fn (fun x => f18 x * f14 x)
  obtain ⟨f20, h_f20⟩ := opaque_fn (fun x => f12 x + f19 x)
  set mF : List ((Fin 6 → ℝ) → ℝ) := [f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0]
  have hfF : FoldI evalLpFunI
      [mk2 4 131 104, mk2 4 126 112, mk2 2 132 133, mk2 4 129 120, mk2 2 134 135,
       mkc c0, mkc c1, mkc c2, mk2 4 49 139, mk2 3 138 140, mk2 4 49 141, mk2 2 137 142,
       mk2 2 136 143, mk2 4 0 14, mk2 5 145 0, mkc cSlope, mk2 4 22 147, mk2 3 12 72,
       mk2 4 149 148, mk2 4 150 146, mk2 2 144 151] accA = some (mF ++ accA) := by
    have hold : ∀ m i, i < 132 → idxGetG (m ++ accA) i = idxGetG accA i := fun m i hi => idxGetG_append m accA i (by omega)
    have hnew : ∀ m i, 132 ≤ i → i < 132 + m.length → idxGetG (m ++ accA) i = OxI.nthOptG m (132 + m.length - 1 - i) :=
      fun m i h1 h2 => idxGetG_new m accA hlenA h1 h2
    have h_f5' := h_f5; simp only [qrToQ_def] at h_f5'
    have h_f6' := h_f6; simp only [qrToQ_def] at h_f6'
    have h_f7' := h_f7; simp only [qrToQ_def] at h_f7'
    have h_f15' := h_f15; simp only [qrToQ_def] at h_f15'
    have hg13 : idxGetG accA 104 = some g13 := hgetA_G 104 (by omega) (by omega)
    have hg21 : idxGetG accA 112 = some g21 := hgetA_G 112 (by omega) (by omega)
    have hg29 : idxGetG accA 120 = some g29 := hgetA_G 120 (by omega) (by omega)
    change FoldI evalLpFunI _ ([] ++ accA) = some (mF ++ accA)
    repeat' (first
      | rfl
      | (apply fold_step_app
         · simp (discharger := ((try simp only [List.length_cons, List.length_nil]); omega)) only
             [evalLpFunI, evalLpFun, mk2, mkc, qrToQ_def, hold, hnew,
              show idxGetG accA 0 = some (fun x => x 0) from hinvA.hy 0,
              hinvA.hc0, hinvA.hc2, hinvA.hRhoSlope, hget_fe1, hget_r2A, hget_r3A, hget_DelA, hget_d41A,
              hg13, hg21, hg29, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, OxI.nthOptG,
              ← h_f0, ← h_f1, ← h_f2, ← h_f3, ← h_f4, ← h_f5', ← h_f6', ← h_f7', ← h_f8, ← h_f9,
              ← h_f10, ← h_f11, ← h_f12, ← h_f13, ← h_f14, ← h_f15', ← h_f16, ← h_f17, ← h_f18, ← h_f19, ← h_f20]; rfl))
  have hfull : FoldI evalLpFunI (Shards.mkD1AlgQuadNodes aDih c0 c1 c2 cSlope) [] = some (f20 :: (mF.tail ++ accA)) := by
    unfold Shards.mkD1AlgQuadNodes
    exact fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain hfold0 hfH) hfDel) hfu1) hfu2) hfinv)
      hfd41) hfd42) hfd43) hfG) hfr1) hfr2) hfr3) hfba) hfF
  refine ⟨f20, _, hfull, fun x => ?_⟩
  have hg13_eq : g13 x = -(-2 * X1 x + X2 x + X3 x - 2 * X4 x + X5 x + X6 x) +
      fd41 x * ((X2 x + X6 x - X1 x) * finv1 x + (X3 x + X5 x - X1 x) * finv2 x) := by
    simp only [h_g13, h_g12, h_g11, h_g10, h_g9, h_g8, h_g7, h_g6, h_g5, h_g4, h_g3, h_g2, h_g1, h_g0,
      X1, X2, X3, X4, X5, X6, sumX]; ring
  have hg21_eq : g21 x = (x 0 * (x 1)⁻¹) * (-(X2 x - X3 x + X4 x) + fd42 x * ((X2 x + X6 x - X1 x) * finv1 x)) := by
    simp only [h_g21, h_g20, h_g19, h_g18, h_g17, h_g16, h_g15, h_g14, h_g7, h_g6, h_g5, X1, X2, X3, X4, X6]; ring
  have hg29_eq : g29 x = (x 0 * (x 2)⁻¹) * (-(X3 x - X2 x + X4 x) + fd43 x * ((X3 x + X5 x - X1 x) * finv2 x)) := by
    simp only [h_g29, h_g28, h_g27, h_g26, h_g25, h_g24, h_g23, h_g22, h_g10, h_g9, h_g8, X1, X2, X3, X4, X5]; ring
  simp only [h_f20, h_f19, h_f18, h_f17, h_f16, h_f15, h_f14, h_f13, h_f12, h_f11, h_f10,
    h_f9, h_f8, h_f7, h_f6, h_f5, h_f4, h_f3, h_f2, h_f1, h_f0,
    hg13_eq, hg21_eq, hg29_eq, fe1, fd41, fd42, fd43, finv1, finv2, fu1, fu2, X1, X2, X3, X4, X5, X6]

theorem d1_pos_260 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (h32 : y3 ≤ y2) :
    0 < dirtyDerivSlot 0 (7573 / 10000) y1 y2 y3 (63 / 25) y5 y6 := by
  have hΔ_ge := deltaY_ge_133_260 h1 h2 h3 h5 h6
  have hΔ_le := deltaY_le_513_260 h1 h2 h3 h5 h6
  have hΔ_pos : 0 < deltaY y1 y2 y3 (63 / 25) y5 y6 := by linarith
  have hsD_pos : 0 < Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := Real.sqrt_pos.mpr hΔ_pos
  have hsD_ge : (1153 / 100 : ℝ) ≤ Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
    rw [Real.le_sqrt (by norm_num) hΔ_pos.le]; norm_num; linarith
  have hsD_quad := sqrt_ge_quad_133_513 hΔ_ge hΔ_le
  let qa : OxI.QR := ⟨7573, 9999⟩; let q0 : OxI.QR := ⟨3009, 999⟩
  let q1 : OxI.QR := ⟨2439, 99999⟩; let q2 : OxI.QR := ⟨1389, 99999999⟩; let qs : OxI.QR := ⟨24, 24⟩
  let Fd1 : (Fin 6 → ℝ) → ℝ := fun x =>
    let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
    let x4 := x 3 * x 3; let x5 := x 4 * x 4; let x6 := x 5 * x 5
    let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
    let d41 := deltaX4 x1 x2 x3 x4 x5 x6; let d42 := deltaX4 x2 x3 x1 x5 x6 x4; let d43 := deltaX4 x3 x1 x2 x6 x4 x5
    let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) + d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 - x1) * u135⁻¹)
    let g2 := (x 0 * (x 1)⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
    let g3 := (x 0 * (x 2)⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
    ((rho (x 0) + (qrToQ qa : ℝ)) * g1 + rho (x 1) * g2 + rho (x 2) * g3) +
      ((qrToQ q0 : ℝ) + deltaXY x * ((qrToQ q1 : ℝ) - deltaXY x * (qrToQ q2 : ℝ))) +
      (0 - d41) * (((25 / 13 : ℝ) * const1) * (qrToQ qs : ℝ)) * (x 0 * 2)⁻¹
  have htok : simTreeTagOk (fun _ _ => true) Shards.tree_W5b_2608321088x_d1Pin = true := by decide +kernel
  obtain ⟨F, hF, hFpos⟩ := checkSimTreeFlat56_sound Shards.dags_W5b_2608321088x_d1Pin [Fd1]
    (fun _ _ => true) none Shards.box_W5b_2608321088x_d1Pin rfl
    (fun idx mk F hmk hF => by
      rcases idx with _ | idx
      · simp only [Shards.dags_W5b_2608321088x_d1Pin, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF; intro _ _ _ _ _ _ _ _ _
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkD1AlgQuadNodes qa q0 q1 q2 qs; exact ⟨ff, fs, hf, fun x _ => hff x⟩
      · simp [Shards.dags_W5b_2608321088x_d1Pin] at hmk)
    Shards.tree_W5b_2608321088x_d1Pin [(2, 1)] Shards.box_W5b_2608321088x_d1Pin
    (fun _ h => h) htok Shards.cert_W5b_2608321088x_d1Pin (vec6 y1 y2 y3 (63 / 25) y5 y6)
    (fun i => by fin_cases i <;> simp only [tBox, Shards.box_W5b_2608321088x_d1Pin, vec6, qrToQ_def] <;>
        norm_num <;> first | exact h1 | exact h2 | exact h3 | exact h5 | exact h6)
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h32) trivial
  simp only [List.mem_singleton] at hF; subst hF
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := (63 / 25 : ℝ) * (63 / 25); set x5 := y5 * y5; set x6 := y6 * y6
  set d41 := deltaX4 x1 x2 x3 x4 x5 x6
  have hx1 := sq_mem_252_m h1; have hx2 := sq_mem_252_m h2; have hx3 := sq_mem_252_m h3
  have hx5 := sq_mem_252_m h5; have hx6 := sq_mem_252_m h6
  have hnd41_ub : -d41 ≤ (7 / 20 : ℝ) * (2 * y1 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) := by
    set u2 := x2 - 4; set u3 := x3 - 4; set u5 := x5 - 4; set u6 := x6 - 4
    have hu2 : 0 ≤ u2 ∧ u2 ≤ 1469 / 625 := ⟨by linarith, by linarith⟩
    have hu3 : 0 ≤ u3 ∧ u3 ≤ 1469 / 625 := ⟨by linarith, by linarith⟩
    have hu5 : 0 ≤ u5 ∧ u5 ≤ 1469 / 625 := ⟨by linarith, by linarith⟩
    have hu6 : 0 ≤ u6 ∧ u6 ≤ 1469 / 625 := ⟨by linarith, by linarith⟩
    have hcr : (u2 - u6) * (u3 - u5) ≤ x1 * (u2 + u3 + u5 + u6) := by
      have hsq1 : (u2 - u6) ^ 2 ≤ (1469 / 625 : ℝ) * (u2 + u6) := by nlinarith only [hu2.1, hu2.2, hu6.1, hu6.2]
      have hsq2 : (u3 - u5) ^ 2 ≤ (1469 / 625 : ℝ) * (u3 + u5) := by nlinarith only [hu3.1, hu3.2, hu5.1, hu5.2]
      nlinarith only [hsq1, hsq2, sq_nonneg ((u2 - u6) - (u3 - u5)), hx1.1, hu2.1, hu3.1, hu5.1, hu6.1]
    have hid : -d41 = (u2 - u6) * (u3 - u5) + x1 * (x1 + 2 * (3969 / 625) - 16 - (u2 + u3 + u5 + u6)) := by
      simp only [d41, deltaX4, x4, u2, u3, u5, u6]; ring
    have hx1_y1 : x1 ≤ y1 * (63 / 25) := by
      simp only [x1]; exact mul_le_mul_of_nonneg_left h1.2 (by linarith)
    nlinarith only [hid, hcr, hx1.1, hx1.2, hx1_y1, hu2.1, hu2.2, hu3.1, hu3.2, hu5.1, hu5.2, hu6.1, hu6.2, hsD_ge]
  set t0 := (-d41) * (2 * y1 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6))⁻¹
  have hy1_pos : (0 : ℝ) < y1 := by linarith
  have hden_pos : 0 < 2 * y1 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by positivity
  have hatan := atan_ge_96_sub (t := t0) (by simp only [t0]; rw [← div_eq_mul_inv, div_le_iff₀ hden_pos]; exact hnd41_ub)
  have hdih : dihY y1 y2 y3 (63 / 25) y5 y6 = Real.pi / 2 + Real.arctan t0 := by
    have hsq : Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((63 / 25) * (63 / 25)) (y5 * y5) (y6 * y6)) =
        2 * y1 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
      unfold deltaY; rw [Real.sqrt_mul (by nlinarith only [hx1.1] : (0 : ℝ) ≤ 4 * (y1 * y1)), show (4 : ℝ) * (y1 * y1) = (2 * y1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1_pos hΔ_pos, hsq]
  have hrho : (2699687 / 8000000 : ℝ) ≤ (25 / 13 : ℝ) * const1 := by
    have hm1 : (((35095931 : ℚ) / ((199999999 : ℕ) + 1) : ℚ) : ℝ) ≤ const1 := mem_qConst1.1; push_cast at hm1; linarith
  have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by have hm := Kepler.Nli.Engines.OxCompact.pi_bounds_real.1; push_cast at hm; linarith
  have hc_ge : (528 / 1000 : ℝ) ≤ (Real.pi / 2 - 6 / 1000) * ((25 / 13 : ℝ) * const1) := by nlinarith only [hpi, hrho]
  have hterm1 : (3009 / 1000 : ℝ) + deltaY y1 y2 y3 (63 / 25) y5 y6 *
      ((2439 / 100000 : ℝ) - deltaY y1 y2 y3 (63 / 25) y5 y6 * (1389 / 100000000 : ℝ)) ≤
      (Real.pi / 2 - 6 / 1000) * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
    have hA : (3009 / 1000 : ℝ) + deltaY y1 y2 y3 (63 / 25) y5 y6 *
        ((2439 / 100000 : ℝ) - deltaY y1 y2 y3 (63 / 25) y5 y6 * (1389 / 100000000 : ℝ)) ≤
        (528 / 1000 : ℝ) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
      nlinarith only [hsD_quad, hΔ_ge, hΔ_le, sq_nonneg (deltaY y1 y2 y3 (63 / 25) y5 y6)]
    linarith [mul_le_mul_of_nonneg_right hc_ge hsD_pos.le]
  have hsD_ne : Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) ≠ 0 := ne_of_gt hsD_pos
  have ht0_mul : t0 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) = (0 - d41) * (y1 * 2)⁻¹ := by
    simp only [t0]; field_simp [hsD_ne, ne_of_gt hy1_pos]; ring
  have hdih_lb : (3009 / 1000 : ℝ) + deltaY y1 y2 y3 (63 / 25) y5 y6 *
        ((2439 / 100000 : ℝ) - deltaY y1 y2 y3 (63 / 25) y5 y6 * (1389 / 100000000 : ℝ)) +
        (0 - d41) * (((25 / 13 : ℝ) * const1) * (24 / 25 : ℝ)) * (y1 * 2)⁻¹ ≤
      dihY y1 y2 y3 (63 / 25) y5 y6 * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
    rw [hdih]
    have hA := mul_le_mul_of_nonneg_right (by linarith : (Real.pi / 2 - 6 / 1000) + (24 / 25 : ℝ) * t0 ≤ Real.pi / 2 + Real.arctan t0)
      (mul_nonneg (by linarith [hrho] : 0 ≤ (25 / 13 : ℝ) * const1) hsD_pos.le)
    have hrew : ((Real.pi / 2 - 6 / 1000) + (24 / 25 : ℝ) * t0) * (((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) =
        (Real.pi / 2 - 6 / 1000) * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) +
        (0 - d41) * (((25 / 13 : ℝ) * const1) * (24 / 25 : ℝ)) * (y1 * 2)⁻¹ := by
      rw [add_mul, show (24 / 25 : ℝ) * t0 * (((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) =
        (t0 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) * (((25 / 13 : ℝ) * const1) * (24 / 25 : ℝ)) by ring, ht0_mul]; ring
    linarith
  have hmul : 0 < dirtyDerivSlot 0 (7573 / 10000) y1 y2 y3 (63 / 25) y5 y6 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
    have hdd : dirtyDerivSlot 0 (7573 / 10000) y1 y2 y3 (63 / 25) y5 y6 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) =
        dihY y1 y2 y3 (63 / 25) y5 y6 * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) +
        (let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
         let d42 := deltaX4 x2 x3 x1 x5 x6 x4; let d43 := deltaX4 x3 x1 x2 x6 x4 x5
         let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) + d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 - x1) * u135⁻¹)
         let g2 := (y1 * y2⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
         let g3 := (y1 * y3⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
         (rho y1 + 7573 / 10000) * g1 + rho y2 * g2 + rho y3 * g3) := by
      simp only [dirtyDerivSlot, Fin.val_zero, dirtyDerivCore, x1, x2, x3, x4, x5, x6, d41]
      rw [add_mul, inv_mul_cancel_right₀ hsD_ne]
    rw [hdd]
    simp only [Fd1, vec6, deltaXY, show (qrToQ qa : ℝ) = 7573 / 10000 by norm_num [qa, qrToQ_def],
      show (qrToQ q0 : ℝ) = 3009 / 1000 by norm_num [q0, qrToQ_def],
      show (qrToQ q1 : ℝ) = 2439 / 100000 by norm_num [q1, qrToQ_def],
      show (qrToQ q2 : ℝ) = 1389 / 100000000 by norm_num [q2, qrToQ_def],
      show (qrToQ qs : ℝ) = 24 / 25 by norm_num [qs, qrToQ_def]] at hFpos
    dsimp only [x1, x2, x3, x4, x5, x6, d41, deltaY] at hdih_lb ⊢; linarith [hFpos, hdih_lb]
  exact pos_of_mul_pos_left hmul hsD_pos.le

end Kepler.Nli.Tier1Diet.W64b5b
