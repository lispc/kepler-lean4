module

public import Kepler.Nli.Banks.Rest.NliBanks3

@[expose] public section

/-!
Kepler.NliBanks4 — W2 lane `nli-unknown-w2`, task W2-1 (remaining `rad2` banks).

Five `ZTGIJCF4` instances.  The `H` telescoping kit and the `deltaX ≥ 100`
concavity bound live in `Kepler.NliBanks3` / `Kepler.NliHminus`.
-/

namespace Kepler.NliBanks4
open Kepler.Text
open Kepler.NliBanks3
open Kepler.NliHminus

private theorem ztg_rad2_close {y1 y2 y3 y4 y5 y6 c3 c4 c5 c6 : ℝ}
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (hx3l : c3 ≤ y3 * y3) (hx3h : y3 * y3 ≤ 8)
    (hx4l : c4 ≤ y4 * y4) (hx4h : y4 * y4 ≤ 8)
    (hx5l : c5 ≤ y5 * y5) (hx5h : y5 * y5 ≤ 8)
    (hx6l : c6 ≤ y6 * y6) (hx6h : y6 * y6 ≤ 8)
    (hc3l : 5.76 ≤ c3) (hc3h : c3 ≤ 8)
    (hc4l : 4 ≤ c4) (hc4h : c4 ≤ 8)
    (hc5l : 4 ≤ c5) (hc5h : c5 ≤ 8)
    (hc6l : 4 ≤ c6) (hc6h : c6 ≤ 8)
    (hcorner : (0:ℝ) < rhoX 6.0650528 4 c3 c4 c5 c6 - 8 * deltaX 6.0650528 4 c3 c4 c5 c6) :
    (2:ℝ) < yOfX rad2X y1 y2 y3 y4 y5 y6 := by
  have hx1l : (6.0650528:ℝ) ≤ y1 * y1 := sq_ge_hminus y1 h1l
  have hx1h : y1 * y1 ≤ 7.02674064 := sq_le_hplus y1 (by linarith [mi_hminus_prop.1, h1l]) h1h
  have hx2l : (4:ℝ) ≤ y2 * y2 := sq_ge_4 y2 h2l
  have hx2h : y2 * y2 ≤ 8 := sq_le_8 y2 (by linarith) (le_sqrt8 y2 h2h)
  have hx3w : (5.76:ℝ) ≤ y3 * y3 := le_trans hc3l hx3l
  have hx4w : (4:ℝ) ≤ y4 * y4 := le_trans hc4l hx4l
  have hx5w : (4:ℝ) ≤ y5 * y5 := le_trans hc5l hx5l
  have hx6w : (4:ℝ) ≤ y6 * y6 := le_trans hc6l hx6l
  have s6 := H_mono_6 c6 (y6*y6) (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) hc6l hx6l hx6h
    hx1l hx1h hx2l hx2h hx3w hx3h hx4w hx4h hx5w hx5h
  have s5 := H_mono_5 c5 (y5*y5) (y1*y1) (y2*y2) (y3*y3) (y4*y4) c6 hc5l hx5l hx5h
    hx1l hx1h hx2l hx2h hx3w hx3h hx4w hx4h hc6l hc6h
  have s4 := H_mono_4 c4 (y4*y4) (y1*y1) (y2*y2) (y3*y3) c5 c6 hc4l hx4l hx4h
    hx1l hx1h hx2l hx2h hx3w hx3h hc5l hc5h hc6l hc6h
  have s3 := H_mono_3 c3 (y3*y3) (y1*y1) (y2*y2) c4 c5 c6 hc3l hx3l hx3h
    hx1l hx1h hx2l hx2h hc4l hc4h hc5l hc5h hc6l hc6h
  have s2 := H_mono_2 4 (y2*y2) (y1*y1) c3 c4 c5 c6 (by norm_num) hx2l hx2h
    hx1l hx1h hc3l hc3h hc4l hc4h hc5l hc5h hc6l hc6h
  have s1 := H_mono_1 6.0650528 (y1*y1) 4 c3 c4 c5 c6 (by norm_num) hx1l hx1h
    (by norm_num) (by norm_num) hc3l hc3h hc4l hc4h hc5l hc5h hc6l hc6h
  have hd100 : (100:ℝ) ≤ deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) :=
    dX_box_ge _ _ _ _ _ _ hx1l hx1h hx2l hx2h hx3w hx3h hx4w hx4h hx5w hx5h hx6w hx6h
  unfold yOfX rad2X
  rw [lt_div_iff₀ (by linarith)]
  linarith

private theorem sq_ge_ztg1 {y : ℝ} (h : bank_ZTGIJCF4lo 1 ≤ y) : (6.0650528:ℝ) ≤ y * y :=
  sq_ge_hminus y (by simpa [bank_ZTGIJCF4lo] using h)

private theorem sq_ge_ztg0 {y : ℝ} (h : bank_ZTGIJCF4lo 0 ≤ y) : (4:ℝ) ≤ y * y :=
  sq_ge_4 y (by simpa [bank_ZTGIJCF4lo] using h)

private theorem sq_le_ztg1 {y : ℝ} (hl : bank_ZTGIJCF4lo 1 ≤ y) (hh : y ≤ bank_ZTGIJCF4hi 1) :
    y * y ≤ 8 := by
  have h1 : 2 * hminus ≤ y := by simpa [bank_ZTGIJCF4lo] using hl
  have h2 : y ≤ Real.sqrt 8 := by simpa [bank_ZTGIJCF4hi] using hh
  exact sq_le_8 y (by linarith [mi_hminus_prop.1]) h2

private theorem sq_le_ztg0 {y : ℝ} (hl : bank_ZTGIJCF4lo 0 ≤ y) (hh : y ≤ bank_ZTGIJCF4hi 0) :
    y * y ≤ 8 := by
  have h1 : 2 ≤ y := by simpa [bank_ZTGIJCF4lo] using hl
  have h2 : y ≤ 2 * hminus := by simpa [bank_ZTGIJCF4hi] using hh
  exact sq_le_8 y (by linarith) (le_sqrt8 y h2)

/-- W2-1: `nliRestZTGIJCF4_1_1_1_1` (rad2 branch; ZTGIJCF4 1 1 1 1). -/
theorem nliRestZTGIJCF4_1_1_1_1 : bank_ZTGIJCF4_1_1_1_1 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  right
  refine ztg_rad2_close h1l h1h h2l h2h (sq_ge_ztg1 h3l) (sq_le_ztg1 h3l h3h)
    (sq_ge_ztg1 h4l) (sq_le_ztg1 h4l h4h) (sq_ge_ztg1 h5l) (sq_le_ztg1 h5l h5h)
    (sq_ge_ztg1 h6l) (sq_le_ztg1 h6l h6h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rhoX, deltaX])

/-- W2-1: `nliRestZTGIJCF4_1_1_1_0` (rad2 branch; ZTGIJCF4 1 1 1 0). -/
theorem nliRestZTGIJCF4_1_1_1_0 : bank_ZTGIJCF4_1_1_1_0 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  right
  refine ztg_rad2_close h1l h1h h2l h2h (sq_ge_ztg1 h3l) (sq_le_ztg1 h3l h3h)
    (sq_ge_ztg1 h4l) (sq_le_ztg1 h4l h4h) (sq_ge_ztg1 h5l) (sq_le_ztg1 h5l h5h)
    (sq_ge_ztg0 h6l) (sq_le_ztg0 h6l h6h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rhoX, deltaX])

/-- W2-1: `nliRestZTGIJCF4_1_1_0_1` (rad2 branch; ZTGIJCF4 1 1 0 1). -/
theorem nliRestZTGIJCF4_1_1_0_1 : bank_ZTGIJCF4_1_1_0_1 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  right
  refine ztg_rad2_close h1l h1h h2l h2h (sq_ge_ztg1 h3l) (sq_le_ztg1 h3l h3h)
    (sq_ge_ztg1 h4l) (sq_le_ztg1 h4l h4h) (sq_ge_ztg0 h5l) (sq_le_ztg0 h5l h5h)
    (sq_ge_ztg1 h6l) (sq_le_ztg1 h6l h6h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rhoX, deltaX])

/-- W2-1: `nliRestZTGIJCF4_1_0_1_1` (rad2 branch; ZTGIJCF4 1 0 1 1). -/
theorem nliRestZTGIJCF4_1_0_1_1 : bank_ZTGIJCF4_1_0_1_1 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  right
  refine ztg_rad2_close h1l h1h h2l h2h (sq_ge_ztg1 h3l) (sq_le_ztg1 h3l h3h)
    (sq_ge_ztg0 h4l) (sq_le_ztg0 h4l h4h) (sq_ge_ztg1 h5l) (sq_le_ztg1 h5l h5h)
    (sq_ge_ztg1 h6l) (sq_le_ztg1 h6l h6h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rhoX, deltaX])

/-- W2-1: `nliRestZTGIJCF4_1_0_1_0` (rad2 branch; ZTGIJCF4 1 0 1 0). -/
theorem nliRestZTGIJCF4_1_0_1_0 : bank_ZTGIJCF4_1_0_1_0 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  right
  refine ztg_rad2_close h1l h1h h2l h2h (sq_ge_ztg1 h3l) (sq_le_ztg1 h3l h3h)
    (sq_ge_ztg0 h4l) (sq_le_ztg0 h4l h4h) (sq_ge_ztg1 h5l) (sq_le_ztg1 h5l h5h)
    (sq_ge_ztg0 h6l) (sq_le_ztg0 h6l h6h)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rhoX, deltaX])

end Kepler.NliBanks4
