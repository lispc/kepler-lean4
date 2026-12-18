/-
  Kepler/LP/DenseCore/SoundAlignD.lean
  Direct-accumulate PNTree8 row alignment theorems D (24 DenseFam families)
  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
module

public import Kepler.LP.DenseCore.SoundAlignCore

@[expose] public section

namespace Kepler.Text.LP.DenseCore

open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.RealEmit (modelOfReal)
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.DenseCore.Core
open Kepler.Text.LP.DenseCore.Sound
open Kepler.Text.LP.DenseCore.AlignCore

theorem denseRowStep_align_ineq83
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq83 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq83) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq83) _ [ ⟨.az1, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 1010, 10100, 101000, 1010000, 10100000⟩, ⟨.y2, true, 284, 2840, 28400, 284000, 2840000⟩, ⟨.y3, true, 284, 2840, 28400, 284000, 2840000⟩, ⟨.y5, true, 284, 2840, 28400, 284000, 2840000⟩, ⟨.y6, true, 284, 2840, 28400, 284000, 2840000⟩, ⟨.y4, false, 1070, 10700, 107000, 1070000, 10700000⟩ ] (.neg 863417 86341702 8634170234 863417023478 86341702347842) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq84
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq84 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq84) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq84) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y2, true, 235, 2356, 23560, 235600, 2356000⟩, ⟨.y3, false, 320, 3200, 32000, 320000, 3200000⟩, ⟨.y1, false, 792, 7920, 79200, 792000, 7920000⟩, ⟨.y5, true, 707, 7070, 70700, 707000, 7070000⟩, ⟨.y6, false, 85, 844, 8440, 84400, 844000⟩, ⟨.y4, false, 821, 8210, 82100, 821000, 8210000⟩ ] (.neg 3784738 378473866 37847386694 3784738669416 378473866941662) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq85
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq85 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq85) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq85) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y5, true, 381, 3810, 38100, 381000, 3810000⟩, ⟨.y6, true, 381, 3810, 38100, 381000, 3810000⟩, ⟨.y4, false, 73, 729, 7288, 72875, 728750⟩, ⟨.y1, true, 141, 1413, 14132, 141320, 1413200⟩, ⟨.y2, true, 70, 706, 7066, 70660, 706600⟩, ⟨.y3, true, 70, 706, 7066, 70660, 706600⟩ ] (.pos 1763159 176315838 17631583733 1763158373285 176315837328413) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq86
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq86 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq86) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq86) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y5, true, 53, 530, 5300, 53000, 530000⟩, ⟨.y6, true, 53, 530, 5300, 53000, 530000⟩, ⟨.y4, false, 73, 729, 7288, 72875, 728750⟩ ] (.neg 122121 12212162 1221216267 122121626715 12212162671587) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq93
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq93 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 1 && Nat.beq d3.e6Cls 1) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq93) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq93) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 30, 295, 2950, 29500, 295000⟩, ⟨.y2, true, 77, 778, 7780, 77800, 778000⟩, ⟨.y3, true, 77, 778, 7780, 77800, 778000⟩, ⟨.y4, true, 370, 3700, 37000, 370000, 3700000⟩, ⟨.y5, true, 270, 2700, 27000, 270000, 2700000⟩, ⟨.y6, true, 270, 2700, 27000, 270000, 2700000⟩ ] (.pos 2083000 208300000 20830000000 2083000000000 208300000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq95
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq95 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 1 && Nat.beq d3.e6Cls 1) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq95) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq95) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 100, 1000, 10000, 100000, 1000000⟩, ⟨.y2, false, 424, 4240, 42400, 424000, 4240000⟩, ⟨.y3, false, 424, 4240, 42400, 424000, 4240000⟩, ⟨.y4, true, 594, 5940, 59400, 594000, 5940000⟩, ⟨.y5, false, 124, 1240, 12400, 124000, 1240000⟩, ⟨.y6, false, 124, 1240, 12400, 124000, 1240000⟩ ] (.neg 2003460 200346000 20034600000 2003460000000 200346000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq96
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq96 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 1 && Nat.beq d3.e6Cls 1) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq96) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq96) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.neg 275900 27590000 2759000000 275900000000 27590000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq97
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq97 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq97) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq97) _ [ ⟨.rh2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 637, 6362, 63620, 636200, 6362000⟩, ⟨.y2, true, 565, 5650, 56500, 565000, 5650000⟩, ⟨.y3, false, 359, 3590, 35900, 359000, 3590000⟩, ⟨.y4, false, 416, 4160, 41600, 416000, 4160000⟩, ⟨.y5, true, 666, 6660, 66600, 666000, 6660000⟩, ⟨.y6, false, 61, 610, 6100, 61000, 610000⟩ ] (.neg 1778720 177872000 17787200000 1778720000000 177872000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq98
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq98 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq98) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq98) _ [ ⟨.rh1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 866, 8660, 86600, 866000, 8660000⟩, ⟨.y2, false, 381, 3805, 38050, 380500, 3805000⟩, ⟨.y3, false, 381, 3805, 38050, 380500, 3805000⟩, ⟨.y4, true, 841, 8410, 84100, 841000, 8410000⟩, ⟨.y5, false, 501, 5010, 50100, 501000, 5010000⟩, ⟨.y6, false, 501, 5010, 50100, 501000, 5010000⟩ ] (.neg 1303680 130368000 13036800000 1303680000000 130368000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq99
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq99 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq99) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq99) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 637, 6365, 63650, 636500, 6365000⟩, ⟨.y2, true, 198, 1980, 19800, 198000, 1980000⟩, ⟨.y3, false, 352, 3520, 35200, 352000, 3520000⟩, ⟨.y4, false, 416, 4160, 41600, 416000, 4160000⟩, ⟨.y5, true, 660, 6600, 66000, 660000, 6600000⟩, ⟨.y6, false, 71, 710, 7100, 71000, 710000⟩ ] (.neg 2534320 253432000 25343200000 2534320000000 253432000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_perimZ
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .perimZ i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD4),
      let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
      (d4.isQuad4) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.perimZ) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk4 hcv p hp i mult t gp gn t' gp' gn' (FamX.perimZ) _ [ ⟨.y5Prev, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y6Prev, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y5Next, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y6Next, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.neg 8472000 847200000 84720000000 8472000000000 847200000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_tau5h
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .tau5h i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD5),
      let d5 := dgc.dk5Tree.getD 3 i defaultD5Info
      (d5.isPent0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.tau5h) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk5_tau hcv p hp i mult t gp gn t' gp' gn' (FamX.tau5h) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.neg 616000 61600000 6160000000 616000000000 61600000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_tauB4h
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .tauB4h i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD4),
      let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
      (d4.isPent1) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.tauB4h) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk4 hcv p hp i mult t gp gn t' gp' gn' (FamX.tauB4h) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.neg 477000 47700000 4770000000 477000000000 47700000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_yapex_sup_flat
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .yapex_sup_flat i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (d3.isQuad23Apex) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.yapex_sup_flat) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.yapex_sup_flat) _ [ ⟨.y5, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y6, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.yapexY5, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.yapexY6, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y4, true, 2750, 27500, 275000, 2750000, 27500000⟩ ] (.neg 211825 21182540 2118254069 211825406947 21182540694797) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_RHBHI
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .RHBHI i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD),
      let di := dgc.dartInfoTree.getD 3 i defaultDartInfo
      (bitTest dps.ynGe218 di.v1) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.RHBHI) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dart hcv p hp i mult t gp gn t' gp' gn' (FamX.RHBHI) _ [ ⟨.az, true, 1060, 10607, 106074, 1060742, 10607429⟩, ⟨.rh, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] .zero hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_RHBLO
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .RHBLO i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD),
      let di := dgc.dartInfoTree.getD 3 i defaultDartInfo
      (bitTest dps.ynLe218 di.v1) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.RHBLO) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dart hcv p hp i mult t gp gn t' gp' gn' (FamX.RHBLO) _ [ ⟨.rh, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.az, false, 1061, 10608, 106075, 1060743, 10607430⟩ ] .zero hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq0
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq0 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq0) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq0) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 702, 7020, 70191, 701906, 7019060⟩, ⟨.y3, true, 136, 1365, 13651, 136514, 1365140⟩, ⟨.y2, false, 210, 2093, 20924, 209239, 2092390⟩, ⟨.y4, false, 494, 4934, 49338, 493373, 4933730⟩, ⟨.y6, true, 537, 5373, 53738, 537385, 5373850⟩, ⟨.y5, true, 18, 187, 1876, 18767, 187672⟩ ] (.neg 2817756 281775613 28177561300 2817756130000 281775613000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq1
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq1 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq1) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq1) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 251, 2506, 25051, 250506, 2505060⟩, ⟨.y3, true, 145, 1451, 14511, 145114, 1451140⟩, ⟨.y2, false, 55, 550, 5494, 54938, 549376⟩, ⟨.y4, false, 39, 385, 3845, 38445, 384445⟩, ⟨.y6, true, 527, 5275, 52750, 527500, 5275000⟩, ⟨.y5, true, 118, 1188, 11881, 118819, 1188190⟩ ] (.neg 106467 10646719 1064671950 106467195000 10646719500000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq10
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq10 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq10) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq10) _ [ ⟨.az2, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 436, 4366, 43664, 436647, 4366470⟩, ⟨.y3, true, 32, 322, 3225, 32258, 322580⟩, ⟨.y2, false, 290, 2897, 28963, 289629, 2896290⟩, ⟨.y4, true, 397, 3970, 39705, 397053, 3970530⟩, ⟨.y6, false, 22, 211, 2103, 21029, 210289⟩, ⟨.y5, false, 684, 6834, 68335, 683341, 6833410⟩ ] (.pos 1053007 105300697 10530069700 1053006970000 105300697000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq11
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq11 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq11) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq11) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 257, 2565, 25650, 256494, 2564940⟩, ⟨.y3, true, 121, 1214, 12149, 121497, 1214970⟩, ⟨.y2, false, 257, 2565, 25650, 256494, 2564940⟩, ⟨.y4, false, 12, 117, 1169, 11687, 116869⟩, ⟨.y6, true, 598, 5982, 59823, 598233, 5982330⟩, ⟨.y5, true, 18, 187, 1876, 18767, 187672⟩ ] (.neg 634959 63495970 6349597080 634959708000 63495970800000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq13
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq13 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq13) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq13) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 297, 2968, 29678, 296776, 2967760⟩, ⟨.y3, true, 208, 2089, 20893, 208935, 2089350⟩, ⟨.y2, false, 197, 1964, 19632, 196313, 1963130⟩, ⟨.y4, false, 361, 3606, 36058, 360575, 3605750⟩, ⟨.y6, true, 652, 6528, 65286, 652861, 6528610⟩, ⟨.y5, false, 219, 2181, 21807, 218063, 2180630⟩ ] (.neg 1673635 167363575 16736357500 1673635750000 167363575000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq14
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq14 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && bitTest dps.yeGe225 d3.e5i && Nat.beq d3.e5Cls 0 && bitTest dps.yeGe225 d3.e6i && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq14) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq14) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 146, 1463, 14634, 146345, 1463450⟩, ⟨.y3, false, 161, 1606, 16054, 160538, 1605380⟩, ⟨.y2, false, 152, 1517, 15170, 151698, 1516980⟩, ⟨.y4, true, 613, 6131, 61314, 613140, 6131400⟩, ⟨.y6, false, 237, 2362, 23615, 236149, 2361490⟩, ⟨.y5, false, 243, 2421, 24205, 242043, 2420430⟩ ] (.neg 1295261 129526172 12952617200 1295261720000 129526172000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq15
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq15 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq15) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq15) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 265, 2641, 26410, 264094, 2640940⟩, ⟨.y3, true, 149, 1493, 14930, 149308, 1493080⟩, ⟨.y2, false, 313, 3127, 31269, 312683, 3126830⟩, ⟨.y4, false, 283, 2828, 28280, 282792, 2827920⟩, ⟨.y6, true, 581, 5815, 58155, 581552, 5815520⟩, ⟨.y5, true, 143, 1436, 14366, 143669, 1436690⟩ ] (.neg 1107975 110797558 11079755800 1107975580000 110797558000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq16
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq16 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq16) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq16) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 159, 1591, 15914, 159149, 1591490⟩, ⟨.y3, false, 199, 1985, 19850, 198496, 1984960⟩, ⟨.y2, false, 200, 1994, 19931, 199306, 1993060⟩, ⟨.y4, true, 590, 5900, 59008, 590083, 5900830⟩, ⟨.y6, false, 89, 889, 8882, 88812, 888111⟩, ⟨.y5, false, 89, 882, 8819, 88185, 881846⟩ ] (.neg 820230 82023052 8202305250 820230525000 82023052500000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

end Kepler.Text.LP.DenseCore
