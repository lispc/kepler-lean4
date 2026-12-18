/-
  Kepler/LP/DenseCore/SoundAlignC.lean
  Direct-accumulate PNTree8 row alignment theorems C (24 DenseFam families)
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

theorem denseRowStep_align_ineq104
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq104 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD4),
      let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
      (Nat.beq d4.e5Cls 0 && Nat.beq d4.e6Cls 0 && d4.diagGe3) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq104) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk4 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq104) _ [ ⟨.az, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y2, false, 578, 5780, 57800, 578000, 5780000⟩, ⟨.y3, false, 578, 5780, 57800, 578000, 5780000⟩, ⟨.y5, false, 578, 5780, 57800, 578000, 5780000⟩, ⟨.y6, false, 578, 5780, 57800, 578000, 5780000⟩, ⟨.y1, true, 540, 5400, 54000, 540000, 5400000⟩ ] (.neg 5634000 563400000 56340000000 5634000000000 563400000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq105
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq105 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD),
      let di := dgc.dartInfoTree.getD 3 i defaultDartInfo
      (Nat.beq di.e5Cls 0 && Nat.beq di.e6Cls 0 && di.diagGeS8) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq105) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dart hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq105) _ [ ⟨.az, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y2, false, 458, 4580, 45800, 458000, 4580000⟩, ⟨.y3, false, 458, 4580, 45800, 458000, 4580000⟩, ⟨.y5, false, 458, 4580, 45800, 458000, 4580000⟩, ⟨.y6, false, 458, 4580, 45800, 458000, 4580000⟩, ⟨.y1, true, 342, 3420, 34200, 342000, 3420000⟩ ] (.neg 4890000 489000000 48900000000 4890000000000 489000000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq118
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq118 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD4),
      let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
      (d4.isQuad4) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq118) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk4 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq118) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.neg 467000 46700000 4670000000 467000000000 46700000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq12
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq12 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq12) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq12) _ [ ⟨.az1, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 507, 5064, 50633, 506322, 5063220⟩, ⟨.y3, true, 212, 2120, 21207, 212075, 2120750⟩, ⟨.y2, true, 230, 2306, 23066, 230669, 2306690⟩, ⟨.y4, false, 1286, 12858, 128579, 1285790, 12857900⟩, ⟨.y6, true, 249, 2491, 24919, 249199, 2491990⟩, ⟨.y5, true, 193, 1935, 19354, 193545, 1935450⟩ ] (.neg 851532 85153236 8515323600 851532360000 85153236000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq17
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq17 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq17) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq17) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 638, 6374, 63740, 637397, 6373970⟩, ⟨.y3, true, 120, 1200, 12000, 120003, 1200030⟩, ⟨.y2, false, 101, 1009, 10082, 100814, 1008140⟩, ⟨.y4, false, 303, 3030, 30296, 302956, 3029560⟩, ⟨.y6, true, 547, 5473, 54735, 547359, 5473590⟩, ⟨.y5, false, 158, 1578, 15775, 157745, 1577450⟩ ] (.neg 2268305 226830560 22683056000 2268305600000 226830560000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq20
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq20 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq20) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq20) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 391, 3903, 39029, 390288, 3902880⟩, ⟨.y3, true, 115, 1158, 11589, 115895, 1158950⟩, ⟨.y2, true, 164, 1648, 16480, 164805, 1648050⟩, ⟨.y4, false, 272, 2714, 27133, 271329, 2713290⟩, ⟨.y6, true, 584, 5848, 58481, 584817, 5848170⟩, ⟨.y5, false, 171, 1703, 17022, 170218, 1702180⟩ ] (.neg 983400 98340048 9834004834 983400483470 98340048347000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq21
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq21 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq21) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq21) _ [ ⟨.az3, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 288, 2887, 28879, 288794, 2887940⟩, ⟨.y3, false, 293, 2929, 29283, 292829, 2928290⟩, ⟨.y2, true, 36, 364, 3645, 36457, 364570⟩, ⟨.y4, true, 348, 3487, 34879, 348796, 3487960⟩, ⟨.y6, false, 763, 7627, 76261, 762602, 7626020⟩, ⟨.y5, false, 113, 1127, 11268, 112679, 1126790⟩ ] (.pos 279808 27980792 2798079200 279807920000 27980792000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq3
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq3 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq3) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq3) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 444, 4440, 44395, 443946, 4439460⟩, ⟨.y3, false, 245, 2448, 24472, 244711, 2447110⟩, ⟨.y2, true, 205, 2055, 20559, 205592, 2055920⟩, ⟨.y4, false, 740, 7392, 73913, 739126, 7391260⟩, ⟨.y6, false, 128, 1272, 12720, 127198, 1271980⟩, ⟨.y5, true, 615, 6158, 61582, 615820, 6158200⟩ ] (.neg 2930239 293023956 29302395600 2930239560000 293023956000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq30
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq30 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq30) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq30) _ [ ⟨.rh3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 637, 6362, 63620, 636200, 6362000⟩, ⟨.y3, true, 565, 5650, 56500, 565000, 5650000⟩, ⟨.y2, false, 359, 3590, 35900, 359000, 3590000⟩, ⟨.y4, false, 416, 4160, 41600, 416000, 4160000⟩, ⟨.y6, true, 666, 6660, 66600, 666000, 6660000⟩, ⟨.y5, false, 61, 610, 6100, 61000, 610000⟩ ] (.neg 1778720 177872000 17787200000 1778720000000 177872000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq31
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq31 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq31) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq31) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 637, 6365, 63650, 636500, 6365000⟩, ⟨.y3, true, 198, 1980, 19800, 198000, 1980000⟩, ⟨.y2, false, 352, 3520, 35200, 352000, 3520000⟩, ⟨.y4, false, 416, 4160, 41600, 416000, 4160000⟩, ⟨.y6, true, 660, 6600, 66000, 660000, 6600000⟩, ⟨.y5, false, 71, 710, 7100, 71000, 710000⟩ ] (.neg 2534320 253432000 25343200000 2534320000000 253432000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq35
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq35 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq35) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq35) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 444, 4440, 44395, 443946, 4439460⟩, ⟨.y2, false, 245, 2448, 24472, 244711, 2447110⟩, ⟨.y3, true, 205, 2055, 20559, 205592, 2055920⟩, ⟨.y4, false, 740, 7392, 73913, 739126, 7391260⟩, ⟨.y5, false, 128, 1272, 12720, 127198, 1271980⟩, ⟨.y6, true, 615, 6158, 61582, 615820, 6158200⟩ ] (.neg 2930239 293023956 29302395600 2930239560000 293023956000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq38
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq38 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq38) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq38) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 637, 6362, 63612, 636113, 6361130⟩, ⟨.y2, true, 140, 1407, 14075, 140759, 1407590⟩, ⟨.y3, false, 78, 772, 7718, 77174, 771734⟩, ⟨.y4, false, 1291, 12907, 129068, 1290680, 12906800⟩, ⟨.y5, true, 591, 5913, 59132, 591328, 5913280⟩, ⟨.y6, false, 53, 522, 5218, 52178, 521775⟩ ] (.neg 4667968 466796820 46679682024 4667968202400 466796820240000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq39
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq39 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq39) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq39) _ [ ⟨.az3, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 419, 4191, 41912, 419124, 4191240⟩, ⟨.y2, false, 76, 754, 7540, 75393, 753922⟩, ⟨.y3, false, 253, 2524, 25231, 252307, 2523070⟩, ⟨.y4, true, 500, 5000, 50000, 500000, 5000000⟩, ⟨.y5, false, 247, 2461, 24609, 246082, 2460820⟩, ⟨.y6, false, 789, 7888, 78872, 788717, 7887170⟩ ] (.pos 491384 49138360 4913836000 491383600000 49138360000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq44
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq44 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq44) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq44) _ [ ⟨.az1, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 507, 5064, 50633, 506322, 5063220⟩, ⟨.y2, true, 212, 2120, 21207, 212075, 2120750⟩, ⟨.y3, true, 230, 2306, 23066, 230669, 2306690⟩, ⟨.y4, false, 1286, 12858, 128579, 1285790, 12857900⟩, ⟨.y5, true, 249, 2491, 24919, 249199, 2491990⟩, ⟨.y6, true, 193, 1935, 19354, 193545, 1935450⟩ ] (.neg 851532 85153236 8515323600 851532360000 85153236000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq49
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq49 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq49) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq49) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 638, 6374, 63740, 637397, 6373970⟩, ⟨.y2, true, 120, 1200, 12000, 120003, 1200030⟩, ⟨.y3, false, 101, 1009, 10082, 100814, 1008140⟩, ⟨.y4, false, 303, 3030, 30296, 302956, 3029560⟩, ⟨.y5, true, 547, 5473, 54735, 547359, 5473590⟩, ⟨.y6, false, 158, 1578, 15775, 157745, 1577450⟩ ] (.neg 2268305 226830560 22683056000 2268305600000 226830560000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq52
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq52 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq52) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq52) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 391, 3903, 39029, 390288, 3902880⟩, ⟨.y2, true, 115, 1158, 11589, 115895, 1158950⟩, ⟨.y3, true, 164, 1648, 16480, 164805, 1648050⟩, ⟨.y4, false, 272, 2714, 27133, 271329, 2713290⟩, ⟨.y5, true, 584, 5848, 58481, 584817, 5848170⟩, ⟨.y6, false, 171, 1703, 17022, 170218, 1702180⟩ ] (.neg 983400 98340048 9834004834 983400483470 98340048347000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq53
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq53 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq53) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq53) _ [ ⟨.az2, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 288, 2887, 28879, 288794, 2887940⟩, ⟨.y2, false, 293, 2929, 29283, 292829, 2928290⟩, ⟨.y3, true, 36, 364, 3645, 36457, 364570⟩, ⟨.y4, true, 348, 3487, 34879, 348796, 3487960⟩, ⟨.y5, false, 763, 7627, 76261, 762602, 7626020⟩, ⟨.y6, false, 113, 1127, 11268, 112679, 1126790⟩ ] (.pos 279808 27980792 2798079200 279807920000 27980792000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq6
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq6 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq6) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq6) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 637, 6362, 63612, 636113, 6361130⟩, ⟨.y3, true, 140, 1407, 14075, 140759, 1407590⟩, ⟨.y2, false, 78, 772, 7718, 77174, 771734⟩, ⟨.y4, false, 1291, 12907, 129068, 1290680, 12906800⟩, ⟨.y6, true, 591, 5913, 59132, 591328, 5913280⟩, ⟨.y5, false, 53, 522, 5218, 52178, 521775⟩ ] (.neg 4667968 466796820 46679682024 4667968202400 466796820240000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq7
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq7 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq7) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq7) _ [ ⟨.az2, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 419, 4191, 41912, 419124, 4191240⟩, ⟨.y3, false, 76, 754, 7540, 75393, 753922⟩, ⟨.y2, false, 253, 2524, 25231, 252307, 2523070⟩, ⟨.y4, true, 500, 5000, 50000, 500000, 5000000⟩, ⟨.y6, false, 247, 2461, 24609, 246082, 2460820⟩, ⟨.y5, false, 789, 7888, 78872, 788717, 7887170⟩ ] (.pos 491384 49138360 4913836000 491383600000 49138360000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq73
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq73 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD4),
      let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
      (Nat.beq d4.e5Cls 1 && Nat.beq d4.e6Cls 0 && d4.diagGeS8) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq73) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk4 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq73) _ [ ⟨.az, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 266, 2660, 26600, 266000, 2660000⟩, ⟨.y3, false, 295, 2950, 29500, 295000, 2950000⟩, ⟨.y2, false, 570, 5700, 57000, 570000, 5700000⟩, ⟨.y6, false, 268, 2680, 26800, 268000, 2680000⟩, ⟨.y5, false, 385, 3850, 38500, 385000, 3850000⟩ ] (.neg 4381978 438197820 43819782079 4381978207935 438197820793591) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq74
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq74 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD4),
      let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
      (Nat.beq d4.e5Cls 0 && Nat.beq d4.e6Cls 1 && d4.diagGeS8) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq74) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk4 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq74) _ [ ⟨.az, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 266, 2660, 26600, 266000, 2660000⟩, ⟨.y2, false, 295, 2950, 29500, 295000, 2950000⟩, ⟨.y3, false, 570, 5700, 57000, 570000, 5700000⟩, ⟨.y5, false, 268, 2680, 26800, 268000, 2680000⟩, ⟨.y6, false, 385, 3850, 38500, 385000, 3850000⟩ ] (.neg 4381978 438197820 43819782079 4381978207935 438197820793591) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq75
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq75 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 1 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq75) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq75) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 266, 2660, 26600, 266000, 2660000⟩, ⟨.y3, false, 295, 2950, 29500, 295000, 2950000⟩, ⟨.y2, false, 570, 5700, 57000, 570000, 5700000⟩, ⟨.y4, true, 745, 7450, 74500, 745000, 7450000⟩, ⟨.y6, false, 268, 2680, 26800, 268000, 2680000⟩, ⟨.y5, false, 385, 3850, 38500, 385000, 3850000⟩ ] (.neg 2274800 227480000 22748000000 2274800000000 227480000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq76
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq76 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 1) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq76) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq76) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 266, 2660, 26600, 266000, 2660000⟩, ⟨.y2, false, 295, 2950, 29500, 295000, 2950000⟩, ⟨.y3, false, 570, 5700, 57000, 570000, 5700000⟩, ⟨.y4, true, 745, 7450, 74500, 745000, 7450000⟩, ⟨.y5, false, 268, 2680, 26800, 268000, 2680000⟩, ⟨.y6, false, 385, 3850, 38500, 385000, 3850000⟩ ] (.neg 2274800 227480000 22748000000 2274800000000 227480000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq82
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq82 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 2 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq82) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq82) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 400, 4000, 40000, 400000, 4000000⟩, ⟨.y2, false, 497, 4969, 49688, 496880, 4968800⟩, ⟨.y3, false, 497, 4969, 49688, 496880, 4968800⟩, ⟨.y5, false, 497, 4969, 49688, 496880, 4968800⟩, ⟨.y6, false, 497, 4969, 49688, 496880, 4968800⟩, ⟨.y4, true, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.neg 2249612 224961287 22496128752 2249612875253 224961287525380) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

end Kepler.Text.LP.DenseCore
