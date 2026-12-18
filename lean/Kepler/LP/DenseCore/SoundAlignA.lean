/-
  Kepler/LP/DenseCore/SoundAlignA.lean
  Direct-accumulate PNTree8 row alignment theorems A (24 DenseFam families)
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

theorem denseRowStep_align_RHA
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .RHA i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD),
      mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.RHA) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dart_unguarded hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.RHA) [ ⟨.az, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.rh, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] .zero hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_RHB
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .RHB i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD),
      mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.RHB) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dart_unguarded hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.RHB) [ ⟨.rh, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.az, false, 1176, 11755, 117548, 1175480, 11754797⟩ ] .zero hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_azim_sum
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .azim_sum i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE),
      mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.azim_sum) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_node_azim_list hcv p hp i mult t gp gn t' gp' gn' .azim_sum true 1000 10000 100000 1000000 10000000 (.pos 6283186 628318531 62831853072 6283185307180 628318530717959) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_azim_sum_neg
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .azim_sum_neg i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE),
      mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.azim_sum_neg) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_node_azim_list hcv p hp i mult t gp gn t' gp' gn' .azim_sum_neg false 1000 10000 100000 1000000 10000000 (.neg 6283185 628318530 62831853071 6283185307179 628318530717958) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq106
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq106 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD),
      let di := dgc.dartInfoTree.getD 3 i defaultDartInfo
      (di.isOld && Nat.blt 3 di.flen) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ineq106) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dart hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ineq106) _ [ ⟨.az, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 315, 3150, 31500, 315000, 3150000⟩, ⟨.y2, false, 402, 4020, 40200, 402000, 4020000⟩, ⟨.y3, false, 402, 4020, 40200, 402000, 4020000⟩, ⟨.y5, false, 402, 4020, 40200, 402000, 4020000⟩, ⟨.y6, false, 402, 4020, 40200, 402000, 4020000⟩ ] (.neg 4215000 421500000 42150000000 4215000000000 421500000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq107
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq107 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (d3.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ineq107) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ineq107) _ [ ⟨.rh1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 600, 6000, 60000, 600000, 6000000⟩, ⟨.y4, true, 685, 6850, 68500, 685000, 6850000⟩, ⟨.y2, false, 364, 3639, 36390, 363900, 3639000⟩, ⟨.y3, false, 364, 3639, 36390, 363900, 3639000⟩, ⟨.y5, false, 364, 3639, 36390, 363900, 3639000⟩, ⟨.y6, false, 364, 3639, 36390, 363900, 3639000⟩ ] (.neg 1572000 157200000 15720000000 1572000000000 157200000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq108
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq108 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (d3.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ineq108) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ineq108) _ [ ⟨.az1, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 500, 5000, 50000, 500000, 5000000⟩, ⟨.y4, false, 773, 7730, 77300, 773000, 7730000⟩, ⟨.y2, true, 152, 1520, 15200, 152000, 1520000⟩, ⟨.y3, true, 152, 1520, 15200, 152000, 1520000⟩, ⟨.y5, true, 152, 1520, 15200, 152000, 1520000⟩, ⟨.y6, true, 152, 1520, 15200, 152000, 1520000⟩ ] (.neg 99000 9900000 990000000 99000000000 9900000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq109
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq109 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (d3.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ineq109) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ineq109) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 235, 2350, 23500, 235000, 2350000⟩, ⟨.y4, true, 685, 6850, 68500, 685000, 6850000⟩, ⟨.y2, false, 364, 3639, 36390, 363900, 3639000⟩, ⟨.y3, false, 364, 3639, 36390, 363900, 3639000⟩, ⟨.y5, false, 364, 3639, 36390, 363900, 3639000⟩, ⟨.y6, false, 364, 3639, 36390, 363900, 3639000⟩ ] (.neg 2302000 230200000 23020000000 2302000000000 230200000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq110
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq110 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (d3.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ineq110) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ineq110) _ [ ⟨.sol, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 151, 1510, 15100, 151000, 1510000⟩, ⟨.y2, true, 151, 1510, 15100, 151000, 1510000⟩, ⟨.y3, true, 151, 1510, 15100, 151000, 1510000⟩, ⟨.y4, false, 324, 3232, 32320, 323200, 3232000⟩, ⟨.y5, false, 324, 3232, 32320, 323200, 3232000⟩, ⟨.y6, false, 324, 3232, 32320, 323200, 3232000⟩ ] (.neg 481900 48190000 4819000000 481900000000 48190000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq111
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq111 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (d3.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ineq111) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ineq111) _ [ ⟨.sol, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 380, 3800, 38000, 380000, 3800000⟩, ⟨.y2, false, 380, 3800, 38000, 380000, 3800000⟩, ⟨.y3, false, 380, 3800, 38000, 380000, 3800000⟩, ⟨.y4, true, 196, 1960, 19600, 196000, 1960000⟩, ⟨.y5, true, 196, 1960, 19600, 196000, 1960000⟩, ⟨.y6, true, 196, 1960, 19600, 196000, 1960000⟩ ] (.neg 1655250 165525000 16552500000 1655250000000 165525000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq112
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq112 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (d3.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ineq112) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ineq112) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 180, 1800, 18000, 180000, 1800000⟩, ⟨.y2, true, 180, 1800, 18000, 180000, 1800000⟩, ⟨.y3, true, 180, 1800, 18000, 180000, 1800000⟩, ⟨.y4, true, 125, 1250, 12500, 125000, 1250000⟩, ⟨.y5, true, 125, 1250, 12500, 125000, 1250000⟩, ⟨.y6, true, 125, 1250, 12500, 125000, 1250000⟩ ] (.pos 1831000 183100000 18310000000 1831000000000 183100000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq113
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq113 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (d3.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ineq113) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ineq113) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.az1, true, 507, 5070, 50700, 507000, 5070000⟩ ] (.pos 724000 72400000 7240000000 724000000000 72400000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq114
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq114 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (d3.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ineq114) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ineq114) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.az1, true, 259, 2590, 25900, 259000, 2590000⟩ ] (.pos 320000 32000000 3200000000 320000000000 32000000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq115
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq115 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (d3.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ineq115) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ineq115) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.az1, false, 626, 6260, 62600, 626000, 6260000⟩ ] (.neg 770000 77000000 7700000000 770000000000 77000000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq116
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq116 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (d3.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq116) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq116) _ [ ⟨.az1, true, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.pos 1893000 189300000 18930000000 1893000000000 189300000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq117
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq117 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (d3.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq117) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq117) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.neg 852000 85200000 8520000000 852000000000 85200000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq119
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq119 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD4),
      let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
      (d4.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ineq119) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk4 hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ineq119) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.az, true, 453, 4530, 45300, 453000, 4530000⟩ ] (.pos 777000 77700000 7770000000 777000000000 77700000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq120
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ineq120 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD4),
      let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
      (d4.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ineq120) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk4 hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ineq120) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.az, false, 758, 7573, 75730, 757300, 7573000⟩ ] (.neg 1433000 143300000 14330000000 1433000000000 143300000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ln_def
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ln_def i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE),
      mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ln_def) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_node hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ln_def) [ ⟨.ln, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.yn, true, 1923, 19230, 192307, 1923076, 19230769⟩ ] (.pos 4846154 484615385 48461538462 4846153846154 484615384615385) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ln_def_neg
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .ln_def_neg i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE),
      mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.ln_def_neg) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_node hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.ln_def_neg) [ ⟨.ln, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.yn, false, 1924, 19231, 192308, 1923077, 19230770⟩ ] (.neg 4846153 484615384 48461538461 4846153846153 484615384615384) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_rhazim_sum
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .rhazim_sum i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE),
      mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.rhazim_sum) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_node_rhazim_list hcv p hp i mult t gp gn t' gp' gn' .rhazim_sum false true 6284 62832 628319 6283186 62831854 1000 10000 100000 1000000 10000000 .zero hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_rhazim_sum_neg
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .rhazim_sum_neg i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE),
      mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.rhazim_sum_neg) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_node_rhazim_list hcv p hp i mult t gp gn t' gp' gn' .rhazim_sum_neg true false 6283 62831 628318 6283185 62831853 1000 10000 100000 1000000 10000000 .zero hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_rho_def
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .rho_def i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE),
      mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.rho_def) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_node hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.rho_def) [ ⟨.rho, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.ln, true, 175, 1754, 17547, 175479, 1754796⟩ ] (.pos 1175480 117547966 11754796561 1175479656092 117547965609183) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_rho_def_neg
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .rho_def_neg i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nE),
      mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.rho_def_neg) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_node hcv p hp i mult t gp gn t' gp' gn' (FamX.rho_def_neg) [ ⟨.rho, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.ln, false, 176, 1755, 17548, 175480, 1754797⟩ ] (.neg 1175479 117547965 11754796560 1175479656091 117547965609182) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

end Kepler.Text.LP.DenseCore
