/-
  Kepler/LP/DenseCore/SoundAlignB.lean
  Direct-accumulate PNTree8 row alignment theorems B (24 DenseFam families)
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

theorem denseRowStep_align_sol_sum3
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .sol_sum3 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 3) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.sol_sum3) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_sol_list hcv p hp i mult t gp gn t' gp' gn' .sol_sum3 3 false true 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.pos 3141593 314159266 31415926536 3141592653590 314159265358980) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_sol_sum3_neg
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .sol_sum3_neg i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 3) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.sol_sum3_neg) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_sol_list hcv p hp i mult t gp gn t' gp' gn' .sol_sum3_neg 3 true false 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.neg 3141592 314159265 31415926535 3141592653589 314159265358979) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_sol_sum4
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .sol_sum4 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 4) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.sol_sum4) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_sol_list hcv p hp i mult t gp gn t' gp' gn' .sol_sum4 4 false true 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.pos 6283186 628318531 62831853072 6283185307180 628318530717959) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_sol_sum4_neg
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .sol_sum4_neg i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 4) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.sol_sum4_neg) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_sol_list hcv p hp i mult t gp gn t' gp' gn' .sol_sum4_neg 4 true false 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.neg 6283185 628318530 62831853071 6283185307179 628318530717958) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_sol_sum5
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .sol_sum5 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 5) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.sol_sum5) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_sol_list hcv p hp i mult t gp gn t' gp' gn' .sol_sum5 5 false true 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.pos 9424778 942477797 94247779608 9424777960770 942477796076938) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_sol_sum5_neg
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .sol_sum5_neg i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 5) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.sol_sum5_neg) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_sol_list hcv p hp i mult t gp gn t' gp' gn' .sol_sum5_neg 5 true false 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.neg 9424777 942477796 94247779607 9424777960769 942477796076937) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_sol_sum6
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .sol_sum6 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 6) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.sol_sum6) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_sol_list hcv p hp i mult t gp gn t' gp' gn' .sol_sum6 6 false true 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.pos 12566371 1256637062 125663706144 12566370614360 1256637061435918) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_sol_sum6_neg
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .sol_sum6_neg i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 6) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.sol_sum6_neg) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_sol_list hcv p hp i mult t gp gn t' gp' gn' .sol_sum6_neg 6 true false 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.neg 12566370 1256637061 125663706143 12566370614359 1256637061435917) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_tau4
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .tau4 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD4),
      let d4 := dgc.dk4Tree.getD 3 i defaultD4Info
      (d4.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.tau4) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk4 hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.tau4) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.neg 206000 20600000 2060000000 206000000000 20600000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_tau5
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .tau5 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD5),
      let d5 := dgc.dk5Tree.getD 3 i defaultD5Info
      (d5.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.tau5) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk5_tau hcv p hp i mult t gp gn t' gp' gn' (FamX.inl Fam.tau5) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.neg 481900 48190000 4819000000 481900000000 48190000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_tau6
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .tau6 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD6),
      let d6 := dgc.dk6Tree.getD 3 i defaultD6Info
      (d6.isOld) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.tau6) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_dk6_tau hcv p hp i mult t gp gn t' gp' gn' (FamX.tau6) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.neg 712000 71200000 7120000000 712000000000 71200000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_tau_sum3
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .tau_sum3 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 3) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.tau_sum3) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_tau_list hcv p hp i mult t gp gn t' gp' gn' .tau_sum3 3 false true 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.pos 3692879 369287826 36928782521 3692878252023 369287825202233) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_tau_sum3_neg
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .tau_sum3_neg i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 3) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.tau_sum3_neg) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_tau_list hcv p hp i mult t gp gn t' gp' gn' .tau_sum3_neg 3 true false 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.neg 3692878 369287825 36928782520 3692878252022 369287825202232) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_tau_sum4
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .tau_sum4 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 4) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.tau_sum4) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_tau_list hcv p hp i mult t gp gn t' gp' gn' .tau_sum4 4 false true 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.pos 7385757 738575651 73857565041 7385756504045 738575650404465) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_tau_sum4_neg
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .tau_sum4_neg i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 4) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.tau_sum4_neg) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_tau_list hcv p hp i mult t gp gn t' gp' gn' .tau_sum4_neg 4 true false 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.neg 7385756 738575650 73857565040 7385756504044 738575650404464) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_tau_sum5
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .tau_sum5 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 5) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.tau_sum5) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_tau_list hcv p hp i mult t gp gn t' gp' gn' .tau_sum5 5 false true 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.pos 11078635 1107863476 110786347561 11078634756067 1107863475606698) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_tau_sum5_neg
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .tau_sum5_neg i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 5) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.tau_sum5_neg) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_tau_list hcv p hp i mult t gp gn t' gp' gn' .tau_sum5_neg 5 true false 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.neg 11078634 1107863475 110786347560 11078634756066 1107863475606697) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_tau_sum6
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .tau_sum6 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 6) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.tau_sum6) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_tau_list hcv p hp i mult t gp gn t' gp' gn' .tau_sum6 6 false true 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.pos 14771514 1477151301 147715130081 14771513008090 1477151300808930) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_tau_sum6_neg
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM3 dgc dps p .tau_sum6_neg i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nF),
      let fi := dgc.faceInfoTree.getD 2 i defaultFaceInfo
      (Nat.beq fi.flen 6) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.inl Fam.tau_sum6_neg) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM3] at hstep
  exact align_face_tau_list hcv p hp i mult t gp gn t' gp' gn' .tau_sum6_neg 6 true false 1000 10000 100000 1000000 10000000 1000 10000 100000 1000000 10000000 (.neg 14771513 1477151300 147715130080 14771513008089 1477151300808929) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_crossdiag
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .crossdiag i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (d3.isQuad23Diag) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.crossdiag) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.crossdiag) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.oppNextAz, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 400, 4000, 40000, 400000, 4000000⟩, ⟨.oppNextY2, false, 497, 4969, 49688, 496880, 4968800⟩, ⟨.y3, false, 497, 4969, 49688, 496880, 4968800⟩, ⟨.y5, false, 497, 4969, 49688, 496880, 4968800⟩, ⟨.oppNextY6, false, 497, 4969, 49688, 496880, 4968800⟩, ⟨.y4prv, true, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.neg 2249612 224961287 22496128752 2249612875253 224961287525380) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq100
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq100 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq100) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq100) _ [ ⟨.az1, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y2, true, 221, 2213, 22130, 221300, 2213000⟩, ⟨.y3, true, 221, 2213, 22130, 221300, 2213000⟩, ⟨.y5, true, 221, 2213, 22130, 221300, 2213000⟩, ⟨.y6, true, 221, 2213, 22130, 221300, 2213000⟩, ⟨.y4, false, 913, 9130, 91300, 913000, 9130000⟩, ⟨.y1, false, 728, 7280, 72800, 728000, 7280000⟩ ] (.neg 356960 35696000 3569600000 356960000000 35696000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq101
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq101 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq101) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq101) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y2, false, 414, 4140, 41400, 414000, 4140000⟩, ⟨.y3, false, 414, 4140, 41400, 414000, 4140000⟩, ⟨.y5, false, 414, 4140, 41400, 414000, 4140000⟩, ⟨.y6, false, 414, 4140, 41400, 414000, 4140000⟩, ⟨.y4, true, 763, 7630, 76300, 763000, 7630000⟩, ⟨.y1, true, 315, 3150, 31500, 315000, 3150000⟩ ] (.neg 2388240 238824000 23882400000 2388240000000 238824000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq102
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq102 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq102) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq102) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y5, true, 265, 2650, 26500, 265000, 2650000⟩, ⟨.y6, true, 265, 2650, 26500, 265000, 2650000⟩, ⟨.y4, true, 60, 600, 6000, 60000, 600000⟩, ⟨.y1, true, 160, 1600, 16000, 160000, 1600000⟩, ⟨.y2, true, 115, 1150, 11500, 115000, 1150000⟩, ⟨.y3, true, 115, 1150, 11500, 115000, 1150000⟩ ] (.pos 1891200 189120000 18912000000 1891200000000 189120000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq103
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepM2 dgc dps p .ineq103 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq103) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepM2] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq103) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.neg 103000 10300000 1030000000 103000000000 10300000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

end Kepler.Text.LP.DenseCore
