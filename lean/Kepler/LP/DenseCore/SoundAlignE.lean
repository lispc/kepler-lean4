/-
  Kepler/LP/DenseCore/SoundAlignE.lean
  Direct-accumulate PNTree8 row alignment theorems E (24 DenseFam families)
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

theorem denseRowStep_align_ineq18
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq18 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq18) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq18) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 269, 2689, 26884, 268837, 2688370⟩, ⟨.y3, true, 130, 1306, 13060, 130607, 1306070⟩, ⟨.y2, false, 169, 1688, 16873, 168729, 1687290⟩, ⟨.y4, false, 84, 832, 8318, 83177, 831764⟩, ⟨.y6, true, 580, 5801, 58015, 580152, 5801520⟩, ⟨.y5, true, 65, 656, 6566, 65661, 656612⟩ ] (.neg 560744 56074414 5607441480 560744148000 56074414800000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq2
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq2 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq2) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq2) _ [ ⟨.az2, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 392, 3929, 39291, 392915, 3929150⟩, ⟨.y3, true, 142, 1425, 14256, 142563, 1425630⟩, ⟨.y2, false, 259, 2588, 25875, 258747, 2587470⟩, ⟨.y4, true, 417, 4170, 41708, 417088, 4170880⟩, ⟨.y6, false, 61, 607, 6068, 60677, 606764⟩, ⟨.y5, false, 638, 6380, 63797, 637966, 6379660⟩ ] (.pos 1333580 133357910 13335791000 1333579100000 133357910000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq22
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq22 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq22) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq22) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 402, 4016, 40155, 401543, 4015430⟩, ⟨.y3, true, 207, 2075, 20755, 207551, 2075510⟩, ⟨.y2, false, 30, 295, 2943, 29423, 294227⟩, ⟨.y4, false, 495, 4950, 49496, 494954, 4949540⟩, ⟨.y6, true, 605, 6054, 60545, 605453, 6054530⟩, ⟨.y5, false, 157, 1564, 15639, 156385, 1563850⟩ ] (.neg 1856295 185629538 18562953800 1856295380000 185629538000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq23
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq23 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq23) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq23) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 405, 4042, 40414, 404131, 4041310⟩, ⟨.y3, true, 212, 2121, 21211, 212119, 2121190⟩, ⟨.y2, false, 41, 403, 4029, 40283, 402827⟩, ⟨.y4, false, 300, 2991, 29905, 299046, 2990460⟩, ⟨.y6, true, 643, 6432, 64327, 643273, 6432730⟩, ⟨.y5, false, 267, 2662, 26612, 266118, 2661180⟩ ] (.neg 1578020 157802006 15780200600 1578020060000 157802006000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq24
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq24 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq24) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq24) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 291, 2902, 29013, 290130, 2901300⟩, ⟨.y3, true, 215, 2153, 21532, 215328, 2153280⟩, ⟨.y2, false, 72, 716, 7156, 71552, 715511⟩, ⟨.y4, false, 268, 2672, 26716, 267157, 2671570⟩, ⟨.y6, true, 650, 6502, 65026, 650269, 6502690⟩, ⟨.y5, false, 296, 2952, 29520, 295198, 2951980⟩ ] (.neg 1337514 133751425 13375142500 1337514250000 133751425000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq25
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq25 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq25) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq25) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 298, 2979, 29783, 297823, 2978230⟩, ⟨.y3, true, 215, 2153, 21532, 215328, 2153280⟩, ⟨.y2, false, 80, 793, 7925, 79244, 792439⟩, ⟨.y4, false, 423, 4227, 42268, 422674, 4226740⟩, ⟨.y6, true, 647, 6474, 64741, 647416, 6474160⟩, ⟨.y5, false, 208, 2076, 20757, 207561, 2075610⟩ ] (.neg 1551400 155140058 15514005800 1551400580000 155140058000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq26
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq26 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq26) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq26) _ [ ⟨.az3, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 207, 2075, 20758, 207580, 2075800⟩, ⟨.y3, false, 237, 2362, 23616, 236153, 2361530⟩, ⟨.y2, true, 141, 1417, 14172, 141720, 1417200⟩, ⟨.y4, true, 263, 2631, 26310, 263109, 2631090⟩, ⟨.y6, false, 738, 7371, 73701, 737003, 7370030⟩, ⟨.y5, true, 120, 1204, 12047, 120470, 1204700⟩ ] (.pos 743211 74321040 7432104000 743210400000 74321040000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq27
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq27 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq27) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq27) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 373, 3723, 37227, 372262, 3722620⟩, ⟨.y3, true, 214, 2148, 21484, 214849, 2148490⟩, ⟨.y2, false, 164, 1638, 16378, 163775, 1637750⟩, ⟨.y4, false, 294, 2936, 29351, 293508, 2935080⟩, ⟨.y6, true, 656, 6561, 65617, 656172, 6561720⟩, ⟨.y5, false, 268, 2672, 26716, 267157, 2671570⟩ ] (.neg 1703369 170336916 17033691600 1703369160000 170336916000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq28
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq28 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq28) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq28) _ [ ⟨.az3, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 207, 2075, 20758, 207580, 2075800⟩, ⟨.y3, false, 237, 2362, 23616, 236153, 2361530⟩, ⟨.y2, true, 141, 1417, 14172, 141720, 1417200⟩, ⟨.y4, true, 263, 2638, 26383, 263834, 2638340⟩, ⟨.y6, false, 772, 7713, 77121, 771203, 7712030⟩, ⟨.y5, true, 45, 457, 4572, 45729, 457292⟩ ] (.pos 526879 52687880 5268788000 526878800000 52687880000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq29
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq29 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq29) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq29) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 303, 3030, 30292, 302913, 3029130⟩, ⟨.y3, true, 214, 2148, 21484, 214849, 2148490⟩, ⟨.y2, false, 164, 1638, 16378, 163775, 1637750⟩, ⟨.y4, false, 444, 4435, 44345, 443449, 4434490⟩, ⟨.y6, true, 673, 6736, 67364, 673640, 6736400⟩, ⟨.y5, false, 315, 3146, 31454, 314532, 3145320⟩ ] (.neg 1911884 191188434 19118843400 1911884340000 191188434000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq32
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq32 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq32) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq32) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 702, 7020, 70191, 701906, 7019060⟩, ⟨.y2, true, 136, 1365, 13651, 136514, 1365140⟩, ⟨.y3, false, 210, 2093, 20924, 209239, 2092390⟩, ⟨.y4, false, 494, 4934, 49338, 493373, 4933730⟩, ⟨.y5, true, 537, 5373, 53738, 537385, 5373850⟩, ⟨.y6, true, 18, 187, 1876, 18767, 187672⟩ ] (.neg 2817756 281775613 28177561300 2817756130000 281775613000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq33
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq33 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq33) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq33) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 251, 2506, 25051, 250506, 2505060⟩, ⟨.y2, true, 145, 1451, 14511, 145114, 1451140⟩, ⟨.y3, false, 55, 550, 5494, 54938, 549376⟩, ⟨.y4, false, 39, 385, 3845, 38445, 384445⟩, ⟨.y5, true, 527, 5275, 52750, 527500, 5275000⟩, ⟨.y6, true, 118, 1188, 11881, 118819, 1188190⟩ ] (.neg 106467 10646719 1064671950 106467195000 10646719500000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq34
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq34 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq34) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq34) _ [ ⟨.az3, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 392, 3929, 39291, 392915, 3929150⟩, ⟨.y2, true, 142, 1425, 14256, 142563, 1425630⟩, ⟨.y3, false, 259, 2588, 25875, 258747, 2587470⟩, ⟨.y4, true, 417, 4170, 41708, 417088, 4170880⟩, ⟨.y5, false, 61, 607, 6068, 60677, 606764⟩, ⟨.y6, false, 638, 6380, 63797, 637966, 6379660⟩ ] (.pos 1333580 133357910 13335791000 1333579100000 133357910000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq36
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq36 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynGe218 d3.v2 && bitTest dps.ynGe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq36) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq36) _ [ ⟨.az2, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 72, 724, 7245, 72452, 724529⟩, ⟨.y2, false, 487, 4869, 48683, 486824, 4868240⟩, ⟨.y3, true, 317, 3173, 31732, 317329, 3173290⟩, ⟨.y4, false, 5, 48, 480, 4795, 47946⟩, ⟨.y5, false, 752, 7512, 75118, 751179, 7511790⟩, ⟨.y6, true, 350, 3508, 35085, 350857, 3508570⟩ ] (.pos 210084 21008318 2100831800 210083180000 21008318000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq37
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq37 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynGe218 d3.v2 && bitTest dps.ynGe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq37) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq37) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 148, 1486, 14861, 148615, 1486150⟩, ⟨.y2, false, 380, 3791, 37901, 379006, 3790060⟩, ⟨.y3, false, 380, 3795, 37945, 379441, 3794410⟩, ⟨.y4, true, 583, 5836, 58367, 583676, 5836760⟩, ⟨.y5, false, 185, 1848, 18471, 184708, 1847080⟩, ⟨.y6, false, 185, 1848, 18471, 184710, 1847100⟩ ] (.neg 2032142 203214296 20321429600 2032142960000 203214296000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq4
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq4 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynGe218 d3.v2 && bitTest dps.ynGe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq4) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq4) _ [ ⟨.az3, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 72, 724, 7245, 72452, 724529⟩, ⟨.y3, false, 487, 4869, 48683, 486824, 4868240⟩, ⟨.y2, true, 317, 3173, 31732, 317329, 3173290⟩, ⟨.y4, false, 5, 48, 480, 4795, 47946⟩, ⟨.y6, false, 752, 7512, 75118, 751179, 7511790⟩, ⟨.y5, true, 350, 3508, 35085, 350857, 3508570⟩ ] (.pos 210084 21008318 2100831800 210083180000 21008318000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq40
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq40 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq40) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq40) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 223, 2222, 22218, 222178, 2221780⟩, ⟨.y2, true, 132, 1326, 13262, 132628, 1326280⟩, ⟨.y3, false, 220, 2193, 21929, 219284, 2192840⟩, ⟨.y4, true, 5, 56, 563, 5634, 56342⟩, ⟨.y5, true, 590, 5909, 59096, 590960, 5909600⟩, ⟨.y6, false, 78, 772, 7716, 77158, 771574⟩ ] (.neg 704359 70435958 7043595805 704359580500 70435958050000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq41
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq41 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq41) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq41) _ [ ⟨.az1, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 285, 2845, 28446, 284457, 2844570⟩, ⟨.y2, true, 337, 3373, 33735, 337354, 3373540⟩, ⟨.y3, true, 186, 1862, 18628, 186287, 1862870⟩, ⟨.y4, false, 646, 6454, 64539, 645382, 6453820⟩, ⟨.y5, true, 367, 3676, 36767, 367671, 3676710⟩, ⟨.y6, true, 53, 536, 5360, 53605, 536051⟩ ] (.pos 1316218 131621736 13162173600 1316217360000 131621736000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq42
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq42 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq42) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq42) _ [ ⟨.az3, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 436, 4366, 43664, 436647, 4366470⟩, ⟨.y2, true, 32, 322, 3225, 32258, 322580⟩, ⟨.y3, false, 290, 2897, 28963, 289629, 2896290⟩, ⟨.y4, true, 397, 3970, 39705, 397053, 3970530⟩, ⟨.y5, false, 22, 211, 2103, 21029, 210289⟩, ⟨.y6, false, 684, 6834, 68335, 683341, 6833410⟩ ] (.pos 1053007 105300697 10530069700 1053006970000 105300697000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq43
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq43 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq43) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq43) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 257, 2565, 25650, 256494, 2564940⟩, ⟨.y2, true, 121, 1214, 12149, 121497, 1214970⟩, ⟨.y3, false, 257, 2565, 25650, 256494, 2564940⟩, ⟨.y4, false, 12, 117, 1169, 11687, 116869⟩, ⟨.y5, true, 598, 5982, 59823, 598233, 5982330⟩, ⟨.y6, true, 18, 187, 1876, 18767, 187672⟩ ] (.neg 634959 63495970 6349597080 634959708000 63495970800000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq45
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq45 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq45) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq45) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 297, 2968, 29678, 296776, 2967760⟩, ⟨.y2, true, 208, 2089, 20893, 208935, 2089350⟩, ⟨.y3, false, 197, 1964, 19632, 196313, 1963130⟩, ⟨.y4, false, 361, 3606, 36058, 360575, 3605750⟩, ⟨.y5, true, 652, 6528, 65286, 652861, 6528610⟩, ⟨.y6, false, 219, 2181, 21807, 218063, 2180630⟩ ] (.neg 1673635 167363575 16736357500 1673635750000 167363575000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq46
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq46 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && bitTest dps.yeGe225 d3.e5i && Nat.beq d3.e5Cls 0 && bitTest dps.yeGe225 d3.e6i && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq46) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq46) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 146, 1463, 14634, 146345, 1463450⟩, ⟨.y2, false, 161, 1606, 16054, 160538, 1605380⟩, ⟨.y3, false, 152, 1517, 15170, 151698, 1516980⟩, ⟨.y4, true, 613, 6131, 61314, 613140, 6131400⟩, ⟨.y5, false, 237, 2362, 23615, 236149, 2361490⟩, ⟨.y6, false, 243, 2421, 24205, 242043, 2420430⟩ ] (.neg 1295261 129526172 12952617200 1295261720000 129526172000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq47
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq47 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && Nat.beq d3.e4Cls 1 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq47) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq47) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 265, 2641, 26410, 264094, 2640940⟩, ⟨.y2, true, 149, 1493, 14930, 149308, 1493080⟩, ⟨.y3, false, 313, 3127, 31269, 312683, 3126830⟩, ⟨.y4, false, 283, 2828, 28280, 282792, 2827920⟩, ⟨.y5, true, 581, 5815, 58155, 581552, 5815520⟩, ⟨.y6, true, 143, 1436, 14366, 143669, 1436690⟩ ] (.neg 1107975 110797558 11079755800 1107975580000 110797558000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq48
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq48 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq48) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq48) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 159, 1591, 15914, 159149, 1591490⟩, ⟨.y2, false, 199, 1985, 19850, 198496, 1984960⟩, ⟨.y3, false, 200, 1994, 19931, 199306, 1993060⟩, ⟨.y4, true, 590, 5900, 59008, 590083, 5900830⟩, ⟨.y5, false, 89, 889, 8882, 88812, 888111⟩, ⟨.y6, false, 89, 882, 8819, 88185, 881846⟩ ] (.neg 820230 82023052 8202305250 820230525000 82023052500000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

end Kepler.Text.LP.DenseCore
