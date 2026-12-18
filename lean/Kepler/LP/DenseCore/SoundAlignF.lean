/-
  Kepler/LP/DenseCore/SoundAlignF.lean
  Direct-accumulate PNTree8 row alignment theorems F (22 DenseFam families)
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

theorem denseRowStep_align_ineq5
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq5 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynGe218 d3.v2 && bitTest dps.ynGe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq5) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq5) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 148, 1486, 14861, 148615, 1486150⟩, ⟨.y3, false, 380, 3791, 37901, 379006, 3790060⟩, ⟨.y2, false, 380, 3795, 37945, 379441, 3794410⟩, ⟨.y4, true, 583, 5836, 58367, 583676, 5836760⟩, ⟨.y6, false, 185, 1848, 18471, 184708, 1847080⟩, ⟨.y5, false, 185, 1848, 18471, 184710, 1847100⟩ ] (.neg 2032142 203214296 20321429600 2032142960000 203214296000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq50
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq50 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq50) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq50) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 269, 2689, 26884, 268837, 2688370⟩, ⟨.y2, true, 130, 1306, 13060, 130607, 1306070⟩, ⟨.y3, false, 169, 1688, 16873, 168729, 1687290⟩, ⟨.y4, false, 84, 832, 8318, 83177, 831764⟩, ⟨.y5, true, 580, 5801, 58015, 580152, 5801520⟩, ⟨.y6, true, 65, 656, 6566, 65661, 656612⟩ ] (.neg 560744 56074414 5607441480 560744148000 56074414800000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq54
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq54 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq54) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq54) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 402, 4016, 40155, 401543, 4015430⟩, ⟨.y2, true, 207, 2075, 20755, 207551, 2075510⟩, ⟨.y3, false, 30, 295, 2943, 29423, 294227⟩, ⟨.y4, false, 495, 4950, 49496, 494954, 4949540⟩, ⟨.y5, true, 605, 6054, 60545, 605453, 6054530⟩, ⟨.y6, false, 157, 1564, 15639, 156385, 1563850⟩ ] (.neg 1856295 185629538 18562953800 1856295380000 185629538000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq55
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq55 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq55) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq55) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 405, 4042, 40414, 404131, 4041310⟩, ⟨.y2, true, 212, 2121, 21211, 212119, 2121190⟩, ⟨.y3, false, 41, 403, 4029, 40283, 402827⟩, ⟨.y4, false, 300, 2991, 29905, 299046, 2990460⟩, ⟨.y5, true, 643, 6432, 64327, 643273, 6432730⟩, ⟨.y6, false, 267, 2662, 26612, 266118, 2661180⟩ ] (.neg 1578020 157802006 15780200600 1578020060000 157802006000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq56
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq56 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq56) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq56) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 291, 2902, 29013, 290130, 2901300⟩, ⟨.y2, true, 215, 2153, 21532, 215328, 2153280⟩, ⟨.y3, false, 72, 716, 7156, 71552, 715511⟩, ⟨.y4, false, 268, 2672, 26716, 267157, 2671570⟩, ⟨.y5, true, 650, 6502, 65026, 650269, 6502690⟩, ⟨.y6, false, 296, 2952, 29520, 295198, 2951980⟩ ] (.neg 1337514 133751425 13375142500 1337514250000 133751425000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq57
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq57 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq57) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq57) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 298, 2979, 29783, 297823, 2978230⟩, ⟨.y2, true, 215, 2153, 21532, 215328, 2153280⟩, ⟨.y3, false, 80, 793, 7925, 79244, 792439⟩, ⟨.y4, false, 423, 4227, 42268, 422674, 4226740⟩, ⟨.y5, true, 647, 6474, 64741, 647416, 6474160⟩, ⟨.y6, false, 208, 2076, 20757, 207561, 2075610⟩ ] (.neg 1551400 155140058 15514005800 1551400580000 155140058000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq60
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq60 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq60) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq60) _ [ ⟨.az1, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 347, 3468, 34678, 346773, 3467730⟩, ⟨.y2, true, 300, 3007, 30075, 300751, 3007510⟩, ⟨.y3, true, 300, 3007, 30075, 300751, 3007510⟩, ⟨.y4, false, 703, 7026, 70257, 702567, 7025670⟩, ⟨.y5, true, 172, 1727, 17272, 172726, 1727260⟩, ⟨.y6, true, 172, 1727, 17272, 172727, 1727270⟩ ] (.pos 1036750 103674997 10367499700 1036749970000 103674997000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq61
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq61 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeGe225 d3.e4i && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq61) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq61) _ [ ⟨.az1, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 363, 3626, 36252, 362519, 3625190⟩, ⟨.y2, true, 298, 2986, 29869, 298691, 2986910⟩, ⟨.y3, true, 287, 2870, 28706, 287065, 2870650⟩, ⟨.y4, false, 921, 9208, 92079, 920785, 9207850⟩, ⟨.y5, true, 190, 1909, 19091, 190917, 1909170⟩, ⟨.y6, true, 219, 2191, 21913, 219132, 2191320⟩ ] (.pos 606299 60629891 6062989100 606298910000 60629891000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq62
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq62 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq62) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq62) _ [ ⟨.az2, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 207, 2075, 20758, 207580, 2075800⟩, ⟨.y2, false, 237, 2362, 23616, 236153, 2361530⟩, ⟨.y3, true, 141, 1417, 14172, 141720, 1417200⟩, ⟨.y4, true, 263, 2631, 26310, 263109, 2631090⟩, ⟨.y5, false, 738, 7371, 73701, 737003, 7370030⟩, ⟨.y6, true, 120, 1204, 12047, 120470, 1204700⟩ ] (.pos 743211 74321040 7432104000 743210400000 74321040000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq63
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq63 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq63) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq63) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 373, 3723, 37227, 372262, 3722620⟩, ⟨.y2, true, 214, 2148, 21484, 214849, 2148490⟩, ⟨.y3, false, 164, 1638, 16378, 163775, 1637750⟩, ⟨.y4, false, 294, 2936, 29351, 293508, 2935080⟩, ⟨.y5, true, 656, 6561, 65617, 656172, 6561720⟩, ⟨.y6, false, 268, 2672, 26716, 267157, 2671570⟩ ] (.neg 1703369 170336916 17033691600 1703369160000 170336916000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq64
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq64 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq64) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq64) _ [ ⟨.az1, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 440, 4391, 43901, 439002, 4390020⟩, ⟨.y2, true, 229, 2294, 22946, 229466, 2294660⟩, ⟨.y3, true, 229, 2294, 22946, 229466, 2294660⟩, ⟨.y4, false, 772, 7718, 77174, 771733, 7717330⟩, ⟨.y5, true, 208, 2084, 20842, 208429, 2084290⟩, ⟨.y6, true, 208, 2084, 20842, 208429, 2084290⟩ ] (.pos 529080 52907964 5290796400 529079640000 52907964000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq66
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq66 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq66) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq66) _ [ ⟨.az2, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 207, 2075, 20758, 207580, 2075800⟩, ⟨.y2, false, 237, 2362, 23616, 236153, 2361530⟩, ⟨.y3, true, 141, 1417, 14172, 141720, 1417200⟩, ⟨.y4, true, 263, 2638, 26383, 263834, 2638340⟩, ⟨.y5, false, 772, 7713, 77121, 771203, 7712030⟩, ⟨.y6, true, 45, 457, 4572, 45729, 457292⟩ ] (.pos 526879 52687880 5268788000 526878800000 52687880000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq67
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq67 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq67) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq67) _ [ ⟨.az2, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 303, 3030, 30292, 302913, 3029130⟩, ⟨.y2, true, 214, 2148, 21484, 214849, 2148490⟩, ⟨.y3, false, 164, 1638, 16378, 163775, 1637750⟩, ⟨.y4, false, 444, 4435, 44345, 443449, 4434490⟩, ⟨.y5, true, 673, 6736, 67364, 673640, 6736400⟩, ⟨.y6, false, 315, 3146, 31454, 314532, 3145320⟩ ] (.neg 1911884 191188434 19118843400 1911884340000 191188434000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq68
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq68 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq68) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq68) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 185, 1855, 18554, 185545, 1855450⟩, ⟨.y2, true, 193, 1931, 19313, 193139, 1931390⟩, ⟨.y3, true, 193, 1931, 19313, 193139, 1931390⟩, ⟨.y4, true, 170, 1701, 17014, 170148, 1701480⟩, ⟨.y5, true, 131, 1319, 13195, 131950, 1319500⟩, ⟨.y6, true, 131, 1319, 13195, 131950, 1319500⟩ ] (.pos 2010641 201064010 20106401000 2010640100000 201064010000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq69
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq69 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && Nat.beq d3.e4Cls 0 && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq69) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq69) _ [ ⟨.az1, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 357, 3563, 35622, 356217, 3562170⟩, ⟨.y2, true, 229, 2294, 22946, 229466, 2294660⟩, ⟨.y3, true, 229, 2294, 22946, 229466, 2294660⟩, ⟨.y4, false, 950, 9491, 94907, 949067, 9490670⟩, ⟨.y5, true, 172, 1727, 17272, 172726, 1727260⟩, ⟨.y6, true, 172, 1727, 17272, 172726, 1727260⟩ ] (.pos 212071 21207094 2120709400 212070940000 21207094000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq79
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq79 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq79) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq79) _ [ ⟨.tau, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 163, 1631, 16310, 163100, 1631000⟩, ⟨.y2, true, 163, 1631, 16310, 163100, 1631000⟩, ⟨.y3, true, 163, 1631, 16310, 163100, 1631000⟩, ⟨.y4, true, 212, 2127, 21270, 212700, 2127000⟩, ⟨.y5, true, 212, 2127, 21270, 212700, 2127000⟩, ⟨.y6, true, 212, 2127, 21270, 212700, 2127000⟩ ] (.pos 2255600 225560000 22556000000 2255600000000 225560000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq8
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq8 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq8) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq8) _ [ ⟨.az3, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 223, 2222, 22218, 222178, 2221780⟩, ⟨.y3, true, 132, 1326, 13262, 132628, 1326280⟩, ⟨.y2, false, 220, 2193, 21929, 219284, 2192840⟩, ⟨.y4, true, 5, 56, 563, 5634, 56342⟩, ⟨.y6, true, 590, 5909, 59096, 590960, 5909600⟩, ⟨.y5, false, 78, 772, 7716, 77158, 771574⟩ ] (.neg 704359 70435958 7043595805 704359580500 70435958050000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq80
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq80 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq80) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq80) _ [ ⟨.az1, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 261, 2610, 26100, 261000, 2610000⟩, ⟨.y2, true, 203, 2030, 20300, 203000, 2030000⟩, ⟨.y3, true, 203, 2030, 20300, 203000, 2030000⟩, ⟨.y4, false, 772, 7720, 77200, 772000, 7720000⟩, ⟨.y5, true, 191, 1910, 19100, 191000, 1910000⟩, ⟨.y6, true, 191, 1910, 19100, 191000, 1910000⟩ ] (.pos 742000 74200000 7420000000 742000000000 74200000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq81
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq81 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynLe218 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && bitTest dps.yeLe225 d3.e5i && bitTest dps.yeLe225 d3.e6i) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq81) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq81) _ [ ⟨.az1, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, true, 235, 2357, 23570, 235700, 2357000⟩, ⟨.y2, false, 250, 2493, 24930, 249300, 2493000⟩, ⟨.y3, false, 250, 2493, 24930, 249300, 2493000⟩, ⟨.y4, true, 682, 6820, 68200, 682000, 6820000⟩, ⟨.y5, false, 304, 3035, 30350, 303500, 3035000⟩, ⟨.y6, false, 304, 3035, 30350, 303500, 3035000⟩ ] (.neg 1605800 160580000 16058000000 1605800000000 160580000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_ineq9
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .ineq9 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.ynGe218 d3.v1 && bitTest dps.ynLe236 d3.v1 && bitTest dps.ynLe218 d3.v2 && bitTest dps.ynLe218 d3.v3 && bitTest dps.yeLe225 d3.e4i && Nat.beq d3.e5Cls 0 && Nat.beq d3.e6Cls 0) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.ineq9) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.ineq9) _ [ ⟨.az1, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y1, false, 285, 2845, 28446, 284457, 2844570⟩, ⟨.y3, true, 337, 3373, 33735, 337354, 3373540⟩, ⟨.y2, true, 186, 1862, 18628, 186287, 1862870⟩, ⟨.y4, false, 646, 6454, 64539, 645382, 6453820⟩, ⟨.y6, true, 367, 3676, 36767, 367671, 3676710⟩, ⟨.y5, true, 53, 536, 5360, 53605, 536051⟩ ] (.pos 1316218 131621736 13162173600 1316217360000 131621736000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_yy1
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .yy1 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.triBig d3.fi) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.yy1) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.yy1) _ [ ⟨.y4, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y5, false, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y6, false, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.neg 6250000 625000000 62500000000 6250000000000 625000000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

theorem denseRowStep_align_yy2
    {st : LpGeoState} {fs : DenseFaceState} {dgc : DenseGraphCache}
    (hcv : DenseCacheValid st fs dgc) (dps : DenseDynState)
    (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (i mult : Nat) (t : PNTree8) (gp gn : Nat)
    (t' : PNTree8) (gp' gn' : Nat)
    (hstep : denseRowStepMX dgc dps p .yy2 i mult t gp gn = some (t', gp', gn'))
    (hreal : ∀ (_hi : i < dgc.nD3),
      let d3 := dgc.dk3Tree.getD 3 i defaultD3Info
      (bitTest dps.triSmall d3.fi) = true → mSatRX st.ctx.P (modelOfReal st.ctx.gdata (FamX.yy2) i)) :
    PNTree8.StepBound dgc.nVars (denseVal st dgc) t t' p gp gn gp' gn' := by
  dsimp only [denseRowStepMX] at hstep
  exact align_dk3 hcv p hp i mult t gp gn t' gp' gn' (FamX.yy2) _ [ ⟨.y4, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y5, true, 1000, 10000, 100000, 1000000, 10000000⟩, ⟨.y6, true, 1000, 10000, 100000, 1000000, 10000000⟩ ] (.pos 6250000 625000000 62500000000 6250000000000 625000000000000) hstep hreal (forall_p34567 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))

end Kepler.Text.LP.DenseCore
