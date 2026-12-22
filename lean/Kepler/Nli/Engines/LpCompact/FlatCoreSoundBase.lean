/-
Kepler.Nli.Engines.LpCompact.FlatCoreSoundBase — `2^-56` Literal Bounds & `fqiMem` Base.

Retains the lightweight `fqiMem` predicate, `boxValid_le`, and tag-7 LP constant bounds
(`fPi2_mem..fSqrt8_mem`) shared by `LpCompact.FlatCoreSound` and `RestCompact.Flat56SoundBase`.
Legacy `FQI` `ActiveEncl` / `fPB56` / `fVB56` proofs have been retired in favor of direct
pure-`Nat` `SI` soundness (`FlatCoreV2Sound` + `FlatCoreNatLeafSound`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCore
public import Kepler.Nli.Engines.LpCompact.CoreSoundL2Plus

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB qrToQ qrVal_le pi_bounds_real sol0_bounds_real)

set_option autoImplicit false

/-- Real membership in a `2^-56`-scaled `FQI` interval. -/
def fqiMem (I : FQI) (v : ℝ) : Prop :=
  (I.lo : ℝ) / (pS56 : ℝ) ≤ v ∧ v ≤ (I.hi : ℝ) / (pS56 : ℝ)

namespace FlatCoreSoundAux

theorem fPi2_mem : fqiMem fPi2 (Real.pi / 2) := by
  obtain ⟨hm1, hm2⟩ := pi_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [fPi2, pS56]; linarith, by norm_num [fPi2, pS56]; linarith⟩

theorem fPi4_mem : fqiMem fPi4 (Real.pi / 4) := by
  obtain ⟨hm1, hm2⟩ := pi_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [fPi4, pS56]; linarith, by norm_num [fPi4, pS56]; linarith⟩

theorem fPi_mem : fqiMem fPi Real.pi := by
  obtain ⟨hm1, hm2⟩ := pi_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [fPi, pS56]; linarith, by norm_num [fPi, pS56]; linarith⟩

theorem fSol0_mem : fqiMem fSol0 sol0 := by
  obtain ⟨hm1, hm2⟩ := sol0_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [fSol0, pS56]; linarith, by norm_num [fSol0, pS56]; linarith⟩

theorem fConst1_mem : fqiMem fConst1 const1 := by
  have hm1 : (((35095931 : ℚ) / ((199999999 : ℕ) + 1) : ℚ) : ℝ) ≤ const1 := mem_qConst1.1
  have hm2 : const1 ≤ (((175479657 : ℚ) / ((999999999 : ℕ) + 1) : ℚ) : ℝ) := mem_qConst1.2
  push_cast at hm1 hm2
  exact ⟨by norm_num [fConst1, pS56]; linarith, by norm_num [fConst1, pS56]; linarith⟩

theorem fRhoSlope_mem : fqiMem fRhoSlope ((25 / 13 : ℝ) * const1) := by
  have hm1 : (((35095931 : ℚ) / ((199999999 : ℕ) + 1) : ℚ) : ℝ) ≤ const1 := mem_qConst1.1
  have hm2 : const1 ≤ (((175479657 : ℚ) / ((999999999 : ℕ) + 1) : ℚ) : ℝ) := mem_qConst1.2
  push_cast at hm1 hm2
  exact ⟨by norm_num [fRhoSlope, pS56]; linarith, by norm_num [fRhoSlope, pS56]; linarith⟩

theorem fSqrt8_mem : fqiMem fSqrt8 (Real.sqrt 8) := by
  constructor
  · rw [Real.le_sqrt (by norm_num [fSqrt8, pS56]) (by norm_num)]; norm_num [fSqrt8, pS56]
  · rw [Real.sqrt_le_left (by norm_num [fSqrt8, pS56])]; norm_num [fSqrt8, pS56]

theorem boxValid_le {b : CBox6} (hv : boxValidB b.lo b.hi = true) (i : Fin 6) :
    (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ) := by
  exact_mod_cast (qrVal_le _ _).mp (List.all_eq_true.mp hv i (List.mem_finRange i))

end FlatCoreSoundAux

end Kepler.Nli.Engines.LpCompact
