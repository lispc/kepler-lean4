/-
Kepler.Nli.Spec — Zero-Text Canonical Real-Valued NLI Specification Surface (Kepler 2.0 Pillar 5).

STRICT ZERO-TEXT MODULE: imports ONLY lightweight Mathlib real/trig/sqrt/log modules
(`0` `Kepler.Text.*` imports, `0` `PackingAuto21`, `0` `LocalAuto1`, `0` `MeasureTheory`).

Provides the single clean canonical home for all pure real-valued Flyspeck nonlinear
inequality primitives (`h0`, `hplus`, `hminus`, `sol0`, `tau0`, `mm1`, `mm2`, `const1`,
`ly`, `rho`, `lfun`, `lmfun`, `h0cut`, `bump`, `betaBumpLb`, `betaBumpForceY`,
`atn2`, `deltaX`, `deltaX4`, `deltaX5`, `deltaY`, `upsX`, `dihXf`, `dihY`, `solY`,
`lnazim`, `taum`, `rhazim`, `volXf`, `volY`, `vol4f`, `gamma4fgcy`, `vol3r`, `vol3f`,
`gamma3f`, `gamma2_x_div_azim_v2`, `rhoX`, `rad2X`, `etaX`, `etaY`, `eulerAX`,
`yOfX`, `xrr`, `num1`, `dnum1`, `matan`, `rotate2..6`, `norm2hh`, `aSpine5`, `bSpine5`).

Every definition is body-identical (`rfl` in `Kepler.Nli.SpecBridge`) to its historical
`Kepler.Text.*` twin (`SphereKit`, `PackingAuto2`, `PackingAuto20`, `IneqClosureDefs`,
`Packing.PA21.Defs`, `LocalAuto1`), enabling new NLI engines and certificate bridges to
avoid any `PackingAuto21` / `Text` import weight.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace Kepler.Nli.Spec

/-! ## 1. Fundamental Flyspeck Real Constants -/

/-- HOL `h0` (pack_defs.hl:147): `1.26`. -/
def h0 : ℝ := 1.26

/-- HOL `hplus` (pack_defs.hl:132): `1.3254`. -/
def hplus : ℝ := 1.3254

/-- HOL `sol0` (pack_defs.hl:128): solid angle of the regular tetrahedron `3*arccos(1/3) - pi`. -/
noncomputable def sol0 : ℝ := 3 * Real.arccos (1 / 3) - Real.pi

/-- HOL `tau0` (pack_defs.hl:129): `4*pi - 20*sol0`. -/
noncomputable def tau0 : ℝ := 4 * Real.pi - 20 * sol0

/-- HOL `mm1` (pack_defs.hl:130): `sol0 * sqrt(8) / tau0`. -/
noncomputable def mm1 : ℝ := sol0 * Real.sqrt 8 / tau0

/-- HOL `mm2` (pack_defs.hl:131): `(6*sol0 - pi) * sqrt(2) / (6*tau0)`. -/
noncomputable def mm2 : ℝ := (6 * sol0 - Real.pi) * Real.sqrt 2 / (6 * tau0)

/-- HOL `lfun` (pack_defs.hl:149): `(h0 - h) / (h0 - 1)`. -/
noncomputable def lfun (h : ℝ) : ℝ := (h0 - h) / (h0 - 1)

/-- HOL `lmfun` (pack_defs.hl:151): `lfun` truncated at `h0`. -/
noncomputable def lmfun (h : ℝ) : ℝ := if h ≤ h0 then (h0 - h) / (h0 - 1) else 0

/-- HOL `h0cut` (Merge_ineq.hl): indicator for `x ≤ 2 * h0`. -/
noncomputable def h0cut (x : ℝ) : ℝ := if x ≤ 2 * h0 then 1 else 0

/-- HOL `marchal_quartic` (sphere.hl:519). -/
noncomputable def marchalQuartic (h : ℝ) : ℝ :=
  (Real.sqrt 2 - h) * (h - hplus) * (9 * h ^ 2 - 17 * h + 3) /
    ((Real.sqrt 2 - 1) * 5 * (hplus - 1))

/-- HOL `hminus` (pack_defs.hl:153): unique root of `marchalQuartic x = lmfun x` in `[1.2, 1.3)`. -/
noncomputable def hminus : ℝ :=
  Classical.epsilon fun x => 1.2 ≤ x ∧ x < 1.3 ∧ marchalQuartic x = lmfun x

/-- HOL `bump` (pack_defs.hl:164). -/
noncomputable def bump (h : ℝ) : ℝ :=
  0.005 * (1 - (h - h0) ^ 2 / (hplus - h0) ^ 2)

/-- HOL `beta_bump_lb` (sphere.hl:625). -/
def betaBumpLb : ℝ := -0.005

/-- HOL `beta_bump_force_y` (nonlin_def.hl). -/
noncomputable def betaBumpForceY (y1 _y2 _y3 y4 _y5 _y6 : ℝ) : ℝ :=
  bump (y1 / 2) - bump (y4 / 2)

/-- HOL `a_spine5` (sphere.hl:633). -/
def aSpine5 : ℝ := 0.0560305

/-- HOL `b_spine5` (sphere.hl:634). -/
def bSpine5 : ℝ := -0.0445813

/-! ## 2. Two-Argument Arctangent, Polynomial Invariants & Permuters (`sphere.hl`) -/

/-- HOL `atn2` (sphere.hl:48-52). -/
noncomputable def atn2 (x y : ℝ) : ℝ :=
  if |y| < x then Real.arctan (y / x)
  else if 0 < y then Real.pi / 2 - Real.arctan (x / y)
  else if y < 0 then -(Real.pi / 2) - Real.arctan (x / y)
  else Real.pi

/-- HOL `matan` (sphere.hl:728-731). -/
noncomputable def matan (x : ℝ) : ℝ :=
  if x = 0 then 1
  else if x > 0 then Real.arctan (Real.sqrt x) / Real.sqrt x
  else Real.log ((1 + Real.sqrt (-x)) / (1 - Real.sqrt (-x))) /
    (2 * Real.sqrt (-x))

/-- HOL `delta_x` (sphere.hl:86-90): Cayley-Menger determinant on squared edge lengths. -/
def deltaX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

/-- HOL `ups_x` (sphere.hl:122-124): Heron/Gram minor on squared triangle edges. -/
def upsX (x1 x2 x6 : ℝ) : ℝ :=
  -(x1 * x1) - x2 * x2 - x6 * x6 + 2 * x1 * x6 + 2 * x1 * x2 + 2 * x2 * x6

/-- HOL `delta_x4` (sphere.hl:110): partial derivative `∂deltaX / ∂x4`. -/
noncomputable def deltaX4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 +
    x1 * (-x1 + x2 + x3 - x4 + x5 + x6)

/-- HOL `delta_x5` (sphere.hl; Nonlin_def.hl:435): partial derivative `∂deltaX / ∂x5`. -/
noncomputable def deltaX5 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x1 * x3 + x1 * x4 - x2 * x5 + x3 * x6 - x4 * x6 +
    x2 * (x1 - x2 + x3 + x4 - x5 + x6)

/-- HOL `rho_x` (sphere.hl:265): circumradius numerator on squared edge lengths. -/
def rhoX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  -x1 * x1 * x4 * x4 - x2 * x2 * x5 * x5 - x3 * x3 * x6 * x6 +
    2 * x1 * x2 * x4 * x5 + 2 * x1 * x3 * x4 * x6 + 2 * x2 * x3 * x5 * x6

/-- HOL `y_of_x` (sphere.hl): evaluate an `x`-space function at squared lengths `y_i * y_i`. -/
def yOfX (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  f (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

/-- HOL `delta_y` (sphere.hl): `deltaX` at squared edge lengths. -/
noncomputable def deltaY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

/-- HOL `rotate2` (sphere.hl:654-655). -/
def rotate2 (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := f x2 x3 x1 x5 x6 x4

/-- HOL `rotate3` (sphere.hl:657-658). -/
def rotate3 (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := f x3 x1 x2 x6 x4 x5

/-- HOL `rotate4` (sphere.hl:660-661). -/
def rotate4 (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := f x4 x2 x6 x1 x5 x3

/-- HOL `rotate5` (sphere.hl:663-664). -/
def rotate5 (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := f x5 x3 x4 x2 x6 x1

/-- HOL `rotate6` (sphere.hl:666-667). -/
def rotate6 (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ := f x6 x1 x5 x3 x4 x2

/-! ## 3. Dihedral Angles, Solid Angles, `taum`, `rho`, `rhazim`, `xrr`, `num1` -/

/-- HOL `dih_x` (sphere.hl:153): dihedral angle from squared lengths. -/
noncomputable def dihXf (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  Real.pi / 2 + atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
    (-(deltaX4 x1 x2 x3 x4 x5 x6))

/-- HOL `dih_y` (sphere.hl:159): dihedral angle from edge lengths. -/
noncomputable def dihY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

/-- HOL `sol_y` (sphere.hl:185): spherical excess `α + β + γ - π`. -/
noncomputable def solY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  dihY y1 y2 y3 y4 y5 y6 + dihY y2 y3 y1 y5 y6 y4 + dihY y3 y1 y2 y6 y4 y5 -
    Real.pi

/-- HOL `ly` (sphere.hl:199): linear interpolation `(2.52 - y) / 0.52`. -/
noncomputable def ly (y : ℝ) : ℝ := 1 + (y - 2) * (0 - 1) / (2.52 - 2)

/-- HOL `const1` (sphere.hl:197): `solY 2 2 2 2 2 2 / pi`. -/
noncomputable def const1 : ℝ := solY 2 2 2 2 2 2 / Real.pi

/-- HOL `rho` (sphere.hl:198): `1 + (y - 2) * (sol0 / pi) / (2 * h0 - 2)`. -/
noncomputable def rho (y : ℝ) : ℝ := 1 + (y - 2) * (sol0 / Real.pi) / (2 * h0 - 2)

/-- HOL `lnazim` (sphere.hl:214): `ly y1 * dihY`. -/
noncomputable def lnazim (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  ly y1 * dihY y1 y2 y3 y4 y5 y6

/-- HOL `taum` (sphere.hl:215): truncated tau function of a simplex. -/
noncomputable def taum (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  solY y1 y2 y3 y4 y5 y6 * (1 + const1) -
    const1 * (lnazim y1 y2 y3 y4 y5 y6 +
      lnazim y2 y3 y1 y5 y6 y4 + lnazim y3 y1 y2 y6 y4 y5)

/-- HOL `rhazim` (sphere.hl:213): `rho y1 * dihY`. -/
noncomputable def rhazim (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  rho y1 * dihY y1 y2 y3 y4 y5 y6

/-- HOL `eulerA_x` (sphere.hl:830-833): Euler solid-angle denominator. -/
noncomputable def eulerAX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  Real.sqrt x1 * Real.sqrt x2 * Real.sqrt x3 +
    Real.sqrt x1 * (x2 + x3 - x4) / 2 +
    Real.sqrt x2 * (x1 + x3 - x5) / 2 +
    Real.sqrt x3 * (x1 + x2 - x6) / 2

/-- HOL `xrr` (appendix.hl): scaled spherical-chord coordinate. -/
noncomputable def xrr (y1 y2 y6 : ℝ) : ℝ :=
  8 * (1 - (y1 * y1 + y2 * y2 - y6 * y6) / (2 * y1 * y2))

/-- HOL `num1` (Terminal.hl): numerator of `∂taum / ∂y4`. -/
noncomputable def num1 (e1 e2 e3 x4 x5 x6 : ℝ) : ℝ :=
  -4 * (x4 ^ 2 * e1 + 8 * (x5 - x6) * (e2 - e3)
    - x4 * (16 * e1 + (x5 - 8) * e2 + (x6 - 8) * e3))

/-- HOL `dnum1` (Terminal.hl): derivative of `num1`. -/
noncomputable def dnum1 (e1 e2 e3 x4 x5 x6 : ℝ) : ℝ :=
  (16 - 2 * x4) * e1 + (x5 - 8) * e2 + (x6 - 8) * e3

/-! ## 4. Volumes, Marchal Cell Energies (`gamma4f`, `gamma3f`, `gamma2f`) & Circumradii -/

/-- HOL `vol_x` (sphere.hl:251): simplex volume from squared lengths. -/
noncomputable def volXf (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) / 12

/-- HOL `vol_y` (sphere.hl:547): simplex volume from edge lengths. -/
noncomputable def volY (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  volXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)

/-- HOL `vol4f` (sphere.hl:568): Marchal fake 4-cell volume. -/
noncomputable def vol4f (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3) -
    (8 * mm2 / Real.pi) *
    (f (y1 / 2) * dihY y1 y2 y3 y4 y5 y6 +
      f (y2 / 2) * dihY y2 y3 y1 y5 y6 y4 +
      f (y3 / 2) * dihY y3 y1 y2 y6 y4 y5 +
      f (y4 / 2) * dihY y4 y3 y5 y1 y6 y2 +
      f (y5 / 2) * dihY y5 y1 y6 y2 y4 y3 +
      f (y6 / 2) * dihY y6 y1 y5 y3 y4 y2)

/-- HOL `gamma4f` / `gamma4fgcy` (sphere.hl:566, 574): 4-cell energy. -/
noncomputable def gamma4fgcy (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) : ℝ :=
  volY y1 y2 y3 y4 y5 y6 - vol4f y1 y2 y3 y4 y5 y6 f

/-- Canonical alias `gamma4f = gamma4fgcy`. -/
noncomputable abbrev gamma4f := gamma4fgcy

/-- HOL `vol3r` (sphere.hl:578): real 3-cell volume. -/
noncomputable def vol3r (y1 y2 y3 r : ℝ) : ℝ := volY r r r y1 y2 y3

/-- HOL `vol3f` (sphere.hl:580): Marchal fake 3-cell volume. -/
noncomputable def vol3f (y1 y2 y3 r : ℝ) (f : ℝ → ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (solY y1 y2 r r r y3 + solY y2 y3 r r r y1 + solY y3 y1 r r r y2) -
    (8 * mm2 / Real.pi) *
    (f (y1 / 2) * dihY y1 y2 r r r y3 +
      f (y2 / 2) * dihY y2 y3 r r r y1 +
      f (y3 / 2) * dihY y3 y1 r r r y2)

/-- HOL `gamma3f` (sphere.hl:582): 3-cell energy. -/
noncomputable def gamma3f (y1 y2 y3 r : ℝ) (f : ℝ → ℝ) : ℝ :=
  vol3r y1 y2 y3 r - vol3f y1 y2 y3 r f

/-- HOL `gamma2_x_div_azim_v2` (TSKAJXY3.hl:2065-2068): 2-cell energy per azimuth. -/
noncomputable def gamma2_x_div_azim_v2 (m x : ℝ) : ℝ :=
  (8 - x) * Real.sqrt x / 24 -
    (2 * (2 * mm1 / Real.pi) * (1 - Real.sqrt x / Real.sqrt 8) -
      (8 * mm2 / Real.pi) * m * lfun (Real.sqrt x / 2))

/-- HOL `eta_x` (sphere.hl:127-129): triangle circumradius from squared edge lengths. -/
noncomputable def etaX (x1 x2 x3 : ℝ) : ℝ :=
  Real.sqrt (x1 * x2 * x3 / upsX x1 x2 x3)

/-- HOL `eta_y` (sphere.hl:131-135): triangle circumradius from edge lengths. -/
noncomputable def etaY (y1 y2 y3 : ℝ) : ℝ :=
  etaX (y1 * y1) (y2 * y2) (y3 * y3)

/-- HOL `rad2_x` (sphere.hl:271-273): squared tetrahedron circumradius from squared edge lengths. -/
noncomputable def rad2X (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  rhoX x1 x2 x3 x4 x5 x6 / (deltaX x1 x2 x3 x4 x5 x6 * 4)

/-- Squared tetrahedron circumradius from edge lengths (`yOfX rad2X`). -/
noncomputable def rad2Y (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  yOfX rad2X y1 y2 y3 y4 y5 y6

/-- HOL `norm2hh` (nonlin_def.hl): squared distance to `(hminus + hplus, 2, 2, 2, 2, 2)`. -/
noncomputable def norm2hh (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (y1 - hminus - hplus) ^ 2 + (y2 - 2) ^ 2 + (y3 - 2) ^ 2 + (y4 - 2) ^ 2 +
    (y5 - 2) ^ 2 + (y6 - 2) ^ 2

end Kepler.Nli.Spec
