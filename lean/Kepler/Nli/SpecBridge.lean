/-
Kepler.Nli.SpecBridge — Exact Definitional / Propositional Equivalence Bridge
between Zero-Text `Kepler.Nli.Spec` and `Kepler.Text.*` (`SphereKit`, `PackingAuto2`,
`PackingAuto20`, `IneqClosureDefs`, `Packing.PA21.Defs`, `LocalAuto1`).

Isolated in this tiny bridge module so `Kepler.Nli.Spec` itself has ZERO `Kepler.Text.*`
imports and `0` `PackingAuto21` weight.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
import Kepler.Nli.Spec
import Kepler.Text.Packing.PA21.Defs
import Kepler.Text.Local.Scs.MainEstimate

import Kepler.Text.Local.Scs.AppendixConcl


set_option autoImplicit false

namespace Kepler.Nli.SpecBridge

open Kepler.Nli

theorem h0_eq : Spec.h0 = Kepler.Text.h0 := rfl
theorem hplus_eq : Spec.hplus = Kepler.Text.hplus := rfl
theorem sol0_eq : Spec.sol0 = Kepler.Text.sol0 := rfl
theorem tau0_eq : Spec.tau0 = Kepler.Text.tau0 := rfl
theorem mm1_eq : Spec.mm1 = Kepler.Text.mm1 := rfl
theorem mm2_eq : Spec.mm2 = Kepler.Text.mm2 := rfl
theorem lfun_eq : Spec.lfun = Kepler.Text.lfun := rfl
theorem lmfun_eq : Spec.lmfun = Kepler.Text.lmfun := rfl
theorem h0cut_eq : Spec.h0cut = Kepler.Text.h0cut := rfl
theorem marchalQuartic_eq : Spec.marchalQuartic = Kepler.Text.marchalQuartic := rfl
theorem hminus_eq : Spec.hminus = Kepler.Text.hminus := rfl
theorem bump_eq : Spec.bump = Kepler.Text.bump := rfl
theorem betaBumpLb_eq : Spec.betaBumpLb = Kepler.Text.betaBumpLb := rfl
theorem betaBumpForceY_eq : Spec.betaBumpForceY = Kepler.Text.betaBumpForceY := rfl
theorem aSpine5_eq : Spec.aSpine5 = Kepler.Text.aSpine5 := rfl
theorem bSpine5_eq : Spec.bSpine5 = Kepler.Text.bSpine5 := rfl

theorem atn2_eq : Spec.atn2 = Kepler.Text.atn2 := rfl
theorem matan_eq : Spec.matan = Kepler.Text.matan := rfl
theorem deltaX_eq : Spec.deltaX = Kepler.Text.deltaX := rfl
theorem upsX_eq : Spec.upsX = Kepler.Text.upsX := rfl
theorem deltaX4_eq : Spec.deltaX4 = Kepler.Text.deltaX4 := rfl
theorem deltaX5_eq : Spec.deltaX5 = Kepler.Text.deltaX5 := rfl
theorem rhoX_eq : Spec.rhoX = Kepler.Text.rhoX := rfl
theorem yOfX_eq : Spec.yOfX = Kepler.Text.yOfX := rfl
theorem deltaY_eq : Spec.deltaY = Kepler.Text.deltaY := rfl
theorem rotate2_eq : Spec.rotate2 = Kepler.Text.rotate2 := rfl
theorem rotate3_eq : Spec.rotate3 = Kepler.Text.rotate3 := rfl
theorem rotate4_eq : Spec.rotate4 = Kepler.Text.rotate4 := rfl
theorem rotate5_eq : Spec.rotate5 = Kepler.Text.rotate5 := rfl
theorem rotate6_eq : Spec.rotate6 = Kepler.Text.rotate6 := rfl

theorem dihXf_eq : Spec.dihXf = Kepler.Text.dihXf := rfl
theorem dihY_eq : Spec.dihY = Kepler.Text.dihY := rfl
theorem solY_eq : Spec.solY = Kepler.Text.solY := rfl
theorem ly_eq : Spec.ly = Kepler.Text.ly := rfl
theorem const1_eq : Spec.const1 = Kepler.Text.const1 := rfl
theorem rho_eq : Spec.rho = Kepler.Text.rho := rfl
theorem lnazim_eq : Spec.lnazim = Kepler.Text.lnazim := rfl
theorem taum_eq : Spec.taum = Kepler.Text.taum := rfl
theorem eulerAX_eq : Spec.eulerAX = Kepler.Text.eulerAX := rfl
theorem xrr_eq : Spec.xrr = Kepler.Text.xrr := rfl
theorem num1_eq : Spec.num1 = Kepler.Text.num1 := rfl
theorem dnum1_eq : Spec.dnum1 = Kepler.Text.dnum1 := rfl

theorem volXf_eq : Spec.volXf = Kepler.Text.volXf := rfl
theorem volY_eq : Spec.volY = Kepler.Text.volY := rfl
theorem vol4f_eq : Spec.vol4f = Kepler.Text.vol4f := rfl
theorem gamma4fgcy_eq : Spec.gamma4fgcy = Kepler.Text.gamma4fgcy := rfl
theorem vol3r_eq : Spec.vol3r = Kepler.Text.vol3r := rfl
theorem vol3f_eq : Spec.vol3f = Kepler.Text.vol3f := rfl
theorem gamma3f_eq : Spec.gamma3f = Kepler.Text.gamma3f := rfl
theorem gamma2_x_div_azim_v2_eq : Spec.gamma2_x_div_azim_v2 = Kepler.Text.gamma2_x_div_azim_v2 := rfl
theorem etaX_eq : Spec.etaX = Kepler.Text.etaX := rfl
theorem etaY_eq : Spec.etaY = Kepler.Text.etaY := rfl
theorem eta_y_eq : Spec.etaY = Kepler.Text.eta_y := rfl
theorem rad2X_eq : Spec.rad2X = Kepler.Text.rad2X := rfl
theorem norm2hh_eq : Spec.norm2hh = Kepler.Text.norm2hh := rfl

end Kepler.Nli.SpecBridge
