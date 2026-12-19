-- Consolidated from: Gamma4Deriv5, Gamma4Deriv6, Gamma4Deriv7, Gamma4Deriv8, Gamma4EnvAtoms, Gamma4Env, Gamma4EnvNum
module

public import Kepler.Text.Packing.Gamma4.Gamma4Deriv4

@[expose] public section

/-! ### Section: `Gamma4Deriv5` -/
section
open Filter
open scoped Topology

namespace Kepler.Text

/-! ## The six `solY` slot derivative values -/

noncomputable def g4dDSolY1 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  g4dDDihY1 y1 y2 y3 y4 y5 y6
    + g4dDDihY3 y2 y3 y1 y5 y6 y4
    + g4dDDihY2 y3 y1 y2 y6 y4 y5

noncomputable def g4dDSolY2 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  g4dDDihY2 y1 y2 y3 y4 y5 y6
    + g4dDDihY1 y2 y3 y1 y5 y6 y4
    + g4dDDihY3 y3 y1 y2 y6 y4 y5

noncomputable def g4dDSolY3 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  g4dDDihY3 y1 y2 y3 y4 y5 y6
    + g4dDDihY2 y2 y3 y1 y5 y6 y4
    + g4dDDihY1 y3 y1 y2 y6 y4 y5

noncomputable def g4dDSolY4 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  g4dDDihY4 y1 y2 y3 y4 y5 y6
    + g4dDDihY6 y2 y3 y1 y5 y6 y4
    + g4dDDihY5 y3 y1 y2 y6 y4 y5

noncomputable def g4dDSolY5 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  g4dDDihY5 y1 y2 y3 y4 y5 y6
    + g4dDDihY4 y2 y3 y1 y5 y6 y4
    + g4dDDihY6 y3 y1 y2 y6 y4 y5

noncomputable def g4dDSolY6 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  g4dDDihY6 y1 y2 y3 y4 y5 y6
    + g4dDDihY5 y2 y3 y1 y5 y6 y4
    + g4dDDihY4 y3 y1 y2 y6 y4 y5

theorem solY_hasDerivAt_y1 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => solY t y2 y3 y4 y5 y6) (g4dDSolY1 y1 y2 y3 y4 y5 y6) y1 := by
  have h1 : HasDerivAt (fun t => dihY t y2 y3 y4 y5 y6)
      (g4dDDihY1 y1 y2 y3 y4 y5 y6) y1 :=
    dihY_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 : HasDerivAt (fun t => dihY y2 y3 t y5 y6 y4)
      (g4dDDihY3 y2 y3 y1 y5 y6 y4) y1 :=
    dihY_hasDerivAt_y3 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have h3 : HasDerivAt (fun t => dihY y3 t y2 y6 y4 y5)
      (g4dDDihY2 y3 y1 y2 y6 y4 y5) y1 :=
    dihY_hasDerivAt_y2 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have h := ((h1.add h2).add h3).sub_const Real.pi
  rw [g4dDSolY1]
  convert h using 1; rfl

theorem solY_hasDerivAt_y2 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => solY y1 t y3 y4 y5 y6) (g4dDSolY2 y1 y2 y3 y4 y5 y6) y2 := by
  have h1 : HasDerivAt (fun t => dihY y1 t y3 y4 y5 y6)
      (g4dDDihY2 y1 y2 y3 y4 y5 y6) y2 :=
    dihY_hasDerivAt_y2 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 : HasDerivAt (fun t => dihY t y3 y1 y5 y6 y4)
      (g4dDDihY1 y2 y3 y1 y5 y6 y4) y2 :=
    dihY_hasDerivAt_y1 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have h3 : HasDerivAt (fun t => dihY y3 y1 t y6 y4 y5)
      (g4dDDihY3 y3 y1 y2 y6 y4 y5) y2 :=
    dihY_hasDerivAt_y3 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have h := ((h1.add h2).add h3).sub_const Real.pi
  rw [g4dDSolY2]
  convert h using 1; rfl

theorem solY_hasDerivAt_y3 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => solY y1 y2 t y4 y5 y6) (g4dDSolY3 y1 y2 y3 y4 y5 y6) y3 := by
  have h1 : HasDerivAt (fun t => dihY y1 y2 t y4 y5 y6)
      (g4dDDihY3 y1 y2 y3 y4 y5 y6) y3 :=
    dihY_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 : HasDerivAt (fun t => dihY y2 t y1 y5 y6 y4)
      (g4dDDihY2 y2 y3 y1 y5 y6 y4) y3 :=
    dihY_hasDerivAt_y2 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have h3 : HasDerivAt (fun t => dihY t y1 y2 y6 y4 y5)
      (g4dDDihY1 y3 y1 y2 y6 y4 y5) y3 :=
    dihY_hasDerivAt_y1 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have h := ((h1.add h2).add h3).sub_const Real.pi
  rw [g4dDSolY3]
  convert h using 1; rfl

theorem solY_hasDerivAt_y4 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => solY y1 y2 y3 t y5 y6) (g4dDSolY4 y1 y2 y3 y4 y5 y6) y4 := by
  have h1 : HasDerivAt (fun t => dihY y1 y2 y3 t y5 y6)
      (g4dDDihY4 y1 y2 y3 y4 y5 y6) y4 :=
    dihY_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 : HasDerivAt (fun t => dihY y2 y3 y1 y5 y6 t)
      (g4dDDihY6 y2 y3 y1 y5 y6 y4) y4 :=
    dihY_hasDerivAt_y6 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have h3 : HasDerivAt (fun t => dihY y3 y1 y2 y6 t y5)
      (g4dDDihY5 y3 y1 y2 y6 y4 y5) y4 :=
    dihY_hasDerivAt_y5 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have h := ((h1.add h2).add h3).sub_const Real.pi
  rw [g4dDSolY4]
  convert h using 1; rfl

theorem solY_hasDerivAt_y5 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => solY y1 y2 y3 y4 t y6) (g4dDSolY5 y1 y2 y3 y4 y5 y6) y5 := by
  have h1 : HasDerivAt (fun t => dihY y1 y2 y3 y4 t y6)
      (g4dDDihY5 y1 y2 y3 y4 y5 y6) y5 :=
    dihY_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 : HasDerivAt (fun t => dihY y2 y3 y1 t y6 y4)
      (g4dDDihY4 y2 y3 y1 y5 y6 y4) y5 :=
    dihY_hasDerivAt_y4 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have h3 : HasDerivAt (fun t => dihY y3 y1 y2 y6 y4 t)
      (g4dDDihY6 y3 y1 y2 y6 y4 y5) y5 :=
    dihY_hasDerivAt_y6 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have h := ((h1.add h2).add h3).sub_const Real.pi
  rw [g4dDSolY5]
  convert h using 1; rfl

theorem solY_hasDerivAt_y6 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hy3 : 0 < y3) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    HasDerivAt (fun t => solY y1 y2 y3 y4 y5 t) (g4dDSolY6 y1 y2 y3 y4 y5 y6) y6 := by
  have h1 : HasDerivAt (fun t => dihY y1 y2 y3 y4 y5 t)
      (g4dDDihY6 y1 y2 y3 y4 y5 y6) y6 :=
    dihY_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 hy1 hd
  have h2 : HasDerivAt (fun t => dihY y2 y3 y1 y5 t y4)
      (g4dDDihY5 y2 y3 y1 y5 y6 y4) y6 :=
    dihY_hasDerivAt_y5 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have h3 : HasDerivAt (fun t => dihY y3 y1 y2 t y4 y5)
      (g4dDDihY4 y3 y1 y2 y6 y4 y5) y6 :=
    dihY_hasDerivAt_y4 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have h := ((h1.add h2).add h3).sub_const Real.pi
  rw [g4dDSolY6]
  convert h using 1; rfl

end Kepler.Text
end

/-! ### Section: `Gamma4Deriv6` -/
section
open Filter
open scoped Topology

namespace Kepler.Text

/-! ## `lmfun` derivatives on the two branches -/

/-- `lmfun` on the affine branch `h < h0` (eventually equals `(h0−h)/(h0−1)`). -/
theorem g4d_lmfun_hasDerivAt_of_lt {x : ℝ} (hx : x < h0) :
    HasDerivAt lmfun (-1 / (h0 - 1)) x := by
  have he : lmfun =ᶠ[𝓝 x] fun q : ℝ => (h0 - q) / (h0 - 1) := by
    filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hx)] with q hq
    simp only [Set.mem_Iio] at hq
    simp only [lmfun]
    rw [ite_eq_left (le_of_lt hq)]
  have h : HasDerivAt (fun q : ℝ => (h0 - q) / (h0 - 1)) ((0 - 1) / (h0 - 1)) x :=
    ((hasDerivAt_const (x := x) (c := h0)).sub (hasDerivAt_id x)).div_const (h0 - 1)
  have h' : HasDerivAt (fun q : ℝ => (h0 - q) / (h0 - 1)) (-1 / (h0 - 1)) x :=
    h.congr_deriv (by ring)
  exact h'.congr_of_eventuallyEq he

/-- `lmfun` on the zero branch `h0 < h`. -/
theorem g4d_lmfun_hasDerivAt_of_gt {x : ℝ} (hx : h0 < x) :
    HasDerivAt lmfun 0 x := by
  have he : lmfun =ᶠ[𝓝 x] fun _ : ℝ => 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)] with q hq
    simp only [Set.mem_Ioi] at hq
    simp only [lmfun]
    rw [ite_eq_right (not_le.mpr hq)]
  exact (hasDerivAt_const (x := x) (c := 0)).congr_of_eventuallyEq he

/-- `t ↦ lmfun (t/2)`, chain rule: the point is `x`, the inner value `x/2`. -/
theorem g4d_hasDerivAt_lmfun_div2 {L x : ℝ} (hf : HasDerivAt lmfun L (x / 2)) :
    HasDerivAt (fun t : ℝ => lmfun (t / 2)) (L * (1 / 2)) x := by
  have hdiv : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const 2
  have h := HasDerivAt.comp (𝕜 := ℝ) (x := x) (h := fun t : ℝ => t / 2) (h₂ := lmfun)
    hf hdiv
  convert h using 1; rfl

noncomputable def g4dDVol4f1 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (g4dDSolY1 y1 y2 y3 y4 y5 y6
     + g4dDSolY1 y1 y5 y6 y4 y2 y3
     + g4dDSolY4 y4 y5 y3 y1 y2 y6
     + g4dDSolY4 y4 y2 y6 y1 y5 y3)
  - (8 * mm2 / Real.pi) *
    (lmfun (y1 / 2) * g4dDDihY1 y1 y2 y3 y4 y5 y6
     + lmfun (y2 / 2) * g4dDDihY3 y2 y3 y1 y5 y6 y4
     + lmfun (y3 / 2) * g4dDDihY2 y3 y1 y2 y6 y4 y5
     + lmfun (y4 / 2) * g4dDDihY4 y4 y3 y5 y1 y6 y2
     + lmfun (y5 / 2) * g4dDDihY2 y5 y1 y6 y2 y4 y3
     + lmfun (y6 / 2) * g4dDDihY2 y6 y1 y5 y3 y4 y2
     + (L / 2) * dihY y1 y2 y3 y4 y5 y6)

noncomputable def g4dDVol4f2 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (g4dDSolY2 y1 y2 y3 y4 y5 y6
     + g4dDSolY5 y1 y5 y6 y4 y2 y3
     + g4dDSolY5 y4 y5 y3 y1 y2 y6
     + g4dDSolY2 y4 y2 y6 y1 y5 y3)
  - (8 * mm2 / Real.pi) *
    (lmfun (y1 / 2) * g4dDDihY2 y1 y2 y3 y4 y5 y6
     + lmfun (y2 / 2) * g4dDDihY1 y2 y3 y1 y5 y6 y4
     + lmfun (y3 / 2) * g4dDDihY3 y3 y1 y2 y6 y4 y5
     + lmfun (y4 / 2) * g4dDDihY6 y4 y3 y5 y1 y6 y2
     + lmfun (y5 / 2) * g4dDDihY4 y5 y1 y6 y2 y4 y3
     + lmfun (y6 / 2) * g4dDDihY6 y6 y1 y5 y3 y4 y2
     + (L / 2) * dihY y2 y3 y1 y5 y6 y4)

noncomputable def g4dDVol4f3 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (g4dDSolY3 y1 y2 y3 y4 y5 y6
     + g4dDSolY6 y1 y5 y6 y4 y2 y3
     + g4dDSolY3 y4 y5 y3 y1 y2 y6
     + g4dDSolY6 y4 y2 y6 y1 y5 y3)
  - (8 * mm2 / Real.pi) *
    (lmfun (y1 / 2) * g4dDDihY3 y1 y2 y3 y4 y5 y6
     + lmfun (y2 / 2) * g4dDDihY2 y2 y3 y1 y5 y6 y4
     + lmfun (y3 / 2) * g4dDDihY1 y3 y1 y2 y6 y4 y5
     + lmfun (y4 / 2) * g4dDDihY2 y4 y3 y5 y1 y6 y2
     + lmfun (y5 / 2) * g4dDDihY6 y5 y1 y6 y2 y4 y3
     + lmfun (y6 / 2) * g4dDDihY4 y6 y1 y5 y3 y4 y2
     + (L / 2) * dihY y3 y1 y2 y6 y4 y5)

theorem vol4f_hasDerivAt_y1 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y1 / 2)) :
    HasDerivAt (fun t => vol4f t y2 y3 y4 y5 y6 lmfun) (g4dDVol4f1 y1 y2 y3 y4 y5 y6 L) y1 := by
  have s1 := solY_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd
  have s2 := solY_hasDerivAt_y1 y1 y5 y6 y4 y2 y3 hy1 hy5 hy6 (by rw [g4d_deltaY_p156423]; exact hd)
  have s3 := solY_hasDerivAt_y4 y4 y5 y3 y1 y2 y6 hy4 hy5 hy3 (by rw [g4d_deltaY_p453126]; exact hd)
  have s4 := solY_hasDerivAt_y4 y4 y2 y6 y1 y5 y3 hy4 hy2 hy6 (by rw [g4d_deltaY_p426153]; exact hd)
  have hS := ((s1.add s2).add s3).add s4
  have dt1 := dihY_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 hy1 hd
  have hf2 := g4d_hasDerivAt_lmfun_div2 (x := y1) hf
  have d1 := hf2.mul dt1
  have dt2 := dihY_hasDerivAt_y3 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have d2 := dt2.const_mul (lmfun (y2 / 2))
  have dt3 := dihY_hasDerivAt_y2 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have d3 := dt3.const_mul (lmfun (y3 / 2))
  have dt4 := dihY_hasDerivAt_y4 y4 y3 y5 y1 y6 y2 hy4 (by rw [g4d_deltaY_p435162]; exact hd)
  have d4 := dt4.const_mul (lmfun (y4 / 2))
  have dt5 := dihY_hasDerivAt_y2 y5 y1 y6 y2 y4 y3 hy5 (by rw [g4d_deltaY_p516243]; exact hd)
  have d5 := dt5.const_mul (lmfun (y5 / 2))
  have dt6 := dihY_hasDerivAt_y2 y6 y1 y5 y3 y4 y2 hy6 (by rw [g4d_deltaY_p615342]; exact hd)
  have d6 := dt6.const_mul (lmfun (y6 / 2))
  have hD := (((((d1.add d2).add d3).add d4).add d5).add d6)
  have h := (hS.const_mul (2 * mm1 / Real.pi)).sub (hD.const_mul (8 * mm2 / Real.pi))
  rw [g4dDVol4f1]
  exact h.congr_deriv (by ring)

theorem vol4f_hasDerivAt_y2 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y2 / 2)) :
    HasDerivAt (fun t => vol4f y1 t y3 y4 y5 y6 lmfun) (g4dDVol4f2 y1 y2 y3 y4 y5 y6 L) y2 := by
  have s1 := solY_hasDerivAt_y2 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd
  have s2 := solY_hasDerivAt_y5 y1 y5 y6 y4 y2 y3 hy1 hy5 hy6 (by rw [g4d_deltaY_p156423]; exact hd)
  have s3 := solY_hasDerivAt_y5 y4 y5 y3 y1 y2 y6 hy4 hy5 hy3 (by rw [g4d_deltaY_p453126]; exact hd)
  have s4 := solY_hasDerivAt_y2 y4 y2 y6 y1 y5 y3 hy4 hy2 hy6 (by rw [g4d_deltaY_p426153]; exact hd)
  have hS := ((s1.add s2).add s3).add s4
  have dt1 := dihY_hasDerivAt_y2 y1 y2 y3 y4 y5 y6 hy1 hd
  have d1 := dt1.const_mul (lmfun (y1 / 2))
  have dt2 := dihY_hasDerivAt_y1 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have hf2 := g4d_hasDerivAt_lmfun_div2 (x := y2) hf
  have d2 := hf2.mul dt2
  have dt3 := dihY_hasDerivAt_y3 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have d3 := dt3.const_mul (lmfun (y3 / 2))
  have dt4 := dihY_hasDerivAt_y6 y4 y3 y5 y1 y6 y2 hy4 (by rw [g4d_deltaY_p435162]; exact hd)
  have d4 := dt4.const_mul (lmfun (y4 / 2))
  have dt5 := dihY_hasDerivAt_y4 y5 y1 y6 y2 y4 y3 hy5 (by rw [g4d_deltaY_p516243]; exact hd)
  have d5 := dt5.const_mul (lmfun (y5 / 2))
  have dt6 := dihY_hasDerivAt_y6 y6 y1 y5 y3 y4 y2 hy6 (by rw [g4d_deltaY_p615342]; exact hd)
  have d6 := dt6.const_mul (lmfun (y6 / 2))
  have hD := (((((d1.add d2).add d3).add d4).add d5).add d6)
  have h := (hS.const_mul (2 * mm1 / Real.pi)).sub (hD.const_mul (8 * mm2 / Real.pi))
  rw [g4dDVol4f2]
  exact h.congr_deriv (by ring)

theorem vol4f_hasDerivAt_y3 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y3 / 2)) :
    HasDerivAt (fun t => vol4f y1 y2 t y4 y5 y6 lmfun) (g4dDVol4f3 y1 y2 y3 y4 y5 y6 L) y3 := by
  have s1 := solY_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd
  have s2 := solY_hasDerivAt_y6 y1 y5 y6 y4 y2 y3 hy1 hy5 hy6 (by rw [g4d_deltaY_p156423]; exact hd)
  have s3 := solY_hasDerivAt_y3 y4 y5 y3 y1 y2 y6 hy4 hy5 hy3 (by rw [g4d_deltaY_p453126]; exact hd)
  have s4 := solY_hasDerivAt_y6 y4 y2 y6 y1 y5 y3 hy4 hy2 hy6 (by rw [g4d_deltaY_p426153]; exact hd)
  have hS := ((s1.add s2).add s3).add s4
  have dt1 := dihY_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 hy1 hd
  have d1 := dt1.const_mul (lmfun (y1 / 2))
  have dt2 := dihY_hasDerivAt_y2 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have d2 := dt2.const_mul (lmfun (y2 / 2))
  have dt3 := dihY_hasDerivAt_y1 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have hf2 := g4d_hasDerivAt_lmfun_div2 (x := y3) hf
  have d3 := hf2.mul dt3
  have dt4 := dihY_hasDerivAt_y2 y4 y3 y5 y1 y6 y2 hy4 (by rw [g4d_deltaY_p435162]; exact hd)
  have d4 := dt4.const_mul (lmfun (y4 / 2))
  have dt5 := dihY_hasDerivAt_y6 y5 y1 y6 y2 y4 y3 hy5 (by rw [g4d_deltaY_p516243]; exact hd)
  have d5 := dt5.const_mul (lmfun (y5 / 2))
  have dt6 := dihY_hasDerivAt_y4 y6 y1 y5 y3 y4 y2 hy6 (by rw [g4d_deltaY_p615342]; exact hd)
  have d6 := dt6.const_mul (lmfun (y6 / 2))
  have hD := (((((d1.add d2).add d3).add d4).add d5).add d6)
  have h := (hS.const_mul (2 * mm1 / Real.pi)).sub (hD.const_mul (8 * mm2 / Real.pi))
  rw [g4dDVol4f3]
  exact h.congr_deriv (by ring)

end Kepler.Text
end

/-! ### Section: `Gamma4Deriv7` -/
section
open Filter
open scoped Topology

namespace Kepler.Text

/-! ## The three remaining derivative values -/

noncomputable def g4dDVol4f4 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (g4dDSolY4 y1 y2 y3 y4 y5 y6
     + g4dDSolY4 y1 y5 y6 y4 y2 y3
     + g4dDSolY1 y4 y5 y3 y1 y2 y6
     + g4dDSolY1 y4 y2 y6 y1 y5 y3)
  - (8 * mm2 / Real.pi) *
    (lmfun (y1 / 2) * g4dDDihY4 y1 y2 y3 y4 y5 y6
     + lmfun (y2 / 2) * g4dDDihY6 y2 y3 y1 y5 y6 y4
     + lmfun (y3 / 2) * g4dDDihY5 y3 y1 y2 y6 y4 y5
     + lmfun (y4 / 2) * g4dDDihY1 y4 y3 y5 y1 y6 y2
     + lmfun (y5 / 2) * g4dDDihY5 y5 y1 y6 y2 y4 y3
     + lmfun (y6 / 2) * g4dDDihY5 y6 y1 y5 y3 y4 y2
     + (L / 2) * dihY y4 y3 y5 y1 y6 y2)

noncomputable def g4dDVol4f5 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (g4dDSolY5 y1 y2 y3 y4 y5 y6
     + g4dDSolY2 y1 y5 y6 y4 y2 y3
     + g4dDSolY2 y4 y5 y3 y1 y2 y6
     + g4dDSolY5 y4 y2 y6 y1 y5 y3)
  - (8 * mm2 / Real.pi) *
    (lmfun (y1 / 2) * g4dDDihY5 y1 y2 y3 y4 y5 y6
     + lmfun (y2 / 2) * g4dDDihY4 y2 y3 y1 y5 y6 y4
     + lmfun (y3 / 2) * g4dDDihY6 y3 y1 y2 y6 y4 y5
     + lmfun (y4 / 2) * g4dDDihY3 y4 y3 y5 y1 y6 y2
     + lmfun (y5 / 2) * g4dDDihY1 y5 y1 y6 y2 y4 y3
     + lmfun (y6 / 2) * g4dDDihY3 y6 y1 y5 y3 y4 y2
     + (L / 2) * dihY y5 y1 y6 y2 y4 y3)

noncomputable def g4dDVol4f6 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ) : ℝ :=
  (2 * mm1 / Real.pi) *
    (g4dDSolY6 y1 y2 y3 y4 y5 y6
     + g4dDSolY3 y1 y5 y6 y4 y2 y3
     + g4dDSolY6 y4 y5 y3 y1 y2 y6
     + g4dDSolY3 y4 y2 y6 y1 y5 y3)
  - (8 * mm2 / Real.pi) *
    (lmfun (y1 / 2) * g4dDDihY6 y1 y2 y3 y4 y5 y6
     + lmfun (y2 / 2) * g4dDDihY5 y2 y3 y1 y5 y6 y4
     + lmfun (y3 / 2) * g4dDDihY4 y3 y1 y2 y6 y4 y5
     + lmfun (y4 / 2) * g4dDDihY5 y4 y3 y5 y1 y6 y2
     + lmfun (y5 / 2) * g4dDDihY3 y5 y1 y6 y2 y4 y3
     + lmfun (y6 / 2) * g4dDDihY1 y6 y1 y5 y3 y4 y2
     + (L / 2) * dihY y6 y1 y5 y3 y4 y2)

theorem vol4f_hasDerivAt_y4 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y4 / 2)) :
    HasDerivAt (fun t => vol4f y1 y2 y3 t y5 y6 lmfun) (g4dDVol4f4 y1 y2 y3 y4 y5 y6 L) y4 := by
  have s1 := solY_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd
  have s2 := solY_hasDerivAt_y4 y1 y5 y6 y4 y2 y3 hy1 hy5 hy6 (by rw [g4d_deltaY_p156423]; exact hd)
  have s3 := solY_hasDerivAt_y1 y4 y5 y3 y1 y2 y6 hy4 hy5 hy3 (by rw [g4d_deltaY_p453126]; exact hd)
  have s4 := solY_hasDerivAt_y1 y4 y2 y6 y1 y5 y3 hy4 hy2 hy6 (by rw [g4d_deltaY_p426153]; exact hd)
  have hS := ((s1.add s2).add s3).add s4
  have dt1 := dihY_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 hy1 hd
  have d1 := dt1.const_mul (lmfun (y1 / 2))
  have dt2 := dihY_hasDerivAt_y6 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have d2 := dt2.const_mul (lmfun (y2 / 2))
  have dt3 := dihY_hasDerivAt_y5 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have d3 := dt3.const_mul (lmfun (y3 / 2))
  have dt4 := dihY_hasDerivAt_y1 y4 y3 y5 y1 y6 y2 hy4 (by rw [g4d_deltaY_p435162]; exact hd)
  have hf2 := g4d_hasDerivAt_lmfun_div2 (x := y4) hf
  have d4 := hf2.mul dt4
  have dt5 := dihY_hasDerivAt_y5 y5 y1 y6 y2 y4 y3 hy5 (by rw [g4d_deltaY_p516243]; exact hd)
  have d5 := dt5.const_mul (lmfun (y5 / 2))
  have dt6 := dihY_hasDerivAt_y5 y6 y1 y5 y3 y4 y2 hy6 (by rw [g4d_deltaY_p615342]; exact hd)
  have d6 := dt6.const_mul (lmfun (y6 / 2))
  have hD := (((((d1.add d2).add d3).add d4).add d5).add d6)
  have h := (hS.const_mul (2 * mm1 / Real.pi)).sub (hD.const_mul (8 * mm2 / Real.pi))
  rw [g4dDVol4f4]
  exact h.congr_deriv (by ring)

theorem vol4f_hasDerivAt_y5 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y5 / 2)) :
    HasDerivAt (fun t => vol4f y1 y2 y3 y4 t y6 lmfun) (g4dDVol4f5 y1 y2 y3 y4 y5 y6 L) y5 := by
  have s1 := solY_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd
  have s2 := solY_hasDerivAt_y2 y1 y5 y6 y4 y2 y3 hy1 hy5 hy6 (by rw [g4d_deltaY_p156423]; exact hd)
  have s3 := solY_hasDerivAt_y2 y4 y5 y3 y1 y2 y6 hy4 hy5 hy3 (by rw [g4d_deltaY_p453126]; exact hd)
  have s4 := solY_hasDerivAt_y5 y4 y2 y6 y1 y5 y3 hy4 hy2 hy6 (by rw [g4d_deltaY_p426153]; exact hd)
  have hS := ((s1.add s2).add s3).add s4
  have dt1 := dihY_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 hy1 hd
  have d1 := dt1.const_mul (lmfun (y1 / 2))
  have dt2 := dihY_hasDerivAt_y4 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have d2 := dt2.const_mul (lmfun (y2 / 2))
  have dt3 := dihY_hasDerivAt_y6 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have d3 := dt3.const_mul (lmfun (y3 / 2))
  have dt4 := dihY_hasDerivAt_y3 y4 y3 y5 y1 y6 y2 hy4 (by rw [g4d_deltaY_p435162]; exact hd)
  have d4 := dt4.const_mul (lmfun (y4 / 2))
  have dt5 := dihY_hasDerivAt_y1 y5 y1 y6 y2 y4 y3 hy5 (by rw [g4d_deltaY_p516243]; exact hd)
  have hf2 := g4d_hasDerivAt_lmfun_div2 (x := y5) hf
  have d5 := hf2.mul dt5
  have dt6 := dihY_hasDerivAt_y3 y6 y1 y5 y3 y4 y2 hy6 (by rw [g4d_deltaY_p615342]; exact hd)
  have d6 := dt6.const_mul (lmfun (y6 / 2))
  have hD := (((((d1.add d2).add d3).add d4).add d5).add d6)
  have h := (hS.const_mul (2 * mm1 / Real.pi)).sub (hD.const_mul (8 * mm2 / Real.pi))
  rw [g4dDVol4f5]
  exact h.congr_deriv (by ring)

theorem vol4f_hasDerivAt_y6 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y6 / 2)) :
    HasDerivAt (fun t => vol4f y1 y2 y3 y4 y5 t lmfun) (g4dDVol4f6 y1 y2 y3 y4 y5 y6 L) y6 := by
  have s1 := solY_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hd
  have s2 := solY_hasDerivAt_y3 y1 y5 y6 y4 y2 y3 hy1 hy5 hy6 (by rw [g4d_deltaY_p156423]; exact hd)
  have s3 := solY_hasDerivAt_y6 y4 y5 y3 y1 y2 y6 hy4 hy5 hy3 (by rw [g4d_deltaY_p453126]; exact hd)
  have s4 := solY_hasDerivAt_y3 y4 y2 y6 y1 y5 y3 hy4 hy2 hy6 (by rw [g4d_deltaY_p426153]; exact hd)
  have hS := ((s1.add s2).add s3).add s4
  have dt1 := dihY_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 hy1 hd
  have d1 := dt1.const_mul (lmfun (y1 / 2))
  have dt2 := dihY_hasDerivAt_y5 y2 y3 y1 y5 y6 y4 hy2 (by rw [g4d_deltaY_p231564]; exact hd)
  have d2 := dt2.const_mul (lmfun (y2 / 2))
  have dt3 := dihY_hasDerivAt_y4 y3 y1 y2 y6 y4 y5 hy3 (by rw [g4d_deltaY_p312645]; exact hd)
  have d3 := dt3.const_mul (lmfun (y3 / 2))
  have dt4 := dihY_hasDerivAt_y5 y4 y3 y5 y1 y6 y2 hy4 (by rw [g4d_deltaY_p435162]; exact hd)
  have d4 := dt4.const_mul (lmfun (y4 / 2))
  have dt5 := dihY_hasDerivAt_y3 y5 y1 y6 y2 y4 y3 hy5 (by rw [g4d_deltaY_p516243]; exact hd)
  have d5 := dt5.const_mul (lmfun (y5 / 2))
  have dt6 := dihY_hasDerivAt_y1 y6 y1 y5 y3 y4 y2 hy6 (by rw [g4d_deltaY_p615342]; exact hd)
  have hf2 := g4d_hasDerivAt_lmfun_div2 (x := y6) hf
  have d6 := hf2.mul dt6
  have hD := (((((d1.add d2).add d3).add d4).add d5).add d6)
  have h := (hS.const_mul (2 * mm1 / Real.pi)).sub (hD.const_mul (8 * mm2 / Real.pi))
  rw [g4dDVol4f6]
  exact h.congr_deriv (by ring)

end Kepler.Text
end

/-! ### Section: `Gamma4Deriv8` -/
section
open Filter
open scoped Topology

namespace Kepler.Text

/-! ## The six `volY` derivative values

`∂volY/∂yᵢ = yᵢ·Δᵢ / (12·√Δ)` (definitionally the values of
`volY_hasDerivAt_y1..y6`). -/

noncomputable def g4dDVolY1 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y1 * g4dDX1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))

noncomputable def g4dDVolY2 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y2 * g4dDX2 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))

noncomputable def g4dDVolY3 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y3 * g4dDX3 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))

noncomputable def g4dDVolY4 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y4 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))

noncomputable def g4dDVolY5 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y5 * deltaX5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))

noncomputable def g4dDVolY6 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  y6 * g4dDX6 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    / (12 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))

/-! ## The six `gamma4fgcy` y-partials -/

theorem gamma4fgcy_hasDerivAt_y1 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y1 / 2)) :
    HasDerivAt (fun t => gamma4fgcy t y2 y3 y4 y5 y6 lmfun)
      (g4dDVolY1 y1 y2 y3 y4 y5 y6 - g4dDVol4f1 y1 y2 y3 y4 y5 y6 L) y1 := by
  have hv := volY_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 hd
  have hw := vol4f_hasDerivAt_y1 y1 y2 y3 y4 y5 y6 L hy1 hy2 hy3 hy4 hy5 hy6 hd hf
  have h := hv.sub hw
  convert h using 1 <;> rfl

theorem gamma4fgcy_hasDerivAt_y2 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y2 / 2)) :
    HasDerivAt (fun t => gamma4fgcy y1 t y3 y4 y5 y6 lmfun)
      (g4dDVolY2 y1 y2 y3 y4 y5 y6 - g4dDVol4f2 y1 y2 y3 y4 y5 y6 L) y2 := by
  have hv := volY_hasDerivAt_y2 y1 y2 y3 y4 y5 y6 hd
  have hw := vol4f_hasDerivAt_y2 y1 y2 y3 y4 y5 y6 L hy1 hy2 hy3 hy4 hy5 hy6 hd hf
  have h := hv.sub hw
  convert h using 1 <;> rfl

theorem gamma4fgcy_hasDerivAt_y3 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y3 / 2)) :
    HasDerivAt (fun t => gamma4fgcy y1 y2 t y4 y5 y6 lmfun)
      (g4dDVolY3 y1 y2 y3 y4 y5 y6 - g4dDVol4f3 y1 y2 y3 y4 y5 y6 L) y3 := by
  have hv := volY_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 hd
  have hw := vol4f_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 L hy1 hy2 hy3 hy4 hy5 hy6 hd hf
  have h := hv.sub hw
  convert h using 1 <;> rfl

theorem gamma4fgcy_hasDerivAt_y4 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y4 / 2)) :
    HasDerivAt (fun t => gamma4fgcy y1 y2 y3 t y5 y6 lmfun)
      (g4dDVolY4 y1 y2 y3 y4 y5 y6 - g4dDVol4f4 y1 y2 y3 y4 y5 y6 L) y4 := by
  have hv := volY_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 hd
  have hw := vol4f_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 L hy1 hy2 hy3 hy4 hy5 hy6 hd hf
  have h := hv.sub hw
  convert h using 1 <;> rfl

theorem gamma4fgcy_hasDerivAt_y5 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y5 / 2)) :
    HasDerivAt (fun t => gamma4fgcy y1 y2 y3 y4 t y6 lmfun)
      (g4dDVolY5 y1 y2 y3 y4 y5 y6 - g4dDVol4f5 y1 y2 y3 y4 y5 y6 L) y5 := by
  have hv := volY_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 hd
  have hw := vol4f_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 L hy1 hy2 hy3 hy4 hy5 hy6 hd hf
  have h := hv.sub hw
  convert h using 1 <;> rfl

theorem gamma4fgcy_hasDerivAt_y6 (y1 y2 y3 y4 y5 y6 : ℝ) (L : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hy5 : 0 < y5) (hy6 : 0 < y6) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hf : HasDerivAt lmfun L (y6 / 2)) :
    HasDerivAt (fun t => gamma4fgcy y1 y2 y3 y4 y5 t lmfun)
      (g4dDVolY6 y1 y2 y3 y4 y5 y6 - g4dDVol4f6 y1 y2 y3 y4 y5 y6 L) y6 := by
  have hv := volY_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 hd
  have hw := vol4f_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 L hy1 hy2 hy3 hy4 hy5 hy6 hd hf
  have h := hv.sub hw
  convert h using 1 <;> rfl

end Kepler.Text
end

/-! ### Section: `Gamma4EnvAtoms` -/
section
namespace Kepler.Text

/-! ## The box monomial-bound kit -/

private theorem g4d_prod_bounds {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 0.004001) (hb0 : 0 ≤ b) (hb1 : b ≤ 0.004001) :
    0 ≤ a * b ∧ a * b ≤ 0.000017 :=
  ⟨mul_nonneg ha0 hb0,
    le_trans (mul_le_mul ha1 hb1 hb0 (by norm_num)) (by norm_num)⟩

/-- Shared two-sided box bound for all six symmetric quadratic atoms (`Δ₄,Δ₅,Δ₁,Δ₂,Δ₃,Δ₆`). -/
private theorem g4d_quad_atom_bounds {a b c d e f : ℝ}
    (ha : 4 ≤ a ∧ a ≤ 4.004001) (hb : 4 ≤ b ∧ b ≤ 4.004001)
    (hc : 4 ≤ c ∧ c ≤ 4.004001) (hd : 4 ≤ d ∧ d ≤ 4.004001)
    (he : 4 ≤ e ∧ e ≤ 4.004001) (hf : 4 ≤ f ∧ f ≤ 4.004001) :
    let val := a * (-a + b + c - 2 * d + e + f) - b * c + b * e + c * f - e * f
    15.965 ≤ val ∧ val ≤ 16.07 := by
  intro val
  set da := a - 4; set db := b - 4; set dc := c - 4
  set dd := d - 4; set de := e - 4; set df := f - 4
  have da0 : 0 ≤ da := sub_nonneg.mpr ha.1
  have da1 : da ≤ 0.004001 := by linarith only [ha.2]
  have db0 : 0 ≤ db := sub_nonneg.mpr hb.1
  have db1 : db ≤ 0.004001 := by linarith only [hb.2]
  have dc0 : 0 ≤ dc := sub_nonneg.mpr hc.1
  have dc1 : dc ≤ 0.004001 := by linarith only [hc.2]
  have dd0 : 0 ≤ dd := sub_nonneg.mpr hd.1
  have dd1 : dd ≤ 0.004001 := by linarith only [hd.2]
  have de0 : 0 ≤ de := sub_nonneg.mpr he.1
  have de1 : de ≤ 0.004001 := by linarith only [he.2]
  have df0 : 0 ≤ df := sub_nonneg.mpr hf.1
  have df1 : df ≤ 0.004001 := by linarith only [hf.2]
  have paa := g4d_prod_bounds da0 da1 da0 da1
  have pad := g4d_prod_bounds da0 da1 dd0 dd1
  have pbc := g4d_prod_bounds db0 db1 dc0 dc1
  have pbe := g4d_prod_bounds db0 db1 de0 de1
  have pcf := g4d_prod_bounds dc0 dc1 df0 df1
  have pef := g4d_prod_bounds de0 de1 df0 df1
  have hsum_lo : 0 ≤ db + dc + de + df := by linarith only [db0, dc0, de0, df0]
  have hsum_hi : db + dc + de + df ≤ 4 * 0.004001 := by linarith only [db1, dc1, de1, df1]
  have hpa_sum_lo : 0 ≤ da * (db + dc + de + df) := mul_nonneg da0 hsum_lo
  have hpa_sum_hi : da * (db + dc + de + df) ≤ 0.004001 * (4 * 0.004001) :=
    mul_le_mul da1 hsum_hi hsum_lo (by norm_num)
  have hval : val = 16 + 4 * (db + dc + de + df) - 8 * dd
      + da * (db + dc + de + df) - 2 * (da * dd) - da * da
      - db * dc + db * de + dc * df - de * df := by
    simp only [val, da, db, dc, dd, de, df]; ring
  rw [hval]
  constructor
  · linarith only [hsum_lo, dd1, hpa_sum_lo, pad.2, paa.2, pbc.2, pbe.1, pcf.1, pef.2]
  · linarith only [hsum_hi, dd0, hpa_sum_hi, pad.1, paa.1, pbc.1, pbe.2, pcf.2, pef.1]

/-! ## The nine polynomial atom enclosures (`Δ₄,Δ₅,Δ₁,Δ₂,Δ₃,Δ₆,u₁₂₆,u₁₃₅,L`) -/

theorem g4d_deltaX4_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    15.965 ≤ deltaX4 x1 x2 x3 x4 x5 x6 ∧
      deltaX4 x1 x2 x3 x4 x5 x6 ≤ 16.07 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have heq : deltaX4 x1 x2 x3 x4 x5 x6 =
      x1 * (-x1 + x2 + x3 - 2 * x4 + x5 + x6) - x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 := by
    unfold deltaX4; ring
  rw [heq]
  exact g4d_quad_atom_bounds ⟨h1, h1'⟩ ⟨h2, h2'⟩ ⟨h3, h3'⟩ ⟨h4, h4'⟩ ⟨h5, h5'⟩ ⟨h6, h6'⟩

theorem g4d_deltaX5_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    15.965 ≤ deltaX5 x1 x2 x3 x4 x5 x6 ∧
      deltaX5 x1 x2 x3 x4 x5 x6 ≤ 16.07 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have heq : deltaX5 x1 x2 x3 x4 x5 x6 =
      x2 * (-x2 + x1 + x3 - 2 * x5 + x4 + x6) - x1 * x3 + x1 * x4 + x3 * x6 - x4 * x6 := by
    unfold deltaX5; ring
  rw [heq]
  exact g4d_quad_atom_bounds ⟨h2, h2'⟩ ⟨h1, h1'⟩ ⟨h3, h3'⟩ ⟨h5, h5'⟩ ⟨h4, h4'⟩ ⟨h6, h6'⟩

theorem g4d_DX1_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    15.965 ≤ g4dDX1 x1 x2 x3 x4 x5 x6 ∧ g4dDX1 x1 x2 x3 x4 x5 x6 ≤ 16.07 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have heq2 : g4dDX1 x1 x2 x3 x4 x5 x6 =
      x4 * (-x4 + x2 + x6 - 2 * x1 + x5 + x3) - x2 * x6 + x2 * x5 + x6 * x3 - x5 * x3 := by
    unfold g4dDX1; ring
  rw [heq2]
  exact g4d_quad_atom_bounds ⟨h4, h4'⟩ ⟨h2, h2'⟩ ⟨h6, h6'⟩ ⟨h1, h1'⟩ ⟨h5, h5'⟩ ⟨h3, h3'⟩

theorem g4d_DX2_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    15.965 ≤ g4dDX2 x1 x2 x3 x4 x5 x6 ∧ g4dDX2 x1 x2 x3 x4 x5 x6 ≤ 16.07 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have heq : g4dDX2 x1 x2 x3 x4 x5 x6 =
      x5 * (-x5 + x1 + x6 - 2 * x2 + x4 + x3) - x1 * x6 + x1 * x4 + x6 * x3 - x4 * x3 := by
    unfold g4dDX2; ring
  rw [heq]
  exact g4d_quad_atom_bounds ⟨h5, h5'⟩ ⟨h1, h1'⟩ ⟨h6, h6'⟩ ⟨h2, h2'⟩ ⟨h4, h4'⟩ ⟨h3, h3'⟩

theorem g4d_DX3_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    15.965 ≤ g4dDX3 x1 x2 x3 x4 x5 x6 ∧ g4dDX3 x1 x2 x3 x4 x5 x6 ≤ 16.07 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have heq : g4dDX3 x1 x2 x3 x4 x5 x6 =
      x6 * (-x6 + x1 + x5 - 2 * x3 + x4 + x2) - x1 * x5 + x1 * x4 + x5 * x2 - x4 * x2 := by
    unfold g4dDX3; ring
  rw [heq]
  exact g4d_quad_atom_bounds ⟨h6, h6'⟩ ⟨h1, h1'⟩ ⟨h5, h5'⟩ ⟨h3, h3'⟩ ⟨h4, h4'⟩ ⟨h2, h2'⟩

theorem g4d_DX6_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    15.965 ≤ g4dDX6 x1 x2 x3 x4 x5 x6 ∧ g4dDX6 x1 x2 x3 x4 x5 x6 ≤ 16.07 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have heq : g4dDX6 x1 x2 x3 x4 x5 x6 =
      x3 * (-x3 + x1 + x2 - 2 * x6 + x4 + x5) - x1 * x2 + x1 * x4 + x2 * x5 - x4 * x5 := by
    unfold g4dDX6; ring
  rw [heq]
  exact g4d_quad_atom_bounds ⟨h3, h3'⟩ ⟨h1, h1'⟩ ⟨h2, h2'⟩ ⟨h6, h6'⟩ ⟨h4, h4'⟩ ⟨h5, h5'⟩

private theorem g4d_upsX_box_bounds {a b c : ℝ}
    (ha : 4 ≤ a ∧ a ≤ 4.004001) (hb : 4 ≤ b ∧ b ≤ 4.004001) (hc : 4 ≤ c ∧ c ≤ 4.004001) :
    47.999 ≤ upsX a b c ∧ upsX a b c ≤ 48.1 := by
  set da := a - 4; set db := b - 4; set dc := c - 4
  have da0 : 0 ≤ da := sub_nonneg.mpr ha.1
  have da1 : da ≤ 0.004001 := by linarith only [ha.2]
  have db0 : 0 ≤ db := sub_nonneg.mpr hb.1
  have db1 : db ≤ 0.004001 := by linarith only [hb.2]
  have dc0 : 0 ≤ dc := sub_nonneg.mpr hc.1
  have dc1 : dc ≤ 0.004001 := by linarith only [hc.2]
  have paa := g4d_prod_bounds da0 da1 da0 da1
  have pbb := g4d_prod_bounds db0 db1 db0 db1
  have pcc := g4d_prod_bounds dc0 dc1 dc0 dc1
  have pab := g4d_prod_bounds da0 da1 db0 db1
  have pac := g4d_prod_bounds da0 da1 dc0 dc1
  have pbc := g4d_prod_bounds db0 db1 dc0 dc1
  have hexp : upsX a b c
      = 48 + 8 * (da + db + dc)
        - (da * da + db * db + dc * dc) + 2 * (da * db + da * dc + db * dc) := by
    unfold upsX; simp only [da, db, dc]; ring
  rw [hexp]
  constructor
  · linarith only [da0, db0, dc0, paa.2, pbb.2, pcc.2, pab.1, pac.1, pbc.1]
  · linarith only [da1, db1, dc1, paa.1, pbb.1, pcc.1, pab.2, pac.2, pbc.2]

theorem g4d_u126_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    47.999 ≤ upsX x1 x2 x6 ∧ upsX x1 x2 x6 ≤ 48.1 :=
  g4d_upsX_box_bounds ⟨hb.1, hb.2.1⟩ ⟨hb.2.2.1, hb.2.2.2.1⟩ ⟨hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2⟩

theorem g4d_u135_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    47.999 ≤ upsX x1 x3 x5 ∧ upsX x1 x3 x5 ≤ 48.1 :=
  g4d_upsX_box_bounds ⟨hb.1, hb.2.1⟩ ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩ ⟨hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩

/-- The linear atom `L = −2x₁+x₂+x₃−2x₄+x₅+x₆` of the `x₁`-slot numerator. -/
theorem g4d_Llin_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    -0.017 ≤ -2 * x1 + x2 + x3 - 2 * x4 + x5 + x6 ∧
      -2 * x1 + x2 + x3 - 2 * x4 + x5 + x6 ≤ 0.017 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  constructor
  · linarith only [h1', h2, h3, h4', h5, h6]
  · linarith only [h1, h2', h3', h4, h5', h6']

/-! ## The radical `A = √(4·x₁·Δ)` via the rationalisation identity

`g4d_ups_delta`: `Δ₄² + 4x₁Δ = u₁₂₆·u₁₃₅`, so `A² = u₁₂₆·u₁₃₅ − Δ₄²`. -/

theorem g4d_A_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    45.22 ≤ Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ∧
      Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≤ 45.38 := by
  obtain ⟨hu1lo, hu1hi⟩ := g4d_u126_bounds hb
  obtain ⟨hu3lo, hu3hi⟩ := g4d_u135_bounds hb
  obtain ⟨hd4lo, hd4hi⟩ := g4d_deltaX4_bounds hb
  have hid := g4d_ups_delta x1 x2 x3 x4 x5 x6
  have hd4sq_lo : 15.965 * 15.965 ≤ deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 := by
    rw [sq]; exact mul_le_mul hd4lo hd4lo (by norm_num) (by linarith only [hd4lo])
  have hd4sq_hi : deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 ≤ 16.07 * 16.07 := by
    rw [sq]; exact mul_le_mul hd4hi hd4hi (by linarith only [hd4lo]) (by norm_num)
  constructor
  · apply Real.le_sqrt_of_sq_le
    have hprod : 47.999 * 47.999 ≤ upsX x1 x2 x6 * upsX x1 x3 x5 :=
      mul_le_mul hu1lo hu3lo (by norm_num) (by linarith only [hu1lo])
    linarith only [hid, hd4sq_hi, hprod]
  · rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 45.38)]
    have hprod : upsX x1 x2 x6 * upsX x1 x3 x5 ≤ 48.1 * 48.1 :=
      mul_le_mul hu1hi hu3hi (by linarith only [hu3lo]) (by norm_num)
    linarith only [hid, hd4sq_lo, hprod]

/-- A crude two-sided enclosure of `Δ` itself (only the `x₁`-slot `L`-term
needs it).  Derived from `A² = 4x₁Δ`. -/
theorem g4d_deltaX_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    127.67 ≤ deltaX x1 x2 x3 x4 x5 x6 ∧ deltaX x1 x2 x3 x4 x5 x6 ≤ 128.71 := by
  obtain ⟨hAlo, hAhi⟩ := g4d_A_bounds hb
  obtain ⟨h1, h1', -⟩ := hb
  have hpr : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 = Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ^ 2 :=
    (Real.sq_sqrt (Real.sqrt_pos.mp (by linarith only [hAlo])).le).symm
  have hAsq_lo : 45.22 * 45.22 ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
    rw [hpr, sq]; exact mul_le_mul hAlo hAlo (by norm_num) (by linarith only [hAlo])
  have hAsq_hi : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 ≤ 45.38 * 45.38 := by
    rw [hpr, sq]; exact mul_le_mul hAhi hAhi (by linarith only [hAlo]) (by norm_num)
  have hx4pos : (0 : ℝ) < 4 * x1 := by linarith only [h1]
  have hrepr : deltaX x1 x2 x3 x4 x5 x6 = (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) / (4 * x1) := by
    field_simp
  constructor
  · rw [hrepr, le_div_iff₀ hx4pos]
    have hmul : 127.67 * (4 * x1) ≤ 127.67 * (4 * 4.004001) := by linarith only [h1']
    linarith only [hAsq_lo, hmul]
  · rw [hrepr, div_le_iff₀ hx4pos]
    have hmul : 128.71 * (4 * 4) ≤ 128.71 * (4 * x1) := by linarith only [h1]
    linarith only [hAsq_hi, hmul]

end Kepler.Text
end

/-! ### Section: `Gamma4Env` -/
section
namespace Kepler.Text

/-! ## Shared negative quotient helper -/

private theorem g4dDihX_neg_quot_bounds {x1 dx A ups : ℝ}
    (hx1 : 4 ≤ x1 ∧ x1 ≤ 4.004001)
    (hdx : 15.965 ≤ dx ∧ dx ≤ 16.07)
    (hups : 47.999 ≤ ups ∧ ups ≤ 48.1)
    (hA : 45.22 ≤ A ∧ A ≤ 45.38) :
    -0.0593 ≤ -2 * x1 * dx / (A * ups) ∧ -2 * x1 * dx / (A * ups) ≤ -0.0585 := by
  have hPlo : 8 * 15.965 ≤ 2 * x1 * dx :=
    mul_le_mul (by linarith only [hx1.1]) hdx.1 (by norm_num) (by linarith only [hx1.1])
  have hPhi : 2 * x1 * dx ≤ 2 * 4.004001 * 16.07 :=
    mul_le_mul (by linarith only [hx1.2]) hdx.2 (by linarith only [hdx.1]) (by norm_num)
  have hden_lo : 45.22 * 47.999 ≤ A * ups :=
    mul_le_mul hA.1 hups.1 (by norm_num) (by linarith only [hA.1])
  have hden_hi : A * ups ≤ 45.38 * 48.1 :=
    mul_le_mul hA.2 hups.2 (by linarith only [hups.1]) (by norm_num)
  have hpos : 0 < A * ups := mul_pos (by linarith only [hA.1]) (by linarith only [hups.1])
  have hneg : -2 * x1 * dx / (A * ups) = -(2 * x1 * dx / (A * ups)) := by ring
  rw [hneg]
  constructor
  · have h : 2 * x1 * dx / (A * ups) ≤ 0.0593 := by
      rw [div_le_iff₀ hpos]; linarith only [hPhi, hden_lo]
    linarith only [h]
  · have h : 0.0585 ≤ 2 * x1 * dx / (A * ups) := by
      rw [le_div_iff₀ hpos]; linarith only [hPlo, hden_hi]
    linarith only [h]

/-! ## The six `D` enclosures -/

/-- `D1 = ∂dihXf/∂x1 ∈ [0.0579, 0.0599]`. -/
theorem g4dDihX1_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    0.0579 ≤ g4dDihX1 x1 x2 x3 x4 x5 x6 ∧
      g4dDihX1 x1 x2 x3 x4 x5 x6 ≤ 0.0599 := by
  obtain ⟨hD4lo, hD4hi⟩ := g4d_deltaX4_bounds hb
  obtain ⟨hD1lo, hD1hi⟩ := g4d_DX1_bounds hb
  obtain ⟨hΔlo, hΔhi⟩ := g4d_deltaX_bounds hb
  obtain ⟨hLlo, hLhi⟩ := g4d_Llin_bounds hb
  obtain ⟨hulo, huhi⟩ := g4d_u126_bounds hb
  obtain ⟨hvlo, hvhi⟩ := g4d_u135_bounds hb
  obtain ⟨hAlo, hAhi⟩ := g4d_A_bounds hb
  set D4 := deltaX4 x1 x2 x3 x4 x5 x6
  set D1 := g4dDX1 x1 x2 x3 x4 x5 x6
  set Δ := deltaX x1 x2 x3 x4 x5 x6
  set L := -2 * x1 + x2 + x3 - 2 * x4 + x5 + x6
  set U1 := upsX x1 x2 x6
  set U3 := upsX x1 x3 x5
  set A := Real.sqrt (4 * x1 * Δ)
  have hx1lo : (4 : ℝ) ≤ x1 := hb.1
  have hx1hi : x1 ≤ 4.004001 := hb.2.1
  have hp1_lo : 15.965 * 127.67 ≤ D4 * Δ :=
    mul_le_mul hD4lo hΔlo (by norm_num) (by linarith only [hD4lo])
  have hp1_hi : D4 * Δ ≤ 16.07 * 128.71 :=
    mul_le_mul hD4hi hΔhi (by linarith only [hΔlo]) (by norm_num)
  have hp2_lo : 4 * (15.965 * 15.965) ≤ x1 * (D4 * D1) :=
    mul_le_mul hx1lo (mul_le_mul hD4lo hD1lo (by norm_num) (by linarith only [hD4lo])) (by norm_num) (by linarith only [hx1lo])
  have hp2_hi : x1 * (D4 * D1) ≤ 4.004001 * (16.07 * 16.07) :=
    mul_le_mul hx1hi (mul_le_mul hD4hi hD1hi (by linarith only [hD1lo]) (by norm_num))
      (mul_nonneg (by linarith only [hD4lo]) (by linarith only [hD1lo])) (by norm_num)
  have hxd_lo : 4 * 127.67 ≤ x1 * Δ :=
    mul_le_mul hx1lo hΔlo (by norm_num) (by linarith only [hx1lo])
  have hxd_hi : x1 * Δ ≤ 4.004001 * 128.71 :=
    mul_le_mul hx1hi hΔhi (by linarith only [hΔlo]) (by norm_num)
  have hL_abs : |L| ≤ 0.017 := abs_le.mpr ⟨hLlo, hLhi⟩
  have hp3_abs : |x1 * Δ * L| ≤ 4.004001 * 128.71 * 0.017 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hxd_lo])]
    exact mul_le_mul hxd_hi hL_abs (abs_nonneg _) (by norm_num)
  have hp3_b := abs_le.mp hp3_abs
  have hu_lo : 47.999 * 47.999 ≤ U1 * U3 :=
    mul_le_mul hulo hvlo (by norm_num) (by linarith only [hulo])
  have hu_hi : U1 * U3 ≤ 48.1 * 48.1 :=
    mul_le_mul huhi hvhi (by linarith only [hvlo]) (by norm_num)
  have hden_lo : 45.22 * (47.999 * 47.999) ≤ A * (U1 * U3) :=
    mul_le_mul hAlo hu_lo (by norm_num) (by linarith only [hAlo])
  have hden_hi : A * (U1 * U3) ≤ 45.38 * (48.1 * 48.1) :=
    mul_le_mul hAhi hu_hi (by linarith only [hu_lo]) (by norm_num)
  have hden_pos : 0 < A * (U1 * U3) := by linarith only [hden_lo]
  have hdef : g4dDihX1 x1 x2 x3 x4 x5 x6 =
      2 * (D4 * Δ + x1 * (D4 * D1) - 2 * (x1 * Δ * L)) / (A * (U1 * U3)) := by
    unfold g4dDihX1; simp only [D4, D1, Δ, L, U1, U3, A]; ring
  rw [hdef]
  constructor
  · rw [le_div_iff₀ hden_pos]; linarith only [hp1_lo, hp2_lo, hp3_b.2, hden_hi]
  · rw [div_le_iff₀ hden_pos]; linarith only [hp1_hi, hp2_hi, hp3_b.1, hden_lo]

/-- `D2 = ∂dihXf/∂x2 ∈ [−0.0593, −0.0585]`. -/
theorem g4dDihX2_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    -0.0593 ≤ g4dDihX2 x1 x2 x3 x4 x5 x6 ∧
      g4dDihX2 x1 x2 x3 x4 x5 x6 ≤ -0.0585 :=
  g4dDihX_neg_quot_bounds ⟨hb.1, hb.2.1⟩ (g4d_DX3_bounds hb)
    (g4d_u126_bounds hb) (g4d_A_bounds hb)

/-- `D3 = ∂dihXf/∂x3 ∈ [−0.0593, −0.0585]`. -/
theorem g4dDihX3_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    -0.0593 ≤ g4dDihX3 x1 x2 x3 x4 x5 x6 ∧
      g4dDihX3 x1 x2 x3 x4 x5 x6 ≤ -0.0585 :=
  g4dDihX_neg_quot_bounds ⟨hb.1, hb.2.1⟩ (g4d_DX2_bounds hb)
    (g4d_u135_bounds hb) (g4d_A_bounds hb)

/-- `D4 = ∂dihXf/∂x4 ∈ [0.1763, 0.17709]`. -/
theorem g4dDihX4_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    0.17625 ≤ g4dDihX4 x1 x2 x3 x4 x5 x6 ∧
      g4dDihX4 x1 x2 x3 x4 x5 x6 ≤ 0.17709 := by
  obtain ⟨hAlo, hAhi⟩ := g4d_A_bounds hb
  have h1 := hb.1
  have h1' := hb.2.1
  have hApos : (0 : ℝ) < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by linarith only [hAlo]
  unfold g4dDihX4
  constructor
  · rw [le_div_iff₀ hApos]; linarith only [h1, hAhi]
  · rw [div_le_iff₀ hApos]; linarith only [h1', hAlo]

/-- `D5 = ∂dihXf/∂x5 ∈ [−0.0593, −0.0585]`. -/
theorem g4dDihX5_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    -0.0593 ≤ g4dDihX5 x1 x2 x3 x4 x5 x6 ∧
      g4dDihX5 x1 x2 x3 x4 x5 x6 ≤ -0.0585 :=
  g4dDihX_neg_quot_bounds ⟨hb.1, hb.2.1⟩ (g4d_DX6_bounds hb)
    (g4d_u135_bounds hb) (g4d_A_bounds hb)

/-- `D6 = ∂dihXf/∂x6 ∈ [−0.0593, −0.0585]`. -/
theorem g4dDihX6_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    -0.0593 ≤ g4dDihX6 x1 x2 x3 x4 x5 x6 ∧
      g4dDihX6 x1 x2 x3 x4 x5 x6 ≤ -0.0585 :=
  g4dDihX_neg_quot_bounds ⟨hb.1, hb.2.1⟩ (g4d_deltaX5_bounds hb)
    (g4d_u126_bounds hb) (g4d_A_bounds hb)

end Kepler.Text
end

/-! ### Section: `Gamma4EnvNum` -/
section
namespace Kepler.Text

/-! ## The enclosures

The two `arccos`/`arcsin` rational brackets are the PA21 numeric seeds
re-derived here (the originals are `private` in `PackingAuto21`):
`arccos(1/3) ≤ 1.231` via the triple-angle identity at `1231/3000`, and
`arcsin(1/3) ≤ 17/50` via `Real.sin_ge_sub_cube` at `17/50`. -/

theorem g4d_arccos_third_le : Real.arccos (1 / 3 : ℝ) ≤ 1231 / 1000 := by
  have hw0 : (0 : ℝ) ≤ 1231 / 3000 / 2 := by norm_num
  have hsb := Real.sin_ge_sub_cube hw0
  have hpos : (0 : ℝ) < 1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6 := by norm_num
  have hsq : (1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6) ^ 2
      ≤ (Real.sin (1231 / 3000 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) hsb 2
  have hhalf := Real.sin_sq_eq_half_sub (x := 1231 / 3000 / 2)
  have hcw : Real.cos (1231 / 3000)
      = 1 - 2 * (Real.sin (1231 / 3000 / 2)) ^ 2 := by
    conv_lhs => rw [← show (2 : ℝ) * (1231 / 3000 / 2) = 1231 / 3000 from by norm_num]
    rw [hhalf]
    ring
  have hcwUB : Real.cos (1231 / 3000)
      ≤ 1 - 2 * (1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6) ^ 2 := by
    rw [hcw]
    linarith
  have hsinle : Real.sin (1231 / 3000 / 2) ≤ 1231 / 3000 / 2 := by
    have := Real.sin_lt (by norm_num : (0 : ℝ) < 1231 / 3000 / 2)
    linarith
  have hsinpos : (0 : ℝ) ≤ Real.sin (1231 / 3000 / 2) := by linarith
  have hsin2 : (Real.sin (1231 / 3000 / 2)) ^ 2 ≤ (1231 / 3000 / 2) ^ 2 :=
    pow_le_pow_left₀ hsinpos hsinle 2
  have hcwLB : (1 : ℝ) / 2 ≤ Real.cos (1231 / 3000) := by
    rw [hcw]
    have h2 : (1231 / 3000 / 2) ^ 2 ≤ (41 : ℝ) / 100 := by norm_num
    linarith
  have hf : ∀ x y : ℝ, (1 : ℝ) / 2 ≤ x → x ≤ y → 4 * x ^ 3 - 3 * x ≤ 4 * y ^ 3 - 3 * y := by
    intro x y hx hxy
    have hd : 4 * y ^ 3 - 3 * y - (4 * x ^ 3 - 3 * x)
        = (y - x) * (4 * (x * x + y * x + y * y) - 3) := by ring
    have hp1 : (0 : ℝ) ≤ y - x := by linarith
    have hp2 : (0 : ℝ) ≤ 4 * (x * x + y * x + y * y) - 3 := by
      nlinarith [hx, hx, hxy]
    have hprod : (0 : ℝ) ≤ (y - x) * (4 * (x * x + y * x + y * y) - 3) :=
      mul_nonneg hp1 hp2
    linarith [hd, hprod]
  have hmono : 4 * (Real.cos (1231 / 3000)) ^ 3 - 3 * Real.cos (1231 / 3000)
      ≤ 4 * (1 - 2 * (1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6) ^ 2) ^ 3
        - 3 * (1 - 2 * (1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6) ^ 2) :=
    hf _ _ hcwLB hcwUB
  have hfin : 4 * (1 - 2 * (1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6) ^ 2) ^ 3
      - 3 * (1 - 2 * (1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6) ^ 2) ≤ (1 : ℝ) / 3 := by
    norm_num
  have hcos3 : Real.cos (3 * (1231 / 3000))
      = 4 * (Real.cos (1231 / 3000)) ^ 3 - 3 * Real.cos (1231 / 3000) :=
    Real.cos_three_mul _
  have hcosT : Real.cos (1231 / 1000) ≤ (1 : ℝ) / 3 := by
    rw [show (1231 : ℝ) / 1000 = 3 * (1231 / 3000) from by norm_num, hcos3]
    exact le_trans hmono hfin
  have hstep : Real.arccos (1 / 3) ≤ Real.arccos (Real.cos (1231 / 1000)) :=
    Real.arccos_le_arccos hcosT
  rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d2])] at hstep
  exact hstep

theorem g4d_arcsin_third_le : Real.arcsin (1 / 3 : ℝ) ≤ 17 / 50 := by
  have hmem : (1 : ℝ) / 3 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem2 : (17 / 50 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_d2]⟩
  have hsb := Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 17 / 50)
  have hval : (1 : ℝ) / 3 ≤ 17 / 50 - (17 / 50) ^ 3 / 6 := by norm_num
  have hsin : (1 : ℝ) / 3 ≤ Real.sin (17 / 50) := by linarith
  exact (Real.arcsin_le_iff_le_sin hmem hmem2).mpr hsin

/-- Mathlib's rational `π` bracket. -/
theorem g4d_pi_bounds : (3.141592 : ℝ) < Real.pi ∧ Real.pi < 3.1416 :=
  ⟨Real.pi_gt_d6, Real.pi_lt_d4⟩

/-- `sol0 = 3·arccos(1/3) − π ∈ [0.550796, 0.551408]`. -/
theorem g4d_sol0_bounds : (550796 : ℝ) / 1000000 ≤ sol0 ∧ sol0 ≤ 551408 / 1000000 := by
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < 3.1416 := Real.pi_lt_d4
  have ha := g4d_arccos_third_le
  have hb := g4d_arcsin_third_le
  have hsol : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
  constructor
  · rw [hsol, Real.arccos_eq_pi_div_two_sub_arcsin]
    linarith
  · rw [hsol]
    linarith

/-- `tau0 = 4π − 20·sol0 ∈ [1.538208, 1.55048]`. -/
theorem g4d_tau0_bounds : (1538208 : ℝ) / 1000000 ≤ tau0 ∧
    tau0 ≤ 155048 / 100000 := by
  obtain ⟨hslo, hshi⟩ := g4d_sol0_bounds
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < 3.1416 := Real.pi_lt_d4
  have ht : tau0 = 4 * Real.pi - 20 * sol0 := rfl
  constructor <;> rw [ht] <;> linarith

/-- `mm1 = sol0·√8/tau0 ∈ [5023/5000, 507/500]` (true value ≈ 1.0121). -/
theorem g4d_mm1_bounds : (5023 : ℝ) / 5000 ≤ mm1 ∧ mm1 ≤ 507 / 500 := by
  obtain ⟨hslo, hshi⟩ := g4d_sol0_bounds
  obtain ⟨htlo, hthi⟩ := g4d_tau0_bounds
  have h8lo : (7071 : ℝ) / 2500 < Real.sqrt 8 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have h8hi : Real.sqrt 8 ≤ 282843 / 100000 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hmm : mm1 = sol0 * Real.sqrt 8 / tau0 := rfl
  have htpos : (0 : ℝ) < tau0 := by linarith
  constructor
  · rw [hmm, le_div_iff₀ htpos]
    have h1 : (5023 : ℝ) / 5000 * tau0 ≤ 5023 / 5000 * (155048 / 100000) :=
      mul_le_mul_of_nonneg_left hthi (by norm_num)
    have h2 : (550796 : ℝ) / 1000000 * (7071 / 2500) ≤ sol0 * Real.sqrt 8 :=
      mul_le_mul hslo h8lo.le (by norm_num) (by linarith)
    linarith [h1, h2]
  · rw [hmm, div_le_iff₀ htpos]
    have h1 : sol0 * Real.sqrt 8 ≤ (551408 : ℝ) / 1000000 * (282843 / 100000) :=
      mul_le_mul hshi h8hi (by positivity) (by linarith)
    have h2 : (507 : ℝ) / 500 * (1538208 / 1000000) ≤ 507 / 500 * tau0 :=
      mul_le_mul_of_nonneg_left htlo (by norm_num)
    linarith [h1, h2]

/-- `mm2 = (6·sol0 − π)·√2/(6·tau0) ∈ [0.0248, 0.02557]` (true ≈ 0.02541). -/
theorem g4d_mm2_bounds : (0.0248 : ℝ) ≤ mm2 ∧ mm2 ≤ 0.02557 := by
  obtain ⟨hslo, hshi⟩ := g4d_sol0_bounds
  obtain ⟨htlo, hthi⟩ := g4d_tau0_bounds
  have hp1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hp2 : Real.pi < 3.1416 := Real.pi_lt_d4
  have hr2lo : (1414213 : ℝ) / 1000000 < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr2hi : Real.sqrt 2 ≤ 1414214 / 1000000 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hmm : mm2 = (6 * sol0 - Real.pi) * Real.sqrt 2 / (6 * tau0) := rfl
  have htpos : (0 : ℝ) < 6 * tau0 := by linarith
  have hNlo : (6 * (550796 : ℝ) / 1000000 - 3.1416) ≤ 6 * sol0 - Real.pi := by
    linarith
  have hNhi : 6 * sol0 - Real.pi ≤ 6 * (551408 : ℝ) / 1000000 - 3.141592 := by
    linarith
  constructor
  · rw [hmm, le_div_iff₀ htpos]
    have hDen : (0.0248 : ℝ) * (6 * tau0) ≤ 0.0248 * (6 * (155048 / 100000)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    have hNum : (0.0248 : ℝ) * (6 * (155048 / 100000)) ≤
        (6 * (550796 : ℝ) / 1000000 - 3.1416) * (1414213 / 1000000) := by
      norm_num
    have hPr : (6 * (550796 : ℝ) / 1000000 - 3.1416) * (1414213 / 1000000)
        ≤ (6 * sol0 - Real.pi) * Real.sqrt 2 :=
      mul_le_mul hNlo hr2lo.le (by norm_num) (by linarith)
    linarith [hDen, hNum, hPr]
  · rw [hmm, div_le_iff₀ htpos]
    have hNum : (6 * sol0 - Real.pi) * Real.sqrt 2
        ≤ (6 * (551408 : ℝ) / 1000000 - 3.141592) * (1414214 / 1000000) :=
      mul_le_mul hNhi hr2hi (by positivity) (by linarith)
    have hDen : 0.02557 * (6 * (1538208 / 1000000)) ≤ 0.02557 * (6 * tau0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    have hNum2 : (6 * (551408 : ℝ) / 1000000 - 3.141592) * (1414214 / 1000000)
        ≤ 0.02557 * (6 * (1538208 / 1000000)) := by
      norm_num
    linarith [hNum, hDen, hNum2]

end Kepler.Text
end
