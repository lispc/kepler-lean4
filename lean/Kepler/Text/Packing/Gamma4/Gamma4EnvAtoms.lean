/-
Kepler.Text.Gamma4EnvAtoms — two-sided box enclosures for the six `dihXf` slot
partials `g4dDihX1..6` (`D1..D6`) on the sharp `x`-box `[4,4.004001]^6`, and
the numeric `sol0`/`tau0`/`mm1`/`mm2`/`π` enclosures (lane `gamma4-w4`).

Strategy.  Every `D_s` is a quotient `N_s / (A · U_s)` with
`A = √(4·x₁·Δ)`, `U_s` a product of `upsX` factors and `N_s` polynomial:
  D1 = 2(Δ₄Δ + x₁Δ₄Δ₁ − 2x₁ΔL)/(A·u₁₂₆·u₁₃₅)
  D2 = −2x₁Δ₃/(A·u₁₂₆),  D3 = −2x₁Δ₂/(A·u₁₃₅),  D4 = 2x₁/A,
  D5 = −2x₁Δ₆/(A·u₁₃₅),  D6 = −2x₁Δ₅/(A·u₁₂₆)
(`Δᵢ` the `g4dDXᵢ`/`deltaX4`/`deltaX5` atoms).  Each polynomial atom is
expanded in `δᵢ = xᵢ − 4 ∈ [0, 0.004001]`; each quadratic monomial satisfies
`0 ≤ δᵢδⱼ ≤ 0.004001²`, reducing every enclosure to pure linear arithmetic.
The radical `A` is enclosed through the rationalisation identity
`Δ₄² + 4x₁Δ = u₁₂₆·u₁₃₅`, i.e. `A² = u₁₂₆·u₁₃₅ − Δ₄²`.
-/
module

public import Kepler.Text.Packing.Gamma4.Gamma4Deriv8

@[expose] public section

namespace Kepler.Text

/-! ## The box monomial-bound kit -/

private theorem g4d_prod_bounds {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 0.004001) (hb0 : 0 ≤ b) (hb1 : b ≤ 0.004001) :
    0 ≤ a * b ∧ a * b ≤ 0.000017 :=
  ⟨mul_nonneg ha0 hb0,
    le_trans (mul_le_mul ha1 hb1 hb0 (by norm_num)) (by norm_num)⟩

/-! ## The nine polynomial atom enclosures (`Δ₄,Δ₅,Δ₁,Δ₂,Δ₃,Δ₆,u₁₂₆,u₁₃₅,L`) -/

theorem g4d_deltaX4_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    15.965 ≤ deltaX4 x1 x2 x3 x4 x5 x6 ∧
      deltaX4 x1 x2 x3 x4 x5 x6 ≤ 16.07 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have d1l : 0 ≤ x1 - 4 := by linarith
  have d1u : x1 - 4 ≤ 0.004001 := by linarith
  have d2l : 0 ≤ x2 - 4 := by linarith
  have d2u : x2 - 4 ≤ 0.004001 := by linarith
  have d3l : 0 ≤ x3 - 4 := by linarith
  have d3u : x3 - 4 ≤ 0.004001 := by linarith
  have d4l : 0 ≤ x4 - 4 := by linarith
  have d4u : x4 - 4 ≤ 0.004001 := by linarith
  have d5l : 0 ≤ x5 - 4 := by linarith
  have d5u : x5 - 4 ≤ 0.004001 := by linarith
  have d6l : 0 ≤ x6 - 4 := by linarith
  have d6u : x6 - 4 ≤ 0.004001 := by linarith
  have p11 := g4d_prod_bounds d1l d1u d1l d1u
  have p12 := g4d_prod_bounds d1l d1u d2l d2u
  have p13 := g4d_prod_bounds d1l d1u d3l d3u
  have p14 := g4d_prod_bounds d1l d1u d4l d4u
  have p15 := g4d_prod_bounds d1l d1u d5l d5u
  have p16 := g4d_prod_bounds d1l d1u d6l d6u
  have p23 := g4d_prod_bounds d2l d2u d3l d3u
  have p25 := g4d_prod_bounds d2l d2u d5l d5u
  have p36 := g4d_prod_bounds d3l d3u d6l d6u
  have p56 := g4d_prod_bounds d5l d5u d6l d6u
  have hexp : deltaX4 x1 x2 x3 x4 x5 x6
      = 16 + 4*(x6 - 4) + 4*(x5 - 4) + -8*(x4 - 4) + 4*(x3 - 4) + 4*(x2 - 4)
        + -1*((x5 - 4)*(x6 - 4)) + 1*((x3 - 4)*(x6 - 4)) + 1*((x2 - 4)*(x5 - 4))
        + -1*((x2 - 4)*(x3 - 4)) + 1*((x1 - 4)*(x6 - 4)) + 1*((x1 - 4)*(x5 - 4))
        + -2*((x1 - 4)*(x4 - 4)) + 1*((x1 - 4)*(x3 - 4)) + 1*((x1 - 4)*(x2 - 4))
        + -1*((x1 - 4)*(x1 - 4)) := by
    unfold deltaX4; ring
  constructor <;> rw [hexp] <;>
    linarith only [d2l, d2u, d3l, d3u, d4l, d4u, d5l, d5u, d6l, d6u,
      p11.1, p11.2, p12.1, p12.2, p13.1, p13.2, p14.1, p14.2, p15.1, p15.2,
      p16.1, p16.2, p23.1, p23.2, p25.1, p25.2, p36.1, p36.2, p56.1, p56.2]

theorem g4d_deltaX5_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    15.965 ≤ deltaX5 x1 x2 x3 x4 x5 x6 ∧
      deltaX5 x1 x2 x3 x4 x5 x6 ≤ 16.07 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have d1l : 0 ≤ x1 - 4 := by linarith
  have d1u : x1 - 4 ≤ 0.004001 := by linarith
  have d2l : 0 ≤ x2 - 4 := by linarith
  have d2u : x2 - 4 ≤ 0.004001 := by linarith
  have d3l : 0 ≤ x3 - 4 := by linarith
  have d3u : x3 - 4 ≤ 0.004001 := by linarith
  have d4l : 0 ≤ x4 - 4 := by linarith
  have d4u : x4 - 4 ≤ 0.004001 := by linarith
  have d5l : 0 ≤ x5 - 4 := by linarith
  have d5u : x5 - 4 ≤ 0.004001 := by linarith
  have d6l : 0 ≤ x6 - 4 := by linarith
  have d6u : x6 - 4 ≤ 0.004001 := by linarith
  have p12 := g4d_prod_bounds d1l d1u d2l d2u
  have p13 := g4d_prod_bounds d1l d1u d3l d3u
  have p14 := g4d_prod_bounds d1l d1u d4l d4u
  have p22 := g4d_prod_bounds d2l d2u d2l d2u
  have p23 := g4d_prod_bounds d2l d2u d3l d3u
  have p24 := g4d_prod_bounds d2l d2u d4l d4u
  have p25 := g4d_prod_bounds d2l d2u d5l d5u
  have p26 := g4d_prod_bounds d2l d2u d6l d6u
  have p36 := g4d_prod_bounds d3l d3u d6l d6u
  have p46 := g4d_prod_bounds d4l d4u d6l d6u
  have hexp : deltaX5 x1 x2 x3 x4 x5 x6
      = 16 + 4*(x6 - 4) + -8*(x5 - 4) + 4*(x4 - 4) + 4*(x3 - 4) + 4*(x1 - 4)
        + -1*((x4 - 4)*(x6 - 4)) + 1*((x3 - 4)*(x6 - 4)) + 1*((x2 - 4)*(x6 - 4))
        + -2*((x2 - 4)*(x5 - 4)) + 1*((x2 - 4)*(x4 - 4)) + 1*((x2 - 4)*(x3 - 4))
        + -1*((x2 - 4)*(x2 - 4)) + 1*((x1 - 4)*(x4 - 4)) + -1*((x1 - 4)*(x3 - 4))
        + 1*((x1 - 4)*(x2 - 4)) := by
    unfold deltaX5; ring
  constructor <;> rw [hexp] <;>
    linarith only [d1l, d1u, d3l, d3u, d4l, d4u, d5l, d5u, d6l, d6u,
      p12.1, p12.2, p13.1, p13.2, p14.1, p14.2, p22.1, p22.2, p23.1, p23.2,
      p24.1, p24.2, p25.1, p25.2, p26.1, p26.2, p36.1, p36.2, p46.1, p46.2]

theorem g4d_DX1_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    15.965 ≤ g4dDX1 x1 x2 x3 x4 x5 x6 ∧ g4dDX1 x1 x2 x3 x4 x5 x6 ≤ 16.07 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have d1l : 0 ≤ x1 - 4 := by linarith
  have d1u : x1 - 4 ≤ 0.004001 := by linarith
  have d2l : 0 ≤ x2 - 4 := by linarith
  have d2u : x2 - 4 ≤ 0.004001 := by linarith
  have d3l : 0 ≤ x3 - 4 := by linarith
  have d3u : x3 - 4 ≤ 0.004001 := by linarith
  have d4l : 0 ≤ x4 - 4 := by linarith
  have d4u : x4 - 4 ≤ 0.004001 := by linarith
  have d5l : 0 ≤ x5 - 4 := by linarith
  have d5u : x5 - 4 ≤ 0.004001 := by linarith
  have d6l : 0 ≤ x6 - 4 := by linarith
  have d6u : x6 - 4 ≤ 0.004001 := by linarith
  have p14 := g4d_prod_bounds d1l d1u d4l d4u
  have p24 := g4d_prod_bounds d2l d2u d4l d4u
  have p25 := g4d_prod_bounds d2l d2u d5l d5u
  have p26 := g4d_prod_bounds d2l d2u d6l d6u
  have p34 := g4d_prod_bounds d3l d3u d4l d4u
  have p35 := g4d_prod_bounds d3l d3u d5l d5u
  have p36 := g4d_prod_bounds d3l d3u d6l d6u
  have p44 := g4d_prod_bounds d4l d4u d4l d4u
  have p45 := g4d_prod_bounds d4l d4u d5l d5u
  have p46 := g4d_prod_bounds d4l d4u d6l d6u
  have hexp : g4dDX1 x1 x2 x3 x4 x5 x6
      = 16 + 4*(x6 - 4) + 4*(x5 - 4) + 4*(x3 - 4) + 4*(x2 - 4) + -8*(x1 - 4)
        + 1*((x4 - 4)*(x6 - 4)) + 1*((x4 - 4)*(x5 - 4)) + -1*((x4 - 4)*(x4 - 4))
        + 1*((x3 - 4)*(x6 - 4)) + -1*((x3 - 4)*(x5 - 4)) + 1*((x3 - 4)*(x4 - 4))
        + -1*((x2 - 4)*(x6 - 4)) + 1*((x2 - 4)*(x5 - 4)) + 1*((x2 - 4)*(x4 - 4))
        + -2*((x1 - 4)*(x4 - 4)) := by
    unfold g4dDX1; ring
  constructor <;> rw [hexp] <;>
    linarith only [d1l, d1u, d2l, d2u, d3l, d3u, d5l, d5u, d6l, d6u,
      p14.1, p14.2, p24.1, p24.2, p25.1, p25.2, p26.1, p26.2, p34.1, p34.2,
      p35.1, p35.2, p36.1, p36.2, p44.1, p44.2, p45.1, p45.2, p46.1, p46.2]

theorem g4d_DX2_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    15.965 ≤ g4dDX2 x1 x2 x3 x4 x5 x6 ∧ g4dDX2 x1 x2 x3 x4 x5 x6 ≤ 16.07 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have d1l : 0 ≤ x1 - 4 := by linarith
  have d1u : x1 - 4 ≤ 0.004001 := by linarith
  have d2l : 0 ≤ x2 - 4 := by linarith
  have d2u : x2 - 4 ≤ 0.004001 := by linarith
  have d3l : 0 ≤ x3 - 4 := by linarith
  have d3u : x3 - 4 ≤ 0.004001 := by linarith
  have d4l : 0 ≤ x4 - 4 := by linarith
  have d4u : x4 - 4 ≤ 0.004001 := by linarith
  have d5l : 0 ≤ x5 - 4 := by linarith
  have d5u : x5 - 4 ≤ 0.004001 := by linarith
  have d6l : 0 ≤ x6 - 4 := by linarith
  have d6u : x6 - 4 ≤ 0.004001 := by linarith
  have p14 := g4d_prod_bounds d1l d1u d4l d4u
  have p15 := g4d_prod_bounds d1l d1u d5l d5u
  have p16 := g4d_prod_bounds d1l d1u d6l d6u
  have p25 := g4d_prod_bounds d2l d2u d5l d5u
  have p34 := g4d_prod_bounds d3l d3u d4l d4u
  have p35 := g4d_prod_bounds d3l d3u d5l d5u
  have p36 := g4d_prod_bounds d3l d3u d6l d6u
  have p45 := g4d_prod_bounds d4l d4u d5l d5u
  have p55 := g4d_prod_bounds d5l d5u d5l d5u
  have p56 := g4d_prod_bounds d5l d5u d6l d6u
  have hexp : g4dDX2 x1 x2 x3 x4 x5 x6
      = 16 + 4*(x6 - 4) + 4*(x4 - 4) + 4*(x3 - 4) + -8*(x2 - 4) + 4*(x1 - 4)
        + 1*((x5 - 4)*(x6 - 4)) + -1*((x5 - 4)*(x5 - 4)) + 1*((x4 - 4)*(x5 - 4))
        + 1*((x3 - 4)*(x6 - 4)) + 1*((x3 - 4)*(x5 - 4)) + -1*((x3 - 4)*(x4 - 4))
        + -2*((x2 - 4)*(x5 - 4)) + -1*((x1 - 4)*(x6 - 4)) + 1*((x1 - 4)*(x5 - 4))
        + 1*((x1 - 4)*(x4 - 4)) := by
    unfold g4dDX2; ring
  constructor <;> rw [hexp] <;>
    linarith only [d1l, d1u, d2l, d2u, d3l, d3u, d4l, d4u, d6l, d6u,
      p14.1, p14.2, p15.1, p15.2, p16.1, p16.2, p25.1, p25.2, p34.1, p34.2,
      p35.1, p35.2, p36.1, p36.2, p45.1, p45.2, p55.1, p55.2, p56.1, p56.2]

theorem g4d_DX3_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    15.965 ≤ g4dDX3 x1 x2 x3 x4 x5 x6 ∧ g4dDX3 x1 x2 x3 x4 x5 x6 ≤ 16.07 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have d1l : 0 ≤ x1 - 4 := by linarith
  have d1u : x1 - 4 ≤ 0.004001 := by linarith
  have d2l : 0 ≤ x2 - 4 := by linarith
  have d2u : x2 - 4 ≤ 0.004001 := by linarith
  have d3l : 0 ≤ x3 - 4 := by linarith
  have d3u : x3 - 4 ≤ 0.004001 := by linarith
  have d4l : 0 ≤ x4 - 4 := by linarith
  have d4u : x4 - 4 ≤ 0.004001 := by linarith
  have d5l : 0 ≤ x5 - 4 := by linarith
  have d5u : x5 - 4 ≤ 0.004001 := by linarith
  have d6l : 0 ≤ x6 - 4 := by linarith
  have d6u : x6 - 4 ≤ 0.004001 := by linarith
  have p14 := g4d_prod_bounds d1l d1u d4l d4u
  have p15 := g4d_prod_bounds d1l d1u d5l d5u
  have p16 := g4d_prod_bounds d1l d1u d6l d6u
  have p24 := g4d_prod_bounds d2l d2u d4l d4u
  have p25 := g4d_prod_bounds d2l d2u d5l d5u
  have p26 := g4d_prod_bounds d2l d2u d6l d6u
  have p36 := g4d_prod_bounds d3l d3u d6l d6u
  have p46 := g4d_prod_bounds d4l d4u d6l d6u
  have p56 := g4d_prod_bounds d5l d5u d6l d6u
  have p66 := g4d_prod_bounds d6l d6u d6l d6u
  have hexp : g4dDX3 x1 x2 x3 x4 x5 x6
      = 16 + 4*(x5 - 4) + 4*(x4 - 4) + -8*(x3 - 4) + 4*(x2 - 4) + 4*(x1 - 4)
        + -1*((x6 - 4)*(x6 - 4)) + 1*((x5 - 4)*(x6 - 4)) + 1*((x4 - 4)*(x6 - 4))
        + -2*((x3 - 4)*(x6 - 4)) + 1*((x2 - 4)*(x6 - 4)) + 1*((x2 - 4)*(x5 - 4))
        + -1*((x2 - 4)*(x4 - 4)) + 1*((x1 - 4)*(x6 - 4)) + -1*((x1 - 4)*(x5 - 4))
        + 1*((x1 - 4)*(x4 - 4)) := by
    unfold g4dDX3; ring
  constructor <;> rw [hexp] <;>
    linarith only [d1l, d1u, d2l, d2u, d3l, d3u, d4l, d4u, d5l, d5u,
      p14.1, p14.2, p15.1, p15.2, p16.1, p16.2, p24.1, p24.2, p25.1, p25.2,
      p26.1, p26.2, p36.1, p36.2, p46.1, p46.2, p56.1, p56.2, p66.1, p66.2]

theorem g4d_DX6_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    15.965 ≤ g4dDX6 x1 x2 x3 x4 x5 x6 ∧ g4dDX6 x1 x2 x3 x4 x5 x6 ≤ 16.07 := by
  obtain ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩ := hb
  have d1l : 0 ≤ x1 - 4 := by linarith
  have d1u : x1 - 4 ≤ 0.004001 := by linarith
  have d2l : 0 ≤ x2 - 4 := by linarith
  have d2u : x2 - 4 ≤ 0.004001 := by linarith
  have d3l : 0 ≤ x3 - 4 := by linarith
  have d3u : x3 - 4 ≤ 0.004001 := by linarith
  have d4l : 0 ≤ x4 - 4 := by linarith
  have d4u : x4 - 4 ≤ 0.004001 := by linarith
  have d5l : 0 ≤ x5 - 4 := by linarith
  have d5u : x5 - 4 ≤ 0.004001 := by linarith
  have d6l : 0 ≤ x6 - 4 := by linarith
  have d6u : x6 - 4 ≤ 0.004001 := by linarith
  have p12 := g4d_prod_bounds d1l d1u d2l d2u
  have p13 := g4d_prod_bounds d1l d1u d3l d3u
  have p14 := g4d_prod_bounds d1l d1u d4l d4u
  have p23 := g4d_prod_bounds d2l d2u d3l d3u
  have p25 := g4d_prod_bounds d2l d2u d5l d5u
  have p33 := g4d_prod_bounds d3l d3u d3l d3u
  have p34 := g4d_prod_bounds d3l d3u d4l d4u
  have p35 := g4d_prod_bounds d3l d3u d5l d5u
  have p36 := g4d_prod_bounds d3l d3u d6l d6u
  have p45 := g4d_prod_bounds d4l d4u d5l d5u
  have hexp : g4dDX6 x1 x2 x3 x4 x5 x6
      = 16 + -8*(x6 - 4) + 4*(x5 - 4) + 4*(x4 - 4) + 4*(x2 - 4) + 4*(x1 - 4)
        + -1*((x4 - 4)*(x5 - 4)) + -2*((x3 - 4)*(x6 - 4)) + 1*((x3 - 4)*(x5 - 4))
        + 1*((x3 - 4)*(x4 - 4)) + -1*((x3 - 4)*(x3 - 4)) + 1*((x2 - 4)*(x5 - 4))
        + 1*((x2 - 4)*(x3 - 4)) + 1*((x1 - 4)*(x4 - 4)) + 1*((x1 - 4)*(x3 - 4))
        + -1*((x1 - 4)*(x2 - 4)) := by
    unfold g4dDX6; ring
  constructor <;> rw [hexp] <;>
    linarith only [d1l, d1u, d2l, d2u, d4l, d4u, d5l, d5u, d6l, d6u,
      p12.1, p12.2, p13.1, p13.2, p14.1, p14.2, p23.1, p23.2, p25.1, p25.2,
      p33.1, p33.2, p34.1, p34.2, p35.1, p35.2, p36.1, p36.2, p45.1, p45.2]

private theorem g4d_upsX_box_bounds {a b c : ℝ}
    (ha : 4 ≤ a ∧ a ≤ 4.004001) (hb : 4 ≤ b ∧ b ≤ 4.004001) (hc : 4 ≤ c ∧ c ≤ 4.004001) :
    47.999 ≤ upsX a b c ∧ upsX a b c ≤ 48.1 := by
  have dal : 0 ≤ a - 4 := by linarith
  have dau : a - 4 ≤ 0.004001 := by linarith
  have dbl : 0 ≤ b - 4 := by linarith
  have dbu : b - 4 ≤ 0.004001 := by linarith
  have dcl : 0 ≤ c - 4 := by linarith
  have dcu : c - 4 ≤ 0.004001 := by linarith
  have paa := g4d_prod_bounds dal dau dal dau
  have pbb := g4d_prod_bounds dbl dbu dbl dbu
  have pcc := g4d_prod_bounds dcl dcu dcl dcu
  have pab := g4d_prod_bounds dal dau dbl dbu
  have pac := g4d_prod_bounds dal dau dcl dcu
  have pbc := g4d_prod_bounds dbl dbu dcl dcu
  have hexp : upsX a b c
      = 48 + 8*(c - 4) + 8*(b - 4) + 8*(a - 4)
        + -1*((c - 4)*(c - 4)) + 2*((b - 4)*(c - 4)) + -1*((b - 4)*(b - 4))
        + 2*((a - 4)*(c - 4)) + 2*((a - 4)*(b - 4)) + -1*((a - 4)*(a - 4)) := by
    unfold upsX; ring
  constructor <;> rw [hexp] <;>
    linarith only [dal, dau, dbl, dbu, dcl, dcu,
      paa.1, paa.2, pbb.1, pbb.2, pcc.1, pcc.2, pab.1, pab.2, pac.1, pac.2, pbc.1, pbc.2]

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
  constructor <;> linarith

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
    rw [sq]; exact mul_le_mul hd4lo hd4lo (by norm_num) (by linarith)
  have hd4sq_hi : deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 ≤ 16.07 * 16.07 := by
    rw [sq]; exact mul_le_mul hd4hi hd4hi (by linarith) (by norm_num)
  constructor
  · apply Real.le_sqrt_of_sq_le
    have hprod : 47.999 * 47.999 ≤ upsX x1 x2 x6 * upsX x1 x3 x5 :=
      mul_le_mul hu1lo hu3lo (by norm_num) (by linarith)
    linarith
  · rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 45.38)]
    have hprod : upsX x1 x2 x6 * upsX x1 x3 x5 ≤ 48.1 * 48.1 :=
      mul_le_mul hu1hi hu3hi (by linarith) (by norm_num)
    linarith

/-- A crude two-sided enclosure of `Δ` itself (only the `x₁`-slot `L`-term
needs it).  Derived from `A² = 4x₁Δ`. -/
theorem g4d_deltaX_bounds {x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : g4dInBox x1 x2 x3 x4 x5 x6) :
    127.67 ≤ deltaX x1 x2 x3 x4 x5 x6 ∧ deltaX x1 x2 x3 x4 x5 x6 ≤ 128.71 := by
  obtain ⟨hAlo, hAhi⟩ := g4d_A_bounds hb
  obtain ⟨h1, h1', -⟩ := hb
  have hpr : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 = Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ^ 2 :=
    (Real.sq_sqrt (Real.sqrt_pos.mp (by linarith)).le).symm
  have hAsq_lo : 45.22 * 45.22 ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
    rw [hpr, sq]; exact mul_le_mul hAlo hAlo (by norm_num) (by linarith)
  have hAsq_hi : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 ≤ 45.38 * 45.38 := by
    rw [hpr, sq]; exact mul_le_mul hAhi hAhi (by linarith) (by norm_num)
  have hx4pos : (0 : ℝ) < 4 * x1 := by linarith
  have hrepr : deltaX x1 x2 x3 x4 x5 x6 = (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) / (4 * x1) := by
    field_simp
  constructor
  · rw [hrepr, le_div_iff₀ hx4pos]
    have hmul : 127.67 * (4 * x1) ≤ 127.67 * (4 * 4.004001) := by linarith
    linarith
  · rw [hrepr, div_le_iff₀ hx4pos]
    have hmul : 128.71 * (4 * 4) ≤ 128.71 * (4 * x1) := by linarith
    linarith

end Kepler.Text
