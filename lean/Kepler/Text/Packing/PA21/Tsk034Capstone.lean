/-
Cohesive submodule `Kepler.Text.Packing.PA21.Tsk034Capstone` (split from `PackingAuto21`).
-/
module

public import Kepler.Text.Packing.PA21.Mcell2VolSol

@[expose] public section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Matrix

/-! ## `TSKAJXY034W2`: 3-cell branch (`p21h_cell3_branch`) -/

namespace TSKAJXY034W2

private theorem p21h_radv_sqrt (u0 u1 u2 : V3)
    (haff : ¬ affineDependent ({u0, u1, u2} : Set V3))
    (hnp : ∀ t : ℝ, (u2 - u0 : V3) ≠ t • (u1 - u0))
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) :
    radV ({u0, u1, u2} : Set V3) =
      Real.sqrt ((dist u0 u1 * dist u0 u1) * (dist u0 u2 * dist u0 u2)
          * (dist u1 u2 * dist u1 u2)
        / upsX (dist u0 u1 * dist u0 u1) (dist u0 u2 * dist u0 u2)
          (dist u1 u2 * dist u1 u2)) := by
  have _ := h02
  have hexpI : ∀ (r s : ℝ) (x y : V3),
      inner ℝ (r • x + s • y) (r • x + s • y)
        = r * r * inner ℝ x x + 2 * r * s * inner ℝ x y + s * s * inner ℝ y y := fun r s x y => by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm y x]; ring
  set gaa := inner ℝ (u1 - u0) (u1 - u0)
  set gbb := inner ℝ (u2 - u0) (u2 - u0)
  set gab := inner ℝ (u1 - u0) (u2 - u0)
  set gde := gaa * gbb - gab * gab
  have dA : gaa = dist u0 u1 * dist u0 u1 := by
    rw [show gaa = ‖u1 - u0‖ ^ 2 from real_inner_self_eq_norm_sq _, dist_eq_norm, norm_sub_rev, sq]
  have dB : gbb = dist u0 u2 * dist u0 u2 := by
    rw [show gbb = ‖u2 - u0‖ ^ 2 from real_inner_self_eq_norm_sq _, dist_eq_norm, norm_sub_rev, sq]
  have hCc : dist u1 u2 * dist u1 u2 = gaa + gbb - 2 * gab := by
    rw [dist_eq_norm, ← sq, show u1 - u2 = (u1 - u0) - (u2 - u0) by abel, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; ring
  have hApos : 0 < gaa := dA ▸ mul_pos (dist_pos.2 h01) (dist_pos.2 h01)
  have hDpos : 0 < gde := by
    have hpos : 0 < ‖(u2 - u0 : V3) - (gab / gaa) • (u1 - u0)‖ ^ 2 :=
      sq_pos_iff.2 (norm_ne_zero_iff.mpr fun hz => hnp (gab / gaa) (sub_eq_zero.mp hz))
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (u1 - u0) (u2 - u0),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      real_inner_smul_left, real_inner_smul_right] at hpos
    have hexp : gbb - 2 * (gab / gaa * gab) + (gab / gaa) * ((gab / gaa) * gaa) = gde / gaa := by
      simp only [gde]; field_simp [hApos.ne']; ring
    rw [hexp] at hpos
    exact (div_pos_iff_of_pos_right hApos).mp hpos
  have hDne : gde ≠ 0 := hDpos.ne'
  set al := gbb * (gaa - gab) / (2 * gde)
  set be := gaa * (gbb - gab) / (2 * gde)
  have k1 : 2 * (gaa * al + gab * be) = gaa := by simp only [al, be]; field_simp [hDne]; simp only [gde]; ring
  have k2 : 2 * (gab * al + gbb * be) = gbb := by simp only [al, be]; field_simp [hDne]; simp only [gde]; ring
  set q : V3 := (al • (u1 - u0) + be • (u2 - u0)) +ᵥ u0
  have hdir : al • (u1 - u0) + be • (u2 - u0) ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3)).direction := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (show u0 ∈ ({u0, u1, u2} : Set V3) by simp)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u1, by simp, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u2, by simp, rfl⟩))
  have hqmem : q ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ _ (by simp))
  have hx0 : q - u0 = al • (u1 - u0) + be • (u2 - u0) := by simp only [q, vadd_eq_add]; abel
  have hx1 : q - u1 = (al - 1) • (u1 - u0) + be • (u2 - u0) := by simp only [q, vadd_eq_add]; module
  have hx2 : q - u2 = al • (u1 - u0) + (be - 1) • (u2 - u0) := by simp only [q, vadd_eq_add]; module
  have n0 : ‖q - u0‖ ^ 2 = al * (gaa * al + gab * be) + be * (gab * al + gbb * be) := by
    rw [hx0, ← real_inner_self_eq_norm_sq, hexpI]; ring
  have n1 : ‖q - u1‖ ^ 2 = ‖q - u0‖ ^ 2 := by
    rw [hx1, ← real_inner_self_eq_norm_sq, hexpI, n0]; linarith [k1]
  have n2 : ‖q - u2‖ ^ 2 = ‖q - u0‖ ^ 2 := by
    rw [hx2, ← real_inner_self_eq_norm_sq, hexpI, n0]; linarith [k2]
  have hcd : ∃ c : ℝ, ∀ w ∈ ({u0, u1, u2} : Set V3), dist q w = c :=
    ⟨dist q u0, fun w hw => by
      rcases hw with rfl | rfl | rfl
      · rfl
      · exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp only [dist_eq_norm, n1])
      · exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp only [dist_eq_norm, n2])⟩
  have hR := OAPVION2_concl ({u0, u1, u2} : Set V3) haff u0 (by simp)
  rw [← OAPVION3_concl _ haff q hqmem hcd, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)] at hR
  rw [hR]; congr 1
  rw [← dA, ← dB, hCc, show upsX gaa gbb (gaa + gbb - 2 * gab) = 4 * gde by simp only [upsX, gde]; ring,
    n0]; simp only [al, be]; field_simp [hDne]; simp only [gde]; ring

private theorem list4_eq {ul : List V3} (h : ul.length = 4) : ∃ a b c d, ul = [a, b, c, d] := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp_all

theorem p21h_cell3_branch {V X : Set V3} (hs : saturated V) (hp : Packing V)
    (hc3 : cell3_from_ineq)
    {ul : List V3} (hb : barV V 3 ul) {i : ℕ} (hi : i = 3)
    (hX : X = mcell i V ul) : gammaX V X lmfun ≥ 0 := by
  by_cases hnull : nullSet X
  · exact TSKAJXY034W1.p21g_null_branch hnull
  · have hX3 : X = mcell 3 V ul := hi ▸ hX
    have hne3 : mcell 3 V ul ≠ ∅ := hX3 ▸ TSKAJXY034W1.p21g_ne_empty hnull
    change (if hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul then
      convexHull ℝ (((truncateSimplex 2 ul).toFinset : Set V3) ∪ {mxi V ul}) else (∅ : Set V3)) ≠ ∅ at hne3
    split_ifs at hne3 with hcond
    · obtain ⟨u0, u1, u2, u3, rfl⟩ := list4_eq hb.1
      have hT2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
        (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
      rw [hT2] at hcond
      have hbar2 : barV V 2 [u0, u1, u2] := hT2 ▸ TRUNCATE_SIMPLEX_BARV V 2 3 _ hb (by omega)
      have hsettri : ({u0, u1, u2} : Set V3) = ([u0, u1, u2].toFinset : Set V3) := by ext x; simp
      have haff3 : ¬ affineDependent ({u0, u1, u2} : Set V3) :=
        hsettri ▸ BARV_AFFINE_INDEPENDENT V [u0, u1, u2] 2 hp hbar2
      obtain ⟨h01, h02, -, h12, -⟩ := TSKAJXY034W1.p21g_barV_distinct hb
      have hLI : LinearIndepOn ℝ id ({u1 - u0, u2 - u0} : Set V3) := by
        have hAI : AffineIndependent ℝ (fun x : ({u0, u1, u2} : Set V3) => (x : V3)) :=
          not_not.mp haff3
        rw [affineIndependent_set_iff_linearIndependent_vsub (k := ℝ)
          (show u0 ∈ ({u0, u1, u2} : Set V3) by simp),
          show ({u0, u1, u2} : Set V3) \ {u0} = {u1, u2} by
            ext z; by_cases hz : z = u0 <;> simp [hz, h01, h02],
          Set.image_insert_eq, Set.image_singleton] at hAI
        exact hAI
      have hnp : ∀ t : ℝ, (u2 - u0 : V3) ≠ t • (u1 - u0) := fun t ht => by
        rcases eq_or_ne t 0 with rfl | ht0
        · rw [zero_smul, sub_eq_zero] at ht; exact h02 ht.symm
        · have hns : (u1 - u0 : V3) ∉ Submodule.span ℝ ({u2 - u0} : Set V3) :=
            ((linearIndepOn_id_insert (fun hmem => h12 (by
              have he : u1 - u0 = u2 - u0 := Set.mem_singleton_iff.mp hmem
              linear_combination (norm := abel) he))).mp hLI).2
          exact hns (Submodule.mem_span_singleton.mpr ⟨t⁻¹, by
            rw [ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩)
      have heta : eta_y (dist u1 u2) (dist u0 u2) (dist u0 u1) = hl [u0, u1, u2] := by
        have hu : upsX (dist u1 u2 * dist u1 u2) (dist u0 u2 * dist u0 u2) (dist u0 u1 * dist u0 u1) =
            upsX (dist u0 u1 * dist u0 u1) (dist u0 u2 * dist u0 u2) (dist u1 u2 * dist u1 u2) := by
          unfold upsX; ring
        have hcore := p21h_radv_sqrt u0 u1 u2 haff3 hnp h01 h02
        change Real.sqrt (_ / _) = radV ([u0, u1, u2].toFinset : Set V3)
        rw [← hsettri, hcore, hu]; exact congrArg Real.sqrt (by ring)
      have hup : ∀ a b : V3, a ∈ ({u0, u1, u2} : Set V3) → b ∈ ({u0, u1, u2} : Set V3) →
          dist a b ≤ 2 * Real.sqrt 2 := fun a b ha hbb => by
        have hcc : ∀ w ∈ ({u0, u1, u2} : Set V3),
            dist (circumcenter ({u0, u1, u2} : Set V3)) w = hl [u0, u1, u2] := fun w hw => by
          rw [hl, ← hsettri]; exact (OAPVION2 ({u0, u1, u2} : Set V3) haff3 w hw).symm
        have ht := dist_triangle a (circumcenter ({u0, u1, u2} : Set V3)) b
        rw [dist_comm a (circumcenter _), hcc a ha, hcc b hbb] at ht; linarith [hcond.1]
      have hmem : ({u0, u1, u2} : Set V3) ⊆ V :=
        hsettri ▸ (hbar2.2 _ ⟨⟨[], rfl⟩, by simp⟩).2.1
      have hgam := gammaX_gamma3f V X [u0, u1, u2, u3] u0 u1 u2 u3 (dist u1 u2)
        (dist u0 u2) (dist u0 u1) hs hp hb hX3 hnull rfl rfl rfl rfl
      rw [hgam.2.2.2.2.2.2.2]
      exact hc3 (dist u1 u2) (dist u0 u2) (dist u0 u1)
        (Packing.dist_ge_two hp (hmem (by simp)) (hmem (by simp)) h12)
        (Packing.dist_ge_two hp (hmem (by simp)) (hmem (by simp)) h02)
        (Packing.dist_ge_two hp (hmem (by simp)) (hmem (by simp)) h01)
        (hup u1 u2 (by simp) (by simp)) (hup u0 u2 (by simp) (by simp))
        (hup u0 u1 (by simp) (by simp)) (heta ▸ hcond.1)
    · exact absurd rfl hne3

end TSKAJXY034W2

/-! ## `TSKAJXY034W3`: 4-cell leaf & y-space symmetry kit -/

namespace TSKAJXY034W3

def cell4_from_ineq : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    2 ≤ y1 → y1 ≤ Real.sqrt 8 → 2 ≤ y2 → y2 ≤ Real.sqrt 8 →
    2 ≤ y3 → y3 ≤ Real.sqrt 8 → 2 ≤ y4 → y4 ≤ Real.sqrt 8 →
    2 ≤ y5 → y5 ≤ Real.sqrt 8 → 2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    ¬ criticalEdgeY y1 → ¬ criticalEdgeY y2 → ¬ criticalEdgeY y3 →
    ¬ criticalEdgeY y4 → ¬ criticalEdgeY y5 → ¬ criticalEdgeY y6 →
    0 < deltaY y1 y2 y3 y4 y5 y6 →
    rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 2 →
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun

theorem p21i_derived4 (y1 y2 y3 y4 y5 y6 : ℝ) (h4 : cell4_from_ineq)
    (Hant : (2 ≤ y1 ∧ y1 ≤ Real.sqrt 8) ∧ (2 ≤ y2 ∧ y2 ≤ Real.sqrt 8) ∧
      (2 ≤ y3 ∧ y3 ≤ Real.sqrt 8) ∧ (2 ≤ y4 ∧ y4 ≤ Real.sqrt 8) ∧
      (2 ≤ y5 ∧ y5 ≤ Real.sqrt 8) ∧ (2 ≤ y6 ∧ y6 ≤ Real.sqrt 8) ∧
      ¬ criticalEdgeY y1 ∧ ¬ criticalEdgeY y2 ∧ ¬ criticalEdgeY y3 ∧
      ¬ criticalEdgeY y4 ∧ ¬ criticalEdgeY y5 ∧ ¬ criticalEdgeY y6 ∧
      0 < deltaY y1 y2 y3 y4 y5 y6 ∧
      rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 2) :
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  obtain ⟨b1, b2, b3, b4, b5, b6, nc1, nc2, nc3, nc4, nc5, nc6, hd, hr⟩ := Hant
  exact h4 y1 y2 y3 y4 y5 y6 b1.1 b1.2 b2.1 b2.2 b3.1 b3.2 b4.1 b4.2 b5.1
    b5.2 b6.1 b6.2 nc1 nc2 nc3 nc4 nc5 nc6 hd hr

private theorem p21i_not_critEdgeY_dichotomy {y : ℝ} (hnc : ¬ criticalEdgeY y) :
    y ≤ 2 * hminus ∨ 2 * hplus ≤ y := by
  by_cases h : 2 * hminus ≤ y
  · exact Or.inr (le_of_not_ge fun h2 => hnc ⟨h, h2⟩)
  · exact Or.inl (le_of_not_ge h)

private theorem p21i_deltaX_sym12 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x2 x1 x3 x5 x4 x6 := by unfold deltaX; ring

private theorem p21i_deltaX_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := by unfold deltaX; ring

private theorem p21i_deltaX_sym03 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x5 x4 x3 x2 x1 x6 := by unfold deltaX; ring

private theorem p21i_deltaX_sym26 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x6 x5 x4 x3 x2 := by unfold deltaX; ring

private theorem p21i_deltaX4_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x3 x2 x4 x6 x5 := by unfold deltaX4; ring

private theorem p21i_deltaX4_sym26 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x6 x5 x4 x3 x2 := by unfold deltaX4; ring

private theorem p21i_rad2X_sym12 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rad2X x1 x2 x3 x4 x5 x6 = rad2X x2 x1 x3 x5 x4 x6 := by
  unfold rad2X; rw [p21i_deltaX_sym12, show rhoX x1 x2 x3 x4 x5 x6 = rhoX x2 x1 x3 x5 x4 x6 by unfold rhoX; ring]

private theorem p21i_rad2X_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rad2X x1 x2 x3 x4 x5 x6 = rad2X x1 x3 x2 x4 x6 x5 := by
  unfold rad2X; rw [p21i_deltaX_sym23, show rhoX x1 x2 x3 x4 x5 x6 = rhoX x1 x3 x2 x4 x6 x5 by unfold rhoX; ring]

private theorem p21i_rad2X_sym03 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rad2X x1 x2 x3 x4 x5 x6 = rad2X x5 x4 x3 x2 x1 x6 := by
  unfold rad2X; rw [p21i_deltaX_sym03, show rhoX x1 x2 x3 x4 x5 x6 = rhoX x5 x4 x3 x2 x1 x6 by unfold rhoX; ring]

private theorem p21i_dihY_symA (a b c d e g : ℝ) : dihY a b c d e g = dihY a c b d g e := by
  unfold dihY dihXf; rw [p21i_deltaX_sym23, p21i_deltaX4_sym23]

private theorem p21i_dihY_symB (a b c d e g : ℝ) : dihY a b c d e g = dihY a g e d c b := by
  unfold dihY dihXf; rw [p21i_deltaX_sym26, p21i_deltaX4_sym26]

private theorem p21i_dihY_symC (a b c d e g : ℝ) : dihY a b c d e g = dihY a e g d b c :=
  (p21i_dihY_symB a b c d e g).trans (p21i_dihY_symA a g e d c b)

private theorem p21i_gamma4fgcy_sym12 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 f = gamma4fgcy y2 y1 y3 y5 y4 y6 f := by
  have hS : solY y2 y1 y3 y5 y4 y6 + solY y2 y4 y6 y5 y1 y3 +
      solY y5 y4 y3 y2 y1 y6 + solY y5 y1 y6 y2 y4 y3 =
    solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3 := by
    unfold solY
    rw [p21i_dihY_symA y2 y1 y3 y5 y4 y6, p21i_dihY_symA y1 y3 y2 y4 y6 y5,
      p21i_dihY_symA y3 y2 y1 y6 y5 y4, p21i_dihY_symA y2 y4 y6 y5 y1 y3,
      p21i_dihY_symA y4 y6 y2 y1 y3 y5, p21i_dihY_symB y6 y2 y4 y3 y5 y1,
      p21i_dihY_symA y5 y4 y3 y2 y1 y6, p21i_dihY_symA y4 y3 y5 y1 y6 y2,
      p21i_dihY_symA y3 y5 y4 y6 y2 y1, p21i_dihY_symA y5 y1 y6 y2 y4 y3,
      p21i_dihY_symA y1 y6 y5 y4 y3 y2, p21i_dihY_symB y6 y5 y1 y3 y2 y4]; ring
  unfold gamma4fgcy volY volXf vol4f
  rw [p21i_deltaX_sym12, hS, p21i_dihY_symA y1 y2 y3 y4 y5 y6, p21i_dihY_symA y2 y3 y1 y5 y6 y4,
    p21i_dihY_symA y3 y1 y2 y6 y4 y5, p21i_dihY_symB y4 y3 y5 y1 y6 y2,
    p21i_dihY_symB y5 y1 y6 y2 y4 y3, p21i_dihY_symB y6 y1 y5 y3 y4 y2]; ring

private theorem p21i_gamma4fgcy_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 f = gamma4fgcy y1 y3 y2 y4 y6 y5 f := by
  have hS : solY y1 y3 y2 y4 y6 y5 + solY y1 y6 y5 y4 y3 y2 +
      solY y4 y6 y2 y1 y3 y5 + solY y4 y3 y5 y1 y6 y2 =
    solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3 := by
    unfold solY
    rw [p21i_dihY_symA y1 y3 y2 y4 y6 y5, p21i_dihY_symA y3 y2 y1 y6 y5 y4,
      p21i_dihY_symA y2 y1 y3 y5 y4 y6, p21i_dihY_symA y1 y6 y5 y4 y3 y2,
      p21i_dihY_symA y6 y5 y1 y3 y2 y4, p21i_dihY_symA y5 y1 y6 y2 y4 y3,
      p21i_dihY_symA y4 y6 y2 y1 y3 y5, p21i_dihY_symA y6 y2 y4 y3 y5 y1,
      p21i_dihY_symA y2 y4 y6 y5 y1 y3, p21i_dihY_symA y4 y3 y5 y1 y6 y2,
      p21i_dihY_symA y3 y5 y4 y6 y2 y1, p21i_dihY_symA y5 y4 y3 y2 y1 y6]; ring
  unfold gamma4fgcy volY volXf vol4f
  rw [p21i_deltaX_sym23, hS, p21i_dihY_symA y1 y2 y3 y4 y5 y6, p21i_dihY_symA y2 y3 y1 y5 y6 y4,
    p21i_dihY_symA y3 y1 y2 y6 y4 y5, p21i_dihY_symB y4 y3 y5 y1 y6 y2]; ring

private theorem p21i_gamma4fgcy_sym03 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 f = gamma4fgcy y5 y4 y3 y2 y1 y6 f := by
  have hS : solY y5 y4 y3 y2 y1 y6 + solY y5 y1 y6 y2 y4 y3 +
      solY y2 y1 y3 y5 y4 y6 + solY y2 y4 y6 y5 y1 y3 =
    solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3 := by
    unfold solY
    rw [p21i_dihY_symA y5 y4 y3 y2 y1 y6, p21i_dihY_symA y4 y3 y5 y1 y6 y2,
      p21i_dihY_symA y3 y5 y4 y6 y2 y1, p21i_dihY_symA y5 y1 y6 y2 y4 y3,
      p21i_dihY_symA y1 y6 y5 y4 y3 y2, p21i_dihY_symA y6 y5 y1 y3 y2 y4,
      p21i_dihY_symA y2 y1 y3 y5 y4 y6, p21i_dihY_symA y1 y3 y2 y4 y6 y5,
      p21i_dihY_symA y3 y2 y1 y6 y5 y4, p21i_dihY_symA y2 y4 y6 y5 y1 y3,
      p21i_dihY_symA y4 y6 y2 y1 y3 y5, p21i_dihY_symA y6 y2 y4 y3 y5 y1]; ring
  unfold gamma4fgcy volY volXf vol4f
  rw [p21i_deltaX_sym03, hS, p21i_dihY_symC y1 y2 y3 y4 y5 y6, p21i_dihY_symB y3 y1 y2 y6 y4 y5,
    p21i_dihY_symC y5 y1 y6 y2 y4 y3, p21i_dihY_symA y6 y1 y5 y3 y4 y2]; ring

end TSKAJXY034W3

/-! ## `TSKAJXY034W4`: Three-branch `TSKAJXY_034` assembly -/

namespace TSKAJXY034W4

theorem p21j_tskajxy034 (hyp : tsk_hyp_new)
    (h4 : TSKAJXY034W3.cell4_from_ineq) : TSKAJXY_statement_special_case := by
  intro V X hs hp hm h12 hcrit
  obtain ⟨i, ul, hX, hb⟩ := hm
  by_cases hi4 : 4 ≤ i
  · by_cases hn : nullSet X
    · exact TSKAJXY034W1.p21g_null_branch hn
    · obtain ⟨u0, u1, u2, u3, rfl⟩ := TSKAJXY034W2.list4_eq hb.1
      obtain ⟨-, hgamma⟩ := TSKAJXY034W1.p21g_cell4_split V X _ u0 u1 u2 u3 i
        (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3) (dist u1 u3)
        (dist u1 u2) hs hp hb hi4 hX hn rfl rfl rfl rfl rfl rfl rfl
      rw [hgamma]
      exact TSKAJXY034W3.p21i_derived4 _ _ _ _ _ _ h4
        (TSKAJXY034W1.p21g_cell4_antecedents hs hp hb hi4 hX hn hcrit rfl)
  · by_cases hi0 : i = 0
    · exact TSKAJXY034W1.p21g_cell0_branch hs hp hb hi0 hX
    · by_cases hi3 : i = 3
      · exact TSKAJXY034W2.p21h_cell3_branch hs hp hyp.2.1 hb hi3 hX
      · exact absurd ⟨i, ul, hb, by omega, hX⟩ h12

end TSKAJXY034W4

/-! ## `TSKAJXY034W5`: WLOG & 4-cell interval discharge -/

namespace TSKAJXY034W5

private theorem p21k_lmfun_big {y : ℝ} (h : 2 * h0 ≤ y) : lmfun (y / 2) = 0 := by
  unfold lmfun; split_ifs with hy
  · rw [le_antisymm hy (by linarith), sub_self, zero_div]
  · rfl

private theorem p21k_lmfun_small {y : ℝ} (h : y ≤ 2 * h0) : lmfun (y / 2) = lfun (y / 2) := by
  unfold lmfun; simp [show y / 2 ≤ h0 by linarith]; rfl

private theorem p21k_upsX_pos {a b c : ℝ} (h2 : 2 ≤ a) (h4 : a < 4) (h2' : 2 ≤ b)
    (h4' : b < 4) (h2'' : 2 ≤ c) (h4'' : c < 4) : 0 < upsX (a * a) (b * b) (c * c) := by
  rw [show upsX (a * a) (b * b) (c * c) = (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c) by
    unfold upsX; ring]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private theorem p21k_dihY_sqrt {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1) (h2 : 0 < x2)
    (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6) :
    dihY (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4) (Real.sqrt x5)
        (Real.sqrt x6) = dihXf x1 x2 x3 x4 x5 x6 := by
  simp only [dihY, Real.mul_self_sqrt h1.le, Real.mul_self_sqrt h2.le, Real.mul_self_sqrt h3.le,
    Real.mul_self_sqrt h4.le, Real.mul_self_sqrt h5.le, Real.mul_self_sqrt h6.le]

private theorem p21k_solY_sqrt {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1) (h2 : 0 < x2)
    (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6) :
    solY (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4) (Real.sqrt x5)
        (Real.sqrt x6) = solX x1 x2 x3 x4 x5 x6 := by
  simp only [solY, solX, p21k_dihY_sqrt h1 h2 h3 h4 h5 h6, p21k_dihY_sqrt h2 h3 h1 h5 h6 h4,
    p21k_dihY_sqrt h3 h1 h2 h6 h4 h5]

private theorem p21k_dih_bridge (x1 x2 x3 x4 x5 x6 : ℝ) (hx1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) (hd4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6
      = Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * dihXDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
  rw [mi_p21e_dih_atn x1 x2 x3 x4 x5 x6 hx1 hd]
  exact mi_p21e_dihalg x1 _ _ _ hx1 hd hd4 rfl

def p21k_euler_anchor : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    0 < x1 → 0 < upsX x1 x2 x6 → 0 < upsX x2 x3 x4 → 0 < upsX x1 x3 x5 →
    0 < eulerAX x1 x2 x3 x4 x5 x6 → 0 < deltaX x1 x2 x3 x4 x5 x6 →
    solX x1 x2 x3 x4 x5 x6 =
      Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6

def p21k_glsa_correct : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    (2.8 : ℝ) ^ 2 ≤ x1 → x1 ≤ 8 → 4 ≤ x2 → x2 ≤ 2.01 ^ 2 → 4 ≤ x3 → x3 ≤ 2.01 ^ 2 →
    (2.8 : ℝ) ^ 2 ≤ x4 → x4 ≤ 8 → 4 ≤ x5 → x5 ≤ 2.01 ^ 2 → 4 ≤ x6 → x6 ≤ 2.01 ^ 2 →
    1 / 12 - (2 * mm1 / Real.pi) *
        (solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler345XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler156XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler246XDivSqrtdelta x1 x2 x3 x4 x5 x6) +
      (8 * mm2 / Real.pi) *
        (ldih2XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih3XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih5XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih6XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6) ≥ 0 ∨
      deltaX x1 x2 x3 x4 x5 x6 < 0

private theorem p21k_gamma4fgcy_div_sqrtdelta (hE : p21k_euler_anchor)
    (x1 x2 x3 x4 x5 x6 : ℝ) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3)
    (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6)
    (hb1 : 2 * h0 ≤ Real.sqrt x1) (hb4 : 2 * h0 ≤ Real.sqrt x4)
    (hb2 : Real.sqrt x2 ≤ 2 * h0) (hb3 : Real.sqrt x3 ≤ 2 * h0)
    (hb5 : Real.sqrt x5 ≤ 2 * h0) (hb6 : Real.sqrt x6 ≤ 2 * h0)
    (hu1 : 0 < upsX x1 x2 x6) (hu2 : 0 < upsX x2 x3 x4)
    (hu3 : 0 < upsX x1 x3 x5) (hu4 : 0 < upsX x4 x5 x6)
    (he1 : 0 < eulerAX x1 x2 x3 x4 x5 x6) (he2 : 0 < eulerAX x4 x2 x6 x1 x5 x3)
    (he3 : 0 < eulerAX x5 x3 x4 x2 x6 x1) (he4 : 0 < eulerAX x6 x1 x5 x3 x4 x2)
    (hw1 : 0 < deltaX4 x5 x3 x4 x2 x6 x1) (hw2 : 0 < deltaX4 x3 x2 x1 x6 x5 x4)
    (hw3 : 0 < deltaX4 x2 x3 x1 x5 x6 x4) (hw4 : 0 < deltaX4 x6 x5 x1 x3 x2 x4)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    gamma4fgcy (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4)
        (Real.sqrt x5) (Real.sqrt x6) lmfun
      = Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) *
          (1 / 12 - (2 * mm1 / Real.pi) *
              (solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6 +
                solEuler345XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
                solEuler156XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
                solEuler246XDivSqrtdelta x1 x2 x3 x4 x5 x6) +
            (8 * mm2 / Real.pi) *
              (ldih2XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
                ldih3XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
                ldih5XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
                ldih6XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6)) := by
  have hdS2 : deltaX x6 x1 x5 x3 x4 x2 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hdS3 : deltaX x5 x3 x4 x2 x6 x1 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hdS4 : deltaX x4 x2 x6 x1 x5 x3 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hdU2 : deltaX x2 x3 x1 x5 x6 x4 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hdU3 : deltaX x3 x1 x2 x6 x4 x5 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hsolC : ∀ a b c d e g : ℝ, solX a b c d e g = solX b c a e g d := fun _ _ _ _ _ _ => by
    unfold solX; ring
  unfold gamma4fgcy volY vol4f; simp only [volXf]
  rw [Real.mul_self_sqrt h1.le, Real.mul_self_sqrt h2.le, Real.mul_self_sqrt h3.le,
    Real.mul_self_sqrt h4.le, Real.mul_self_sqrt h5.le, Real.mul_self_sqrt h6.le,
    p21k_solY_sqrt h1 h2 h3 h4 h5 h6, p21k_solY_sqrt h1 h5 h6 h4 h2 h3,
    p21k_solY_sqrt h4 h5 h3 h1 h2 h6, p21k_solY_sqrt h4 h2 h6 h1 h5 h3,
    TSKAJXY034W3.p21i_dihY_symB (Real.sqrt x5) (Real.sqrt x1) (Real.sqrt x6)
      (Real.sqrt x2) (Real.sqrt x4) (Real.sqrt x3),
    p21k_dihY_sqrt h1 h2 h3 h4 h5 h6, p21k_dihY_sqrt h2 h3 h1 h5 h6 h4,
    p21k_dihY_sqrt h3 h1 h2 h6 h4 h5, p21k_dihY_sqrt h4 h3 h5 h1 h6 h2,
    p21k_dihY_sqrt h5 h3 h4 h2 h6 h1, p21k_dihY_sqrt h6 h1 h5 h3 h4 h2,
    p21k_lmfun_big hb1, p21k_lmfun_big hb4, p21k_lmfun_small hb2, p21k_lmfun_small hb3,
    p21k_lmfun_small hb5, p21k_lmfun_small hb6]
  simp only [zero_mul, zero_add, add_zero]
  rw [hE x1 x2 x3 x4 x5 x6 h1 hu1 hu2 hu3 he1 hd,
    hsolC x1 x5 x6 x4 x2 x3, hsolC x5 x6 x1 x2 x3 x4,
    hE x6 x1 x5 x3 x4 x2 h6 (by convert hu1 using 1; unfold upsX; ring)
      (by convert hu3 using 1; unfold upsX; ring) (by convert hu4 using 1; unfold upsX; ring) he4 (hdS2 ▸ hd),
    hsolC x4 x5 x3 x1 x2 x6,
    hE x5 x3 x4 x2 x6 x1 h5 (by convert hu3 using 1; unfold upsX; ring)
      (by convert hu2 using 1; unfold upsX; ring) (by convert hu4 using 1; unfold upsX; ring) he3 (hdS3 ▸ hd),
    hE x4 x2 x6 x1 x5 x3 h4 (by convert hu2 using 1; unfold upsX; ring)
      (by convert hu1 using 1; unfold upsX; ring) (by convert hu4 using 1; unfold upsX; ring) he2 (hdS4 ▸ hd),
    p21k_dih_bridge x2 x3 x1 x5 x6 x4 h2 (hdU2 ▸ hd) hw3,
    p21k_dih_bridge x3 x1 x2 x6 x4 x5 h3 (hdU3 ▸ hd) (TSKAJXY034W3.p21i_deltaX4_sym23 _ _ _ _ _ _ ▸ hw2),
    p21k_dih_bridge x5 x3 x4 x2 x6 x1 h5 (hdS3 ▸ hd) hw1,
    p21k_dih_bridge x6 x1 x5 x3 x4 x2 h6 (hdS2 ▸ hd) (TSKAJXY034W3.p21i_deltaX4_sym23 _ _ _ _ _ _ ▸ hw4)]
  simp only [solEuler345XDivSqrtdelta, rotate5, solEuler156XDivSqrtdelta, rotate6,
    solEuler246XDivSqrtdelta, rotate4, ldih2XDivSqrtdeltaPosbranch, rotate2,
    ldih3XDivSqrtdeltaPosbranch, rotate3, ldih5XDivSqrtdeltaPosbranch,
    ldih6XDivSqrtdeltaPosbranch, ldihXDivSqrtdeltaPosbranch, hdS2, hdS3, hdS4, hdU2, hdU3]
  ring

private theorem p21k_tsk_lemma1 (hE : p21k_euler_anchor) (hg : p21k_glsa_correct)
    (bank : tsk_bank) (y1 y2 y3 y4 y5 y6 : ℝ) (ha1 : (2.8 : ℝ) ≤ y1) (ha1' : y1 ≤ Real.sqrt 8)
    (hb1 : 2 ≤ y2) (hb1' : y2 ≤ 2.01) (hc1 : 2 ≤ y3) (hc1' : y3 ≤ 2.01)
    (hd1 : (2.8 : ℝ) ≤ y4) (hd1' : y4 ≤ Real.sqrt 8)
    (he1 : 2 ≤ y5) (he1' : y5 ≤ 2.01) (hf1 : 2 ≤ y6) (hf1' : y6 ≤ 2.01)
    (hdel : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  obtain ⟨-, -, -, -, -, -, -, -, hdx4, heul⟩ := bank
  have hs8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hs8_nn : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have hs8_lt : Real.sqrt 8 < 4 := by nlinarith only [hs8, hs8_nn]
  have hp1 : 0 < y1 := by linarith only [ha1]
  have hp2 : 0 < y2 := by linarith only [hb1]
  have hp3 : 0 < y3 := by linarith only [hc1]
  have hp4 : 0 < y4 := by linarith only [hd1]
  have hp5 : 0 < y5 := by linarith only [he1]
  have hp6 : 0 < y6 := by linarith only [hf1]
  have hsq : ∀ {y : ℝ}, 0 ≤ y → Real.sqrt (y * y) = y := fun h => by
    rw [← sq]; exact Real.sqrt_sq h
  have sq1 := hsq hp1.le; have sq2 := hsq hp2.le; have sq3 := hsq hp3.le
  have sq4 := hsq hp4.le; have sq5 := hsq hp5.le; have sq6 := hsq hp6.le
  have q1 : (2.8 : ℝ) ^ 2 ≤ y1 * y1 := by nlinarith only [ha1]
  have q1' : y1 * y1 ≤ 8 := by nlinarith only [hp1, ha1', hs8, hs8_nn]
  have q2 : (4 : ℝ) ≤ y2 * y2 := by nlinarith only [hb1]
  have q2' : y2 * y2 ≤ 2.01 ^ 2 := by nlinarith only [hp2, hb1']
  have q3 : (4 : ℝ) ≤ y3 * y3 := by nlinarith only [hc1]
  have q3' : y3 * y3 ≤ 2.01 ^ 2 := by nlinarith only [hp3, hc1']
  have q4 : (2.8 : ℝ) ^ 2 ≤ y4 * y4 := by nlinarith only [hd1]
  have q4' : y4 * y4 ≤ 8 := by nlinarith only [hp4, hd1', hs8, hs8_nn]
  have q5 : (4 : ℝ) ≤ y5 * y5 := by nlinarith only [he1]
  have q5' : y5 * y5 ≤ 2.01 ^ 2 := by nlinarith only [hp5, he1']
  have q6 : (4 : ℝ) ≤ y6 * y6 := by nlinarith only [hf1]
  have q6' : y6 * y6 ≤ 2.01 ^ 2 := by nlinarith only [hp6, hf1']
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have e3 : 0 < eulerAX (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) := by
    rw [show eulerAX (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) =
      eulerAX (y4 * y4) (y3 * y3) (y5 * y5) (y1 * y1) (y6 * y6) (y2 * y2) by unfold eulerAX; ring]
    exact heul _ _ _ _ _ _ q4 q4' q3 q3' q5 q5' q1 q1' q6 q6' q2 q2'
  have e4 : 0 < eulerAX (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) := by
    rw [show eulerAX (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) =
      eulerAX (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) (y2 * y2) (y3 * y3) by unfold eulerAX; ring]
    exact heul _ _ _ _ _ _ q1 q1' q5 q5' q6 q6' q4 q4' q2 q2' q3 q3'
  obtain hgx | hgx := hg _ _ _ _ _ _ q1 q1' q2 q2' q3 q3' q4 q4' q5 q5' q6 q6'
  · have step := p21k_gamma4fgcy_div_sqrtdelta hE (y1 * y1) (y2 * y2) (y3 * y3)
      (y4 * y4) (y5 * y5) (y6 * y6) (mul_pos hp1 hp1) (mul_pos hp2 hp2) (mul_pos hp3 hp3)
      (mul_pos hp4 hp4) (mul_pos hp5 hp5) (mul_pos hp6 hp6)
      (by linarith only [sq1, ha1, h2h0]) (by linarith only [sq4, hd1, h2h0])
      (by linarith only [sq2, hb1', h2h0]) (by linarith only [sq3, hc1', h2h0])
      (by linarith only [sq5, he1', h2h0]) (by linarith only [sq6, hf1', h2h0])
      (p21k_upsX_pos (by linarith only [ha1]) (by linarith only [ha1', hs8_lt]) hb1
        (by linarith only [hb1']) hf1 (by linarith only [hf1']))
      (p21k_upsX_pos hb1 (by linarith only [hb1']) hc1 (by linarith only [hc1'])
        (by linarith only [hd1]) (by linarith only [hd1', hs8_lt]))
      (p21k_upsX_pos (by linarith only [ha1]) (by linarith only [ha1', hs8_lt]) hc1
        (by linarith only [hc1']) he1 (by linarith only [he1']))
      (p21k_upsX_pos (by linarith only [hd1]) (by linarith only [hd1', hs8_lt]) he1
        (by linarith only [he1']) hf1 (by linarith only [hf1']))
      (heul _ _ _ _ _ _ q1 q1' q2 q2' q3 q3' q4 q4' q5 q5' q6 q6')
      (heul _ _ _ _ _ _ q4 q4' q2 q2' q6 q6' q1 q1' q5 q5' q3 q3') e3 e4
      (hdx4 _ _ _ _ _ _ q5 q5' q3 q3' q4 q4' q2 q2' q6 q6' q1 q1')
      (hdx4 _ _ _ _ _ _ q3 q3' q2 q2' q1 q1' q6 q6' q5 q5' q4 q4')
      (hdx4 _ _ _ _ _ _ q2 q2' q3 q3' q1 q1' q5 q5' q6 q6' q4 q4')
      (hdx4 _ _ _ _ _ _ q6 q6' q5 q5' q1 q1' q3 q3' q2 q2' q4 q4') hdel
    rw [sq1, sq2, sq3, sq4, sq5, sq6] at step
    exact step ▸ mul_nonneg (Real.sqrt_nonneg _) hgx
  · exact absurd hgx (not_lt.mpr hdel.le)

private def p21k_P (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  2 ≤ y1 → y1 ≤ Real.sqrt 8 → 2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 → 2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    ¬ criticalEdgeY y1 → ¬ criticalEdgeY y2 → ¬ criticalEdgeY y3 →
    ¬ criticalEdgeY y4 → ¬ criticalEdgeY y5 → ¬ criticalEdgeY y6 →
    0 < deltaY y1 y2 y3 y4 y5 y6 →
    rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 2 →
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun

private theorem p21k_P_sym12 (y1 y2 y3 y4 y5 y6 : ℝ) :
    p21k_P y1 y2 y3 y4 y5 y6 ↔ p21k_P y2 y1 y3 y5 y4 y6 := by
  have fwd : ∀ a b c d e g, p21k_P a b c d e g → p21k_P b a c e d g :=
    fun a b c d e g H b2 b2' b1 b1' b3 b3' b5 b5' b4 b4' b6 b6' j2 j1 j3 j5 j4 j6 hdel hrad => by
      rw [TSKAJXY034W3.p21i_gamma4fgcy_sym12]
      exact H b1 b1' b2 b2' b3 b3' b4 b4' b5 b5' b6 b6' j1 j2 j3 j4 j5 j6
        (by unfold deltaY at hdel ⊢; rwa [TSKAJXY034W3.p21i_deltaX_sym12])
        (TSKAJXY034W3.p21i_rad2X_sym12 _ _ _ _ _ _ ▸ hrad)
  exact ⟨fwd _ _ _ _ _ _, fwd _ _ _ _ _ _⟩

private theorem p21k_P_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    p21k_P y1 y2 y3 y4 y5 y6 ↔ p21k_P y1 y3 y2 y4 y6 y5 := by
  have fwd : ∀ a b c d e g, p21k_P a b c d e g → p21k_P a c b d g e :=
    fun a b c d e g H b1 b1' b3 b3' b2 b2' b4 b4' b6 b6' b5 b5' j1 j3 j2 j4 j6 j5 hdel hrad => by
      rw [TSKAJXY034W3.p21i_gamma4fgcy_sym23]
      exact H b1 b1' b2 b2' b3 b3' b4 b4' b5 b5' b6 b6' j1 j2 j3 j4 j5 j6
        (by unfold deltaY at hdel ⊢; rwa [TSKAJXY034W3.p21i_deltaX_sym23])
        (TSKAJXY034W3.p21i_rad2X_sym23 _ _ _ _ _ _ ▸ hrad)
  exact ⟨fwd _ _ _ _ _ _, fwd _ _ _ _ _ _⟩

private theorem p21k_P_sym03 (y1 y2 y3 y4 y5 y6 : ℝ) :
    p21k_P y1 y2 y3 y4 y5 y6 ↔ p21k_P y5 y4 y3 y2 y1 y6 := by
  have fwd : ∀ a b c d e g, p21k_P a b c d e g → p21k_P e d c b a g :=
    fun a b c d e g H b5 b5' b4 b4' b3 b3' b2 b2' b1 b1' b6 b6' j5 j4 j3 j2 j1 j6 hdel hrad => by
      rw [TSKAJXY034W3.p21i_gamma4fgcy_sym03]
      exact H b1 b1' b2 b2' b3 b3' b4 b4' b5 b5' b6 b6' j1 j2 j3 j4 j5 j6
        (by unfold deltaY at hdel ⊢; rwa [TSKAJXY034W3.p21i_deltaX_sym03])
        (TSKAJXY034W3.p21i_rad2X_sym03 _ _ _ _ _ _ ▸ hrad)
  exact ⟨fwd _ _ _ _ _ _, fwd _ _ _ _ _ _⟩

private theorem p21k_P_rev (y1 y2 y3 y4 y5 y6 : ℝ) :
    p21k_P y1 y2 y3 y4 y5 y6 ↔ p21k_P y1 y6 y5 y4 y3 y2 := by
  rw [p21k_P_sym12, p21k_P_sym23, p21k_P_sym03, p21k_P_sym23, p21k_P_sym12]

private theorem p21k_wlog {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h1 : ∀ a b c d e g : ℝ, P a b c d e g ↔ P b a c e d g)
    (h2 : ∀ a b c d e g : ℝ, P a b c d e g ↔ P a c b d g e)
    (h3 : ∀ a b c d e g : ℝ, P a b c d e g ↔ P e d c b a g)
    (h4 : ∀ a b c d e g : ℝ, P a b c d e g ↔ P a g e d c b)
    (hord : ∀ a b c d e g : ℝ, c ≤ b → e ≤ b → g ≤ b →
      b ≤ a → c ≤ a → d ≤ a → e ≤ a → g ≤ a → P a b c d e g)
    (y1 y2 y3 y4 y5 y6 : ℝ) : P y1 y2 y3 y4 y5 y6 := by
  have key2 : ∀ a b c d e g : ℝ, b ≤ a → c ≤ a → d ≤ a → e ≤ a → g ≤ a → P a b c d e g := by
    intro a b c d e g hba hca hda hea hga
    obtain ⟨m, hm, hmax4⟩ : ∃ m ∈ ({b, c, e, g} : Finset ℝ), ∀ x ∈ ({b, c, e, g} : Finset ℝ), x ≤ m :=
      ⟨_, Finset.max'_mem _ (by simp), fun x hx => Finset.le_max' _ x hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h <;> rw [h] at hmax4
    · exact hord a b c d e g (hmax4 c (by simp)) (hmax4 e (by simp)) (hmax4 g (by simp))
        hba hca hda hea hga
    · rw [h2]; exact hord a c b d g e (hmax4 b (by simp)) (hmax4 g (by simp)) (hmax4 e (by simp))
        hca hba hda hga hea
    · rw [h4, h2]; exact hord a e g d b c (hmax4 g (by simp)) (hmax4 b (by simp)) (hmax4 c (by simp))
        hea hga hda hba hca
    · rw [h4]; exact hord a g e d c b (hmax4 e (by simp)) (hmax4 c (by simp)) (hmax4 b (by simp))
        hga hea hda hca hba
  obtain ⟨m, hm, hmax6⟩ : ∃ m ∈ ({y1, y2, y3, y4, y5, y6} : Finset ℝ),
      ∀ x ∈ ({y1, y2, y3, y4, y5, y6} : Finset ℝ), x ≤ m :=
    ⟨_, Finset.max'_mem _ (by simp), fun x hx => Finset.le_max' _ x hx⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h | h | h <;> rw [h] at hmax6
  · exact key2 y1 y2 y3 y4 y5 y6 (hmax6 y2 (by simp)) (hmax6 y3 (by simp)) (hmax6 y4 (by simp))
      (hmax6 y5 (by simp)) (hmax6 y6 (by simp))
  · rw [h1]; exact key2 y2 y1 y3 y5 y4 y6 (hmax6 y1 (by simp)) (hmax6 y3 (by simp))
      (hmax6 y5 (by simp)) (hmax6 y4 (by simp)) (hmax6 y6 (by simp))
  · rw [h2, h1]; exact key2 y3 y1 y2 y6 y4 y5 (hmax6 y1 (by simp)) (hmax6 y2 (by simp))
      (hmax6 y6 (by simp)) (hmax6 y4 (by simp)) (hmax6 y5 (by simp))
  · rw [h3, h1]; exact key2 y4 y5 y3 y1 y2 y6 (hmax6 y5 (by simp)) (hmax6 y3 (by simp))
      (hmax6 y1 (by simp)) (hmax6 y2 (by simp)) (hmax6 y6 (by simp))
  · rw [h3]; exact key2 y5 y4 y3 y2 y1 y6 (hmax6 y4 (by simp)) (hmax6 y3 (by simp))
      (hmax6 y2 (by simp)) (hmax6 y1 (by simp)) (hmax6 y6 (by simp))
  · rw [h2, h3]; exact key2 y6 y4 y2 y3 y1 y5 (hmax6 y4 (by simp)) (hmax6 y2 (by simp))
      (hmax6 y3 (by simp)) (hmax6 y1 (by simp)) (hmax6 y5 (by simp))

private theorem p21k_ordered_core (hE : p21k_euler_anchor) (hg : p21k_glsa_correct)
    (hbank : tsk_bank) (a b c d e g : ℝ) (hcb : c ≤ b) (heb : e ≤ b) (hgb : g ≤ b)
    (hba : b ≤ a) (hca : c ≤ a) (hda : d ≤ a) (hea : e ≤ a) (hga : g ≤ a)
    (lo1 : 2 ≤ a) (lo2 : 2 ≤ b) (lo3 : 2 ≤ c) (lo4 : 2 ≤ d) (lo5 : 2 ≤ e) (lo6 : 2 ≤ g)
    (hi1 : a ≤ Real.sqrt 8) (hi2 : b ≤ Real.sqrt 8) (hi3 : c ≤ Real.sqrt 8)
    (hi4 : d ≤ Real.sqrt 8) (hi5 : e ≤ Real.sqrt 8) (hi6 : g ≤ Real.sqrt 8)
    (n1 : ¬ criticalEdgeY a) (n2 : ¬ criticalEdgeY b) (n4 : ¬ criticalEdgeY d)
    (hd : 0 < deltaY a b c d e g)
    (hr : rad2X (a ^ 2) (b ^ 2) (c ^ 2) (d ^ 2) (e ^ 2) (g ^ 2) < 2) :
    0 ≤ gamma4fgcy a b c d e g lmfun := by
  obtain ⟨-, hiyuv2, hiyusym, hrib0, hrib5, htadi, hwkg, hxll, -, -⟩ := id hbank
  rcases TSKAJXY034W3.p21i_not_critEdgeY_dichotomy n1 with hA1 | hA2
  · rcases le_total (2.001 : ℝ) a with ha2001 | ha2001'
    · rcases hrib5 a b c d e g ha2001 hA1 lo2 (hba.trans hA1) lo3 (hca.trans hA1) lo4
        (hda.trans hA1) lo5 (hea.trans hA1) lo6 (hga.trans hA1) with
        h | h | h | h | h | h | h | h | h <;> linarith
    · exact hrib0 a b c d e g lo1 ha2001' lo2 (hba.trans ha2001') lo3
        (hca.trans ha2001') lo4 (hda.trans ha2001') lo5 (hea.trans ha2001')
        lo6 (hga.trans ha2001')
  · rcases TSKAJXY034W3.p21i_not_critEdgeY_dichotomy n2 with hBsmall | hBbig
    · rcases TSKAJXY034W3.p21i_not_critEdgeY_dichotomy n4 with hDsmall | hDbig
      · rcases le_total (2.001 : ℝ) b with hb2001 | hb2001'
        · rcases hiyusym a b c d e g hA2 hi1 hb2001 hBsmall lo3 (hcb.trans hBsmall) lo4
            hDsmall lo5 (heb.trans hBsmall) lo6 (hgb.trans hBsmall) with h | h | h | h <;> linarith
        · exact hiyuv2 a b c d e g hA2 hi1 lo2 hb2001' lo3 (hcb.trans hb2001') lo4
            hDsmall lo5 (heb.trans hb2001') lo6 (hgb.trans hb2001')
      · rcases le_total (2.01 : ℝ) b with hb201 | hb201'
        · rcases hwkg a b c d e g hA2 hi1 hb201 hBsmall lo3 (hcb.trans hBsmall) hDbig hi4
            lo5 (heb.trans hBsmall) lo6 (hgb.trans hBsmall) with h | h | h | h | h <;> linarith
        · rcases le_total (2.8 : ℝ) d with hd28 | hd28'
          · exact p21k_tsk_lemma1 hE hg hbank a b c d e g (hd28.trans hda) hi1 lo2 hb201'
              lo3 (hcb.trans hb201') hd28 hi4 lo5 (heb.trans hb201') lo6 (hgb.trans hb201') hd
          · exact (hxll a b c d e g hA2 hi1 lo2 hb201' lo3 (hcb.trans hb201') hDbig hd28'
              lo5 (heb.trans hb201') lo6 (hgb.trans hb201')).le
    · have ht := htadi a b c d e g hA2 hi1 hBbig hi2 lo3 hi3 lo4 hi4 lo5 hi5 lo6 hi6
      simp only [yOfX, ← sq] at ht; linarith

theorem p21k_cell4_from_ineq_of_euler (hE : p21k_euler_anchor) (hg : p21k_glsa_correct)
    (bank : tsk_bank) : TSKAJXY034W3.cell4_from_ineq := fun y1 y2 y3 y4 y5 y6 =>
  p21k_wlog (P := p21k_P) p21k_P_sym12 p21k_P_sym23 p21k_P_sym03 p21k_P_rev
    (fun a b c d e g hcb heb hgb hba hca hda hea hga q1 q1' q2 q2' q3 q3' q4 q4' q5 q5'
        q6 q6' j1 j2 _ j4 _ _ hd' hr' =>
      p21k_ordered_core hE hg bank a b c d e g hcb heb hgb hba hca hda hea hga
        q1 q2 q3 q4 q5 q6 q1' q2' q3' q4' q5' q6' j1 j2 j4 hd' hr')
    y1 y2 y3 y4 y5 y6

end TSKAJXY034W5

/-! ## Euler W5 Anchor Flip & `TSKAJXY` Capstone -/

theorem p21k_euler_anchor_true : TSKAJXY034W5.p21k_euler_anchor :=
  ea4_euler_anchor6

theorem TSKAJXY_034 : tsk_hyp_new → TSKAJXY_statement_special_case := fun hyp =>
  TSKAJXY034W4.p21j_tskajxy034 hyp
    (TSKAJXY034W5.p21k_cell4_from_ineq_of_euler p21k_euler_anchor_true hyp.2.2.1 hyp.2.2)

theorem TSKAJXY (V X : Set V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hs : saturated V) (hp : Packing V) (hm : X ∈ mcellSet V)
    (hcrit : criticalEdgeX V X = ∅) : gammaX V X lmfun ≥ 0 := by
  by_cases hcase : ∃ i ul, barV V 3 ul ∧ (i = 1 ∨ i = 2) ∧ X = mcell i V ul
  · obtain ⟨i, ul, hb, rfl | rfl, hX⟩ := hcase
    · rw [hX, show mcell 1 V ul = mcell1 V ul by simp [mcell]]
      exact TSKAJXY_1 V ul hs hp hb
    · exact TSKAJXY_2 V X ul hnl hs hp hb (hX.trans (by simp [mcell]))
  · exact TSKAJXY_034 ⟨GRKIBMP (proj_grk_bank hnl), cell3_from_ineq_thm (proj_cell3_bank hnl),
      proj_tsk_bank hnl⟩ V X hs hp hm hcase hcrit

end Kepler.Text
