module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Fan.Polytope
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Marchal-Cell Truncation Bridge (`marchal1.hl`)
-/

namespace Kepler.Text

open Kepler.Geom Set Classical

theorem TRUNCATE_SIMPLEX_GENERAL_0 (xl : List V3) (hne : xl ≠ []) :
    truncateSimplex 0 xl = [hdV xl] :=
  TRUNCATE_0_EQ_HEAD xl (List.length_pos_of_ne_nil hne)

theorem TRUNCATE_SIMPLEX_EXPLICIT_0 (u0 u1 u2 u3 : V3) :
    truncateSimplex 0 [u0] = [u0] ∧
    truncateSimplex 0 [u0, u1] = [u0] ∧
    truncateSimplex 0 [u0, u1, u2] = [u0] ∧
    truncateSimplex 0 [u0, u1, u2, u3] = [u0] :=
  ⟨TRUNCATE_SIMPLEX_GENERAL_0 _ (by simp), TRUNCATE_SIMPLEX_GENERAL_0 _ (by simp),
   TRUNCATE_SIMPLEX_GENERAL_0 _ (by simp), TRUNCATE_SIMPLEX_GENERAL_0 _ (by simp)⟩

private theorem truncate_prefix {k : ℕ} (p vl : List V3) (hlen : p.length = k + 1) :
    truncateSimplex k (p ++ vl) = p :=
  ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST k p (p ++ vl)).2 ⟨INITIAL_SUBLIST_APPEND p vl, hlen⟩).1

theorem TRUNCATE_SIMPLEX_GENERAL_1 (ul vl : List V3) (a b : V3)
    (h : ul = [a, b] ++ vl) : truncateSimplex 1 ul = [a, b] :=
  h ▸ truncate_prefix [a, b] vl rfl

theorem TRUNCATE_SIMPLEX_EXPLICIT_1 (a b c d : V3) :
    truncateSimplex 1 [a, b] = [a, b] ∧
    truncateSimplex 1 [a, b, c] = [a, b] ∧
    truncateSimplex 1 [a, b, c, d] = [a, b] :=
  ⟨truncate_prefix [a, b] [] rfl, truncate_prefix [a, b] [c] rfl, truncate_prefix [a, b] [c, d] rfl⟩

theorem TRUNCATE_SIMPLEX_GENERAL_2 (ul vl : List V3) (a b c : V3)
    (h : ul = [a, b, c] ++ vl) : truncateSimplex 2 ul = [a, b, c] :=
  h ▸ truncate_prefix [a, b, c] vl rfl

theorem TRUNCATE_SIMPLEX_EXPLICIT_2 (a b c d : V3) :
    truncateSimplex 2 [a, b, c] = [a, b, c] ∧
    truncateSimplex 2 [a, b, c, d] = [a, b, c] :=
  ⟨truncate_prefix [a, b, c] [] rfl, truncate_prefix [a, b, c] [d] rfl⟩

theorem TRUNCATE_SIMPLEX_EXPLICIT_3 (a b c d : V3) :
    truncateSimplex 3 [a, b, c, d] = [a, b, c, d] :=
  TRUNCATE_SIMPLEX_REFL 3 [a, b, c, d] rfl

theorem OMEGA_LIST_TRUNCATE_1 (V : Set V3) (u0 u1 u2 u3 : V3) :
    omegaListN V [u0, u1, u2, u3] 1 = omegaList V [u0, u1] := by
  change closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2, u3])) (hdV [u0, u1, u2, u3]) =
    closestPoint (voronoiList V (truncateSimplex 1 [u0, u1])) (hdV [u0, u1])
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).1]
  rfl

theorem OMEGA_LIST_TRUNCATE_2 (V : Set V3) (u0 u1 u2 u3 : V3) :
    omegaListN V [u0, u1, u2, u3] 2 = omegaList V [u0, u1, u2] := by
  change closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 1) =
    closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2]))
      (omegaListN V [u0, u1, u2] 1)
  have h1 : omegaListN V [u0, u1, u2] 1 = omegaList V [u0, u1] := by
    change closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2])) (hdV [u0, u1, u2]) =
      closestPoint (voronoiList V (truncateSimplex 1 [u0, u1])) (hdV [u0, u1])
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.1, (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).1]; rfl
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2, (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).1,
      OMEGA_LIST_TRUNCATE_1, h1]

theorem OMEGA_LIST_0_EXPLICIT (a b c d : V3) (V : Set V3) (ul : List V3)
    (_hsat : saturated V) (_hpack : Packing V) (_hbar : barV V 3 ul)
    (_hlt : hl ul < Real.sqrt 2) (hul : ul = [a, b, c, d]) :
    omegaListN V ul 0 = a := by
  rw [hul]; rfl

private theorem omega_list_prefix_circumcenter (V : Set V3) (p suf : List V3) (k : ℕ)
    (hpack : Packing V) (hbar : barV V 3 (p ++ suf)) (hlt : hl (p ++ suf) < Real.sqrt 2)
    (hlen : p.length = k + 1) (hk : k < 3) :
    omegaList V p = circumcenter (setOfList p) := by
  have hbp : barV V k p := by
    simpa [hlen] using BARV_INITIAL_SUBLIST V 3 (p ++ suf) p hbar (INITIAL_SUBLIST_APPEND p suf) (by omega)
  have hmono := XNHPWAB4 V (p ++ suf) 3 hpack hbar hlt k 3 hk (le_refl 3)
  rw [truncate_prefix p suf hlen, TRUNCATE_SIMPLEX_REFL 3 (p ++ suf) hbar.1] at hmono
  exact XNHPWAB1 V p k hpack hbp (hmono.trans hlt)

theorem OMEGA_LIST_1_EXPLICIT (a b c d : V3) (V : Set V3) (ul : List V3)
    (_hsat : saturated V) (_hpack : Packing V) (hbar : barV V 3 ul)
    (_hlt : hl ul < Real.sqrt 2) (hul : ul = [a, b, c, d]) :
    omegaListN V ul 1 = circumcenter {a, b} := by
  subst hul
  rw [OMEGA_LIST_TRUNCATE_1, omega_list_prefix_circumcenter V [a, b] [c, d] 1 _hpack hbar _hlt rfl (by omega)]
  exact congrArg circumcenter (by ext; simp [setOfList])

theorem OMEGA_LIST_2_EXPLICIT (a b c d : V3) (V : Set V3) (ul : List V3)
    (_hsat : saturated V) (_hpack : Packing V) (hbar : barV V 3 ul)
    (_hlt : hl ul < Real.sqrt 2) (hul : ul = [a, b, c, d]) :
    omegaListN V ul 2 = circumcenter {a, b, c} := by
  subst hul
  rw [OMEGA_LIST_TRUNCATE_2, omega_list_prefix_circumcenter V [a, b, c] [d] 2 _hpack hbar _hlt rfl (by omega)]
  exact congrArg circumcenter (by ext; simp [setOfList])

theorem OMEGA_LIST_3_EXPLICIT (a b c d : V3) (V : Set V3) (ul : List V3)
    (_hsat : saturated V) (_hpack : Packing V) (hbar : barV V 3 ul)
    (_hlt : hl ul < Real.sqrt 2) (hul : ul = [a, b, c, d]) :
    omegaListN V ul 3 = circumcenter {a, b, c, d} := by
  subst hul
  change omegaList V [a, b, c, d] = circumcenter {a, b, c, d}
  rw [XNHPWAB1 V [a, b, c, d] 3 _hpack hbar _hlt]
  exact congrArg circumcenter (by ext; simp [setOfList])

theorem BARV_3_EXPLICIT (V : Set V3) (vl : List V3) (h : barV V 3 vl) :
    ∃ u0 u1 u2 u3 : V3, vl = [u0, u1, u2, u3] := by
  have h4 : vl.length = 4 := h.1
  rcases vl with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | _⟩⟩⟩⟩ <;> simp_all

theorem AFF_DIM_LE_LENGTH (xl : List V3) (n : ℕ) (h : xl.length = n) :
    affDim (setOfList xl) < (n : ℤ) := by
  rcases xl with _ | ⟨a, t⟩
  · have : setOfList ([] : List V3) = ∅ := by ext; simp [setOfList]
    simp [affDim, this]; omega
  · have hne : setOfList (a :: t) ≠ ∅ :=
      Set.ne_empty_iff_nonempty.mpr ⟨a, by simp [setOfList]⟩
    have hfr : Module.finrank ℝ (vectorSpan ℝ (setOfList (a :: t))) ≤ t.length := by
      let S : Finset V3 := (t.map (· - a)).toFinset
      have hle : vectorSpan ℝ (setOfList (a :: t)) ≤ Submodule.span ℝ (S : Set V3) := by
        rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ setOfList (a :: t) by simp [setOfList]),
            Submodule.span_le]
        rintro _ ⟨p, hp, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hpt
        · simp
        · exact Submodule.subset_span (by simp [S]; exact hpt)
      calc Module.finrank ℝ (vectorSpan ℝ (setOfList (a :: t)))
          ≤ Module.finrank ℝ (Submodule.span ℝ (S : Set V3)) := Submodule.finrank_mono hle
        _ ≤ S.card := by simpa using finrank_span_le_card (R := ℝ) (S : Set V3)
        _ ≤ (t.map (· - a)).length := List.toFinset_card_le _
        _ = t.length := List.length_map _
    simp only [affDim, ite_eq_right hne]
    simp only [List.length_cons] at h
    omega

theorem CONVEX_HULL_SUBSET (S S' : Set V3) (h : S ⊆ S') :
    convexHull ℝ S ⊆ convexHull ℝ S' :=
  convexHull_mono h

theorem BALL_CONVEX_HULL_LEMMA (S : Set V3) (s x : V3) (r : ℝ)
    (h : ∀ y ∈ S, dist s y < r) (hx : x ∈ convexHull ℝ S) : dist s x < r := by
  simpa [Metric.mem_ball, dist_comm] using
    convexHull_min (fun y hy => by simpa [Metric.mem_ball, dist_comm] using h y hy) (convex_ball s r) hx

end Kepler.Text
