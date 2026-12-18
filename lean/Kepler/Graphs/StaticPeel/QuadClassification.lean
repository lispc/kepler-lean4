/-
  Stage M3.4 (Gate 2 — Part B): End-to-End Pure-Kernel `Quad S7` & Combined `Tri ∪ Quad S7`
  Classification (`Kepler.Text.Tame.Static.QuadClassification`).
  Proves `static_tame_classification_quad` and `static_tame_classification_tri_quad` in True Standard
  Three with ZERO transitive imports of `PlaneGraphs`, `TameSpine`, `Reduction`, `Jcajydu`,
  `TameList10..65`, `Hypermap.Part02`, `FaceDivision`, `InvariantsA/B/C`, or `GoodGraphV4`.
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticPeel.TriClassification
public import Kepler.Graphs.StaticCert.QuadCertChain

@[expose] public section

namespace Kepler.Text.Tame.Static

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert
open Kepler.Graphs.StaticCert.QuadCert

/-- Pure `fgraph`-level `Quad S7` classification via `StaticPeel` + pure-kernel `QuadCertChain`. -/
theorem static_tame_classification_quad_fgraph
    {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL))
    (htame : tameTightS7_fgraph L)
    (hmax4 : ∀ F ∈ L, F.length ≤ 4)
    (hex4 : ∃ F ∈ L, F.length = 4) :
    inIso L {a | a ∈ Kepler.Graphs.QuadData} := by
  obtain ⟨F₀, hF₀, hF₀_len⟩ := hex4
  obtain ⟨φ, hemb⟩ := staticPeel_seed hL hUniq hGN hRest hF₀
  rw [hF₀_len] at hemb
  exact certified_quad_seed (le_refl 4) L hL hUniq hGN hRest htame hmax4 φ hemb

/-- **End-to-End `Quad S7` Tame Planar Hypermap Classification (`static_tame_classification_quad`)**:
Every `StaticTamePlanarHypermap H` with `maxFace = 4` (`∀ x, |face x| ≤ 4` and `∃ x, |face x| = 4`)
is hypermap-isomorphic to a static `fgraph ℕ` `L` graph-isomorphic to an entry of `QuadData`. -/
theorem static_tame_classification_quad {α : Type*} [DecidableEq α]
    (H : Hypermap α) (htp : StaticTamePlanarHypermap H)
    (hmax4 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 4)
    (hex4 : ∃ x ∈ H.darts, (H.face x).ncard = 4) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧ inIso L {a | a ∈ Kepler.Graphs.QuadData} := by
  obtain ⟨L, hL, hUniq, hGN, hiso, hRest, htame, hmaxL⟩ :=
    tamePlanar_le4_to_staticFgraph htp (maxFace := 4) (le_refl 4) hmax4
  have hex4L : ∃ F ∈ L, F.length = 4 := by
    obtain ⟨x, hx, hx4⟩ := hex4
    obtain ⟨f, hbij, hcomm⟩ := hiso
    have hfxD : f x ∈ (HL L hL).darts := hbij.1 hx
    obtain ⟨F, hFL, hdF⟩ := rxMemListDarts.mp ((mem_darts_HL_iff hL).mp hfxD)
    have hfi : (HL L hL).face (f x) = f '' H.face x :=
      iso_orbit_image H.faceMap_permutes (fun a ha => (hcomm a ha).2.2) hx
    have hlen : F.length = 4 := by
      have hfc : (H.face x).ncard = F.length := by
        rw [← (hbij.2.1.mono (H.face_subset_darts hx)).ncard_image, ← hfi,
          face_HL_eq_listPairs hL hFL (hUniq F hFL) hdF, listPairs_set_ncard hL hFL]
      omega
    exact ⟨F, hFL, hlen⟩
  exact ⟨L, hL, hiso, static_tame_classification_quad_fgraph hUniq hGN hRest htame hmaxL hex4L⟩

/-- **Combined End-to-End `Tri ∪ Quad S7` Classification (`static_tame_classification_tri_quad`)**:
Every `StaticTamePlanarHypermap H` with `maxFace ≤ 4` is hypermap-isomorphic to a static `fgraph ℕ`
`L` that is graph-isomorphic to an entry of `TriData ++ QuadData` — proved in True Standard Three
with ZERO transitive imports of `PlaneGraphs`, `TameSpine`, `Reduction`, `Jcajydu`,
`TameList10..65`, `Hypermap.Part02`, `FaceDivision`, `InvariantsA/B/C`, or `GoodGraphV4`! -/
theorem static_tame_classification_tri_quad {α : Type*} [DecidableEq α]
    (H : Hypermap α) (htp : StaticTamePlanarHypermap H)
    (hmax4 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 4) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧ inIso L {a | a ∈ Kepler.Graphs.TriData ++ Kepler.Graphs.QuadData} := by
  by_cases hex4 : ∃ x ∈ H.darts, (H.face x).ncard = 4
  · obtain ⟨L, hL, hiso, a, ha, hLa⟩ := static_tame_classification_quad H htp hmax4 hex4
    exact ⟨L, hL, hiso, a, List.mem_append_right _ ha, hLa⟩
  · have hmax3 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 3 := by
      intro x hx
      have h4 := hmax4 x hx
      have hne4 : (H.face x).ncard ≠ 4 := fun h => hex4 ⟨x, hx, h⟩
      omega
    obtain ⟨L, hL, hiso, a, ha, hLa⟩ := static_tame_classification_tri H htp hmax3
    exact ⟨L, hL, hiso, a, List.mem_append_left _ ha, hLa⟩

end Kepler.Text.Tame.Static
