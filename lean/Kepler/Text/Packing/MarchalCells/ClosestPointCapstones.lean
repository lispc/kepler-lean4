module

public import Kepler.Text.Packing.PackDefs.PolytopeGltvhum
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Fan.Polytope
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Marchal-Cell Boundary and Closest-Point Capstones (`EMNWUUS`, `NJIUTIU`, `TEZFFSK`)
-/

namespace Kepler.Text

open Kepler.Geom Set Classical

private theorem not_affineDependent_subset {S T : Set V3} (hsub : S ⊆ T)
    (hT : ¬ affineDependent T) : ¬ affineDependent S := by
  intro hS; refine hS ?_
  have hinj : Function.Injective (fun x : S => (⟨(x : V3), hsub x.2⟩ : T)) :=
    fun _ _ h => SetCoe.ext (Subtype.mk.inj h)
  exact (not_not.mp hT).comp_embedding ⟨_, hinj⟩

theorem EMNWUUS1 (V : Set V3) (ul : List V3) (_hs : saturated V) (_hP : Packing V)
    (_hbar : barV V 3 ul) : hl ul < Real.sqrt 2 ↔ mcell4 V ul ≠ ∅ := by
  unfold mcell4; split_ifs with hlt
  · refine iff_of_true hlt fun hcon => ?_
    obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul _hbar
    exact Set.notMem_empty u0 (hcon ▸ subset_convexHull ℝ _ (by simp [setOfList]))
  · exact iff_of_false hlt (fun h => h rfl)

theorem EMNWUUS2 (V : Set V3) (ul : List V3) (hs : saturated V) (hP : Packing V)
    (hbar : barV V 3 ul) :
    hl ul < Real.sqrt 2 ↔
      mcell0 V ul = ∅ ∧ mcell1 V ul = ∅ ∧ mcell2 V ul = ∅ ∧ mcell3 V ul = ∅ := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hbar
  constructor
  · intro hlt
    have h4 : setOfList [u0, u1, u2, u3] = {u0, u1, u2, u3} := by ext; simp [setOfList]
    have hbarind : ¬ affineDependent ({u0, u1, u2, u3} : Set V3) :=
      h4 ▸ BARV_AFFINE_INDEPENDENT V [u0, u1, u2, u3] 3 hP hbar
    have hltR : radV {u0, u1, u2, u3} < Real.sqrt 2 := by simpa only [hl, h4] using hlt
    have hrad_lt : ∀ (S : Set V3) (p : V3), S ⊆ {u0, u1, u2, u3} → u0 ∈ S →
        p = circumcenter S → radV S < Real.sqrt 2 → dist u0 p < Real.sqrt 2 :=
      fun S p hsub hu0 hp hr => by
        rwa [hp, dist_comm, ← OAPVION2 S (not_affineDependent_subset hsub hbarind) u0 hu0]
    have hchain1 := XNHPWAB4 V [u0, u1, u2, u3] 3 hP hbar hlt 1 3 (by omega) le_rfl
    have hchain2 := XNHPWAB4 V [u0, u1, u2, u3] 3 hP hbar hlt 2 3 (by omega) le_rfl
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, TRUNCATE_SIMPLEX_REFL 3 _ hbar.1] at hchain1
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2, TRUNCATE_SIMPLEX_REFL 3 _ hbar.1] at hchain2
    have hkey : ∀ y ∈ omegaListN V [u0, u1, u2, u3] '' {j : ℕ | j < [u0, u1, u2, u3].length},
        dist (hdV [u0, u1, u2, u3]) y < Real.sqrt 2 := by
      rintro y ⟨i, hi, rfl⟩
      have hi4 : i < 4 := hi
      interval_cases i
      · change dist u0 u0 < Real.sqrt 2; rw [dist_self]; positivity
      · exact hrad_lt {u0, u1} _ (fun _ h => by simp at h ⊢; tauto) (by simp)
          (OMEGA_LIST_1_EXPLICIT u0 u1 u2 u3 V _ hs hP hbar hlt rfl)
          (by simpa [hl, setOfList, show ({u0, u1} : Set V3) = {x | x = u0 ∨ x = u1} by ext; simp] using hchain1.trans hlt)
      · exact hrad_lt {u0, u1, u2} _ (fun _ h => by simp at h ⊢; tauto) (by simp)
          (OMEGA_LIST_2_EXPLICIT u0 u1 u2 u3 V _ hs hP hbar hlt rfl)
          (by simpa [hl, setOfList, show ({u0, u1, u2} : Set V3) = {x | x = u0 ∨ x = u1 ∨ x = u2} by ext; simp] using hchain2.trans hlt)
      · exact hrad_lt {u0, u1, u2, u3} _ Subset.rfl (by simp)
          (OMEGA_LIST_3_EXPLICIT u0 u1 u2 u3 V _ hs hP hbar hlt rfl) hltR
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mcell0, rogers, Set.sdiff_eq_empty]
      exact fun p hp => Metric.mem_ball.2 (dist_comm (hdV _) p ▸ BALL_CONVEX_HULL_LEMMA _ _ _ _ hkey hp)
    · rw [mcell1, ite_eq_right (not_le.2 hlt)]
    · rw [mcell2, ite_eq_right fun hc => not_le.2 hlt hc.2]
    · rw [mcell3, ite_eq_right fun hc => not_le.2 hlt hc.2]
  · rintro ⟨h0, -, -, -⟩
    by_contra hc; push Not at hc
    have hmem : omegaList V [u0, u1, u2, u3] ∈ mcell0 V [u0, u1, u2, u3] :=
      ⟨subset_convexHull ℝ _ (Set.mem_image_of_mem _ (by simp)), fun hball => by
        have := WAUFCHE1 V [u0, u1, u2, u3] 3 hP hbar
        linarith [Metric.mem_ball.1 hball]⟩
    exact Set.notMem_empty _ (h0 ▸ hmem)

theorem CLOSEST_POINT_SUBSET_lemma (a x : V3) (S P : Set V3)
    (_ha : a = closestPoint S x) (_haP : a ∈ P) (_hsub : P ⊆ S)
    (_hc : Convex ℝ P) (_hPc : IsClosed P) (_hSc : IsClosed S) (_hne : P ≠ ∅) :
    a = closestPoint P x := by
  obtain ⟨y, hy, hmin⟩ : ∃ y ∈ S, ∀ z ∈ S, dist x y ≤ dist x z := by
    have hcomp : IsCompact (S ∩ Metric.closedBall x (dist a x)) :=
      (isCompact_closedBall x (dist a x)).inter_left _hSc
    obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn ⟨a, _hsub _haP, Metric.mem_closedBall.2 le_rfl⟩
      (continuous_const.dist continuous_id).continuousOn
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal] at hmin
    refine ⟨y, hy.1, fun z hz => ?_⟩
    by_cases hz' : z ∈ Metric.closedBall x (dist a x)
    · exact hmin z ⟨hz, hz'⟩
    · have hy' : dist x y ≤ dist x a := hmin a ⟨_hsub _haP, Metric.mem_closedBall.2 le_rfl⟩
      rw [Metric.mem_closedBall, not_le, dist_comm a x, dist_comm z x] at hz'
      exact hy'.trans hz'.le
  have h' : closestPoint S x ∈ S ∧ ∀ z ∈ S, dist x (closestPoint S x) ≤ dist x z :=
    Classical.epsilon_spec (p := fun w => w ∈ S ∧ ∀ z ∈ S, dist x w ≤ dist x z) ⟨y, hy, hmin⟩
  rw [← _ha] at h'
  have hq : a ∈ P ∧ ∀ z ∈ P, dist x a ≤ dist x z := ⟨_haP, fun z hz => h'.2 z (_hsub hz)⟩
  have hcspec : closestPoint P x ∈ P ∧ ∀ z ∈ P, dist x (closestPoint P x) ≤ dist x z :=
    Classical.epsilon_spec (p := fun w => w ∈ P ∧ ∀ z ∈ P, dist x w ≤ dist x z) ⟨a, hq⟩
  by_contra hne'
  have hab : ‖x - a‖ = ‖x - closestPoint P x‖ := by
    simpa only [dist_eq_norm] using le_antisymm (hq.2 _ hcspec.1) (hcspec.2 a _haP)
  have hkey : ‖x - a‖ ≤ ‖x - midpoint ℝ a (closestPoint P x)‖ := by
    simpa only [dist_eq_norm] using hq.2 _ (_hc.midpoint_mem _haP hcspec.1)
  have hsplit : x - midpoint ℝ a (closestPoint P x) = (1 / 2 : ℝ) • ((x - a) + (x - closestPoint P x)) := by
    rw [midpoint_eq_smul_add]; norm_num; module
  have hstrict : ‖x - midpoint ℝ a (closestPoint P x)‖ < ‖x - a‖ := by
    rw [hsplit, norm_midpoint_lt_iff hab]
    exact fun hcon => hne' (sub_right_injective (b := x) hcon)
  linarith

theorem AFF_DEPENDENT_AFF_DIM_4 (a b c d : V3) (h : affineDependent {a, b, c, d}) :
    affDim {a, b, c, d} ≤ 2 := by
  have hne : ({a, b, c, d} : Set V3) ≠ ∅ := Set.ne_empty_iff_nonempty.2 ⟨a, by simp⟩
  rw [affDim, ite_eq_right hne]
  have : Finite ({a, b, c, d} : Set V3) := (Set.toFinite _).to_subtype
  let : Fintype ({a, b, c, d} : Set V3) := Fintype.ofFinite _
  have hcpos : 0 < Fintype.card ({a, b, c, d} : Set V3) := Fintype.card_pos
  have hc4 : Fintype.card ({a, b, c, d} : Set V3) ≤ 4 := by
    rw [Set.fintypeCard_eq_ncard]
    have := Set.ncard_insert_le a (insert b (insert c {d} : Set V3))
    have := Set.ncard_insert_le b (insert c {d} : Set V3)
    have := Set.ncard_insert_le c ({d} : Set V3)
    have := Set.ncard_singleton (α := V3) d
    omega
  have hrange : Set.range (fun x : ({a, b, c, d} : Set V3) => (x : V3)) = {a, b, c, d} := Subtype.range_coe
  by_cases hc3 : Fintype.card ({a, b, c, d} : Set V3) ≤ 3
  · have hle := finrank_vectorSpan_range_le (k := ℝ) (V := V3) (P := V3)
      (fun x : ({a, b, c, d} : Set V3) => (x : V3)) (n := Fintype.card ({a, b, c, d} : Set V3) - 1) (by omega)
    rw [hrange] at hle; omega
  · have hkey := finrank_vectorSpan_le_iff_not_affineIndependent (k := ℝ) (V := V3) (P := V3)
      (fun x : ({a, b, c, d} : Set V3) => (x : V3)) (n := 2) (by omega)
    rw [hrange] at hkey; exact_mod_cast hkey.2 h

private theorem rogers_explicit_local (V : Set V3) (ul : List V3) (hb : barV V 3 ul) :
    rogers V ul = convexHull ℝ {hdV ul, omegaListN V ul 1, omegaListN V ul 2, omegaListN V ul 3} := by
  have h4 : ul.length = 4 := hb.1
  rw [rogers]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩; rw [h4] at hj; interval_cases j <;> simp [omegaListN]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩

private theorem affDim_convexHull_eq (s : Set V3) : affDim (convexHull ℝ s) = affDim s := by
  by_cases hs : s = ∅
  · rw [hs, convexHull_empty, affDim_empty]
  · have hne : convexHull ℝ s ≠ ∅ :=
      Set.ne_empty_iff_nonempty.2 (Set.Nonempty.convexHull (Set.ne_empty_iff_nonempty.1 hs))
    rw [affDim, ite_eq_right hne, affDim, ite_eq_right hs,
        ← direction_affineSpan (k := ℝ), affineSpan_convexHull, direction_affineSpan (k := ℝ)]

private theorem hd_eq_of_rogers_eq (V : Set V3) (ul vl : List V3) (hs : saturated V) (hP : Packing V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl) (hrogers : rogers V ul = rogers V vl) :
    hdV ul = hdV vl := by
  have hmem : hdV ul ∈ rogers V vl := hrogers ▸ (rogers_explicit_local V ul hul).symm ▸
    subset_convexHull ℝ _ (by simp)
  have hV : hdV ul ∈ V := BARV_SUBSET V 3 ul hul (HD_IN_SET_OF_LIST ul (by rw [hul.1]; omega))
  obtain ⟨v0, v1, v2, v3, hvle⟩ := BARV_3_EXPLICIT V vl hvl
  have hv0 : v0 ∈ V := BARV_SUBSET V 3 vl hvl (by simp [hvle, setOfList])
  have hgl := (GLTVHUM_concl V v0 (hdV ul) ⟨hP, hs⟩ hv0).2
    ⟨vl, hvl, hmem, hvle ▸ (TRUNCATE_SIMPLEX_EXPLICIT_0 v0 v1 v2 v3).2.2.2⟩
  have hdist : dist (hdV ul) v0 = 0 := le_antisymm (by simpa using hgl (hdV ul) hV) dist_nonneg
  rw [dist_eq_zero.mp hdist, hvle]; rfl

private theorem omega_eq_closestPoint_rem (V : Set V3) (ul : List V3) (hb : barV V 3 ul)
    (hdim : affDim (rogers V ul) = 3) (i : ℕ) (hi : i < 3) :
    let W : Set V3 := {hdV ul, omegaListN V ul 1, omegaListN V ul 2, omegaListN V ul 3}
    omegaListN V ul (i + 1) = closestPoint (convexHull ℝ (W \ (omegaListN V ul '' Set.Iio (i + 1))))
      (omegaListN V ul i) := by
  intro W
  have hdist := ROGERS_AFF_DIM_FULL V ul hb hdim
  have hWfin : W.Finite := by simp [W]
  have hmemP : omegaListN V ul (i + 1) ∈ convexHull ℝ (W \ (omegaListN V ul '' Set.Iio (i + 1))) :=
    subset_convexHull ℝ _ ⟨by interval_cases i <;> simp [W],
      fun ⟨j, hj, hjy⟩ => by
        have hj' : j < i + 1 := hj
        exact hdist (i + 1) j (by omega) (by omega) (by omega) hjy.symm⟩
  have hcell : ∀ k, i + 1 ≤ k → k ≤ 3 → omegaListN V ul k ∈ voronoiList V (truncateSimplex (i + 1) ul) := by
    intro k hk hk3
    have htt := TRUNCATE_TRUNCATE_SIMPLEX ul (i + 1) k hk (by rw [hb.1]; omega)
    have hlenj : (i + 1) + 1 ≤ (truncateSimplex k ul).length := by
      rw [LENGTH_TRUNCATE_SIMPLEX k ul (by rw [hb.1]; omega)]; omega
    have hiniti : initialSublist (truncateSimplex (i + 1) ul) (truncateSimplex k ul) :=
      htt ▸ ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST (i + 1) _ _).1 ⟨rfl, hlenj⟩).1
    have hsub := SET_OF_LIST_INITIAL_SUBLIST_SUBSET hiniti
    rintro t ⟨w, hw, rfl⟩
    exact OMEGA_LIST_N_IN_VORONOI_LIST V ul 3 k hb hk3 _ ⟨w, hsub hw, rfl⟩
  have hPsub : convexHull ℝ (W \ (omegaListN V ul '' Set.Iio (i + 1))) ⊆
      voronoiList V (truncateSimplex (i + 1) ul) := by
    refine convexHull_min ?_ (CONVEX_VORONOI_LIST V _)
    rintro y ⟨hyW, hyn⟩
    simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff] at hyW
    rcases hyW with rfl | rfl | rfl | rfl
    · exact absurd ⟨0, Set.mem_Iio.2 (by omega), rfl⟩ hyn
    · exact hcell 1 (by by_contra hc; exact hyn ⟨1, Set.mem_Iio.2 (by omega), rfl⟩) (by omega)
    · exact hcell 2 (by by_contra hc; exact hyn ⟨2, Set.mem_Iio.2 (by omega), rfl⟩) (by omega)
    · exact hcell 3 (by by_contra hc; exact hyn ⟨3, Set.mem_Iio.2 (by omega), rfl⟩) (by omega)
  exact CLOSEST_POINT_SUBSET_lemma _ _ _ _ rfl hmemP hPsub (convex_convexHull ℝ _)
    (hWfin.sdiff.isClosed_convexHull ℝ) (CLOSED_VORONOI_LIST V _)
    (Set.ne_empty_iff_nonempty.2 ⟨_, hmemP⟩)

theorem NJIUTIU (V : Set V3) (ul vl : List V3) (hs : saturated V) (hP : Packing V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl) (hrogers : rogers V ul = rogers V vl)
    (hdim : affDim (rogers V ul) = 3) :
    ∀ i : ℕ, i ≤ 3 → omegaListN V ul i = omegaListN V vl i := by
  have hdimv : affDim (rogers V vl) = 3 := hrogers ▸ hdim
  have hnd : ∀ wl, barV V 3 wl → affDim (rogers V wl) = 3 →
      ¬ affineDependent ({hdV wl, omegaListN V wl 1, omegaListN V wl 2, omegaListN V wl 3} : Set V3) :=
    fun wl hbw hdw hdep => by
      have := AFF_DEPENDENT_AFF_DIM_4 _ _ _ _ hdep
      rw [rogers_explicit_local V wl hbw, affDim_convexHull_eq] at hdw; omega
  have hW : ({hdV ul, omegaListN V ul 1, omegaListN V ul 2, omegaListN V ul 3} : Set V3) =
      {hdV vl, omegaListN V vl 1, omegaListN V vl 2, omegaListN V vl 3} :=
    (CONVEX_HULL_EQ_EQ_SET_EQ _ _ (hnd ul hul hdim) (hnd vl hvl hdimv)).1
      (by rw [← rogers_explicit_local V ul hul, ← rogers_explicit_local V vl hvl, hrogers])
  have hstep : ∀ i < 3, (∀ j ≤ i, omegaListN V ul j = omegaListN V vl j) →
      omegaListN V ul (i + 1) = omegaListN V vl (i + 1) := fun i hi hpre => by
    have himg : omegaListN V ul '' Set.Iio (i + 1) = omegaListN V vl '' Set.Iio (i + 1) := by
      ext y; exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, (hpre j (by have : j < i + 1 := hj; omega)).symm.trans h⟩,
                    fun ⟨j, hj, h⟩ => ⟨j, hj, (hpre j (by have : j < i + 1 := hj; omega)).trans h⟩⟩
    rw [omega_eq_closestPoint_rem V ul hul hdim i hi, omega_eq_closestPoint_rem V vl hvl hdimv i hi,
        hW, himg, hpre i le_rfl]
  have hd0 : omegaListN V ul 0 = omegaListN V vl 0 := hd_eq_of_rogers_eq V ul vl hs hP hul hvl hrogers
  have h1 := hstep 0 (by omega) fun j hj => by interval_cases j; exact hd0
  have h2 := hstep 1 (by omega) fun j hj => by interval_cases j; exact hd0; exact h1
  have h3 := hstep 2 (by omega) fun j hj => by interval_cases j; exact hd0; exact h1; exact h2
  intro i hi; interval_cases i <;> assumption

theorem TEZFFSK (V : Set V3) (ul vl : List V3) (k : ℕ) (hs : saturated V)
    (hP : Packing V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hrogers : rogers V ul = rogers V vl) (hdim : affDim (rogers V ul) = 3)
    (hk : k ≤ 3) (hlt : hl (truncateSimplex k ul) < Real.sqrt 2) :
    truncateSimplex k ul = truncateSimplex k vl := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hul
  obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hvl
  have homega := NJIUTIU V [u0, u1, u2, u3] [v0, v1, v2, v3] hs hP hul hvl hrogers hdim
  have hd0 : u0 = v0 := homega 0 (by omega)
  have hltv : hl (truncateSimplex k [v0, v1, v2, v3]) < Real.sqrt 2 := by
    have hle := WAUFCHE1 V (truncateSimplex k [v0, v1, v2, v3]) k hP (TRUNCATE_SIMPLEX_BARV V k 3 _ hvl hk)
    have hwl := WAUFCHE2 V (truncateSimplex k [u0, u1, u2, u3]) k hP (TRUNCATE_SIMPLEX_BARV V k 3 _ hul hk) hlt
    rw [OMEGA_LIST_LEMMA V _ k (by simp; omega), HD_TRUNCATE_SIMPLEX _ k (by simp; omega)] at hle hwl
    rw [← homega k hk, show hdV [v0, v1, v2, v3] = hdV [u0, u1, u2, u3] from hd0.symm, ← hwl] at hle
    linarith
  have hmono : ∀ wl, barV V 3 wl → hl (truncateSimplex k wl) < Real.sqrt 2 →
      ∀ i ≤ k, hl (truncateSimplex i wl) < Real.sqrt 2 := fun wl hbw hltw i hik => by
    have h1 := TRUNCATE_TRUNCATE_SIMPLEX wl i k hik (by rw [hbw.1]; omega)
    have h3 := HL_DECREASE V (truncateSimplex k wl) k i hP (TRUNCATE_SIMPLEX_BARV V k 3 wl hbw hk) hik
    rw [h1] at h3; linarith
  have hsub_tr : ∀ m ≤ k, setOfList (truncateSimplex m [v0, v1, v2, v3]) ⊆
      setOfList (truncateSimplex m [u0, u1, u2, u3]) := fun m hmk v hv => by
    by_contra hnot
    have hbu := TRUNCATE_SIMPLEX_BARV V m 3 [u0, u1, u2, u3] hul (by omega)
    have hbv := TRUNCATE_SIMPLEX_BARV V m 3 [v0, v1, v2, v3] hvl (by omega)
    have hltu := hmono _ hul hlt m hmk
    have hltvm := hmono _ hvl hltv m hmk
    have hind_u := BARV_AFFINE_INDEPENDENT V _ m hP hbu
    have hind_v := BARV_AFFINE_INDEPENDENT V _ m hP hbv
    have hgap := XYOFCGX V _ _ hP (BARV_SUBSET V m _ hbu) hind_u rfl hltu
    have hu0_in : u0 ∈ setOfList (truncateSimplex m [u0, u1, u2, u3]) := by
      have := HD_IN_SET_OF_LIST (truncateSimplex m [u0, u1, u2, u3])
        (by rw [LENGTH_TRUNCATE_SIMPLEX m _ (by simp; omega)]; omega)
      rwa [HD_TRUNCATE_SIMPLEX _ m (by simp; omega)] at this
    have hv0_in : v0 ∈ setOfList (truncateSimplex m [v0, v1, v2, v3]) := by
      have := HD_IN_SET_OF_LIST (truncateSimplex m [v0, v1, v2, v3])
        (by rw [LENGTH_TRUNCATE_SIMPLEX m _ (by simp; omega)]; omega)
      rwa [HD_TRUNCATE_SIMPLEX _ m (by simp; omega)] at this
    have hcu : circumcenter (setOfList (truncateSimplex m [u0, u1, u2, u3])) =
        circumcenter (setOfList (truncateSimplex m [v0, v1, v2, v3])) := by
      rw [← XNHPWAB1 V _ m hP hbu hltu, ← XNHPWAB1 V _ m hP hbv hltvm,
          OMEGA_LIST_LEMMA V _ m (by simp; omega), OMEGA_LIST_LEMMA V _ m (by simp; omega),
          homega m (by omega)]
    have h1 := hgap u0 v hu0_in ⟨BARV_SUBSET V m _ hbv hv, hnot⟩
    rw [hcu, dist_comm u0, dist_comm v, hd0,
        ← OAPVION2 _ hind_v v0 hv0_in, ← OAPVION2 _ hind_v v hv] at h1
    exact lt_irrefl _ h1
  have hcard4 : ({v0, v1, v2, v3} : Set V3).ncard = 4 := by
    have h := (BARV_IMP_LENGTH_EQ_CARD V [v0, v1, v2, v3] 3 hP hvl).2
    rwa [show setOfList [v0, v1, v2, v3] = {v0, v1, v2, v3} by ext; simp [setOfList]] at h
  have hle3 : ∀ a b c : V3, ({a, b, c} : Set V3).ncard ≤ 3 := fun a b c => by
    have := Set.ncard_insert_le a ({b, c} : Set V3)
    have := Set.ncard_insert_le b ({c} : Set V3)
    have := Set.ncard_singleton (α := V3) c
    omega
  have hvne : ∀ (a b c d : V3), ({a, b, c, d} : Set V3) = {v0, v1, v2, v3} → a ≠ b :=
    fun a b c d hEq hab => by
      have hsub : ({v0, v1, v2, v3} : Set V3) = {b, c, d} := by
        rw [← hEq, hab]; ext; simp
      have h3 := hle3 b c d; rw [hsub] at hcard4; omega
  have hv01 : v0 ≠ v1 := hvne v0 v1 v2 v3 rfl
  have hv02 : v0 ≠ v2 := hvne v0 v2 v1 v3 (by ext; simp; tauto)
  have hv03 : v0 ≠ v3 := hvne v0 v3 v1 v2 (by ext; simp; tauto)
  have hv12 : v1 ≠ v2 := hvne v1 v2 v0 v3 (by ext; simp; tauto)
  have hv13 : v1 ≠ v3 := hvne v1 v3 v0 v2 (by ext; simp; tauto)
  have hv23 : v2 ≠ v3 := hvne v2 v3 v0 v1 (by ext; simp; tauto)
  have hu1 : 1 ≤ k → u1 = v1 := fun hk1 => by
    have hmem : v1 ∈ setOfList [u0, u1] := by
      have := hsub_tr 1 hk1; rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2,
        (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2] at this
      exact this (by simp [setOfList])
    simp only [setOfList, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · exact absurd (hd0.symm.trans h.symm) hv01
    · exact h.symm
  have hu2 : 2 ≤ k → u2 = v2 := fun hk2 => by
    have hd1 := hu1 (by omega)
    have hmem : v2 ∈ setOfList [u0, u1, u2] := by
      have := hsub_tr 2 hk2; rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2,
        (TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2] at this
      exact this (by simp [setOfList])
    simp only [setOfList, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h
    · exact absurd (hd0.symm.trans h.symm) hv02
    · exact absurd (hd1.symm.trans h.symm) hv12
    · exact h.symm
  have hu3 : 3 ≤ k → u3 = v3 := fun hk3 => by
    have hd1 := hu1 (by omega); have hd2 := hu2 (by omega)
    have hmem : v3 ∈ setOfList [u0, u1, u2, u3] := by
      have := hsub_tr 3 hk3; rw [TRUNCATE_SIMPLEX_EXPLICIT_3, TRUNCATE_SIMPLEX_EXPLICIT_3] at this
      exact this (by simp [setOfList])
    simp only [setOfList, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h
    · exact absurd (hd0.symm.trans h.symm) hv03
    · exact absurd (hd1.symm.trans h.symm) hv13
    · exact absurd (hd2.symm.trans h.symm) hv23
    · exact h.symm
  interval_cases k
  · rw [(TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2, (TRUNCATE_SIMPLEX_EXPLICIT_0 v0 v1 v2 v3).2.2.2, hd0]
  · rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2, hd0, hu1 le_rfl]
  · rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2, (TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2, hd0, hu1 (by omega), hu2 le_rfl]
  · rw [TRUNCATE_SIMPLEX_EXPLICIT_3, TRUNCATE_SIMPLEX_EXPLICIT_3, hd0, hu1 (by omega), hu2 (by omega), hu3 le_rfl]

end Kepler.Text
