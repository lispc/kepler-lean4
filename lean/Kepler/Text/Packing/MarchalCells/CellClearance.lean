module

public import Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.Symmetry
public import Kepler.Text.Packing.MarchalCells.Measurability
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Packing.MarchalCells.EventuallyRadial
public import Kepler.Text.Packing.MarchalCells.NullBoundary
public import Kepler.Text.Packing.MarchalCells.QzksykgCover
public import Kepler.Text.Fan.Polytope
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Marchal-Cell Clearance and Positive-Measure Uniqueness (`URRPHBZ3`, `AJRIPQN`)
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## URRPHBZ3 -/

theorem URRPHBZ3 {V : Set V3} {ul : List V3} {k : ℕ} {v : V3}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hnull : ¬nullSet (mcell k V ul)) (hv : v ∈ V \ VX V (mcell k V ul)) :
    ∃ t : ℝ, t > 0 ∧ ∀ p ∈ mcell k V ul, t < dist p v := by
  have hex : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ mcell k V ul = mcell p.1 V p.2 :=
    if hk : k < 4 then ⟨(k, ul), by omega, hbar, rfl⟩
    else ⟨(4, ul), le_rfl, hbar, (MCELL_EXPLICIT k V ul).2.2.2.2 (by omega)⟩
  have hspec : (cellParams V (mcell k V ul)).1 ≤ 4 ∧ barV V 3 (cellParams V (mcell k V ul)).2 ∧
      mcell k V ul = mcell (cellParams V (mcell k V ul)).1 V (cellParams V (mcell k V ul)).2 :=
    Classical.epsilon_spec hex
  set N := cellParams V (mcell k V ul) with hN
  obtain ⟨h4, hbar', hX'⟩ := hspec
  have hne : mcell N.1 V N.2 ≠ ∅ := fun hc => hnull (by change volume _ = 0; rw [hX', hc, measure_empty])
  have hhdt : VX V (mcell k V ul) = V ∩ mcell k V ul := by
    simp only [VX, ite_eq_right hnull, ← hN]
    rw [hX']
    rcases Nat.eq_zero_or_pos N.1 with h0 | h0
    · rw [ite_eq_left h0, h0, LEPJBDJ_0 V N.2 hsat hpack hbar']
    · rw [ite_eq_right (by omega : N.1 ≠ 0), LEPJBDJ V N.2 N.1 hsat hpack hbar' (by omega) h4 hne]
  have hvX : v ∉ mcell k V ul := fun hc => hv.2 (hhdt ▸ ⟨hv.1, hc⟩)
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 (CLOSED_MCELL V ul hsat hpack hbar k).isOpen_compl v hvX
  exact ⟨e / 2, by linarith, fun p hp => by
    have hge : e ≤ dist p v := le_of_not_gt fun hcon => hsub (Metric.mem_ball.2 hcon) hp
    linarith⟩

/-! ## AJRIPQN helpers -/

private theorem volPosLtAffDim3 (S : Set V3) (hv : 0 < volume S) : affDim S = 3 := by
  have hne : S ≠ ∅ := fun h => by rw [h, measure_empty] at hv; exact hv.false
  have hV3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
  have hle : Module.finrank ℝ (vectorSpan ℝ S) ≤ 3 := by
    simpa [hV3] using Submodule.finrank_le (vectorSpan ℝ S)
  have hge : 3 ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
    by_contra hlt
    have htop : (affineSpan ℝ S : AffineSubspace ℝ V3) ≠ ⊤ := fun hE => by
      have hvs := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V3 V3 hE
      rw [hvs, finrank_top, hV3] at hlt; omega
    have h0 := measure_mono_null (subset_affineSpan ℝ S) (Measure.addHaar_affineSubspace volume _ htop)
    rw [h0] at hv; exact hv.false
  rw [affDim, ite_eq_right hne]; exact_mod_cast le_antisymm hle hge

private theorem finite_quad_lists {s : Set V3} (hs : s.Finite) :
    {y : List V3 | ∃ u0 ∈ s, ∃ u1 ∈ s, ∃ u2 ∈ s, ∃ u3 ∈ s, y = [u0, u1, u2, u3]}.Finite :=
  ((hs.prod (hs.prod (hs.prod hs))).image fun q : V3 × V3 × V3 × V3 => [q.1, q.2.1, q.2.2.1, q.2.2.2]).subset
    fun _ ⟨u0, h0, u1, h1, u2, h2, u3, h3, heq⟩ => ⟨(u0, u1, u2, u3), ⟨h0, h1, h2, h3⟩, heq.symm⟩

private theorem pick_pos {X : Set V3} {fam : Set (Set V3)}
    (hcover : X ⊆ ⋃₀ fam) (hfin : fam.Finite) (hpos : 0 < volume X) :
    ∃ T ∈ fam, 0 < volume T := by
  by_contra hcon; push Not at hcon
  have h0 : volume (⋃₀ fam) = 0 :=
    (measure_sUnion_null_iff hfin.countable).2 fun T hT => le_antisymm (hcon T hT) zero_le
  exact hpos.ne' (measure_mono_null hcover h0)

private theorem coplanar_null {s : Set V3} (hcop : Coplanar s) : volume s = 0 := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  have hne : (affineSpan ℝ ({u, v, w} : Set V3) : AffineSubspace ℝ V3) ≠ ⊤ := fun htop => by
    have hle : vectorSpan ℝ ({u, v, w} : Set V3) ≤ Submodule.span ℝ (({v - u, w - u} : Finset V3) : Set V3) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : u ∈ ({u, v, w} : Set V3)), Submodule.span_le]
      rintro _ ⟨q, rfl | rfl | rfl, rfl⟩
      · simp
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    have hfr := (Submodule.finrank_mono hle).trans (finrank_span_finset_le_card (R := ℝ) ({v - u, w - u} : Finset V3))
    have hcard : ({v - u, w - u} : Finset V3).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have htop' := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V3 V3 htop
    rw [htop', finrank_top, finrank_euclideanSpace_fin] at hfr
    omega
  exact measure_mono_null hsp (Measure.addHaar_affineSubspace volume _ hne)

private theorem barV_entries_dist_le_four {V : Set V3} {u0 u1 u2 u3 : V3}
    (hs : saturated V) (hbar : barV V 3 [u0, u1, u2, u3]) :
    ∀ z ∈ setOfList [u0, u1, u2, u3], dist z u0 ≤ 4 := by
  have hom := OMEGA_LIST_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 hbar
  obtain ⟨y, hyV, hyd⟩ := hs (omegaList V [u0, u1, u2, u3])
  have hlt2 : ∀ w ∈ setOfList [u0, u1, u2, u3], dist (omegaList V [u0, u1, u2, u3]) w < 2 := fun w hw => by
    have hcl : omegaList V [u0, u1, u2, u3] ∈ voronoiClosed V w :=
      Set.mem_sInter.1 hom _ ⟨w, hw, rfl⟩
    linarith [hcl y hyV]
  intro z hz
  have h1 := hlt2 z hz; rw [dist_comm] at h1
  linarith [dist_triangle z (omegaList V [u0, u1, u2, u3]) u0, hlt2 u0 (by simp [setOfList])]

/-! ## AJRIPQN -/

theorem AJRIPQN (V : Set V3) (ul vl : List V3) (i j : ℕ)
    (hs : saturated V) (hp : Packing V) (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (hi : i ∈ ({0, 1, 2, 3, 4} : Set ℕ)) (hj : j ∈ ({0, 1, 2, 3, 4} : Set ℕ))
    (hvol : ¬nullSet (mcell i V ul ∩ mcell j V vl)) :
    i = j ∧ mcell i V ul = mcell j V vl := by
  have hi4 : i ≤ 4 := by simp at hi; omega
  have hj4 : j ≤ 4 := by simp at hj; omega
  have hvolpos : 0 < volume (mcell i V ul ∩ mcell j V vl) :=
    pos_iff_ne_zero.2 fun h0 => hvol h0
  -- Stage 1: pigeonhole over Voronoi cells
  obtain ⟨a, haS⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V3)).1
    ((BOUNDED_MCELL V ul i hs hp hb1).subset inter_subset_left)
  let I1 := {v : V3 | v ∈ V ∧ (voronoiClosed V v ∩ (mcell i V ul ∩ mcell j V vl)).Nonempty}
  have hI1fin : I1.Finite := (KIUMVTC 0 (a + 2) V hp).subset fun z ⟨hzV, x, hxV, hxS⟩ =>
    ⟨hzV, Metric.mem_ball.2 <| by
      have h1 := Metric.mem_closedBall.1 (haS hxS)
      have h2 := Metric.mem_ball.1 (VORONOI_BALL2 V z hs hxV); rw [dist_comm] at h2
      linarith [dist_triangle z x 0]⟩
  obtain ⟨_, ⟨v, hvI1, rfl⟩, hS1pos⟩ := pick_pos (X := mcell i V ul ∩ mcell j V vl)
    (fam := (fun v => voronoiClosed V v ∩ (mcell i V ul ∩ mcell j V vl)) '' I1)
    (fun x hx => by obtain ⟨v, hvV, hvx⟩ := TIWWFYQ V x hp hs; exact ⟨_, ⟨v, ⟨hvV, x, hvx, hx⟩, rfl⟩, hvx, hx⟩)
    (hI1fin.image _) hvolpos
  set S1 := voronoiClosed V v ∩ (mcell i V ul ∩ mcell j V vl)
  -- Stage 2: pigeonhole over Rogers simplices rooted at v
  have hB4fin : {z : V3 | z ∈ V ∧ dist z v ≤ 4}.Finite :=
    (KIUMVTC v 5 V hp).subset fun z ⟨hzV, hdz⟩ => ⟨hzV, Metric.mem_ball.2 (by linarith)⟩
  let I2 := {wl : List V3 | barV V 3 wl ∧ truncateSimplex 0 wl = [v] ∧ (rogers V wl ∩ S1).Nonempty}
  have hI2fin : I2.Finite := (finite_quad_lists hB4fin).subset fun wl ⟨hbar, htr, _⟩ => by
    obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V wl hbar
    have hu0 : u0 = v := by rw [(TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2] at htr; simpa using htr
    have hV := BARV_SUBSET V 3 [u0, u1, u2, u3] hbar
    have hbd := barV_entries_dist_le_four hs hbar
    exact ⟨u0, ⟨hV (by simp [setOfList]), hu0 ▸ hbd u0 (by simp [setOfList])⟩,
      u1, ⟨hV (by simp [setOfList]), hu0 ▸ hbd u1 (by simp [setOfList])⟩,
      u2, ⟨hV (by simp [setOfList]), hu0 ▸ hbd u2 (by simp [setOfList])⟩,
      u3, ⟨hV (by simp [setOfList]), hu0 ▸ hbd u3 (by simp [setOfList])⟩, rfl⟩
  obtain ⟨_, ⟨wl, ⟨hbarw, _, _⟩, rfl⟩, hS2pos⟩ := pick_pos (X := S1)
    (fam := (fun wl => rogers V wl ∩ S1) '' I2)
    (fun x hx => by
      obtain ⟨w, hbw, hxR, htr⟩ := (GLTVHUM_concl V v x ⟨hp, hs⟩ hvI1.1).1 hx.1
      exact ⟨_, ⟨w, ⟨hbw, htr, x, hxR, hx⟩, rfl⟩, hxR, hx⟩)
    (hI2fin.image _) hS1pos
  set S2 := rogers V wl ∩ S1
  -- Stage 3: trim away other Rogers simplices
  obtain ⟨w0, w1, w2, w3, hwl⟩ := BARV_3_EXPLICIT V wl hbarw
  have hB12fin : {z : V3 | z ∈ V ∧ dist z w0 ≤ 12}.Finite :=
    (KIUMVTC w0 15 V hp).subset fun z ⟨hzV, hdz⟩ => ⟨hzV, Metric.mem_ball.2 (by linarith)⟩
  let I3 := {kl : List V3 | barV V 3 kl ∧ (rogers V kl ∩ S2).Nonempty}
  have hI3fin : I3.Finite := (finite_quad_lists hB12fin).subset fun kl ⟨hbarK, p, hpK, hpS2⟩ => by
    obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V kl hbarK
    have hVK := BARV_SUBSET V 3 [u0, u1, u2, u3] hbarK
    have hVW := BARV_SUBSET V 3 wl hbarw
    have hpKu0 : p ∈ voronoiClosed V u0 :=
      (GLTVHUM_concl V u0 p ⟨hp, hs⟩ (hVK (by simp [setOfList]))).2
        ⟨[u0, u1, u2, u3], hbarK, hpK, (TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2⟩
    have hpW0 : p ∈ voronoiClosed V w0 :=
      (GLTVHUM_concl V w0 p ⟨hp, hs⟩ (hVW (by simp [hwl, setOfList]))).2
        ⟨wl, hbarw, hpS2.1, hwl ▸ (TRUNCATE_SIMPLEX_EXPLICIT_0 w0 w1 w2 w3).2.2.2⟩
    obtain ⟨yp, hypV, hypd⟩ := hs p
    have hd4 := barV_entries_dist_le_four hs hbarK
    have h12 : ∀ z ∈ setOfList [u0, u1, u2, u3], dist z w0 ≤ 12 := fun z hz => by
      have hdu0p : dist u0 p < 2 := by rw [dist_comm]; linarith [hpKu0 yp hypV]
      have hdpw0 : dist p w0 < 2 := by linarith [hpW0 yp hypV]
      linarith [hd4 z hz, dist_triangle z u0 w0, dist_triangle u0 p w0]
    exact ⟨u0, ⟨hVK (by simp [setOfList]), h12 u0 (by simp [setOfList])⟩,
      u1, ⟨hVK (by simp [setOfList]), h12 u1 (by simp [setOfList])⟩,
      u2, ⟨hVK (by simp [setOfList]), h12 u2 (by simp [setOfList])⟩,
      u3, ⟨hVK (by simp [setOfList]), h12 u3 (by simp [setOfList])⟩, rfl⟩
  let bad := (fun kl => rogers V kl ∩ rogers V wl) '' (I3 \ {zl | rogers V zl = rogers V wl})
  have hbad0 : volume (⋃₀ bad) = 0 :=
    (measure_sUnion_null_iff ((hI3fin.sdiff.image _).countable)).2 <| by
      rintro _ ⟨kl, ⟨hkl, hne⟩, rfl⟩
      exact coplanar_null (DUUNHOR_concl V kl wl hp hs hkl.1 hbarw hne)
  set S3 := S2 \ ⋃₀ bad
  have hS3pos : 0 < volume S3 := by rwa [measure_sdiff_null hbad0]
  have hS3disj : ∀ kl, barV V 3 kl → rogers V kl ≠ rogers V wl → S3 ∩ rogers V kl = ∅ := fun kl hbk hne =>
    Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨hxS2, hxnot⟩, hxK⟩ =>
      hxnot ⟨_, ⟨kl, ⟨⟨hbk, x, hxK, hxS2⟩, hne⟩, rfl⟩, hxK, hxS2.1⟩
  -- Stage 4: pigeonhole over the 5 Marchal cells of wl
  let I4 := {k : ℕ | k ≤ 4 ∧ (mcell k V wl ∩ S3).Nonempty}
  obtain ⟨_, ⟨k, ⟨hk4, _⟩, rfl⟩, hS4pos⟩ := pick_pos (X := S3)
    (fam := (fun k => mcell k V wl ∩ S3) '' I4)
    (fun x hx => by
      obtain ⟨m, hm4, hxm⟩ := SLTSTLO1 V wl x hs hp hbarw hx.1.1
      exact ⟨_, ⟨m, ⟨hm4, x, hxm, hx⟩, rfl⟩, hxm, hx⟩)
    (((Set.finite_le_nat 4).subset fun (_ : ℕ) (h : _ ∈ I4) => h.1).image _) hS3pos
  set S4 := mcell k V wl ∩ S3
  -- Stage 5: remove SLTSTLO2 null set and pick witness x₀
  obtain ⟨Z, hZ⟩ := SLTSTLO2 V wl
  have hZ0 : volume Z = 0 := (hZ 0 hs hp hbarw).1
  set S5 := S4 \ Z
  have hS5pos : 0 < volume S5 := by rwa [measure_sdiff_null hZ0]
  obtain ⟨x₀, hx₀⟩ : S5.Nonempty := Set.ne_empty_iff_nonempty.1 fun hE => by
    rw [hE, measure_empty] at hS5pos; exact hS5pos.false
  have hdim : affDim (rogers V wl) = 3 :=
    volPosLtAffDim3 (rogers V wl) (lt_of_lt_of_le hS5pos (measure_mono fun _ h => h.1.2.1.1))
  -- Symmetric cell-matching lemma for both (ul, i) and (vl, j)
  have hmatch : ∀ (w : List V3) (m : ℕ), barV V 3 w → m ≤ 4 → x₀ ∈ mcell m V w →
      m = k ∧ mcell m V w = mcell k V wl := fun w m hbw hm4 hx₀m => by
    have hm_in : m ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by simp; omega
    obtain ⟨_, ⟨p, ⟨hpIcc, hpfix⟩, rfl⟩, hx₀R⟩ :=
      Set.mem_sUnion.1 (QZKSYKG2 hs hp hbw hm_in hx₀m)
    have hnem : mcell m V w ≠ ∅ := Set.ne_empty_iff_nonempty.2 ⟨x₀, hx₀m⟩
    have hbarp : barV V 3 (leftActionList p w) := QZKSYKG1 hs hp hbw hm_in hnem hpIcc hpfix rfl
    have hReq : rogers V (leftActionList p w) = rogers V wl := by
      by_contra hneq
      exact Set.notMem_empty x₀ (hS3disj _ hbarp hneq ▸ ⟨hx₀.1.2, hx₀R⟩)
    have hRV : mcell m V (leftActionList p w) = mcell m V w := RVFXZBU_p14 hm_in hs hp hbw hpIcc hpfix
    have hDD : mcell m V (leftActionList p w) = mcell m V wl :=
      DDZUPHJ V _ wl m hs hp hm4 hbarp hbarw hReq (hReq ▸ hdim) (hRV ▸ hnem)
    have hcell : mcell m V w = mcell m V wl := hRV.symm.trans hDD
    obtain ⟨i', hi'⟩ := (hZ x₀ hs hp hbarw).2 ⟨hx₀.1.2.1.1, hx₀.2⟩
    have hmk : m = k := (hi'.2 m ⟨hm4, hcell ▸ hx₀m⟩).trans (hi'.2 k ⟨hk4, hx₀.1.1⟩).symm
    exact ⟨hmk, hmk ▸ hcell⟩
  have ⟨hik, hci⟩ := hmatch ul i hb1 hi4 hx₀.1.2.1.2.2.1
  have ⟨hjk, hcj⟩ := hmatch vl j hb2 hj4 hx₀.1.2.1.2.2.2
  exact ⟨hik.trans hjk.symm, hci.trans hcj.symm⟩

end Kepler.Text
