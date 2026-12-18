module

public import Kepler.Text.Packing.Ox3q1h.WedgePrep

@[expose] public section

/-!
# 4-Cell Domain Bounds and Quarter-Cell Estimates (`Kepler.Text.Packing.Ox3q1h.CellDomain`)

Establishes edge-length and circumradius domain bounds for non-null 4-cells around
a spine (`MCELL4_DOMAIN`, `radius_le_circumradius_all`), matches dihedral angles
with `azim_mcell` (`c_4_azim_mcell_dih_y`), and proves the quarter-cell `gg_mcell`
bounds (`GG_MCELL_QUARTER`, `GG_MCELL_BETA`, `GG_MCELL_NONBETA`, `real_model_gamma_qu`).
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

private theorem p25rpi_mem6 {V : Set V3} {u0 u1 : V3} {f : ℕ → V3} {i : ℕ}
    (hp : Packing V) (hs : saturated V)
    (hcc4 : ccCell V [u0, u1, f i] = mcell4 V [u0, u1, f i, f (i + 1)])
    (hnull : ¬ nullSet (ccCell V [u0, u1, f i]))
    (hbar4 : barV V 3 [u0, u1, f i, f (i + 1)])
    {p q : V3} (hp4 : p ∈ setOfList [u0, u1, f i, f (i + 1)])
    (hq4 : q ∈ setOfList [u0, u1, f i, f (i + 1)]) (hpq : p ≠ q) :
    ({p, q} : Set V3) ∈ criticalEdgeX V (ccCell V [u0, u1, f i]) ↔ criticalEdgeY (dist p q) := by
  rw [critical_edgeX_critical_edge_y]
  refine ⟨fun h => h.2, fun hc => ⟨?_, hc⟩⟩
  rw [hcc4]
  exact (BumpP4.MCELL4_EDGE V _ p q hp hs (hcc4 ▸ hnull) hbar4).mpr
    ⟨hpq, by rintro _ (rfl | rfl); exact hp4; exact hq4⟩

private theorem p25rpi_wtcount6_core (B : Set (Set V3)) (u0 u1 : V3) (f : ℕ → V3)
    (i : ℕ) (hB : B.Finite)
    (hE0 : ({u0, u1} : Set V3) ∈ B ↔ criticalEdgeY (dist u0 u1))
    (hE1 : ({u0, f i} : Set V3) ∈ B ↔ criticalEdgeY (dist u0 (f i)))
    (hE2 : ({u0, f (i + 1)} : Set V3) ∈ B ↔ criticalEdgeY (dist u0 (f (i + 1))))
    (hE3 : ({u1, f i} : Set V3) ∈ B ↔ criticalEdgeY (dist u1 (f i)))
    (hE4 : ({u1, f (i + 1)} : Set V3) ∈ B ↔ criticalEdgeY (dist u1 (f (i + 1))))
    (hE5 : ({f i, f (i + 1)} : Set V3) ∈ B ↔ criticalEdgeY (dist (f i) (f (i + 1))))
    (h01 : u0 ≠ u1) (h02 : u0 ≠ f i) (h03 : u0 ≠ f (i + 1))
    (h13 : u1 ≠ f i) (h14 : u1 ≠ f (i + 1)) (h34 : f i ≠ f (i + 1)) :
    Set.ncard (({{f i, f (i + 1)}, {u1, f (i + 1)}, {u1, f i},
      {u0, f (i + 1)}, {u0, f i}, {u0, u1}} : Set (Set V3)) ∩ B) =
      wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
  have step : ∀ (e : Set V3) (S : Set (Set V3)), e ∉ S →
      (insert e S ∩ B).ncard = (if e ∈ B then 1 else 0) + (S ∩ B).ncard := fun e S he => by
    rw [CARD_INSERT_INTER e S B hB]; simp only [he, not_false_eq_true, and_true]
    split_ifs <;> omega
  have step1 : ({{u0, u1}} ∩ B).ncard = if ({u0, u1} : Set V3) ∈ B then 1 else 0 := by
    rw [show ({{u0, u1}} : Set (Set V3)) = insert {u0, u1} ∅ by ext; simp, step _ _ (by simp)]
    simp
  rw [step _ _ (by simp [Set.pair_eq_pair_iff, eq_comm, h02, h03, h13, h14, h34]),
    step _ _ (by simp [Set.pair_eq_pair_iff, eq_comm, h01, h03, h13, h14, h34]),
    step _ _ (by simp [Set.pair_eq_pair_iff, eq_comm, h01, h02, h13, h14]),
    step _ _ (by simp [Set.pair_eq_pair_iff, eq_comm, h01, h02, h03, h14, h34]),
    step _ _ (by simp [Set.pair_eq_pair_iff, eq_comm, h01, h02, h13]),
    step1, hE0, hE1, hE2, hE3, hE4, hE5]
  unfold wtcount6Y wtcount3Y; split_ifs <;> omega

theorem critical_weight_wtcount6_y (V : Set V3) (u0 u1 w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n)
    (h4 : cc_4 V u0 u1 f i) (_hcey : criticalEdgeY (dist u0 u1)) :
    criticalWeight V (ccCell V [u0, u1, f i]) =
      1 / (wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))) := by
  obtain ⟨-, -, -, -, -, hcc4, -, -, hleafA, hleafB, hnull, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hdA := LEAF_DOMAIN V [u0, u1, f i] hs hp hleafA
  have hdB := LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hleafB
  have ne_of_d2 : ∀ {a b : V3}, (2 : ℝ) ≤ dist a b → a ≠ b := fun h he => by
    rw [he, dist_self] at h; linarith
  have hu01 : u0 ≠ u1 := ne_of_d2 hdA.2.2.2.1
  have hu02 : u0 ≠ f i := ne_of_d2 hdA.2.2.1
  have hu03 : u0 ≠ f (i + 1) := ne_of_d2 hdB.2.2.1
  have hu13 : u1 ≠ f i := ne_of_d2 hdA.2.1
  have hu14 : u1 ≠ f (i + 1) := ne_of_d2 hdB.2.1
  have hu34 : f i ≠ f (i + 1) := LEAF_RANK_SUC_INJ V u0 u1 w0 n f i hp hs hr hnc hn
  let E6 : Set (Set V3) := {{f i, f (i + 1)}, {u1, f (i + 1)}, {u1, f i},
    {u0, f (i + 1)}, {u0, f i}, {u0, u1}}
  have hsub6 : criticalEdgeX V (ccCell V [u0, u1, f i]) ⊆ E6 := by
    rintro _ ⟨p, q, rfl, hEd, -, -⟩
    rw [hcc4, BumpP4.MCELL4_EDGE V _ p q hp hs (hcc4 ▸ hnull) hbar4] at hEd
    obtain ⟨hpq, hsub⟩ := hEd
    have hp4 : p = u0 ∨ p = u1 ∨ p = f i ∨ p = f (i + 1) := by simpa [setOfList] using hsub (by simp)
    have hq4 : q = u0 ∨ q = u1 ∨ q = f i ∨ q = f (i + 1) := by simpa [setOfList] using hsub (by simp)
    rcases hp4 with rfl | rfl | rfl | rfl <;> rcases hq4 with rfl | rfl | rfl | rfl <;>
      first | (simp [E6, Set.pair_eq_pair_iff]; done) | exact absurd rfl hpq
  have heq : criticalEdgeX V (ccCell V [u0, u1, f i]) =
      E6 ∩ criticalEdgeX V (ccCell V [u0, u1, f i]) := (Set.inter_eq_right.mpr hsub6).symm
  change 1 / ((criticalEdgeX V (ccCell V [u0, u1, f i])).ncard : ℝ) = _
  rw [heq]
  exact congrArg (fun x : ℕ => (1 : ℝ) / (x : ℝ))
    (p25rpi_wtcount6_core _ u0 u1 f i ((Set.toFinite E6).subset hsub6)
      (p25rpi_mem6 hp hs hcc4 hnull hbar4 (by simp [setOfList]) (by simp [setOfList]) hu01)
      (p25rpi_mem6 hp hs hcc4 hnull hbar4 (by simp [setOfList]) (by simp [setOfList]) hu02)
      (p25rpi_mem6 hp hs hcc4 hnull hbar4 (by simp [setOfList]) (by simp [setOfList]) hu03)
      (p25rpi_mem6 hp hs hcc4 hnull hbar4 (by simp [setOfList]) (by simp [setOfList]) hu13)
      (p25rpi_mem6 hp hs hcc4 hnull hbar4 (by simp [setOfList]) (by simp [setOfList]) hu14)
      (p25rpi_mem6 hp hs hcc4 hnull hbar4 (by simp [setOfList]) (by simp [setOfList]) hu34)
      hu01 hu02 hu03 hu13 hu14 hu34)

theorem c_4_azim_mcell_dih_y (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (_hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (h4 : cc_4 V u0 u1 f i) :
    azim_mcell V f u0 u1 i =
      dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
  obtain ⟨-, -, -, -, hwsub, hcc4, hcolA, hcolB, -, -, hnull, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hreu : azim_mcell V f u0 u1 i = azim u0 u1 (f i) (f (i + 1)) :=
    LEAF_RANK_REUHADY V [u0, u1] w0 n f i hn hp hs hsize hnc hr
  have hlt := MCELL4_AZIM_LT_PI V [u0, u1, f i, f (i + 1)] w0 n f i hp hs hr hbar4 hnc
    hn (hcc4 ▸ hnull) (hcc4 ▸ hwsub)
  rw [hreu, azim_dihv_same hcolA hcolB hlt]
  exact DIHV_EQ_DIH_Y_4PT_B u0 u1 (f i) (f (i + 1)) hcolA hcolB

theorem NOT_COPLANAR_IMP_CARD4_ALT (u0 u1 u2 u3 : V3)
    (hnc : ¬ Coplanar ({u0, u1, u2, u3} : Set V3)) :
    Set.ncard ({u0, u1, u2, u3} : Set V3) = 4 := by
  have cop3 : ∀ a b c : V3, ({u0, u1, u2, u3} : Set V3) = {a, b, c} → False :=
    fun a b c h => hnc (h ▸ coplanar_triple a b c)
  have h01 : u0 ≠ u1 := fun h => cop3 u0 u2 u3 (by subst h; ext; simp)
  have h02 : u0 ≠ u2 := fun h => cop3 u0 u1 u3 (by subst h; ext; simp; tauto)
  have h03 : u0 ≠ u3 := fun h => cop3 u0 u1 u2 (by subst h; ext; simp; tauto)
  have h12 : u1 ≠ u2 := fun h => cop3 u0 u1 u3 (by subst h; ext; simp)
  have h13 : u1 ≠ u3 := fun h => cop3 u0 u1 u2 (by subst h; ext; simp; tauto)
  have h23 : u2 ≠ u3 := fun h => cop3 u0 u1 u2 (by subst h; ext; simp)
  rw [Set.ncard_insert_of_notMem (by simp [h01, h02, h03]),
    Set.ncard_insert_of_notMem (by simp [h12, h13]),
    Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]

private theorem p25_mem_affSpan3 {a u v p : V3}
    (hp : (p - a : V3) ∈ Submodule.span ℝ ({u - a, v - a} : Set V3)) :
    p ∈ (affineSpan ℝ ({a, u, v} : Set V3) : Set V3) := by
  rw [show p = (p -ᵥ a) +ᵥ a from (vsub_vadd p a).symm]
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (mem_affineSpan ℝ (by simp))
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (by simp : a ∈ ({a, u, v} : Set V3))]
  refine Submodule.span_mono ?_ hp
  rintro _ (rfl | rfl); exact ⟨u, by simp, rfl⟩; exact ⟨v, by simp, rfl⟩

theorem p25_affdep4_coplanar {a b c d : V3}
    (h : affineDependent ({a, b, c, d} : Set V3)) :
    Coplanar ({a, b, c, d} : Set V3) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [show ({a, a, c, d} : Set V3) = {a, c, d} by ext; simp]; exact coplanar_triple a c d
  rcases eq_or_ne a c with rfl | hac
  · rw [show ({a, b, a, d} : Set V3) = {b, a, d} by ext; simp]; exact coplanar_triple b a d
  rcases eq_or_ne a d with rfl | had
  · rw [show ({a, b, c, a} : Set V3) = {b, c, a} by ext; simp]; exact coplanar_triple b c a
  have hdiff : ({a, b, c, d} : Set V3) \ {a} = {b, c, d} := by
    ext z; by_cases hz : z = a <;> simp [hz, hab, hac, had]
  rw [affineDependent,
    affineIndependent_set_iff_linearIndependent_vsub (k := ℝ) (by simp : a ∈ ({a, b, c, d} : Set V3)),
    hdiff, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at h
  by_cases hbb : (b - a : V3) ∈ Submodule.span ℝ ({c - a, d - a} : Set V3)
  · refine ⟨a, c, d, ?_⟩; rintro _ (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact p25_mem_affSpan3 hbb
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
  by_cases hcc : (c - a : V3) ∈ Submodule.span ℝ ({b - a, d - a} : Set V3)
  · refine ⟨a, b, d, ?_⟩; rintro _ (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact p25_mem_affSpan3 hcc
    · exact mem_affineSpan ℝ (by simp)
  by_cases hdd : (d - a : V3) ∈ Submodule.span ℝ ({b - a, c - a} : Set V3)
  · refine ⟨a, b, c, ?_⟩; rintro _ (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact p25_mem_affSpan3 hdd
  exfalso
  have s1 : LinearIndepOn ℝ id ({d - a} : Set V3) := LinearIndepOn.singleton (sub_ne_zero.mpr had.symm)
  have s2 : LinearIndepOn ℝ id ({c - a, d - a} : Set V3) :=
    LinearIndepOn.id_insert s1 fun hm => hcc (Submodule.span_mono (Set.subset_insert _ _) hm)
  exact h (LinearIndepOn.id_insert s2 hbb)

theorem radius_le_circumradius (u0 u1 u2 u3 : V3)
    (hnc : ¬ Coplanar ({u0, u1, u2, u3} : Set V3)) :
    dist u0 u1 ≤ 2 * radV {u0, u1, u2, u3} := by
  have haff : ¬ affineDependent ({u0, u1, u2, u3} : Set V3) := fun hd => hnc (p25_affdep4_coplanar hd)
  have htri := dist_triangle u0 (circumcenter ({u0, u1, u2, u3} : Set V3)) u1
  rw [dist_comm u0 (circumcenter _), ← OAPVION2_concl _ haff u0 (by simp),
    ← OAPVION2_concl _ haff u1 (by simp)] at htri
  linarith

theorem radius_le_circumradius_all (u0 u1 u2 u3 : V3)
    (hnc : ¬ Coplanar ({u0, u1, u2, u3} : Set V3)) :
    dist u0 u1 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u0 u2 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u0 u3 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u1 u2 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u1 u3 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u2 u3 ≤ 2 * radV {u0, u1, u2, u3} := by
  have hperm : ∀ p q r s : V3, ({p, q, r, s} : Set V3) = {u0, u1, u2, u3} →
      dist p q ≤ 2 * radV {u0, u1, u2, u3} := fun p q r s he => by
    have hkey := radius_le_circumradius p q r s (he ▸ hnc); rwa [he] at hkey
  refine ⟨hperm u0 u1 u2 u3 rfl, hperm u0 u2 u1 u3 ?_, hperm u0 u3 u1 u2 ?_,
    hperm u1 u2 u0 u3 ?_, hperm u1 u3 u0 u2 ?_, hperm u2 u3 u0 u1 ?_⟩ <;>
    (ext; simp; tauto)

theorem MCELL4_DOMAIN (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (_hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (h4 : cc_4 V u0 u1 f i) :
    2 * hminus ≤ dist u0 u1 ∧ dist u0 u1 ≤ 2 * hplus ∧
      2 ≤ dist u0 (f i) ∧ dist u0 (f i) < 2 * Real.sqrt 2 ∧
      2 ≤ dist u0 (f (i + 1)) ∧ dist u0 (f (i + 1)) < 2 * Real.sqrt 2 ∧
      2 ≤ dist (f i) (f (i + 1)) ∧ dist (f i) (f (i + 1)) < 2 * Real.sqrt 2 ∧
      2 ≤ dist u1 (f i) ∧ dist u1 (f i) < 2 * Real.sqrt 2 ∧
      2 ≤ dist u1 (f (i + 1)) ∧ dist u1 (f (i + 1)) < 2 * Real.sqrt 2 ∧
      rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) < 2 ∧
      0 < deltaY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
  obtain ⟨-, hhl4, -, hncop, -, -, -, -, -, -, -, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  obtain ⟨-, hd02, hd03, hd12, hd13, hd23⟩ :=
    p25m_card4_ne (NOT_COPLANAR_IMP_CARD4_ALT u0 u1 (f i) (f (i + 1)) hncop)
  have hset4 := BARV3_SET_OF_LIST4 V [u0, u1, f i, f (i + 1)] hp hbar4
  have hsub := BARV_SUBSET V 3 [u0, u1, f i, f (i + 1)] hbar4
  have hge2 : ∀ p q : V3, p ∈ ({u0, u1, f i, f (i + 1)} : Set V3) →
      q ∈ ({u0, u1, f i, f (i + 1)} : Set V3) → p ≠ q → 2 ≤ dist p q :=
    fun p q hp1 hp2 hne => hp.dist_ge_two (hsub (hset4 ▸ hp1)) (hsub (hset4 ▸ hp2)) hne
  have hrad : radV ({u0, u1, f i, f (i + 1)} : Set V3) < Real.sqrt 2 := hset4 ▸ hhl4
  have haff : ¬ affineDependent ({u0, u1, f i, f (i + 1)} : Set V3) := fun hd => hncop (p25_affdep4_coplanar hd)
  have hnn0 : 0 ≤ radV ({u0, u1, f i, f (i + 1)} : Set V3) := by
    rw [OAPVION2_concl _ haff u0 (by simp)]; exact dist_nonneg
  have h6 := radius_le_circumradius_all u0 u1 (f i) (f (i + 1)) hncop
  refine ⟨hcey.1, hcey.2,
    hge2 u0 (f i) (by simp) (by simp) hd02, by linarith [h6.2.1],
    hge2 u0 (f (i + 1)) (by simp) (by simp) hd03, by linarith [h6.2.2.1],
    hge2 (f i) (f (i + 1)) (by simp) (by simp) hd23, by linarith [h6.2.2.2.2.2],
    hge2 u1 (f i) (by simp) (by simp) hd12, by linarith [h6.2.2.2.1],
    hge2 u1 (f (i + 1)) (by simp) (by simp) hd13, by linarith [h6.2.2.2.2.1], ?_,
    (coplanar_delta_y u0 u1 (f i) (f (i + 1))).mp hncop⟩
  have hG := GDRQXLGv3 u0 u1 (f i) (f (i + 1)) hncop
  simp only [pow_two] at hG
  change rad2XP25 _ _ _ _ _ _ < 2
  rw [← hG, ← pow_two]
  have hsq := (sq_lt_sq₀ hnn0 (Real.sqrt_nonneg 2)).mpr hrad
  rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

theorem real_model_azim_c4 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i → azim_mcell V f u0 u1 i < 2.8 := by
  intro i h4
  have hbox := MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rw [c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4]
  have hle8 : ∀ q : ℝ, q < 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := fun _ hq => by
    rw [mi_sqrt8_eq]; exact hq.le
  exact proj_bank_BIXPCGW6652007036a2 hnl _ _ _ _ _ _ hbox.1 hbox.2.1 hbox.2.2.1
    (hle8 _ hbox.2.2.2.1) hbox.2.2.2.2.1 (hle8 _ hbox.2.2.2.2.2.1)
    hbox.2.2.2.2.2.2.1 (hle8 _ hbox.2.2.2.2.2.2.2.1)
    hbox.2.2.2.2.2.2.2.2.2.2.1 (hle8 _ hbox.2.2.2.2.2.2.2.2.2.2.2.1)
    hbox.2.2.2.2.2.2.2.2.1 (hle8 _ hbox.2.2.2.2.2.2.2.2.2.1)

theorem gammaX_gamma4fgcy_ALT (V : Set V3) (X : Set V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hX : X = mcell4 V [u0, u1, u2, u3]) (hn : ¬ nullSet X) :
    gammaX V X lmfun =
      gamma4fgcyP25 (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
        (dist u1 u3) (dist u1 u2) lmfun :=
  (gammaX_gamm4fgcy (V := V) (X := X) (ul := [u0, u1, u2, u3]) (u0 := u0) (u1 := u1) (u2 := u2)
    (u3 := u3) (i := 4) (y1 := dist u0 u1) (y2 := dist u0 u2) (y3 := dist u0 u3)
    (y4 := dist u2 u3) (y5 := dist u1 u3) (y6 := dist u1 u2)
    hs hp hb (by omega) hX hn rfl rfl rfl rfl rfl rfl rfl).2

theorem GG_MCELL_QUARTER (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (_hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (h4 : cc_4 V u0 u1 f i)
    (hd1 : dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus)
    (hd2 : dist u0 (f (i + 1)) < 2 * hminus) (hd3 : dist u1 (f (i + 1)) < 2 * hminus)
    (hd4 : dist (f i) (f (i + 1)) < 2 * hminus)
    (hr : leaf_rank V [u0, u1] w0 n f) :
    gg_mcell V f u0 u1 i =
      gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun := by
  obtain ⟨-, -, -, -, -, hcc4, -, -, -, -, hnull, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hwt : wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 1 := by
    simp only [wtcount6Y, wtcount3Y, hcey, ↓reduceIte,
      show ¬ criticalEdgeY (dist u0 (f i)) from fun hc => not_lt.mpr hc.1 hd1.1,
      show ¬ criticalEdgeY (dist u0 (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd2,
      show ¬ criticalEdgeY (dist (f i) (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd4,
      show ¬ criticalEdgeY (dist u1 (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd3,
      show ¬ criticalEdgeY (dist u1 (f i)) from fun hc => not_lt.mpr hc.1 hd1.2]
  rw [cc_4_cc_cell V u0 u1 w0 n f i hp hs hper (LEAF_RANK_LEAF V u0 u1 w0 n f i hr) hr hnc hn h4,
    critical_weight_wtcount6_y V u0 u1 w0 n f i hp hs hr hnc hn h4 hcey, hwt,
    CC_4_BETA_BUMP_0 V u0 u1 w0 n f i hp hs hr hnc hn h4 (fun hc => not_lt.mpr hc.2.1.1 hd4),
    gammaX_gamma4fgcy_ALT V _ u0 u1 (f i) (f (i + 1)) hs hp hbar4 hcc4 hnull]
  norm_num

theorem GG_MCELL_BETA (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (_hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (h4 : cc_4 V u0 u1 f i)
    (hd1 : dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus)
    (hd2 : dist u0 (f (i + 1)) < 2 * hminus) (hd3 : dist u1 (f (i + 1)) < 2 * hminus)
    (hcey' : criticalEdgeY (dist (f i) (f (i + 1))))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    gg_mcell V f u0 u1 i =
      gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun / 2 +
        bump (dist u0 u1 / 2) - bump (dist (f i) (f (i + 1)) / 2) := by
  obtain ⟨-, -, -, -, -, hcc4, -, -, -, -, hnull, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hwt : wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 2 := by
    simp only [wtcount6Y, wtcount3Y, hcey, hcey', ↓reduceIte,
      show ¬ criticalEdgeY (dist u0 (f i)) from fun hc => not_lt.mpr hc.1 hd1.1,
      show ¬ criticalEdgeY (dist u0 (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd2,
      show ¬ criticalEdgeY (dist u1 (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd3,
      show ¬ criticalEdgeY (dist u1 (f i)) from fun hc => not_lt.mpr hc.1 hd1.2]
  have hwb : betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) =
      bump (dist u0 u1 / 2) - bump (dist (f i) (f (i + 1)) / 2) := by
    rw [p25w3_betaBumpV1_cc4 V u0 u1 w0 n f i hp hs hr hnc hn h4]
    simp only [hcey, hcey', hd1.1, hd2, hd1.2, hd3, and_self, ↓reduceIte]
  rw [cc_4_cc_cell V u0 u1 w0 n f i hp hs hper (LEAF_RANK_LEAF V u0 u1 w0 n f i hr) hr hnc hn h4,
    critical_weight_wtcount6_y V u0 u1 w0 n f i hp hs hr hnc hn h4 hcey,
    gammaX_gamma4fgcy_ALT V _ u0 u1 (f i) (f (i + 1)) hs hp hbar4 hcc4 hnull, hwb, hwt]
  ring

theorem GG_MCELL_NONBETA (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (_hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (h4 : cc_4 V u0 u1 f i)
    (hnot : ¬ ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
      dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
      criticalEdgeY (dist (f i) (f (i + 1)))))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    gg_mcell V f u0 u1 i =
      gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun /
        (wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))) := by
  obtain ⟨-, -, -, -, -, hcc4, -, -, -, -, hnull, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hwb : betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) = 0 := by
    rw [p25w3_betaBumpV1_cc4 V u0 u1 w0 n f i hp hs hr hnc hn h4]
    simp only [show ¬(criticalEdgeY (dist u0 u1) ∧ criticalEdgeY (dist (f i) (f (i + 1))) ∧
      dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
      dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) from
        fun ⟨_, h2, h3, h4', h5, h6⟩ => hnot ⟨⟨h3, h5⟩, h4', h6, h2⟩, ↓reduceIte]
  rw [cc_4_cc_cell V u0 u1 w0 n f i hp hs hper (LEAF_RANK_LEAF V u0 u1 w0 n f i hr) hr hnc hn h4,
    critical_weight_wtcount6_y V u0 u1 w0 n f i hp hs hr hnc hn h4 hcey,
    gammaX_gamma4fgcy_ALT V _ u0 u1 (f i) (f (i + 1)) hs hp hbar4 hcc4 hnull, hwb]
  ring

theorem GG_MCELL_GENERAL (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (h4 : cc_4 V u0 u1 f i)
    (hr : leaf_rank V [u0, u1] w0 n f) :
    gg_mcell V f u0 u1 i =
      gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun /
        (wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))) +
        beta_bumpA_yP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
  by_cases hfull : criticalEdgeY (dist u0 u1) ∧ criticalEdgeY (dist (f i) (f (i + 1))) ∧
      dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
      dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus
  · obtain ⟨hc1, hc4, hd02, hd03, hd16, hd15⟩ := hfull
    have hwt : wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 2 := by
      simp only [wtcount6Y, wtcount3Y, hc1, hc4, ↓reduceIte,
        show ¬ criticalEdgeY (dist u0 (f i)) from fun hc => not_lt.mpr hc.1 hd02,
        show ¬ criticalEdgeY (dist u0 (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd03,
        show ¬ criticalEdgeY (dist u1 (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd15,
        show ¬ criticalEdgeY (dist u1 (f i)) from fun hc => not_lt.mpr hc.1 hd16]
    have hb : beta_bumpA_yP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) =
        bump (dist u0 u1 / 2) - bump (dist (f i) (f (i + 1)) / 2) := by
      simp only [beta_bumpA_yP25, hc1, hd02, hd03, hc4, hd15, hd16, ↓reduceIte]; ring
    rw [GG_MCELL_BETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
      ⟨hd02, hd16⟩ hd03 hd15 hc4 hr, hwt, hb]; ring
  · rw [GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
      (fun hc => hfull ⟨hcey, hc.2.2.2, hc.1.1, hc.2.1, hc.1.2, hc.2.2.1⟩) hr]
    have hb0 : beta_bumpA_yP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 0 := by
      simp only [beta_bumpA_yP25, hcey, ↓reduceIte]
      split_ifs with e2 e3 e4 e5 e6
      · exact absurd ⟨hcey, e4, e2, e3, e6, e5⟩ hfull
      all_goals ring
    rw [hb0, add_zero]

theorem real_model_gamma_qu (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i →
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus →
      -0.0057 ≤ gg_mcell V f u0 u1 i := by
  rintro i h4 ⟨⟨hd02, hd12⟩, hd03, hd13, hd23⟩
  rw [GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    ⟨hd02, hd12⟩ hd03 hd13 hd23 hr]
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, hd23lo, -, hd12lo, -, hd13lo, -, -, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hbank := proj_bank_BIXPCGW9455898160 hnl (dist u0 u1) (dist u0 (f i))
    (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
    hlo1 hhi1 hd02lo hd02.le hd03lo hd03.le hd23lo hd23.le hd13lo hd13.le hd12lo hd12.le
  change -0.0057 ≤ gamma4fgcy _ _ _ _ _ _ lmfun; linarith

theorem ETA_Y_POS_LE_ALT (u0 u1 u2 : V3) :
    0 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) :=
  Real.sqrt_nonneg _

theorem ETA_Y_LEMMA (u0 u1 u2 : V3) (r : ℝ) (hnc : ¬ Collinear3 u0 u1 u2)
    (hr : 0 < r) (hrl : r ≤ hl [u0, u1, u2]) :
    r ^ 2 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) ^ 2 := by
  have hset : setOfList [u0, u1, u2] = {u0, u1, u2} := by ext; simp [setOfList]
  rw [← RADV_ETAY u0 u1 u2 hnc]
  exact (sq_le_sq₀ hr.le ((RADV_ETAY u0 u1 u2 hnc).symm ▸ ETA_Y_POS_LE_ALT u0 u1 u2)).mpr (hset ▸ hrl)

theorem ETA_Y_LEMMA_ALT (u0 u1 u2 : V3) (r : ℝ) (hnc : ¬ Collinear3 u0 u1 u2)
    (hrl : hl [u0, u1, u2] ≤ r) :
    eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) ^ 2 ≤ r ^ 2 := by
  have hset : setOfList [u0, u1, u2] = {u0, u1, u2} := by ext; simp [setOfList]
  have hnn : 0 ≤ radV ({u0, u1, u2} : Set V3) := (RADV_ETAY u0 u1 u2 hnc).symm ▸ ETA_Y_POS_LE_ALT u0 u1 u2
  have hrl' : radV ({u0, u1, u2} : Set V3) ≤ r := hset ▸ hrl
  rw [← RADV_ETAY u0 u1 u2 hnc]
  exact (sq_le_sq₀ hnn (hnn.trans hrl')).mpr hrl'

theorem real_model_fhbv2 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, (cc_4 V u0 u1 f i ∧
          (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
          dist (f i) (f (i + 1)) < 2 * hminus) ∧
        ¬ (hl [u0, u1, f (i + 1)] < 1.34) →
      0.0057 ≤ gg_mcell V f u0 u1 i := by
  rintro i ⟨⟨h4, ⟨hd02, hd12⟩, hd03, hd13, hd23⟩, heta⟩
  rw [GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    ⟨hd02, hd12⟩ hd03 hd13 hd23 hr]
  have hbox := MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  obtain ⟨-, -, -, -, -, -, -, hcolB, -, -, -, -⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hETAge : (1.34 : ℝ) ≤ eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) := by
    rw [← RADV_ETAY u0 u1 (f (i + 1)) hcolB, ← show setOfList [u0, u1, f (i + 1)] = {u0, u1, f (i + 1)} by
      ext; simp [setOfList]]
    exact not_lt.mp heta
  rcases proj_bank_FHBVYXZv2a hnl (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
      hbox.1 hbox.2.1 hbox.2.2.1 hd02.le hbox.2.2.2.2.1 hd03.le hbox.2.2.2.2.2.2.1 hd23.le
      hbox.2.2.2.2.2.2.2.2.2.2.1 hd13.le hbox.2.2.2.2.2.2.2.2.1 hd12.le with hdisj | hdisj | hdisj
  · change 0.0057 ≤ gamma4fgcy _ _ _ _ _ _ lmfun; linarith
  · exact absurd hdisj (not_lt.mpr hbox.2.2.2.2.2.2.2.2.2.2.2.2.1.le)
  · exact absurd hdisj (not_lt.mpr ((sq_le_sq₀ (by norm_num) (ETA_Y_POS_LE_ALT _ _ _)).mpr hETAge))

theorem p25w4_deltaX_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := by unfold deltaX; ring

theorem p25w4_dihY_sym23 (a b c d e g : ℝ) : dihY a b c d e g = dihY a c b d g e := by
  change dihXf _ _ _ _ _ _ = dihXf _ _ _ _ _ _
  unfold dihXf
  rw [p25w4_deltaX_sym23, show deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
    deltaX4 (a * a) (c * c) (b * b) (d * d) (g * g) (e * e) by unfold deltaX4; ring]

theorem p25w4_deltaX_sym26 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x6 x5 x4 x3 x2 := by unfold deltaX; ring

theorem p25w4_dihY_sym26 (a b c d e g : ℝ) : dihY a b c d e g = dihY a g e d c b := by
  change dihXf _ _ _ _ _ _ = dihXf _ _ _ _ _ _
  unfold dihXf
  rw [p25w4_deltaX_sym26, show deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
    deltaX4 (a * a) (g * g) (e * e) (d * d) (c * c) (b * b) by unfold deltaX4; ring]

theorem p25w4_rad2YP25_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y3 y2 y4 y6 y5 := by
  unfold rad2YP25 rad2XP25 rad2X
  rw [show rhoX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
    rhoX (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) by unfold rhoX; ring,
    p25w4_deltaX_sym23]

theorem p25w4_gamma4fgcy_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 f = gamma4fgcyP25 y1 y3 y2 y4 y6 y5 f := by
  unfold gamma4fgcyP25 vol4fP25 volY volXf solY
  rw [p25w4_deltaX_sym23]; simp only [p25w4_dihY_sym23, p25w4_dihY_sym26]; ring

theorem real_model_fhbv2_sym (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, (cc_4 V u0 u1 f i ∧
          (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
          dist (f i) (f (i + 1)) < 2 * hminus) ∧
        ¬ (hl [u0, u1, f i] < 1.34) →
      0.0057 ≤ gg_mcell V f u0 u1 i := by
  rintro i ⟨⟨h4, ⟨hd02, hd12⟩, hd03, hd13, hd23⟩, heta⟩
  rw [GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    ⟨hd02, hd12⟩ hd03 hd13 hd23 hr]
  obtain ⟨-, -, -, -, -, -, hcolA, -, -, -, -, -⟩ := CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hETAge : (1.34 : ℝ) ≤ eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) := by
    rw [← RADV_ETAY u0 u1 (f i) hcolA, ← show setOfList [u0, u1, f i] = {u0, u1, f i} by
      ext; simp [setOfList]]
    exact not_lt.mp heta
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, hd23lo, -, hd12lo, -, hd13lo, -, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rcases proj_bank_FHBVYXZv2a hnl (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
      (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1)))
      hlo1 hhi1 hd03lo hd03.le hd02lo hd02.le hd23lo hd23.le hd12lo hd12.le hd13lo hd13.le with
      hdisj | hdisj | hdisj
  · change (0.0057 : ℝ) < gamma4fgcyP25 _ _ _ _ _ _ lmfun at hdisj
    rw [p25w4_gamma4fgcy_sym23] at hdisj; linarith
  · change rad2YP25 _ _ _ _ _ _ > 2 at hdisj
    rw [p25w4_rad2YP25_sym23] at hdisj; linarith
  · exact absurd hdisj (not_lt.mpr ((sq_le_sq₀ (by norm_num) (ETA_Y_POS_LE_ALT _ _ _)).mpr hETAge))

theorem CC_3_PROPS (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1))
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (hn : 1 < n)
    (hno4 : ¬ cc_4 V u0 u1 f i) :
    ccKe V [u0, u1, f i] = 3 ∧
      barV V 3 (ccUh V [u0, u1, f i]) ∧
      barV V 3 (ccUh V [u1, u0, f (i + 1)]) ∧
      betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) = 0 ∧
      betaBumpV1 V {u0, u1} (ccCell V [u1, u0, f (i + 1)]) = 0 ∧
      ccKe V [u1, u0, f (i + 1)] = 3 ∧
      ccCell V [u0, u1, f i] ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      ccCell V [u1, u0, f (i + 1)] ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      ccCell V [u0, u1, f i] ≠ ccCell V [u1, u0, f (i + 1)] ∧
      ¬ Collinear3 u0 u1 (f i) ∧ ¬ Collinear3 u0 u1 (f (i + 1)) ∧
      hl [u0, u1, f i] < Real.sqrt 2 ∧ hl [u0, u1, f (i + 1)] < Real.sqrt 2 ∧
      hl [u1, u0, f (i + 1)] < Real.sqrt 2 ∧
      leaf V [u0, u1, f i] ∧ leaf V [u0, u1, f (i + 1)] ∧
      leaf V [u1, u0, f (i + 1)] ∧
      2 ≤ dist u0 u1 ∧ 2 ≤ dist u0 (f i) ∧ 2 ≤ dist u0 (f (i + 1)) ∧
      2 ≤ dist u1 (f i) ∧ 2 ≤ dist u1 (f (i + 1)) ∧
      dist u0 u1 ≤ 2 * Real.sqrt 2 ∧ dist u0 (f i) ≤ 2 * Real.sqrt 2 ∧
      dist u0 (f (i + 1)) ≤ 2 * Real.sqrt 2 ∧
      dist u1 (f i) ≤ 2 * Real.sqrt 2 ∧
      dist u1 (f (i + 1)) ≤ 2 * Real.sqrt 2 ∧
      eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) < Real.sqrt 2 ∧
      eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) < Real.sqrt 2 ∧
      ¬ nullSet (ccCell V [u0, u1, f i]) ∧
      ¬ nullSet (ccCell V [u1, u0, f (i + 1)]) ∧
      azim_mcell V f u0 u1 i = azim u0 u1 (f i) (f (i + 1)) ∧
      (∃ y4, 2 ≤ y4 ∧ y4 ≤ 2 * Real.sqrt 2 ∧
        0 < deltaY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
          (dist u1 (f (i + 1))) (dist u1 (f i)) ∧
        dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
            (dist u1 (f (i + 1))) (dist u1 (f i)) ≤ azim u0 u1 (f i) (f (i + 1)) ∧
        2 ≤ rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
          (dist u1 (f (i + 1))) (dist u1 (f i)) ∧
        (azim u0 u1 (f i) (f (i + 1)) < Real.pi ∧
            dist (f i) (f (i + 1)) ≤ 2 * Real.sqrt 2 →
          y4 = dist (f i) (f (i + 1)))) := by
  simp only [cc_4] at hno4
  obtain ⟨hk3b, hk3a, hsubA, hsubB, hne⟩ :=
    NO_4CELL_IMP_K3 V (wedgeGe u0 u1 (f i) (f (i + 1))) [u0, u1] w0 n f i hp hs hr hnc rfl hn hno4
  simp only [elV, List.getD_cons_zero, List.getD_cons_succ] at hk3b hk3a hsubA hsubB hne
  have hleafA := LEAF_RANK_LEAF V u0 u1 w0 n f i hr
  have hleafB := LEAF_RANK_LEAF V u0 u1 w0 n f (i + 1) hr
  have hleafB2 := (ZASUVOR hp hs hleafB).1
  have hbarA := (Classical.choose_spec (cc_uh_exists V [u0, u1, f i]) hp hs hleafA).1
  have hbarB := (Classical.choose_spec (cc_uh_exists V [u1, u0, f (i + 1)]) hp hs hleafB2).1
  have hnnA := CC_CELL_NOT_NULLSET (V := V) (ul := [u0, u1, f i]) hp hs hleafA
  have hnnB := CC_CELL_NOT_NULLSET (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB2
  have hbb : ∀ {wl : List V3}, ccKe V wl = 3 → barV V 3 (ccUh V wl) → ¬ nullSet (ccCell V wl) →
      betaBumpV1 V {u0, u1} (ccCell V wl) = 0 := fun {wl} hk3 hbar hnn => by
    have h3 : ccCell V wl = mcell 3 V (ccUh V wl) := by
      show mcell (ccKe V wl) V (ccUh V wl) = _; rw [hk3]
    rw [h3]; exact BumpP4.MCELL_BUMP_0 V (ccUh V wl) {u0, u1} 3 (by omega) hp hs hbar (h3 ▸ hnn)
  obtain ⟨-, hd12i, hd02i, hd01i, hi12, hi02, hi01, hetai⟩ := LEAF_DOMAIN V [u0, u1, f i] hs hp hleafA
  obtain ⟨-, hd12s, hd02s, -, hi12s, hi02s, -, hetas⟩ := LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hleafB
  obtain ⟨y4, hy4a, hy4b, hy4c, hy4d, hy4e, hy4f⟩ :=
    WEDGE3_Y4 V f w0 n i u0 u1 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist u1 (f (i + 1))) (dist u1 (f i)) hnl hn hp hs hnc hr hcey hno4 rfl rfl rfl rfl rfl
  exact ⟨hk3a, hbarA, hbarB, hbb hk3a hbarA hnnA, hbb hk3b hbarB hnnB, hk3b, hsubA, hsubB, hne,
    by simpa using GBEWYFX hp hs hleafA, by simpa using GBEWYFX hp hs hleafB,
    hleafA.2, hleafB.2, hleafB2.2, hleafA, hleafB, hleafB2,
    hd01i, hd02i, hd02s, hd12i, hd12s, hi01.le, hi02.le, hi02s.le, hi12.le, hi12s.le,
    hetai, hetas, hnnA, hnnB,
    LEAF_RANK_REUHADY V [u0, u1] w0 n f i hn hp hs hsize hnc hr,
    ⟨y4, hy4a, hy4b, hy4c, hy4d, hy4e, fun h => hy4f h.1 h.2⟩⟩

theorem real_model_gckb (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, 0.606 ≤ azim_mcell V f u0 u1 i := by
  intro i
  have hbank := proj_bank_GCKBQEA hnl
  have hle8 : ∀ q : ℝ, q ≤ 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := fun _ hq => mi_sqrt8_eq.symm ▸ hq
  by_cases h4 : cc_4 V u0 u1 f i
  · obtain ⟨hlo1, hhi1, hd02lo, hd02hi, hd03lo, hd03hi, hd23lo, hd23hi, hd12lo, hd12hi,
      hd13lo, hd13hi, -, -⟩ :=
      MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
    rw [c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4]
    linarith [hbank _ _ _ _ _ _ hlo1 hhi1 hd02lo (hle8 _ hd02hi.le) hd03lo (hle8 _ hd03hi.le)
      hd23lo (hle8 _ hd23hi.le) hd13lo (hle8 _ hd13hi.le) hd12lo (hle8 _ hd12hi.le)]
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hd02lo, hd03lo, hd12lo, hd13lo, -, hd02hi, hd03hi, hd12hi, hd13hi,
      -, -, -, -, haz, y4, hy4lo, hy4hi, -, hdih, -, -⟩ :=
      CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn h4
    rw [haz]
    linarith [hbank _ _ _ _ _ _ hcey.1 hcey.2 hd02lo (hle8 _ hd02hi) hd03lo (hle8 _ hd03hi)
      hy4lo (hle8 _ hy4hi) hd13lo (hle8 _ hd13hi) hd12lo (hle8 _ hd12hi)]

private theorem p25w6_order_azim_sum2pi0 (x y z : V3) (n : ℕ) (g : ℕ → V3)
    (h1 : ¬ Collinear3 x y z) (h2 : ∀ i, i < n → ¬ Collinear3 x y (g i))
    (h3 : g n = g 0) (hn : 1 < n)
    (h4 : ∀ j k, j < n → k < n → j < k → azim x y z (g j) < azim x y z (g k)) :
    ∑ i ∈ Finset.Icc 0 (n - 1), azim x y (g i) (g (i + 1)) = 2 * Real.pi := by
  have key : ∀ p q, p < q → q < n → azim x y (g p) (g q) = azim x y z (g q) - azim x y z (g p) :=
    fun p q hpq hqn => by
      have h := AZIM_BASE_SHIFT_LE x y z (g p) (g p) (g q) h1 (h2 p (by omega)) (h2 p (by omega))
        (h2 q hqn) le_rfl (h4 p q (by omega) hqn hpq).le
      rw [azim_self] at h; linarith
  have hIcc : Finset.Icc 0 (n - 1) = Finset.range n := by ext; simp; omega
  have tel : ∀ m, m ≤ n - 1 → ∑ i ∈ Finset.range m, azim x y (g i) (g (i + 1)) =
      azim x y z (g m) - azim x y z (g 0) := by
    intro m hm; induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega), key k (k + 1) (by omega) (by omega)]; ring
  rw [hIcc, show n = n - 1 + 1 by omega, Finset.sum_range_succ, tel (n - 1) le_rfl,
    show n - 1 + 1 = n by omega, h3]
  have hpos : 0 < azim x y (g 0) (g (n - 1)) := by
    rw [key 0 (n - 1) (by omega) (by omega)]; linarith [h4 0 (n - 1) (by omega) (by omega) (by omega)]
  have hc := azim_compl (h2 0 (by omega)) (h2 (n - 1) (by omega))
  simp only [hpos.ne', ↓reduceIte] at hc
  rw [key 0 (n - 1) (by omega) (by omega)] at hc; linarith

theorem real_model_sum_azim (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (_hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (_hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∑ i ∈ Finset.Icc 0 (n - 1), azim_mcell V f u0 u1 i = 2 * Real.pi := by
  have hcol : ∀ i, i < n → ¬ Collinear3 u0 u1 (f i) :=
    fun i _ => LEAF_RANK_COLLINEAR V [u0, u1] w0 n f i hp hs hr
  rw [← p25w6_order_azim_sum2pi0 u0 u1 w0 n f hnc hcol (by simpa using hr.2.1 0) hn hr.2.2]
  exact Finset.sum_congr rfl fun i _ => LEAF_RANK_REUHADY V [u0, u1] w0 n f i hn hp hs hsize hnc hr

theorem pkLeafRankCriticalEdge (V : Set V3) (hp : Packing V) (hs : saturated V)
    (hcc : ¬ cellClusterInequality V) (hnl : pack_nonlinear_non_ox3q1h) :
    ∃ u0 u1 n w0 f : _, 1 < n ∧ HasSizeP25 (s_leaf V [u0, u1]) n ∧ u0 ≠ u1 ∧
      hminus ≤ hl [u0, u1] ∧ hl [u0, u1] ≤ hplus ∧
      ¬ Collinear3 u0 u1 w0 ∧ leaf_rank V [u0, u1] w0 n f ∧
      u0 ∈ V ∧ u1 ∈ V ∧ periodic f n ∧
      (∀ j, leaf V [u0, u1, f j]) ∧ criticalEdgeY (dist u0 u1) ∧
      ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i < 0 := by
  have hnot : ¬ ∀ u0 u1 : V3, u0 ≠ u1 → hminus ≤ hl [u0, u1] → hl [u0, u1] ≤ hplus →
      0 ≤ setSum {X | {u0, u1} ∈ edgeX V X ∧ X ∈ mcellSet V} fun X =>
        gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X :=
    fun h => hcc (CELL_CLUSTER_ESTIMATE_REDUCE V hp hs h)
  push Not at hnot
  obtain ⟨u0, u1, hu0ne, hlo, hhi, hneg⟩ := hnot
  set n : ℕ := (s_leaf V [u0, u1]).ncard
  have hsize : HasSizeP25 (s_leaf V [u0, u1]) n := ⟨S_LEAF_FINITE V [u0, u1] hp hs, rfl⟩
  have hn1 : 1 < n := by
    by_contra hle; push Not at hle
    exact not_le.mpr hneg (CELL_CLUSTER_N_LE_1 V u0 u1 hnl hp hs hlo hhi hle)
  have hw0 : ∃ w0 : V3, ¬ Collinear3 u0 u1 w0 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, (u1 - u0 : V3).ofLp i ≠ 0 := by
      by_contra h; push Not at h; exact sub_ne_zero.mpr hu0ne.symm (by ext j; exact h j)
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := by fin_cases i <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    refine ⟨u0 + WithLp.toLp 2 (Pi.single j (1 : ℝ)), fun hc => ?_⟩
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hu0ne.symm).mp hc
    rw [add_sub_cancel_left] at hc
    have h0 : (0 : ℝ) = c * (u1 - u0 : V3).ofLp i := by
      simpa [Pi.single_eq_of_ne hj.symm] using congrFun (congrArg WithLp.ofLp hc) i
    have hc0 : c = 0 := (mul_eq_zero.mp h0.symm).resolve_right hi
    have h1 : (1 : ℝ) = 0 := by
      simpa [hc0, Pi.single_eq_same] using congrFun (congrArg WithLp.ofLp hc) j
    exact one_ne_zero h1
  obtain ⟨w0, hnc⟩ := hw0
  obtain ⟨f, hfimg, hfper, hfmono⟩ := LEAF_RANKING_LEMMA V [u0, u1] w0 n (by omega) hp hs hsize hnc
  have hr : leaf_rank V [u0, u1] w0 n f := ⟨hfimg, hfper, hfmono⟩
  have hleaf : ∀ j, leaf V [u0, u1, f j] := fun j => (LEAF_RANK_S_LEAF V [u0, u1] w0 n f j hr).1
  have hsub := BARV_SUBSET V 2 [u0, u1, f 0] (hleaf 0).1
  have hmem0 : u0 ∈ V := hsub (by simp [setOfList])
  have hmem1 : u1 ∈ V := hsub (by simp [setOfList])
  have hneg2 : ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i < 0 := by
    have hgg : ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i =
        setSum {X : Set V3 | X ∈ mcellSet V ∧ ({u0, u1} : Set V3) ∈ edgeX V X}
          (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) :=
      LEAF_RANK_GG_SUM V [u0, u1] w0 n f hn1 hp hs hsize hmem0 hmem1 hnc hr
    rw [hgg]; convert hneg using 1
    exact p25w3_setSum_congr (by ext X; exact and_comm)
  exact ⟨u0, u1, n, w0, f, hn1, hsize, hu0ne, hlo, hhi, hnc, hr, hmem0, hmem1,
    LEAF_RANK_PERIODIC V [u0, u1] w0 n f hr, hleaf, ⟨by linarith [HL_2 u0 u1], by linarith [HL_2 u0 u1]⟩, hneg2⟩

theorem pkLeafRankAzimPointwise (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (_hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, azim_mcell V f u0 u1 i = azim u0 u1 (f i) (f (i + 1)) :=
  fun i => LEAF_RANK_REUHADY V [u0, u1] w0 n f i hn hp hs hsize hnc hr

theorem LEAF_RANK_PROPS (V : Set V3) (hp : Packing V) (hs : saturated V)
    (hcc : ¬ cellClusterInequality V) (hnl : pack_nonlinear_non_ox3q1h) :
    ∃ u0 u1 n w0 f : _, 1 < n ∧ HasSizeP25 (s_leaf V [u0, u1]) n ∧ u0 ≠ u1 ∧
      hminus ≤ hl [u0, u1] ∧ hl [u0, u1] ≤ hplus ∧
      ¬ Collinear3 u0 u1 w0 ∧ leaf_rank V [u0, u1] w0 n f ∧
      u0 ∈ V ∧ u1 ∈ V ∧ periodic f n ∧
      (∀ j, leaf V [u0, u1, f j]) ∧ criticalEdgeY (dist u0 u1) ∧
      ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i < 0 ∧
      ∑ i ∈ Finset.Icc 0 (n - 1), azim_mcell V f u0 u1 i = 2 * Real.pi ∧
      (∀ i, azim_mcell V f u0 u1 i = azim u0 u1 (f i) (f (i + 1))) ∧
      cc_bool_model_v11 (cc_data_v8 V f u0 u1) ∧
      cc_bool_prep_v11 (cc_data_v8 V f u0 u1) := by
  obtain ⟨u0, u1, n, w0, f, hn, hsize, hu0ne, hlo, hhi, hnc, hr, h0, h1, hper,
    hleaf, hcey, hneg⟩ := pkLeafRankCriticalEdge V hp hs hcc hnl
  exact ⟨u0, u1, n, w0, f, hn, hsize, hu0ne, hlo, hhi, hnc, hr, h0, h1, hper,
    hleaf, hcey, hneg,
    real_model_sum_azim V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr,
    pkLeafRankAzimPointwise V u0 u1 w0 n f hn hp hs hsize h0 h1 hper hnc hcey hr,
    cc_bool_model_data V f w0 n u0 u1 hnl hn hp hs hsize h0 h1 hnc hcey hr,
    cc_prep_model_data V f w0 n u0 u1 hn hp hs hnc hr⟩

theorem ox3q1h_merge_combine {τ c1 c2 c3 c4 b1 b2 b3 b4 d1 d2 d3 d4 y12 y23 y34 y41 : ℝ}
    {Y bbA bbB γβ γ2 γ3 γ4 dih1 dih2 dih3 dih4 a12 a14 a23 a34 b12 b14 b23 b34 : ℝ}
    (hsum : dih1 + dih2 + dih3 + dih4 = 2 * Real.pi)
    (hbeta : γβ / 2 + (bbA - bbB) + τ * dih1 + b1 * Y + c1 * (a12 + a14 + b14 + b12) + d1 > 0)
    (hq2 : γ2 + τ * dih2 + b2 * Y + c2 * (a23 + a12 + b12 + b23) + d2 > 0)
    (hq3 : γ3 + τ * dih3 + b3 * Y + c3 * (a34 + a23 + b23 + b34) + d3 > 0)
    (hq4 : γ4 + τ * dih4 + b4 * Y + c4 * (a14 + a34 + b34 + b14) + d4 > 0)
    (hconst : 2 * Real.pi * τ + (b1 + b2 + b3 + b4) * Y + 2 * (c1 + c2) * y12
        + 2 * (c2 + c3) * y23 + 2 * (c3 + c4) * y34 + 2 * (c4 + c1) * y41
        + (d1 + d2 + d3 + d4) < 0)
    (hy12 : y12 = (a12 + b12) / 2) (hy23 : y23 = (a23 + b23) / 2)
    (hy34 : y34 = (a34 + b34) / 2) (hy41 : y41 = (a14 + b14) / 2) :
    0 < γβ / 2 + (bbA - bbB) + γ2 + γ3 + γ4 := by
  have h1 : τ * dih1 + τ * dih2 + τ * dih3 + τ * dih4 = 2 * Real.pi * τ := by
    linear_combination τ * hsum
  have h2 : c1 * (a12 + a14 + b14 + b12) + c2 * (a23 + a12 + b12 + b23)
      + c3 * (a34 + a23 + b23 + b34) + c4 * (a14 + a34 + b34 + b14) =
      2 * (c1 + c2) * y12 + 2 * (c2 + c3) * y23 + 2 * (c3 + c4) * y34 + 2 * (c4 + c1) * y41 := by
    rw [hy12, hy23, hy34, hy41]; ring
  linarith

end Kepler.Text
