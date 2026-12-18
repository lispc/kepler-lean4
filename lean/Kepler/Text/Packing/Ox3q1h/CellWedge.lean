/-
Kepler.Text.Packing.Ox3q1h.CellWedge — Modular `OXLZLEZ` / 3q1h cell-cluster layer.
-/
module

public import Kepler.Text.Packing.Ox3q1h.LeafOrder

@[expose] public section

/-!
# Cell-Wedge Classification and Boolean Model Data (`Kepler.Text.Packing.Ox3q1h.CellWedge`)

Classifies 3-cells and 4-cells occupying consecutive leaf wedges (`K4_CC_WIM`,
`K3_CC_WIM_ALT`, `NO_4CELL_IMP_K3`), links the spine cluster to `JSPEVYT_EXPLICIT`,
and proves the boolean model and preparation invariants (`cc_bool_model_data`,
`cc_prep_model_data`) for the periodic cell-cluster model `cc_data_v8`.
-/

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

private theorem cw_ccCell_eq_mcell4 {V : Set V3} {ul : List V3} (hk : ccKe V ul = 4) :
    ccCell V ul = mcell4 V (ccUh V ul) := by
  show mcell (ccKe V ul) V (ccUh V ul) = _; rw [hk]; simp [mcell]

private theorem cw_bar_uh {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl : leaf V ul) : barV V 3 (ccUh V ul) :=
  ((Classical.choose_spec (cc_uh_exists V ul)) hp hs hl).1

private theorem cw_el_uh {V : Set V3} {a b c : V3} (hp : Packing V) (hs : saturated V)
    (hl : leaf V [a, b, c]) :
    elV (ccUh V [a, b, c]) 0 = a ∧ elV (ccUh V [a, b, c]) 1 = b ∧ elV (ccUh V [a, b, c]) 2 = c :=
  EL_CC_UH hp hs hl

private theorem cw_f_suc_pre {n : ℕ} {f : ℕ → V3} (hn : 1 < n) (hper : periodic f n) (i : ℕ) :
    f (i + (n - 1) + 1) = f i := by
  rw [show i + (n - 1) + 1 = i + n - 1 + 1 by omega]; exact F_SUC_PRE (by omega) hper i

private theorem cw_f_ne_shift {V : Set V3} {u0 u1 w0 : V3} {n d : ℕ} {f : ℕ → V3}
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (hd0 : 0 < d) (hdn : d < n) (i : ℕ) :
    f (i + d) ≠ f i := by
  intro heq
  have haz : azim u0 u1 (f i) (f (i + d)) = 0 := by rw [heq]; exact azim_self _ _ _
  exact MOD_INJ1_ALT_p25 (by omega) hdn (by omega) i
    ((LEAF_RANK_AZIM_INJ V [u0, u1] w0 n f i (i + d) hs hp (by omega) hnc hr).1 haz)

theorem LEAF_RANK4_CHI_MSB (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n) (_hi : i < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    0 < chiMsb [elV ul 0, elV ul 1, f i] (f (i + 1)) := by
  have hlt := MCELL4_AZIM_LT_PI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hnz : azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ≠ 0 := fun hc => by
    have heq := (LEAF_RANK_AZIM_INJ V ul w0 n f i (i + 1) hs hp (by omega) hnc hr).mp hc
    exact MOD_INJ1_ALT_p25 (by omega) hn (by omega) i heq
  have hcol : ∀ k, ¬ Collinear3 0 (elV ul 1 - elV ul 0) (f k - elV ul 0) := fun k hc =>
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f k hp hs hr (p25h4_collinear3_zero_sub.mpr hc)
  obtain ⟨t, htpos, hsin⟩ := JBDNJJB (hcol i) (hcol (i + 1))
  have hspos : 0 < Real.sin (azim 0 (elV ul 1 - elV ul 0) (f i - elV ul 0)
      (f (i + 1) - elV ul 0)) := by
    rw [← azim_sub_self]
    exact Real.sin_pos_of_pos_of_lt_pi
      (lt_of_le_of_ne (azim_nonneg _ _ _ _) hnz.symm) hlt
  change 0 < (crossProduct ((elV ul 1 - elV ul 0 : V3) : Fin 3 → ℝ)
      ((f i - elV ul 0 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((f (i + 1) - elV ul 0 : V3) : Fin 3 → ℝ)
  nlinarith [htpos, hspos, hsin]

theorem LEAF_RANK4_CHI_MSB_ALT (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    0 < chiMsb [elV ul 0, elV ul 1, f i] (f (i + 1)) := by
  obtain ⟨j, hjlt, hfj, hfsj⟩ := PERIODIC_REDUCE_MOD (by omega)
    (LEAF_RANK_PERIODIC V ul w0 n f hr) i
  rw [hfj, hfsj]
  exact LEAF_RANK4_CHI_MSB V ul w0 n f j hp hs hb hr hnc hn hjlt hnn (hfj ▸ hfsj ▸ hw)

theorem CC_CELL_WEDGE_MATCH_UH (V : Set V3) (ul : List V3) (u0 u1 w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i j : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (he : ({u0, u1} : Set V3) = {elV ul 0, elV ul 1})
    (hw : ccCell V [u0, u1, f j] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)))
    (hk : ccKe V [u0, u1, f j] = 4) :
    ({f j, (ccUh V [u0, u1, f j]).getD 3 0} : Set V3) = {f i, f (i + 1)} := by
  have hswap := Set.pair_eq_pair_iff.mp he
  have hleafj : leaf V [elV ul 0, elV ul 1, f j] :=
    s_leaf_leaf V _ _ (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f j hr)
  have hlL : leaf V [u0, u1, f j] := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hleafj
    · exact (ZASUVOR hp hs hleafj).1
  have hcc := cw_ccCell_eq_mcell4 hk
  have hnncc : ¬ nullSet (mcell4 V (ccUh V [u0, u1, f j])) := hcc ▸ CC_CELL_NOT_NULLSET hp hs hlL
  obtain ⟨e0, e1, e2⟩ := cw_el_uh hp hs hlL
  have hst : ({elV ul 0, elV ul 1} : Set V3) ∈ edgeX V (mcell4 V (ccUh V [u0, u1, f j])) := by
    have h9 := STEM_EDGEX (V := V) (ul := [u0, u1, f j]) hp hs hlL
    change ({elV (ccUh V [u0, u1, f j]) 0, elV (ccUh V [u0, u1, f j]) 1} : Set V3) ∈ _ at h9
    rw [e0, e1, hcc] at h9; rwa [← he]
  obtain ⟨vl, hbarvl, hv0, hv1, hcarr⟩ :=
    MCELL4_EDGE_FIRST hs hp (cw_bar_uh hp hs hlL) hst
  have hv0' : elV vl 0 = elV ul 0 := hv0.symm
  have hv1' : elV vl 1 = elV ul 1 := hv1.symm
  have hnn : ¬ nullSet (mcell4 V vl) := hcarr ▸ hnncc
  have hr' : leaf_rank V [elV vl 0, elV vl 1] w0 n f := by rw [hv0', hv1']; exact hr
  have hnc0 : ¬ Collinear3 (elV vl 0) (elV vl 1) w0 := by rw [hv0', hv1']; exact hnc
  have hwvl : mcell4 V vl ⊆ wedgeGe (elV vl 0) (elV vl 1) (f i) (f (i + 1)) := by
    rw [hv0', hv1', ← hcarr, ← hcc]; exact hw
  have hfi := MCELL4_FI V vl w0 n f i hp hs hr' hbarvl hnc0 hn hnn hwvl
  have hfiel := MCELL4_FI_EL V vl w0 n f i hp hs hr' hbarvl hnc0 hn hnn hwvl
  have hsett : ((ccUh V [u0, u1, f j]).toFinset : Set V3) =
      ({u0, u1, f j, (ccUh V [u0, u1, f j]).getD 3 0} : Set V3) := by
    rw [SET_OF_LIST_CC_UH hs hp hlL]
    change ({elV _ 0, elV _ 1, elV _ 2, _} : Set V3) = _
    rw [e0, e1, e2]
  have hinds : ¬ affineDependent ({elV vl 0, elV vl 1, f i, f (i + 1)} : Set V3) := fun haff =>
    hnn (hfi.symm ▸ p25h4_coplanar_hull_null (p25g_affdep4_coplanar haff))
  have hindt : ¬ affineDependent ((ccUh V [u0, u1, f j]).toFinset : Set V3) := fun haff =>
    hnncc (by rw [← hcc, CC_CELL4 hp hs hlL hk, hsett]
              exact p25h4_coplanar_hull_null (p25g_affdep4_coplanar (hsett ▸ haff)))
  have hseteq : ({elV vl 0, elV vl 1, f i, f (i + 1)} : Set V3) =
      ((ccUh V [u0, u1, f j]).toFinset : Set V3) :=
    (CONVEX_HULL_EQ_EQ_SET_EQ _ _ hinds hindt).mp (by rw [← hfi, ← hcarr, ← hcc, CC_CELL4 hp hs hlL hk])
  have hB : ({u0, u1, f i, f (i + 1)} : Set V3) = {elV vl 0, elV vl 1, f i, f (i + 1)} := by
    ext q; rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hv0', hv1', or_left_comm]
  have hcard4 : Set.ncard ({u0, u1, f i, f (i + 1)} : Set V3) = 4 := by
    rw [hB, show ({elV vl 0, elV vl 1, f i, f (i + 1)} : Set V3) =
      insert (elV vl 0) (insert (elV vl 1) ({f i, f (i + 1)} : Set V3)) from rfl, ← hfiel]
    exact MCELL4_CARD4 V vl hp hs hbarvl hnn
  exact (CARD4_IN_PAIRS u0 u1 (f i) (f (i + 1)) (f j) ((ccUh V [u0, u1, f j]).getD 3 0)
    hcard4 (by rw [hB, hseteq, hsett])).symm

theorem K4_CC_WI_ALT (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hk : ccKe V [elV ul 0, elV ul 1, f i] = 4) :
    ccCell V [elV ul 0, elV ul 1, f i] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
  have hfpre := cw_f_suc_pre hn (LEAF_RANK_PERIODIC V [elV ul 0, elV ul 1] w0 n f hr) i
  rcases CC_CELL_SUBSET_WEDGE V ul (elV ul 0) (elV ul 1) w0 n f i hp hs hr hn rfl hnc with
    hgoal | hB
  · exact hgoal
  · exfalso
    have hlL : leaf V [elV ul 0, elV ul 1, f i] :=
      s_leaf_leaf V _ _ (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f i hr)
    obtain ⟨e0, e1, -⟩ := cw_el_uh hp hs hlL
    have hcc := cw_ccCell_eq_mcell4 hk
    have hchi1 : 0 < chiMsb [elV ul 0, elV ul 1, f (i + (n - 1))] (f i) := by
      have h := LEAF_RANK4_CHI_MSB_ALT V (ccUh V [elV ul 0, elV ul 1, f i]) w0 n f
        (i + (n - 1)) hp hs (cw_bar_uh hp hs hlL) (by rw [e0, e1]; exact hr)
        (by rw [e0, e1]; exact hnc) hn (hcc ▸ CC_CELL_NOT_NULLSET hp hs hlL)
        (by rw [e0, e1, hfpre, ← hcc]; exact hB)
      rwa [e0, e1, hfpre] at h
    have hchi2 := K4_CHI_MSB_POS (V := V) (ul := [elV ul 0, elV ul 1, f i]) hp hs hlL hk
    have hm := CC_CELL_WEDGE_MATCH_UH V ul (elV ul 0) (elV ul 1) w0 n f (i + (n - 1)) i hp hs hr
      hnc hn rfl (hfpre.symm ▸ hB) hk
    have hmem : f (i + (n - 1)) ∈ ({f i, (ccUh V [elV ul 0, elV ul 1, f i]).getD 3 0} : Set V3) := by
      rw [hm, hfpre]; exact Set.mem_insert _ _
    rcases hmem with hA' | hB'
    · exact cw_f_ne_shift hp hs hr hnc hn (by omega) (by omega) i hA'
    · have hswap := chi_msb_swap_23 (elV ul 0) (elV ul 1) (f i) (f (i + (n - 1)))
      rw [← Set.mem_singleton_iff.mp hB'] at hchi2; linarith

theorem K4_CC_WIM (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hk : ccKe V [elV ul 1, elV ul 0, f i] = 4) :
    ccCell V [elV ul 1, elV ul 0, f i] ⊆
      wedgeGe (elV ul 0) (elV ul 1) (f (i + (n - 1))) (f i) := by
  have hpair : ({elV ul 1, elV ul 0} : Set V3) = {elV ul 0, elV ul 1} := Set.pair_comm _ _
  rcases CC_CELL_SUBSET_WEDGE V ul (elV ul 1) (elV ul 0) w0 n f i hp hs hr hn hpair hnc with
    hA | hgoal
  · exfalso
    have hlLb : leaf V [elV ul 1, elV ul 0, f i] :=
      (ZASUVOR hp hs (s_leaf_leaf V _ _ (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f i hr))).1
    obtain ⟨g0, g1, g2⟩ := cw_el_uh hp hs hlLb
    have hbuh := cw_bar_uh hp hs hlLb
    have hcc := cw_ccCell_eq_mcell4 hk
    have hnnuh : ¬ nullSet (mcell4 V (ccUh V [elV ul 1, elV ul 0, f i])) :=
      hcc ▸ CC_CELL_NOT_NULLSET hp hs hlLb
    have hsetuh := BARV3_SET_OF_LIST4 V _ hp hbuh
    have hcard' : Set.ncard ((ccUh V [elV ul 1, elV ul 0, f i]).toFinset : Set V3) = 4 := by
      rw [hsetuh]
      exact CC_CELL_EXTREME_CARD (pp := (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0) hp hs hlLb
        (by rw [ite_eq_right (by omega : ccKe V [elV ul 1, elV ul 0, f i] ≠ 3)])
    set vl := [elV ul 0, elV ul 1, f i, (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0]
    have hsE : ((ccUh V [elV ul 1, elV ul 0, f i]).toFinset : Set V3) = (vl.toFinset : Set V3) := by
      rw [hsetuh, g0, g1, g2]; ext q; simp [vl]; tauto
    obtain ⟨hrep1, hrep2⟩ := MCELL4_REPARAM V _ vl hp hs hcard' hsE rfl hnnuh hbuh
    have hchi1 : 0 < chiMsb [elV ul 0, elV ul 1, f i] (f (i + 1)) :=
      LEAF_RANK4_CHI_MSB_ALT V vl w0 n f i hp hs hrep2 hr hnc hn (hrep1 ▸ hnnuh)
        (hrep1 ▸ hcc ▸ hA)
    have hchi2 := K4_CHI_MSB_POS (V := V) (ul := [elV ul 1, elV ul 0, f i]) hp hs hlLb hk
    have hm := CC_CELL_WEDGE_MATCH_UH V ul (elV ul 1) (elV ul 0) w0 n f i i hp hs hr hnc hn
      hpair hA hk
    have hmem : (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0 ∈ ({f i, f (i + 1)} : Set V3) := by
      rw [← hm]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rcases hmem with hu | hu
    · have hmem2 : f (i + 1) ∈ ({f i, (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0} : Set V3) := by
        rw [hm]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      rcases hmem2 with h2' | h2'
      · exact cw_f_ne_shift hp hs hr hnc hn (by omega) hn i h2'
      · exact cw_f_ne_shift hp hs hr hnc hn (by omega) hn i ((Set.mem_singleton_iff.mp h2').trans hu)
    · have hswap := chi_msb_swap_01 (elV ul 1) (elV ul 0) (f i) (f (i + 1))
      rw [Set.mem_singleton_iff.mp hu] at hchi2; linarith
  · exact hgoal

theorem K3_CC_WI_ALT (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hk : ccKe V [elV ul 0, elV ul 1, f i] = 3) :
    ccCell V [elV ul 0, elV ul 1, f i] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
  rcases CC_CELL_SUBSET_WEDGE V ul (elV ul 0) (elV ul 1) w0 n f i hp hs hr hn rfl hnc with
    hgoal | hB
  · exact hgoal
  · exfalso
    have hmem := LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f i hr
    rw [S_LEAF_SET, Set.mem_ofPred_eq] at hmem
    rcases hmem.2 with hd | hd
    · exact absurd (hk.symm.trans hd) (by decide)
    · have hfpre := cw_f_suc_pre hn (LEAF_RANK_PERIODIC V [elV ul 0, elV ul 1] w0 n f hr) i
      exact WEDGE_UNIQUE_CC_CELL V ul w0 n f (i + (n - 1)) i hp hs hr hn hnc
        ⟨hfpre.symm ▸ hB, hfpre.symm ▸ K4_CC_WIM V ul w0 n f i hp hs hr hnc hn hd⟩

theorem K3_CC_WIM_ALT (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hk : ccKe V [elV ul 1, elV ul 0, f i] = 3) :
    ccCell V [elV ul 1, elV ul 0, f i] ⊆
      wedgeGe (elV ul 0) (elV ul 1) (f (i + (n - 1))) (f i) := by
  rcases CC_CELL_SUBSET_WEDGE V ul (elV ul 1) (elV ul 0) w0 n f i hp hs hr hn
      (Set.pair_comm _ _) hnc with hA | hgoal
  · exfalso
    have hmem := LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f i hr
    rw [S_LEAF_SET, Set.mem_ofPred_eq] at hmem
    rcases hmem.2 with hd | hd
    · exact WEDGE_UNIQUE_CC_CELL V ul w0 n f i i hp hs hr hn hnc
        ⟨K4_CC_WI_ALT V ul w0 n f i hp hs hr hnc hn hd, hA⟩
    · exact absurd (hk.symm.trans hd) (by decide)
  · exact hgoal

theorem NO_4CELL_IMP_K3 (V : Set V3) (W : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0)
    (hW : W = wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) (hn : 1 < n)
    (hno4 : ¬ ∃ vl, barV V 3 vl ∧ {elV ul 0, elV ul 1} ∈ edgeX V (mcell4 V vl) ∧
      mcell4 V vl ⊆ W) :
    ccKe V [elV ul 1, elV ul 0, f (i + 1)] = 3 ∧
      ccKe V [elV ul 0, elV ul 1, f i] = 3 ∧
      ccCell V [elV ul 0, elV ul 1, f i] ⊆ W ∧
      ccCell V [elV ul 1, elV ul 0, f (i + 1)] ⊆ W ∧
      ccCell V [elV ul 0, elV ul 1, f i] ≠ ccCell V [elV ul 1, elV ul 0, f (i + 1)] := by
  have hleafA : ∀ j, leaf V [elV ul 0, elV ul 1, f j] :=
    fun j => (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f j hr).1
  have hleafB : ∀ j, leaf V [elV ul 1, elV ul 0, f j] := fun j => (ZASUVOR hp hs (hleafA j)).1
  have hper := LEAF_RANK_PERIODIC V [elV ul 0, elV ul 1] w0 n f hr
  have hfpre : f ((i + 1) + (n - 1)) = f i := by
    rw [show (i + 1) + (n - 1) = i + n - 1 + 1 by omega]; exact F_SUC_PRE (by omega) hper i
  have hkey : ∀ (a b c : V3), leaf V [a, b, c] → ccKe V [a, b, c] = 4 →
      ({a, b} : Set V3) = {elV ul 0, elV ul 1} → ccCell V [a, b, c] ⊆ W → False := by
    intro a b c hlf hk4 hpair hsub
    have hcc := cw_ccCell_eq_mcell4 hk4
    obtain ⟨g0, g1, -⟩ := cw_el_uh hp hs hlf
    have hst := STEM_EDGEX hp hs hlf
    change ({elV (ccUh V [a, b, c]) 0, elV (ccUh V [a, b, c]) 1} : Set V3) ∈ _ at hst
    rw [hcc, g0, g1, hpair] at hst
    exact hno4 ⟨ccUh V [a, b, c], cw_bar_uh hp hs hlf, hst, hcc ▸ hsub⟩
  have hkB : ccKe V [elV ul 1, elV ul 0, f (i + 1)] = 3 :=
    (CC_KE_34 V _).resolve_right fun hk =>
      hkey _ _ _ (hleafB (i + 1)) hk (Set.pair_comm _ _)
        (hW.symm ▸ hfpre ▸ K4_CC_WIM V ul w0 n f (i + 1) hp hs hr hnc hn hk)
  have hkA : ccKe V [elV ul 0, elV ul 1, f i] = 3 :=
    (CC_KE_34 V _).resolve_right fun hk =>
      hkey _ _ _ (hleafA i) hk rfl (hW.symm ▸ K4_CC_WI_ALT V ul w0 n f i hp hs hr hnc hn hk)
  refine ⟨hkB, hkA, hW.symm ▸ K3_CC_WI_ALT V ul w0 n f i hp hs hr hnc hn hkA,
    hW.symm ▸ hfpre ▸ K3_CC_WIM_ALT V ul w0 n f (i + 1) hp hs hr hnc hn hkB, fun heq => ?_⟩
  obtain ⟨gA0, gA1, -⟩ := cw_el_uh hp hs (hleafA i)
  obtain ⟨gB0, gB1, -⟩ := cw_el_uh hp hs (hleafB (i + 1))
  have h01 := (List.cons.inj (FUEIMOV_3 hs hp (hleafA i) (hleafB (i + 1)) hkA
    (by change ({elV _ 0, elV _ 1} : Set V3) = {elV _ 0, elV _ 1}
        rw [gA0, gA1, gB0, gB1, Set.pair_comm]) heq)).1
  exact hnc (collinear3_of_eq h01.symm)

/-- HOL `JSPEVYT`: a non-collinear triangle with `hl ≤ 1.34`, `dist u0 u1 ≥ 2*hminus`, and `dist u0 u2 ≥ 2` satisfies `dist u1 u2 < 2*hminus`. -/
theorem JSPEVYT_EXPLICIT (u0 u1 u2 : V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hnc : ¬ Collinear3 u0 u1 u2) (hhl : hl [u0, u1, u2] ≤ 1.34)
    (h1 : 2 * hminus ≤ dist u0 u1) (h2 : 2 ≤ dist u0 u2) :
    dist u1 u2 < 2 * hminus := by
  have haff : ¬ affineDependent ({u0, u1, u2} : Set V3) :=
    p25_not_affdep3 (ne₁₂_of_not_collinear hnc) (ne₁₃_of_not_collinear hnc)
      (ne₂₃_of_not_collinear hnc) hnc
  have hset : ([u0, u1, u2].toFinset : Set V3) = ({u0, u1, u2} : Set V3) := by ext x; simp
  have heta : eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) ≤ 1.34 := by
    rw [← RADV_ETAY u0 u1 u2 hnc, ← hset]; exact hhl
  have hsqrt8 : (2.68 : ℝ) ≤ Real.sqrt 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.68)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hupper : ∀ a b : V3, a ∈ ({u0, u1, u2} : Set V3) → b ∈ ({u0, u1, u2} : Set V3) →
      dist a b ≤ Real.sqrt 8 := fun a b ha hb => by
    have h := RADV_MONO ({u0, u1, u2} : Set V3) ({a, b} : Set V3) haff
      (by intro z hz; rcases hz with rfl | rfl <;> assumption) (Set.insert_nonempty a {b}).ne_empty
    rw [RADV2, RADV_ETAY u0 u1 u2 hnc] at h; linarith
  by_contra hcon; push Not at hcon
  have hbank := proj_bank_JSPEVYT hnl 1 1 1 (dist u0 u1) (dist u1 u2) (dist u0 u2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h1 (hupper u0 u1 (by simp) (by simp)) hcon (hupper u1 u2 (by simp) (by simp))
    h2 (hupper u0 u2 (by simp) (by simp))
  rw [(mi_eta_y_sym (dist u0 u1) (dist u1 u2) (dist u0 u2)).2] at hbank
  have hnn : 0 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) := Real.sqrt_nonneg _
  nlinarith

theorem CELL_CLUSTER_ESTIMATE_REDUCE (V : Set V3) (_hp : Packing V) (_hs : saturated V)
    (hedge : ∀ u0 u1 : V3, u0 ≠ u1 → hminus ≤ hl [u0, u1] → hl [u0, u1] ≤ hplus →
      0 ≤ setSum {X | {u0, u1} ∈ edgeX V X ∧ X ∈ mcellSet V} fun X =>
        gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) :
    cellClusterInequality V := by
  intro e
  show 0 ≤ setSum {X : Set V3 | e ∈ criticalEdgeX V X ∧ X ∈ mcellSet V}
    (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V e X)
  by_cases hempty : {X : Set V3 | e ∈ criticalEdgeX V X ∧ X ∈ mcellSet V} = ∅
  · rw [hempty]; simp [setSum]
  · obtain ⟨X0, ⟨u, v, rfl, ⟨a, b, heqab, -, -, hab⟩, hlo, hhi⟩, -⟩ :=
      Set.ne_empty_iff_nonempty.mp hempty
    have huv : u ≠ v := by
      rintro rfl
      rcases Set.pair_eq_pair_iff.mp heqab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab (h1.symm.trans h2)
      · exact hab (h2.symm.trans h1)
    have hset : {X : Set V3 | {u, v} ∈ criticalEdgeX V X ∧ X ∈ mcellSet V} =
        {X : Set V3 | {u, v} ∈ edgeX V X ∧ X ∈ mcellSet V} := by
      ext X
      exact ⟨fun ⟨⟨_, _, _, he, _, _⟩, hm⟩ => ⟨he, hm⟩,
             fun ⟨he, hm⟩ => ⟨⟨u, v, rfl, he, hlo, hhi⟩, hm⟩⟩
    rw [hset]; exact hedge u v huv hlo hhi

theorem cc_card_data (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) :
    cc_card_v11 (cc_data_v8 V f u0 u1) = Set.ncard (s_leaf V [u0, u1]) :=
  rfl

theorem cc_real_data (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) :
    cc_azim_v11 (cc_data_v8 V f u0 u1) = azim_mcell V f u0 u1 ∧
      cc_gg_v11 (cc_data_v8 V f u0 u1) = gg_mcell V f u0 u1 ∧
        cc_gg3a_v11 (cc_data_v8 V f u0 u1) =
            (fun i => gammaX V (ccCell V [u0, u1, f i]) lmfun *
              criticalWeight V (ccCell V [u0, u1, f i])) ∧
          cc_gg3b_v11 (cc_data_v8 V f u0 u1) =
            (fun i => gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
              criticalWeight V (ccCell V [u1, u0, f (i + 1)])) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem cc_bool_data (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) :
    cc_subcrit_v11 (cc_data_v8 V f u0 u1) =
        (fun i => dist (f i) (f (i + 1)) < 2 * hminus) ∧
      cc_crit_v11 (cc_data_v8 V f u0 u1) =
        (fun i => 2 * hminus ≤ dist (f i) (f (i + 1)) ∧
          dist (f i) (f (i + 1)) ≤ 2 * hplus) ∧
      cc_supercrit_v11 (cc_data_v8 V f u0 u1) =
        (fun i => 2 * hplus < dist (f i) (f (i + 1))) ∧
      cc_small_v11 (cc_data_v8 V f u0 u1) =
        (fun i => dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
      cc_small_eta_v11 (cc_data_v8 V f u0 u1) =
        (fun i => hl [u0, u1, f i] < 1.34) ∧
      cc_4cell_v11 (cc_data_v8 V f u0 u1) =
        (fun i => ∃ ul, barV V 3 ul ∧ {u0, u1} ∈ edgeX V (mcell4 V ul) ∧
          mcell4 V ul ⊆ wedgeGe u0 u1 (f i) (f (i + 1))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cc_bool_model_data (V : Set V3) (f : ℕ → V3) (w0 : V3) (n : ℕ) (u0 u1 : V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n)
    (h0 : u0 ∈ V) (h1 : u1 ∈ V) (_hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    cc_bool_model_v11 (cc_data_v8 V f u0 u1) := by
  obtain ⟨hsub, hcrit, hsuper, hsmall, heta, h4c⟩ := cc_bool_data V f u0 u1
  have hcard : cc_card_v11 (cc_data_v8 V f u0 u1) = n := hsize.2
  have hper : ∀ i, f (i + n) = f i := hr.2.1
  have hstep : ∀ i, f (i + n + 1) = f (i + 1) := fun i => by
    rw [show i + n + 1 = (i + 1) + n by omega, hper]
  have hmhp : 2 * hminus ≤ 2 * hplus := by
    have : hminus < (1.26 : ℝ) := mi_hminus_lt_h0; change 2 * hminus ≤ 2 * 1.3254; linarith
  refine ⟨by rw [hcard]; omega,
    fun i => by rw [hsub, hcard]; dsimp only; rw [hper, hstep],
    fun i => by rw [hcrit, hcard]; dsimp only; rw [hper, hstep],
    fun i => by rw [hsuper, hcard]; dsimp only; rw [hper, hstep],
    fun i => by rw [hsmall, hcard]; dsimp only; rw [hper],
    fun i => by rw [heta, hcard]; dsimp only; rw [hper],
    fun i => by rw [h4c, hcard]; dsimp only; rw [hper, hstep],
    fun i => by rw [hcrit, hsuper]; rintro ⟨⟨-, hle⟩, hgt⟩; linarith,
    fun i => by rw [hcrit, hsub]; rintro ⟨⟨hge, -⟩, hlt⟩; linarith,
    fun i => by rw [hsuper, hsub]; rintro ⟨hgt, hlt⟩; linarith,
    fun i _ => by
      rw [hsub, hcrit, hsuper]
      rcases lt_or_ge (dist (f i) (f (i + 1))) (2 * hminus) with hlt | hge
      · exact Or.inr (Or.inl hlt)
      · rcases le_or_gt (dist (f i) (f (i + 1))) (2 * hplus) with hle | hgt
        · exact Or.inl ⟨hge, hle⟩
        · exact Or.inr (Or.inr hgt),
    fun i hse => ?_⟩
  rw [heta] at hse; rw [hsmall]
  have hnci := LEAF_RANK_COLLINEAR V [u0, u1] w0 n f i hp hs hr
  have hfiV := S_LEAF_SUBSET_PACKING V [u0, u1] hp hs (LEAF_RANK_S_LEAF V [u0, u1] w0 n f i hr)
  have hd0i : 2 ≤ dist u0 (f i) := hp.dist_ge_two h0 hfiV (ne₁₃_of_not_collinear hnci)
  have hd1i : 2 ≤ dist u1 (f i) := hp.dist_ge_two h1 hfiV (ne₂₃_of_not_collinear hnci)
  rcases le_total (dist u0 (f i)) (dist u1 (f i)) with hle | hge
  · have hfar := JSPEVYT_EXPLICIT u0 u1 (f i) hnl hnci hse.le hcey.1 hd0i
    exact ⟨lt_of_le_of_lt hle hfar, hfar⟩
  · have hnci' : ¬ Collinear3 u1 u0 (f i) := fun h => hnci (by
      show Collinear ℝ ({u0, u1, f i} : Set V3)
      rwa [show ({u0, u1, f i} : Set V3) = {u1, u0, f i} by ext z; simp; tauto])
    have hhl' : hl [u1, u0, f i] ≤ 1.34 := by
      have hset : ([u1, u0, f i].toFinset : Set V3) = ([u0, u1, f i].toFinset : Set V3) := by
        ext x; simp; tauto
      show radV ([u1, u0, f i].toFinset : Set V3) ≤ 1.34; rw [hset]; exact hse.le
    have hfar := JSPEVYT_EXPLICIT u1 u0 (f i) hnl hnci' hhl' (dist_comm u0 u1 ▸ hcey.1) hd1i
    exact ⟨hfar, lt_of_le_of_lt hge hfar⟩

theorem cc_prep_model_data (V : Set V3) (f : ℕ → V3) (w0 : V3) (n : ℕ) (u0 u1 : V3)
    (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hnc : ¬ Collinear3 u0 u1 w0) (hr : leaf_rank V [u0, u1] w0 n f) :
    cc_bool_prep_v11 (cc_data_v8 V f u0 u1) := by
  intro i hqy hnext
  rw [cc_qy_v11] at hqy hnext
  have hper := LEAF_RANK_PERIODIC V [u0, u1] w0 n f hr
  have hleaf : leaf V [u0, u1, f (i + 1)] :=
    s_leaf_leaf V _ _ (LEAF_RANK_S_LEAF V [u0, u1] w0 n f (i + 1) hr)
  rcases CC_KE_34 V [u0, u1, f (i + 1)] with hk3 | hk4
  · have hmem' : f (i + 1) ∈ s_leaf V [u1, u0] :=
      S_LEAF_SYM V u0 u1 hp hs ▸ LEAF_RANK_S_LEAF V [u0, u1] w0 n f (i + 1) hr
    rw [S_LEAF_SET, Set.mem_ofPred_eq] at hmem'
    have hk4b : ccKe V [u1, u0, f (i + 1)] = 4 :=
      hmem'.2.resolve_right fun h4 => absurd (hk3.symm.trans h4) (by decide)
    have hcc' := cw_ccCell_eq_mcell4 hk4b
    have hfpre : f ((i + 1) + (n - 1)) = f i := by
      rw [show (i + 1) + (n - 1) = i + n - 1 + 1 by omega]; exact F_SUC_PRE (by omega) hper i
    have hsub' := hfpre ▸ hcc' ▸ K4_CC_WIM V [u0, u1] w0 n f (i + 1) hp hs hr hnc hn hk4b
    have hleaf' : leaf V [u1, u0, f (i + 1)] := hmem'.1
    have hstem' := STEM_EDGEX hp hs hleaf'
    obtain ⟨g0, g1, -⟩ := cw_el_uh hp hs hleaf'
    change ({elV _ 0, elV _ 1} : Set V3) ∈ _ at hstem'
    rw [hcc', g0, g1, Set.pair_comm] at hstem'
    exact hqy ⟨ccUh V [u1, u0, f (i + 1)], cw_bar_uh hp hs hleaf', hstem', hsub'⟩
  · have hcc := cw_ccCell_eq_mcell4 hk4
    have hstem := STEM_EDGEX hp hs hleaf
    obtain ⟨g0, g1, -⟩ := cw_el_uh hp hs hleaf
    change ({elV _ 0, elV _ 1} : Set V3) ∈ _ at hstem
    rw [hcc, g0, g1] at hstem
    exact hnext ⟨ccUh V [u0, u1, f (i + 1)], cw_bar_uh hp hs hleaf, hstem,
      hcc ▸ K4_CC_WI_ALT V [u0, u1] w0 n f (i + 1) hp hs hr hnc hn hk4⟩

theorem LEAF_DOMAIN (V : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hl' : leaf V ul) :
    ¬ Collinear3 (elV ul 0) (elV ul 1) (elV ul 2) ∧
      2 ≤ dist (elV ul 1) (elV ul 2) ∧ 2 ≤ dist (elV ul 0) (elV ul 2) ∧
      2 ≤ dist (elV ul 0) (elV ul 1) ∧
      dist (elV ul 1) (elV ul 2) < 2 * Real.sqrt 2 ∧
      dist (elV ul 0) (elV ul 2) < 2 * Real.sqrt 2 ∧
      dist (elV ul 0) (elV ul 1) < 2 * Real.sqrt 2 ∧
      eta_y (dist (elV ul 0) (elV ul 1)) (dist (elV ul 0) (elV ul 2))
          (dist (elV ul 1) (elV ul 2)) < Real.sqrt 2 := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · exact absurd hl'.1.1 (by simp)
  · exact absurd hl'.1.1 (by simp)
  · exact absurd hl'.1.1 (by simp)
  · simp only [elV, List.getD_cons_zero, List.getD_cons_succ]
    have hnc : ¬ Collinear3 a b c := fun hcol => GBEWYFX hp hs hl' (by simpa using hcol)
    have hset : ([a, b, c].toFinset : Set V3) = ({a, b, c} : Set V3) := by ext q; simp
    have hrad : radV ({a, b, c} : Set V3) < Real.sqrt 2 := by
      have h2 := hl'.2; rwa [hl, hset] at h2
    have hab := ne₁₂_of_not_collinear hnc
    have hac := ne₁₃_of_not_collinear hnc
    have hbc := ne₂₃_of_not_collinear hnc
    have haff : ¬ affineDependent ({a, b, c} : Set V3) := p25_not_affdep3 hab hac hbc hnc
    have hdist : ∀ p q : V3, p ∈ ({a, b, c} : Set V3) → q ∈ ({a, b, c} : Set V3) →
        dist p q < 2 * Real.sqrt 2 := fun p q hp' hq' => by
      have dp := (OAPVION2_concl ({a, b, c} : Set V3) haff p hp').symm
      have dq := (OAPVION2_concl ({a, b, c} : Set V3) haff q hq').symm
      rw [dist_comm] at dp
      linarith [dist_triangle p (circumcenter ({a, b, c} : Set V3)) q]
    have hmemV : ∀ p ∈ ({a, b, c} : Set V3), p ∈ V := fun p hp' =>
      BARV_SUBSET V 2 [a, b, c] hl'.1 (hset.symm ▸ hp')
    exact ⟨hnc,
      hp.dist_ge_two (hmemV b (by simp)) (hmemV c (by simp)) hbc,
      hp.dist_ge_two (hmemV a (by simp)) (hmemV c (by simp)) hac,
      hp.dist_ge_two (hmemV a (by simp)) (hmemV b (by simp)) hab,
      hdist b c (by simp) (by simp), hdist a c (by simp) (by simp), hdist a b (by simp) (by simp),
      by rw [← RADV_ETAY a b c hnc]; exact hrad⟩
  · exact absurd hl'.1.1 (by simp)

theorem CELL_CLUSTER_N_LE_1 (V : Set V3) (u0 u1 : V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hp : Packing V) (hs : saturated V) (hlo : hminus ≤ hl [u0, u1])
    (hhi : hl [u0, u1] ≤ hplus) (hcard : Set.ncard (s_leaf V [u0, u1]) ≤ 1) :
    0 ≤ setSum {X | {u0, u1} ∈ edgeX V X ∧ X ∈ mcellSet V} fun X =>
      gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X := by
  have hnn_of_edge : ∀ {X}, {u0, u1} ∈ edgeX V X → ¬ nullSet X := fun ⟨_, _, _, ha, _, _⟩ hnull =>
    by rw [VX, ite_eq_left hnull] at ha; exact ha
  by_cases h4 : ∃ ul : List V3, barV V 3 ul ∧ {u0, u1} ∈ edgeX V (mcell4 V ul)
  · obtain ⟨ul, hb, he4⟩ := h4
    obtain ⟨vl, hbvl, hu0, hu1, heq4⟩ := MCELL4_EDGE_FIRST hs hp hb he4
    have h2 := S_LEAF_CARD2 V vl hp hs hbvl (heq4 ▸ hnn_of_edge he4)
    have : elV vl 0 = u0 ∧ elV vl 1 = u1 := ⟨hu0.symm, hu1.symm⟩
    rw [this.1, this.2] at h2; omega
  · unfold setSum; split_ifs with hfin
    · refine Finset.sum_nonneg fun X hXm => ?_
      obtain ⟨hXedge, i, ul, hXeq, hb⟩ := hfin.mem_toFinset.mp hXm
      have hnnX := hnn_of_edge hXedge
      have hi4 : i ≤ 4 := by
        by_contra hgt; push Not at hgt
        refine h4 ⟨ul, hb, ?_⟩
        have hm4 : mcell i V ul = mcell4 V ul := by
          simp only [mcell, ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : i ≠ 1),
            ite_eq_right (by omega : i ≠ 2), ite_eq_right (by omega : i ≠ 3)]
        rwa [hXeq, hm4] at hXedge
      have hcrit : ({u0, u1} : Set V3) ∈ criticalEdgeX V X := ⟨u0, u1, rfl, hXedge, hlo, hhi⟩
      interval_cases i
      · exfalso; have h := BumpP4.EDGE_IMP_K2 V ul 0 hs hp hb (by omega); rw [hXeq, h] at hXedge; exact hXedge
      · exfalso; have h := BumpP4.EDGE_IMP_K2 V ul 1 hs hp hb (by omega); rw [hXeq, h] at hXedge; exact hXedge
      · exact GAMMAX_NO_BETA V ul X {u0, u1} 2 hp hs hb hXeq hnnX (by omega) hcrit
          (TSKAJXY_2 V X ul hnl hs hp hb hXeq)
      · exact GAMMAX_NO_BETA V ul X {u0, u1} 3 hp hs hb hXeq hnnX (by omega) hcrit
          (TSKAJXY_3 V X ul hnl hs hp hb hXeq hnnX)
      · exfalso; rw [hXeq] at hXedge; exact h4 ⟨ul, hb, hXedge⟩
    · exact le_refl _

theorem NOT_COPLANAR_AFF_3 (s : Set V3) (hnc : ¬ Coplanar s) : affDim s = 3 := by
  by_contra hne
  have hsne : s ≠ ∅ := fun he => hnc (he ▸ coplanar_empty)
  have hcast : ((Module.finrank ℝ (vectorSpan ℝ s) : ℕ) : ℤ) ≠ 3 := by
    rwa [affDim_ne_empty hsne] at hne
  have hle : Module.finrank ℝ (vectorSpan ℝ s) ≤ 3 := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (vectorSpan ℝ s)
  obtain ⟨v1, v2, hspan⟩ : ∃ v1 v2 : V3,
      (vectorSpan ℝ s : Submodule ℝ V3) ≤ Submodule.span ℝ ({v1, v2} : Set V3) := by
    by_cases h2 : Module.finrank ℝ (vectorSpan ℝ s) = 2
    · have hb := Module.finBasisOfFinrankEq ℝ (vectorSpan ℝ s) h2
      refine ⟨hb 0, hb 1, fun w hw => ?_⟩
      have hwspan : (⟨w, hw⟩ : ↥(vectorSpan ℝ s)) ∈
          Submodule.span ℝ ({hb 0, hb 1} : Set ↥(vectorSpan ℝ s)) :=
        Submodule.span_mono (fun y hy => by obtain ⟨i, rfl⟩ := hy; fin_cases i <;> simp)
          (hb.span_eq.symm ▸ Submodule.mem_top)
      obtain ⟨r, t, hrt⟩ := Submodule.mem_span_pair.mp hwspan
      exact Submodule.mem_span_pair.mpr ⟨r, t, congrArg Subtype.val hrt⟩
    · obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := ℝ) (V := ↥(vectorSpan ℝ s))).mp (by omega)
      refine ⟨v, 0, fun w hw => ?_⟩
      obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
      exact Submodule.mem_span_pair.mpr ⟨c, 0, by rw [zero_smul, add_zero]; exact congrArg Subtype.val hc⟩
  obtain ⟨p, hp⟩ := Set.ne_empty_iff_nonempty.mp hsne
  refine hnc ⟨p, p + v1, p + v2, fun q hq => ?_⟩
  have hqp : q -ᵥ p ∈ vectorSpan ℝ s :=
    direction_affineSpan ℝ s ▸ AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ s hq) (subset_affineSpan ℝ s hp)
  have hdir : Submodule.span ℝ ({v1, v2} : Set V3) ≤
      (affineSpan ℝ ({p, p + v1, p + v2} : Set V3)).direction := by
    rw [direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ (show p ∈ ({p, p + v1, p + v2} : Set V3) by simp)]
    refine Submodule.span_mono fun z hz => ?_
    rcases Set.mem_insert_iff.mp hz with h | h
    · rw [h]; exact ⟨p + v1, by simp, by simp⟩
    · rw [Set.mem_singleton_iff.mp h]; exact ⟨p + v2, by simp, by simp⟩
  rw [show (q : V3) = (q -ᵥ p) +ᵥ p from (vsub_vadd ..).symm]
  exact AffineSubspace.vadd_mem_of_mem_direction (hdir (hspan hqp)) (mem_affineSpan ℝ (by simp))

theorem LEAF_RANK_LEAF (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hr : leaf_rank V [u0, u1] w0 n f) : leaf V [u0, u1, f i] :=
  (LEAF_RANK_S_LEAF V [u0, u1] w0 n f i hr).1

end Kepler.Text
