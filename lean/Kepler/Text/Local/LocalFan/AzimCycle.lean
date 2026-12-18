module

public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Fan.TopologyFan
public import Kepler.Text.Packing.Voronoi.OmegaList

@[expose] public section

/-!
# Cyclic-Set Azimuth Cycle and Local Fan Definitions (`WRGCVDR.hl` Part 1)
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

noncomputable instance (priority := 0) dartDecEq3 : DecidableEq (V3 × V3) :=
  fun a b => instDecidableEqProd a b

def orbitF_p3 {α : Type*} (f : α → α) (x : α) : Set α := {y | ∃ n : ℕ, f^[n] x = y}

noncomputable def azimCycle_p3 (W : Set V3) (v w p : V3) : V3 :=
  if W ⊆ {p} then p
  else
    Classical.epsilon fun u : V3 => u ≠ p ∧ u ∈ W ∧ ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖

def hasOrders_p3 {α : Type*} (f : α → α) (k : ℕ) : Prop :=
  (∀ i, 0 < i → i < k → ¬(f^[i] = id)) ∧ f^[k] = id

def cyclicOn_p3 {α : Type*} (f : α → α) (S : Set α) : Prop :=
  ∀ x ∈ S, S = {z | ∃ n : ℕ, z = f^[n] x}

def dih2k_p3 {α : Type*} [DecidableEq α] (H : Hypermap α) (k : ℕ) : Prop :=
  H.darts.card = 2 * k ∧
    (∀ x ∈ H.darts, (↑H.darts : Set α) = H.face x ∪ (H.nodeMap : α → α) '' H.face x) ∧
    hasOrders_p3 (H.faceMap : α → α) k ∧
    hasOrders_p3 (H.edgeMap : α → α) 2 ∧
    hasOrders_p3 (H.nodeMap : α → α) 2

def EE_p3 {α : Type*} (v : α) (S : Set (Set α)) : Set α := {w | {v, w} ∈ S}

def ordPairs_p3 {α : Type*} (E : Set (Set α)) : Set (α × α) := {p | {p.1, p.2} ∈ E}

def selfPairs_p3 {α : Type*} (E : Set (Set α)) (V : Set α) : Set (α × α) :=
  {p | p.1 = p.2 ∧ p.1 ∈ V ∧ EE_p3 p.1 E = ∅}

def dartsOfHyp_p3 {α : Type*} (E : Set (Set α)) (V : Set α) : Set (α × α) :=
  ordPairs_p3 E ∪ selfPairs_p3 E V

noncomputable def eeOfHyp_p3 (_x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p3 E V then (d.2, d.1) else d

noncomputable def nnOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p3 E V then (d.1, azimCycle_p3 (EE_p3 d.1 E) x d.1 d.2) else d

noncomputable def ivsAzimCycle_p3 (W : Set V3) (v0 v w : V3) : V3 :=
  if W = ∅ then w else Classical.epsilon fun x => x ∈ W ∧ azimCycle_p3 W v0 v x = w

noncomputable def ffOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p3 E V then (d.2, ivsAzimCycle_p3 (EE_p3 d.2 E) x d.2 d.1) else d

noncomputable def HYP_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) :
    Set (V3 × V3) × ((V3 × V3 → V3 × V3) × ((V3 × V3 → V3 × V3) × (V3 × V3 → V3 × V3))) :=
  (dartsOfHyp_p3 E V, (eeOfHyp_p3 x V E, (nnOfHyp_p3 x V E, ffOfHyp_p3 x V E)))

def localFan_p3 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  ∃ H : Hypermap (V3 × V3),
    (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
    (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 0 V E ∧
    (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 0 V E ∧
    (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 0 V E ∧
    FAN 0 V E ∧
    (∃ x ∈ H.darts, FF = H.face x) ∧
    dih2k_p3 H FF.ncard

noncomputable def azimInFan_p3 (d : V3 × V3) (E : Set (Set V3)) : ℝ :=
  let dd := azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2
  if 1 < (EE_p3 d.1 E).ncard then azim 0 d.1 d.2 dd else 2 * Real.pi

noncomputable def wedgeInFanGt_p3 (d : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p3 d.1 E).ncard then
    Kepler.Geom.wedge 0 d.1 d.2 (azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2)
  else if EE_p3 d.1 E = {d.2} then
    {x | x ∉ affGe ({0, d.1} : Set V3) {d.2}}
  else
    {x | x ∉ affineSpan ℝ ({0, d.1} : Set V3)}

def wedgeGe_p3 (v0 v1 w1 w2 : V3) : Set V3 :=
  {z | 0 ≤ azim v0 v1 w1 z ∧ azim v0 v1 w1 z ≤ azim v0 v1 w1 w2}

noncomputable def wedgeInFanGe_p3 (d : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p3 d.1 E).ncard then
    wedgeGe_p3 0 d.1 d.2 (azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2)
  else univ

def convexLocalFan_p3 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  localFan_p3 V E FF ∧
    ∀ x ∈ FF, azimInFan_p3 x E ≤ Real.pi ∧ V ⊆ wedgeInFanGe_p3 x E

def cyclicSet_p3 (W : Set V3) (v w : V3) : Prop :=
  v ≠ w ∧ W.Finite ∧
    (∀ p ∈ W, ∀ q ∈ W, ∀ h : ℝ, p - q = h • (v - w) → p = q) ∧
    W ∩ affineSpan ℝ ({v, w} : Set V3) = ∅

def permutesF_p3 {α : Type*} (g : α → α) (D : Set α) : Prop :=
  (∀ d ∈ D, g d ∈ D) ∧ (∀ d ∉ D, g d = d) ∧ ∀ a ∈ D, ∀ b ∈ D, g a = g b → a = b

def powerMapPoints_p3 (f : V3 → Set V3 → Set (Set V3) → V3 → V3 → V3) (x : V3)
    (V : Set V3) (E : Set (Set V3)) (v w : V3) (n : ℕ) : V3 :=
  (f x V E v)^[n] w

def vPrime_p3 (V : Set V3) (FF : Set (V3 × V3)) : Set V3 := {v | v ∈ V ∧ ∃ w, (v, w) ∈ FF}

def ePrime_p3 (E : Set (Set V3)) (FF : Set (V3 × V3)) : Set (Set V3) :=
  {e | ∃ v w, e = {v, w} ∧ {v, w} ∈ E ∧ (v, w) ∈ FF}

def generic_p3 (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ v w u, {v, w} ∈ E → u ∈ V → affGe {0} {v, w} ∩ affLt {0} {u} = ∅

def circular_p3 (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∃ v w u, {v, w} ∈ E ∧ u ∈ V ∧ ¬(affGt {0} {v, w} ∩ affLt {0} {u} = ∅)

def lunar_p3 (d : V3 × V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ¬circular_p3 V E ∧ {d.1, d.2} ⊆ V ∧ d.1 ≠ d.2 ∧ Collinear3 0 d.1 d.2

/-! ## Hypermap plumbing, darts, and orbit basics -/

theorem FST_SND_FORM_OF_4_TUPLE {α β γ δ : Type*} {X : α × β × γ × δ}
    {D : α} {e : β} {n : γ} {f : δ} :
    (X.1 = D ∧ X.2.1 = e ∧ X.2.2.1 = n ∧ X.2.2.2 = f) ↔ X = (D, e, n, f) := by
  rcases X with ⟨a, b, c, d⟩; simp

theorem SPEC_HY_ELEMS {α : Type*} [DecidableEq α]
    (X : Finset α × Equiv.Perm α × Equiv.Perm α × Equiv.Perm α)
    (D : Finset α) (e n f : Equiv.Perm α) :
    (X.1 = D ∧ X.2.1 = e ∧ X.2.2.1 = n ∧ X.2.2.2 = f) ↔ X = (D, e, n, f) :=
  FST_SND_FORM_OF_4_TUPLE

theorem HYPERMAP {α : Type*} [DecidableEq α] (H : Hypermap α) :
    PermutesOn H.edgeMap H.darts ∧ PermutesOn H.nodeMap H.darts ∧
      PermutesOn H.faceMap H.darts ∧ H.edgeMap * H.nodeMap * H.faceMap = 1 :=
  H.hypermap_lemma

theorem PAIRS_IN_UNIONS {E : Set (Set V3)} {V : Set V3} {a b : V3}
    (he : {a, b} ∈ E) (hsub : ⋃₀ E ⊆ V) : a ∈ V ∧ b ∈ V :=
  ⟨hsub ⟨{a, b}, he, by simp⟩, hsub ⟨{a, b}, he, by simp⟩⟩

theorem IN_DARTS_HYP_IMP_FST_SND_IN_V {E : Set (Set V3)} {V : Set V3}
    (hsub : ⋃₀ E ⊆ V) {y : V3 × V3} (hy : y ∈ dartsOfHyp_p3 E V) :
    y.1 ∈ V ∧ y.2 ∈ V :=
  hy.elim (fun h => PAIRS_IN_UNIONS h hsub) fun h => ⟨h.2.1, h.1 ▸ h.2.1⟩

theorem V_IN_DARTS_IMP_SWICH_SO_DO {α : Type*} {E : Set (Set α)} {V : Set α}
    {v : α × α} (h : v ∈ dartsOfHyp_p3 E V) : (v.2, v.1) ∈ dartsOfHyp_p3 E V :=
  h.elim (fun h => Or.inl (by show {v.2, v.1} ∈ E; rwa [Set.pair_comm]))
    fun h => Or.inr ⟨h.1.symm, h.1 ▸ h.2.1, h.1 ▸ h.2.2⟩

theorem V_IN_DARTS_IFF_SWICH_SO_DO {α : Type*} {E : Set (Set α)} {V : Set α}
    {v : α × α} : v ∈ dartsOfHyp_p3 E V ↔ (v.2, v.1) ∈ dartsOfHyp_p3 E V :=
  ⟨V_IN_DARTS_IMP_SWICH_SO_DO, V_IN_DARTS_IMP_SWICH_SO_DO⟩

theorem POWER_SND {α : Type*} (f : α → α) (n : ℕ) : f^[n + 1] = f ∘ f^[n] :=
  Function.iterate_succ' f n

theorem POWER_TO_ITER {α : Type*} (f : α → α) (n : ℕ) :
    (f^[n] : α → α) = fun x => f^[n] x := rfl

theorem ITER_N_I {α : Type*} (n : ℕ) : (id : α → α)^[n] = id := Function.iterate_id n

theorem ITER1 {α : Type*} (f : α → α) : f^[1] = f := Function.iterate_one f

theorem X_IN_ITS_ORBIT {α : Type*} (f : α → α) (x : α) : x ∈ orbitF_p3 f x := ⟨0, rfl⟩

theorem X_IN_HYP_ORBITS {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    x ∈ H.edge x ∧ x ∈ H.node x ∧ x ∈ H.face x :=
  ⟨H.mem_edge_self x, H.mem_node_self x, H.mem_face_self x⟩

theorem IN_ORBIT_MAP_IMP_F_Y {α : Type*} {f : α → α} {x y : α}
    (h : y ∈ orbitF_p3 f x) : f y ∈ orbitF_p3 f x := by
  obtain ⟨n, rfl⟩ := h; exact ⟨n + 1, Function.iterate_succ_apply' f n x⟩

theorem IN_ORD_PAIRS_IMP_IMP_IN_TOO {α : Type*} {E : Set (Set α)} {V : Set α}
    {y : α × α} {d : α} (hy : y ∈ ordPairs_p3 E)
    (hd : (y.1, d) ∈ dartsOfHyp_p3 E V) : (y.1, d) ∈ ordPairs_p3 E :=
  hd.elim id fun h => by
    have hyE : y.2 ∈ EE_p3 y.1 E := hy
    rw [h.2.2] at hyE; exact hyE.elim

theorem IN_ORD_PAIRS_IMP_SND_IN_EE_FST {α : Type*} {E : Set (Set α)}
    {y : α × α} (hy : y ∈ ordPairs_p3 E) : y.2 ∈ EE_p3 y.1 E := hy

theorem IN_SELF_PAIRS_IMP_EE_EMPTY {α : Type*} {E : Set (Set α)} {V : Set α}
    {x : α × α} (h : x ∈ selfPairs_p3 E V) : EE_p3 x.1 E = ∅ := h.2.2

theorem IN_SELF_PAIRS_IMP_FST_EQ_SND_FORALL {α : Type*} {E : Set (Set α)} {V : Set α}
    (v : α) {y : α × α} (hy : y ∈ selfPairs_p3 E V)
    (hd : (y.1, v) ∈ dartsOfHyp_p3 E V) : y.1 = v :=
  hd.elim (fun h => by have hv : v ∈ EE_p3 y.1 E := h; rw [hy.2.2] at hv; exact hv.elim) fun h => h.1

theorem IN_E_IMP_IMP_IN_DARTS {α : Type*} {E : Set (Set α)} {V : Set α} {a b : α}
    (h : {a, b} ∈ E) : (a, b) ∈ dartsOfHyp_p3 E V := Or.inl h

theorem PAIR_EQ2 {α β : Type*} {a b : α × β} : a = b ↔ a.1 = b.1 ∧ a.2 = b.2 := Prod.ext_iff

theorem IN_ORD_E_EQ_IN_E {α : Type*} {E : Set (Set α)} (x : α × α) :
    x ∈ ordPairs_p3 E ↔ {x.1, x.2} ∈ E := Iff.rfl

theorem IN_E_IFF_IN_ORD_E {α : Type*} {E : Set (Set α)} (a b : α) :
    {a, b} ∈ E ↔ (a, b) ∈ ordPairs_p3 E := Iff.rfl

theorem IN_ORD_E_IFF_SWITCH_TOO {α : Type*} {E : Set (Set α)} (x : α × α) :
    x ∈ ordPairs_p3 E ↔ (x.2, x.1) ∈ ordPairs_p3 E :=
  ⟨fun h => by show {x.2, x.1} ∈ E; rwa [Set.pair_comm],
   fun h => by show {x.1, x.2} ∈ E; rwa [Set.pair_comm]⟩

theorem UNI_E_IMP_EE_EQ_SET_OF_EDGE {E : Set (Set V3)} {V : Set V3}
    (h : ⋃₀ E ⊆ V) (v : V3) : EE_p3 v E = setOfEdge v V E :=
  Set.ext fun _ => ⟨fun hw => ⟨hw, h ⟨_, hw, by simp⟩⟩, fun hw => hw.1⟩

theorem EE_SUBSET_UNIONS_E {α : Type*} (v : α) (E : Set (Set α)) :
    EE_p3 v E ⊆ ⋃₀ E := fun _ hw => ⟨_, hw, by simp⟩

theorem SUBSET_IMP_SO_DO_EE {α : Type*} {W1 W2 : Set (Set α)} (h : W1 ⊆ W2) (v : α) :
    EE_p3 v W1 ⊆ EE_p3 v W2 := fun _ hw => h hw

theorem IN_V_OF_FAN_EXISTS_DART {E : Set (Set V3)} {V : Set V3} (hsub : ⋃₀ E ⊆ V)
    {u : V3} (hu : u ∈ V) : ∃ v ∈ V, (u, v) ∈ dartsOfHyp_p3 E V := by
  by_cases hex : ∃ w, {u, w} ∈ E
  · obtain ⟨w, hw⟩ := hex; exact ⟨w, hsub ⟨_, hw, by simp⟩, Or.inl hw⟩
  · exact ⟨u, hu, Or.inr ⟨rfl, hu, Set.eq_empty_iff_forall_notMem.mpr fun w hw => hex ⟨w, hw⟩⟩⟩

noncomputable def chooseNdPoint_p3 (u : V3) (E : Set (Set V3)) (V : Set V3) : V3 :=
  if h : ⋃₀ E ⊆ V ∧ u ∈ V then Classical.choose (IN_V_OF_FAN_EXISTS_DART h.1 h.2) else u

theorem choose_nd_point (u : V3) (E : Set (Set V3)) (V : Set V3) (h1 : ⋃₀ E ⊆ V)
    (h2 : u ∈ V) :
    chooseNdPoint_p3 u E V ∈ V ∧ (u, chooseNdPoint_p3 u E V) ∈ dartsOfHyp_p3 E V := by
  rw [chooseNdPoint_p3, dite_eq_left ⟨h1, h2⟩]
  exact Classical.choose_spec (IN_V_OF_FAN_EXISTS_DART h1 h2)

/-! ## Order and cardinality lemmas -/

private theorem iter_mod_eq {α : Type*} {f : α → α} {k : ℕ} (hk : f^[k] = id) (n : ℕ) (x : α) :
    f^[n] x = f^[n % k] x := by
  conv_lhs => rw [← Nat.div_add_mod n k]
  rw [Function.iterate_add_apply, Function.iterate_mul, hk, Function.iterate_id]; rfl

theorem HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p3 f k) (hk : k ≠ 0) (x : α) :
    orbitF_p3 f x = {y | ∃ n < k, f^[n] x = y} :=
  Set.ext fun _ => ⟨fun ⟨n, hn⟩ => ⟨n % k, Nat.mod_lt n (Nat.pos_of_ne_zero hk), (iter_mod_eq hf.2 n x).symm.trans hn⟩,
                    fun ⟨n, _, hn⟩ => ⟨n, hn⟩⟩

theorem FINITENESS_OF_K_FIRST_ELMS {α : Type*} (f : ℕ → α) (k : ℕ) :
    (f '' {n : ℕ | n < k}).Finite := (Set.finite_Iio k).image f

theorem FINITE_OF_N_FIRST_ELMS {α : Type*} (f : α → α) (k : ℕ) (x : α) :
    {y : α | ∃ n < k, f^[n] x = y}.Finite :=
  FINITENESS_OF_K_FIRST_ELMS (fun n => f^[n] x) k

theorem CARD_INSERT_GE_AND_LE {α : Type*} (s : Finset α) (x : α) :
    s.card ≤ (insert x s).card ∧ (insert x s).card ≤ s.card + 1 :=
  ⟨Finset.card_le_card (Finset.subset_insert _ _), Finset.card_insert_le x s⟩

theorem CARD_K_FIRST_ELMS_LE_K {α : Type*} (f : ℕ → α) (k : ℕ) :
    Set.ncard (f '' {n : ℕ | n < k}) ≤ k := by
  have hEq : (f '' {n : ℕ | n < k}) = f '' (Finset.range k : Set ℕ) := by ext; simp
  rw [hEq]
  exact (Set.ncard_image_le (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset, Finset.card_range])

theorem HAVING_ORDERS_K_IMP_CARD_ORBIT_LE_K {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p3 f k) (hk : k ≠ 0) (x : α) : (orbitF_p3 f x).ncard ≤ k := by
  rw [HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW hf hk x]
  exact CARD_K_FIRST_ELMS_LE_K (fun n => f^[n] x) k

theorem CARD_LE_K_OF_SET_K_FIRST_ELMS {α : Type*} (f : ℕ → α) (k : ℕ) :
    Set.ncard (f '' {n : ℕ | n < k}) ≤ k := CARD_K_FIRST_ELMS_LE_K f k

theorem CARD_K_ELMS_EQ_K_IMP_ALL_DISTINCT {α : Type*} [DecidableEq α] (f : ℕ → α)
    (k : ℕ) (h : Set.ncard (f '' {n : ℕ | n < k}) = k) :
    ∀ i j, i < k → j < k → i ≠ j → f i ≠ f j := by
  have hEq : (f '' {n : ℕ | n < k}) = f '' (Finset.range k : Set ℕ) := by ext; simp
  rw [hEq] at h
  have hinj : Set.InjOn f ((Finset.range k : Finset ℕ) : Set ℕ) :=
    Finset.card_image_iff.mp (by rw [← Set.ncard_coe_finset, Finset.coe_image, h, Finset.card_range])
  exact fun i j hi hj hij hfe => hij (hinj (by simpa using hi) (by simpa using hj) hfe)

theorem CARD_ITER_K_EK_IMP_DIST {α : Type*} [DecidableEq α] (f : α → α) (x : α) (k : ℕ)
    (h : Set.ncard ((fun n => f^[n] x) '' {n : ℕ | n < k}) = k) :
    ∀ i j, i < k → j < k → i ≠ j → f^[i] x ≠ f^[j] x :=
  CARD_K_ELMS_EQ_K_IMP_ALL_DISTINCT (fun n => f^[n] x) k h

theorem CARD_UNION_NOT_DISTJ_LT {α : Type*} {s t : Set α} (hs : s.Finite) (ht : t.Finite)
    (h : s ∩ t ≠ ∅) : (s ∪ t).ncard < s.ncard + t.ncard :=
  Set.ncard_union_lt hs ht fun hd => h (Set.disjoint_iff_inter_eq_empty.mp hd)

theorem HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p3 f k) (hk : k ≠ 0) {x y : α} (h : x ∈ orbitF_p3 f y) :
    orbitF_p3 f x = orbitF_p3 f y := by
  obtain ⟨n, rfl⟩ := h
  rw [iter_mod_eq hf.2 n y]
  have hq : n % k < k := Nat.mod_lt n (Nat.pos_of_ne_zero hk)
  ext z; constructor
  · rintro ⟨m, rfl⟩; exact ⟨m + n % k, Function.iterate_add_apply f m (n % k) y⟩
  · rintro ⟨m, rfl⟩
    have hy : f^[k - n % k] (f^[n % k] y) = y := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hq.le, hf.2]; rfl
    exact ⟨m + (k - n % k), by rw [Function.iterate_add_apply, hy]⟩

theorem TOW_BIJS_IMP_BIJ_BETWEEN_FIRST {α β γ : Type*} {f : β → α} {g : γ → α}
    {S1 : Set β} {S2 : Set γ} {V : Set α}
    {aa : γ} (hf : Set.BijOn f S1 V) (hg : Set.BijOn g S2 V) (ff : β → γ)
    (hff : ∀ x, ff x = if h : ∃ a : γ, a ∈ S2 ∧ f x = g a then h.choose else aa) :
    Set.BijOn ff S1 S2 := by
  have hkey : ∀ x ∈ S1, ff x ∈ S2 ∧ f x = g (ff x) := fun x hx => by
    obtain ⟨a, ha2, hga⟩ := hg.surjOn (hf.mapsTo hx)
    have hex : ∃ a : γ, a ∈ S2 ∧ f x = g a := ⟨a, ha2, hga.symm⟩
    rw [hff x, dite_eq_left hex]; exact hex.choose_spec
  refine ⟨fun x hx => (hkey x hx).1,
    fun a ha c hc hfe => hf.injOn ha hc ((hkey a ha).2.trans (hfe ▸ (hkey c hc).2.symm)),
    fun y hy => ?_⟩
  obtain ⟨x, hx1, hx2⟩ := hf.surjOn (hg.mapsTo hy)
  exact ⟨x, hx1, hg.injOn (hkey x hx1).1 hy ((hkey x hx1).2.symm.trans hx2)⟩

theorem INDENT_IN_S1_IMP_BIJ {α β : Type*} {f g : α → β} {S1 : Set α} {S2 : Set β}
    (h : Set.BijOn f S1 S2) (h2 : ∀ x ∈ S1, f x = g x) : Set.BijOn g S1 S2 :=
  h.congr h2

theorem SURJ_IMP_S2_EQ_IMAGE_S1 {α β : Type*} {f : α → β} {S1 : Set α} {S2 : Set β}
    (h : Set.MapsTo f S1 S2 ∧ Set.SurjOn f S1 S2) : f '' S1 = S2 :=
  h.2.image_eq_of_mapsTo h.1

theorem ITER_FIXPOINT2 {α : Type*} {f : α → α} {x : α} (h : f x = x) (n : ℕ) :
    f^[n] x = x := Function.iterate_fixed h n

theorem EXISTS_SMALLEST_ELMS {α : Type*} [DecidableEq α] (ll : α → α → Prop)
    (W : Set α) (hfin : W.Finite) (hne : W ≠ ∅)
    (hconn : ∀ x y : α, ll x y ∨ ll y x)
    (htrans : ∀ x y z : α, ll x y → ll y z → ll x z) :
    ∃ v ∈ W, ∀ w ∈ W, ll v w := by
  have haux : ∀ s : Finset α, s.Nonempty → ∃ v ∈ s, ∀ w ∈ s, ll v w := by
    intro s; induction s using Finset.induction_on with
    | empty => intro h; exact absurd h (by simp)
    | insert a s ha ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨a, by simp, fun w hw => by rw [Finset.mem_singleton.mp hw]; exact (hconn a a).elim id id⟩
      · obtain ⟨v, hv, hvall⟩ := ih hs
        rcases hconn a v with hav | hva
        · exact ⟨a, by simp, fun w hw => (Finset.mem_insert.mp hw).elim
            (fun h => by rw [h]; exact (hconn a a).elim id id) (fun h => htrans a v w hav (hvall w h))⟩
        · exact ⟨v, Finset.mem_insert_of_mem hv, fun w hw => (Finset.mem_insert.mp hw).elim
            (fun h => h ▸ hva) (hvall w)⟩
  obtain ⟨v, hv, hvall⟩ := haux hfin.toFinset (by simpa [Set.ne_empty_iff_nonempty] using hne)
  exact ⟨v, by simpa using hv, fun w hw => hvall w (by simpa using hw)⟩

/-! ## `azim_cycle` kit, `ivs_azim_cycle`, and projection lemmas -/

theorem EXIS_SMALLEST_WITH_AZIM_ORD {W : Set V3} {v w p : V3}
    (h1 : ¬(W ⊆ {p})) (hfin : W.Finite) :
    ∃ u : V3, u ≠ p ∧ u ∈ W ∧ ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖ := by
  have hne : {u : V3 | u ∈ W ∧ u ≠ p}.Nonempty := by
    by_contra hc; exact h1 fun x hx => by_contra fun hxp => hc ⟨x, hx, hxp⟩
  obtain ⟨q, hqin, hqmin⟩ := Set.exists_min_image {u : V3 | u ∈ W ∧ u ≠ p}
    (fun x => toLex (azim v w p x, ‖projection (x - v) (w - v)‖)) (hfin.subset fun _ h => h.1) hne
  exact ⟨q, hqin.2, hqin.1, fun r hr hpr => Prod.Lex.toLex_le_toLex.mp (hqmin r ⟨hr, hpr⟩)⟩

theorem AZIM_CYCLE_PROPERTIES {W : Set V3} {p : V3} (hsub : ¬(W ⊆ {p})) (hfin : W.Finite)
    (v w : V3) :
    azimCycle_p3 W v w p ≠ p ∧ azimCycle_p3 W v w p ∈ W ∧
      ∀ q ∈ W, q ≠ p →
        azim v w p (azimCycle_p3 W v w p) < azim v w p q ∨
          azim v w p (azimCycle_p3 W v w p) = azim v w p q ∧
            ‖projection (azimCycle_p3 W v w p - v) (w - v)‖ ≤
              ‖projection (q - v) (w - v)‖ := by
  rw [azimCycle_p3, ite_eq_right hsub]
  exact Classical.epsilon_spec (EXIS_SMALLEST_WITH_AZIM_ORD (v := v) (w := w) hsub hfin)

theorem W_SUBSET_SINGLETON_IMP_IDE {W : Set V3} {p : V3} (h : W ⊆ {p}) (v w : V3) :
    azimCycle_p3 W v w p = p := by simp only [azimCycle_p3, ite_eq_left h]

theorem LINEAR_PROJECTION (t : ℝ) (x e : V3) :
    projection (t • x) e = t • projection x e := by
  unfold projection; simp only [WithLp.ofLp_smul]
  rw [smul_dotProduct, smul_sub, smul_smul, smul_eq_mul, ← mul_div_assoc']

theorem SLIDABLE_PROJECTION (t : ℝ) {e x : V3} (he : e ≠ 0) :
    projection (t • e + x) e = projection x e := by
  have hne : (e.ofLp ⬝ᵥ e.ofLp) ≠ 0 := fun h => he (WithLp.ofLp_injective 2 (dotProduct_self_eq_zero.mp h))
  unfold projection; simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
  rw [add_dotProduct, smul_dotProduct, add_div, add_smul, smul_eq_mul, mul_div_cancel_right₀ _ hne,
      add_sub_add_left_eq_sub]

theorem IDENTIFY_AZIM_CYCLE {W : Set V3} {v w p u : V3}
    (h1 : ¬(W ⊆ {p})) (h2 : ¬Collinear3 v w p) (h3 : cyclicSet_p3 W v w)
    (h4 : u ≠ p ∧ u ∈ W)
    (h5 : ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖) :
    azimCycle_p3 W v w p = u := by
  obtain ⟨hvw, hWfin, hline, hinter⟩ := h3
  obtain ⟨hu, huW⟩ := h4
  obtain ⟨huu1, huu2, huu3⟩ := AZIM_CYCLE_PROPERTIES h1 hWfin v w
  have hkey : azim v w p u = azim v w p (azimCycle_p3 W v w p) ∧
      ‖projection (azimCycle_p3 W v w p - v) (w - v)‖ = ‖projection (u - v) (w - v)‖ := by
    rcases h5 _ huu2 huu1 with h1' | ⟨h1', h1''⟩ <;> rcases huu3 u huW hu with h2' | ⟨h2', h2''⟩
    · linarith
    · exact absurd h2'.symm h1'.ne
    · exact absurd h1'.symm h2'.ne
    · exact ⟨h1', le_antisymm h2'' h1''⟩
  have hmemAFF : ∀ z ∈ W, z ∉ affineSpan ℝ ({v, w} : Set V3) := fun z hz hz2 =>
    Set.notMem_empty z (hinter ▸ ⟨hz, hz2⟩)
  have hnotcol : ∀ z ∈ W, ¬ Collinear ℝ ({v, w, z} : Set V3) := fun z hz hcol =>
    hmemAFF z hz (Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) (by simp) hvw)
  have huv : u ≠ v := fun h => hmemAFF u huW (h ▸ mem_affineSpan ℝ (by simp))
  have huw : u ≠ w := fun h => hmemAFF u huW (h ▸ mem_affineSpan ℝ (by simp))
  obtain ⟨c, hc, h, hray⟩ := (affGt_pair_iff hvw huv huw).mp
    ((azim_eq_azim_iff h2 (hnotcol u huW) (hnotcol _ huu2)).mp hkey.1)
  have hprojray : projection (azimCycle_p3 W v w p - v) (w - v) = c • projection (u - v) (w - v) := by
    rw [hray, add_comm, SLIDABLE_PROJECTION h (sub_ne_zero.mpr hvw.symm), LINEAR_PROJECTION]
  have hAc : c * ‖projection (u - v) (w - v)‖ = ‖projection (u - v) (w - v)‖ := by
    have h2 := hkey.2; rw [hprojray, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h2; exact h2
  rcases mul_eq_zero.mp (show ‖projection (u - v) (w - v)‖ * (c - 1) = 0 by linarith) with hA0 | hc1
  · exfalso; apply hmemAFF u huW
    have huv2 : u - v = (((u - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ) /
        (((w - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ))) • (w - v) :=
      sub_eq_zero.mp (norm_eq_zero.mp hA0)
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨_, by rw [AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; rw [← huv2]; abel⟩
  · rw [sub_eq_zero.mp hc1, one_smul] at hray
    exact (hline u huW _ huu2 h (by
      rw [show u - azimCycle_p3 W v w p = (u - v) - (azimCycle_p3 W v w p - v) by abel, hray]; module)).symm

theorem CYCLIC_SET_IMP_NOT_COLLINEAR {W : Set V3} {x y : V3} (h : cyclicSet_p3 W x y) :
    ∀ v ∈ W, ¬Collinear3 v x y := fun v hv hcol =>
  Set.notMem_empty v (h.2.2.2 ▸ ⟨hv, Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) (by simp) h.1⟩)

theorem AZIM_CYCLE_EQ_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    azimCycle_p3 (EE_p3 v E) x v u = sigmaFan x V E v u := by
  have hEE : EE_p3 v E = setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v
  have hfinEE : (EE_p3 v E).Finite := hfan.2.2.1.1.subset ((EE_SUBSET_UNIONS_E v E).trans hfan.1)
  by_cases hne : setOfEdge v V E = {u}
  · rw [W_SUBSET_SINGLETON_IMP_IDE (hEE ▸ hne.subset) x v, sigmaFan, ite_eq_left hne]
  · have hneE : ¬(EE_p3 v E ⊆ {u}) := fun hc =>
      hne (Set.eq_singleton_iff_unique_mem.mpr ⟨hu, fun w hw => hc (hEE ▸ hw)⟩)
    obtain ⟨hz1, hz2, hz3⟩ := AZIM_CYCLE_PROPERTIES (W := EE_p3 v E) (p := u) hneE hfinEE x v
    obtain ⟨hs1, hs2, hs3⟩ := SIGMA_FAN hne hfan hu
    have hminz : azim x v u (azimCycle_p3 (EE_p3 v E) x v u) ≤ azim x v u (sigmaFan x V E v u) :=
      (hz3 _ (hEE ▸ hs1) hs2).elim le_of_lt fun h => le_of_eq h.1
    exact unique_azim_point_fan hfan
      ((properties_of_setOfEdge_fan x V E v u hfan).mpr hu)
      ((properties_of_setOfEdge_fan x V E v _ hfan).mpr (hEE ▸ hz2))
      ((properties_of_setOfEdge_fan x V E v _ hfan).mpr hs1)
      (le_antisymm hminz (hs3 _ (hEE ▸ hz2) hz1))

theorem IVS_AZIM_AS_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    ivsAzimCycle_p3 (setOfEdge v V E) x v u =
      Classical.epsilon (fun xx : V3 => xx ∈ setOfEdge v V E ∧ sigmaFan x V E v xx = u) := by
  have hEE := UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v
  rw [ivsAzimCycle_p3, ite_eq_right (Set.ne_empty_iff_nonempty.mpr ⟨u, hu⟩)]
  refine congrArg Classical.epsilon (funext fun z => propext ?_)
  by_cases hz : z ∈ setOfEdge v V E
  · rw [← hEE, AZIM_CYCLE_EQ_SIGMA_FAN hfan hz]
  · simp [hz]

theorem IVS_AZIM_PROPERTIES {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    ivsAzimCycle_p3 (setOfEdge v V E) x v u ∈ setOfEdge v V E ∧
      sigmaFan x V E v (ivsAzimCycle_p3 (setOfEdge v V E) x v u) = u := by
  rw [IVS_AZIM_AS_SIGMA_FAN hfan hu]
  have hEu := (properties_of_setOfEdge_fan x V E v u hfan).mpr hu
  exact Classical.epsilon_spec (p := fun z => z ∈ setOfEdge v V E ∧ sigmaFan x V E v z = u)
    ⟨inverse1SigmaFan x V E v u,
      (properties_of_setOfEdge_fan x V E v _ hfan).mp ((INVERSE1_SIGMA_FAN hfan).1 u hEu),
      (INVERSE1_SIGMA_FAN hfan).2.1 u hEu⟩

theorem IVS_AZIM_EQ_INVERSE_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hw : {v, u} ∈ E) :
    ivsAzimCycle_p3 (EE_p3 v E) x v u = inverse1SigmaFan x V E v u := by
  have hu := (properties_of_setOfEdge_fan x V E v u hfan).mp hw
  rw [UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v]
  obtain ⟨h1, h2⟩ := IVS_AZIM_PROPERTIES hfan hu
  exact mono_sigma_fan hfan h1
    ((properties_of_setOfEdge_fan x V E v _ hfan).mp ((INVERSE1_SIGMA_FAN hfan).1 u hw))
    (h2.trans ((INVERSE1_SIGMA_FAN hfan).2.1 u hw).symm)

theorem EE_OF_HYP_PERMUTES_DARTS (x : V3) (V : Set V3) (E : Set (Set V3)) :
    permutesF_p3 (eeOfHyp_p3 x V E) (dartsOfHyp_p3 E V) :=
  ⟨fun d hd => by rw [eeOfHyp_p3, ite_eq_left hd]; exact V_IN_DARTS_IMP_SWICH_SO_DO hd,
   fun d hd => by rw [eeOfHyp_p3, ite_eq_right hd],
   fun a ha b hb hab => by
     rw [eeOfHyp_p3, ite_eq_left ha, eeOfHyp_p3, ite_eq_left hb, Prod.mk.injEq] at hab
     exact Prod.ext hab.2 hab.1⟩

theorem FAN_IMP_FINITE_EE {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E)
    (v : V3) : (EE_p3 v E).Finite :=
  hfan.2.2.1.1.subset ((EE_SUBSET_UNIONS_E v E).trans hfan.1)

theorem SIG_AND_INVERSE1_SIG {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E)
    {u w v : V3} (hw : {u, w} ∈ E) (hv : sigmaFan x V E u w = v) :
    inverse1SigmaFan x V E u v = w := by
  have hmem := (properties_of_setOfEdge_fan x V E u w hfan).mp hw
  have hve : {u, v} ∈ E := hv ▸ (properties_of_setOfEdge_fan x V E u _ hfan).mpr (sigma_fan_in_setOfEdge hfan hmem)
  have hin := INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := u) hfan
  exact mono_sigma_fan hfan ((properties_of_setOfEdge_fan x V E u _ hfan).mp (hin.1 v hve)) hmem
    ((hin.2.1 v hve).trans hv.symm)

theorem INVERSE1_SIG_AND_SIG {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E)
    {u v w : V3} (hv : {u, v} ∈ E) (hw : inverse1SigmaFan x V E u v = w) :
    sigmaFan x V E u w = v :=
  hw ▸ (INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := u) hfan).2.1 v hv

end Kepler.Text
