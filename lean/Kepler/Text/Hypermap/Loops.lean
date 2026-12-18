module

public import Kepler.Text.Hypermap.Moebius

@[expose] public section

/-!
# Combinatorial Loops, Samsara Construction, Atoms, and Normal Families

Loop and atom theory on hypermaps ported from Flyspeck `hypermap/hypermap.hl`.
-/

namespace Kepler.Text

/-! ## Combinatorial Loop Theory (`hypermap.hl`:6699–6964) -/

structure Loop (α : Type*) [DecidableEq α] where
  darts : Finset α
  map : Equiv.Perm α
  map_permutes : PermutesOn map darts
  cyclic : ∃ x ∈ darts, orbitMap map x = ↑darts

namespace Loop

variable {α : Type*} [DecidableEq α] {L : Loop α} {x y : α}

def invMap (L : Loop α) : Equiv.Perm α := L.map.symm
def card (L : Loop α) : ℕ := L.darts.card
def preCard (L : Loop α) : ℕ := L.darts.card - 1

def IsLoopOf (H : Hypermap α) (L : Loop α) : Prop :=
  ∀ x ∈ L.darts, H.oneStepContour x (L.map x)

def pathOf (L : Loop α) (x : α) (k : ℕ) : α := (L.map ^ k) x

theorem eq_orbitMap_of_mem (L : Loop α) (hx : x ∈ L.darts) :
    ↑L.darts = orbitMap L.map x := by
  obtain ⟨y, -, hyorb⟩ := L.cyclic
  rw [← hyorb]
  exact (orbitMap_eq_of_mem L.map_permutes (hyorb.symm ▸ Finset.mem_coe.mpr hx)).symm

theorem card_pos (L : Loop α) :
    L.darts ≠ ∅ ∧ 0 < L.card ∧ L.card = L.preCard + 1 := by
  obtain ⟨y, hy, -⟩ := L.cyclic
  have hc : 0 < L.darts.card := Finset.card_pos.mpr ⟨y, hy⟩
  exact ⟨Finset.ne_empty_iff_nonempty.mpr ⟨y, hy⟩, hc, by change L.darts.card = L.darts.card - 1 + 1; omega⟩

theorem pow_card_eq_one (L : Loop α) : L.map ^ L.card = 1 := by
  ext x; rw [Equiv.Perm.one_apply]
  by_cases hx : x ∈ L.darts
  · have h2 := L.map_permutes.pow_ncard_orbitMap_apply_self x
    rw [← L.eq_orbitMap_of_mem hx, Set.ncard_coe_finset] at h2
    exact h2
  · exact L.map_permutes.pow L.card x hx

theorem congruence (L : Loop α) (hx : x ∈ L.darts) {n m : ℕ}
    (hn : n ≤ L.preCard) (h : (L.map ^ n) x = (L.map ^ m) x) :
    ∃ q : ℕ, m = q * L.card + n := by
  have hnc : (orbitMap L.map x).ncard = L.darts.card := by
    rw [← L.eq_orbitMap_of_mem hx, Set.ncard_coe_finset]
  have hc : 0 < L.darts.card := L.card_pos.2.1
  have hn' : n < (orbitMap L.map x).ncard := by
    rw [hnc]; change n ≤ L.darts.card - 1 at hn; omega
  obtain ⟨q, hq⟩ := L.map_permutes.exists_mul_ncard_add_of_pow_eq hn' h
  rw [hnc] at hq
  exact ⟨q, hq⟩

theorem fix_of_not_mem (L : Loop α) (hx : x ∉ L.darts) :
    L.invMap x = x ∧ L.map x = x :=
  ⟨L.map_permutes.symm x hx, L.map_permutes x hx⟩

theorem pow_fix_of_not_mem (L : Loop α) (hx : x ∉ L.darts) (m : ℕ) :
    (L.invMap ^ m) x = x ∧ (L.map ^ m) x = x :=
  ⟨L.map_permutes.symm.pow m x hx, L.map_permutes.pow m x hx⟩

theorem inverse_on_loop (L : Loop α) :
    L.map = L.invMap⁻¹ ∧ L.invMap = L.map⁻¹ := ⟨Equiv.symm_symm _, rfl⟩

theorem inverse_evaluation (L : Loop α) (x : α) :
    L.invMap (L.map x) = x ∧ L.map (L.invMap x) = x :=
  ⟨Equiv.symm_apply_apply _ _, Equiv.apply_symm_apply _ _⟩

theorem pow_inverse_on_loop (L : Loop α) (m : ℕ) :
    L.map ^ m = (L.invMap ^ m)⁻¹ ∧ L.invMap ^ m = (L.map ^ m)⁻¹ := by
  rw [show L.invMap = L.map⁻¹ from rfl, ← inv_pow, ← inv_pow, inv_inv]; exact ⟨rfl, rfl⟩

theorem pow_inverse_evaluation (L : Loop α) (x : α) (m : ℕ) :
    (L.map ^ m) ((L.invMap ^ m) x) = x ∧ (L.invMap ^ m) ((L.map ^ m) x) = x :=
  ⟨by rw [(L.pow_inverse_on_loop m).1]; exact Equiv.symm_apply_apply _ _,
   by rw [(L.pow_inverse_on_loop m).2]; exact Equiv.symm_apply_apply _ _⟩

theorem exists_pow_apply (L : Loop α) (hx : x ∈ L.darts) (hy : y ∈ L.darts) :
    ∃ k : ℕ, k ≤ L.preCard ∧ y = (L.map ^ k) x := by
  have h1 := L.eq_orbitMap_of_mem hx
  have hcard : (orbitMap L.map x).ncard = L.darts.card := by rw [← h1, Set.ncard_coe_finset]
  have hc : 0 < L.darts.card := L.card_pos.2.1
  have hmem : y ∈ orbitMap L.map x := h1 ▸ Finset.mem_coe.mp hy
  rw [orbit_cyclic L.map (by omega : (orbitMap L.map x).ncard ≠ 0)
    (L.map_permutes.pow_ncard_orbitMap_apply_self x)] at hmem
  obtain ⟨k, hk, hkeq⟩ := hmem
  exact ⟨k, by have := Finset.mem_range.mp hk; change k ≤ L.darts.card - 1; omega, hkeq.symm⟩

noncomputable def index (L : Loop α) (x y : α) : ℕ :=
  if h : x ∈ L.darts ∧ y ∈ L.darts then Classical.choose (L.exists_pow_apply h.1 h.2) else 0

theorem index_spec (L : Loop α) (hx : x ∈ L.darts) (hy : y ∈ L.darts) :
    L.index x y ≤ L.preCard ∧ y = (L.map ^ L.index x y) x := by
  simpa [index, hx, hy] using Classical.choose_spec (L.exists_pow_apply hx hy)

theorem index_eq_of_pow_apply (L : Loop α) (hx : x ∈ L.darts) {k : ℕ}
    (hk : k ≤ L.preCard) (h : y = (L.map ^ k) x) : L.index x y = k := by
  have hy : y ∈ L.darts := h.symm ▸ L.map_permutes.pow_apply_mem k hx
  have hmspec := L.index_spec hx hy
  have hc : 0 < L.darts.card := L.card_pos.2.1
  have hinj : injOrbit L.map x L.preCard :=
    L.map_permutes.injOrbit_of_lt_ncard (by
      rw [← L.eq_orbitMap_of_mem hx, Set.ncard_coe_finset]; change L.darts.card - 1 < L.darts.card; omega)
  rw [injOrbit_iff_pairwise] at hinj
  exact hinj _ _ hmspec.1 hk (hmspec.2.symm.trans h)

theorem pow_map_mem (L : Loop α) (hx : x ∈ L.darts) (k : ℕ) :
    (L.map ^ k) x ∈ L.darts := L.map_permutes.pow_apply_mem k hx

theorem mem_iff_exists_pow (L : Loop α) (hx : x ∈ L.darts) (y : α) :
    y ∈ L.darts ↔ ∃ i ≤ L.preCard, y = (L.map ^ i) x :=
  ⟨L.exists_pow_apply hx, by rintro ⟨i, -, rfl⟩; exact L.pow_map_mem hx i⟩

theorem map_mem (L : Loop α) (hx : x ∈ L.darts) : L.map x ∈ L.darts := by
  simpa using L.pow_map_mem hx 1

theorem pow_invMap_mem (L : Loop α) (hx : x ∈ L.darts) (k : ℕ) :
    (L.invMap ^ k) x ∈ L.darts := L.map_permutes.symm.pow_apply_mem k hx

theorem invMap_mem (L : Loop α) (hx : x ∈ L.darts) : L.invMap x ∈ L.darts := by
  simpa using L.pow_invMap_mem hx 1

theorem darts_subset_of_isLoopOf {H : Hypermap α} {L : Loop α}
    (hloop : IsLoopOf H L) (hxH : x ∈ H.darts) (hxL : x ∈ L.darts) :
    L.darts ⊆ H.darts := by
  intro y hy
  obtain ⟨k, -, rfl⟩ := (L.mem_iff_exists_pow hxL y).mp hy
  induction k with
  | zero => simpa using hxH
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hmem := L.pow_map_mem hxL k
    rcases hloop _ hmem with h | h <;> rw [h]
    · exact H.faceMap_apply_mem (ih hmem)
    · exact H.nodeMap_symm_apply_mem (ih hmem)

theorem isContour_pathOf {H : Hypermap α} {L : Loop α} (hloop : IsLoopOf H L)
    (hx : x ∈ L.darts) (n : ℕ) : H.isContour (L.pathOf x) n := by
  rw [H.isContour_iff]
  intro i _
  show H.oneStepContour ((L.map ^ i) x) ((L.map ^ (i + 1)) x)
  rw [pow_succ', Equiv.Perm.mul_apply]
  exact hloop _ (L.pow_map_mem hx i)

/-! ## Samsara: Constructing Loops from Paths (`hypermap.hl`:6964–7232) -/

theorem injOrbit_iff_le_preCard (L : Loop α) (hx : x ∈ L.darts) (n : ℕ) :
    n ≤ L.preCard ↔ injOrbit L.map x n := by
  have hnc : (orbitMap L.map x).ncard = L.darts.card := by
    rw [← L.eq_orbitMap_of_mem hx, Set.ncard_coe_finset]
  have hc : 0 < L.darts.card := L.card_pos.2.1
  constructor
  · intro hn
    exact L.map_permutes.injOrbit_of_lt_ncard (by rw [hnc]; change n ≤ L.darts.card - 1 at hn; omega)
  · intro hinj
    by_contra hn
    rw [injOrbit_iff] at hinj
    have hnl : L.card ≤ n := by change ¬ n ≤ L.darts.card - 1 at hn; change L.darts.card ≤ n; omega
    have hne := hinj L.card 0 hnl hc
    rw [L.pow_card_eq_one, pow_zero] at hne
    exact hne rfl

theorem isInjContour_pathOf {H : Hypermap α} {L : Loop α} (hloop : IsLoopOf H L)
    (hx : x ∈ L.darts) :
    H.isInjContour (L.pathOf x) L.preCard ∧
    H.oneStepContour (L.pathOf x L.preCard) (L.pathOf x 0) := by
  have hinj := (L.injOrbit_iff_le_preCard hx L.preCard).mp le_rfl
  rw [injOrbit_iff] at hinj
  refine ⟨(H.isInjContour_iff _ _).mpr ⟨isContour_pathOf hloop hx L.preCard,
    fun i j hi hj => (hinj i j hi hj).symm⟩, ?_⟩
  have hstep := hloop _ (L.pow_map_mem hx L.preCard)
  have hfix : L.map ((L.map ^ L.preCard) x) = x := by
    have h1 : (L.map ^ (L.preCard + 1)) x = x := by
      rw [← L.card_pos.2.2, L.pow_card_eq_one, Equiv.Perm.one_apply]
    rwa [pow_succ', Equiv.Perm.mul_apply] at h1
  simpa [pathOf, hfix] using hstep

def IsInjList (p : ℕ → α) (n : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ n → j ≤ n → p i = p j → i = j

def pathSupport (p : ℕ → α) (n : ℕ) : Finset α := (Finset.range (n + 1)).image p

theorem mem_pathSupport {p : ℕ → α} {n : ℕ} {y : α} :
    y ∈ pathSupport p n ↔ ∃ j ≤ n, p j = y := by
  simp [pathSupport]

def samsara (p : ℕ → α) (n : ℕ) (y : α) : α :=
  if h : y ∈ pathSupport p n then p ((Nat.find (mem_pathSupport.mp h) + 1) % (n + 1)) else y

def samsaraInv (p : ℕ → α) (n : ℕ) (y : α) : α :=
  if h : y ∈ pathSupport p n then p ((Nat.find (mem_pathSupport.mp h) + n) % (n + 1)) else y

theorem samsara_apply (p : ℕ → α) (n : ℕ) (hinj : IsInjList p n) {j : ℕ} (hj : j ≤ n) :
    samsara p n (p j) = p ((j + 1) % (n + 1)) := by
  have h : p j ∈ pathSupport p n := mem_pathSupport.mpr ⟨j, hj, rfl⟩
  simp only [samsara, h, ↓reduceDIte]
  have hspec := Nat.find_spec (mem_pathSupport.mp h)
  rw [hinj _ _ hspec.1 hj hspec.2]

theorem samsaraInv_apply (p : ℕ → α) (n : ℕ) (hinj : IsInjList p n) {j : ℕ} (hj : j ≤ n) :
    samsaraInv p n (p j) = p ((j + n) % (n + 1)) := by
  have h : p j ∈ pathSupport p n := mem_pathSupport.mpr ⟨j, hj, rfl⟩
  simp only [samsaraInv, h, ↓reduceDIte]
  have hspec := Nat.find_spec (mem_pathSupport.mp h)
  rw [hinj _ _ hspec.1 hj hspec.2]

theorem samsara_apply_last (p : ℕ → α) (n : ℕ) (hinj : IsInjList p n) :
    samsara p n (p n) = p 0 := by
  rw [samsara_apply p n hinj le_rfl, Nat.mod_self]

theorem samsara_apply_of_lt (p : ℕ → α) (n : ℕ) (hinj : IsInjList p n) {j : ℕ}
    (hj : j < n) : samsara p n (p j) = p (j + 1) := by
  rw [samsara_apply p n hinj hj.le, Nat.mod_eq_of_lt (by omega : j + 1 < n + 1)]

theorem from_index {n j : ℕ} (hj : j ≤ n) : ((j + n) % (n + 1) + 1) % (n + 1) = j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
  · rw [show j + n = (j - 1) + (n + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : j - 1 < n + 1), show j - 1 + 1 = j by omega,
      Nat.mod_eq_of_lt (by omega : j < n + 1)]

theorem from_index' {n j : ℕ} (hj : j ≤ n) : ((j + 1) % (n + 1) + n) % (n + 1) = j := by
  rcases eq_or_lt_of_le hj with h | hlt
  · rw [h, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
  · rw [Nat.mod_eq_of_lt (by omega : j + 1 < n + 1), show j + 1 + n = j + (n + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j < n + 1)]

noncomputable def samsaraPerm {p : ℕ → α} {n : ℕ} (hinj : IsInjList p n) : Equiv.Perm α where
  toFun := samsara p n
  invFun := samsaraInv p n
  left_inv y := by
    by_cases h : y ∈ pathSupport p n
    · obtain ⟨i, hi, rfl⟩ := mem_pathSupport.mp h
      rw [samsara_apply p n hinj hi,
        samsaraInv_apply p n hinj (Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos n))), from_index' hi]
    · simp [samsara, samsaraInv, h]
  right_inv y := by
    by_cases h : y ∈ pathSupport p n
    · obtain ⟨i, hi, rfl⟩ := mem_pathSupport.mp h
      rw [samsaraInv_apply p n hinj hi,
        samsara_apply p n hinj (Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos n))), from_index hi]
    · simp [samsara, samsaraInv, h]

theorem samsaraPerm_apply {p : ℕ → α} {n : ℕ} (hinj : IsInjList p n) {j : ℕ} (hj : j ≤ n) :
    (samsaraPerm hinj) (p j) = p ((j + 1) % (n + 1)) := samsara_apply p n hinj hj

theorem samsaraPerm_permutes {p : ℕ → α} {n : ℕ} (hinj : IsInjList p n) :
    PermutesOn (samsaraPerm hinj) (pathSupport p n) := fun _ hy => by
  show samsara p n _ = _; simp [samsara, hy]

theorem samsaraPerm_pow_apply (p : ℕ → α) (n : ℕ) (hinj : IsInjList p n) :
    ((samsaraPerm hinj) ^ (n + 1)) (p 0) = p 0 ∧
    ∀ j ≤ n, ((samsaraPerm hinj) ^ j) (p 0) = p j := by
  have key : ∀ j ≤ n, ((samsaraPerm hinj) ^ j) (p 0) = p j := fun j => by
    induction j with
    | zero => intro _; simp
    | succ k ih =>
      intro hkn
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      exact samsara_apply_of_lt p n hinj (by omega)
  exact ⟨by rw [pow_succ', Equiv.Perm.mul_apply, key n le_rfl]; exact samsara_apply_last p n hinj, key⟩

noncomputable def ofPath (p : ℕ → α) (n : ℕ) (hinj : IsInjList p n) : Loop α where
  darts := pathSupport p n
  map := samsaraPerm hinj
  map_permutes := samsaraPerm_permutes hinj
  cyclic := ⟨p 0, mem_pathSupport.mpr ⟨0, Nat.zero_le _, rfl⟩, by
    rw [orbit_cyclic _ (Nat.succ_ne_zero n) (samsaraPerm_pow_apply p n hinj).1,
      pathSupport, Finset.coe_image]
    exact Set.image_congr fun k hk =>
      (samsaraPerm_pow_apply p n hinj).2 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩

theorem isLoopOf_ofPath {H : Hypermap α} {p : ℕ → α} {n : ℕ}
    (hinj : H.isInjContour p n) (hclose : H.oneStepContour (p n) (p 0)) :
    IsLoopOf H (ofPath p n (H.isInjContour_pairwise hinj)) := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := mem_pathSupport.mp hy
  have hpw := H.isInjContour_pairwise hinj
  show H.oneStepContour (p j) (samsara p n (p j))
  rcases eq_or_lt_of_le hj with h | hlt
  · rwa [h, samsara_apply_last p n hpw]
  · rw [samsara_apply_of_lt p n hpw hlt]
    exact (H.isContour_iff p n).mp ((H.isInjContour_iff p n).mp hinj).1 j hlt

theorem darts_eq_pathSupport_pathOf (L : Loop α) (hx : x ∈ L.darts) :
    L.darts = pathSupport (L.pathOf x) L.preCard := by
  have hfix : (L.map ^ (L.preCard + 1)) x = x := by
    rw [← L.card_pos.2.2, L.pow_card_eq_one, Equiv.Perm.one_apply]
  apply Finset.coe_inj.mp
  rw [L.eq_orbitMap_of_mem hx, orbit_cyclic L.map (Nat.succ_ne_zero L.preCard) hfix,
    pathSupport, Finset.coe_image]
  exact Set.image_congr fun _ _ => rfl

theorem mem_darts_iff_mem_pathSupport (L : Loop α) (hx : x ∈ L.darts) (y : α) :
    y ∈ L.darts ↔ y ∈ pathSupport (L.pathOf x) L.preCard := by
  rw [L.darts_eq_pathSupport_pathOf hx]

end Loop

theorem PermutesOn.orbitMap_symm {α : Type*} {f : Equiv.Perm α} {s : Finset α}
    (hp : PermutesOn f s) (x : α) : orbitMap f.symm x = orbitMap f x := by
  ext y
  exact ⟨fun ⟨n, hn⟩ => orbitMap_sym hp ⟨n, ((pow_apply_iff_inv_pow_apply f n y x).mpr hn.symm).symm⟩,
    fun ⟨n, hn⟩ => orbitMap_sym hp.symm ⟨n, ((pow_apply_iff_inv_pow_apply f n x y).mp hn.symm).symm⟩⟩

theorem PermutesOn.exists_pow_apply_eq_inv_pow {α : Type*} {p : Equiv.Perm α} {s : Finset α}
    (hp : PermutesOn p s) (n : ℕ) (x : α) : ∃ j : ℕ, (p⁻¹ ^ n) x = (p ^ j) x := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    rw [pow_succ', Equiv.Perm.mul_apply, hj]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using hp.exists_pow_inv_apply x
    · refine ⟨j - 1, ?_⟩
      have e : p ((p ^ (j - 1)) x) = (p ^ j) x := by
        conv_rhs => rw [show j = (j - 1) + 1 by omega]
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [← e, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

noncomputable def bijOnInvFun {α β : Type*} [Nonempty α] {f : α → β}
    {s : Set α} {t : Set β} (hf : Set.BijOn f s t) : β → α :=
  open Classical in
  fun y => if hy : y ∈ t then Classical.choose (hf.surjOn hy) else Classical.arbitrary α

theorem bijOnInvFun_spec {α β : Type*} [Nonempty α] {f : α → β}
    {s : Set α} {t : Set β} (hf : Set.BijOn f s t) {y : β} (hy : y ∈ t) :
    bijOnInvFun hf y ∈ s ∧ f (bijOnInvFun hf y) = y := by
  simpa [bijOnInvFun, hy] using Classical.choose_spec (hf.surjOn hy)

theorem bijOnInvFun_apply {α β : Type*} [Nonempty α] {f : α → β}
    {s : Set α} {t : Set β} (hf : Set.BijOn f s t) {x : α} (hx : x ∈ s) :
    bijOnInvFun hf (f x) = x :=
  have h2 := bijOnInvFun_spec hf (hf.mapsTo hx)
  hf.injOn h2.1 hx h2.2

theorem bijOnInvFun_bijOn {α β : Type*} [Nonempty α] {f : α → β}
    {s : Set α} {t : Set β} (hf : Set.BijOn f s t) :
    Set.BijOn (bijOnInvFun hf) t s :=
  ⟨fun _ hy => (bijOnInvFun_spec hf hy).1,
   fun _ hy1 _ hy2 h => by rw [← (bijOnInvFun_spec hf hy1).2, ← (bijOnInvFun_spec hf hy2).2, h],
   fun x hx => ⟨f x, hf.mapsTo hx, bijOnInvFun_apply hf hx⟩⟩

noncomputable def Equiv.permOfUniquePreimage {β : Type*} (f : β → β)
    (h : ∀ t : β, ∃! s : β, f s = t) : Equiv.Perm β :=
  Equiv.ofBijective f ⟨fun a b hab => by
      obtain ⟨_, -, hu⟩ := h (f a)
      exact (hu a rfl).trans (hu b hab.symm).symm, fun t => (h t).exists⟩

namespace Hypermap

variable {α : Type*} [DecidableEq α]

theorem first_last_step_exclusive (H : Hypermap α) (L : Loop α) (p : ℕ → α) (k : ℕ)
    (hloop : Loop.IsLoopOf H L) (hinj : H.isInjContour p k) (hk : 2 ≤ k)
    (hp0 : p 0 ∈ L.darts) (hpk : p k ∈ L.darts)
    (hmid : ∀ i : ℕ, 0 < i → i < k → p i ∉ L.darts)
    (hmoeb : ∀ (q : ℕ → α) (m : ℕ), ¬ H.IsMoebiusContour q m) :
    (p 1 = H.nodeMap.symm (p 0) → p k ≠ H.faceMap (p (k - 1))) ∧
    (p 1 = H.faceMap (p 0) → p k ≠ H.nodeMap.symm (p (k - 1))) := by
  have hpw := ((H.isInjContour_iff p k).mp hinj).2
  constructor
  · intro h10 hkn
    have hG10 : p 0 = H.nodeMap (p 1) := (H.nodeMap_inverse_representation _ _).mpr h10
    have hG15 : L.pathOf (p k) 0 = p k := by simp [Loop.pathOf]
    have hG4 := (L.mem_darts_iff_mem_pathSupport hpk (p 0)).mp hp0
    have hG6 : ∀ i, 0 < i → i < k → p i ∉ Loop.pathSupport (L.pathOf (p k)) L.preCard :=
      fun i h1 h2 hm => hmid i h1 h2 ((L.mem_darts_iff_mem_pathSupport hpk _).mpr hm)
    obtain ⟨hG16, hclose⟩ := Loop.isInjContour_pathOf hloop hpk
    rw [hG15] at hclose
    rcases hclose with hA | hB
    · exact hG6 (k - 1) (by omega) (by omega)
        (H.faceMap.injective (hA.symm.trans hkn) ▸ Loop.mem_pathSupport.mpr ⟨L.preCard, le_rfl, rfl⟩)
    · have hG17 := (H.nodeMap_inverse_representation _ _).mpr hB
      have hG18 := H.isInjContour_shiftPath hinj 1 (by omega)
      have hG20 : shiftPath p 1 (k - 1) = L.pathOf (p k) 0 := by
        rw [hG15]; show p (1 + (k - 1)) = p k; rw [show 1 + (k - 1) = k by omega]
      have hdisj : ∀ j, 0 < j → j ≤ L.preCard → ∀ i ≤ k - 1, L.pathOf (p k) j ≠ shiftPath p 1 i := by
        intro j hj0 hjn i hik heq
        rcases eq_or_lt_of_le hik with rfl | hilt
        · exact ((H.isInjContour_iff _ _).mp hG16).2 j 0 hjn hj0 (heq.trans hG20).symm
        · exact hG6 (i + 1) (by omega) (by omega)
            (Loop.mem_pathSupport.mpr ⟨j, hjn, heq.trans (by show p (1 + i) = p (i + 1); congr 1; omega)⟩)
      obtain ⟨g, hg0, hgm, hginj, hg1, hg2⟩ := H.concatenate_two_contours hG18 hG16 hG20 hdisj
      obtain ⟨j, hjn, hjeq⟩ := Loop.mem_pathSupport.mp hG4
      have hG30 : j < L.preCard := lt_of_le_of_ne hjn fun h => by
        subst h
        exact hpw k 1 le_rfl (by omega) (H.nodeMap.injective ((hjeq.symm.trans hG17).symm.trans hG10)).symm
      exact hmoeb g (k - 1 + L.preCard)
        ⟨hginj, k - 1, k - 1 + j, by omega, Nat.le_add_right _ _, Nat.add_lt_add_left hG30 _,
          by rw [hg2 j hjn, hjeq, hG10]; exact congrArg H.nodeMap hg0.symm,
          by rw [hgm, hG17, hg1 (k - 1) le_rfl, hG20, hG15]⟩
  · intro h10 hkn
    have hG12 : p (k - 1) = H.nodeMap (p k) := hkn ▸ (Equiv.apply_symm_apply _ _).symm
    have hTP := L.map_mem hp0
    obtain ⟨hG16, hclose⟩ := Loop.isInjContour_pathOf hloop hTP
    have hF4 : L.pathOf (L.map (p 0)) L.preCard = p 0 := by
      have e1 : (L.map ^ (L.preCard + 1)) (p 0) = p 0 := by
        rw [← L.card_pos.2.2, L.pow_card_eq_one, Equiv.Perm.one_apply]
      rwa [pow_succ, Equiv.Perm.mul_apply] at e1
    have hG5 := (L.mem_darts_iff_mem_pathSupport hTP (p k)).mp hpk
    have hG6 : ∀ i, 0 < i → i < k → p i ∉ Loop.pathSupport (L.pathOf (L.map (p 0))) L.preCard :=
      fun i h1 h2 hm => hmid i h1 h2 ((L.mem_darts_iff_mem_pathSupport hTP _).mpr hm)
    rw [hF4] at hclose
    rcases hclose with hA | hB
    · exact hG6 1 (by omega) (by omega) (Loop.mem_pathSupport.mpr ⟨0, Nat.zero_le _, hA.trans h10.symm⟩)
    · have hG17 := (H.nodeMap_inverse_representation _ _).mpr hB
      have hdisj : ∀ j, 0 < j → j ≤ k - 1 → ∀ i ≤ L.preCard, p j ≠ L.pathOf (L.map (p 0)) i :=
        fun j hj0 hjk i hi heq => hG6 j hj0 (by omega) (Loop.mem_pathSupport.mpr ⟨i, hi, heq.symm⟩)
      obtain ⟨g, hg0, hgm, hginj, hg1, hg2⟩ :=
        H.concatenate_two_contours hG16 (H.isInjContour_mono hinj (by omega)) hF4 hdisj
      obtain ⟨j, hjn, hjeq⟩ := Loop.mem_pathSupport.mp hG5
      have hG29 : 0 < j := Nat.pos_of_ne_zero fun h => by
        subst h; exact hpw (k - 1) 0 (by omega) (by omega) ((hjeq ▸ hG12).trans hG17.symm).symm
      exact hmoeb g (L.preCard + (k - 1))
        ⟨hginj, j, L.preCard, hG29, hjn, Nat.lt_add_of_pos_right (by omega),
          by rw [hg1 _ le_rfl, hF4, hG17, hg0],
          by rw [hgm, hg1 j hjn, hjeq, hG12]⟩

/-! ## Face/Node Loop Lemmas and `lemmaICJHAOQ` (`hypermap.hl`:7465–7757) -/

theorem isInjContour_faceContour_of_injOrbit (H : Hypermap α) (x : α) {k : ℕ}
    (h : injOrbit H.faceMap x k) : H.isInjContour (H.faceContour x) k := by
  rw [H.isInjContour_iff]; rw [injOrbit_iff] at h
  exact ⟨H.isContour_faceContour x k, fun i j hi hj => (h i j hi hj).symm⟩

theorem isInjContour_faceContour (H : Hypermap α) (x : α) {k : ℕ}
    (hk : k < (H.face x).ncard) : H.isInjContour (H.faceContour x) k :=
  H.isInjContour_faceContour_of_injOrbit x (H.faceMap_permutes.injOrbit_of_lt_ncard hk)

theorem pow_card_face_apply_self (H : Hypermap α) (x : α) :
    (H.faceMap ^ (H.face x).ncard) x = x :=
  H.faceMap_permutes.pow_ncard_orbitMap_apply_self x

theorem isInjContour_nodeContour_of_injOrbit (H : Hypermap α) (x : α) {k : ℕ}
    (h : injOrbit H.nodeMap.symm x k) : H.isInjContour (H.nodeContour x) k := by
  rw [H.isInjContour_iff]; rw [injOrbit_iff] at h
  exact ⟨H.isContour_nodeContour x k, fun i j hi hj => (h i j hi hj).symm⟩

theorem isInjContour_nodeContour (H : Hypermap α) (x : α) {k : ℕ}
    (hk : k < (H.node x).ncard) : H.isInjContour (H.nodeContour x) k :=
  H.isInjContour_nodeContour_of_injOrbit x
    (H.nodeMap_permutes.symm.injOrbit_of_lt_ncard (PermutesOn.orbitMap_symm H.nodeMap_permutes x ▸ hk))

theorem pow_card_node_apply_self (H : Hypermap α) (x : α) :
    (H.nodeMap ^ (H.node x).ncard) x = x :=
  H.nodeMap_permutes.pow_ncard_orbitMap_apply_self x

theorem pow_card_node_symm_apply_self (H : Hypermap α) (x : α) :
    (H.nodeMap.symm ^ (H.node x).ncard) x = x :=
  ((pow_apply_iff_inv_pow_apply H.nodeMap (H.node x).ncard x x).mp (H.pow_card_node_apply_self x).symm).symm

theorem nodeContour_connection (H : Hypermap α) {x y : α} (hy : y ∈ H.node x) :
    ∃ k : ℕ, k < (H.node x).ncard ∧ H.nodeContour x 0 = x ∧ H.nodeContour x k = y ∧
      H.isInjContour (H.nodeContour x) k := by
  have horb : orbitMap H.nodeMap.symm x = H.node x := PermutesOn.orbitMap_symm H.nodeMap_permutes x
  obtain ⟨k, hk, hkeq⟩ := H.nodeMap_permutes.symm.exists_lt_ncard_pow_apply (horb.symm ▸ hy)
  have hk' : k < (H.node x).ncard := horb ▸ hk
  exact ⟨k, hk', H.nodeContour_zero x, hkeq.symm, H.isInjContour_nodeContour x hk'⟩

theorem exists_pow_nodeMap_symm_apply_of_mem_node (H : Hypermap α) {x y : α}
    (hy : y ∈ H.node x) :
    ∃ j : ℕ, j < (H.node x).ncard ∧ y = (H.nodeMap.symm ^ j) x := by
  obtain ⟨j, hj, -, hjk, -⟩ := H.nodeContour_connection hy
  exact ⟨j, hj, hjk.symm⟩

theorem not_exists_face_step_contour_meeting_node (H : Hypermap α) (L : Loop α)
    (hloop : Loop.IsLoopOf H L)
    (hmoeb : ∀ (q : ℕ → α) (m : ℕ), ¬ H.IsMoebiusContour q m) :
    ¬ ∃ (p : ℕ → α) (k : ℕ), 1 ≤ k ∧ H.isContour p k ∧ p 0 ∈ L.darts ∧
      (∀ i : ℕ, 0 < i → i ≤ k → p i ∉ L.darts) ∧
      p 1 = H.faceMap (p 0) ∧ H.node (p 0) ≠ H.node (p k) ∧
      ∃ y : α, y ∈ H.node (p k) ∧ y ∈ L.darts := by
  classical
  rintro ⟨p, k, hk1, hcont, hp0, hmid, h1f, hne, y, hy1, hy2⟩
  have hex : ∃ s : ℕ, s ≤ k ∧ p s ∈ H.node (p k) := ⟨k, le_rfl, mem_orbitMap_self _ _⟩
  set s := Nat.find hex
  obtain ⟨hsk, hps⟩ := Nat.find_spec hex
  have hmin : ∀ m < s, ¬ (m ≤ k ∧ p m ∈ H.node (p k)) := fun _ hm => Nat.find_min hex hm
  have hnodes : H.node (p k) = H.node (p s) := H.node_eq_of_mem hps
  have h0s : p 0 ≠ p s := fun hc => hne (hc ▸ hnodes.symm)
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => h0s (by rw [h])
  have hpsL : p s ∉ L.darts := hmid s hs0 hsk
  have hex2 : ∃ u : ℕ, u < (H.node (p s)).ncard ∧ H.nodeContour (p s) u ∈ L.darts := by
    obtain ⟨u, hu1, -, hu3, -⟩ := H.nodeContour_connection (hnodes ▸ hy1)
    exact ⟨u, hu1, hu3.symm ▸ hy2⟩
  set t := Nat.find hex2
  obtain ⟨ht1, ht2⟩ := Nat.find_spec hex2
  have hmin2 : ∀ m < t, ¬ (m < (H.node (p s)).ncard ∧ H.nodeContour (p s) m ∈ L.darts) :=
    fun _ hm => Nat.find_min hex2 hm
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h => hpsL (by
    have ht2' : H.nodeContour (p s) t ∈ L.darts := ht2
    rwa [h, H.nodeContour_zero] at ht2')
  obtain ⟨w, d, hds, hw0, hwd, hwinj, hseg⟩ := H.exists_injContour_of_isContour (H.isContour_mono hcont hsk)
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => h0s (hw0 ▸ (h ▸ hwd))
  have hw0L : w 0 ∈ L.darts := hw0.symm ▸ hp0
  have hF27 : ∀ i, 0 < i → i ≤ d → w i ∉ L.darts := fun i hi0 hid hmem => by
    rcases eq_or_lt_of_le hid with rfl | h
    · exact hpsL (hwd ▸ hmem)
    · obtain ⟨j, hij, hjs, hwi, -⟩ := hseg i h
      exact hmid j (by omega) (by omega) (hwi ▸ hmem)
  have hF28 : w 1 = H.faceMap (w 0) := by
    have hstep1 := (H.isContour_iff w d).mp ((H.isInjContour_iff w d).mp hwinj).1 0 hd0
    rcases hloop (w 0) hw0L with hA | hB
    · have hp1 : p 1 = L.map (w 0) := by rw [h1f, ← hw0, hA]
      exact absurd (hp1 ▸ L.map_mem hw0L) (hmid 1 (by omega) hk1)
    · exact hstep1.resolve_right fun h1 => hF27 1 (by omega) (by omega) ((h1.trans hB.symm) ▸ L.map_mem hw0L)
  have hF29 : H.isInjContour (H.nodeContour (w d)) t := H.isInjContour_nodeContour _ (hwd.symm ▸ ht1)
  have hF30 : H.nodeContour (w d) 0 = w d := H.nodeContour_zero _
  have hdisj : ∀ j, 0 < j → j ≤ t → ∀ i ≤ d, H.nodeContour (w d) j ≠ w i := fun j hj0 hjt i hid heq => by
    rcases eq_or_lt_of_le hid with rfl | h
    · exact ((H.isInjContour_iff _ _).mp hF29).2 j 0 hjt hj0 (heq.trans hF30.symm).symm
    · obtain ⟨u, hiu, hus, hwi, -⟩ := hseg i h
      have hmem : p u ∈ H.node (p k) := by
        rw [← hwi, ← heq, hnodes, ← hwd]
        have h1 : H.nodeContour (w d) j ∈ orbitMap H.nodeMap.symm (w d) := pow_apply_mem_orbitMap _ _ _
        rwa [PermutesOn.orbitMap_symm H.nodeMap_permutes] at h1
      exact hmin u (by omega) ⟨by omega, hmem⟩
  obtain ⟨g, hg0, hgm, hginj, hg1, hg2⟩ := H.concatenate_two_contours hwinj hF29 hF30.symm hdisj
  have hM6 : ∀ i, 0 < i → i < d + t → g i ∉ L.darts := fun i hi0 hidt hmem => by
    rcases le_or_gt i d with hid | hid
    · exact hF27 i hi0 hid (hg1 i hid ▸ hmem)
    · obtain ⟨l, rfl⟩ : ∃ l, i = d + (l + 1) := ⟨i - d - 1, by omega⟩
      exact hmin2 (l + 1) (by omega) ⟨by omega, hwd ▸ (hg2 (l + 1) (by omega) ▸ hmem)⟩
  have hgdt : g (d + t) = H.nodeMap.symm (g (d + t - 1)) := by
    rw [hgm, show d + t - 1 = d + (t - 1) by omega, hg2 (t - 1) (by omega)]
    show (H.nodeMap.symm ^ t) (w d) = H.nodeMap.symm ((H.nodeMap.symm ^ (t - 1)) (w d))
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    rw [pow_succ', Equiv.Perm.mul_apply]
  exact (H.first_last_step_exclusive L g (d + t) hloop hginj (by omega)
    (hg0.symm ▸ hw0L) (hgm.symm ▸ (hwd.symm ▸ ht2)) hM6 hmoeb).2
    (by rw [hg1 1 (by omega), hF28, hg0]) hgdt

/-! ## Atoms: Partitioning Loops (`hypermap.hl`:7758–8118) -/

variable {H : Hypermap α} {x y z : α} {β : Type*} [DecidableEq β] {γ : Type*} [DecidableEq γ]

def IsNodeGoing (H : Hypermap α) (L : Loop α) (x y : α) : Prop :=
  ∃ k : ℕ, y = (L.map ^ k) x ∧ ∀ i ≤ k, (L.map ^ i) x = (H.nodeMap.symm ^ i) x

def atom (H : Hypermap α) (L : Loop α) (x : α) : Set α :=
  {y | H.IsNodeGoing L x y ∨ H.IsNodeGoing L y x}

theorem atom_reflect (H : Hypermap α) (L : Loop α) (x : α) : x ∈ H.atom L x :=
  Or.inl ⟨0, rfl, fun i hi => by rw [Nat.le_zero.mp hi, pow_zero, pow_zero]⟩

theorem atom_sym (H : Hypermap α) {L : Loop α} {x y : α} (h : y ∈ H.atom L x) :
    x ∈ H.atom L y := h.symm

theorem IsNodeGoing.trans {L : Loop α} (h1 : H.IsNodeGoing L x y)
    (h2 : H.IsNodeGoing L y z) : H.IsNodeGoing L x z := by
  obtain ⟨m, hm1, hm2⟩ := h1; obtain ⟨k, hk1, hk2⟩ := h2
  refine ⟨k + m, by rw [pow_add, Equiv.Perm.mul_apply, ← hm1, hk1], fun i hi => ?_⟩
  rcases le_or_gt i m with him | him
  · exact hm2 i him
  · obtain ⟨j, rfl⟩ : ∃ j, i = m + j := ⟨i - m, by omega⟩
    rw [Nat.add_comm m j, pow_add, Equiv.Perm.mul_apply, ← hm1, hk2 j (by omega),
      hm1, hm2 m le_rfl, ← Equiv.Perm.mul_apply, ← pow_add]

theorem IsNodeGoing.on_way {L : Loop α} (h1 : H.IsNodeGoing L x y)
    (h2 : H.IsNodeGoing L x z) : H.IsNodeGoing L y z ∨ H.IsNodeGoing L z y := by
  have step : ∀ {a b : α} {m k : ℕ}, m ≤ k → a = (L.map ^ m) x →
      (∀ i ≤ m, (L.map ^ i) x = (H.nodeMap.symm ^ i) x) → b = (L.map ^ k) x →
      (∀ i ≤ k, (L.map ^ i) x = (H.nodeMap.symm ^ i) x) → H.IsNodeGoing L a b := by
    intro a b m k hmk ha1 ha2 hb1 hb2
    obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
    refine ⟨d, by rwa [Nat.add_comm m d, pow_add, Equiv.Perm.mul_apply, ← ha1] at hb1, fun i hi => ?_⟩
    rw [ha1, ← Equiv.Perm.mul_apply, ← pow_add, hb2 (i + m) (by omega),
      ha2 m le_rfl, ← Equiv.Perm.mul_apply, ← pow_add]
  obtain ⟨m, hm1, hm2⟩ := h1; obtain ⟨k, hk1, hk2⟩ := h2
  rcases le_or_gt m k with hmk | hmk
  · exact Or.inl (step hmk hm1 hm2 hk1 hk2)
  · exact Or.inr (step hmk.le hk1 hk2 hm1 hm2)

theorem IsNodeGoing.second_on_way {L : Loop α} (h1 : H.IsNodeGoing L x z)
    (h2 : H.IsNodeGoing L y z) : H.IsNodeGoing L x y ∨ H.IsNodeGoing L y x := by
  have step : ∀ {a b : α} {m k : ℕ}, m ≤ k → z = (L.map ^ m) a →
      z = (L.map ^ k) b → (∀ i ≤ k, (L.map ^ i) b = (H.nodeMap.symm ^ i) b) →
      H.IsNodeGoing L b a := by
    intro a b m k hmk ha hb1 hb2
    obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
    refine ⟨d, ?_, fun i hi => hb2 i (by omega)⟩
    have e2 : (L.map ^ m) a = (L.map ^ m) ((L.map ^ d) b) := by
      have e := ha.symm.trans hb1; rwa [pow_add, Equiv.Perm.mul_apply] at e
    exact (L.map ^ m).injective e2
  obtain ⟨m, hm1, hm2⟩ := h1; obtain ⟨k, hk1, hk2⟩ := h2
  rcases le_or_gt m k with hmk | hmk
  · exact Or.inr (step hmk hm1 hk1 hk2)
  · exact Or.inl (step hmk.le hk1 hm1 hm2)

theorem atom_trans (H : Hypermap α) {L : Loop α} {x y z : α} (h1 : x ∈ H.atom L y)
    (h2 : y ∈ H.atom L z) : x ∈ H.atom L z := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h2.trans h1)
  · exact (h1.on_way h2).symm
  · exact (h1.second_on_way h2).symm
  · exact Or.inr (h1.trans h2)

theorem atom_subset_darts (H : Hypermap α) (L : Loop α) (hx : x ∈ L.darts) :
    H.atom L x ⊆ ↑L.darts := by
  rintro y (⟨k, rfl, -⟩ | ⟨k, hk, -⟩)
  · exact L.pow_map_mem hx k
  · by_cases hy : y ∈ L.darts
    · exact hy
    · exact (hk.trans (L.pow_fix_of_not_mem hy k).2) ▸ hx

theorem atom_eq_singleton_of_not_mem (H : Hypermap α) (L : Loop α)
    (hx : x ∉ L.darts) : H.atom L x = {x} := by
  ext y; simp only [Set.mem_singleton_iff]
  refine ⟨?_, fun h => h ▸ H.atom_reflect L x⟩
  rintro (⟨k, rfl, -⟩ | ⟨k, hk, -⟩)
  · exact (L.pow_fix_of_not_mem hx k).2
  · have h := congrArg (⇑(L.invMap ^ k)) hk
    rw [(L.pow_inverse_evaluation y k).2, (L.pow_fix_of_not_mem hx k).1] at h
    exact h.symm

theorem atom_subset_node (H : Hypermap α) (L : Loop α) (x : α) :
    H.atom L x ⊆ H.node x := by
  rintro y (⟨k, hk, hagree⟩ | ⟨k, hk, hagree⟩)
  · have h2 : y ∈ orbitMap H.nodeMap.symm x := ⟨k, (hk.trans (hagree k le_rfl)).symm⟩
    rwa [PermutesOn.orbitMap_symm H.nodeMap_permutes x] at h2
  · exact ⟨k, ((pow_apply_iff_inv_pow_apply H.nodeMap k x y).mpr (hk.trans (hagree k le_rfl))).symm⟩

theorem atom_finite (H : Hypermap α) (L : Loop α) (x : α) :
    (H.atom L x).Finite ∧ 1 ≤ (H.atom L x).ncard :=
  have hfin := (orbitMap_finite H.nodeMap_permutes x).subset (H.atom_subset_node L x)
  ⟨hfin, (Set.ncard_pos hfin).mpr ⟨x, H.atom_reflect L x⟩⟩

theorem atom_eq_of_mem (H : Hypermap α) {L : Loop α} {x y : α}
    (h : y ∈ H.atom L x) : H.atom L x = H.atom L y :=
  Set.ext fun _ => ⟨fun hz => H.atom_trans hz (H.atom_sym h), fun hz => H.atom_trans hz h⟩

theorem map_mem_atom_of_eq_node_symm (H : Hypermap α) {L : Loop α} {x y : α}
    (h : y ∈ H.atom L x) (hqn : L.map y = H.nodeMap.symm y) :
    L.map y ∈ H.atom L x := by
  rw [H.atom_eq_of_mem h]
  refine Or.inl ⟨1, by rw [pow_one], fun i hi => ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hqn]

theorem invMap_mem_atom_of_eq (H : Hypermap α) {L : Loop α} {x y : α}
    (h : y ∈ H.atom L x) (hqn : y = H.nodeMap.symm (L.invMap y)) :
    L.invMap y ∈ H.atom L x := by
  rw [H.atom_eq_of_mem h]
  refine Or.inr ⟨1, by rw [pow_one, (L.inverse_evaluation y).2], fun i hi => ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [pow_zero, pow_zero]
  · rw [pow_one, pow_one, (L.inverse_evaluation y).2]; exact hqn

theorem exists_border_of_atom (H : Hypermap α) (L : Loop α) (x : α)
    (hx : x ∈ L.darts)
    (hyz : ∃ y ∈ L.darts, ∃ z ∈ L.darts, H.node y ≠ H.node z) :
    ∃ h ∈ H.atom L x, ∃ t ∈ H.atom L x,
      L.map h ≠ H.nodeMap.symm h ∧ t ≠ H.nodeMap.symm (L.invMap t) := by
  have hne_all : (↑L.darts : Set α) ⊆ H.atom L x → False := fun hsub => by
    obtain ⟨y, hy, z, hz, hne⟩ := hyz
    exact hne ((H.node_eq_of_mem (H.atom_subset_node L x (hsub hy))).symm.trans
      (H.node_eq_of_mem (H.atom_subset_node L x (hsub hz))))
  have hexh : ∃ a ∈ H.atom L x, L.map a ≠ H.nodeMap.symm a := by
    by_contra hcon; push Not at hcon
    have hall : ∀ k, (L.map ^ k) x ∈ H.atom L x := fun k => by
      induction k with
      | zero => exact H.atom_reflect L x
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact H.map_mem_atom_of_eq_node_symm ih (hcon _ ih)
    exact hne_all fun y hy => by
      obtain ⟨k, -, rfl⟩ := L.exists_pow_apply hx hy; exact hall k
  have hext : ∃ a ∈ H.atom L x, a ≠ H.nodeMap.symm (L.invMap a) := by
    by_contra hcon; push Not at hcon
    have hall : ∀ k, (L.invMap ^ k) x ∈ H.atom L x := fun k => by
      induction k with
      | zero => exact H.atom_reflect L x
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact H.invMap_mem_atom_of_eq ih (hcon _ ih)
    exact hne_all fun y hy => by
      obtain ⟨k, -, rfl⟩ := L.exists_pow_apply hx hy
      have hperm : PermutesOn L.invMap L.darts := L.map_permutes.symm
      obtain ⟨j, hj⟩ := hperm.exists_pow_apply_eq_inv_pow k x
      rw [L.inverse_on_loop.1, hj]; exact hall j
  obtain ⟨h, hh, h1⟩ := hexh; obtain ⟨t, ht, h2⟩ := hext
  exact ⟨h, hh, t, ht, h1, h2⟩

/-! ## Normal Loop Families and Quotient Preliminaries (`hypermap.hl`:8120–8383) -/

def IsNormalFamily (H : Hypermap α) (NF : Set (Loop α)) : Prop :=
  (∀ L ∈ NF, Loop.IsLoopOf H L ∧ ∃ x ∈ H.darts, x ∈ L.darts) ∧
  (∀ L ∈ NF, ∃ y ∈ L.darts, ∃ z ∈ L.darts, H.node y ≠ H.node z) ∧
  (∀ L ∈ NF, ∀ L' ∈ NF, ∀ x : α, x ∈ L.darts → x ∈ L'.darts → L = L') ∧
  (∀ L ∈ NF, ∀ x y : α, x ∈ L.darts → y ∈ H.node x → ∃ L' ∈ NF, y ∈ L'.darts)

theorem darts_subset_darts_of_isNormalFamily (H : Hypermap α) {NF : Set (Loop α)}
    {L : Loop α} (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) : ↑L.darts ⊆ ↑H.darts :=
  let ⟨hloop, _, hxH, hxL⟩ := hnf.1 L hL
  Finset.coe_subset.mpr (Loop.darts_subset_of_isLoopOf hloop hxH hxL)

def atomsOfFamily (H : Hypermap α) (NF : Set (Loop α)) : Set (Set α) :=
  {a | ∃ L ∈ NF, ∃ x ∈ L.darts, a = H.atom L x}

def dartsOfFamily (NF : Set (Loop α)) : Set α := {x | ∃ L ∈ NF, x ∈ L.darts}

theorem mem_darts_of_mem_atom (H : Hypermap α) {L : Loop α} (hx : x ∈ L.darts)
    (hy : y ∈ H.atom L x) : y ∈ L.darts :=
  Finset.mem_coe.mp (H.atom_subset_darts L hx hy)

theorem mem_darts_of_isNormalFamily (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) : x ∈ H.darts :=
  Finset.mem_coe.mp (H.darts_subset_darts_of_isNormalFamily hnf hL (Finset.mem_coe.mpr hx))

theorem mem_dartsOfFamily {NF : Set (Loop α)} {L : Loop α} {x : α}
    (hL : L ∈ NF) (hx : x ∈ L.darts) : x ∈ dartsOfFamily NF := ⟨L, hL, hx⟩

theorem mem_dartsOfFamily_iff {NF : Set (Loop α)} {x : α} :
    x ∈ dartsOfFamily NF ↔ ∃ L ∈ NF, x ∈ L.darts := Iff.rfl

theorem dartsOfFamily_eq_sUnion_atomsOfFamily (H : Hypermap α) {NF : Set (Loop α)} :
    dartsOfFamily NF = ⋃₀ H.atomsOfFamily NF :=
  Set.ext fun y => ⟨fun ⟨L, hL, hy⟩ => ⟨H.atom L y, ⟨L, hL, y, hy, rfl⟩, H.atom_reflect L y⟩,
    fun ⟨_, ⟨L, hL, _, hx, hEq⟩, hy⟩ => ⟨L, hL, H.mem_darts_of_mem_atom hx (hEq ▸ hy)⟩⟩

theorem dartsOfFamily_subset_darts (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : dartsOfFamily NF ⊆ ↑H.darts :=
  fun _ ⟨_, hL, hy⟩ => H.mem_darts_of_isNormalFamily hnf hL hy

theorem dartsOfFamily_finite (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : (dartsOfFamily NF).Finite :=
  H.darts.finite_toSet.subset (H.dartsOfFamily_subset_darts hnf)

theorem nodeMap_pow_mem_dartsOfFamily (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) (n : ℕ) :
    (H.nodeMap ^ n) x ∈ dartsOfFamily NF := by
  induction n with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨L, hL, hik⟩ := ih
    exact hnf.2.2.2 L hL _ _ hik (apply_mem_orbitMap _ _)

theorem not_darts_subset_node_of_isNormalFamily (H : Hypermap α) {NF : Set (Loop α)}
    {L : Loop α} (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (x : α) :
    ¬ (↑L.darts : Set α) ⊆ H.node x := fun hsub => by
  obtain ⟨y, hy, z, hz, hne⟩ := hnf.2.1 L hL
  exact hne ((H.node_eq_of_mem (hsub hy)).symm.trans (H.node_eq_of_mem (hsub hz)))

theorem IsNormalFamily.eq_of_mem_of_mem {NF : Set (Loop α)} {L L' : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hL' : L' ∈ NF)
    (hx : x ∈ L.darts) (hx' : x ∈ L'.darts) : L = L' :=
  hnf.2.2.1 L hL L' hL' x hx hx'

noncomputable def atomChoice (H : Hypermap α) (NF : Set (Loop α)) (x : α) : Set α :=
  open Classical in
  if h : x ∈ dartsOfFamily NF then H.atom (Classical.choose h) x else {x}

theorem atomChoice_of_not_mem (H : Hypermap α) {NF : Set (Loop α)}
    (hx : x ∉ dartsOfFamily NF) : H.atomChoice NF x = {x} := by
  simp [atomChoice, hx]

theorem atomChoice_eq_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.atomChoice NF x = H.atom L x := by
  have hmem : x ∈ dartsOfFamily NF := ⟨L, hL, hx⟩
  simp only [atomChoice, hmem, ↓reduceDIte]
  obtain ⟨hL', hx'⟩ := Classical.choose_spec hmem
  rw [hnf.eq_of_mem_of_mem hL' hL hx' hx]

theorem atom_mem_atomsOfFamily (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hL : L ∈ NF) (hx : x ∈ L.darts) : H.atom L x ∈ H.atomsOfFamily NF :=
  ⟨L, hL, x, hx, rfl⟩

theorem atomsOfFamily_finite (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : (H.atomsOfFamily NF).Finite := by
  have himg : H.atomChoice NF '' dartsOfFamily NF = H.atomsOfFamily NF := by
    ext a
    exact ⟨fun ⟨_, ⟨L, hL, hyL⟩, h⟩ => h ▸ (H.atomChoice_eq_atom hnf hL hyL ▸ H.atom_mem_atomsOfFamily hL hyL),
      fun ⟨L, hL, y, hyL, h⟩ => ⟨y, mem_dartsOfFamily hL hyL, H.atomChoice_eq_atom hnf hL hyL |>.trans h.symm⟩⟩
  exact himg ▸ (H.dartsOfFamily_finite hnf).image _

theorem isNormalFamily_finite_and_card_le (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : NF.Finite ∧ NF.ncard ≤ H.darts.card := by
  classical
  set f : dartsOfFamily NF → Loop α := fun x => Classical.choose x.2
  have hf_spec : ∀ x : dartsOfFamily NF, f x ∈ NF ∧ (x : α) ∈ (f x).darts :=
    fun x => Classical.choose_spec x.2
  have hrange : Set.range f = NF := by
    ext L
    refine ⟨fun ⟨x, h⟩ => h ▸ (hf_spec x).1, fun hL => ?_⟩
    obtain ⟨-, y, _, hyL⟩ := hnf.1 L hL
    exact ⟨⟨y, L, hL, hyL⟩, hnf.eq_of_mem_of_mem (hf_spec ⟨y, L, hL, hyL⟩).1 hL (hf_spec ⟨y, L, hL, hyL⟩).2 hyL⟩
  have : Finite (dartsOfFamily NF) := Set.finite_coe_iff.mpr (H.dartsOfFamily_finite hnf)
  refine ⟨hrange ▸ Set.finite_range f, ?_⟩
  rw [← hrange]
  calc (Set.range f).ncard ≤ (Set.univ : Set (dartsOfFamily NF)).ncard := by
        rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
    _ = (dartsOfFamily NF).ncard := by rw [Set.ncard_univ, Nat.card_coe_set_eq]
    _ ≤ H.darts.card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (H.dartsOfFamily_subset_darts hnf) H.darts.finite_toSet

end Hypermap

end Kepler.Text
