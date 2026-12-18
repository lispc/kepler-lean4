module

public import Kepler.Text.Local.Scs.ConcreteSystems
public import Kepler.Geom.Aff
public import Kepler.Geom.Coplanar
public import Kepler.Geom.LuneVolume
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.LeafCell.WedgeSplit
public import Kepler.Text.Trig.SphereKit
public import Kepler.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# SCS Appendix Conclusions (`WKEIDFT`, `PEDSLGV1`, `PEDSLGV2`, `YRTAFYH`)

Proves the diagonal-stabilization arrow theorem `WKEIDFT_concl`, the 6-gon
stabilization and lower-bound transports `PEDSLGV1_concl` and `PEDSLGV2_concl`,
and the 6-gon empty-arrow reduction `YRTAFYH_concl` (`appendix.hl:1321-1408`).
-/

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

private theorem la1p1_back_self {k i : ℕ} (hk : 0 < k) (m : ℕ) :
    ((i + m) + k - i % k) % k = m % k := by
  have h1 : k * (i / k) + i % k = i := Nat.div_add_mod i k
  have h2 : i % k < k := Nat.mod_lt i hk
  have h3 : k * (i / k + 1) = k * (i / k) + k := by ring
  rw [show (i + m) + k - i % k = m + k * (i / k + 1) by omega, Nat.add_mul_mod_self_left]

private theorem la1p1_psort_iff {k : ℕ} (a b c d : ℕ) :
    psort k (a, b) = psort k (c, d) ↔
      (a % k = c % k ∧ b % k = d % k) ∨ (a % k = d % k ∧ b % k = c % k) :=
  ⟨la1psort_cases, by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · simp only [psort, h1, h2]
    · exact (la1psort_symm k a b).trans (by simp only [psort, h1, h2])⟩

private theorem la1p1_psort_shift {k i p q p' q' u v : ℕ}
    (hmod : (i + p') % k = p % k) (hsum : p' + q = p + q') :
    psort k (p', q') = psort k (u, v) ↔ psort k (p, q) = psort k (i + u, i + v) := by
  have hqp : (i + q') % k = q % k := by
    refine Nat.ModEq.add_right_cancel' p ?_
    have h1 : Nat.ModEq k (i + q' + p) (q + (i + p')) := by
      show (i + q' + p) % k = (q + (i + p')) % k
      congr 1; omega
    exact h1.trans (Nat.ModEq.add_left q hmod)
  have hadd : ∀ a b, a % k = b % k ↔ (i + a) % k = (i + b) % k :=
    fun a b => ⟨fun h => Nat.ModEq.add_left i h, Nat.ModEq.add_left_cancel' i⟩
  simp only [la1p1_psort_iff, hadd p' u, hadd q' v, hadd p' v, hadd q' u, hmod, hqp]

private theorem la1p1_diag_shift {k i u v : ℕ} :
    scsDiag k (i + u) (i + v) ↔ scsDiag k u v := by
  have h : ∀ a b, (i + a) % k = (i + b) % k ↔ a % k = b % k :=
    fun a b => ⟨Nat.ModEq.add_left_cancel' i, Nat.ModEq.add_left i⟩
  simp only [scsDiag, Nat.add_assoc, h]

private theorem la1p1_per2_step {f : ℕ → ℕ → ℝ} {k : ℕ} (hper : Periodic2 f k) (x : ℕ) :
    f x (x + 1) = f (x % k) (x % k + 1) := by
  rw [la1periodic2_mod hper x (x + 1), la1periodic2_mod hper (x % k) (x % k + 1),
    Nat.mod_mod, Nat.mod_add_mod]

private theorem la1p1_range_shift {α : Type} {x : ℕ → α} {k i : ℕ} (hk : 0 < k)
    (hxper : Periodic x k) : Set.range (fun m => x (i + m)) = Set.range x := by
  ext y; constructor
  · rintro ⟨m, rfl⟩; exact ⟨i + m, rfl⟩
  · rintro ⟨m, rfl⟩
    refine ⟨(m + k - i % k) % k, ?_⟩
    dsimp only; rw [la1periodic_mod hxper, la1shift_rho hk m, ← la1periodic_mod hxper m]

private theorem la1p1_range_trip {v : ℕ → V3} {k i : ℕ} (hk : 0 < k) (hper : Periodic v k) :
    Set.range (fun m => v (i + m)) = Set.range v ∧
    Set.range (fun m => ({v (i + m), v (i + (m + 1))} : Set V3)) =
      Set.range (fun m => ({v m, v (m + 1)} : Set V3)) ∧
    Set.range (fun m => (v (i + m), v (i + (m + 1)))) =
      Set.range (fun m => (v m, v (m + 1))) := by
  have hstep : ∀ {α : Type} (g : V3 → V3 → α), Periodic (fun m => g (v m) (v (m + 1))) k :=
    fun g m => by simp only [hper m, show m + k + 1 = m + 1 + k by omega, hper (m + 1)]
  exact ⟨la1p1_range_shift hk hper,
    la1p1_range_shift hk (hstep fun a b => ({a, b} : Set V3)),
    la1p1_range_shift hk (hstep Prod.mk)⟩

private theorem la1p1_regime_gen {s : ScsV39} {i : ℕ} (f : ℕ → ℕ → ℝ) (c0 c1 cd : ℝ)
    (hper : Periodic2 f s.k) (hsym : ∀ u v, f u v = f v u) (hm0 : ∀ m, f m m = c0)
    (hm1 : ∀ m, f m (m + 1) = c1) (hd : ∀ u v, scsDiag s.k u v → f u v = cd) (u v : ℕ) :
    f u v = f (i + u) (i + v) := by
  have hadj : ∀ x y, (x + 1) % s.k = y % s.k → f x y = c1 := fun x y h => by
    rw [la1periodic2_mod hper x y, ← h, ← la1periodic2_mod hper x (x + 1), hm1]
  by_cases h1 : u % s.k = v % s.k
  · rw [la1periodic2_mod hper u v, h1, hm0, la1periodic2_mod hper (i + u) (i + v),
      show (i + u) % s.k = (i + v) % s.k from Nat.ModEq.add_left i h1, hm0]
  · by_cases h2 : (u + 1) % s.k = v % s.k
    · rw [hadj u v h2, hadj (i + u) (i + v) (by rw [Nat.add_assoc]; exact Nat.ModEq.add_left i h2)]
    · by_cases h3 : u % s.k = (v + 1) % s.k
      · rw [hsym u v, hadj v u h3.symm, hsym (i + u) (i + v),
          hadj (i + v) (i + u) (by rw [Nat.add_assoc]; exact Nat.ModEq.add_left i h3.symm)]
      · have hdg : scsDiag s.k u v := ⟨h1, h2, h3⟩
        rw [hd u v hdg, hd (i + u) (i + v) (la1p1_diag_shift.mpr hdg)]

private theorem la1p1_unad_propEqu {s : ScsV39} (i : ℕ) (hu : unadornedV39 s) :
    unadornedV39 (scsPropEquV39 s i) := by
  obtain ⟨hlo, hhi, hstr, ham, hbm⟩ := hu
  exact ⟨by funext j; exact congrFun hlo (i + j), by funext j; exact congrFun hhi (i + j),
    by funext j; exact congrFun hstr (i + j), by funext j j'; exact congrFun (congrFun ham _) _,
    by funext j j'; exact congrFun (congrFun hbm _) _⟩

/-- HOL `YRTAFYH_concl` (appendix.hl:1554). -/
theorem YRTAFYH_concl : ∀ (s : ScsV39) (i j : ℕ), isScsV39 s → scsBasicV39 s →
    3 < s.k → scsDiag s.k i j → s.a i j ≤ cstab →
    isScsV39 (scsStabDiagV39 s i j) ∧ scsBasicV39 (scsStabDiagV39 s i j) := by
  intro s i j his _hbasic hk hdg hac
  obtain ⟨h1, h2, h3, -, -, -, -, h8, -, -, h11, -, h13, h14, h15, h16, -, h18, -, -, h21⟩ := his
  set b' : ℕ → ℕ → ℝ :=
    fun x y => if psort s.k (i, j) = psort s.k (x, y) then cstab else s.b x y
  have hb'per : Periodic2 b' s.k := fun x y =>
    ⟨by simp only [b', la1psort_add_left, (h11 x y).1],
     by have hps : psort s.k (x, y + s.k) = psort s.k (x, y) := by
          rw [la1psort_symm, la1psort_add_left, la1psort_symm]
        simp only [b', hps, (h11 x y).2]⟩
  have hb'sym : ∀ x y, b' x y = b' y x := fun x y => by
    simp only [b', la1psort_symm s.k x y, (h13 x y).2.2.2.1]
  have hb'ge : ∀ x y, s.a x y ≤ b' x y := fun x y => by
    simp only [b']; split_ifs with hpxy
    · obtain ⟨h1', h2'⟩ | ⟨h1', h2'⟩ := la1psort_cases hpxy
      · rw [la1periodic2_mod h8 x y, ← h1', ← h2', ← la1periodic2_mod h8 i j]; exact hac
      · rw [la1periodic2_mod h8 x y, ← h2', ← h1', ← la1periodic2_mod h8 j i, ← (h13 i j).1]; exact hac
    · exact (h14 x y).1.trans ((h14 x y).2.1.trans (h14 x y).2.2)
  have hb'nb : ∀ x, b' x (x + 1) = s.b x (x + 1) :=
    fun x => ite_eq_right (fun heq => absurd heq (la1psort_diag s.k hdg))
  refine ⟨⟨h1, h2, h3, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, h8, h8,
    hb'per, hb'per, fun _ _ => ⟨rfl, rfl⟩,
    fun x y => ⟨(h13 x y).1, (h13 x y).1, hb'sym x y, hb'sym x y, rfl⟩,
    fun x y => ⟨le_refl _, hb'ge x y, le_refl _⟩,
    h15, h16, fun _ h3' => absurd h3'.symm hk.ne,
    fun x _ => by change b' x (x + 1) ≤ cstab; rw [hb'nb]; exact h18 x hk,
    fun _ _ hj => hj.elim, fun _ _ hj => hj.elim, ?_⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩⟩
  change {x : ℕ | x < s.k ∧ (2 * h0 < b' x (x + 1) ∨ 2 < s.a x (x + 1))}.ncard + s.k ≤ 6
  simpa only [hb'nb] using h21

private theorem la1p1_equ (s : ScsV39) (a b a' b' b1 : ℝ) (p q p' q' : ℕ)
    (his : isScsV39 s) (hac : ∀ m, s.a m (m + 1) = a) (hbc : ∀ m, s.b m (m + 1) = b)
    (hsum : p' + q = p + q') (hk3 : 3 < s.k)
    (had : ∀ u v, scsDiag s.k u v → s.a u v = a')
    (hbd : ∀ u v, scsDiag s.k u v → s.b u v = b') (hdc : ∀ m, s.b m m = b1) :
    ∃ i, scsStabDiagV39 s p' q' = scsPropEquV39 (scsStabDiagV39 s p q) i := by
  obtain ⟨-, -, -, -, -, -, -, h8, -, -, h11, -, h13, -, h15, -, -, -, -, -, -⟩ := his
  have hk : 0 < s.k := by omega
  set i := (p + s.k - p' % s.k) % s.k
  have hmod : (i + p') % s.k = p % s.k := by
    rw [Nat.add_comm]; exact la1shift_rho (i := p') (m := p) hk
  refine ⟨i, scs_inj _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
    ⟨la1p1_unad_propEqu i ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩ rfl rfl ?_ ?_⟩
  · funext u v
    exact la1p1_regime_gen s.a 0 a a' h8 (fun u v => (h13 u v).1) h15 hac had u v
  · funext u v
    change (if psort s.k (p', q') = psort s.k (u, v) then cstab else s.b u v) =
      (if psort s.k (p, q) = psort s.k (i + u, i + v) then cstab else s.b (i + u) (i + v))
    simp only [la1p1_psort_shift hmod hsum]
    split_ifs
    · rfl
    · exact la1p1_regime_gen s.b b1 b b' h11 (fun u v => (h13 u v).2.2.2.1) hdc hbc hbd u v

private theorem la1p1_BBs_fwd {s : ScsV39} {i : ℕ} {v : ℕ → V3}
    (hk : 0 < s.k) (hv : BBsV39 s v) : BBsV39 (scsPropEquV39 s i) (fun m => v (i + m)) := by
  obtain ⟨hr, hper, hbnd, hfan⟩ := hv
  obtain ⟨r1, r2, r3⟩ := la1p1_range_trip (i := i) hk hper
  refine ⟨r1.symm ▸ hr, fun m => by change v (i + (m + s.k)) = v (i + m); rw [← Nat.add_assoc]; exact hper (i + m),
    fun a b => hbnd (i + a) (i + b), hfan.imp id fun hcf => ?_⟩
  beta_reduce; rwa [r1, r2, r3]

private theorem la1p1_BBs_back {s : ScsV39} {i : ℕ} {w : ℕ → V3}
    (hk : 0 < s.k) (hper2a : Periodic2 s.a s.k) (hper2b : Periodic2 s.b s.k)
    (hw : BBsV39 (scsPropEquV39 s i) w) :
    BBsV39 s (fun m => w ((m + s.k - i % s.k) % s.k)) := by
  obtain ⟨hr, hper, hbnd, hfan⟩ := hw
  have hper : Periodic w s.k := hper
  set g : ℕ → V3 := fun m => w ((m + s.k - i % s.k) % s.k)
  have hdm : i % s.k ≤ s.k := le_of_lt (Nat.mod_lt i hk)
  have hper' : Periodic g s.k := fun m => by
    show w (((m + s.k) + s.k - i % s.k) % s.k) = w ((m + s.k - i % s.k) % s.k)
    rw [show (m + s.k) + s.k - i % s.k = (m + s.k - i % s.k) + s.k by omega, Nat.add_mod_right]
  have hgi : ∀ m, g (i + m) = w m := fun m => by
    show w (((i + m) + s.k - i % s.k) % s.k) = w m
    rw [la1p1_back_self hk m, ← la1periodic_mod hper m]
  obtain ⟨r1, r2, r3⟩ := la1p1_range_trip (i := i) hk hper'
  have hr1 : Set.range g = Set.range w := by rw [← r1]; simp only [hgi]
  have hr2 : Set.range (fun m => ({g m, g (m + 1)} : Set V3)) =
      Set.range (fun m => ({w m, w (m + 1)} : Set V3)) := by rw [← r2]; simp only [hgi]
  have hr3 : Set.range (fun m => (g m, g (m + 1))) =
      Set.range (fun m => (w m, w (m + 1))) := by rw [← r3]; simp only [hgi]
  have htr : ∀ (f : ℕ → ℕ → ℝ), Periodic2 f s.k → ∀ r r',
      f r r' = f (i + (r + s.k - i % s.k) % s.k) (i + (r' + s.k - i % s.k) % s.k) :=
    fun f hf r r' => by
      rw [la1periodic2_mod hf r r', la1periodic2_mod hf (i + _) (i + _),
        la1shift_rho hk r, la1shift_rho hk r']
  refine ⟨hr1.symm ▸ hr, hper', fun r r' => ?_, hfan.imp id fun hcf => ?_⟩
  · rw [htr s.a hper2a r r', htr s.b hper2b r r']; exact hbnd _ _
  · beta_reduce at *; rwa [hr1, hr2, hr3]

private theorem la1p1_taustar_fwd {s : ScsV39} {i : ℕ} {v : ℕ → V3}
    (hk : 0 < s.k) (hk3 : 3 < s.k) (hper : Periodic v s.k) (hJ : s.J = fun _ _ => False) :
    taustarV39 (scsPropEquV39 s i) (fun m => v (i + m)) = taustarV39 s v := by
  have hJt : (scsPropEquV39 s i).J = fun _ _ => False := by funext a b; exact congrFun (congrFun hJ _) _
  have hk' : (scsPropEquV39 s i).k = s.k := rfl
  obtain ⟨r1, r2, r3⟩ := la1p1_range_trip (i := i) hk hper
  simp only [taustarV39, hk', ite_eq_right (by omega : ¬s.k ≤ 3),
    dsv_J_empty _ _ hJt, dsv_J_empty s v hJ, r1, r2, r3]
  rfl

private theorem la1p1_BBprime2_fwd {s : ScsV39} {i : ℕ} {v : ℕ → V3}
    (hk : 0 < s.k) (hk3 : 3 < s.k) (hper2a : Periodic2 s.a s.k)
    (hper2b : Periodic2 s.b s.k) (hJ : s.J = fun _ _ => False) (hv : v ∈ BBprime2V39 s) :
    (fun m => v (i + m)) ∈ BBprime2V39 (scsPropEquV39 s i) := by
  obtain ⟨⟨hBB, hmin, hneg⟩, hidx⟩ := hv
  have hper : Periodic v s.k := hBB.2.1
  have hback : ∀ z, BBsV39 (scsPropEquV39 s i) z →
      BBsV39 s (fun m => z ((m + s.k - i % s.k) % s.k)) := fun z => la1p1_BBs_back hk hper2a hper2b
  have hback_inv : ∀ (z : ℕ → V3), Periodic z s.k →
      (fun m => z (((i + m) + s.k - i % s.k) % s.k)) = z := fun z hz =>
    funext fun m => by rw [la1p1_back_self hk m, ← la1periodic_mod hz m]
  have hzback : ∀ z, BBsV39 (scsPropEquV39 s i) z →
      taustarV39 (scsPropEquV39 s i) z = taustarV39 s (fun m => z ((m + s.k - i % s.k) % s.k)) :=
    fun z hz => by
      rw [← la1p1_taustar_fwd hk hk3 (hback z hz).2.1 hJ, hback_inv z hz.2.1]
  have hvBf : (fun m => v (i + m)) ∈ BBprimeV39 (scsPropEquV39 s i) :=
    ⟨la1p1_BBs_fwd hk hBB, fun z hz => by
      rw [la1p1_taustar_fwd hk hk3 hper hJ, hzback z hz]; exact hmin _ (hback z hz),
      by rw [la1p1_taustar_fwd hk hk3 hper hJ]; exact hneg⟩
  have hidxT : ∀ u, Periodic u s.k →
      BBindexV39 (scsPropEquV39 s i) (fun m => u (i + m)) = BBindexV39 s u := fun u hu => by
    refine la1shift_ncard (i := i) hk fun j _ => ?_
    have e1 : s.a (i + j) (i + (j + 1)) = s.a ((i + j) % s.k) ((i + j) % s.k + 1) := by
      rw [← Nat.add_assoc, la1p1_per2_step hper2a]
    have e2 : dist (u (i + j)) (u (i + (j + 1))) =
        dist (u ((i + j) % s.k)) (u ((i + j) % s.k + 1)) := by
      rw [← Nat.add_assoc, la1periodic_mod hu (i + j), la1periodic_mod hu (i + j + 1),
        ← Nat.mod_add_mod (i + j) s.k 1, ← la1periodic_mod hu ((i + j) % s.k + 1)]
    exact show (s.a (i + j) (i + (j + 1)) = dist (u (i + j)) (u (i + (j + 1)))) ↔ _ by
      rw [e1, e2]; rfl
  obtain ⟨z, hz, hzval⟩ := la1bbindexMin_attained (scsPropEquV39 s i) _ hvBf
  have hzBp : (fun m => z ((m + s.k - i % s.k) % s.k)) ∈ BBprimeV39 s :=
    ⟨hback z hz.1, fun u hu => by
      rw [← hzback z hz.1, ← la1p1_taustar_fwd hk hk3 hu.2.1 hJ]
      exact hz.2.1 _ (la1p1_BBs_fwd hk hu), by rw [← hzback z hz.1]; exact hz.2.2⟩
  refine ⟨hvBf, le_antisymm ?_ (la1bbindexMin_le _ hvBf)⟩
  have h1 := la1bbindexMin_le s hzBp
  rw [← hidxT _ (hback z hz.1).2.1, hback_inv z hz.1.2.1, hzval] at h1
  rwa [hidxT v hper, hidx]

/-- HOL `WKEIDFT_concl` (WKEIDFT.hl:793, PROVED at :813). -/
theorem WKEIDFT_concl : ∀ (s : ScsV39) (a b a' b' b1 : ℝ) (p q p' q' : ℕ),
    isScsV39 s → scsBasicV39 s →
    (∀ i, s.a i (i + 1) = a) → (∀ i, s.b i (i + 1) = b) → p' + q = p + q' →
    scsDiag s.k p q → scsDiag s.k p' q' → 3 < s.k →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab) →
    (∀ i j, scsDiag s.k i j → s.a i j = a') →
    (∀ i j, scsDiag s.k i j → s.b i j = b') →
    (∀ i, s.b i i = b1) →
    scsArrowV39 {scsStabDiagV39 s p q} {scsStabDiagV39 s p' q'} := by
  intro s a b a' b' b1 p q p' q' his hbasic hac hbc hsum hdg hdg' hk3 hle had hbd hdiag
  have hstab' := YRTAFYH_concl s p' q' his hbasic hk3 hdg' (hle p' q' hdg')
  have hstab := YRTAFYH_concl s p q his hbasic hk3 hdg (hle p q hdg)
  have h8 : Periodic2 s.a s.k := his.2.2.2.2.2.2.2.1
  have h11s : Periodic2 (scsStabDiagV39 s p q).b (scsStabDiagV39 s p q).k :=
    hstab.1.2.2.2.2.2.2.2.2.2.2.1
  have hun1 : unadornedV39 (scsStabDiagV39 s p q) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun t ht => by rw [Set.mem_singleton_iff.mp ht]; exact hstab'.1, ?_⟩
  by_cases hMM : MMsV39 (scsStabDiagV39 s p q) = ∅
  · exact Or.inl fun t ht => by rw [Set.mem_singleton_iff.mp ht]; exact hMM
  · obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hMM
    obtain ⟨i₀, hi₀⟩ := la1p1_equ s a b a' b' b1 p q p' q' his hac hbc hsum hk3 had hbd hdiag
    rw [unadorned_MMs_concl _ hun1] at hv
    have hv' := la1p1_BBprime2_fwd (s := scsStabDiagV39 s p q) (i := i₀) (show 0 < s.k by omega)
      hk3 h8 h11s rfl hv
    rw [← unadorned_MMs_concl _ (la1p1_unad_propEqu i₀ hun1)] at hv'
    exact Or.inr ⟨_, hi₀ ▸ Set.mem_singleton _, Set.ne_empty_iff_nonempty.mpr ⟨_, hv'⟩⟩

private theorem la1p1_MMs_transport {s₁ s₂ : ScsV39} {v : ℕ → V3}
    (hu1 : unadornedV39 s₁) (hu2 : unadornedV39 s₂) (hv : v ∈ MMsV39 s₁)
    (hBBv : BBsV39 s₂ v) (hBBw : ∀ w, BBsV39 s₂ w → BBsV39 s₁ w)
    (htau : ∀ w, taustarV39 s₂ w = taustarV39 s₁ w)
    (hidxEq : ∀ w, BBindexV39 s₂ w = BBindexV39 s₁ w) : v ∈ MMsV39 s₂ := by
  rw [unadorned_MMs_concl s₁ hu1] at hv
  rw [unadorned_MMs_concl s₂ hu2]
  obtain ⟨⟨-, hmin, hneg⟩, hidx⟩ := hv
  have hvB : v ∈ BBprimeV39 s₂ :=
    ⟨hBBv, fun w hw => by rw [htau v, htau w]; exact hmin w (hBBw w hw), by rw [htau v]; exact hneg⟩
  obtain ⟨z, hz, hzval⟩ := la1bbindexMin_attained s₂ v hvB
  have hteq : taustarV39 s₁ z = taustarV39 s₁ v :=
    le_antisymm (by rw [← htau z, ← htau v]; exact hz.2.1 v hBBv) (hmin z (hBBw z hz.1))
  have hzP : z ∈ BBprimeV39 s₁ := ⟨hBBw z hz.1, fun w hw => hteq ▸ hmin w hw, hteq ▸ hneg⟩
  refine ⟨hvB, le_antisymm ?_ (la1bbindexMin_le s₂ hvB)⟩
  have h1 := la1bbindexMin_le s₁ hzP
  rwa [← hidx, ← hidxEq v, ← hidxEq z, hzval] at h1

/-- HOL `PEDSLGV1_concl` (appendix.hl:1379). -/
theorem PEDSLGV1_concl : ∀ (v : ℕ → V3) (i j : ℕ), v ∈ MMsV39 scs6I1 →
    scsDiag 6 i j → dist (v i) (v j) ≤ cstab →
    v ∈ MMsV39 (scsStabDiagV39 scs6I1 i j) := by
  intro v i j hv hdg hcl
  have hBB := (unadorned_MMs_concl scs6I1 ⟨rfl, rfl, rfl, rfl, rfl⟩ ▸ hv).1.1
  have hper : Periodic v 6 := hBB.2.1
  have hup : ∀ x y, (scsStabDiagV39 scs6I1 i j).b x y ≤ scs6I1.b x y := fun x y => by
    change (if psort 6 (i, j) = psort 6 (x, y) then cstab else csAdj 6 (2 * h0) 6 x y) ≤
      csAdj 6 (2 * h0) 6 x y
    split_ifs with hcls
    · obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := la1psort_cases hcls
      · rw [la1csAdj_diag6 (Or.inl ⟨h1.symm, h2.symm⟩) hdg]; norm_num [cstab]
      · rw [la1csAdj_diag6 (Or.inr ⟨h2.symm, h1.symm⟩) hdg]; norm_num [cstab]
    · exact le_refl _
  refine la1p1_MMs_transport ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ hv
    ⟨hBB.1, hper, fun x y => ⟨(hBB.2.2.1 x y).1, ?_⟩, hBB.2.2.2⟩
    (fun w hw => ⟨hw.1, hw.2.1, fun x y => ⟨(hw.2.2.1 x y).1, (hw.2.2.1 x y).2.trans (hup x y)⟩,
      hw.2.2.2⟩)
    (fun w => by simp only [taustarV39]; rw [dsv_J_empty _ _ rfl, dsv_J_empty _ _ rfl]; rfl)
    (fun _ => rfl)
  change dist (v x) (v y) ≤ if psort 6 (i, j) = psort 6 (x, y) then cstab else scs6I1.b x y
  split_ifs with hcls
  · obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := la1psort_cases hcls
    · rw [la1periodic_mod hper x, la1periodic_mod hper y, ← h1, ← h2,
        ← la1periodic_mod hper i, ← la1periodic_mod hper j]; exact hcl
    · rw [la1periodic_mod hper x, la1periodic_mod hper y, ← h2, ← h1,
        ← la1periodic_mod hper j, ← la1periodic_mod hper i, dist_comm]; exact hcl
  · exact (hBB.2.2.1 x y).2

/-- HOL `PEDSLGV2_concl` (appendix.hl:1385). -/
theorem PEDSLGV2_concl : ∀ v : ℕ → V3, v ∈ MMsV39 scs6I1 →
    (∀ i j, scsDiag 6 i j → cstab ≤ dist (v i) (v j)) → v ∈ MMsV39 scs6M1 := by
  intro v hv hd
  have hBB := (unadorned_MMs_concl scs6I1 ⟨rfl, rfl, rfl, rfl, rfl⟩ ▸ hv).1.1
  refine la1p1_MMs_transport ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ hv
    ⟨hBB.1, hBB.2.1, fun x y => ⟨?_, (hBB.2.2.1 x y).2⟩, hBB.2.2.2⟩
    (fun w hw => ⟨hw.1, hw.2.1, fun x y => ⟨?_, (hw.2.2.1 x y).2⟩, hw.2.2.2⟩)
    (fun w => by simp only [taustarV39]; rw [dsv_J_empty _ _ rfl, dsv_J_empty _ _ rfl]; rfl)
    (fun w => by
      have hval : ∀ i, csAdj 6 2 cstab i (i + 1) = csAdj 6 2 (2 * h0) i (i + 1) := fun i => by
        simp only [csAdj, ite_eq_right (by omega : ¬i % 6 = (i + 1) % 6), true_or, ↓reduceIte]
      simp only [BBindexV39, scs6M1, scs6I1, mkUnadornedV39, hval])
  · have hb := (hBB.2.2.1 x y).1
    simp only [scs6M1, scs6I1, mkUnadornedV39, csAdj] at hb ⊢
    split_ifs at hb ⊢ with hd0 ha
    · exact hb
    · exact hb
    · exact hd x y ⟨hd0, fun hc => ha (Or.inl hc.symm), fun hc => ha (Or.inr hc.symm)⟩
  · have h1 := (hw.2.2.1 x y).1
    simp only [scs6M1, scs6I1, mkUnadornedV39, csAdj] at h1 ⊢
    split_ifs at h1 ⊢
    · exact h1
    · exact h1
    · exact le_trans (by norm_num [h0, cstab]) h1

end Kepler.Text
