-- Consolidated from: LpGeoPoint, LpRealConstBounds, LpRealEmitBridge
module

public import Kepler.LP.Farkas.TermBound
public import Kepler.LP.GeoCore.LpCond
public import Kepler.LP.TreeCoverBridge

@[expose] public section

/-! ### Section: `LpGeoPoint` -/
section
namespace Kepler.Text.LP.GeoCore.Point

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listOfDarts GoodList)
open Kepler.Graphs
open Kepler.Text.LP.G5
open Classical

/-! ## §1 The fan-side quantity definitions (`lp_ineqs_defs.hl` mirrors) -/

/-- HOL `const1`（sphere.hl:197 `sol_y 2 2 2 2 2 2 / pi`）的 LP 形：
`sol0 / pi`（`PackingAuto2.sol0`）。 -/
noncomputable def lpConst1 : ℝ := sol0 / Real.pi

/-- HOL `yn_fan`（lp_ineqs_defs.hl:14）：节点范数。 -/
noncomputable def lpynFan (v : V3) : ℝ := ‖v‖

/-- HOL `ln_fan`（lp_ineqs_defs.hl:15）：`lmfun (yn_fan v / 2)`。 -/
noncomputable def lplnFan (v : V3) : ℝ := lmfun (lpynFan v / 2)

/-- HOL `rho_fan`（lp_ineqs_defs.hl:13）：abs 包裹（非负定义性）。 -/
noncomputable def lprhoFan (v : V3) : ℝ :=
  |1 + lpConst1 * (1 - lplnFan v)|

/-- HOL `ye_fan`（lp_ineqs_defs.hl:16）：dart 二元组距离。 -/
noncomputable def lpyeFan (d : V3 × V3) : ℝ := dist d.1 d.2

/-- HOL `rhazim_fan`（lp_ineqs_defs.hl:25）：abs 系数 × azim_dart。
ERRATA（CK1d，2026-12-08）：初版误写 `lmfun ‖d.1‖`；HOL `h_dart x =
norm (FST x) / 2`（tame_defs.hl:272），已改 `lmfun (‖d.1‖ / 2)`。 -/
noncomputable def lprhazimFan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  |1 + lpConst1 * (1 - lmfun (‖d.1‖ / 2))| * azimDart V E d

/-- HOL `azim2_fan`（lp_ineqs_defs.hl:8）。 -/
noncomputable def lpazim2Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  azimDart V E (fFanPairExt 0 V E d)

/-- HOL `azim3_fan`（lp_ineqs_defs.hl:9）。 -/
noncomputable def lpazim3Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  azimDart V E (Function.invFun (fFanPairExt 0 V E) d)

/-- HOL `rhazim2_fan`（lp_ineqs_defs.hl:26）。 -/
noncomputable def lprhazim2Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  lprhazimFan V E (fFanPairExt 0 V E d)

/-- HOL `rhazim3_fan`（lp_ineqs_defs.hl:27）。 -/
noncomputable def lprhazim3Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  lprhazimFan V E (Function.invFun (fFanPairExt 0 V E) d)

/-- HOL `sol_fan`（lp_ineqs_defs.hl:30）：`abs (sum f (azim − pi) + 2 pi)`。
面有限性折算同 `scriptL`（无限支撑取 0）。 -/
noncomputable def lpsolFan (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  if hf : f.Finite then
    |(∑ d ∈ hf.toFinset, azimDart V E d) - (f.ncard : ℝ) * Real.pi + 2 * Real.pi|
  else 0

/-- HOL `tau_fan`（lp_ineqs_defs.hl:31）：`abs (tauVEF (V,E,f))`；
Lean 载体用 `tauVEF_p2`（TameLp 的 localization 形）。 -/
noncomputable def lptauFan (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  |tauVEF_p2 V E f|

/-! ## §2 The list-side composition — the X point -/

/-- Graph face `i` 的代表 dart（face 循环表首项；空面缺省 (0,0)）。 -/
def repDart (gdata : GraphData) (i : Nat) : Nat × Nat :=
  (GraphData.listPairs (gdata.faces.getD i [])).getD 0 (0, 0)

/-- 图面 `i` 在 fan 超映射侧的像面：代表 dart 经 `g` 运输后的 face 轨道
（HOL `tau_list`/`sol_list` 的 `IMAGE g` 组合的 Lean 形）。 -/
noncomputable def lpFanFace (V : Set V3) (E : Set (Set V3))
    (hfan : FAN 0 V E) (g : ℕ × ℕ → V3 × V3) (gdata : GraphData) (i : Nat) :
    Set (V3 × V3) :=
  (hypermapOfFanTl V E hfan).face (g (repDart gdata i))

/-- HOL `tau_list (g,fan) = tau_fan fan ∘ IMAGE g` 的逐下标形。 -/
noncomputable def lptauList (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (g : ℕ × ℕ → V3 × V3) (gdata : GraphData) (i : Nat) : ℝ :=
  lptauFan V E (lpFanFace V E hfan g gdata i)

/-- HOL `sol_list (g,fan) = sol_fan fan ∘ IMAGE g` 的逐下标形。 -/
noncomputable def lpsolList (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (g : ℕ × ℕ → V3 × V3) (gdata : GraphData) (i : Nat) : ℝ :=
  lpsolFan V E (lpFanFace V E hfan g gdata i)

/-- **几何见证点**（HOL `X_list (g,fan) = X_fan ∘ g` / `X_list h = X_fan ∘ h`
的 X 点形态）：dart 下标量在 `g d`、节点下标量在 `h x`、面下标量在
`lpFanFace i`。CK2/CK3 的全族供给消费同一点。 -/
noncomputable def lpGeoPoint (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (g : ℕ × ℕ → V3 × V3) (h : ℕ → V3) (gdata : GraphData) : LpPointX := fun v =>
  match v with
  | .inl (.azim d) => azimDart V E (g d)
  | .inl (.rhazim d) => lprhazimFan V E (g d)
  | .inl (.rho x) => lprhoFan (h x)
  | .inl (.tau i) => lptauList V E hfan g gdata i
  | .inl (.ln x) => lplnFan (h x)
  | .inl (.yn x) => lpynFan (h x)
  | .inl (.ye d) => lpyeFan (g d)
  | .inl (.sol i) => lpsolList V E hfan g gdata i
  | .inl (.y1 d) => y1Fan (g d)
  | .inl (.y2 d) => y2Fan (g d)
  | .inl (.y3 d) => y3Fan V E (g d)
  | .inl (.y4 d) => y4Fan V E (g d)
  | .inl (.y5 d) => y5Fan V E (g d)
  | .inl (.y6 d) => y6Fan (g d)
  | .azim2 d => lpazim2Fan V E (g d)
  | .azim3 d => lpazim3Fan V E (g d)
  | .rhazim2 d => lprhazim2Fan V E (g d)
  | .rhazim3 d => lprhazim3Fan V E (g d)
  | .y8 d => y8Fan V E (g d)
  | .y9 d => y9Fan V E (g d)

/-! ## §3 Nonnegativity (definitional) -/

/-- `azimDart` 非负（常值支 `2π`，`azimFan` 支由 `azim_nonneg`）。 -/
theorem azimDart_nonneg (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    0 ≤ azimDart V E d := by
  show 0 ≤ (if d.1 = d.2 then (2 : ℝ) * Real.pi
    else (if (setOfEdge d.1 V E).ncard > 1 then azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2)
      else (2 : ℝ) * Real.pi))
  split
  · positivity
  · split
    · exact azim_nonneg _ _ _ _
    · positivity

/-- `lmfun` 非负（`h0 = 1.26 > 1`）。 -/
theorem lmfun_nonneg (t : ℝ) : 0 ≤ lmfun t := by
  unfold lmfun
  split
  · rename_i hle
    have hh0 : (0:ℝ) < h0 - 1 := by
      have : h0 = 1.26 := rfl
      norm_num [this]
    exact div_nonneg (by linarith) (le_of_lt hh0)
  · exact le_refl 0

/-- **CK1c 非负性**：见证点处处非负（§1 全部量定义性非负）。 -/
theorem nonnegX_lpGeoPoint (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (g : ℕ × ℕ → V3 × V3) (h : ℕ → V3) (gdata : GraphData) :
    NonnegX (lpGeoPoint V E hfan g h gdata) := by
  intro v
  match v with
  | .inl (.azim d) =>
      show 0 ≤ azimDart V E (g d)
      exact azimDart_nonneg V E (g d)
  | .inl (.rhazim d) =>
      show 0 ≤ |1 + lpConst1 * (1 - lmfun (‖(g d).1‖ / 2))| * azimDart V E (g d)
      exact mul_nonneg (abs_nonneg _) (azimDart_nonneg V E (g d))
  | .inl (.rho x) =>
      show 0 ≤ |1 + lpConst1 * (1 - lmfun (‖h x‖ / 2))|
      exact abs_nonneg _
  | .inl (.tau i) =>
      show 0 ≤ |tauVEF_p2 V E (lpFanFace V E hfan g gdata i)|
      exact abs_nonneg _
  | .inl (.ln x) =>
      show 0 ≤ lmfun (‖h x‖ / 2)
      exact lmfun_nonneg _
  | .inl (.yn x) =>
      show 0 ≤ ‖h x‖
      exact norm_nonneg _
  | .inl (.ye d) =>
      show 0 ≤ dist (g d).1 (g d).2
      exact dist_nonneg
  | .inl (.sol i) =>
      show 0 ≤ lpsolFan V E (lpFanFace V E hfan g gdata i)
      unfold lpsolFan
      split
      · exact abs_nonneg _
      · exact le_refl 0
  | .inl (.y1 d) =>
      show 0 ≤ ‖(g d).1‖
      exact norm_nonneg _
  | .inl (.y2 d) =>
      show 0 ≤ ‖(g d).2‖
      exact norm_nonneg _
  | .inl (.y3 d) =>
      show 0 ≤ ‖(Function.invFun (fFanPairExt 0 V E) (g d)).1‖
      exact norm_nonneg _
  | .inl (.y4 d) =>
      show 0 ≤ dist (fFanPairExt 0 V E (g d)).1 (fFanPairExt 0 V E (g d)).2
      exact dist_nonneg
  | .inl (.y5 d) =>
      show 0 ≤ dist (Function.invFun (fFanPairExt 0 V E) (g d)).1
        (Function.invFun (fFanPairExt 0 V E) (g d)).2
      exact dist_nonneg
  | .inl (.y6 d) =>
      show 0 ≤ dist (g d).1 (g d).2
      exact dist_nonneg
  | .azim2 d =>
      show 0 ≤ azimDart V E (fFanPairExt 0 V E (g d))
      exact azimDart_nonneg V E _
  | .azim3 d =>
      show 0 ≤ azimDart V E (Function.invFun (fFanPairExt 0 V E) (g d))
      exact azimDart_nonneg V E _
  | .rhazim2 d =>
      show 0 ≤ |1 + lpConst1 * (1 - lmfun (‖(fFanPairExt 0 V E (g d)).1‖ / 2))|
        * azimDart V E (fFanPairExt 0 V E (g d))
      exact mul_nonneg (abs_nonneg _) (azimDart_nonneg V E _)
  | .rhazim3 d =>
      show 0 ≤ |1 + lpConst1 * (1 - lmfun (‖(Function.invFun (fFanPairExt 0 V E) (g d)).1‖ / 2))|
        * azimDart V E (Function.invFun (fFanPairExt 0 V E) (g d))
      exact mul_nonneg (abs_nonneg _) (azimDart_nonneg V E _)
  | .y8 d =>
      show 0 ≤ y5Fan V E (Function.invFun (fFanPairExt 0 V E) (g d))
      exact dist_nonneg
  | .y9 d =>
      show 0 ≤ dist (fFanPairExt 0 V E (g d)).1 (fFanPairExt 0 V E (g d)).2
      exact dist_nonneg

/-! ## §4 Sum-transfer kit for the main row -/

/-- `lsumR` 在无重复列表上的 Finset 和形。 -/
theorem lsumR_map_toFinset {α : Type} [DecidableEq α] (l : List α) (F : α → ℝ)
    (hl : l.Nodup) : lsumR (l.map F) = ∑ x ∈ l.toFinset, F x := by
  induction l with
  | nil => simp [lsumR]
  | cons a t ih =>
    obtain ⟨hat, hnod⟩ := List.pairwise_cons.mp hl
    have hat2 : a ∉ t.toFinset := fun hmem =>
      hat _ (List.mem_toFinset.mp hmem) rfl
    simp only [lsumR, List.map_cons, List.toFinset_cons, Finset.sum_insert hat2,
      ih (by exact hnod)]

/-- keep-last 去重的成员引理：`x ∈ elements.go l ↔ x ∈ l`。 -/
theorem mem_elements_go {x : Nat} : ∀ l : List Nat,
    x ∈ GraphData.elements.go l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [GraphData.elements.go]
  | cons a t ih =>
    simp only [GraphData.elements.go]
    split
    · rename_i ha
      constructor
      · intro hmem; exact List.mem_cons_of_mem a (ih.mp hmem)
      · intro h
        rcases List.mem_cons.mp h with rfl | hx
        · exact ih.mpr ha
        · exact ih.mpr hx
    · rename_i ha
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.mp hx)
      · intro h
        rcases List.mem_cons.mp h with rfl | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.mpr hx)

/-- `elements` 的成员引理：`x ∈ g.elements ↔ x ∈ g.faces.flatten`。 -/
theorem mem_elements {gdata : GraphData} {x : Nat} :
    x ∈ gdata.elements ↔ x ∈ gdata.faces.flatten := by
  show x ∈ GraphData.elements.go gdata.faces.flatten ↔ _
  exact mem_elements_go _

/-- keep-last 去重无重复。 -/
theorem go_nodup : ∀ l : List Nat, (GraphData.elements.go l).Nodup := by
  intro l
  induction l with
  | nil => simp [GraphData.elements.go]
  | cons a t ih =>
    simp only [GraphData.elements.go]
    split
    · exact ih
    · rename_i ha
      refine List.nodup_cons.mpr ⟨fun hmem => ha ((mem_elements_go (l := t)).mp hmem), ih⟩

/-- `elements` 无重复。 -/
theorem nodup_elements (gdata : GraphData) : gdata.elements.Nodup :=
  go_nodup gdata.faces.flatten

/-- 列表 ↔ 集合成员互译下的 `BijOn` 搬运。 -/
theorem bijOn_toFinset_transport {α β : Type} [DecidableEq α] {F : α → β}
    {l : List α} {s₁ : Set α} {s₂ : Set β}
    (hl : ∀ x, x ∈ l ↔ x ∈ s₁) (h : Set.BijOn F s₁ s₂) :
    Set.BijOn F (↑l.toFinset : Set α) s₂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact h.mapsTo ((hl _).mp (List.mem_toFinset.mp hx))
  · intro a ha b hb hEq
    exact h.injOn ((hl _).mp (List.mem_toFinset.mp ha))
      ((hl _).mp (List.mem_toFinset.mp hb)) hEq
  · intro y hy
    obtain ⟨x, hx, hfx⟩ := h.surjOn hy
    exact ⟨x, List.mem_toFinset.mpr ((hl _).mpr hx), hfx⟩

/-- `lsumR` 经双射的集合和搬运（无重复列表 → 有限集合像）。 -/
theorem lsumR_bijOn {α β : Type} [DecidableEq α] [DecidableEq β]
    (F : β → ℝ) (f : α → β) (l : List α) (hl : l.Nodup) (s : Set β)
    (hbij : Set.BijOn f (↑l.toFinset : Set α) s) (hfin : s.Finite) :
    ∑ x ∈ l.toFinset, F (f x) = ∑ v ∈ hfin.toFinset, F v := by
  let _ := hl
  have hinj : Set.InjOn f (↑l.toFinset : Set α) := fun a ha b hb heq =>
    hbij.injOn ha hb heq
  have himgset : Set.image f (↑l.toFinset : Set α) = s := by
    ext v
    constructor
    · rintro ⟨x, hx, hfx⟩
      exact hfx ▸ hbij.mapsTo hx
    · intro hv
      obtain ⟨x, hx, hfx⟩ := hbij.surjOn hv
      exact ⟨x, hx, hfx⟩
  have hfeq : l.toFinset.image f = hfin.toFinset := by
    ext v
    rw [Finset.mem_image, hfin.mem_toFinset, ← himgset, Set.mem_image]
    exact Iff.rfl
  rw [← Finset.sum_image (s := l.toFinset) (g := f) (f := F) hinj, hfeq]

/-! ## §5 MainSat — the lnsum row (`lnsum_ineq`, `lp_ineqs_proofs.vhl:376`) -/

/-- `lsumR_bijOn` 的使用形：元素表（无重复）经 `h` 的集合双射到 `V`。 -/
theorem sum_elements_bijOn {V : Set V3} (h : ℕ → V3) {L : fgraph ℕ}
    (hbij : Set.BijOn h (Kepler.Text.TameLp.elementsOfList L) V)
    (hVfin : V.Finite) :
    ∑ x ∈ (GraphData.elements ⟨L⟩).toFinset, lmfun (‖h x‖ / 2)
      = ∑ v ∈ hVfin.toFinset, lmfun (‖v‖ / 2) := by
  -- 成员集互译：elements ⟨L⟩ ↔ flatten(⟨L⟩.faces) = flatten L ↔ listOfElements L
  have hl : ∀ x : Nat,
      x ∈ GraphData.elements ⟨L⟩ ↔ x ∈ Kepler.Text.TameLp.elementsOfList L := by
    intro x
    show x ∈ GraphData.elements ⟨L⟩ ↔ x ∈ L.flatten.eraseDups
    -- elements ↔ flatten(⟨L⟩.faces) = flatten L（⟨L⟩.faces 定义性 = L）
    have h1 : x ∈ GraphData.elements ⟨L⟩ ↔ x ∈ ((⟨L⟩ : GraphData).faces.flatten) :=
      mem_elements
    rw [h1]
    have hfaces : ((⟨L⟩ : GraphData).faces.flatten) = L.flatten := rfl
    rw [hfaces]
    exact (List.mem_eraseDups (a := x) (l := L.flatten)).symm
  have hbij2 : Set.BijOn h
      (↑(GraphData.elements ⟨L⟩).toFinset : Set ℕ) V :=
    bijOn_toFinset_transport (F := h) hl hbij
  exact lsumR_bijOn (F := fun v => lmfun (‖v‖ / 2)) (f := h)
    (GraphData.elements ⟨L⟩) (nodup_elements ⟨L⟩) V hbij2 hVfin

/-- **CK1c 主件**：见证点的主行和恒等于 `scriptL V`
（HOL `lnsum_ineq` 证明里的 `list_sum (list_of_elements L) (ln_list h) =
scriptL V` 步：`ln_list h = ln_fan ∘ h`、`BIJ_SUM bij_h`、`ln_fan` =
`lmfun ∘ (norm / 2)`）。 -/
theorem lnSumX_geo_eq_scriptL {V : Set V3} {E : Set (Set V3)} {hfan : FAN 0 V E}
    {L : fgraph ℕ} (g : ℕ × ℕ → V3 × V3) (h : ℕ → V3)
    (hbij : Set.BijOn h (Kepler.Text.TameLp.elementsOfList L) V)
    (hVfin : V.Finite) :
    LnSumX ⟨L⟩ (lpGeoPoint V E hfan g h ⟨L⟩) = scriptL V := by
  have hsum : LnSumX ⟨L⟩ (lpGeoPoint V E hfan g h ⟨L⟩)
      = ∑ x ∈ (GraphData.elements ⟨L⟩).toFinset, lmfun (‖h x‖ / 2) := by
    rw [LnSumX, lsumR_map_toFinset _ _ (nodup_elements ⟨L⟩)]
    refine Finset.sum_congr rfl fun x _ => ?_
    show lpGeoPoint V E hfan g h ⟨L⟩ (.inl (.ln x)) = lmfun (‖h x‖ / 2)
    rfl
  rw [hsum, sum_elements_bijOn h hbij hVfin]
  unfold scriptL
  rw [dite_eq_left hVfin]

/-- **MainSat 供给**（`lnsum_ineq` 的完整移植）：`Contravening` 的
`scriptL V > 12` 合取项经主件搬运 ⟹ 见证点满足主行。 -/
theorem mainSatX_of_contravening {V : Set V3} {hfan : FAN 0 V (Kepler.Assembly.ESTD V)}
    {L : fgraph ℕ} (g : ℕ × ℕ → V3 × V3) (h : ℕ → V3)
    (hbij : Set.BijOn h (Kepler.Text.TameLp.elementsOfList L) V)
    (hVfin : V.Finite) (hc : Kepler.Assembly.Contravening V) :
    MainSatX ⟨L⟩ (lpGeoPoint V (Kepler.Assembly.ESTD V) hfan g h ⟨L⟩) := by
  have hsum := lnSumX_geo_eq_scriptL (V := V) (E := Kepler.Assembly.ESTD V)
    (hfan := hfan) (L := L) g h hbij hVfin
  rw [MainSatX, hsum]
  have h12 : (12 : ℝ) < Kepler.Assembly.scriptL V := hc.2.2.1
  exact le_of_lt h12

/-! ## §6 Axiom probes -/


end Kepler.Text.LP.GeoCore.Point
end

/-! ### Section: `LpRealConstBounds` -/
section
namespace Kepler.Text.LP.GeoCore.RealConst

open Kepler.Text Kepler.Text.LP.G5 Kepler.Text.LP.GeoCore.Point

/-! ## §1 Inductive alternating Taylor brackets for `sin` and `cos` on `[0, ∞)` -/

/-- Partial sum of the cosine Taylor series up to term `n` (degree `2n`). -/
noncomputable def cosPartial : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, t => cosPartial n t + (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)

/-- Partial sum of the sine Taylor series up to term `n` (degree `2n + 1`). -/
noncomputable def sinPartial : ℕ → ℝ → ℝ
  | 0, t => t
  | n + 1, t => sinPartial n t + (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ)

private theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hge : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) :
    f 0 ≤ f t := by
  have hC : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hD : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hC.continuousOn hD.differentiableOn
      (fun x hx => by
        rw [(hd x).deriv]
        exact hge x (le_of_lt (by simpa [interior_Ici, Set.mem_Ioi] using hx)))
  exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

private theorem le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hle : ∀ x : ℝ, 0 ≤ x → f' x ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ f 0 := by
  have hC : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hD : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have ha : AntitoneOn f (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hC.continuousOn hD.differentiableOn
      (fun x hx => by
        rw [(hd x).deriv]
        exact hle x (le_of_lt (by simpa [interior_Ici, Set.mem_Ioi] using hx)))
  exact ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

private theorem hasDerivAt_sinPartial (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => sinPartial n t) (cosPartial n x) x := by
  induction n with
  | zero =>
    exact hasDerivAt_id' x
  | succ n ih =>
    have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * (n + 1) + 1))
        (((2 * (n + 1) + 1 : ℕ) : ℝ) * x ^ (2 * (n + 1))) x :=
      hasDerivAt_pow (2 * (n + 1) + 1) x
    have hterm : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ))
        ((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) x := by
      have h1 := (hpow.const_mul ((-1 : ℝ) ^ (n + 1))).div_const (((2 * (n + 1) + 1).factorial : ℝ))
      have hfac : ((2 * (n + 1) + 1).factorial : ℝ)
          = ((2 * (n + 1) + 1 : ℕ) : ℝ) * ((2 * (n + 1)).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hnz : (((2 * (n + 1) + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have heq : (-1 : ℝ) ^ (n + 1) * (↑(2 * (n + 1) + 1) * x ^ (2 * (n + 1))) /
            ↑(2 * (n + 1) + 1).factorial
          = (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) / ↑(2 * (n + 1)).factorial := by
        rw [hfac]; field_simp [hnz]
      rw [heq] at h1
      exact h1
    exact ih.add hterm

private theorem hasDerivAt_cosPartial_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => cosPartial (n + 1) t) (-sinPartial n x) x := by
  induction n with
  | zero =>
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + (-1 : ℝ) ^ 1 * t ^ 2 / ((2 : ℕ).factorial : ℝ))
        (0 + (-1 : ℝ) ^ 1 * (2 * x ^ 1) / ((2 : ℕ).factorial : ℝ)) x :=
      (hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_pow 2 x).const_mul _).div_const _)
    have h2 : (0 + (-1 : ℝ) ^ 1 * (2 * x ^ 1) / ((2 : ℕ).factorial : ℝ)) = -x := by
      rw [show (2 : ℕ).factorial = 2 by rfl]; push_cast; ring
    rw [h2] at h1
    exact h1
  | succ n ih =>
    have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * (n + 2)))
        (((2 * (n + 2) : ℕ) : ℝ) * x ^ (2 * (n + 1) + 1)) x := by
      have := hasDerivAt_pow (2 * (n + 2)) x
      simpa [show 2 * (n + 2) - 1 = 2 * (n + 1) + 1 by omega] using this
    have hterm : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ (n + 2) * t ^ (2 * (n + 2)) / ((2 * (n + 2)).factorial : ℝ))
        (-((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ))) x := by
      have h1 := (hpow.const_mul ((-1 : ℝ) ^ (n + 2))).div_const (((2 * (n + 2)).factorial : ℝ))
      have hfac : ((2 * (n + 2)).factorial : ℝ)
          = ((2 * (n + 2) : ℕ) : ℝ) * ((2 * (n + 1) + 1).factorial : ℝ) := by
        have : 2 * (n + 2) = (2 * (n + 1) + 1) + 1 := by omega
        rw [this, Nat.factorial_succ]; push_cast; ring
      have hnz : (((2 * (n + 2) : ℕ) : ℝ)) ≠ 0 := by positivity
      have heq : (-1 : ℝ) ^ (n + 2) * (↑(2 * (n + 2)) * x ^ (2 * (n + 1) + 1)) /
            ↑(2 * (n + 2)).factorial
          = -((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ↑(2 * (n + 1) + 1).factorial) := by
        rw [hfac, pow_succ]; field_simp [hnz]
      rw [heq] at h1
      exact h1
    have hsum := ih.add hterm
    have heq2 : -sinPartial n x +
        -((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ↑(2 * (n + 1) + 1).factorial)
        = -sinPartial (n + 1) x := by
      rw [sinPartial]; ring
    rw [heq2] at hsum
    exact hsum

private theorem cosPartial_zero (n : ℕ) : cosPartial n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold cosPartial
    rw [ih, zero_pow (by omega : 2 * (n + 1) ≠ 0)]
    ring

private theorem sinPartial_zero (n : ℕ) : sinPartial n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sinPartial
    rw [ih, zero_pow (by omega : 2 * (n + 1) + 1 ≠ 0)]
    ring

/-- Alternating Taylor bounds for `sin` and `cos` for all `k : ℕ` and `t ≥ 0`:
even index `2k` gives upper bounds, odd index `2k + 1` gives lower bounds. -/
theorem trig_taylor_bounds (k : ℕ) :
    ∀ t : ℝ, 0 ≤ t →
      Real.cos t ≤ cosPartial (2 * k) t ∧
      Real.sin t ≤ sinPartial (2 * k) t ∧
      cosPartial (2 * k + 1) t ≤ Real.cos t ∧
      sinPartial (2 * k + 1) t ≤ Real.sin t := by
  induction k with
  | zero =>
    have hc1 : ∀ t : ℝ, 0 ≤ t → cosPartial 1 t ≤ Real.cos t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonneg (f := fun s => Real.cos s - cosPartial 1 s)
        (fun x => (Real.hasDerivAt_cos x).sub (hasDerivAt_cosPartial_succ 0 x))
        (fun x hx => by have := Real.sin_le hx; simp only [sinPartial]; linarith) ht
      simp only [Real.cos_zero, cosPartial_zero, sub_self] at h0
      linarith
    have hs1 : ∀ t : ℝ, 0 ≤ t → sinPartial 1 t ≤ Real.sin t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonneg (f := fun s => Real.sin s - sinPartial 1 s)
        (fun x => (Real.hasDerivAt_sin x).sub (hasDerivAt_sinPartial 1 x))
        (fun x hx => by linarith [hc1 x hx]) ht
      simp only [Real.sin_zero, sinPartial_zero, sub_self] at h0
      linarith
    intro t ht
    exact ⟨by simpa [cosPartial] using Real.cos_le_one t,
           by simpa [sinPartial] using Real.sin_le ht,
           hc1 t ht, hs1 t ht⟩
  | succ k ih =>
    have hc_even : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ cosPartial (2 * (k + 1)) t := fun t ht => by
      have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hidx]
      have h0 := le_of_hasDerivAt_nonpos (f := fun s => Real.cos s - cosPartial ((2 * k + 1) + 1) s)
        (fun x => (Real.hasDerivAt_cos x).sub (hasDerivAt_cosPartial_succ (2 * k + 1) x))
        (fun x hx => by linarith [(ih x hx).2.2.2]) ht
      simp only [Real.cos_zero, cosPartial_zero, sub_self] at h0
      linarith
    have hs_even : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ sinPartial (2 * (k + 1)) t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonpos (f := fun s => Real.sin s - sinPartial (2 * (k + 1)) s)
        (fun x => (Real.hasDerivAt_sin x).sub (hasDerivAt_sinPartial (2 * (k + 1)) x))
        (fun x hx => by linarith [hc_even x hx]) ht
      simp only [Real.sin_zero, sinPartial_zero, sub_self] at h0
      linarith
    have hc_odd : ∀ t : ℝ, 0 ≤ t → cosPartial (2 * (k + 1) + 1) t ≤ Real.cos t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonneg (f := fun s => Real.cos s - cosPartial (2 * (k + 1) + 1) s)
        (fun x => (Real.hasDerivAt_cos x).sub (hasDerivAt_cosPartial_succ (2 * (k + 1)) x))
        (fun x hx => by linarith [hs_even x hx]) ht
      simp only [Real.cos_zero, cosPartial_zero, sub_self] at h0
      linarith
    have hs_odd : ∀ t : ℝ, 0 ≤ t → sinPartial (2 * (k + 1) + 1) t ≤ Real.sin t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonneg (f := fun s => Real.sin s - sinPartial (2 * (k + 1) + 1) s)
        (fun x => (Real.hasDerivAt_sin x).sub (hasDerivAt_sinPartial (2 * (k + 1) + 1) x))
        (fun x hx => by linarith [hc_odd x hx]) ht
      simp only [Real.sin_zero, sinPartial_zero, sub_self] at h0
      linarith
    intro t ht
    exact ⟨hc_even t ht, hs_even t ht, hc_odd t ht, hs_odd t ht⟩

/-! ## §2 18-digit brackets for `π`, `arcsin(1/3)`, `sol0`, `sol0/π`, `rho218`, `√8` -/

/-- Exact rational endpoints (20-digit `π` from Mathlib, 18-digit derived). -/
def piLoQ : ℚ := 3.14159265358979323846
def piHiQ : ℚ := 3.14159265358979323847
def sol0LoQ : ℚ := 0.551285598432530805
def sol0HiQ : ℚ := 0.551285598432530811
def spiLoQ : ℚ := 0.175479656091821808
def spiHiQ : ℚ := 0.175479656091821813
def r218LoQ : ℚ := 1.060742957877938318
def r218HiQ : ℚ := 1.060742957877938320
def s8LoQ : ℚ := 2.828427124746190097
def s8HiQ : ℚ := 2.828427124746190098

/-- True real `rho(2.18) = 1 + (sol0 / π) * (9 / 26)`. -/
noncomputable def lpRho218 : ℝ := 1 + lpConst1 * (9 / 26 : ℝ)

theorem pi_bounds_d20 : (piLoQ : ℝ) < Real.pi ∧ Real.pi < (piHiQ : ℝ) := by
  have h1 : ((piLoQ : ℚ) : ℝ) = 3.14159265358979323846 := by unfold piLoQ; norm_num
  have h2 : ((piHiQ : ℚ) : ℝ) = 3.14159265358979323847 := by unfold piHiQ; norm_num
  rw [h1, h2]
  exact ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩

/-- 18-digit bracket for `arcsin(1/3)` via degree-17 upper / degree-15 lower
sine Taylor polynomials (`trig_taylor_bounds 4` / `trig_taylor_bounds 3`). -/
theorem arcsin_third_bounds_d18 :
    (0.339836909454121937 : ℝ) < Real.arcsin (1 / 3) ∧
      Real.arcsin (1 / 3) < (0.339836909454121938 : ℝ) := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  set a := Real.arcsin (1 / 3) with ha
  have hamem : a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have ht1 : (0.339836909454121937 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have ht2 : (0.339836909454121938 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have hsa : Real.sin a = 1 / 3 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hup := (trig_taylor_bounds 4 0.339836909454121937 (by norm_num)).2.1
  have hlo := (trig_taylor_bounds 3 0.339836909454121938 (by norm_num)).2.2.2
  have hnum_up : sinPartial (2 * 4) (0.339836909454121937 : ℝ) < 1 / 3 := by
    norm_num [sinPartial, Nat.factorial]
  have hnum_lo : (1 / 3 : ℝ) < sinPartial (2 * 3 + 1) (0.339836909454121938 : ℝ) := by
    norm_num [sinPartial, Nat.factorial]
  have hlt1 : Real.sin 0.339836909454121937 < Real.sin a := by rw [hsa]; linarith
  have hlt2 : Real.sin a < Real.sin 0.339836909454121938 := by rw [hsa]; linarith
  exact ⟨(Real.strictMonoOn_sin.lt_iff_lt ht1 hamem).mp hlt1,
    (Real.strictMonoOn_sin.lt_iff_lt hamem ht2).mp hlt2⟩

/-- 18-digit bracket for `sol0 = 3 * arccos(1/3) - π`. -/
theorem sol0_bounds_d18 : (sol0LoQ : ℝ) < sol0 ∧ sol0 < (sol0HiQ : ℝ) := by
  obtain ⟨ha1, ha2⟩ := arcsin_third_bounds_d18
  obtain ⟨hp1, hp2⟩ := pi_bounds_d20
  have heq : sol0 = Real.pi / 2 - 3 * Real.arcsin (1 / 3) := by
    unfold sol0
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    ring
  have h1 : ((piLoQ : ℚ) : ℝ) = 3.14159265358979323846 := by unfold piLoQ; norm_num
  have h2 : ((piHiQ : ℚ) : ℝ) = 3.14159265358979323847 := by unfold piHiQ; norm_num
  have h3 : ((sol0LoQ : ℚ) : ℝ) = 0.551285598432530805 := by unfold sol0LoQ; norm_num
  have h4 : ((sol0HiQ : ℚ) : ℝ) = 0.551285598432530811 := by unfold sol0HiQ; norm_num
  rw [heq, h3, h4]
  rw [h1] at hp1; rw [h2] at hp2
  constructor <;> linarith

/-- Closes U1 TODO `SOL0M-LT`: `(sol0M : ℝ) < sol0`. -/
theorem sol0M_lt_sol0 : ((sol0M : ℚ) : ℝ) < sol0 := by
  have h := sol0_bounds_d18.1
  have hcast : ((sol0M : ℚ) : ℝ) < ((sol0LoQ : ℚ) : ℝ) := by
    unfold sol0M sol0LoQ; norm_num
  linarith

/-- Clean proof that `0 < sol0` and `0 ≤ lpConst1`. -/
theorem sol0_pos_clean : (0 : ℝ) < sol0 := by
  have h := sol0_bounds_d18.1
  have h0 : (0 : ℝ) < ((sol0LoQ : ℚ) : ℝ) := by unfold sol0LoQ; norm_num
  linarith

theorem lpConst1_nonneg_clean : (0 : ℝ) ≤ lpConst1 :=
  div_nonneg (le_of_lt sol0_pos_clean) (le_of_lt Real.pi_pos)

/-- 18-digit bracket for `lpConst1 = sol0 / π`. -/
theorem lpConst1_bounds_d18 : (spiLoQ : ℝ) < lpConst1 ∧ lpConst1 < (spiHiQ : ℝ) := by
  obtain ⟨hs1, hs2⟩ := sol0_bounds_d18
  obtain ⟨hp1, hp2⟩ := pi_bounds_d20
  have hp_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  unfold lpConst1
  constructor
  · rw [lt_div_iff₀ hp_pos]
    have hmul : ((spiLoQ : ℚ) : ℝ) * Real.pi < ((spiLoQ : ℚ) : ℝ) * ((piHiQ : ℚ) : ℝ) :=
      mul_lt_mul_of_pos_left hp2 (by unfold spiLoQ; norm_num)
    have hrat : ((spiLoQ : ℚ) : ℝ) * ((piHiQ : ℚ) : ℝ) ≤ ((sol0LoQ : ℚ) : ℝ) := by
      unfold spiLoQ piHiQ sol0LoQ; norm_num
    linarith
  · rw [div_lt_iff₀ hp_pos]
    have hmul : ((spiHiQ : ℚ) : ℝ) * ((piLoQ : ℚ) : ℝ) < ((spiHiQ : ℚ) : ℝ) * Real.pi :=
      mul_lt_mul_of_pos_left hp1 (by unfold spiHiQ; norm_num)
    have hrat : ((sol0HiQ : ℚ) : ℝ) ≤ ((spiHiQ : ℚ) : ℝ) * ((piLoQ : ℚ) : ℝ) := by
      unfold sol0HiQ spiHiQ piLoQ; norm_num
    linarith

/-- 18-digit bracket for `lpRho218 = 1 + (sol0 / π) * (9 / 26)`. -/
theorem lpRho218_bounds_d18 : (r218LoQ : ℝ) < lpRho218 ∧ lpRho218 < (r218HiQ : ℝ) := by
  obtain ⟨h1, h2⟩ := lpConst1_bounds_d18
  unfold lpRho218
  have hlo : ((r218LoQ : ℚ) : ℝ) ≤ 1 + ((spiLoQ : ℚ) : ℝ) * (9 / 26 : ℝ) := by
    unfold r218LoQ spiLoQ; norm_num
  have hhi : 1 + ((spiHiQ : ℚ) : ℝ) * (9 / 26 : ℝ) ≤ ((r218HiQ : ℚ) : ℝ) := by
    unfold r218HiQ spiHiQ; norm_num
  constructor <;> linarith

/-- 18-digit bracket for `√8`. -/
theorem sqrt8_bounds_d18 : (s8LoQ : ℝ) < Real.sqrt 8 ∧ Real.sqrt 8 < (s8HiQ : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by unfold s8LoQ; norm_num)]
    unfold s8LoQ; norm_num
  · rw [Real.sqrt_lt' (by unfold s8HiQ; norm_num)]
    unfold s8HiQ; norm_num

/-! ## §3 Monotone floor/ceil coincidence helpers -/

/-- If `a ≤ x ≤ b` with `a, b, q : ℚ` and `⌊a⌋ = ⌊q⌋ = ⌊b⌋`, then `⌊x⌋ = ⌊(q : ℝ)⌋`. -/
theorem floor_eq_rat_of_bounds {x : ℝ} {a b q : ℚ}
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hfa : Int.floor a = Int.floor q) (hfb : Int.floor b = Int.floor q) :
    Int.floor x = Int.floor (q : ℝ) := by
  rw [Rat.floor_cast]
  have h1 : Int.floor a ≤ Int.floor x := by
    have := Int.floor_mono hax; rwa [Rat.floor_cast] at this
  have h2 : Int.floor x ≤ Int.floor b := by
    have := Int.floor_mono hxb; rwa [Rat.floor_cast] at this
  omega

/-- If `a ≤ x ≤ b` with `a, b, q : ℚ` and `⌈a⌉ = ⌈q⌉ = ⌈b⌉`, then `⌈x⌉ = ⌈(q : ℝ)⌉`. -/
theorem ceil_eq_rat_of_bounds {x : ℝ} {a b q : ℚ}
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hca : Int.ceil a = Int.ceil q) (hcb : Int.ceil b = Int.ceil q) :
    Int.ceil x = Int.ceil (q : ℝ) := by
  rw [Rat.ceil_cast]
  have h1 : Int.ceil a ≤ Int.ceil x := by
    have := Int.ceil_mono hax; rwa [Rat.ceil_cast] at this
  have h2 : Int.ceil x ≤ Int.ceil b := by
    have := Int.ceil_mono hxb; rwa [Rat.ceil_cast] at this
  omega

/-- Scaled coefficient floor agreement across `p ∈ {3,4,5,6,7}`. -/
theorem floor_scale_eq_of_bounds {x : ℝ} {a b q : ℚ} {p : Nat}
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hfa : Int.floor (a * q10 p) = Int.floor (q * q10 p))
    (hfb : Int.floor (b * q10 p) = Int.floor (q * q10 p)) :
    Int.floor (x * q10R p) = Int.floor ((q : ℝ) * q10R p) := by
  have hq : q10R p = ((q10 p : ℚ) : ℝ) := by
    simp [q10R, q10, Rat.cast_pow, Rat.cast_ofNat]
  have hq0 : (0 : ℝ) ≤ q10R p := by unfold q10R; positivity
  rw [hq, ← Rat.cast_mul]
  exact floor_eq_rat_of_bounds
    (by rw [Rat.cast_mul, ← hq]; exact mul_le_mul_of_nonneg_right hax hq0)
    (by rw [Rat.cast_mul, ← hq]; exact mul_le_mul_of_nonneg_right hxb hq0)
    hfa hfb

/-- Scaled RHS ceil agreement across `p ∈ {3,4,5,6,7}`. -/
theorem ceil_scale_eq_of_bounds {x : ℝ} {a b q : ℚ} {mul p : Nat}
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hca : Int.ceil (a * q10 p * q10 (p * mul)) = Int.ceil (q * q10 p * q10 (p * mul)))
    (hcb : Int.ceil (b * q10 p * q10 (p * mul)) = Int.ceil (q * q10 p * q10 (p * mul))) :
    Int.ceil (x * q10R p * q10R (p * mul)) = Int.ceil ((q : ℝ) * q10R p * q10R (p * mul)) := by
  have hq1 : q10R p = ((q10 p : ℚ) : ℝ) := by
    simp [q10R, q10, Rat.cast_pow, Rat.cast_ofNat]
  have hq2 : q10R (p * mul) = ((q10 (p * mul) : ℚ) : ℝ) := by
    simp [q10R, q10, Rat.cast_pow, Rat.cast_ofNat]
  have h01 : (0 : ℝ) ≤ q10R p := by unfold q10R; positivity
  have h02 : (0 : ℝ) ≤ q10R (p * mul) := by unfold q10R; positivity
  rw [hq1, hq2, ← Rat.cast_mul, ← Rat.cast_mul]
  exact ceil_eq_rat_of_bounds
    (by
      rw [Rat.cast_mul, Rat.cast_mul, ← hq1, ← hq2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hax h01) h02)
    (by
      rw [Rat.cast_mul, Rat.cast_mul, ← hq1, ← hq2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxb h01) h02)
    hca hcb

/-! ## §4 Axiom probes -/


end Kepler.Text.LP.GeoCore.RealConst
end

/-! ### Section: `LpRealEmitBridge` -/
section
namespace Kepler.Text.LP.GeoCore.RealEmit

open Kepler.Text Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealConst

/-! ## §1 True-real-constant model rows (`modelOfReal`) -/

/-- Exact real-constant model row for all 226 `FamX` families (42 irrational-
constant arms replace `piM`/`sol0M`/`spiM`/`r218M`/`s8M` by true `ℝ` values;
184 exact-rational arms delegate to `modelOfXR`). -/
noncomputable def modelOfReal (g : GraphData) : FamX → Nat → ModelRowXR
  | .inl .azim_sum, i =>
      { lc := (g.nodeDarts (el g i)).map (fun d => (LpVarX.inl (LpVar.azim d), (1 : ℝ))),
        rhs := 2 * Real.pi }
  | .inl .azim_sum_neg, i =>
      { lc := (g.nodeDarts (el g i)).map (fun d => (LpVarX.inl (LpVar.azim d), (-1 : ℝ))),
        rhs := -(2 * Real.pi) }
  | .inl .rhazim_sum, i =>
      { lc := (LpVarX.inl (LpVar.rho (el g i)), -(2 * Real.pi)) ::
          (g.nodeDarts (el g i)).map (fun d => (LpVarX.inl (LpVar.rhazim d), (1 : ℝ))),
        rhs := 0 }
  | .inl .rhazim_sum_neg, i =>
      { lc := (LpVarX.inl (LpVar.rho (el g i)), 2 * Real.pi) ::
          (g.nodeDarts (el g i)).map (fun d => (LpVarX.inl (LpVar.rhazim d), (-1 : ℝ))),
        rhs := 0 }
  | .inl .tau_sum3, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (1 : ℝ))),
        rhs := 1 * (Real.pi + sol0) }
  | .inl .tau_sum3_neg, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (-1 : ℝ))),
        rhs := -(1 * (Real.pi + sol0)) }
  | .inl .tau_sum4, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (1 : ℝ))),
        rhs := 2 * (Real.pi + sol0) }
  | .inl .tau_sum4_neg, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (-1 : ℝ))),
        rhs := -(2 * (Real.pi + sol0)) }
  | .inl .tau_sum5, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (1 : ℝ))),
        rhs := 3 * (Real.pi + sol0) }
  | .inl .tau_sum5_neg, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (-1 : ℝ))),
        rhs := -(3 * (Real.pi + sol0)) }
  | .inl .tau_sum6, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (1 : ℝ))),
        rhs := 4 * (Real.pi + sol0) }
  | .inl .tau_sum6_neg, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (-1 : ℝ))),
        rhs := -(4 * (Real.pi + sol0)) }
  | .inl .sol_sum3, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (1 : ℝ))),
        rhs := 1 * Real.pi }
  | .inl .sol_sum3_neg, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (-1 : ℝ))),
        rhs := -(1 * Real.pi) }
  | .inl .sol_sum4, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (1 : ℝ))),
        rhs := 2 * Real.pi }
  | .inl .sol_sum4_neg, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (-1 : ℝ))),
        rhs := -(2 * Real.pi) }
  | .inl .sol_sum5, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (1 : ℝ))),
        rhs := 3 * Real.pi }
  | .inl .sol_sum5_neg, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (-1 : ℝ))),
        rhs := -(3 * Real.pi) }
  | .inl .sol_sum6, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (1 : ℝ))),
        rhs := 4 * Real.pi }
  | .inl .sol_sum6_neg, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (-1 : ℝ))),
        rhs := -(4 * Real.pi) }
  | .inl .rho_def, i =>
      { lc := [(LpVarX.inl (LpVar.rho (el g i)), 1), (LpVarX.inl (LpVar.ln (el g i)), lpConst1)],
        rhs := 1 + lpConst1 }
  | .inl .azim_hi, i => { lc := [(LpVarX.inl (LpVar.azim (dr g i)), 1)], rhs := Real.pi }
  | .inl .rhazim_hi, i => { lc := [(LpVarX.inl (LpVar.rhazim (dr g i)), 1)], rhs := Real.pi + sol0 }
  | .inl .rho_hi, i => { lc := [(LpVarX.inl (LpVar.rho (el g i)), 1)], rhs := 1 + lpConst1 }
  | .inl .RHB, i =>
      { lc := [(LpVarX.inl (LpVar.rhazim (dr g i)), 1), (LpVarX.inl (LpVar.azim (dr g i)), -(1 + lpConst1))],
        rhs := 0 }
  | .RHBHI, i =>
      { lc := [(LpVarX.inl (LpVar.azim (dr g i)), lpRho218), (LpVarX.inl (LpVar.rhazim (dr g i)), -1)],
        rhs := 0 }
  | .RHBLO, i =>
      { lc := [(LpVarX.inl (LpVar.rhazim (dr g i)), 1), (LpVarX.inl (LpVar.azim (dr g i)), -lpRho218)],
        rhs := 0 }
  | .azim2_hi, i => { lc := [(LpVarX.azim2 (dr g i), 1)], rhs := Real.pi }
  | .azim3_hi, i => { lc := [(LpVarX.azim3 (dr g i), 1)], rhs := Real.pi }
  | .rho_def_neg, i =>
      { lc := [(LpVarX.inl (LpVar.rho (el g i)), -1), (LpVarX.inl (LpVar.ln (el g i)), -lpConst1)],
        rhs := -(1 + lpConst1) }
  | .sol_hi, i => { lc := [(LpVarX.inl (LpVar.sol i), 1)], rhs := 4 * Real.pi }
  | .yy12, i => { lc := [(LpVarX.inl (LpVar.y4 (dk g 3 i)), -1)], rhs := -Real.sqrt 8 }
  | .yy15, i => { lc := [(LpVarX.inl (LpVar.y4 (dk g 3 i)), 1)], rhs := Real.sqrt 8 }
  | .crossdiag, i => { lc := (modelOfXR g .crossdiag i).lc, rhs := (-126951 / 25000 : ℝ) + Real.sqrt 8 }
  | .yapex_sup_flat, i => { lc := (modelOfXR g .yapex_sup_flat i).lc, rhs := (-799 / 100 : ℝ) + (11 / 4 : ℝ) * Real.sqrt 8 }
  | .ineq73, i => { lc := (modelOfXR g .ineq73 i).lc, rhs := (-5687 / 2500 : ℝ) + (-149 / 200 : ℝ) * Real.sqrt 8 }
  | .ineq74, i => { lc := (modelOfXR g .ineq74 i).lc, rhs := (-5687 / 2500 : ℝ) + (-149 / 200 : ℝ) * Real.sqrt 8 }
  | .ineq82, i => { lc := (modelOfXR g .ineq82 i).lc, rhs := (-126951 / 25000 : ℝ) + Real.sqrt 8 }
  | .ineq83, i => { lc := (modelOfXR g .ineq83 i).lc, rhs := (2163 / 1000 : ℝ) + (-107 / 100 : ℝ) * Real.sqrt 8 }
  | .ineq84, i => { lc := (modelOfXR g .ineq84 i).lc, rhs := (-7313 / 5000 : ℝ) + (-821 / 1000 : ℝ) * Real.sqrt 8 }
  | .ineq85, i => { lc := (modelOfXR g .ineq85 i).lc, rhs := (6154 / 3125 : ℝ) + (-583 / 8000 : ℝ) * Real.sqrt 8 }
  | .ineq86, i => { lc := (modelOfXR g .ineq86 i).lc, rhs := (21 / 250 : ℝ) + (-583 / 8000 : ℝ) * Real.sqrt 8 }
  | f, i => modelOfXR g f i

/-! ## §2 Congruence helper & per-constant floor/ceil agreement (`p ∈ {3..7}`) -/

private theorem emitRowDatXR_eq_of_parts {mul p : Nat} {m1 m2 : ModelRowXR}
    (hlc : m1.lc.map (fun t => (t.1, Int.floor (t.2 * q10R p) * (10 : Int) ^ (p * mul))) =
           m2.lc.map (fun t => (t.1, Int.floor (t.2 * q10R p) * (10 : Int) ^ (p * mul))))
    (hrhs : Int.ceil (m1.rhs * q10R p * q10R (p * mul)) =
            Int.ceil (m2.rhs * q10R p * q10R (p * mul))) :
    emitRowDatXR mul p m1 = emitRowDatXR mul p m2 := by
  unfold emitRowDatXR
  rw [hlc, hrhs]

private def Floor5 (a b q : ℚ) : Prop :=
  ∀ p : Nat, 3 ≤ p → p ≤ 7 →
    Int.floor (a * q10 p) = Int.floor (q * q10 p) ∧
    Int.floor (b * q10 p) = Int.floor (q * q10 p)

private def Ceil5 (mul : Nat) (a b q : ℚ) : Prop :=
  ∀ p : Nat, 3 ≤ p → p ≤ 7 →
    Int.ceil (a * q10 p * q10 (p * mul)) = Int.ceil (q * q10 p * q10 (p * mul)) ∧
    Int.ceil (b * q10 p * q10 (p * mul)) = Int.ceil (q * q10 p * q10 (p * mul))

private theorem floor_of_check5 {x : ℝ} {a b q : ℚ} {p : Nat}
    (hp : 3 ≤ p ∧ p ≤ 7) (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hchk : Floor5 a b q) :
    Int.floor (x * q10R p) = Int.floor ((q : ℝ) * q10R p) := by
  obtain ⟨h1, h2⟩ := hchk p hp.1 hp.2
  exact floor_scale_eq_of_bounds hax hxb h1 h2

private theorem ceil_of_check5 {x : ℝ} {a b q : ℚ} {mul p : Nat}
    (hp : 3 ≤ p ∧ p ≤ 7) (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hchk : Ceil5 mul a b q) :
    Int.ceil (x * q10R p * q10R (p * mul)) = Int.ceil ((q : ℝ) * q10R p * q10R (p * mul)) := by
  obtain ⟨h1, h2⟩ := hchk p hp.1 hp.2
  exact ceil_scale_eq_of_bounds hax hxb h1 h2

macro "prove_fc5" : tactic =>
  `(tactic| (
    intro p h3 h7
    have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
    rcases hp5 with h | h | h | h | h <;> subst h <;>
      norm_num [q10, piLoQ, piHiQ, sol0LoQ, sol0HiQ, spiLoQ, spiHiQ,
        r218LoQ, r218HiQ, s8LoQ, s8HiQ, piM, sol0M, spiM, r218M, s8M]))

-- 7 irrational coefficient floor checks (kernel norm_num)
private theorem fl_neg2pi : Floor5 (-2 * piHiQ) (-2 * piLoQ) (-(2 * piM)) := by prove_fc5
private theorem fl_2pi : Floor5 (2 * piLoQ) (2 * piHiQ) (2 * piM) := by prove_fc5
private theorem fl_spi : Floor5 spiLoQ spiHiQ spiM := by prove_fc5
private theorem fl_negspi : Floor5 (-spiHiQ) (-spiLoQ) ((-1) * spiM) := by prove_fc5
private theorem fl_neg1spi : Floor5 (-(1 + spiHiQ)) (-(1 + spiLoQ)) (-(1 + spiM)) := by prove_fc5
private theorem fl_r218 : Floor5 r218LoQ r218HiQ (1 * r218M) := by prove_fc5
private theorem fl_negr218 : Floor5 (-r218HiQ) (-r218LoQ) ((-1) * r218M) := by prove_fc5

-- 32 irrational RHS ceil checks (kernel norm_num)
private theorem cl_1pi : Ceil5 1 piLoQ piHiQ (1 * piM) := by prove_fc5
private theorem cl_n1pi : Ceil5 1 (-piHiQ) (-piLoQ) (-(1 * piM)) := by prove_fc5
private theorem cl_2pi : Ceil5 1 (2 * piLoQ) (2 * piHiQ) (2 * piM) := by prove_fc5
private theorem cl_n2pi : Ceil5 1 (-2 * piHiQ) (-2 * piLoQ) (-(2 * piM)) := by prove_fc5
private theorem cl_3pi : Ceil5 1 (3 * piLoQ) (3 * piHiQ) (3 * piM) := by prove_fc5
private theorem cl_n3pi : Ceil5 1 (-3 * piHiQ) (-3 * piLoQ) (-(3 * piM)) := by prove_fc5
private theorem cl_4pi : Ceil5 1 (4 * piLoQ) (4 * piHiQ) (4 * piM) := by prove_fc5
private theorem cl_n4pi : Ceil5 1 (-4 * piHiQ) (-4 * piLoQ) (-(4 * piM)) := by prove_fc5
private theorem cl_1ps : Ceil5 1 (piLoQ + sol0LoQ) (piHiQ + sol0HiQ) (1 * (piM + sol0M)) := by prove_fc5
private theorem cl_n1ps : Ceil5 1 (-(piHiQ + sol0HiQ)) (-(piLoQ + sol0LoQ)) (-(1 * (piM + sol0M))) := by prove_fc5
private theorem cl_2ps : Ceil5 1 (2 * (piLoQ + sol0LoQ)) (2 * (piHiQ + sol0HiQ)) (2 * (piM + sol0M)) := by prove_fc5
private theorem cl_n2ps : Ceil5 1 (-(2 * (piHiQ + sol0HiQ))) (-(2 * (piLoQ + sol0LoQ))) (-(2 * (piM + sol0M))) := by prove_fc5
private theorem cl_3ps : Ceil5 1 (3 * (piLoQ + sol0LoQ)) (3 * (piHiQ + sol0HiQ)) (3 * (piM + sol0M)) := by prove_fc5
private theorem cl_n3ps : Ceil5 1 (-(3 * (piHiQ + sol0HiQ))) (-(3 * (piLoQ + sol0LoQ))) (-(3 * (piM + sol0M))) := by prove_fc5
private theorem cl_4ps : Ceil5 1 (4 * (piLoQ + sol0LoQ)) (4 * (piHiQ + sol0HiQ)) (4 * (piM + sol0M)) := by prove_fc5
private theorem cl_n4ps : Ceil5 1 (-(4 * (piHiQ + sol0HiQ))) (-(4 * (piLoQ + sol0LoQ))) (-(4 * (piM + sol0M))) := by prove_fc5
private theorem cl_1spi : Ceil5 1 (1 + spiLoQ) (1 + spiHiQ) (1 + spiM) := by prove_fc5
private theorem cl_n1spi : Ceil5 1 (-(1 + spiHiQ)) (-(1 + spiLoQ)) ((-1) + ((-1) * spiM)) := by prove_fc5
private theorem cl_b_pi : Ceil5 0 piLoQ piHiQ piM := by prove_fc5
private theorem cl_b_1pi : Ceil5 0 piLoQ piHiQ (1 * piM) := by prove_fc5
private theorem cl_b_ps : Ceil5 0 (piLoQ + sol0LoQ) (piHiQ + sol0HiQ) (piM + sol0M) := by prove_fc5
private theorem cl_b_1spi : Ceil5 0 (1 + spiLoQ) (1 + spiHiQ) (1 + spiM) := by prove_fc5
private theorem cl_b_4pi : Ceil5 0 (4 * piLoQ) (4 * piHiQ) (4 * piM) := by prove_fc5
private theorem cl_ns8 : Ceil5 1 (-s8HiQ) (-s8LoQ) ((-1) * s8M) := by prove_fc5
private theorem cl_s8 : Ceil5 1 s8LoQ s8HiQ (1 * s8M) := by prove_fc5
private theorem cl_cd : Ceil5 1 (-126951 / 25000 + s8LoQ) (-126951 / 25000 + s8HiQ) ((-126951 / 25000) + 1 * s8M) := by prove_fc5
private theorem cl_yap : Ceil5 1 (-799 / 100 + 11 / 4 * s8LoQ) (-799 / 100 + 11 / 4 * s8HiQ) ((-799 / 100) + 11 / 4 * s8M) := by prove_fc5
private theorem cl_i73 : Ceil5 1 (-5687 / 2500 - 149 / 200 * s8HiQ) (-5687 / 2500 - 149 / 200 * s8LoQ) ((-5687 / 2500) + (-149 / 200) * s8M) := by prove_fc5
private theorem cl_i83 : Ceil5 1 (2163 / 1000 - 107 / 100 * s8HiQ) (2163 / 1000 - 107 / 100 * s8LoQ) ((2163 / 1000) + (-107 / 100) * s8M) := by prove_fc5
private theorem cl_i84 : Ceil5 1 (-7313 / 5000 - 821 / 1000 * s8HiQ) (-7313 / 5000 - 821 / 1000 * s8LoQ) ((-7313 / 5000) + (-821 / 1000) * s8M) := by prove_fc5
private theorem cl_i85 : Ceil5 1 (6154 / 3125 - 583 / 8000 * s8HiQ) (6154 / 3125 - 583 / 8000 * s8LoQ) ((6154 / 3125) + (-583 / 8000) * s8M) := by prove_fc5
private theorem cl_i86 : Ceil5 1 (21 / 250 - 583 / 8000 * s8HiQ) (21 / 250 - 583 / 8000 * s8LoQ) ((21 / 250) + (-583 / 8000) * s8M) := by prove_fc5

/-! ## §3 Main 0-mismatch rounding theorem (`emitRowDatXR_real_eq_dat`) -/

macro "close_rhs_only" cl:ident : tactic =>
  `(tactic| (
    refine emitRowDatXR_eq_of_parts ?_ ?_
    · simp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf,
        List.map_cons, List.map_nil, List.map_map, Function.comp_def,
        Rat.cast_neg, Rat.cast_one]
    · dsimp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf, mulOfX, mulOf]
      exact ceil_of_check5 ‹_› (by push_cast; linarith [pi_bounds_d20.1, pi_bounds_d20.2,
        sol0_bounds_d18.1, sol0_bounds_d18.2, lpConst1_bounds_d18.1, lpConst1_bounds_d18.2,
        sqrt8_bounds_d18.1, sqrt8_bounds_d18.2])
        (by push_cast; linarith [pi_bounds_d20.1, pi_bounds_d20.2,
        sol0_bounds_d18.1, sol0_bounds_d18.2, lpConst1_bounds_d18.1, lpConst1_bounds_d18.2,
        sqrt8_bounds_d18.1, sqrt8_bounds_d18.2]) $cl))

macro "close_s8_rhs" cl:ident : tactic =>
  `(tactic| (
    refine emitRowDatXR_eq_of_parts rfl ?_
    dsimp only [modelOfReal, modelOfX, castModelXR, mulOfX]
    exact ceil_of_check5 ‹_› (by push_cast; linarith [sqrt8_bounds_d18.1, sqrt8_bounds_d18.2])
      (by push_cast; linarith [sqrt8_bounds_d18.1, sqrt8_bounds_d18.2]) $cl))

/-- **Main D1-Dissolution Theorem**: Across ALL 226 `FamX` families and ALL
archived precisions `3 ≤ p ≤ 7`, outward-rounding the exact real-constant model
row `modelOfReal g f i` produces the **exact same** integer row `rowOfDatX g p f i`
as the truncated rational model row `modelOfX g f i`. -/
theorem emitRowDatXR_real_eq_dat (g : GraphData) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (f : FamX) (i : Nat) :
    emitRowDatXR (mulOfX f) p (modelOfReal g f i) = rowOfDatX g p f i := by
  have hpi := pi_bounds_d20
  have hspi := lpConst1_bounds_d18
  have hr218 := lpRho218_bounds_d18
  simp only [rowOfDatX, ← emitRowDatXR_cast]
  cases f with
  | inl f0 =>
    cases f0 <;> try rfl
    · close_rhs_only cl_2pi
    · close_rhs_only cl_n2pi
    · refine emitRowDatXR_eq_of_parts ?_ (by simp [modelOfReal, modelOfX, castModelXR, liftModel, modelOf])
      simp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_map, Function.comp_def, Rat.cast_one]
      congr 1; congr 1; congr 1
      exact floor_of_check5 hp (by push_cast; linarith [hpi.2]) (by push_cast; linarith [hpi.1]) fl_neg2pi
    · refine emitRowDatXR_eq_of_parts ?_ (by simp [modelOfReal, modelOfX, castModelXR, liftModel, modelOf])
      simp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_map, Function.comp_def, Rat.cast_neg, Rat.cast_one]
      congr 1; congr 1; congr 1
      exact floor_of_check5 hp (by push_cast; linarith [hpi.1]) (by push_cast; linarith [hpi.2]) fl_2pi
    · close_rhs_only cl_1ps
    · close_rhs_only cl_n1ps
    · close_rhs_only cl_2ps
    · close_rhs_only cl_n2ps
    · close_rhs_only cl_3ps
    · close_rhs_only cl_n3ps
    · close_rhs_only cl_4ps
    · close_rhs_only cl_n4ps
    · close_rhs_only cl_1pi
    · close_rhs_only cl_n1pi
    · close_rhs_only cl_2pi
    · close_rhs_only cl_n2pi
    · close_rhs_only cl_3pi
    · close_rhs_only cl_n3pi
    · close_rhs_only cl_4pi
    · close_rhs_only cl_n4pi
    · refine emitRowDatXR_eq_of_parts ?_ ?_
      · simp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, Rat.cast_one]
        congr 1; congr 1; congr 1; congr 1
        exact floor_of_check5 hp (le_of_lt hspi.1) (le_of_lt hspi.2) fl_spi
      · dsimp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf, mulOfX, mulOf]
        exact ceil_of_check5 hp (by push_cast; linarith [hspi.1]) (by push_cast; linarith [hspi.2]) cl_1spi
    · close_rhs_only cl_b_pi
    · close_rhs_only cl_b_ps
    · close_rhs_only cl_b_1spi
    · refine emitRowDatXR_eq_of_parts ?_ (by simp [modelOfReal, modelOfX, castModelXR, liftModel, modelOf])
      simp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, Rat.cast_one]
      congr 1; congr 1; congr 1; congr 1
      exact floor_of_check5 hp (by push_cast; linarith [hspi.2]) (by push_cast; linarith [hspi.1]) fl_neg1spi
  | RHBHI =>
    refine emitRowDatXR_eq_of_parts ?_ (by simp [modelOfReal, modelOfX, castModelXR])
    simp only [modelOfReal, modelOfX, castModelXR, List.map_cons, List.map_nil, Rat.cast_neg, Rat.cast_one]
    congr 1; congr 1; congr 1
    exact floor_of_check5 hp (le_of_lt hr218.1) (le_of_lt hr218.2) fl_r218
  | RHBLO =>
    refine emitRowDatXR_eq_of_parts ?_ (by simp [modelOfReal, modelOfX, castModelXR])
    simp only [modelOfReal, modelOfX, castModelXR, List.map_cons, List.map_nil, Rat.cast_one]
    congr 1; congr 1; congr 1; congr 1
    exact floor_of_check5 hp (by push_cast; linarith [hr218.2]) (by push_cast; linarith [hr218.1]) fl_negr218
  | azim2_hi => close_rhs_only cl_b_1pi
  | azim3_hi => close_rhs_only cl_b_1pi
  | rho_def_neg =>
    refine emitRowDatXR_eq_of_parts ?_ ?_
    · simp only [modelOfReal, modelOfX, castModelXR, List.map_cons, List.map_nil, Rat.cast_neg, Rat.cast_one]
      congr 1; congr 1; congr 1; congr 1
      exact floor_of_check5 hp (by push_cast; linarith [hspi.2]) (by push_cast; linarith [hspi.1]) fl_negspi
    · dsimp only [modelOfReal, modelOfX, castModelXR, mulOfX]
      exact ceil_of_check5 hp (by push_cast; linarith [hspi.2]) (by push_cast; linarith [hspi.1]) cl_n1spi
  | sol_hi => close_rhs_only cl_b_4pi
  | yy12 => close_rhs_only cl_ns8
  | yy15 => close_rhs_only cl_s8
  | crossdiag => close_s8_rhs cl_cd
  | yapex_sup_flat => close_s8_rhs cl_yap
  | ineq73 => close_s8_rhs cl_i73
  | ineq74 => close_s8_rhs cl_i73
  | ineq82 => close_s8_rhs cl_cd
  | ineq83 => close_s8_rhs cl_i83
  | ineq84 => close_s8_rhs cl_i84
  | ineq85 => close_s8_rhs cl_i85
  | ineq86 => close_s8_rhs cl_i86
  | _ => rfl

/-- **Unperturbed real-constant row validity (replaces `rowValidOfDatXR`)**:
At ANY nonnegative real point `P` (in particular the unperturbed `lpGeoPoint`),
satisfying the true-real-constant model row `modelOfReal g f i` implies
satisfying the `.dat`-emitted integer row `rowOfDatX g p f i` for every
archived precision `3 ≤ p ≤ 7`. -/
theorem rowValidOfReal (g : GraphData) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (f : FamX) (i : Nat) (P : LpPointX) (hP : NonnegX P)
    (h : mSatRX P (modelOfReal g f i)) :
    rowSatXR P (rowOfDatX g p f i) := by
  rw [← emitRowDatXR_real_eq_dat g p hp f i]
  exact emitRowDatXR_valid P (modelOfReal g f i) (mulOfX f) p (fun v _ => hP v) h

/-! ## §4 Axiom probes -/


end Kepler.Text.LP.GeoCore.RealEmit
end
