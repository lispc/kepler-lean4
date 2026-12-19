module

public import Kepler.Text.Local.TameLp.RestrictedCycle

@[expose] public section

/-!
# Restricted Hypermap `Dih2k` Structure (`DIH_K_HYP_E_PRIME`)

Dihedral hypermap structure on the restricted face-cycle fan `(vPrime, ePrime)`
ported from Flyspeck `LVDUCXU.hl` (`DIH_K_HYP_E_PRIME`):
* Orbit structure, predecessor formulas, and swap commutation on the restricted
  hypermap `H'`.
* `HasOrders` proofs for edge (order 2), node (order 2), and face (order `k`).
* Capstone `yk9_Dih2k : Dih2k (hypermapOfFan 0 vPrime ePrime hfan') f.ncard`.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom
open Kepler.Text.Fan
open Classical

variable {V : Set V3} {E : Set (Set V3)} {x : V3}

/-! ## 1. Orbit Structure and `HasOrders` for the Restricted Hypermap `H'` -/

private noncomputable abbrev dEqProd : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b

private noncomputable abbrev rHyp {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) : Hypermap (V3 × V3) :=
  hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'

private noncomputable abbrev rFace {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) : Equiv.Perm (V3 × V3) :=
  @Hypermap.faceMap (V3 × V3) dEqProd (rHyp hfan')

private noncomputable abbrev rNode {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) : Equiv.Perm (V3 × V3) :=
  @Hypermap.nodeMap (V3 × V3) dEqProd (rHyp hfan')

private noncomputable abbrev rEdge {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) : Equiv.Perm (V3 × V3) :=
  @Hypermap.edgeMap (V3 × V3) dEqProd (rHyp hfan')

private noncomputable abbrev rDarts {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) : Finset (V3 × V3) :=
  @Hypermap.darts (V3 × V3) dEqProd (rHyp hfan')

private abbrev swapPair (z : V3 × V3) : V3 × V3 := (z.2, z.1)

/-- 基 dart `b` 的落位簿记：`b ∈ 受限 dart1`、`(b.1, b.2) ∈ f`、`b.1 ∈ vPrime`、
`b.2 ∈ 受限邻集`。 -/
theorem yk9_base_ctx (hfan : FAN 0 V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
      ∧ (b.1, b.2) ∈ f
      ∧ b.1 ∈ vPrime_p2 V f
      ∧ b.2 ∈ setOfEdge b.1 (vPrime_p2 V f) (ePrime_p2 E f) := by
  have hbf : (b.1, b.2) ∈ f := hf ▸ mem_orbitMap_self _ _
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    ⟨b.1, b.2, rfl, hb, hbf⟩
  have hbV := yk2_dart_fst_snd_mem_V hfan hb
  exact ⟨hbb, hbf, ⟨hbV.1, ⟨b.2, hbf⟩⟩,
    (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) b.1 b.2 hfan').mp hbb⟩

private theorem yk8_mem_faceOrbit_iff (hfan : FAN 0 V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) (z : V3 × V3) :
    z ∈ f ↔ z ∈ yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b := by
  have hfe := (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  exact ⟨(congrArg (z ∈ ·) hfe).mp, (congrArg (z ∈ ·) hfe).mpr⟩

private theorem yk8_invFun_eq_sigmaPrime (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    (v : V3) (hv : v ∈ vPrime_p2 V f) (u : V3)
    (hu : u ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)) :
    inverseSigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u
      = sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u := by
  obtain ⟨_, hσσ⟩ := yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' v hv u hu
  have hperm := permutes_sigma_fan hfan' hu
  have hmem := sigma_fan_in_setOfEdge hfan' hu
  have hext : extensionSigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v
      (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u) = u := by
    rw [extensionSigmaFan]; simp only [hmem, ↓reduceIte, not_true_eq_false]; exact hσσ
  exact yk7_invFun_eq_of_apply hperm.1 hperm.2.1 hperm.2.2 hmem hu hext

private theorem yk8_HfaceMap_val {f : Set (V3 × V3)} (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    rFace hfan' d = (d.2, inverseSigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.2 d.1) := by
  rw [yk2_apply_faceMap hfan' d]; simp only [hd, ↓reduceIte]; rfl

private theorem yk8_HnodeMap_val {f : Set (V3 × V3)} (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    rNode hfan' d = (d.1, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2) := by
  rw [yk2_apply_nodeMap hfan' d]; simp only [hd, ↓reduceIte]; rfl

private theorem yk8_face_setOfEdge_of_symm (hfan : FAN 0 V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    ((rFace hfan').symm y).1 ∈ setOfEdge y.1 (vPrime_p2 V f) (ePrime_p2 E f) ∧
    ((rFace hfan').symm y).2 = y.1 ∧
    ((rFace hfan').symm y) ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := by
  have hbb := (yk9_base_ctx hfan b hb f hf hfan').1
  have hfe := (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hsym := yk8_symm_snd hfan' b hbb f hfe hy
  have hsym_orb := (yk8_mem_faceOrbit_iff hfan b hb f hf hfan' _).mp hsym.1
  have hsym1 := yk2_faceOrbit_subset_dart1 hfan' b hbb hsym_orb
  have h2 : ({((rFace hfan').symm y).1, ((rFace hfan').symm y).2} : Set V3) ∈ ePrime_p2 E f :=
    hsym1
  rw [hsym.2, Set.pair_comm] at h2
  exact ⟨(properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1
    ((rFace hfan').symm y).1 hfan').mp h2, hsym.2, hsym1⟩

private theorem yk8_nodePrime_image_swap (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    rNode hfan' '' f = swapPair '' f := by
  have hbb := (yk9_base_ctx hfan b hb f hf hfan').1
  have hfe := (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hiff := yk8_mem_faceOrbit_iff hfan b hb f hf hfan'
  have hsub1 : ∀ d ∈ f, d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := fun d hd =>
    yk2_faceOrbit_subset_dart1 hfan' b hbb ((hiff d).mp hd)
  have hfclosure : ∀ d ∈ f, rFace hfan' d ∈ f := fun d hd =>
    (hiff _).mpr (yk2_faceOrbit_closure hfan' ((hiff d).mp hd))
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun d hd => ?_)
    (Set.image_subset_iff.2 fun y hy => ?_)
  · have hd1 := hsub1 d hd
    have hvN := (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2 hfan').mp hd1
    have hvV : d.1 ∈ vPrime_p2 V f :=
      ⟨(yk2_dart_fst_snd_mem_V hfan (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd))).1,
        ⟨d.2, hf ▸ hd⟩⟩
    have hsym := yk8_symm_snd hfan' b hbb f hfe hd
    obtain ⟨hzN, hsy2, hsym1⟩ := yk8_face_setOfEdge_of_symm hfan b hb f hf hfan' hd
    have hfaceEq : rFace hfan' ((rFace hfan').symm d) = d := Equiv.apply_symm_apply _ _
    rw [yk8_HfaceMap_val hfan' hsym1, hsy2] at hfaceEq
    have hvalZ := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' d.1 hvV
      ((rFace hfan').symm d).1 hzN
    have hprod2 : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 ((rFace hfan').symm d).1 = d.2 :=
      hvalZ ▸ congrArg Prod.snd hfaceEq
    have hswapd2 := (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' d.1 hvV d.2 hvN).2
    have hN1 := sigma_fan_in_setOfEdge hfan' hvN
    have hkey := mono_sigma_fan hfan' hN1 hzN (hswapd2.trans hprod2.symm)
    refine ⟨(rFace hfan').symm d, hsym.1, ?_⟩
    rw [swapPair, hsy2, ← hkey, yk8_HnodeMap_val hfan' hd1]
  · have hy1 := hsub1 y hy
    have hyV : y.2 ∈ vPrime_p2 V f := hf ▸ yk2_face_snd_mem_vPrime hfan b hb (hf ▸ hy)
    have hyN : y.1 ∈ setOfEdge y.2 (vPrime_p2 V f) (ePrime_p2 E f) :=
      (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.2 y.1 hfan').mp
        (Set.pair_comm y.2 y.1 ▸ hy1)
    have hinv := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' y.2 hyV y.1 hyN
    have hσσ := (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' y.2 hyV y.1 hyN).2
    have hcl := hfclosure y hy
    have h2 : rFace hfan' y = (y.2, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.2 y.1) := by
      rw [yk8_HfaceMap_val hfan' hy1, hinv]
    refine ⟨rFace hfan' y, hcl, ?_⟩
    rw [yk8_HnodeMap_val hfan' (hsub1 _ hcl), h2, hσσ]

/-! ### 1b. Predecessors, Swap Commutation, and `Dih2k` Preparation -/

private theorem yk8_symm_fst_eq (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    ((rFace hfan').symm y).1 = sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2 := by
  have hbb := (yk9_base_ctx hfan b hb f hf hfan').1
  have hy1 := yk2_faceOrbit_subset_dart1 hfan' b hbb
    ((yk8_mem_faceOrbit_iff hfan b hb f hf hfan' y).mp hy)
  have hyN1 := (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2 hfan').mp hy1
  have hvY : y.1 ∈ vPrime_p2 V f :=
    ⟨(yk2_dart_fst_snd_mem_V hfan (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hy))).1,
      ⟨y.2, hf ▸ hy⟩⟩
  obtain ⟨hzN, hsy2, hsym1⟩ := yk8_face_setOfEdge_of_symm hfan b hb f hf hfan' hy
  have hvalY := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' y.1 hvY
    ((rFace hfan').symm y).1 hzN
  have hfaceEq : rFace hfan' ((rFace hfan').symm y) = y := Equiv.apply_symm_apply _ _
  rw [yk8_HfaceMap_val hfan' hsym1, hsy2, hvalY] at hfaceEq
  have hswap2 := (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' y.1 hvY y.2 hyN1).2
  have hN1 := sigma_fan_in_setOfEdge hfan' hyN1
  exact mono_sigma_fan hfan' hzN hN1 ((congrArg Prod.snd hfaceEq).trans hswap2.symm)

private theorem yk8_comm_swap (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    rFace hfan' (swapPair y) = swapPair ((rFace hfan').symm y) := by
  have hy1 : y ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := by
    have h1 := yk2_face_dart_mem_ePrime hfan b hb (hf ▸ hy)
    rwa [← hf] at h1
  have hswapd : swapPair y ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    yk2_mem_dart1_pair_comm hy1
  have hyN1 := (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2 hfan').mp hy1
  have hval := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' y.1
    (hf ▸ yk2_face_fst_mem_vPrime hfan b hb (hf ▸ hy)) y.2 hyN1
  have hsfst := yk8_symm_fst_eq hfan hconf hV b hb f hf hk hfan' hy
  have hsy2 := (yk8_face_setOfEdge_of_symm hfan b hb f hf hfan' hy).2.1
  change rFace hfan' (swapPair y) = (((rFace hfan').symm y).2, ((rFace hfan').symm y).1)
  rw [yk8_HfaceMap_val hfan' hswapd, show (swapPair y).2 = y.1 from rfl, hval, hsy2, hsfst]

/-! ## 2. `Dih2k` Capstone Assembly (`DIH_K_HYP_E_PRIME`, `LVDUCXU.hl`:2086) -/

private theorem yk9_dart1_ctx (hfan : FAN 0 V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    d.1 ∈ vPrime_p2 V f ∧ d.2 ∈ setOfEdge d.1 (vPrime_p2 V f) (ePrime_p2 E f) := by
  have hU := yk2_dart1_ePrime_eq_union_swap hfan b hb f hf
  refine ⟨?_, (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2 hfan').mp hd⟩
  have hd2 : d ∈ f ∪ swapPair '' f := hU ▸ hd
  rcases hd2 with _ | ⟨y, hy, rfl⟩
  · exact (yk2_dart_fst_snd_mem_V hfan' hd).1
  · exact hf ▸ yk2_face_snd_mem_vPrime hfan b hb (hf ▸ hy)

private theorem yk9_edge_hasOrders (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    HasOrders (rEdge hfan') 2 := by
  obtain ⟨hbb, hbf, -, -⟩ := yk9_base_ctx hfan b hb f hf hfan'
  refine ⟨fun i h0i hik hcon => ?_, by rw [pow_two]; exact yk2_edgeMap_involutive hfan'⟩
  have hi : i = 1 := by omega
  rw [hi, pow_one] at hcon
  have hap : rEdge hfan' b = (b.2, b.1) := by
    rw [yk2_apply_edgeMap hfan' b]; simp only [hbb, ↓reduceIte]; rfl
  have h1 : b = (b.2, b.1) := by rw [← hap, hcon, Equiv.Perm.one_apply]
  exact (yk8_fst_ne_snd hfan hconf hV b hb f hf hk b hbf) (congrArg Prod.snd h1.symm)

private theorem yk9_node_sq_apply (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    rNode hfan' (rNode hfan' d) = d := by
  have hN' := @Hypermap.nodeMap_permutes (V3 × V3) dEqProd (rHyp hfan')
  have hdarts : d ∈ rDarts hfan' := (yk2_mem_darts_iff hfan' d).mpr hd
  have hdn : rNode hfan' d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    (yk2_mem_darts_iff hfan' _).mp (PermutesOn.apply_mem hN' hdarts)
  obtain ⟨hvN, hdN⟩ := yk9_dart1_ctx hfan b hb f hf hfan' hd
  obtain ⟨-, hσσ⟩ := yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' d.1 hvN d.2 hdN
  rw [yk8_HnodeMap_val hfan' hdn, yk8_HnodeMap_val hfan' hd]
  change (d.1, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1
    (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2)) = d
  rw [hσσ]

private theorem yk9_node_hasOrders (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    HasOrders (rNode hfan') 2 := by
  obtain ⟨hbb, -, hb1v, hb2N⟩ := yk9_base_ctx hfan b hb f hf hfan'
  refine ⟨fun i h0i hik hcon => ?_, Equiv.Perm.ext fun d => ?_⟩
  · have hi : i = 1 := by omega
    rw [hi, pow_one] at hcon
    have h1 : b = (b.1, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) b.1 b.2) := by
      rw [← yk8_HnodeMap_val hfan' hbb, hcon, Equiv.Perm.one_apply]
    exact (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' b.1 hb1v b.2 hb2N).1
      (congrArg Prod.snd h1.symm)
  · change rNode hfan' (rNode hfan' d) = d
    by_cases hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
    · exact yk9_node_sq_apply hfan hconf hV b hb f hf hk hfan' hd
    · rw [yk2_apply_nodeMap hfan' d]; simp only [hd, ↓reduceIte]
      rw [yk2_apply_nodeMap hfan' d]; simp only [hd, ↓reduceIte]

private theorem yk9_iterate_swap_abstract {α : Type*}
    {fc : Equiv.Perm α} {f : Set α} {sw : α → α} {y : α}
    (hy : y ∈ f) (hcl : ∀ z ∈ f, fc z ∈ f)
    (hcomm : ∀ z ∈ f, sw (fc z) = fc.symm (sw z)) (j : ℕ) :
    sw ((fc ^ j) y) = (fc.symm ^ j) (sw y) := by
  have hmem : ∀ m : ℕ, (fc ^ m) y ∈ f := by
    intro m
    induction m with
    | zero => exact hy
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hcl _ ih
  induction j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hcomm _ (hmem m), ih, ← Equiv.Perm.mul_apply, ← pow_succ']

private theorem yk9_face_swap_iterate (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) (j : ℕ) :
    swapPair (((rFace hfan') ^ j) y) = ((rFace hfan').symm ^ j) (swapPair y) := by
  have hiff := yk8_mem_faceOrbit_iff hfan b hb f hf hfan'
  have hcl : ∀ z ∈ f, rFace hfan' z ∈ f := fun z hz =>
    (hiff _).mpr (yk2_faceOrbit_closure hfan' ((hiff z).mp hz))
  have hcomm : ∀ z ∈ f, swapPair (rFace hfan' z) = (rFace hfan').symm (swapPair z) := by
    intro z hz
    have h1 := yk8_comm_swap hfan hconf hV b hb f hf hk hfan' (hcl z hz)
    apply Equiv.injective (rFace hfan')
    rw [h1, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  exact yk9_iterate_swap_abstract hy hcl hcomm j

private theorem yk9_orbit_swap_image (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    orbitMap (rFace hfan') (swapPair y) = swapPair '' f := by
  have hfe := (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hiff := yk8_mem_faceOrbit_iff hfan b hb f hf hfan'
  have hP := @Hypermap.faceMap_permutes (V3 × V3) dEqProd (rHyp hfan')
  refine Set.Subset.antisymm ?_ ?_
  · have hmem0 : swapPair y ∈ swapPair '' f := ⟨y, hy, rfl⟩
    have hcl' : ∀ d ∈ swapPair '' f, rFace hfan' d ∈ swapPair '' f := by
      rintro d ⟨w, hw, rfl⟩
      have hsym1 := (yk8_symm_snd hfan' b (yk9_base_ctx hfan b hb f hf hfan').1 f hfe hw).1
      exact ⟨(rFace hfan').symm w, hsym1, (yk8_comm_swap hfan hconf hV b hb f hf hk hfan' hw).symm⟩
    rintro z ⟨n, rfl⟩
    exact yk2_orbit_subset_of_closed hmem0 hcl' n
  · have horbY : orbitMap (rFace hfan') y = f :=
      (orbitMap_eq_of_mem hP ((hiff y).mp hy)).trans (yk7_FF_eq_faceOrbit hfan b hb f hf)
    have hsymm := PermutesOn.orbitMap_symm hP (swapPair y)
    rintro w ⟨y', hy', rfl⟩
    obtain ⟨m, hm⟩ : y' ∈ orbitMap (rFace hfan') y := horbY.symm ▸ hy'
    rw [← hm, yk9_face_swap_iterate hfan hconf hV b hb f hf hk hfan' hy m, ← hsymm]
    exact pow_apply_mem_orbitMap (rFace hfan').symm m (swapPair y)

private theorem yk9_face_hasOrders (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    HasOrders (rFace hfan') f.ncard := by
  have horbb : orbitMap (rFace hfan') b = f := yk7_FF_eq_faceOrbit hfan b hb f hf
  have hP := @Hypermap.faceMap_permutes (V3 × V3) dEqProd (rHyp hfan')
  refine ⟨fun i h0i hik hcon => ?_, Equiv.Perm.ext fun d => ?_⟩
  · exact orbitMap_pow_inj hP (x := b) (a := 0) (b := i) h0i
      (by change i < (orbitMap (rFace hfan') b).ncard; rw [horbb]; exact hik) (by rw [hcon]; simp)
  · change ((rFace hfan' ^ f.ncard) d) = d
    by_cases hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
    · have hdU : d ∈ f ∪ swapPair '' f :=
        (yk2_dart1_ePrime_eq_union_swap hfan b hb f hf) ▸ hd
      rcases hdU with hdm | ⟨y, hy, rfl⟩
      · have hpow := PermutesOn.pow_ncard_orbitMap_apply_self hP d
        rwa [orbitMap_eq_of_mem hP (horbb.symm ▸ hdm), horbb] at hpow
      · have hnc : (orbitMap (rFace hfan') (swapPair y)).ncard = f.ncard := by
          rw [yk9_orbit_swap_image hfan hconf hV b hb f hf hk hfan' hy, yk8_swap_image_ncard]
        have hpow := PermutesOn.pow_ncard_orbitMap_apply_self hP (swapPair y)
        rwa [hnc] at hpow
    · have h1 : rFace hfan' d = d := by
        rw [yk2_apply_faceMap hfan' d]; simp only [hd, ↓reduceIte]
      have hrec : ∀ n : ℕ, (rFace hfan' ^ n) d = d := fun n => by
        induction n with
        | zero => rfl
        | succ m ih => rw [pow_succ, Equiv.Perm.mul_apply, h1, ih]
      exact hrec _

private theorem yk9_nodePrime_image_swapImage (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    rNode hfan' '' (swapPair '' f) = f := by
  have hbb := (yk9_base_ctx hfan b hb f hf hfan').1
  have hiff := yk8_mem_faceOrbit_iff hfan b hb f hf hfan'
  have hsq : ∀ d ∈ f, rNode hfan' (rNode hfan' d) = d := fun d hd =>
    yk9_node_sq_apply hfan hconf hV b hb f hf hk hfan'
      (yk2_faceOrbit_subset_dart1 hfan' b hbb ((hiff d).mp hd))
  rw [← yk8_nodePrime_image_swap hfan hconf hV b hb f hf hk hfan', Set.image_image]
  ext z
  constructor
  · rintro ⟨d, hd, hdz⟩
    have hdz' : rNode hfan' (rNode hfan' d) = z := hdz
    rw [hsq d hd] at hdz'
    exact hdz' ▸ hd
  · intro hz
    exact ⟨z, hz, hsq z hz⟩

private theorem yk9_dih2k_union (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    (d : V3 × V3) (hd : d ∈ rDarts hfan') :
    orbitMap (rFace hfan') d ∪ (rNode hfan' '' orbitMap (rFace hfan') d) = (↑(rDarts hfan') : Set (V3 × V3)) := by
  have hP := @Hypermap.faceMap_permutes (V3 × V3) dEqProd (rHyp hfan')
  have horbb : orbitMap (rFace hfan') b = f := yk7_FF_eq_faceOrbit hfan b hb f hf
  have hU := yk2_dart1_ePrime_eq_union_swap hfan b hb f hf
  have hdarts : (↑(rDarts hfan') : Set (V3 × V3)) = dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    yk2_darts_coe hfan'
  have hd1 := (yk2_mem_darts_iff hfan' d).mp hd
  by_cases hdm : d ∈ f
  · have horb : orbitMap (rFace hfan') d = f := (orbitMap_eq_of_mem hP (horbb.symm ▸ hdm)).trans horbb
    rw [horb, yk8_nodePrime_image_swap hfan hconf hV b hb f hf hk hfan', hdarts, ← hU]
  · rcases (hU ▸ hd1 : d ∈ f ∪ swapPair '' f) with h2 | ⟨y, hy, rfl⟩
    · exact absurd h2 hdm
    · rw [yk9_orbit_swap_image hfan hconf hV b hb f hf hk hfan' hy,
        yk9_nodePrime_image_swapImage hfan hconf hV b hb f hf hk hfan',
        Set.union_comm _ f, hdarts, ← hU]

/-- 帽石：checkpoint 3 · Dih2k（HOL `DIH_K_HYP_E_PRIME`）。 -/
theorem yk9_Dih2k (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    @Dih2k (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan') f.ncard :=
  ⟨yk8_Hdarts_card hfan hconf hV b hb f hf hk hfan',
   fun d hd => yk9_dih2k_union hfan hconf hV b hb f hf hk hfan' d hd,
   yk9_face_hasOrders hfan hconf hV b hb f hf hk hfan',
   yk9_edge_hasOrders hfan hconf hV b hb f hf hk hfan',
   yk9_node_hasOrders hfan hconf hV b hb f hf hk hfan'⟩

end Kepler.Text.TameLp
