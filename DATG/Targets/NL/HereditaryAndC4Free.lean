/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.PlanarDuality
import DATG.Core.HoleRotation
import DATG.Core.DirectedTreewidth
import DATG.Core.DPCG
import DATG.Core.TotalUnimodularity
import DATG.Targets.NL
import DATG.Targets.NL.ThreeColorPlanar
import DATG.Targets.NL.PartialFourTrees
import DATG.Targets.ES.MarkedAsym
import Mathlib.Tactic

/-!
# DATG.Targets.NL.HereditaryAndC4Free — Planar Neumann–Lara Below `5 / 2` & Vertex-Disjoint-`C₃` `vecChi ≤ 2`

Lean 4.35 certification of Carbon #4 Track A:

1. **Theorem A.1 (Hereditary-Density Palette + Constructive Zero-4CT 4-Degenerate 4-Coloring):**
   - `hereditary_density_layer_capacity`, `hereditary_density_mColor_palette_weighted_bound`,
     `hereditary_density_mColor_palette_vecChiF_le`: upgrades `ThreeColorPlanar.planar_mColor_palette_vecChiF_le`
     to any hereditary edge-density slope `α > 0`, giving `vecChiF ≤ C(m, 2) / ((m - 1) - α / g)`.
   - `fourDegenerate_planar_four_colorable`: constructive proper 4-coloring of every 4-degenerate
     simple planar `CombMap` **without 4CT** via degree-`≤ 4` peeling and single cyclic Kempe swaps.
   - `c4Free_planar_edge_density` & `c4Free_planar_vecChiF_le_84_37`: every `C₄`-free simple planar
     orientation (unrestricted intersecting directed `C₃`'s, zero 4CT) obeys `|E(G[S])| ≤ (15/7)|S|`
     and `HasFracAcyclicCover _ (84 / 37)` (`< 7 / 3`).
   - `diamondFree_planar_edge_density` & `diamondFree_noDirC4_planar_vecChiF_le_30_13`: every
     diamond-free `C₄`-directed-cycle-free simple planar orientation (zero 4CT) obeys
     `|E(G[S])| ≤ (12/5)|S|` and `HasFracAcyclicCover _ (30 / 13)` (`< 7 / 3`).
2. **Theorem A.2 (Borodin 60-Palette Augmentation & Continuous `MAD < 36 / 7` Bound):**
   - `planar_maxDeg_le_five_vecChiF_le_twelve_fifths`: 60-palette third-color sink/source
     augmentation proves `HasFracAcyclicCover _ (12 / 5)` for every oriented graph with a
     dir-acyclic 5-coloring and `Δ(D) ≤ 5`.
   - `planar_maxInducedDAG_ge_two_fifths_plus`: on every simple planar orientation on `n ≥ 3`
     vertices with a dir-acyclic 5-coloring, proves `2 * n + 1 ≤ 5 * |A|` for some acyclic `A`.
   - `mad_lt_36_7_vecChiF_le`: continuous parameterization `HasFracAcyclicCover _ (210 / (120 - 7*d))`
     (`< 5 / 2`) for any crossing-edge `MAD ≤ d < 36 / 7`, with immediate corollaries:
     `diamondFree_planar_vecChiF_le_175_72` (`≤ 175 / 72`, even WITH directed `C₄`'s) and
     `planar_order_le_13_vecChiF_le_455_183` (`≤ 455 / 183` on all simple planar orientations `n ≤ 13`).
3. **Theorem A.3 (`C₄`-Free Planar Vertex-Disjoint Directed `C₃`'s `vecChi ≤ 2` + `ES-QK`):**
   - `c4Free_planar_vertexDisjoint_dirC3_vecChi_le_two`: every `C₄`-free simple planar orientation
     with pairwise vertex-disjoint directed `C₃`'s (distance `≥ 1`) has an integral acyclic
     2-coloring (zero 4CT, zero Borodin), with immediate `ES-QK` export
     `c4Free_planar_vertexDisjoint_dirC3_es_qk`.
-/

namespace DATG.Targets.NL.HereditaryAndC4Free

open DATG.Core.PlanarDuality
open DATG.Core.HoleRotation
open DATG.Core.DirectedTreewidth
open DATG.Core.DPCG
open DATG.Core.TotalUnimodularity
open DATG.Targets.NL.ThreeColorPlanar
open DATG.Targets.NL.PartialFourTrees
open DATG.Targets.ES.MarkedAsym
open scoped BigOperators Classical

/-! ## Section 1: Theorem A.1(1) — Hereditary-Density Layer Capacity & `m`-Color Palette Bound -/

section HereditaryPalette

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Build an oriented planar simple submap keeping only forward darts satisfying `keep`,
using `CombMap.deleteEdgeSet_planar_submap`. -/
private lemma exists_submap_of_edgePred_local (M : OrientedCombMap D)
    (keep : M.FwdDarts → Prop) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) :
    ∃ (S : Finset D) (M' : OrientedCombMap {d : D // d ∈ S}),
      M'.IsPlanarMap ∧ M'.IsSimpleMap ∧
      (∀ x : {d : D // d ∈ S}, M'.dir x = M.dir x.1) ∧
      (∀ x : {d : D // d ∈ S}, (M'.α x).1 = M.α x.1) ∧
      (∀ x y : {d : D // d ∈ S}, M'.vertOf x = M'.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1) ∧
      (∀ e : M.FwdDarts, e.1 ∈ S ↔ keep e) ∧
      (∀ d ∈ S, M.α d ∈ S) := by
  let keepD : D → Prop := fun d =>
    if h : M.dir d = true then keep ⟨d, h⟩
    else keep ⟨M.α d, by rw [M.dir_α, Bool.eq_false_iff.mpr h]; rfl⟩
  have hkeepD_α : ∀ d : D, keepD (M.α d) ↔ keepD d := by
    intro d
    dsimp only [keepD]
    by_cases hd : M.dir d = true
    · have hαd : M.dir (M.α d) ≠ true := by rw [M.dir_α, hd]; decide
      simp only [dite_eq_left hd, dite_eq_right hαd, M.α_invol]
    · have hαd : M.dir (M.α d) = true := by rw [M.dir_α, Bool.eq_false_iff.mpr hd]; rfl
      simp only [dite_eq_right hd, dite_eq_left hαd]
  let delSet : Finset D := Finset.univ.filter fun d => ¬ keepD d
  have hdel_α : ∀ d ∈ delSet, M.α d ∈ delSet := fun d hd => by
    simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rwa [hkeepD_α]
  obtain ⟨M0, hP0, hV0, hα0⟩ :=
    CombMap.deleteEdgeSet_planar_submap delSet.card M.toCombMap delSet rfl hdel_α hP
  let S : Finset D := delSetᶜ
  let eqv : {d : D // d ∈ S} ≃ {d : D // d ∉ delSet} :=
    { toFun := fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩
      invFun := fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let M' : OrientedCombMap {d : D // d ∈ S} :=
    { α := eqv.trans (M0.α.trans eqv.symm)
      σ := eqv.trans (M0.σ.trans eqv.symm)
      α_invol := fun x => Subtype.ext (by
        change (M0.α (M0.α (eqv x))).1 = x.1; rw [M0.α_invol]; rfl)
      α_ne := fun x h => by
        have hval : (M0.α (eqv x)).1 = x.1 := congrArg Subtype.val h
        exact M0.α_ne (eqv x) (Subtype.ext hval)
      dir := fun x => M.dir x.1
      dir_α := fun x => by
        change M.dir (M0.α (eqv x)).1 = !M.dir x.1
        rw [hα0 (eqv x)]; exact M.dir_α x.1 }
  have hα' : ∀ x : {d : D // d ∈ S}, (M'.α x).1 = M.α x.1 := fun x => hα0 (eqv x)
  have hV' : ∀ x y : {d : D // d ∈ S}, M'.vertOf x = M'.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1 := by
    intro x y
    have hsc : M'.σ.SameCycle x y ↔ M0.σ.SameCycle (eqv x) (eqv y) := by
      have hpow : ∀ (m : ℤ) (z : {d : D // d ∈ S}), (M'.σ ^ m) z = eqv.symm ((M0.σ ^ m) (eqv z)) := by
        intro m z
        induction m using Int.induction_on generalizing z with
        | zero => simp
        | succ r ihr =>
          rw [zpow_add, zpow_one, Equiv.Perm.mul_apply,
            show M'.σ z = eqv.symm (M0.σ (eqv z)) from rfl, ihr, eqv.apply_symm_apply]
          simp [zpow_add, Equiv.Perm.mul_apply]
        | pred r ihr =>
          have hinv : ∀ w, M'.σ⁻¹ w = eqv.symm (M0.σ⁻¹ (eqv w)) := fun w =>
            M'.σ.injective (by
              have h1 : M'.σ (M'.σ⁻¹ w) = w := M'.σ.apply_symm_apply w
              have h2 : M'.σ (eqv.symm (M0.σ⁻¹ (eqv w))) = w := by
                change eqv.symm (M0.σ (eqv (eqv.symm (M0.σ⁻¹ (eqv w))))) = w; simp
              exact h1.trans h2.symm)
          simp only [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
          rw [hinv, ihr, eqv.apply_symm_apply]
      constructor <;> rintro ⟨m, hm⟩
      · exact ⟨m, by have := congrArg eqv hm; rw [hpow m x, eqv.apply_symm_apply] at this; exact this⟩
      · exact ⟨m, by rw [hpow m x, hm, eqv.symm_apply_apply]⟩
    rw [CombMap.vertOf, CombMap.vertOf, orbitOf_eq_iff, hsc, ← orbitOf_eq_iff]
    exact hV0 (eqv x) (eqv y)
  have hP' : M'.IsPlanarMap := by
    have hVn : M'.numVertices = M0.numVertices := numOrbits_conj_equiv eqv.symm M0.σ
    have hEn : M'.numEdges = M0.numEdges := numOrbits_conj_equiv eqv.symm M0.α
    have hφ : M'.φ = eqv.trans (M0.φ.trans eqv.symm) := by
      ext z
      have hinv : M'.σ⁻¹ = eqv.trans (M0.σ⁻¹.trans eqv.symm) :=
        (eq_inv_of_mul_eq_one_right (by ext w; simp [M'])).symm
      change (M'.σ⁻¹ (M'.α z)).1 = (M0.φ (eqv z)).1
      rw [hinv]; rfl
    have hFn : M'.numFaces = M0.numFaces := by
      unfold CombMap.numFaces; rw [hφ]; exact numOrbits_conj_equiv eqv.symm M0.φ
    have hCn : M'.numComps = M0.numComps := Fintype.card_congr
      { toFun := Quotient.lift (fun x => M0.compOf (eqv x)) fun x y h => M0.compOf_eq_iff.mpr (by
          induction h with
          | rel u v huv => rcases huv with rfl | rfl; exact M0.compRel_σ _; exact M0.compRel_α _
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
        invFun := Quotient.lift (fun x => M'.compOf (eqv.symm x)) fun x y h => M'.compOf_eq_iff.mpr (by
          induction h with
          | rel u v huv =>
            rcases huv with rfl | rfl
            · have : eqv.symm (M0.σ u) = M'.σ (eqv.symm u) := by simp [M']
              rw [this]; exact M'.compRel_σ _
            · have : eqv.symm (M0.α u) = M'.α (eqv.symm u) := by simp [M']
              rw [this]; exact M'.compRel_α _
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
        left_inv := fun c => by obtain ⟨x, rfl⟩ := M'.compOf_surjective c; rfl
        right_inv := fun c => by obtain ⟨x, rfl⟩ := M0.compOf_surjective c; rfl }
    unfold CombMap.IsPlanarMap CombMap.eulerChar at hP0 ⊢
    rw [hVn, hEn, hFn, hCn]; exact hP0
  have hS' : M'.IsSimpleMap :=
    ⟨fun x h => hS.1 x.1 (by rw [← hα' x]; exact (hV' x (M'.α x)).mp h),
     fun x y h1 h2 => Subtype.ext (hS.2 x.1 y.1 ((hV' x y).mp h1) (by
        rw [← hα' x, ← hα' y]; exact (hV' (M'.α x) (M'.α y)).mp h2))⟩
  refine ⟨S, M', hP', hS', fun _ => rfl, hα', hV', fun e => ?_, fun d hd => ?_⟩
  · simp only [S, Finset.mem_compl, delSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not, keepD]
    rw [dite_eq_left e.2]
  · simp only [S, Finset.mem_compl, delSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hd ⊢
    exact (hkeepD_α d).mpr hd

/-- Lift a simple dicycle in a component of a submap back to `M`. -/
private lemma isSimpleDicycle_lift_compSub_local (M : OrientedCombMap D)
    (S : Finset D) (M' : OrientedCombMap {d : D // d ∈ S})
    (hdir' : ∀ x, M'.dir x = M.dir x.1)
    (hα' : ∀ x, (M'.α x).1 = M.α x.1)
    (hveq' : ∀ x y, M'.vertOf x = M'.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1)
    (c : M'.Comp) {Cc : Finset (compSubOriented M' c).FwdDarts}
    (hCc : (compSubOriented M' c).IsSimpleDicycle Cc) :
    let lift : (compSubOriented M' c).FwdDarts → M.FwdDarts :=
      fun e => ⟨e.1.1.1, by rw [← hdir']; exact e.2⟩
    M.IsSimpleDicycle (Cc.image lift) ∧ (Cc.image lift).card = Cc.card := by
  let Mc := compSubOriented M' c
  let lift : Mc.FwdDarts → M.FwdDarts := fun e => ⟨e.1.1.1, by rw [← hdir']; exact e.2⟩
  have hlift_inj : Function.Injective lift := fun e₁ e₂ h =>
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun a : M.FwdDarts => a.1) h)))
  have hVc : ∀ x y : {d : {d : D // d ∈ S} // M'.compOf d = c},
      Mc.vertOf x = Mc.vertOf y ↔ M.vertOf x.1.1 = M.vertOf y.1.1 := fun x y =>
    (M'.toCombMap.compSub_vertOf_eq_iff c x y).trans (hveq' x.1 y.1)
  let projC : Mc.Vertex → M.Vertex := Quotient.lift (fun x => M.vertOf x.1.1)
    (fun x y hsc => (hVc x y).mp (orbitOf_eq_iff.mpr hsc))
  have hproj_inj : Function.Injective projC := fun v₁ v₂ h => by
    obtain ⟨x, rfl⟩ := orbitOf_surjective Mc.σ v₁
    obtain ⟨y, rfl⟩ := orbitOf_surjective Mc.σ v₂
    exact (hVc x y).mpr h
  have hsrc : ∀ e : Mc.FwdDarts, M.src (lift e) = projC (Mc.src e) := fun _ => rfl
  have htgt : ∀ e : Mc.FwdDarts, M.tgt (lift e) = projC (Mc.tgt e) := fun e => by
    change M.vertOf (M.α e.1.1.1) = M.vertOf (M'.α e.1.1).1
    rw [hα']
  have hout_eq : ∀ (A : Finset Mc.FwdDarts) (v : M.Vertex),
      M.outDegC (A.image lift) v = if hv : ∃ w : Mc.Vertex, projC w = v then Mc.outDegC A hv.choose else 0 := by
    intro A v
    unfold OrientedCombMap.outDegC
    split_ifs with hv
    · refine (Finset.card_bij (fun e _ => lift e)
        (fun e he => by
          obtain ⟨heA, hs⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heA, rfl⟩, by rw [hsrc, hs, hv.choose_spec]⟩)
        (fun _ _ _ _ h => hlift_inj h)
        (fun e' he' => by
          obtain ⟨hm, hs⟩ := Finset.mem_filter.mp he'
          obtain ⟨e, heA, rfl⟩ := Finset.mem_image.mp hm
          refine ⟨e, Finset.mem_filter.mpr ⟨heA, hproj_inj ?_⟩, rfl⟩
          rw [← hsrc, hs, hv.choose_spec])).symm
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e' he' hs
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp he'
      exact hv ⟨Mc.src e, (hsrc e).symm.trans hs⟩
  have hin_eq : ∀ (A : Finset Mc.FwdDarts) (v : M.Vertex),
      M.inDegC (A.image lift) v = if hv : ∃ w : Mc.Vertex, projC w = v then Mc.inDegC A hv.choose else 0 := by
    intro A v
    unfold OrientedCombMap.inDegC
    split_ifs with hv
    · refine (Finset.card_bij (fun e _ => lift e)
        (fun e he => by
          obtain ⟨heA, ht⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heA, rfl⟩, by rw [htgt, ht, hv.choose_spec]⟩)
        (fun _ _ _ _ h => hlift_inj h)
        (fun e' he' => by
          obtain ⟨hm, ht⟩ := Finset.mem_filter.mp he'
          obtain ⟨e, heA, rfl⟩ := Finset.mem_image.mp hm
          refine ⟨e, Finset.mem_filter.mpr ⟨heA, hproj_inj ?_⟩, rfl⟩
          rw [← htgt, ht, hv.choose_spec])).symm
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e' he' ht
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp he'
      exact hv ⟨Mc.tgt e, (htgt e).symm.trans ht⟩
  refine ⟨⟨⟨hCc.1.1.image lift, fun v => ?_⟩, fun v => ?_, ?_⟩,
    Finset.card_image_of_injective Cc hlift_inj⟩
  · rw [hout_eq, hin_eq]; split_ifs with hv
    · exact hCc.1.2 hv.choose
    · rfl
  · rw [hout_eq]; split_ifs with hv
    · exact hCc.2.1 hv.choose
    · exact Nat.zero_le 1
  · intro C' hC'sub hC'dc
    let A : Finset Mc.FwdDarts := Cc.filter fun e => lift e ∈ C'
    have hA_img : A.image lift = C' := by
      ext e'; simp only [Finset.mem_image, A, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨_, hm⟩, rfl⟩; exact hm
      · intro hm
        obtain ⟨e, heCc, rfl⟩ := Finset.mem_image.mp (hC'sub hm)
        exact ⟨e, ⟨heCc, hm⟩, rfl⟩
    have hA_ne : A.Nonempty := by
      obtain ⟨e', he'⟩ := hC'dc.1
      obtain ⟨e, heCc, rfl⟩ := Finset.mem_image.mp (hC'sub he')
      exact ⟨e, Finset.mem_filter.mpr ⟨heCc, he'⟩⟩
    have hA_bal : ∀ w : Mc.Vertex, Mc.outDegC A w = Mc.inDegC A w := by
      intro w
      have hbal := hC'dc.2 (projC w)
      rw [← hA_img, hout_eq, hin_eq] at hbal
      have hex : ∃ u : Mc.Vertex, projC u = projC w := ⟨w, rfl⟩
      rw [dite_eq_left hex, dite_eq_left hex] at hbal
      rwa [hproj_inj hex.choose_spec] at hbal
    have hA_eq : A = Cc := hCc.2.2 A (Finset.filter_subset _ _) ⟨hA_ne, hA_bal⟩
    rw [← hA_img, hA_eq]

/-- Hitting every componentwise feedback arc set `Fc c` by `X` makes `U \ X` acyclic in `toDigraph`. -/
private lemma exists_fas_hit_of_not_acyclic_local (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    (S : Finset D) (M' : OrientedCombMap {d : D // d ∈ S})
    (hdir' : ∀ x, M'.dir x = M.dir x.1)
    (hα' : ∀ x, (M'.α x).1 = M.α x.1)
    (hveq' : ∀ x y, M'.vertOf x = M'.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1)
    (U : Finset M.Vertex)
    (hkeep : ∀ e : M.FwdDarts, M.src e ∈ U → M.tgt e ∈ U → e.1 ∈ S)
    (Fc : ∀ c : M'.Comp, Finset (compSubOriented M' c).FwdDarts)
    (hFc : ∀ c : M'.Comp, (compSubOriented M' c).IsFeedbackArcSet (Fc c))
    (X : Finset M.Vertex)
    (hX : ∀ c : M'.Comp, ∀ e ∈ Fc c, M.vertOf e.1.1.1 ∈ X ∨ M.vertOf (M.α e.1.1.1) ∈ X) :
    (toDigraph M hS).IsAcyclic (U \ X) := by
  let Dm := toDigraph M hS
  intro v hcyc
  have hwalk : ∀ {a b : M.Vertex}, Relation.TransGen (Dm.stepIn (U \ X)) a b →
      ∃ (l : List M.FwdDarts) (hlne : l ≠ []),
        (∀ e ∈ l, M.src e ∈ U \ X ∧ M.tgt e ∈ U \ X) ∧
        (∀ i : ℕ, (hi : i + 1 < l.length) → M.tgt l[i] = M.src l[i + 1]) ∧
        M.src (l.head hlne) = a ∧ M.tgt (l.getLast hlne) = b := by
    intro a b htr
    induction htr with
    | single hab =>
      obtain ⟨ha, hb, e, hs, ht⟩ := hab
      refine ⟨[e], by simp, fun e' he' => by simp at he'; subst he'; exact ⟨hs.symm ▸ ha, ht.symm ▸ hb⟩,
        fun i hi => by simp at hi, by simpa using hs, by simpa using ht⟩
    | @tail b c _ hbc ih =>
      obtain ⟨l, hlne, hmem, hchain, hhd, hlast⟩ := ih
      obtain ⟨hb, hc, e, hs, ht⟩ := hbc
      refine ⟨l ++ [e], by simp,
        fun e' he' => by
          rcases List.mem_append.mp he' with h1 | h2
          · exact hmem e' h1
          · simp at h2; subst h2; exact ⟨hs.symm ▸ hb, ht.symm ▸ hc⟩,
        fun i hi => by
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < l.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hchain i hlt
          · have hi_eq : i + 1 = l.length := by omega
            have h1 : (l ++ [e])[i] = l.getLast hlne := by
              rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
              congr 1; omega
            have h2 : (l ++ [e])[i + 1] = e := by simp [hi_eq]
            rw [h1, h2, hlast, hs],
        by rw [List.head_append_of_ne_nil hlne, hhd],
        by simp [ht]⟩
  obtain ⟨l, hlne, hmem, hchain, hhd, hlast⟩ := hwalk hcyc
  let liftE (e : M.FwdDarts) (he : e ∈ l) : M'.FwdDarts :=
    ⟨⟨e.1, hkeep e (Finset.mem_sdiff.mp (hmem e he).1).1 (Finset.mem_sdiff.mp (hmem e he).2).1⟩,
      by rw [hdir']; exact e.2⟩
  let len := l.length
  have hlen_pos : 0 < len := List.length_pos_of_ne_nil hlne
  let cycE : Fin len → M'.FwdDarts := fun i => liftE (l[i.1]'i.2) (List.getElem_mem i.2)
  have hcyc_step : ∀ i : Fin len,
      M'.tgt (cycE i) = M'.src (cycE ⟨(i.1 + 1) % len, Nat.mod_lt _ hlen_pos⟩) := by
    intro i
    change M'.vertOf (M'.α (cycE i).1) = M'.vertOf (cycE ⟨(i.1 + 1) % len, Nat.mod_lt _ hlen_pos⟩).1
    rw [hveq', hα']
    by_cases hlt : i.1 + 1 < len
    · have hm : (i.1 + 1) % len = i.1 + 1 := Nat.mod_eq_of_lt hlt
      simpa [cycE, liftE, OrientedCombMap.tgt, OrientedCombMap.src, hm] using hchain i.1 hlt
    · have heq : i.1 + 1 = len := by omega
      have hm : (i.1 + 1) % len = 0 := by rw [heq, Nat.mod_self]
      have h1 : M.tgt l[i.1] = v := by
        have : l[i.1] = l.getLast hlne := by rw [List.getLast_eq_getElem]; congr 1; omega
        rw [this, hlast]
      have h2 : M.src l[0] = v := by rw [← List.head_eq_getElem_zero hlne, hhd]
      simpa [cycE, liftE, OrientedCombMap.tgt, OrientedCombMap.src, hm] using h1.trans h2.symm
  let c₀ : M'.Comp := M'.compOf (cycE ⟨0, hlen_pos⟩).1
  have hall_c0 : ∀ i : Fin len, M'.compOf (cycE i).1 = c₀ := by
    intro i
    obtain ⟨r, hr⟩ := i
    induction r with
    | zero => rfl
    | succ r ihr =>
      have hprev := ihr (by omega)
      have hs := hcyc_step ⟨r, by omega⟩
      have hm : (r + 1) % len = r + 1 := Nat.mod_eq_of_lt hr
      have hveq : M'.vertOf (M'.α (cycE ⟨r, by omega⟩).1) = M'.vertOf (cycE ⟨r + 1, hr⟩).1 := by
        simpa [OrientedCombMap.tgt, OrientedCombMap.src, hm] using hs
      have hc1 : M'.compOf (M'.α (cycE ⟨r, by omega⟩).1) = M'.compOf (cycE ⟨r + 1, hr⟩).1 :=
        M'.compOf_eq_iff.mpr (M'.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp hveq))
      rw [← hc1, M'.compOf_α, hprev]
  let Mc := compSubOriented M' c₀
  let cycC : Fin len → Mc.FwdDarts := fun i => ⟨⟨(cycE i).1, hall_c0 i⟩, (cycE i).2⟩
  have hcycC_step : ∀ i : Fin len,
      Mc.tgt (cycC i) = Mc.src (cycC ⟨(i.1 + 1) % len, Nat.mod_lt _ hlen_pos⟩) := fun i => by
    have hs := hcyc_step i
    change M'.vertOf (M'.α (cycE i).1) = M'.vertOf (cycE ⟨(i.1 + 1) % len, Nat.mod_lt _ hlen_pos⟩).1 at hs
    exact (M'.toCombMap.compSub_vertOf_eq_iff c₀ _ _).mpr hs
  have hex_simple : ∃ (m : ℕ) (f : Fin m → Mc.FwdDarts) (hm1 : 1 ≤ m),
      (∀ i, ∃ j : Fin len, f i = cycC j) ∧
      (∀ i : Fin m, Mc.tgt (f i) = Mc.src (f ⟨(i.1 + 1) % m, Nat.mod_lt _ hm1⟩)) ∧
      Function.Injective (fun i : Fin m => Mc.src (f i)) := by
    let P : ℕ → Prop := fun m => ∃ (hm1 : 1 ≤ m) (f : Fin m → Mc.FwdDarts),
      (∀ i, ∃ j : Fin len, f i = cycC j) ∧
      (∀ i : Fin m, Mc.tgt (f i) = Mc.src (f ⟨(i.1 + 1) % m, Nat.mod_lt _ hm1⟩))
    have hPex : ∃ m, P m := ⟨len, hlen_pos, cycC, fun i => ⟨i, rfl⟩, hcycC_step⟩
    let m := Nat.find hPex
    obtain ⟨hm1, f, hfsub, hfstep⟩ := Nat.find_spec hPex
    refine ⟨m, f, hm1, hfsub, hfstep, ?_⟩
    have hno_lt : ∀ i j : Fin m, i.1 < j.1 → Mc.src (f i) ≠ Mc.src (f j) := by
      intro i j hlt hij
      let m' := j.1 - i.1
      have hm'_pos : 1 ≤ m' := by omega
      let f' : Fin m' → Mc.FwdDarts := fun r => f ⟨i.1 + r.1, by omega⟩
      have hf'_step : ∀ r : Fin m', Mc.tgt (f' r) = Mc.src (f' ⟨(r.1 + 1) % m', Nat.mod_lt _ hm'_pos⟩) := by
        intro r
        by_cases hlast' : r.1 + 1 = m'
        · have hmod : (r.1 + 1) % m' = 0 := by rw [hlast', Nat.mod_self]
          have hstep_f := hfstep ⟨i.1 + r.1, by omega⟩
          have hidx1 : (⟨(i.1 + r.1 + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = j :=
            Fin.ext (by dsimp only; rw [show i.1 + r.1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2])
          have hidx2 : (⟨(r.1 + 1) % m', Nat.mod_lt _ hm'_pos⟩ : Fin m') = ⟨0, hm'_pos⟩ := Fin.ext hmod
          rw [hidx2]; dsimp only [f']; rw [hstep_f, hidx1, ← hij]; congr 1
        · have hmod : (r.1 + 1) % m' = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hstep_f := hfstep ⟨i.1 + r.1, by omega⟩
          have hidx1 : (⟨(i.1 + r.1 + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = ⟨i.1 + (r.1 + 1), by omega⟩ :=
            Fin.ext (by dsimp only; rw [show i.1 + r.1 + 1 = i.1 + (r.1 + 1) by omega, Nat.mod_eq_of_lt (by omega)])
          have hidx2 : (⟨(r.1 + 1) % m', Nat.mod_lt _ hm'_pos⟩ : Fin m') = ⟨r.1 + 1, by omega⟩ := Fin.ext hmod
          rw [hidx2]; dsimp only [f']; rw [hstep_f, hidx1]
      exact Nat.find_min hPex (by omega : m' < m) ⟨hm'_pos, f', fun r => hfsub ⟨i.1 + r.1, by omega⟩, hf'_step⟩
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | he | hgt
    · exact absurd hij (hno_lt i j hlt)
    · exact Fin.ext he
    · exact absurd hij.symm (hno_lt j i hgt)
  obtain ⟨m, f, hm1, hfsub, hfstep, hfinj⟩ := hex_simple
  let Cf : Finset Mc.FwdDarts := Finset.univ.image f
  have hf_inj : Function.Injective f := fun i j h => hfinj (congrArg Mc.src h)
  have hCf_dc : Mc.IsDicycle Cf := by
    refine ⟨⟨f ⟨0, hm1⟩, Finset.mem_image.mpr ⟨⟨0, hm1⟩, Finset.mem_univ _, rfl⟩⟩, fun w => ?_⟩
    unfold OrientedCombMap.outDegC OrientedCombMap.inDegC
    have hprev_next : ∀ i : Fin m, (⟨((i.1 + m - 1) % m + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = i := fun i =>
      Fin.ext (by
        dsimp only
        by_cases h0 : i.1 = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel hm1, Nat.mod_self]
        · rw [show i.1 + m - 1 = (i.1 - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.1 - 1 < m), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2])
    refine Finset.card_bij
      (fun a ha => f ⟨((Finset.mem_image.mp (Finset.mem_filter.mp ha).1).choose.1 + m - 1) % m, Nat.mod_lt _ hm1⟩)
      (fun a ha => by
        obtain ⟨haC, hsrc⟩ := Finset.mem_filter.mp ha
        have hspec := (Finset.mem_image.mp haC).choose_spec
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
        rw [hfstep, hprev_next, hspec.2, hsrc])
      (fun a₁ ha₁ a₂ ha₂ heq => by
        have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp ha₁).1).choose_spec
        have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp ha₂).1).choose_spec
        have hieq := hf_inj heq
        have hceq : (Finset.mem_image.mp (Finset.mem_filter.mp ha₁).1).choose =
            (Finset.mem_image.mp (Finset.mem_filter.mp ha₂).1).choose := by
          rw [← hprev_next (Finset.mem_image.mp (Finset.mem_filter.mp ha₁).1).choose,
            ← hprev_next (Finset.mem_image.mp (Finset.mem_filter.mp ha₂).1).choose]
          exact Fin.ext (by have hv := congrArg Fin.val hieq; dsimp only at hv; rw [hv])
        rw [← h1.2, ← h2.2, hceq])
      (fun b hb => by
        obtain ⟨hbC, htgt⟩ := Finset.mem_filter.mp hb
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hbC
        let j : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ hm1⟩
        have ha_mem : f j ∈ Cf.filter (fun a => Mc.src a = w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, (hfstep i).symm.trans htgt⟩
        refine ⟨f j, ha_mem, ?_⟩
        have hch : (Finset.mem_image.mp (Finset.mem_filter.mp ha_mem).1).choose = j :=
          hf_inj (Finset.mem_image.mp (Finset.mem_filter.mp ha_mem).1).choose_spec.2
        rw [hch]; congr 1; apply Fin.ext; dsimp only [j]
        by_cases hlast' : i.1 + 1 = m
        · rw [hlast', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < m), show i.1 + 1 + m - 1 = i.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
  obtain ⟨γ, hγsub, hγsimple⟩ := Mc.exists_simple_dicycle_subset hCf_dc
  obtain ⟨eHit, heHit⟩ := hFc c₀ γ hγsimple
  rcases Finset.mem_inter.mp heHit with ⟨heF, heγ⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hγsub heγ)
  obtain ⟨j, hj⟩ := hfsub i
  have hmem_l := hmem (l[j.1]'j.2) (List.getElem_mem j.2)
  have hXhit := hX c₀ (f i) heF
  rw [hj] at hXhit
  rcases hXhit with h1 | h2
  · exact (Finset.mem_sdiff.mp hmem_l.1).2 h1
  · exact (Finset.mem_sdiff.mp hmem_l.2).2 h2

/-- **Discrete Hereditary-Density Layer Capacity (`∑ min(w(u), w(v)) ≤ α * ∑ w(v)`):**
If every vertex subset `S ⊆ M.Vertex` induces at most `α * |S|` edges, then for every nonnegative
integer weight `wN : M.Vertex → ℕ`, the edge-minimum sum is at most `α * ∑ v, wN v`. -/
theorem hereditary_density_layer_capacity (M : OrientedCombMap D)
    {α : ℝ} (_hα : 0 ≤ α)
    (hdens : ∀ S : Finset M.Vertex,
      ((Finset.univ.filter fun e : M.FwdDarts => M.src e ∈ S ∧ M.tgt e ∈ S).card : ℝ) ≤
        α * (S.card : ℝ))
    (wN : M.Vertex → ℕ) :
    (∑ e : M.FwdDarts, ((min (wN (M.src e)) (wN (M.tgt e)) : ℕ) : ℝ)) ≤
      α * ∑ v : M.Vertex, (wN v : ℝ) := by
  let W : ℕ := Finset.univ.sup wN
  have hval_layer : ∀ n : ℕ, n ≤ W →
      (∑ t ∈ Finset.Icc 1 W, if t ≤ n then (1 : ℝ) else 0) = (n : ℝ) := by
    intro n hn
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.Icc 1 W).filter (fun t => t ≤ n) = Finset.Icc 1 n := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Nat.card_Icc]; norm_cast
  have hmin_layer : ∀ e : M.FwdDarts,
      ((min (wN (M.src e)) (wN (M.tgt e)) : ℕ) : ℝ) =
        ∑ t ∈ Finset.Icc 1 W, if t ≤ wN (M.src e) ∧ t ≤ wN (M.tgt e) then (1 : ℝ) else 0 := by
    intro e
    have hle : min (wN (M.src e)) (wN (M.tgt e)) ≤ W :=
      (min_le_left _ _).trans (Finset.le_sup (Finset.mem_univ (M.src e)))
    rw [← hval_layer _ hle]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp
  calc ∑ e : M.FwdDarts, ((min (wN (M.src e)) (wN (M.tgt e)) : ℕ) : ℝ)
      = ∑ e : M.FwdDarts, ∑ t ∈ Finset.Icc 1 W,
          if t ≤ wN (M.src e) ∧ t ≤ wN (M.tgt e) then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun e _ => hmin_layer e
    _ = ∑ t ∈ Finset.Icc 1 W, ∑ e : M.FwdDarts,
          if t ≤ wN (M.src e) ∧ t ≤ wN (M.tgt e) then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ t ∈ Finset.Icc 1 W, α * ∑ v : M.Vertex, if t ≤ wN v then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun t _ => ?_
          let St : Finset M.Vertex := Finset.univ.filter fun v => t ≤ wN v
          have hL : (∑ e : M.FwdDarts, if t ≤ wN (M.src e) ∧ t ≤ wN (M.tgt e) then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun e : M.FwdDarts => M.src e ∈ St ∧ M.tgt e ∈ St).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext e; simp [St]
          have hR : (∑ v : M.Vertex, if t ≤ wN v then (1 : ℝ) else 0) = (St.card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hL, hR]; exact hdens St
    _ = α * ∑ t ∈ Finset.Icc 1 W, ∑ v : M.Vertex, if t ≤ wN v then (1 : ℝ) else 0 :=
          (Finset.mul_sum ..).symm
    _ = α * ∑ v : M.Vertex, ∑ t ∈ Finset.Icc 1 W, if t ≤ wN v then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
    _ = α * ∑ v : M.Vertex, (wN v : ℝ) := by
          congr 1; exact Finset.sum_congr rfl fun v _ =>
            hval_layer _ (Finset.le_sup (Finset.mem_univ v))

/-- **Theorem A.1(1a) — Hereditary-Density Weighted `m`-Color Palette Bound:**
Upgrades `ThreeColorPlanar.planar_mColor_palette_weighted_bound` from slope `3` to ANY
hereditary edge-density slope `α > 0`: for every simple planar oriented combinatorial map `M`
with hereditary edge density `≤ α`, proper `m`-coloring (`m ≥ 2`), and bichromatic simple directed
cycle girth `≥ g ≥ 1`, every nonnegative weight `w` has an induced DAG of weight at least
`((m - 1) - α / g) / C(m, 2) * ∑ v, w v`. -/
theorem hereditary_density_mColor_palette_weighted_bound (M : OrientedCombMap D)
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {α : ℝ} (hα : 0 ≤ α)
    (hdens : ∀ S : Finset M.Vertex,
      ((Finset.univ.filter fun e : M.FwdDarts => M.src e ∈ S ∧ M.tgt e ∈ S).card : ℝ) ≤
        α * (S.card : ℝ))
    {m g : ℕ} (hm : 2 ≤ m) (hg : 1 ≤ g)
    (col : M.Vertex → Fin m)
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e))
    (hgirth : ∀ (i j : Fin m) (C : Finset M.FwdDarts),
      M.IsSimpleDicycle C →
      (∀ e ∈ C, (col (M.src e) = i ∨ col (M.src e) = j) ∧
        (col (M.tgt e) = i ∨ col (M.tgt e) = j)) →
      g ≤ C.card)
    (w : M.Vertex → ℝ) (hw : ∀ v : M.Vertex, 0 ≤ w v) :
    ∃ A : Finset M.Vertex, (toDigraph M hS).IsAcyclic A ∧
      (((m : ℝ) - 1) - α / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ) * (∑ v : M.Vertex, w v) ≤
        ∑ v ∈ A, w v := by
  let Dm := toDigraph M hS
  let Acyc : Finset (Finset M.Vertex) := Finset.univ.filter Dm.IsAcyclic
  have hAcyc_ne : Acyc.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Dm.isAcyclic_empty⟩⟩
  let a : ℝ := Acyc.sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
  obtain ⟨Aopt, hAopt_mem, hAopt_eq⟩ := Finset.exists_mem_eq_sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
  have hAopt_acyc : Dm.IsAcyclic Aopt := (Finset.mem_filter.mp hAopt_mem).2
  have hle_a : ∀ X : Finset M.Vertex, Dm.IsAcyclic X → ∑ v ∈ X, w v ≤ a := fun X hX =>
    Finset.le_sup' (fun X => ∑ v ∈ X, w v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩)
  let W : ℝ := ∑ v : M.Vertex, w v
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun v _ => hw v
  have ha_nn : 0 ≤ a := by
    have h0 := hle_a ∅ Dm.isAcyclic_empty; simp at h0; exact h0
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hch_pos : 0 < m.choose 2 := Nat.choose_pos hm
  have hchR_pos : (0 : ℝ) < ((m.choose 2 : ℕ) : ℝ) := by exact_mod_cast hch_pos
  by_cases hnum_pos : 0 < ((m : ℝ) - 1) * (g : ℝ) - α
  swap
  · push Not at hnum_pos
    refine ⟨Aopt, hAopt_acyc, ?_⟩
    rw [← hAopt_eq]
    have h1 : ((m : ℝ) - 1) - α / (g : ℝ) ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hg_pos]; linarith
    have h2 : (((m : ℝ) - 1) - α / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg h1 hchR_pos.le
    exact (mul_nonpos_of_nonpos_of_nonneg h2 hW_nn).trans ha_nn
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2
  have hpairs_card : pairs.card = m.choose 2 := by
    rw [show m.choose 2 = ((Finset.univ : Finset (Fin m)).powersetCard 2).card by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin m)))
      (fun p hp => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hp).2)⟩)
      (fun p₁ h1 p₂ h2 heq => by
        have hlt1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp h1).2
        have hlt2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp h2).2
        have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ by simp
        have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1a | h1b <;> rcases hm2 with h2a | h2b
        · exact absurd (h1a.trans h2a.symm) (ne_of_lt hlt1)
        · exact Prod.ext h1a h2b
        · exfalso; rw [h1b, h2a] at hlt1; exact lt_asymm hlt1 hlt2
        · exact absurd (h1b.trans h2b.symm) (ne_of_lt hlt1))
      (fun s hs => by
        obtain ⟨_, hsc⟩ := Finset.mem_powersetCard.mp hs
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hsc
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm y x⟩)
  have hdeg_pair : ∀ c : Fin m, (pairs.filter fun p => p.1 = c ∨ p.2 = c).card = m - 1 := by
    intro c
    have her : ((Finset.univ : Finset (Fin m)).erase c).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
    rw [← her]
    refine Finset.card_bij (fun p _ => if p.1 = c then p.2 else p.1)
      (fun p hp => by
        obtain ⟨hp_p, _⟩ := Finset.mem_filter.mp hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp_p).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        split_ifs with h1
        · exact (ne_of_lt (h1 ▸ hlt)).symm
        · exact h1)
      (fun p₁ h1 p₂ h2 heq => by
        obtain ⟨h1p, h1c⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2p, h2c⟩ := Finset.mem_filter.mp h2
        have hlt1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp h1p).2
        have hlt2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp h2p).2
        split_ifs at heq with ha hb hb
        · exact Prod.ext (ha.trans hb.symm) heq
        · exfalso
          have h2e : p₂.2 = c := h2c.resolve_left hb
          exact lt_irrefl c ((ha ▸ hlt1).trans (heq ▸ h2e ▸ hlt2))
        · exfalso
          have h1e : p₁.2 = c := h1c.resolve_left ha
          exact lt_irrefl c ((hb ▸ hlt2).trans (heq.symm ▸ h1e ▸ hlt1))
        · exact Prod.ext heq ((h1c.resolve_left ha).trans (h2c.resolve_left hb).symm))
      (fun x hx => by
        have hxc : x ≠ c := (Finset.mem_erase.mp hx).1
        rcases lt_or_gt_of_ne hxc with hlt | hgt
        · refine ⟨(x, c), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Or.inr rfl⟩, by simp [hxc]⟩
        · refine ⟨(c, x), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Or.inl rfl⟩, by simp⟩)
  suffices hgoal : (((m : ℝ) - 1) - α / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ) * W ≤ a by
    exact ⟨Aopt, hAopt_acyc, hAopt_eq.symm ▸ hgoal⟩
  have hstepN : ∀ N : ℕ, 1 ≤ N →
      (((m : ℝ) - 1) * (g : ℝ) - α) * (W - (Fintype.card M.Vertex : ℝ) / (N : ℝ)) ≤
        (g : ℝ) * ((m.choose 2 : ℕ) : ℝ) * a := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let wN : M.Vertex → ℕ := fun v => Nat.floor ((N : ℝ) * w v)
    have hwN_le : ∀ v : M.Vertex, (wN v : ℝ) ≤ (N : ℝ) * w v := fun v =>
      Nat.floor_le (mul_nonneg hN_pos.le (hw v))
    have hwN_gt : ∀ v : M.Vertex, (N : ℝ) * w v - 1 ≤ (wN v : ℝ) := fun v => by
      linarith [Nat.lt_floor_add_one ((N : ℝ) * w v)]
    let cap : M.FwdDarts → ℕ := fun e => min (wN (M.src e)) (wN (M.tgt e))
    have hpair_bound : ∀ p ∈ pairs,
        ∃ (Pij : ℕ),
          g * Pij ≤ ∑ e ∈ Finset.univ.filter (fun e : M.FwdDarts =>
              (col (M.src e) = p.1 ∨ col (M.src e) = p.2) ∧
              (col (M.tgt e) = p.1 ∨ col (M.tgt e) = p.2)), cap e ∧
          (∑ v ∈ Finset.univ.filter (fun v : M.Vertex =>
              col v = p.1 ∨ col v = p.2), (wN v : ℝ)) - (Pij : ℝ) ≤ (N : ℝ) * a := by
      intro p _
      let i : Fin m := p.1
      let j : Fin m := p.2
      let U : Finset M.Vertex := Finset.univ.filter fun v => col v = i ∨ col v = j
      let keep : M.FwdDarts → Prop := fun e => (col (M.src e) = i ∨ col (M.src e) = j) ∧
        (col (M.tgt e) = i ∨ col (M.tgt e) = j)
      obtain ⟨S, M', hP', _, hdir', hα', hveq', hkeep', _⟩ :=
        exists_submap_of_edgePred_local M keep hP hS
      let capC (c : M'.Comp) : (compSubOriented M' c).FwdDarts → ℕ := fun e =>
        cap ⟨e.1.1.1, by rw [← hdir']; exact e.2⟩
      have hyoung : ∀ c : M'.Comp,
          ∃ (Fc : Finset (compSubOriented M' c).FwdDarts)
            (Cc : Fin (∑ e ∈ Fc, capC c e) → Finset (compSubOriented M' c).FwdDarts),
            (compSubOriented M' c).IsFeedbackArcSet Fc ∧
            (∀ idx, (compSubOriented M' c).IsSimpleDicycle (Cc idx)) ∧
            (∀ e, (∑ idx, if e ∈ Cc idx then 1 else 0) ≤ capC c e) := by
        intro c
        let Mc := compSubOriented M' c
        have hconn : Mc.numComps = 1 := M'.toCombMap.compSub_numComps c
        have hPc : Mc.IsPlanarMap := M'.toCombMap.isPlanarMap_compSub hP' c
        obtain ⟨_, Fc, Cc, hFc, hFw, hCc, hcapC⟩ :=
          Mc.planar_min_fas_eq_max_disjoint_dicycles_weighted hconn hPc (capC c)
        exact ⟨Fc, fun idx => Cc (idx.cast hFw), hFc, fun idx => hCc _, fun e => by
          calc (∑ idx : Fin (∑ e ∈ Fc, capC c e), if e ∈ Cc (idx.cast hFw) then 1 else 0)
              = ∑ idx : Fin (Mc.tauFAS (capC c)), if e ∈ Cc idx then 1 else 0 :=
                Equiv.sum_comp (finCongr hFw) (fun idx => if e ∈ Cc idx then 1 else 0)
            _ ≤ capC c e := hcapC e⟩
      let Fc : ∀ c : M'.Comp, Finset (compSubOriented M' c).FwdDarts := fun c => (hyoung c).choose
      let Cc : ∀ c : M'.Comp, Fin (∑ e ∈ Fc c, capC c e) → Finset (compSubOriented M' c).FwdDarts :=
        fun c => (hyoung c).choose_spec.choose
      have hFc : ∀ c, (compSubOriented M' c).IsFeedbackArcSet (Fc c) :=
        fun c => (hyoung c).choose_spec.choose_spec.1
      have hCc : ∀ c idx, (compSubOriented M' c).IsSimpleDicycle (Cc c idx) :=
        fun c => (hyoung c).choose_spec.choose_spec.2.1
      have hcapC : ∀ c e, (∑ idx, if e ∈ Cc c idx then 1 else 0) ≤ capC c e :=
        fun c => (hyoung c).choose_spec.choose_spec.2.2
      let Pij : ℕ := ∑ c : M'.Comp, ∑ e ∈ Fc c, capC c e
      have hgP : g * Pij ≤ ∑ e ∈ Finset.univ.filter keep, cap e := by
        have hcomp_le : ∀ c : M'.Comp,
            g * (∑ e ∈ Fc c, capC c e) ≤ ∑ e : (compSubOriented M' c).FwdDarts, capC c e := by
          intro c
          let Mc := compSubOriented M' c
          let lift : Mc.FwdDarts → M.FwdDarts := fun e => ⟨e.1.1.1, by rw [← hdir']; exact e.2⟩
          calc g * (∑ e ∈ Fc c, capC c e)
              = ∑ _idx : Fin (∑ e ∈ Fc c, capC c e), g := by simp [mul_comm]
            _ ≤ ∑ idx : Fin (∑ e ∈ Fc c, capC c e), (Cc c idx).card :=
                Finset.sum_le_sum fun idx _ => by
                  obtain ⟨hsim, hcard⟩ :=
                    isSimpleDicycle_lift_compSub_local M S M' hdir' hα' hveq' c (hCc c idx)
                  rw [← hcard]
                  refine hgirth i j ((Cc c idx).image lift) hsim fun e he => ?_
                  obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
                  exact (hkeep' (lift e')).mp e'.1.1.2
            _ = ∑ idx : Fin (∑ e ∈ Fc c, capC c e), ∑ e : Mc.FwdDarts, if e ∈ Cc c idx then 1 else 0 :=
                Finset.sum_congr rfl fun idx _ => by simp
            _ = ∑ e : Mc.FwdDarts, ∑ idx : Fin (∑ e ∈ Fc c, capC c e), if e ∈ Cc c idx then 1 else 0 :=
                Finset.sum_comm
            _ ≤ ∑ e : Mc.FwdDarts, capC c e := Finset.sum_le_sum fun e _ => hcapC c e
        have hsum_comps : ∑ c : M'.Comp, ∑ e : (compSubOriented M' c).FwdDarts, capC c e =
            ∑ e ∈ Finset.univ.filter keep, cap e := by
          have hsig : ∑ c : M'.Comp, ∑ e : (compSubOriented M' c).FwdDarts, capC c e =
              ∑ q ∈ (Finset.univ : Finset M'.Comp).sigma (fun c => (Finset.univ : Finset (compSubOriented M' c).FwdDarts)),
                cap ⟨q.2.1.1.1, by rw [← hdir']; exact q.2.2⟩ :=
            (Finset.sum_sigma (Finset.univ : Finset M'.Comp) (fun c => (Finset.univ : Finset (compSubOriented M' c).FwdDarts))
              (fun q => cap ⟨q.2.1.1.1, by rw [← hdir']; exact q.2.2⟩)).symm
          rw [hsig]
          refine Finset.sum_bij
            (fun q _ => (⟨q.2.1.1.1, by rw [← hdir']; exact q.2.2⟩ : M.FwdDarts))
            (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hkeep' _).mp q.2.1.1.2⟩)
            (fun q₁ _ q₂ _ heq => by
              have hval : q₁.2.1.1.1 = q₂.2.1.1.1 := congrArg (fun a : M.FwdDarts => a.1) heq
              have hceq : q₁.1 = q₂.1 := by
                rw [← q₁.2.1.2, ← q₂.2.1.2]
                exact congrArg M'.compOf (Subtype.ext hval)
              rcases q₁ with ⟨c₁, e₁⟩; rcases q₂ with ⟨c₂, e₂⟩
              dsimp only at hceq hval; subst hceq
              exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext (Subtype.ext hval)))))
            (fun e he => by
              have hm' := (hkeep' e).mpr (Finset.mem_filter.mp he).2
              let x : {d : D // d ∈ S} := ⟨e.1, hm'⟩
              exact ⟨⟨M'.compOf x, ⟨⟨x, rfl⟩, by change M'.dir x = true; rw [hdir']; exact e.2⟩⟩,
                Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)
        calc g * Pij = ∑ c : M'.Comp, g * (∑ e ∈ Fc c, capC c e) := Finset.mul_sum ..
          _ ≤ ∑ c : M'.Comp, ∑ e : (compSubOriented M' c).FwdDarts, capC c e :=
              Finset.sum_le_sum fun c _ => hcomp_le c
          _ = ∑ e ∈ Finset.univ.filter keep, cap e := hsum_comps
      let cheap (e : M.FwdDarts) : M.Vertex :=
        if wN (M.src e) ≤ wN (M.tgt e) then M.src e else M.tgt e
      have hcheap_wt : ∀ e : M.FwdDarts, wN (cheap e) = cap e := fun e => by
        dsimp only [cheap, cap]; split_ifs with h
        · exact (min_eq_left h).symm
        · exact (min_eq_right (le_of_not_ge h)).symm
      have hcheap_hit : ∀ e : M.FwdDarts, cheap e = M.src e ∨ cheap e = M.tgt e := fun e => by
        dsimp only [cheap]; split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      let allF : Finset M.FwdDarts := Finset.univ.biUnion fun c : M'.Comp =>
        (Fc c).image fun e => (⟨e.1.1.1, by rw [← hdir']; exact e.2⟩ : M.FwdDarts)
      let X : Finset M.Vertex := allF.image cheap
      have hX_wt : ∑ v ∈ X, wN v ≤ Pij := by
        have hbi_le : ∀ {α' β' : Type _} [DecidableEq β'] (s : Finset α') (t : α' → Finset β') (f : β' → ℕ),
            ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
          intro α' β' _ s t f
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s' ha ihs =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            calc ∑ b ∈ t a ∪ s'.biUnion t, f b
                ≤ ∑ b ∈ t a, f b + ∑ b ∈ s'.biUnion t, f b := by
                  have := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f); omega
              _ ≤ ∑ b ∈ t a, f b + ∑ x ∈ s', ∑ b ∈ t x, f b := Nat.add_le_add_left ihs _
        calc ∑ v ∈ X, wN v ≤ ∑ e ∈ allF, wN (cheap e) := Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
          _ = ∑ e ∈ allF, cap e := Finset.sum_congr rfl fun e _ => hcheap_wt e
          _ ≤ ∑ c : M'.Comp, ∑ e ∈ (Fc c).image (fun e => (⟨e.1.1.1, by rw [← hdir']; exact e.2⟩ : M.FwdDarts)), cap e :=
              hbi_le _ _ _
          _ ≤ ∑ c : M'.Comp, ∑ e ∈ Fc c, capC c e :=
              Finset.sum_le_sum fun c _ => Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      have hX_hit : ∀ c : M'.Comp, ∀ e ∈ Fc c, M.vertOf e.1.1.1 ∈ X ∨ M.vertOf (M.α e.1.1.1) ∈ X := by
        intro c e he
        let eM : M.FwdDarts := ⟨e.1.1.1, by rw [← hdir']; exact e.2⟩
        have heM : eM ∈ allF := Finset.mem_biUnion.mpr
          ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
        have hcX : cheap eM ∈ X := Finset.mem_image.mpr ⟨eM, heM, rfl⟩
        rcases hcheap_hit eM with h | h
        · left; rw [show M.vertOf e.1.1.1 = M.src eM from rfl, ← h]; exact hcX
        · right; rw [show M.vertOf (M.α e.1.1.1) = M.tgt eM from rfl, ← h]; exact hcX
      have hUX_acyc : Dm.IsAcyclic (U \ X) :=
        exists_fas_hit_of_not_acyclic_local M hS S M' hdir' hα' hveq' U
          (fun e hs ht => (hkeep' e).mpr ⟨(Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp ht).2⟩)
          Fc hFc X hX_hit
      have hUX_wt : (∑ v ∈ U, (wN v : ℝ)) - (Pij : ℝ) ≤ (N : ℝ) * a := by
        have hpart : ∑ v ∈ U \ X, (wN v : ℝ) + ∑ v ∈ U ∩ X, (wN v : ℝ) = ∑ v ∈ U, (wN v : ℝ) := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U X), Finset.sdiff_union_inter]
        have hinter_le : ∑ v ∈ U ∩ X, (wN v : ℝ) ≤ (Pij : ℝ) := by
          calc ∑ v ∈ U ∩ X, (wN v : ℝ) ≤ ∑ v ∈ X, (wN v : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => Nat.cast_nonneg _)
            _ = ((∑ v ∈ X, wN v : ℕ) : ℝ) := by simp
            _ ≤ (Pij : ℝ) := by exact_mod_cast hX_wt
        have hsdiff_le : ∑ v ∈ U \ X, (wN v : ℝ) ≤ (N : ℝ) * a := by
          calc ∑ v ∈ U \ X, (wN v : ℝ)
              ≤ ∑ v ∈ U \ X, (N : ℝ) * w v := Finset.sum_le_sum fun v _ => hwN_le v
            _ = (N : ℝ) * ∑ v ∈ U \ X, w v := (Finset.mul_sum ..).symm
            _ ≤ (N : ℝ) * a := mul_le_mul_of_nonneg_left (hle_a (U \ X) hUX_acyc) hN_pos.le
        linarith
      exact ⟨Pij, hgP, hUX_wt⟩
    let Pfn : Fin m × Fin m → ℕ := fun p => if hp : p ∈ pairs then (hpair_bound p hp).choose else 0
    have hP_cap : (g : ℝ) * (∑ p ∈ pairs, (Pfn p : ℝ)) ≤ α * (∑ v : M.Vertex, (wN v : ℝ)) := by
      have hdisj : (pairs : Set (Fin m × Fin m)).PairwiseDisjoint (fun p =>
          Finset.univ.filter fun e : M.FwdDarts =>
            (col (M.src e) = p.1 ∨ col (M.src e) = p.2) ∧
            (col (M.tgt e) = p.1 ∨ col (M.tgt e) = p.2)) := by
        intro p₁ hp₁ p₂ hp₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
        have hp1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
        have hp2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        have hnp := hprop e
        apply hne
        rcases h1'.1 with a1 | a1 <;> rcases h1'.2 with b1 | b1 <;>
        rcases h2'.1 with a2 | a2 <;> rcases h2'.2 with b2 | b2
        all_goals
          first
          | exact absurd (a1.trans b1.symm) hnp
          | (apply Prod.ext <;> apply Fin.ext <;>
              (have hlt1 : p₁.1.val < p₁.2.val := hp1
               have hlt2 : p₂.1.val < p₂.2.val := hp2
               have := congrArg Fin.val (a1.symm.trans a2)
               have := congrArg Fin.val (b1.symm.trans b2)
               omega))
      have hnat : g * (∑ p ∈ pairs, Pfn p) ≤ ∑ e : M.FwdDarts, cap e := by
        calc g * (∑ p ∈ pairs, Pfn p) = ∑ p ∈ pairs, g * Pfn p := Finset.mul_sum ..
          _ ≤ ∑ p ∈ pairs, ∑ e ∈ Finset.univ.filter (fun e : M.FwdDarts =>
                (col (M.src e) = p.1 ∨ col (M.src e) = p.2) ∧
                (col (M.tgt e) = p.1 ∨ col (M.tgt e) = p.2)), cap e :=
              Finset.sum_le_sum fun p hp => by
                dsimp only [Pfn]; rw [dite_eq_left hp]; exact (hpair_bound p hp).choose_spec.1
          _ = ∑ e ∈ pairs.biUnion (fun p => Finset.univ.filter fun e : M.FwdDarts =>
                (col (M.src e) = p.1 ∨ col (M.src e) = p.2) ∧
                (col (M.tgt e) = p.1 ∨ col (M.tgt e) = p.2)), cap e :=
              (Finset.sum_biUnion hdisj).symm
          _ ≤ ∑ e : M.FwdDarts, cap e :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hreal : (g : ℝ) * (∑ p ∈ pairs, (Pfn p : ℝ)) ≤ ∑ e : M.FwdDarts, (cap e : ℝ) := by
        exact_mod_cast hnat
      exact hreal.trans (hereditary_density_layer_capacity M hα hdens wN)
    have hsum_wN_pairs : ∑ p ∈ pairs, ∑ v ∈ Finset.univ.filter (fun v : M.Vertex =>
        col v = p.1 ∨ col v = p.2), (wN v : ℝ) = ((m : ℝ) - 1) * ∑ v : M.Vertex, (wN v : ℝ) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      calc ∑ p ∈ pairs, ∑ v ∈ Finset.univ.filter (fun v : M.Vertex => col v = p.1 ∨ col v = p.2), (wN v : ℝ)
          = ∑ p ∈ pairs, ∑ v : M.Vertex, if col v = p.1 ∨ col v = p.2 then (wN v : ℝ) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
        _ = ∑ v : M.Vertex, ∑ p ∈ pairs, if col v = p.1 ∨ col v = p.2 then (wN v : ℝ) else 0 :=
            Finset.sum_comm
        _ = ∑ v : M.Vertex, ((m : ℝ) - 1) * (wN v : ℝ) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hfilt : pairs.filter (fun p => col v = p.1 ∨ col v = p.2) =
                pairs.filter (fun p => p.1 = col v ∨ p.2 = col v) := by
              ext p; simp only [Finset.mem_filter]; exact and_congr_right fun _ => or_congr eq_comm eq_comm
            rw [hfilt, hdeg_pair (col v), hm1]
        _ = ((m : ℝ) - 1) * ∑ v : M.Vertex, (wN v : ℝ) := (Finset.mul_sum ..).symm
    have hsum_cNa : ((m : ℝ) - 1) * (∑ v : M.Vertex, (wN v : ℝ)) - (∑ p ∈ pairs, (Pfn p : ℝ)) ≤
        ((m.choose 2 : ℕ) : ℝ) * ((N : ℝ) * a) := by
      calc ((m : ℝ) - 1) * (∑ v : M.Vertex, (wN v : ℝ)) - (∑ p ∈ pairs, (Pfn p : ℝ))
          = ∑ p ∈ pairs, ((∑ v ∈ Finset.univ.filter (fun v : M.Vertex =>
              col v = p.1 ∨ col v = p.2), (wN v : ℝ)) - (Pfn p : ℝ)) := by
            rw [Finset.sum_sub_distrib, hsum_wN_pairs]
        _ ≤ ∑ _p ∈ pairs, (N : ℝ) * a := Finset.sum_le_sum fun p hp => by
            dsimp only [Pfn]; rw [dite_eq_left hp]; exact (hpair_bound p hp).choose_spec.2
        _ = ((m.choose 2 : ℕ) : ℝ) * ((N : ℝ) * a) := by simp [hpairs_card]
    have hsum_wN_ge : (N : ℝ) * W - (Fintype.card M.Vertex : ℝ) ≤ ∑ v : M.Vertex, (wN v : ℝ) := by
      calc (N : ℝ) * W - (Fintype.card M.Vertex : ℝ)
          = ∑ v : M.Vertex, ((N : ℝ) * w v - 1) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [W]
        _ ≤ ∑ v : M.Vertex, (wN v : ℝ) := Finset.sum_le_sum fun v _ => hwN_gt v
    have hcomb1 : (((m : ℝ) - 1) * (g : ℝ) - α) * (∑ v : M.Vertex, (wN v : ℝ)) ≤
        (g : ℝ) * ((m.choose 2 : ℕ) : ℝ) * ((N : ℝ) * a) := by
      have hmulg := mul_le_mul_of_nonneg_left hsum_cNa hg_pos.le
      nlinarith
    have hcomb2 : (((m : ℝ) - 1) * (g : ℝ) - α) * ((N : ℝ) * W - (Fintype.card M.Vertex : ℝ)) ≤
        (g : ℝ) * ((m.choose 2 : ℕ) : ℝ) * ((N : ℝ) * a) :=
      (mul_le_mul_of_nonneg_left hsum_wN_ge hnum_pos.le).trans hcomb1
    have hdiv := mul_le_mul_of_nonneg_left hcomb2 (inv_nonneg.mpr hN_pos.le)
    field_simp [ne_of_gt hN_pos] at hdiv ⊢
    linarith
  by_contra hlt
  push Not at hlt
  let K : ℝ := ((m : ℝ) - 1) * (g : ℝ) - α
  let ε : ℝ := K * W - (g : ℝ) * ((m.choose 2 : ℕ) : ℝ) * a
  have hε_pos : 0 < ε := by
    have h1 := mul_lt_mul_of_pos_left hlt (mul_pos hg_pos hchR_pos)
    have h2 : (g : ℝ) * ((m.choose 2 : ℕ) : ℝ) *
        ((((m : ℝ) - 1) - α / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ) * W) = K * W := by
      dsimp only [K]; field_simp [ne_of_gt hg_pos, ne_of_gt hchR_pos]
    dsimp only [ε]; linarith
  obtain ⟨N, hNgt⟩ := exists_nat_gt (K * (Fintype.card M.Vertex : ℝ) / ε)
  have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hN1
  have hbound := hstepN (N + 1) hN1
  have hmul : K * (Fintype.card M.Vertex : ℝ) < ε * ((N + 1 : ℕ) : ℝ) := by
    have : K * (Fintype.card M.Vertex : ℝ) / ε < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith [(div_lt_iff₀ hε_pos).mp this]
  have hsmall : K * ((Fintype.card M.Vertex : ℝ) / ((N + 1 : ℕ) : ℝ)) < ε := by
    rw [show K * ((Fintype.card M.Vertex : ℝ) / ((N + 1 : ℕ) : ℝ)) =
      K * (Fintype.card M.Vertex : ℝ) / ((N + 1 : ℕ) : ℝ) by ring]
    exact (div_lt_iff₀ hNpos).mpr hmul
  dsimp only [K, ε] at hsmall ⊢
  linarith

/-- **Theorem A.1(1b) (`hereditary_density_mColor_palette_vecChiF_le`):**
For any simple planar oriented map with hereditary edge-density slope `α ≥ 0`, proper `m`-coloring,
and bichromatic directed-cycle girth `≥ g`, whenever `((m - 1) - α / g) > 0`, yields
`HasRandomDAG _ p` and `HasFracAcyclicCover _ (1 / p)` with
`p = ((m - 1) - α / g) / C(m, 2)`. -/
theorem hereditary_density_mColor_palette_vecChiF_le (M : OrientedCombMap D)
    [Nonempty M.Vertex]
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {α : ℝ} (hα : 0 ≤ α)
    (hdens : ∀ S : Finset M.Vertex,
      ((Finset.univ.filter fun e : M.FwdDarts => M.src e ∈ S ∧ M.tgt e ∈ S).card : ℝ) ≤
        α * (S.card : ℝ))
    {m g : ℕ} (hm : 2 ≤ m) (hg : 1 ≤ g)
    (hpos : 0 < ((m : ℝ) - 1) - α / (g : ℝ))
    (col : M.Vertex → Fin m)
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e))
    (hgirth : ∀ (i j : Fin m) (C : Finset M.FwdDarts),
      M.IsSimpleDicycle C →
      (∀ e ∈ C, (col (M.src e) = i ∨ col (M.src e) = j) ∧
        (col (M.tgt e) = i ∨ col (M.tgt e) = j)) →
      g ≤ C.card) :
    let p : ℝ := (((m : ℝ) - 1) - α / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ)
    HasRandomDAG (toDigraph M hS) p ∧ (toDigraph M hS).HasFracAcyclicCover (1 / p) := by
  have hch_pos : (0 : ℝ) < ((m.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hp_pos : 0 < (((m : ℝ) - 1) - α / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ) :=
    div_pos hpos hch_pos
  have hrand : HasRandomDAG (toDigraph M hS)
      ((((m : ℝ) - 1) - α / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ)) := by
    rw [hasRandomDAG_iff_weighted_stability (toDigraph M hS) hp_pos]
    intro w hw hsum
    obtain ⟨A, hA, hwt⟩ :=
      hereditary_density_mColor_palette_weighted_bound M hP hS hα hdens hm hg col hprop hgirth w hw
    rw [hsum, mul_one] at hwt
    exact ⟨A, hA, hwt⟩
  exact ⟨hrand, hasFracAcyclicCover_of_hasRandomDAG hp_pos hrand⟩

end HereditaryPalette

/-! ## Section 2: Theorem A.1(2) — Constructive Zero-4CT 4-Coloring of 4-Degenerate Planar Maps -/

section FourDegenerateFourColor

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Simple vertex-nodup path extracted from `Relation.ReflTransGen`. -/
private lemma exists_simple_chain_local {α : Type*} {R : α → α → Prop} {u v : α}
    (h : Relation.ReflTransGen R u v) :
    ∃ L : List α, L.Nodup ∧ L.head? = some u ∧ L.getLast? = some v ∧ L.IsChain R := by
  induction h with
  | refl => exact ⟨[u], List.nodup_singleton u, rfl, rfl, List.isChain_singleton u⟩
  | @tail w z _ hwz ih =>
    obtain ⟨L, hnd, hhead, hlast, hch⟩ := ih
    by_cases hz : z ∈ L
    · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hz
      refine ⟨L₁ ++ [z], ?_, ?_, List.getLast?_concat, ?_⟩
      · have hsub : List.Sublist (L₁ ++ [z]) (L₁ ++ z :: L₂) := by
          rw [show L₁ ++ z :: L₂ = (L₁ ++ [z]) ++ L₂ by simp [List.append_assoc]]
          exact List.sublist_append_left (L₁ ++ [z]) L₂
        exact hnd.sublist hsub
      · cases L₁ <;> simpa using hhead
      · have hch' : ((L₁ ++ [z]) ++ L₂).IsChain R := by simpa [List.append_assoc] using hch
        exact (List.isChain_append.mp hch').1
    · refine ⟨L ++ [z], ?_, ?_, List.getLast?_concat, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton z, fun x hx y hy heq => ?_⟩
        rw [List.mem_singleton.mp hy] at heq; exact hz (heq ▸ hx)
      · cases L with
        | nil => simp at hhead
        | cons _ _ => simpa using hhead
      · rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton z, fun a ha b hb => ?_⟩
        rw [Option.some.inj (ha.symm.trans hlast), Option.some.inj (hb.symm.trans rfl)]
        exact hwz

/-- Cyclic enumeration of a permutation orbit by powers `0, 1, ..., orbitSize - 1`. -/
private lemma orbit_pow_bijection_local {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) :
    let k := orbitSize π (orbitOf π x)
    Function.Injective (fun i : Fin k => (π ^ i.1) x) ∧
    (π ^ k) x = x ∧
    ∀ y : α, orbitOf π y = orbitOf π x ↔ ∃ i : Fin k, (π ^ i.1) x = y := by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => (π ^ m) x)
  have hper_ex : ∃ m : ℕ, 0 < m ∧ (π ^ m) x = x := by
    by_cases hlt : a < b
    · refine ⟨b - a, by omega, (π ^ a).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact heq.symm
    · refine ⟨a - b, by omega, (π ^ b).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega)]; exact heq
  let p : ℕ := Nat.find hper_ex
  have hp_spec : 0 < p ∧ (π ^ p) x = x := Nat.find_spec hper_ex
  have hp_min : ∀ m : ℕ, 0 < m → m < p → (π ^ m) x ≠ x := fun m hm hlt h =>
    Nat.find_min hper_ex hlt ⟨hm, h⟩
  have hpow_mul : ∀ q : ℕ, (π ^ (p * q)) x = x := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hp_spec.2, ih]
  have hpow_mod : ∀ n : ℕ, (π ^ n) x = (π ^ (n % p)) x := fun n => by
    have hdiv : n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, Equiv.Perm.mul_apply, hpow_mul]
  have hinj_p : Function.Injective (fun i : Fin p => (π ^ i.1) x) := by
    intro i j hij
    by_contra hne
    have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    by_cases hlt : i.1 < j.1
    · apply hp_min (j.1 - i.1) (by omega) (by omega)
      apply (π ^ i.1).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact hij.symm
    · apply hp_min (i.1 - j.1) (by omega) (by omega)
      apply (π ^ j.1).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega)]; exact hij
  have hsurj_p : ∀ y : α, orbitOf π y = orbitOf π x ↔ ∃ i : Fin p, (π ^ i.1) x = y := by
    intro y
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow π x y).mp (orbitOf_eq_iff.mp hy.symm)
      exact ⟨⟨n % p, Nat.mod_lt n hp_spec.1⟩, by rw [← hpow_mod n, hn]⟩
    · rintro ⟨i, rfl⟩
      exact orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow π x ((π ^ i.1) x)).mpr ⟨i.1, rfl⟩).symm
  have hset : Finset.univ.image (fun i : Fin p => (π ^ i.1) x) =
      Finset.univ.filter (fun y => orbitOf π y = orbitOf π x) := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]; exact (hsurj_p y).symm
  have hp_eq : p = orbitSize π (orbitOf π x) := by
    unfold orbitSize
    rw [← hset, Finset.card_image_of_injective _ hinj_p, Finset.card_univ, Fintype.card_fin]
  dsimp only; rw [← hp_eq]; exact ⟨hinj_p, hp_spec.2, hsurj_p⟩

/-- Algebraic zero-topology degree-4 cyclic Kempe separation around any degree-4 vertex `v` in an
induced subgraph `S` of a simple planar `CombMap`. -/
private lemma planar_deg4_kempe_separation {M : CombMap D} (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex) (v : M.Vertex) (hvS : v ∈ S)
    (hv4 : (S.filter (M.toSimpleGraph.Adj v)).card = 4) :
    ∃ u : Fin 4 → M.Vertex,
      (∀ i : Fin 4, u i ∈ S.erase v ∧ M.toSimpleGraph.Adj v (u i)) ∧
      Function.Injective u ∧
      ∀ c : M.Vertex → Fin 5,
        (∀ x ∈ S.erase v, ∀ y ∈ S.erase v, M.toSimpleGraph.Adj x y → c x ≠ c y) →
        Function.Injective (fun i : Fin 4 => c (u i)) →
        ¬ KempeReach M.toSimpleGraph (S.erase v) c (c (u 0)) (c (u 2)) (u 0) (u 2) ∨
        ¬ KempeReach M.toSimpleGraph (S.erase v) c (c (u 1)) (c (u 3)) (u 1) (u 3) := by
  let G := M.toSimpleGraph
  have hadj_iff : ∀ a b : M.Vertex, G.Adj a b ↔ ∃ d : D, M.vertOf d = a ∧ M.vertOf (M.α d) = b :=
    fun _ _ => M.toSimpleGraph_adj_iff_of_simple hS
  let delSet : Finset D :=
    Finset.univ.filter fun d => ¬(M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S)
  have hdel_α : ∀ d ∈ delSet, M.α d ∈ delSet := fun d hd => by
    simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and, M.α_invol] at hd ⊢
    exact fun ⟨h1, h2⟩ => hd ⟨h2, h1⟩
  obtain ⟨M_S, hPS, hVS, hαS⟩ :=
    CombMap.deleteEdgeSet_planar_submap delSet.card M delSet rfl hdel_α hP
  have hnot_del : ∀ d : D, d ∉ delSet ↔ M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S := fun d => by
    simp [delSet]
  have hN_ne : (S.filter (G.Adj v)).Nonempty :=
    Finset.card_pos.mp (by change (S.filter (G.Adj v)).card = 4 at hv4; omega)
  obtain ⟨w₀, hw₀⟩ := hN_ne
  obtain ⟨hw₀S, hvw₀⟩ := Finset.mem_filter.mp hw₀
  obtain ⟨d₀_raw, hd0_s, hd0_t⟩ := (hadj_iff v w₀).mp hvw₀
  let D_S := {d : D // d ∉ delSet}
  let d₀_S : D_S := ⟨d₀_raw, (hnot_del d₀_raw).mpr ⟨hd0_s.symm ▸ hvS, hd0_t.symm ▸ hw₀S⟩⟩
  let comp : M_S.Comp := M_S.compOf d₀_S
  let D_c := {x : D_S // M_S.compOf x = comp}
  let M_c : CombMap D_c := M_S.compSub comp
  have hPc : M_c.IsPlanarMap := M_S.isPlanarMap_compSub hPS comp
  have hconn : M_c.numComps = 1 := M_S.compSub_numComps comp
  have hVc : ∀ x y : D_c, M_c.vertOf x = M_c.vertOf y ↔ M.vertOf x.1.1 = M.vertOf y.1.1 :=
    fun x y => (M_S.compSub_vertOf_eq_iff comp x y).trans (hVS x.1 y.1)
  have hαc : ∀ x : D_c, (M_c.α x).1.1 = M.α x.1.1 := fun x => hαS x.1
  let d₀ : D_c := ⟨d₀_S, rfl⟩
  let vc : M_c.Vertex := M_c.vertOf d₀
  have hvc_deg : M_c.vertexDeg vc = 4 := by
    rw [← hv4]
    unfold CombMap.vertexDeg orbitSize
    refine Finset.card_bij (fun (x : D_c) _ => M.vertOf (M.α x.1.1)) ?_ ?_ ?_
    · intro x hx
      have hxv : M.vertOf x.1.1 = v := ((hVc x d₀).mp (Finset.mem_filter.mp hx).2).trans hd0_s
      have hαS_mem : M.vertOf (M.α x.1.1) ∈ S := ((hnot_del x.1.1).mp x.1.2).2
      exact Finset.mem_filter.mpr ⟨hαS_mem, (hadj_iff v _).mpr ⟨x.1.1, hxv, rfl⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hv1 : M.vertOf x₁.1.1 = M.vertOf x₂.1.1 :=
        (hVc x₁ x₂).mp ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
      exact Subtype.ext (Subtype.ext (hS.2 x₁.1.1 x₂.1.1 hv1 heq))
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
      obtain ⟨d, hd_s, hd_t⟩ := (hadj_iff v w).mp hadj
      let x_S : D_S := ⟨d, (hnot_del d).mpr ⟨hd_s.symm ▸ hvS, hd_t.symm ▸ hwS⟩⟩
      have hx_vert : M_S.vertOf x_S = M_S.vertOf d₀_S := (hVS x_S d₀_S).mpr (hd_s.trans hd0_s.symm)
      have hx_comp : M_S.compOf x_S = comp :=
        M_S.compOf_eq_iff.mpr (M_S.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp hx_vert))
      refine ⟨⟨x_S, hx_comp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hVc ⟨x_S, hx_comp⟩ d₀).mpr (hd_s.trans hd0_s.symm)⟩, hd_t⟩
  have horb := orbit_pow_bijection_local M_c.σ d₀
  have hdeg_eq : orbitSize M_c.σ (orbitOf M_c.σ d₀) = 4 := hvc_deg
  let d : Fin 4 → D_c := fun i => (M_c.σ ^ i.1) d₀
  let u : Fin 4 → M.Vertex := fun i => M.vertOf (M.α (d i).1.1)
  have hd_vert : ∀ i : Fin 4, M_c.vertOf (d i) = vc := fun i =>
    (horb.2.2 (d i)).mpr ⟨⟨i.1, hdeg_eq.symm ▸ i.2⟩, rfl⟩
  have hd_vertM : ∀ i : Fin 4, M.vertOf (d i).1.1 = v := fun i =>
    ((hVc (d i) d₀).mp (hd_vert i)).trans hd0_s
  have hd_inj : Function.Injective d := fun i j hij => by
    have h := horb.1 (a₁ := ⟨i.1, hdeg_eq.symm ▸ i.2⟩) (a₂ := ⟨j.1, hdeg_eq.symm ▸ j.2⟩) hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have hd_step01 : M_c.σ (d 0) = d 1 := by simp [d]
  have hd_step23 : M_c.σ (d 2) = d 3 := by
    change M_c.σ ((M_c.σ ^ 2) d₀) = (M_c.σ ^ 3) d₀
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
  have hu_mem : ∀ i : Fin 4, u i ∈ S.erase v ∧ G.Adj v (u i) := fun i => by
    have hadj : G.Adj v (u i) := (hadj_iff v (u i)).mpr ⟨(d i).1.1, hd_vertM i, rfl⟩
    have huS : u i ∈ S := ((hnot_del (d i).1.1).mp (d i).1.2).2
    exact ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, huS⟩, hadj⟩
  have hu_inj : Function.Injective u := fun i j hij =>
    hd_inj (Subtype.ext (Subtype.ext (hS.2 (d i).1.1 (d j).1.1 ((hd_vertM i).trans (hd_vertM j).symm) hij)))
  refine ⟨u, hu_mem, hu_inj, ?_⟩
  intro c _ hcu_inj
  by_contra hboth
  push Not at hboth
  obtain ⟨h02, h13⟩ := hboth
  obtain ⟨P, hP_nd, hP_head, hP_last, hP_chain⟩ := exists_simple_chain_local h02
  have hP_ne_nil : P ≠ [] := by intro h; rw [h] at hP_head; simp at hP_head
  have hu0_ne_u2 : u 0 ≠ u 2 := fun h => absurd (hu_inj h) (by decide)
  have hP_len_ge2 : 2 ≤ P.length := by
    by_contra hlt
    have h1 : P.length = 1 := by have hpos : 0 < P.length := List.length_pos_of_ne_nil hP_ne_nil; omega
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hP_head hP_last
    exact hu0_ne_u2 (hP_head.symm.trans hP_last)
  have hP_prop : ∀ w ∈ P, w ∈ S.erase v ∧ (c w = c (u 0) ∨ c w = c (u 2)) := by
    intro w hw
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
    by_cases h0 : idx = 0
    · subst h0
      have hstep := (List.isChain_iff_getElem.mp hP_chain) 0 (by omega)
      exact ⟨hstep.1, hstep.2.2.2.1⟩
    · have hstep := (List.isChain_iff_getElem.mp hP_chain) (idx - 1) (by omega)
      have heq_el : P[idx - 1 + 1]'(by omega) = P[idx]'hidx := by congr 1; omega
      rw [← heq_el]; exact ⟨hstep.2.1, hstep.2.2.2.2⟩
  let Cverts : List M.Vertex := v :: P
  let m : ℕ := Cverts.length
  have hm_ge3 : 3 ≤ m := by dsimp only [m, Cverts]; simp; omega
  have hCv_nd : Cverts.Nodup :=
    List.nodup_cons.mpr ⟨fun hvP => (Finset.mem_erase.mp (hP_prop v hvP).1).1 rfl, hP_nd⟩
  have hCv_zero : Cverts[0]'(by omega) = v := rfl
  have hCv_one : Cverts[1]'(by omega) = u 0 := by
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hP_head
    change P[0]'(by omega) = u 0; simp [ht]
  have hCv_last : Cverts[m - 1]'(by omega) = u 2 := by
    have hgl : P.getLast hP_ne_nil = u 2 := by
      rw [List.getLast?_eq_some_getLast hP_ne_nil] at hP_last; exact Option.some.inj hP_last
    calc Cverts[m - 1]'(by omega) = P[P.length - 1]'(by omega) := by
            have hidx : m - 1 = (P.length - 1) + 1 := by dsimp only [m, Cverts]; simp; omega
            simp only [Cverts, hidx, List.getElem_cons_succ]
      _ = P.getLast hP_ne_nil := (List.getLast_eq_getElem hP_ne_nil).symm
      _ = u 2 := hgl
  have hraw_ex : ∀ (k : ℕ) (hk : k < m),
      ∃ x : D_S, M.vertOf x.1 = Cverts[k]'hk ∧
        M.vertOf (M.α x.1) = Cverts[(k + 1) % m]'(Nat.mod_lt _ (by omega)) ∧
        (k = 0 → x = (d 0).1) ∧ (k = m - 1 → x = (M_c.α (d 2)).1) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨(d 0).1, (hd_vertM 0).trans hCv_zero.symm, ?_, fun _ => rfl, fun h => by omega⟩
      have hmod1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod1, hCv_one]; rfl
    · by_cases hkl : k = m - 1
      · subst hkl
        refine ⟨(M_c.α (d 2)).1, by rw [hαc (d 2), hCv_last], ?_, fun h => by omega, fun _ => rfl⟩
        have hmod0 : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [hmod0, hCv_zero, hαc (d 2), M.α_invol]; exact hd_vertM 2
      · have hk_mid : 0 < k ∧ k + 1 < m := by omega
        have hmod_eq : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk_mid.2
        have hstep := (List.isChain_iff_getElem.mp hP_chain) (k - 1) (by
          dsimp only [m, Cverts] at hk_mid; simp at hk_mid; omega)
        have hCvk : Cverts[k]'hk = P[k - 1]'(by dsimp only [m, Cverts] at hk_mid; simp at hk_mid; omega) := by
          calc Cverts[k]'hk = Cverts[(k - 1) + 1]'(by omega) := by congr 1; omega
            _ = P[k - 1]'(by dsimp only [m, Cverts] at hk_mid; simp at hk_mid; omega) := rfl
        have hCvk1 : Cverts[(k + 1) % m]'(Nat.mod_lt _ (by omega)) =
            P[k - 1 + 1]'(by dsimp only [m, Cverts] at hk_mid; simp at hk_mid; omega) := by
          calc Cverts[(k + 1) % m]'(Nat.mod_lt _ (by omega))
              = Cverts[(k - 1 + 1) + 1]'(by omega) := by congr 1; rw [hmod_eq]; omega
            _ = P[k - 1 + 1]'(by dsimp only [m, Cverts] at hk_mid; simp at hk_mid; omega) := rfl
        obtain ⟨e_raw, he_s, he_t⟩ := (hadj_iff _ _).mp hstep.2.2.1
        have he_keep : e_raw ∉ delSet := (hnot_del e_raw).mpr
          ⟨he_s.symm ▸ Finset.mem_of_mem_erase hstep.1, he_t.symm ▸ Finset.mem_of_mem_erase hstep.2.1⟩
        exact ⟨⟨e_raw, he_keep⟩, he_s.trans hCvk.symm, he_t.trans hCvk1.symm,
          fun h => absurd h hk0, fun h => absurd h hkl⟩
  let rawDart : ∀ (k : ℕ) (hk : k < m), D_S := fun k hk => (hraw_ex k hk).choose
  have hraw_s : ∀ (k : ℕ) (hk : k < m), M.vertOf (rawDart k hk).1 = Cverts[k]'hk :=
    fun k hk => (hraw_ex k hk).choose_spec.1
  have hraw_t : ∀ (k : ℕ) (hk : k < m),
      M.vertOf (M.α (rawDart k hk).1) = Cverts[(k + 1) % m]'(Nat.mod_lt _ (by omega)) :=
    fun k hk => (hraw_ex k hk).choose_spec.2.1
  have hraw_0 : rawDart 0 (by omega) = (d 0).1 := (hraw_ex 0 (by omega)).choose_spec.2.2.1 rfl
  have hraw_last : rawDart (m - 1) (by omega) = (M_c.α (d 2)).1 :=
    (hraw_ex (m - 1) (by omega)).choose_spec.2.2.2 rfl
  have hraw_comp : ∀ (k : ℕ) (hk : k < m), M_S.compOf (rawDart k hk) = comp := by
    intro k
    induction k with
    | zero => intro hk; rw [hraw_0]; exact (d 0).2
    | succ k ihk =>
      intro hk
      have hprev := ihk (by omega)
      have hα_comp : M_S.compOf (M_S.α (rawDart k (by omega))) = comp := by rw [M_S.compOf_α, hprev]
      have hmod : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk
      have hv_eq : M_S.vertOf (rawDart (k + 1) hk) = M_S.vertOf (M_S.α (rawDart k (by omega))) := by
        rw [hVS, hαS, hraw_s (k + 1) hk, hraw_t k (by omega)]; simp only [hmod]
      exact (M_S.compOf_eq_iff.mpr (M_S.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp hv_eq))).trans hα_comp
  let cycDart : Fin m → D_c := fun k => ⟨rawDart k.1 k.2, hraw_comp k.1 k.2⟩
  have hcyc_s : ∀ k : Fin m, M.vertOf (cycDart k).1.1 = Cverts[k.1]'k.2 := fun k => hraw_s k.1 k.2
  have hcyc_t : ∀ k : Fin m, M.vertOf (M.α (cycDart k).1.1) = Cverts[(k.1 + 1) % m]'(Nat.mod_lt _ (by omega)) :=
    fun k => hraw_t k.1 k.2
  have hcyc_0 : cycDart ⟨0, by omega⟩ = d 0 := Subtype.ext hraw_0
  have hcyc_last : cycDart ⟨m - 1, by omega⟩ = M_c.α (d 2) := Subtype.ext hraw_last
  have hCv_inj : ∀ i j : Fin m, Cverts[i.1]'i.2 = Cverts[j.1]'j.2 → i = j :=
    List.nodup_iff_injective_getElem.mp hCv_nd
  let C_raw : Finset D_c := Finset.univ.image cycDart
  have hC_no_opp : ∀ x ∈ C_raw, M_c.α x ∉ C_raw := by
    intro x hx hαx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hαx
    have hs : Cverts[j.1]'j.2 = Cverts[(i.1 + 1) % m]'(Nat.mod_lt _ (by omega)) := by
      rw [← hcyc_s j, heq, hαc, hcyc_t i]
    have ht : Cverts[(j.1 + 1) % m]'(Nat.mod_lt _ (by omega)) = Cverts[i.1]'i.2 := by
      rw [← hcyc_t j, heq, hαc, M.α_invol, hcyc_s i]
    have hji : j.1 = (i.1 + 1) % m := congrArg Fin.val (hCv_inj j ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ hs)
    have hij : (j.1 + 1) % m = i.1 := congrArg Fin.val (hCv_inj ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ i ht)
    have hi2 : (i.1 + 2) % m = i.1 := by
      rw [show i.1 + 2 = (i.1 + 1) + 1 by omega, ← Nat.mod_add_mod, ← hji, hij]
    have hi_lt := i.2
    by_cases h1 : i.1 + 2 < m
    · rw [Nat.mod_eq_of_lt h1] at hi2; omega
    · have h2 : (i.1 + 2) % m = i.1 + 2 - m := by
        have : i.1 + 2 = m + (i.1 + 2 - m) := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h2] at hi2; omega
  let dirFn : D_c → Bool := fun x =>
    if x ∈ C_raw then true
    else if M_c.α x ∈ C_raw then false
    else decide ((Fintype.equivFin D_c x).1 < (Fintype.equivFin D_c (M_c.α x)).1)
  have hdir_α : ∀ x : D_c, dirFn (M_c.α x) = !dirFn x := by
    intro x; dsimp only [dirFn]
    by_cases hx : x ∈ C_raw
    · simp [hx, hC_no_opp x hx, M_c.α_invol]
    · by_cases hαx : M_c.α x ∈ C_raw
      · simp [hx, hαx]
      · simp only [hx, hαx, M_c.α_invol, ite_false]
        have hne : (Fintype.equivFin D_c x).1 ≠ (Fintype.equivFin D_c (M_c.α x)).1 := fun h =>
          M_c.α_ne x ((Fintype.equivFin D_c).injective (Fin.ext h)).symm
        by_cases hlt : (Fintype.equivFin D_c x).1 < (Fintype.equivFin D_c (M_c.α x)).1
        · have hnot : ¬ (Fintype.equivFin D_c (M_c.α x)).1 < (Fintype.equivFin D_c x).1 := by omega
          rw [decide_eq_true hlt, decide_eq_false hnot]; rfl
        · have hgt : (Fintype.equivFin D_c (M_c.α x)).1 < (Fintype.equivFin D_c x).1 := by omega
          rw [decide_eq_false hlt, decide_eq_true hgt]; rfl
  let M_or : OrientedCombMap D_c := { toCombMap := M_c, dir := dirFn, dir_α := hdir_α }
  have hcyc_dir : ∀ k : Fin m, M_or.dir (cycDart k) = true := fun k => by
    change dirFn (cycDart k) = true
    have hmem : cycDart k ∈ C_raw := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    simp [dirFn, hmem]
  let cycFwd : Fin m → M_or.FwdDarts := fun k => ⟨cycDart k, hcyc_dir k⟩
  let C : Finset M_or.FwdDarts := Finset.univ.image cycFwd
  have hout_eq_one : ∀ k : Fin m, C.filter (fun e => M_or.src e = M_or.src (cycFwd k)) = {cycFwd k} := by
    intro k; ext e
    simp only [Finset.mem_filter, Finset.mem_singleton, C, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, hsrc⟩
      have hjk := hCv_inj j k ((hcyc_s j).symm.trans (((hVc (cycDart j) (cycDart k)).mp hsrc).trans (hcyc_s k)))
      subst hjk; rfl
    · rintro rfl; exact ⟨⟨k, rfl⟩, rfl⟩
  have hprev_tgt : ∀ k : Fin m,
      M_or.tgt (cycFwd ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩) = M_or.src (cycFwd k) := fun k => by
    apply (hVc _ _).mpr; rw [hαc, hcyc_t, hcyc_s]
    have hmod : ((k.1 + m - 1) % m + 1) % m = k.1 := by
      rw [Nat.mod_add_mod, show k.1 + m - 1 + 1 = k.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
    simp only [hmod]
  have hin_eq_one : ∀ k : Fin m,
      C.filter (fun e => M_or.tgt e = M_or.src (cycFwd k)) =
        {cycFwd ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩} := by
    intro k; let kp : Fin m := ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩; ext e
    simp only [Finset.mem_filter, Finset.mem_singleton, C, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, htgt⟩
      have hM : Cverts[(j.1 + 1) % m]'(Nat.mod_lt _ (by omega)) = Cverts[k.1]'k.2 := by
        rw [← hcyc_t j, ← hαc, ← hcyc_s k]; exact (hVc (M_c.α (cycDart j)) (cycDart k)).mp htgt
      have hjk : (j.1 + 1) % m = k.1 := congrArg Fin.val (hCv_inj ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ k hM)
      have hj_eq : j = kp := Fin.ext (by
        dsimp only [kp]; have hj_lt := j.2
        by_cases h1 : j.1 + 1 < m
        · rw [Nat.mod_eq_of_lt h1] at hjk
          rw [← hjk, show j.1 + 1 + m - 1 = j.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
        · have hj' : j.1 = m - 1 := by omega
          rw [hj', show m - 1 + 1 = m by omega, Nat.mod_self] at hjk
          rw [← hjk, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; exact hj')
      subst hj_eq; rfl
    · rintro rfl; exact ⟨⟨kp, rfl⟩, hprev_tgt k⟩
  have hC_simple : M_or.IsSimpleDicycle C := by
    refine ⟨⟨⟨cycFwd ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩, fun w => ?_⟩,
      fun w => ?_, fun C' hsub hC' => ?_⟩
    · by_cases hw : ∃ k : Fin m, M_or.src (cycFwd k) = w
      · obtain ⟨k, rfl⟩ := hw; unfold OrientedCombMap.outDegC OrientedCombMap.inDegC
        rw [hout_eq_one k, hin_eq_one k, Finset.card_singleton, Finset.card_singleton]
      · push Not at hw
        have ho : C.filter (fun e => M_or.src e = w) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
          obtain ⟨heC, hsw⟩ := Finset.mem_filter.mp he; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp heC; exact hw k hsw
        have hi : C.filter (fun e => M_or.tgt e = w) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
          obtain ⟨heC, htw⟩ := Finset.mem_filter.mp he; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp heC
          have heq_src : M_or.src (cycFwd ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) = M_or.tgt (cycFwd k) :=
            (hVc _ _).mpr (by rw [hcyc_s, hαc, hcyc_t k])
          exact hw _ (heq_src.trans htw)
        unfold OrientedCombMap.outDegC OrientedCombMap.inDegC; rw [ho, hi]
    · by_cases hw : ∃ k : Fin m, M_or.src (cycFwd k) = w
      · obtain ⟨k, rfl⟩ := hw; unfold OrientedCombMap.outDegC; rw [hout_eq_one k, Finset.card_singleton]
      · push Not at hw
        have ho : C.filter (fun e => M_or.src e = w) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
          obtain ⟨heC, hsw⟩ := Finset.mem_filter.mp he; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp heC; exact hw k hsw
        unfold OrientedCombMap.outDegC; rw [ho]; simp
    · obtain ⟨e₀, he₀⟩ := hC'.1
      obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp (hsub he₀)
      have hreach_k : ∀ r : ℕ, cycFwd ⟨(k₀.1 + r) % m, Nat.mod_lt _ (by omega)⟩ ∈ C' := by
        intro r
        induction r with
        | zero =>
          have h0 : (⟨(k₀.1 + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k₀ :=
            Fin.ext (by simp [Nat.mod_eq_of_lt k₀.2])
          rwa [h0]
        | succ r ihr =>
          let kr : Fin m := ⟨(k₀.1 + r) % m, Nat.mod_lt _ (by omega)⟩
          let kn : Fin m := ⟨(k₀.1 + (r + 1)) % m, Nat.mod_lt _ (by omega)⟩
          have htgt_eq : M_or.tgt (cycFwd kr) = M_or.src (cycFwd kn) := (hVc _ _).mpr (by
            rw [hαc, hcyc_t kr, hcyc_s kn]
            have hmod : ((k₀.1 + r) % m + 1) % m = (k₀.1 + (r + 1)) % m := by rw [Nat.mod_add_mod, Nat.add_assoc]
            simp only [kr, kn, hmod])
          have hout_pos : 0 < M_or.outDegC C' (M_or.src (cycFwd kn)) := by
            rw [hC'.2]; exact Finset.card_pos.mpr ⟨cycFwd kr, Finset.mem_filter.mpr ⟨ihr, htgt_eq⟩⟩
          obtain ⟨e', he'⟩ := Finset.card_pos.mp hout_pos
          obtain ⟨he'C', he'src⟩ := Finset.mem_filter.mp he'
          have he'_in : e' ∈ C.filter (fun e => M_or.src e = M_or.src (cycFwd kn)) :=
            Finset.mem_filter.mpr ⟨hsub he'C', he'src⟩
          rw [hout_eq_one kn, Finset.mem_singleton] at he'_in; rwa [← he'_in]
      refine Finset.Subset.antisymm hsub fun e he => ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      have hr := hreach_k ((j.1 + m - k₀.1) % m)
      have hj_eq : (⟨(k₀.1 + (j.1 + m - k₀.1) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j :=
        Fin.ext (by
          dsimp only; have hk0_lt := k₀.2; have hj_lt := j.2
          rw [Nat.add_mod_mod, show k₀.1 + (j.1 + m - k₀.1) = j.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt])
      rwa [hj_eq] at hr
  obtain ⟨U, hU_shore, hU_out⟩ := M_or.exists_dual_dicut_of_simple_dicycle hconn hPc hC_simple
  have h1_in : M_or.faceOf (M_or.α (d 1)) ∈ U := by
    have he0_mem : cycFwd ⟨0, by omega⟩ ∈ M_or.dualOutDarts U := by
      rw [hU_out]; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    have hf0 : M_or.faceOf (d 0) ∈ U := by rw [← hcyc_0]; exact (Finset.mem_filter.mp he0_mem).2.1
    rw [← hd_step01, M_or.faceOf_α_σ (d 0)]; exact hf0
  have h3_out : M_or.faceOf (M_or.α (d 3)) ∉ U := by
    have hel_mem : cycFwd ⟨m - 1, by omega⟩ ∈ M_or.dualOutDarts U := by
      rw [hU_out]; exact Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, rfl⟩
    have hf2 : M_or.faceOf (d 2) ∉ U := by
      have h := (Finset.mem_filter.mp hel_mem).2.2
      change M_or.faceOf (M_c.α (cycDart ⟨m - 1, by omega⟩)) ∉ U at h
      rwa [hcyc_last, M_c.α_invol] at h
    rw [← hd_step23, M_or.faceOf_α_σ (d 2)]; exact hf2
  have hwall : ∀ x : D_c, x ∉ C_raw → M_c.α x ∉ C_raw →
      (M_or.faceOf x ∈ U ↔ M_or.faceOf (M_or.α x) ∈ U) := by
    intro x hx hαx
    have hfwd_wall : ∀ e : M_or.FwdDarts, e.1 ∉ C_raw →
        (M_or.faceOf e.1 ∈ U ↔ M_or.faceOf (M_or.α e.1) ∈ U) := fun e he_not => by
      have hnot_out : e ∉ M_or.dualOutDarts U := by
        rw [hU_out]; intro hmem; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
        exact he_not (by rw [← hk]; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
      have hnot_in : e ∉ M_or.dualInDarts U := by rw [hU_shore.2.2]; exact Finset.notMem_empty e
      simp only [OrientedCombMap.dualOutDarts, OrientedCombMap.dualInDarts,
        Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnot_out hnot_in
      exact ⟨hnot_out, fun hα => by by_contra hxU; exact hnot_in hxU hα⟩
    cases hd : M_or.dir x
    · have hα_dir : M_or.dir (M_or.α x) = true := by rw [M_or.dir_α, hd]; rfl
      simpa [M_or.α_invol] using (hfwd_wall ⟨M_or.α x, hα_dir⟩ hαx).symm
    · exact hfwd_wall ⟨x, hd⟩ hx
  have hnot_C_of_vert : ∀ x : D_c, M.vertOf x.1.1 ∉ Cverts → x ∉ C_raw ∧ M_c.α x ∉ C_raw := fun x hnot =>
    ⟨fun hx => by obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx; exact hnot (by rw [← hk, hcyc_s k]; exact List.getElem_mem k.2),
     fun hαx => by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hαx
      have h1 : M.vertOf x.1.1 = M.vertOf (M.α (cycDart k).1.1) := by rw [hk, hαc, M.α_invol]
      exact hnot (by rw [h1, hcyc_t k]; exact List.getElem_mem (Nat.mod_lt _ (by omega)))⟩
  have hrot_inv : ∀ x y : D_c, M.vertOf x.1.1 ∉ Cverts →
      M_c.vertOf x = M_c.vertOf y → (M_or.faceOf x ∈ U ↔ M_or.faceOf y ∈ U) := by
    intro x y hxnot hxy
    obtain ⟨r, hr⟩ := (sameCycle_iff_exists_nat_pow M_c.σ x y).mp (orbitOf_eq_iff.mp hxy)
    subst hr; clear hxy
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      let z := (M_c.σ ^ r) x
      have hz_vert : M.vertOf z.1.1 = M.vertOf x.1.1 :=
        (hVc z x).mp (orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow M_c.σ x z).mpr ⟨r, rfl⟩).symm)
      have hzσ_vert : M.vertOf (M_c.σ z).1.1 = M.vertOf x.1.1 :=
        (hVc (M_c.σ z) x).mp ((M_c.vertOf_σ z).trans ((hVc z x).mpr hz_vert))
      have hnot_zσ := hnot_C_of_vert (M_c.σ z) (hzσ_vert.symm ▸ hxnot)
      have hstep : M_or.faceOf (M_or.σ z) ∈ U ↔ M_or.faceOf z ∈ U := by
        rw [hwall (M_c.σ z) hnot_zσ.1 hnot_zσ.2, M_or.faceOf_α_σ z]
      exact ihr.trans hstep.symm
  have hnot_Cverts_of_col : ∀ w : M.Vertex, w ∈ S.erase v →
      (c w = c (u 1) ∨ c w = c (u 3)) → w ∉ Cverts := fun w hwS hcol hwC => by
    rcases List.mem_cons.mp hwC with rfl | hwP
    · exact (Finset.mem_erase.mp hwS).1 rfl
    · rcases (hP_prop w hwP).2 with h0 | h2 <;> rcases hcol with h1 | h3
      · exact absurd (hcu_inj (h0.symm.trans h1)) (by decide)
      · exact absurd (hcu_inj (h0.symm.trans h3)) (by decide)
      · exact absurd (hcu_inj (h2.symm.trans h1)) (by decide)
      · exact absurd (hcu_inj (h2.symm.trans h3)) (by decide)
  have hreach_U : ∀ w : M.Vertex,
      KempeReach G (S.erase v) c (c (u 1)) (c (u 3)) (u 1) w →
      ∃ x : D_c, M.vertOf x.1.1 = w ∧ M_or.faceOf x ∈ U := by
    intro w hw
    induction hw with
    | refl => exact ⟨M_c.α (d 1), by rw [hαc], h1_in⟩
    | @tail a b _ hab ih =>
      obtain ⟨x, hx_vert, hxU⟩ := ih
      have ha_not : a ∉ Cverts := hnot_Cverts_of_col a hab.1 hab.2.2.2.1
      obtain ⟨e_raw, he_s, he_t⟩ := (hadj_iff a b).mp hab.2.2.1
      let y_S : D_S := ⟨e_raw, (hnot_del e_raw).mpr
        ⟨he_s.symm ▸ Finset.mem_of_mem_erase hab.1, he_t.symm ▸ Finset.mem_of_mem_erase hab.2.1⟩⟩
      have hy_vertS : M_S.vertOf y_S = M_S.vertOf x.1 := (hVS y_S x.1).mpr (he_s.trans hx_vert.symm)
      have hy_comp : M_S.compOf y_S = comp :=
        (M_S.compOf_eq_iff.mpr (M_S.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp hy_vertS))).trans x.2
      let y : D_c := ⟨y_S, hy_comp⟩
      have hyU : M_or.faceOf y ∈ U :=
        (hrot_inv x y (hx_vert.symm ▸ ha_not) ((hVc x y).mpr (hx_vert.trans he_s.symm))).mp hxU
      have hnot_y := hnot_C_of_vert y (he_s.symm ▸ ha_not)
      exact ⟨M_c.α y, by rw [hαc]; exact he_t, (hwall y hnot_y.1 hnot_y.2).mp hyU⟩
  obtain ⟨x3, hx3_vert, hx3U⟩ := hreach_U (u 3) h13
  have hu3_not : u 3 ∉ Cverts := hnot_Cverts_of_col (u 3) (hu_mem 3).1 (Or.inr rfl)
  exact h3_out ((hrot_inv x3 (M_c.α (d 3)) (hx3_vert.symm ▸ hu3_not)
    ((hVc x3 (M_c.α (d 3))).mpr (hx3_vert.trans (by rw [hαc])))).mp hx3U)

/-- **Theorem A.1(2) (`fourDegenerate_planar_four_colorable` — ZERO 4CT!):**
Every 4-degenerate simple planar combinatorial map `M` has a constructive proper vertex
4-coloring `c : M.Vertex → Fin 4` via degree-`≤ 4` peeling and single cyclic Kempe swaps,
using purely algebraic genus-0 cut–cycle duality (zero 4CT, zero Borodin, zero topology). -/
theorem fourDegenerate_planar_four_colorable {M : CombMap D}
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (h4deg : ∀ S : Finset M.Vertex, S.Nonempty →
      ∃ v ∈ S, (S.filter (M.toSimpleGraph.Adj v)).card ≤ 4) :
    ∃ c : M.Vertex → Fin 4, ∀ d : D, c (M.vertOf d) ≠ c (M.vertOf (M.α d)) := by
  let G := M.toSimpleGraph
  suffices hS_col : ∀ (n : ℕ) (S : Finset M.Vertex), S.card = n →
      ∃ c : M.Vertex → Fin 4, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y by
    obtain ⟨c, hc⟩ := hS_col (Fintype.card M.Vertex) Finset.univ Finset.card_univ
    exact ⟨c, fun d => hc (M.vertOf d) (Finset.mem_univ _) (M.vertOf (M.α d)) (Finset.mem_univ _)
      ⟨hS.1 d, d, rfl, rfl⟩⟩
  intro n
  induction n with
  | zero =>
    intro S hScard
    exact ⟨fun _ => 0, fun x hx => absurd (Finset.card_eq_zero.mp hScard ▸ hx) (Finset.notMem_empty x)⟩
  | succ k ih =>
    intro S hScard
    obtain ⟨v, hvS, hvdeg⟩ := h4deg S (Finset.card_pos.mp (by omega))
    have hcard_er : (S.erase v).card = k := by rw [Finset.card_erase_of_mem hvS, hScard]; rfl
    obtain ⟨c, hc_prop⟩ := ih (S.erase v) hcard_er
    let N : Finset M.Vertex := S.filter (G.Adj v)
    have extend_free : ∀ (c' : M.Vertex → Fin 4) (col : Fin 4),
        (∀ x ∈ S.erase v, ∀ y ∈ S.erase v, G.Adj x y → c' x ≠ c' y) →
        (∀ w ∈ N, c' w ≠ col) →
        ∃ χ : M.Vertex → Fin 4, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → χ x ≠ χ y := by
      intro c' col hc' hfree
      refine ⟨Function.update c' v col, fun x hx y hy hxy => ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := (G.ne_of_adj hxy).symm
        rw [Function.update_self, Function.update_of_ne hyv]
        exact (hfree y (Finset.mem_filter.mpr ⟨hy, hxy⟩)).symm
      · by_cases hyv : y = v
        · subst hyv
          rw [Function.update_self, Function.update_of_ne hxv]
          exact hfree x (Finset.mem_filter.mpr ⟨hx, hxy.symm⟩)
        · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc' x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy
    by_cases hfree : ∃ col : Fin 4, ∀ w ∈ N, c w ≠ col
    · obtain ⟨col, hcol⟩ := hfree
      exact extend_free c col hc_prop hcol
    · push Not at hfree
      -- All 4 colors appear on `N`, forcing `N.card = 4`!
      have hN_card4 : N.card = 4 := by
        have hsurj : (N.image c) = Finset.univ := by
          ext col; simp only [Finset.mem_image, Finset.mem_univ, iff_true]; exact hfree col
        have hle4 : 4 ≤ N.card := by
          calc 4 = (Finset.univ : Finset (Fin 4)).card := by simp
            _ = (N.image c).card := by rw [hsurj]
            _ ≤ N.card := Finset.card_image_le
        have hN_le : N.card ≤ 4 := hvdeg
        omega
      obtain ⟨u, hu_mem, hu_inj, hsep⟩ := planar_deg4_kempe_separation hP hS S v hvS hN_card4
      have hN_eq : N = Finset.univ.image u := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hu_mem i).1, (hu_mem i).2⟩
        · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin, hN_card4]
      -- All 4 neighbors `u 0, u 1, u 2, u 3` carry pairwise distinct colors.
      have hcu_inj : Function.Injective (fun i : Fin 4 => c (u i)) := by
        have hsurj : Function.Surjective (fun i : Fin 4 => c (u i)) := fun col => by
          obtain ⟨w, hwN, hwc⟩ := hfree col
          rw [hN_eq] at hwN
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwN
          exact ⟨i, hwc⟩
        exact Finite.injective_iff_surjective.mpr hsurj
      -- Lift `c` into `Fin 5` via `Fin.castSucc` to reuse `kempeSwap` and `kempeSwap_proper`!
      let c5 : M.Vertex → Fin 5 := fun x => (c x).castSucc
      have hc5_prop : ∀ x ∈ S.erase v, ∀ y ∈ S.erase v, G.Adj x y → c5 x ≠ c5 y := fun x hx y hy hxy h =>
        hc_prop x hx y hy hxy (Fin.castSucc_injective 4 h)
      have hc5_inj : Function.Injective (fun i : Fin 4 => c5 (u i)) :=
        (Fin.castSucc_injective 4).comp hcu_inj
      have hswap_helper : ∀ (p q : Fin 4), p ≠ q →
          ¬ KempeReach G (S.erase v) c5 (c5 (u p)) (c5 (u q)) (u p) (u q) →
          ∃ χ : M.Vertex → Fin 4, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → χ x ≠ χ y := by
        intro p q hpq hno_reach
        let a5 := c5 (u p)
        let b5 := c5 (u q)
        have hab5 : a5 ≠ b5 := fun h => hpq (hc5_inj h)
        let c5' := kempeSwap G (S.erase v) c5 a5 b5 (u p)
        have hc5'_lt4 : ∀ x : M.Vertex, (c5' x).1 < 4 := fun x => by
          dsimp only [c5', kempeSwap, a5, b5, c5]
          split_ifs <;> simp [(c x).2, (c (u p)).2, (c (u q)).2]
        let c' : M.Vertex → Fin 4 := fun x => ⟨(c5' x).1, hc5'_lt4 x⟩
        have hc'_prop : ∀ x ∈ S.erase v, ∀ y ∈ S.erase v, G.Adj x y → c' x ≠ c' y := fun x hx y hy hxy h => by
          have hval : (c' x).1 = (c' y).1 := congrArg Fin.val h
          exact kempeSwap_proper hab5 (Or.inl rfl) hc5_prop x hx y hy hxy (Fin.ext hval)
        refine extend_free c' (c (u p)) hc'_prop fun w hwN => ?_
        rw [hN_eq] at hwN
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwN
        intro hcol
        have hval : (c' (u i)).1 = (c (u p)).1 := congrArg Fin.val hcol
        have h5 : c5' (u i) = a5 := Fin.ext hval
        dsimp only [c5', kempeSwap] at h5
        by_cases hr : KempeReach G (S.erase v) c5 a5 b5 (u p) (u i)
        · rw [ite_eq_left hr] at h5
          by_cases hia : c5 (u i) = a5
          · rw [ite_eq_left hia] at h5; exact hab5 h5.symm
          · rw [ite_eq_right hia] at h5
            have hia_contr : c5 (u i) = c5 (u p) := by
              have hcol_r : ∀ w : M.Vertex, KempeReach G (S.erase v) c5 a5 b5 (u p) w →
                  c5 w = a5 ∨ c5 w = b5 := fun w hw => by
                induction hw with
                | refl => exact Or.inl rfl
                | tail _ hstep _ => exact hstep.2.2.2.2
              rcases hcol_r (u i) hr with h1 | h2
              · exact h1
              · exfalso
                have hiq : i = q := hc5_inj h2
                subst hiq; exact hno_reach hr
            have hip : i = p := hc5_inj hia_contr
            exact hia (congrArg (fun j => c5 (u j)) hip)
        · rw [ite_eq_right hr] at h5
          have hip : i = p := hc5_inj h5
          exact hr (hip ▸ Relation.ReflTransGen.refl)
      rcases hsep c5 hc5_prop hc5_inj with hno02 | hno13
      · exact hswap_helper 0 2 (by decide) hno02
      · exact hswap_helper 1 3 (by decide) hno13

end FourDegenerateFourColor

/-! ## Section 3: Theorem A.1(3) — `C₄`-Free (`≤ 84 / 37`) & Diamond-Free No-Dir-`C₄` (`≤ 30 / 13`) -/

section SparsePlanarDensities

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Unified Planar Bridge/Pendant/Isolated-Edge Drop (`V' - C' = (V - C) - 1`):**
In ANY planar combinatorial map `M`, whenever a dart `d₀` satisfies `M.faceOf d₀ = M.faceOf (M.α d₀)`
(covering bridges, pendant edges, and isolated edges uniformly!), deleting edge `{d₀, α d₀}` drops
`numVertices - numComps` by exactly `1` while dropping `numEdges` by `1`. -/
lemma planar_deleteEdge_sameFace_vc_drop (M : CombMap D) (hP : M.IsPlanarMap) (d₀ : D)
    (hsame : M.faceOf d₀ = M.faceOf (M.α d₀)) :
    let M' := M.deleteEdge d₀
    (M'.numVertices : ℤ) - (M'.numComps : ℤ) = (M.numVertices : ℤ) - (M.numComps : ℤ) - 1 := by
  intro M'
  let d₁ := M.α d₀
  have hne : d₀ ≠ d₁ := (M.α_ne d₀).symm
  let ψ := M.φ * Equiv.swap d₀ d₁
  have hP' : M'.IsPlanarMap := M.isPlanarMap_deleteEdge hP d₀
  have hg : 2 * (M.numComps : ℤ) = M.eulerChar := by unfold CombMap.IsPlanarMap at hP; linarith
  have hg' : 2 * (M'.numComps : ℤ) = M'.eulerChar := by unfold CombMap.IsPlanarMap at hP'; linarith
  have hψ_d0 : ψ d₀ = M.σ⁻¹ d₀ := by
    change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ d₀)) = M.σ⁻¹ d₀; simp [d₁, M.α_invol]
  have hψ_d1 : ψ d₁ = M.σ⁻¹ d₁ := by
    change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ d₁)) = M.σ⁻¹ d₁; simp [d₁]
  have hvdrop : (M.numVertices : ℤ) - (M'.numVertices : ℤ) =
      if M.σ d₀ = d₀ ∧ M.σ d₁ = d₁ then 2
      else if (M.σ d₀ = d₀ ∧ M.σ d₁ ≠ d₁) ∨ (M.σ d₀ ≠ d₀ ∧ M.σ d₁ = d₁) ∨
              (M.σ d₀ = d₁ ∧ M.σ d₁ = d₀) then 1
      else 0 := numOrbits_spliceOutPair M.σ hne
  have hfdrop : (numOrbits ψ : ℤ) - (M'.numFaces : ℤ) =
      if M.σ d₀ = d₀ ∧ M.σ d₁ = d₁ then 2
      else if (M.σ d₀ = d₀ ∧ M.σ d₁ ≠ d₁) ∨ (M.σ d₀ ≠ d₀ ∧ M.σ d₁ = d₁) ∨
              (M.σ d₀ = d₁ ∧ M.σ d₁ = d₀) then 1
      else 0 := by
    have h1 : M'.numFaces = numOrbits (spliceOutPair ψ hne) := by
      unfold CombMap.numFaces; rw [M.deleteEdge_φ d₀]
    rw [h1, numOrbits_spliceOutPair ψ hne]
    have ha : ψ d₀ = d₀ ↔ M.σ d₀ = d₀ := by
      rw [hψ_d0]; constructor <;> intro h
      · have := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; exact this.symm
      · exact M.σ.injective (by simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]; exact h.symm)
    have hb : ψ d₁ = d₁ ↔ M.σ d₁ = d₁ := by
      rw [hψ_d1]; constructor <;> intro h
      · have := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; exact this.symm
      · exact M.σ.injective (by simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]; exact h.symm)
    have h2 : (ψ d₀ = d₁ ∧ ψ d₁ = d₀) ↔ (M.σ d₀ = d₁ ∧ M.σ d₁ = d₀) := by
      rw [hψ_d0, hψ_d1]
      constructor <;> rintro ⟨p, q⟩
      · exact ⟨(congrArg M.σ q).symm.trans (by simp), (congrArg M.σ p).symm.trans (by simp)⟩
      · exact ⟨M.σ.injective (by simpa [Equiv.Perm.inv_def] using q.symm),
               M.σ.injective (by simpa [Equiv.Perm.inv_def] using p.symm)⟩
    simp only [ne_eq, ha, hb, h2]
  have hsc : M.φ.SameCycle d₀ d₁ := orbitOf_eq_iff.mp hsame
  have hfswap : (numOrbits ψ : ℤ) = (M.numFaces : ℤ) + 1 := by
    have h := numOrbits_mul_swap M.φ hne; rw [ite_eq_left hsc] at h; exact h
  have hed : (M.numEdges : ℤ) - (M'.numEdges : ℤ) = 1 := by
    have h := M.deleteEdge_numEdges d₀; change M'.numEdges + 1 = M.numEdges at h; omega
  unfold CombMap.eulerChar at hg hg'
  omega

/-- A simple `CombMap` with no 4-cycles in its underlying graph. -/
def IsC4FreeMap (M : CombMap D) : Prop :=
  ∀ v₀ v₁ v₂ v₃ : M.Vertex,
    v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
    M.toSimpleGraph.Adj v₀ v₁ → M.toSimpleGraph.Adj v₁ v₂ →
    M.toSimpleGraph.Adj v₂ v₃ → M.toSimpleGraph.Adj v₃ v₀ → False

/-- A simple `CombMap` with no diamond (`K₄ - e`, two distinct triangles sharing an edge). -/
def IsDiamondFreeMap (M : CombMap D) : Prop :=
  ∀ u v w₁ w₂ : M.Vertex,
    u ≠ v → u ≠ w₁ → u ≠ w₂ → v ≠ w₁ → v ≠ w₂ → w₁ ≠ w₂ →
    M.toSimpleGraph.Adj u v →
    M.toSimpleGraph.Adj u w₁ → M.toSimpleGraph.Adj v w₁ →
    M.toSimpleGraph.Adj u w₂ → M.toSimpleGraph.Adj v w₂ → False

lemma isDiamondFreeMap_of_isC4FreeMap {M : CombMap D} (h : IsC4FreeMap M) : IsDiamondFreeMap M :=
  fun u v w₁ w₂ huv huw1 huw2 hvw1 hvw2 hw12 _ hu1 hv1 hu2 hv2 =>
    h u w₁ v w₂ huw1 huv huw2 hvw1.symm hw12 hvw2 hu1 hv1.symm hv2 hu2.symm

/-- Deleting an edge preserves `IsC4FreeMap` and `IsDiamondFreeMap`. -/
private lemma deleteEdge_preserves_c4Free {M : CombMap D} (hS : M.IsSimpleMap)
    (hC4 : IsC4FreeMap M) (d₀ : D) : IsC4FreeMap (M.deleteEdge d₀) := by
  let M' := M.deleteEdge d₀
  have hS' : M'.IsSimpleMap := M.isSimpleMap_deleteEdge hS d₀
  let proj : M'.Vertex → M.Vertex := Quotient.lift (fun x => M.vertOf x.1)
    (fun x y hsc => (M.deleteEdge_vertOf_eq_iff d₀ x y).mp (orbitOf_eq_iff.mpr hsc))
  have hproj_inj : Function.Injective proj := fun a b h => by
    obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ a
    obtain ⟨y, rfl⟩ := orbitOf_surjective M'.σ b
    exact (M.deleteEdge_vertOf_eq_iff d₀ x y).mpr h
  have hproj_adj : ∀ a b : M'.Vertex, M'.toSimpleGraph.Adj a b → M.toSimpleGraph.Adj (proj a) (proj b) := by
    intro a b hab
    obtain ⟨x, hx1, hx2⟩ := (M'.toSimpleGraph_adj_iff_of_simple hS').mp hab
    have ha : proj a = M.vertOf x.1 := by rw [← hx1]; rfl
    have hb : proj b = M.vertOf (M.α x.1) := by rw [← hx2]; rfl
    rw [ha, hb]; exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨x.1, rfl, rfl⟩
  intro v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 a01 a12 a23 a30
  exact hC4 (proj v₀) (proj v₁) (proj v₂) (proj v₃)
    (fun h => h01 (hproj_inj h)) (fun h => h02 (hproj_inj h)) (fun h => h03 (hproj_inj h))
    (fun h => h12 (hproj_inj h)) (fun h => h13 (hproj_inj h)) (fun h => h23 (hproj_inj h))
    (hproj_adj _ _ a01) (hproj_adj _ _ a12) (hproj_adj _ _ a23) (hproj_adj _ _ a30)

private lemma deleteEdge_preserves_diamondFree {M : CombMap D} (hS : M.IsSimpleMap)
    (hDia : IsDiamondFreeMap M) (d₀ : D) : IsDiamondFreeMap (M.deleteEdge d₀) := by
  let M' := M.deleteEdge d₀
  have hS' : M'.IsSimpleMap := M.isSimpleMap_deleteEdge hS d₀
  let proj : M'.Vertex → M.Vertex := Quotient.lift (fun x => M.vertOf x.1)
    (fun x y hsc => (M.deleteEdge_vertOf_eq_iff d₀ x y).mp (orbitOf_eq_iff.mpr hsc))
  have hproj_inj : Function.Injective proj := fun a b h => by
    obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ a
    obtain ⟨y, rfl⟩ := orbitOf_surjective M'.σ b
    exact (M.deleteEdge_vertOf_eq_iff d₀ x y).mpr h
  have hproj_adj : ∀ a b : M'.Vertex, M'.toSimpleGraph.Adj a b → M.toSimpleGraph.Adj (proj a) (proj b) := by
    intro a b hab
    obtain ⟨x, hx1, hx2⟩ := (M'.toSimpleGraph_adj_iff_of_simple hS').mp hab
    have ha : proj a = M.vertOf x.1 := by rw [← hx1]; rfl
    have hb : proj b = M.vertOf (M.α x.1) := by rw [← hx2]; rfl
    rw [ha, hb]; exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨x.1, rfl, rfl⟩
  intro u v w₁ w₂ huv hu1 hu2 hv1 hv2 h12 auv au1 av1 au2 av2
  exact hDia (proj u) (proj v) (proj w₁) (proj w₂)
    (fun h => huv (hproj_inj h)) (fun h => hu1 (hproj_inj h)) (fun h => hu2 (hproj_inj h))
    (fun h => hv1 (hproj_inj h)) (fun h => hv2 (hproj_inj h)) (fun h => h12 (hproj_inj h))
    (hproj_adj _ _ auv) (hproj_adj _ _ au1) (hproj_adj _ _ av1) (hproj_adj _ _ au2) (hproj_adj _ _ av2)

private lemma compSub_preserves_c4Free {M : CombMap D} (hS : M.IsSimpleMap)
    (hC4 : IsC4FreeMap M) (c : M.Comp) : IsC4FreeMap (M.compSub c) := by
  let Mc := M.compSub c
  have hSc : Mc.IsSimpleMap := M.isSimpleMap_compSub hS c
  let proj : Mc.Vertex → M.Vertex := Quotient.lift (fun x => M.vertOf x.1)
    (fun x y hsc => (M.compSub_vertOf_eq_iff c x y).mp (orbitOf_eq_iff.mpr hsc))
  have hproj_inj : Function.Injective proj := fun a b h => by
    obtain ⟨x, rfl⟩ := orbitOf_surjective Mc.σ a
    obtain ⟨y, rfl⟩ := orbitOf_surjective Mc.σ b
    exact (M.compSub_vertOf_eq_iff c x y).mpr h
  have hproj_adj : ∀ a b : Mc.Vertex, Mc.toSimpleGraph.Adj a b → M.toSimpleGraph.Adj (proj a) (proj b) := by
    intro a b hab
    obtain ⟨x, hx1, hx2⟩ := (Mc.toSimpleGraph_adj_iff_of_simple hSc).mp hab
    have ha : proj a = M.vertOf x.1 := by rw [← hx1]; rfl
    have hb : proj b = M.vertOf (M.α x.1) := by rw [← hx2]; rfl
    rw [ha, hb]; exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨x.1, rfl, rfl⟩
  intro v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 a01 a12 a23 a30
  exact hC4 (proj v₀) (proj v₁) (proj v₂) (proj v₃)
    (fun h => h01 (hproj_inj h)) (fun h => h02 (hproj_inj h)) (fun h => h03 (hproj_inj h))
    (fun h => h12 (hproj_inj h)) (fun h => h13 (hproj_inj h)) (fun h => h23 (hproj_inj h))
    (hproj_adj _ _ a01) (hproj_adj _ _ a12) (hproj_adj _ _ a23) (hproj_adj _ _ a30)

private lemma compSub_preserves_diamondFree {M : CombMap D} (hS : M.IsSimpleMap)
    (hDia : IsDiamondFreeMap M) (c : M.Comp) : IsDiamondFreeMap (M.compSub c) := by
  let Mc := M.compSub c
  have hSc : Mc.IsSimpleMap := M.isSimpleMap_compSub hS c
  let proj : Mc.Vertex → M.Vertex := Quotient.lift (fun x => M.vertOf x.1)
    (fun x y hsc => (M.compSub_vertOf_eq_iff c x y).mp (orbitOf_eq_iff.mpr hsc))
  have hproj_inj : Function.Injective proj := fun a b h => by
    obtain ⟨x, rfl⟩ := orbitOf_surjective Mc.σ a
    obtain ⟨y, rfl⟩ := orbitOf_surjective Mc.σ b
    exact (M.compSub_vertOf_eq_iff c x y).mpr h
  have hproj_adj : ∀ a b : Mc.Vertex, Mc.toSimpleGraph.Adj a b → M.toSimpleGraph.Adj (proj a) (proj b) := by
    intro a b hab
    obtain ⟨x, hx1, hx2⟩ := (Mc.toSimpleGraph_adj_iff_of_simple hSc).mp hab
    have ha : proj a = M.vertOf x.1 := by rw [← hx1]; rfl
    have hb : proj b = M.vertOf (M.α x.1) := by rw [← hx2]; rfl
    rw [ha, hb]; exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨x.1, rfl, rfl⟩
  intro u v w₁ w₂ huv hu1 hu2 hv1 hv2 h12 auv au1 av1 au2 av2
  exact hDia (proj u) (proj v) (proj w₁) (proj w₂)
    (fun h => huv (hproj_inj h)) (fun h => hu1 (hproj_inj h)) (fun h => hu2 (hproj_inj h))
    (fun h => hv1 (hproj_inj h)) (fun h => hv2 (hproj_inj h)) (fun h => h12 (hproj_inj h))
    (hproj_adj _ _ auv) (hproj_adj _ _ au1) (hproj_adj _ _ av1) (hproj_adj _ _ au2) (hproj_adj _ _ av2)

/-- In any `CombMap`, `M.vertOf (M.φ d) = M.vertOf (M.α d)`. -/
lemma combMap_vertOf_φ (M : CombMap D) (d : D) : M.vertOf (M.φ d) = M.vertOf (M.α d) := by
  have h1 : M.σ (M.φ d) = M.α d := by simp [CombMap.φ_apply]
  rw [← h1, M.vertOf_σ]

/-- In any simple bridgeless `CombMap`, every vertex has degree `≥ 2`. -/
lemma simple_bridgeless_vertexDeg_ge_two {M : CombMap D}
    (hbr : ∀ d : D, M.faceOf d ≠ M.faceOf (M.α d)) (v : M.Vertex) : 2 ≤ M.vertexDeg v := by
  obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ v
  have hne : M.σ d ≠ d := fun hfix => by
    have hφ : M.φ (M.α d) = d := by
      rw [CombMap.φ_apply, M.α_invol]
      exact M.σ.injective (by simpa using hfix.symm)
    exact hbr d (calc M.faceOf d = M.faceOf (M.φ (M.α d)) := by rw [hφ]
      _ = M.faceOf (M.α d) := M.faceOf_φ (M.α d))
  have hsub : ({d, M.σ d} : Finset D) ⊆ Finset.univ.filter (fun x => orbitOf M.σ x = orbitOf M.σ d) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.vertOf_σ d⟩
  calc 2 = ({d, M.σ d} : Finset D).card := (Finset.card_pair hne.symm).symm
    _ ≤ M.vertexDeg (orbitOf M.σ d) := Finset.card_le_card hsub

/-- In any simple bridgeless `CombMap`, every 4-face has 4 pairwise distinct vertices forming a `C₄`! -/
lemma simple_bridgeless_fourFace_c4 {M : CombMap D} (hS : M.IsSimpleMap)
    (hbr : ∀ d : D, M.faceOf d ≠ M.faceOf (M.α d))
    (f : M.Face) (hf4 : M.faceDeg f = 4) : ¬ IsC4FreeMap M := by
  intro hC4
  obtain ⟨d, rfl⟩ := orbitOf_surjective M.φ f
  have horb := orbit_pow_bijection_local M.φ d
  have hdeg : orbitSize M.φ (orbitOf M.φ d) = 4 := hf4
  let e : Fin 4 → D := fun i => (M.φ ^ i.1) d
  let v : Fin 4 → M.Vertex := fun i => M.vertOf (e i)
  have he_step : ∀ i : Fin 4, M.φ (e i) = e (i + 1) := by
    intro i; fin_cases i
    · simp [e]
    · change M.φ ((M.φ ^ 1) d) = (M.φ ^ 2) d; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · change M.φ ((M.φ ^ 2) d) = (M.φ ^ 3) d; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · change M.φ ((M.φ ^ 3) d) = (M.φ ^ 0) d
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show (3 + 1 : ℕ) = 4 by rfl, ← hdeg, horb.2.1]; simp
  have he_tgt : ∀ i : Fin 4, M.vertOf (M.α (e i)) = v (i + 1) := fun i => by
    rw [← combMap_vertOf_φ, he_step i]
  have hadj : ∀ i : Fin 4, M.toSimpleGraph.Adj (v i) (v (i + 1)) := fun i =>
    (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨e i, rfl, he_tgt i⟩
  have hne_adj : ∀ i : Fin 4, v i ≠ v (i + 1) := fun i => (M.toSimpleGraph.ne_of_adj (hadj i))
  have hne_opp : ∀ i : Fin 4, v i ≠ v (i + 2) := fun i heq => by
    -- `e i` goes `v i → v (i + 1)` and `e (i + 1)` goes `v (i + 1) → v (i + 2) = v i`,
    -- so by simplicity `e (i + 1) = M.α (e i)`, forcing a bridge `faceOf (e i) = faceOf (α (e i))`!
    have hidx : (i + 1) + 1 = i + 2 := add_assoc i 1 1
    have hα_eq : e (i + 1) = M.α (e i) := hS.2 (e (i + 1)) (M.α (e i))
      (he_tgt i).symm (by rw [he_tgt (i + 1), hidx, M.α_invol]; exact heq.symm)
    have hsame : M.faceOf (e i) = M.faceOf (M.α (e i)) := by
      rw [← hα_eq, ← he_step i]
      exact (M.faceOf_φ (e i)).symm
    exact hbr (e i) hsame
  exact hC4 (v 0) (v 1) (v 2) (v 3) (hne_adj 0) (hne_opp 0) (hne_adj 3).symm
    (hne_adj 1) (hne_opp 1) (hne_adj 2) (hadj 0) (hadj 1) (hadj 2) (hadj 3)

/-- In a connected simple bridgeless diamond-free `CombMap`, if two 3-faces share an edge `{d, α d}`,
then `M` is the single triangle `K₃` (`M.numEdges ≤ 3 ∧ 3 ≤ M.numVertices`). -/
private lemma simple_connected_diamondFree_adj_threeFaces_k3 {M : CombMap D}
    (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    (hDia : IsDiamondFreeMap M) (d : D)
    (hf1 : M.faceDeg (M.faceOf d) = 3) (hf2 : M.faceDeg (M.faceOf (M.α d)) = 3) :
    M.numEdges ≤ 3 ∧ 3 ≤ M.numVertices := by
  have hper3 : ∀ x : D, M.faceDeg (M.faceOf x) = 3 → (M.φ ^ 3) x = x := fun x hx => by
    have horb := orbit_pow_bijection_local M.φ x
    have : orbitSize M.φ (orbitOf M.φ x) = 3 := hx
    rw [← this]; exact horb.2.1
  let d1 := M.φ d; let d2 := M.φ d1
  let e0 := M.α d; let e1 := M.φ e0; let e2 := M.φ e1
  have hd3 : M.φ d2 = d := by
    have := hper3 d hf1
    simpa [d1, d2, pow_succ', Equiv.Perm.mul_apply] using this
  have he3 : M.φ e2 = e0 := by
    have := hper3 e0 hf2
    simpa [e1, e2, pow_succ', Equiv.Perm.mul_apply] using this
  let u := M.vertOf d; let v := M.vertOf e0
  let w1 := M.vertOf d2; let w2 := M.vertOf e2
  have hd1_s : M.vertOf d1 = v := combMap_vertOf_φ M d
  have hd1_t : M.vertOf (M.α d1) = w1 := (combMap_vertOf_φ M d1).symm
  have hd2_t : M.vertOf (M.α d2) = u := by rw [← combMap_vertOf_φ M d2, hd3]
  have he1_s : M.vertOf e1 = u := by rw [combMap_vertOf_φ M e0]; simp [e0, M.α_invol, u]
  have he1_t : M.vertOf (M.α e1) = w2 := (combMap_vertOf_φ M e1).symm
  have he2_t : M.vertOf (M.α e2) = v := by rw [← combMap_vertOf_φ M e2, he3]
  have hadj_uv : M.toSimpleGraph.Adj u v := (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d, rfl, rfl⟩
  have hadj_vw1 : M.toSimpleGraph.Adj v w1 := (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d1, hd1_s, hd1_t⟩
  have hadj_w1u : M.toSimpleGraph.Adj w1 u := (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d2, rfl, hd2_t⟩
  have hadj_uw2 : M.toSimpleGraph.Adj u w2 := (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨e1, he1_s, he1_t⟩
  have hadj_w2v : M.toSimpleGraph.Adj w2 v := (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨e2, rfl, he2_t⟩
  have huv : u ≠ v := M.toSimpleGraph.ne_of_adj hadj_uv
  have huw1 : u ≠ w1 := (M.toSimpleGraph.ne_of_adj hadj_w1u).symm
  have hvw1 : v ≠ w1 := M.toSimpleGraph.ne_of_adj hadj_vw1
  have huw2 : u ≠ w2 := M.toSimpleGraph.ne_of_adj hadj_uw2
  have hvw2 : v ≠ w2 := (M.toSimpleGraph.ne_of_adj hadj_w2v).symm
  have hw_eq : w1 = w2 := by
    by_contra hne
    exact hDia u v w1 w2 huv huw1 huw2 hvw1 hvw2 hne
      hadj_uv hadj_w1u.symm hadj_vw1 hadj_uw2 hadj_w2v.symm
  -- Simplicity forces `e1 = M.α d2` and `e2 = M.α d1`, so `{d, d1, d2, e0, e1, e2}` is closed under `α` and `σ`!
  have he1_eq : e1 = M.α d2 := hS.2 e1 (M.α d2) (he1_s.trans hd2_t.symm)
    (by rw [he1_t, M.α_invol]; exact hw_eq.symm)
  have he2_eq : e2 = M.α d1 := hS.2 e2 (M.α d1) (by change w2 = M.vertOf (M.α d1); rw [← hw_eq, hd1_t])
    (by rw [he2_t, M.α_invol]; exact hd1_s.symm)
  let S6 : Finset D := {d, d1, d2, e0, e1, e2}
  have hS6_α : ∀ x ∈ S6, M.α x ∈ S6 := fun x hx => by
    simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he2_eq.symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he1_eq.symm))))
    · exact Or.inl (M.α_invol d)
    · rw [he1_eq, M.α_invol]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [he2_eq, M.α_invol]; exact Or.inr (Or.inl rfl)
  have hS6_φ : ∀ x ∈ S6, M.φ x ∈ S6 := fun x hx => by
    simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hd3]; exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rw [he3]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hS6_σinv : ∀ x ∈ S6, M.σ⁻¹ x ∈ S6 := fun x hx => by
    have : M.σ⁻¹ x = M.φ (M.α x) := by rw [CombMap.φ_apply, M.α_invol]
    rw [this]; exact hS6_φ _ (hS6_α x hx)
  -- Since `S6` is finite and `σ⁻¹` is injective, `S6` is closed under `σ` as well!
  have hS6_σ : ∀ x ∈ S6, M.σ x ∈ S6 := by
    have hbij : S6.image M.σ.symm = S6 :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun x hx => hS6_σinv x hx)
        (by rw [Finset.card_image_of_injective _ M.σ.symm.injective])
    intro x hx
    have hx' : x ∈ S6.image M.σ.symm := hbij.symm ▸ hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    have : M.σ x = y := by rw [← hyx]; simp
    exact this ▸ hy
  -- Connectedness (`numComps = 1`) forces `∀ x : D, x ∈ S6`!
  have hall_S6 : ∀ x : D, x ∈ S6 := fun x => by
    have hsame : M.compOf d = M.compOf x := Fintype.card_le_one_iff.mp (by rw [← CombMap.numComps, hconn]) _ _
    have hrel := M.compOf_eq_iff.mp hsame
    have hcl := M.compRel_invariant (P := fun z => z ∈ S6)
      (fun p => ⟨hS6_σ p, fun h => by simpa using hS6_σinv _ h⟩)
      (fun p => ⟨hS6_α p, fun h => by simpa [M.α_invol] using hS6_α _ h⟩) hrel
    exact hcl.mp (by simp [S6])
  have hD_le6 : Fintype.card D ≤ 6 := by
    have huniv : (Finset.univ : Finset D) ⊆ S6 := fun x _ => hall_S6 x
    calc Fintype.card D ≤ S6.card := Finset.card_le_card huniv
      _ ≤ 6 := by
        dsimp only [S6]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)) 1)) 1)
  have h2E : 2 * M.numEdges = Fintype.card D := M.two_mul_numEdges_eq_card
  have hV3 : 3 ≤ M.numVertices := by
    have h3 : ({u, v, w1} : Finset M.Vertex).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, huw1]), Finset.card_pair hvw1]
    exact h3 ▸ Finset.card_le_univ _
  exact ⟨by omega, hV3⟩

/-- **Shared-3-Face Bound (`3 * f₃ ≤ E`):**
If no two 3-faces of `M` share an edge, then `3 * |{f : faceDeg f = 3}| ≤ M.numEdges`. -/
private lemma three_mul_f3_le_numEdges (M : CombMap D)
    (hnoadj3 : ∀ d : D, M.faceDeg (M.faceOf d) = 3 → M.faceDeg (M.faceOf (M.α d)) ≠ 3) :
    3 * (Finset.univ.filter fun f : M.Face => M.faceDeg f = 3).card ≤ M.numEdges := by
  let D3 : Finset D := Finset.univ.filter fun d : D => M.faceDeg (M.faceOf d) = 3
  have hD3_card : D3.card = 3 * (Finset.univ.filter fun f : M.Face => M.faceDeg f = 3).card := by
    have hpart : D3.card = ∑ f ∈ Finset.univ.filter (fun f : M.Face => M.faceDeg f = 3),
        (Finset.univ.filter fun d : D => M.faceOf d = f).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext d; simp [D3]
      · intro f₁ _ f₂ _ hne; exact Finset.disjoint_left.mpr fun d h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    calc ∑ f ∈ Finset.univ.filter (fun f : M.Face => M.faceDeg f = 3),
            (Finset.univ.filter fun d : D => M.faceOf d = f).card
        = ∑ _f ∈ Finset.univ.filter (fun f : M.Face => M.faceDeg f = 3), 3 :=
            Finset.sum_congr rfl fun f hf => (Finset.mem_filter.mp hf).2
      _ = 3 * (Finset.univ.filter fun f : M.Face => M.faceDeg f = 3).card := by simp [mul_comm]
  have hdisj : Disjoint D3 (D3.image M.α) := Finset.disjoint_right.mpr fun x hxα hx3 => by
    obtain ⟨d, hd3, rfl⟩ := Finset.mem_image.mp hxα
    exact hnoadj3 d (Finset.mem_filter.mp hd3).2 (Finset.mem_filter.mp hx3).2
  have hle : D3.card + D3.card ≤ Fintype.card D := by
    calc D3.card + D3.card = D3.card + (D3.image M.α).card := by
            rw [Finset.card_image_of_injective _ M.α.injective]
      _ = (D3 ∪ D3.image M.α).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Fintype.card D := Finset.card_le_univ _
  have h2E : 2 * M.numEdges = Fintype.card D := M.two_mul_numEdges_eq_card
  omega

/-- Component-wise vertex count decomposition `M.numVertices = ∑ c, (M.compSub c).numVertices`. -/
private lemma numVertices_eq_sum_compSub {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) :
    M.numVertices = ∑ c : M.Comp, (M.compSub c).numVertices := by
  have hcard_c : ∀ c : M.Comp, (M.compSub c).numVertices =
      (Finset.univ.filter fun v : M.Vertex =>
        ∃ x : {d : D // M.compOf d = c}, M.vertOf x.1 = v).card := fun c => by
    unfold CombMap.numVertices numOrbits
    refine Finset.card_bij
      (fun w _ => Quotient.lift (fun x : {d : D // M.compOf d = c} => M.vertOf x.1)
        (fun x y hsc => (M.compSub_vertOf_eq_iff c x y).mp (orbitOf_eq_iff.mpr hsc)) w)
      (fun w _ => by
        obtain ⟨x, rfl⟩ := orbitOf_surjective (M.compSub c).σ w
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩)
      (fun w₁ _ w₂ _ heq => by
        obtain ⟨x₁, rfl⟩ := orbitOf_surjective (M.compSub c).σ w₁
        obtain ⟨x₂, rfl⟩ := orbitOf_surjective (M.compSub c).σ w₂
        exact (M.compSub_vertOf_eq_iff c x₁ x₂).mpr heq)
      (fun v hv => by
        obtain ⟨x, rfl⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨(M.compSub c).vertOf x, Finset.mem_univ _, rfl⟩)
  calc M.numVertices = (Finset.univ : Finset M.Vertex).card := rfl
    _ = ((Finset.univ : Finset M.Comp).biUnion fun c =>
          Finset.univ.filter fun v : M.Vertex =>
            ∃ x : {d : D // M.compOf d = c}, M.vertOf x.1 = v).card := by
        congr 1; ext v
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ v
        exact ⟨M.compOf d, ⟨d, rfl⟩, rfl⟩
    _ = ∑ c : M.Comp, (Finset.univ.filter fun v : M.Vertex =>
          ∃ x : {d : D // M.compOf d = c}, M.vertOf x.1 = v).card := by
        refine Finset.card_biUnion fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun v h1 h2 => ?_
        obtain ⟨x₁, hx1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨x₂, hx2⟩ := (Finset.mem_filter.mp h2).2
        have hrel := M.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp (hx1.trans hx2.symm))
        exact hne (x₁.2.symm.trans ((M.compOf_eq_iff.mpr hrel).trans x₂.2))
    _ = ∑ c : M.Comp, (M.compSub c).numVertices := Finset.sum_congr rfl fun c _ => (hcard_c c).symm

/-- **Global `C₄`-Free Simple Planar Edge Bound (`7 * E ≤ 15 * (V - C)`):**
Every `C₄`-free simple planar combinatorial map `M` satisfies `7 * M.numEdges ≤ 15 * (M.numVertices - M.numComps)`. -/
theorem c4Free_planar_numEdges_le.{u} :
    ∀ {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.IsPlanarMap → M.IsSimpleMap → IsC4FreeMap M →
      7 * (M.numEdges : ℤ) ≤ 15 * ((M.numVertices : ℤ) - (M.numComps : ℤ)) := by
  suffices h : ∀ (n : ℕ) {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = n → M.IsPlanarMap → M.IsSimpleMap → IsC4FreeMap M →
      7 * (M.numEdges : ℤ) ≤ 15 * ((M.numVertices : ℤ) - (M.numComps : ℤ)) by
    intro D _ _ M hP hS hC4; exact h _ M rfl hP hS hC4
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hP hS hC4
    by_cases hemp : IsEmpty D
    · have hE : M.numEdges = 0 := by have := M.two_mul_numEdges_eq_card; simp [Fintype.card_eq_zero] at this; omega
      have hV : M.numVertices = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun v => by obtain ⟨d, _⟩ := orbitOf_surjective M.σ v; exact isEmptyElim d⟩
      have hC : M.numComps = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun c => by obtain ⟨d, _⟩ := M.compOf_surjective c; exact isEmptyElim d⟩
      rw [hE, hV, hC]; norm_num
    · have hne : Nonempty D := not_isEmpty_iff.mp hemp
      by_cases hbr : ∃ d₀ : D, M.faceOf d₀ = M.faceOf (M.α d₀)
      · obtain ⟨d₀, hsame⟩ := hbr
        let M' := M.deleteEdge d₀
        have hlt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
          rw [← hn]
          exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective (b := d₀)
            fun ⟨x, hx⟩ => x.2.1 hx
        have hih := ih _ hlt M' rfl (M.isPlanarMap_deleteEdge hP d₀) (M.isSimpleMap_deleteEdge hS d₀)
          (deleteEdge_preserves_c4Free hS hC4 d₀)
        have hvc := planar_deleteEdge_sameFace_vc_drop M hP d₀ hsame
        change (M'.numVertices : ℤ) - (M'.numComps : ℤ) = (M.numVertices : ℤ) - (M.numComps : ℤ) - 1 at hvc
        have hed := M.deleteEdge_numEdges d₀
        change M'.numEdges + 1 = M.numEdges at hed
        omega
      · push Not at hbr
        by_cases hconn : M.numComps = 1
        · -- Connected, nonempty, bridgeless `C₄`-free simple planar map!
          have hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v := simple_bridgeless_vertexDeg_ge_two hbr
          have hf3_ge : ∀ f : M.Face, 3 ≤ M.faceDeg f := M.simple_faceDeg_ge_three hS hmin
          have hf4_ne : ∀ f : M.Face, M.faceDeg f ≠ 4 := fun f hf4 =>
            simple_bridgeless_fourFace_c4 hS hbr f hf4 hC4
          by_cases hadj3 : ∃ d : D, M.faceDeg (M.faceOf d) = 3 ∧ M.faceDeg (M.faceOf (M.α d)) = 3
          · obtain ⟨d, h1, h2⟩ := hadj3
            have ⟨hE3, hV3⟩ := simple_connected_diamondFree_adj_threeFaces_k3 hconn hS
              (isDiamondFreeMap_of_isC4FreeMap hC4) d h1 h2
            rw [hconn]; omega
          · push Not at hadj3
            let F3 := Finset.univ.filter fun f : M.Face => M.faceDeg f = 3
            have hface_sum : 2 * M.numEdges ≥ 3 * F3.card + 5 * (M.numFaces - F3.card) := by
              have hsum := M.sum_face_deg_eq_two_edges
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : M.Face => M.faceDeg f = 3)] at hsum
              have hA : ∑ f ∈ F3, M.faceDeg f = 3 * F3.card := by
                calc ∑ f ∈ F3, M.faceDeg f = ∑ _f ∈ F3, 3 := Finset.sum_congr rfl fun f hf => (Finset.mem_filter.mp hf).2
                  _ = 3 * F3.card := by simp [mul_comm]
              have hB : 5 * (Finset.univ.filter fun f : M.Face => ¬ M.faceDeg f = 3).card ≤
                  ∑ f ∈ Finset.univ.filter (fun f : M.Face => ¬ M.faceDeg f = 3), M.faceDeg f := by
                calc 5 * (Finset.univ.filter fun f : M.Face => ¬ M.faceDeg f = 3).card
                    = ∑ _f ∈ Finset.univ.filter (fun f : M.Face => ¬ M.faceDeg f = 3), 5 := by simp [mul_comm]
                  _ ≤ ∑ f ∈ Finset.univ.filter (fun f : M.Face => ¬ M.faceDeg f = 3), M.faceDeg f :=
                      Finset.sum_le_sum fun f hf => by
                        have h3 := hf3_ge f; have h4 := hf4_ne f
                        have hn3 := (Finset.mem_filter.mp hf).2; omega
              have hcard_not : (Finset.univ.filter fun f : M.Face => ¬ M.faceDeg f = 3).card =
                  M.numFaces - F3.card := by
                have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset M.Face))
                  (p := fun f => M.faceDeg f = 3)
                change F3.card + (Finset.univ.filter fun f : M.Face => ¬ M.faceDeg f = 3).card = M.numFaces at h
                omega
              rw [hcard_not] at hB
              change ∑ f ∈ F3, M.faceDeg f +
                ∑ f ∈ Finset.univ.filter (fun f : M.Face => ¬ M.faceDeg f = 3), M.faceDeg f = 2 * M.numEdges at hsum
              omega
            have hf3_bound : 3 * F3.card ≤ M.numEdges := three_mul_f3_le_numEdges M hadj3
            have heul := M.euler_formula_connected hconn hP
            have hF3_le : F3.card ≤ M.numFaces := Finset.card_le_univ F3
            have hsubF : F3.card + (M.numFaces - F3.card) = M.numFaces := Nat.add_sub_of_le hF3_le
            rw [hconn]; omega
        · -- Multiple components: sum over `M.compSub c`!
          have hC_ge2 : 2 ≤ M.numComps := by
            obtain ⟨d₀⟩ := hne
            have hpos : 0 < M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
            omega
          have hsumE : M.numEdges = ∑ c : M.Comp, (M.compSub c).numEdges := by
            have h2 := M.two_mul_numEdges_eq_card
            have h2c : ∀ c : M.Comp, 2 * (M.compSub c).numEdges = Fintype.card {d : D // M.compOf d = c} :=
              fun c => (M.compSub c).two_mul_numEdges_eq_card
            have htot : Fintype.card D = ∑ c : M.Comp, Fintype.card {d : D // M.compOf d = c} := by
              rw [← Fintype.card_sigma]
              exact Fintype.card_congr
                { toFun := fun d => ⟨M.compOf d, ⟨d, rfl⟩⟩
                  invFun := fun x => x.2.1
                  left_inv := fun _ => rfl
                  right_inv := fun ⟨_, ⟨_, rfl⟩⟩ => rfl }
            have h2sum : 2 * M.numEdges = 2 * ∑ c : M.Comp, (M.compSub c).numEdges := by
              rw [h2, htot, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => (h2c c).symm
            omega
          have hsumV : M.numVertices = ∑ c : M.Comp, (M.compSub c).numVertices :=
            numVertices_eq_sum_compSub M
          have hsumC : M.numComps = ∑ c : M.Comp, (M.compSub c).numComps := by
            calc M.numComps = ∑ _c : M.Comp, 1 := by simp [CombMap.numComps]
              _ = ∑ c : M.Comp, (M.compSub c).numComps :=
                  Finset.sum_congr rfl fun c _ => (M.compSub_numComps c).symm
          rw [hsumE, hsumV, hsumC]
          push_cast
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun c _ => ?_
          obtain ⟨c', _, hc'ne⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ : Finset M.Comp).card by exact hC_ge2) c
          obtain ⟨d', hd'⟩ := M.compOf_surjective c'
          have hlt : Fintype.card {d : D // M.compOf d = c} < n := by
            rw [← hn]
            exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective (b := d')
              fun ⟨x, hx⟩ => hc'ne (hd'.symm.trans ((congrArg M.compOf hx).symm.trans x.2))
          exact ih _ hlt (M.compSub c) rfl (M.isPlanarMap_compSub hP c) (M.isSimpleMap_compSub hS c)
            (compSub_preserves_c4Free hS hC4 c)

/-- **Global Diamond-Free Simple Planar Edge Bound (`5 * E ≤ 12 * (V - C)`):**
Every diamond-free simple planar combinatorial map `M` satisfies `5 * M.numEdges ≤ 12 * (M.numVertices - M.numComps)`. -/
theorem diamondFree_planar_numEdges_le.{u} :
    ∀ {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.IsPlanarMap → M.IsSimpleMap → IsDiamondFreeMap M →
      5 * (M.numEdges : ℤ) ≤ 12 * ((M.numVertices : ℤ) - (M.numComps : ℤ)) := by
  suffices h : ∀ (n : ℕ) {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = n → M.IsPlanarMap → M.IsSimpleMap → IsDiamondFreeMap M →
      5 * (M.numEdges : ℤ) ≤ 12 * ((M.numVertices : ℤ) - (M.numComps : ℤ)) by
    intro D _ _ M hP hS hDia; exact h _ M rfl hP hS hDia
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hP hS hDia
    by_cases hemp : IsEmpty D
    · have hE : M.numEdges = 0 := by have := M.two_mul_numEdges_eq_card; simp [Fintype.card_eq_zero] at this; omega
      have hV : M.numVertices = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun v => by obtain ⟨d, _⟩ := orbitOf_surjective M.σ v; exact isEmptyElim d⟩
      have hC : M.numComps = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun c => by obtain ⟨d, _⟩ := M.compOf_surjective c; exact isEmptyElim d⟩
      rw [hE, hV, hC]; norm_num
    · have hne : Nonempty D := not_isEmpty_iff.mp hemp
      by_cases hbr : ∃ d₀ : D, M.faceOf d₀ = M.faceOf (M.α d₀)
      · obtain ⟨d₀, hsame⟩ := hbr
        let M' := M.deleteEdge d₀
        have hlt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
          rw [← hn]
          exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective (b := d₀)
            fun ⟨x, hx⟩ => x.2.1 hx
        have hih := ih _ hlt M' rfl (M.isPlanarMap_deleteEdge hP d₀) (M.isSimpleMap_deleteEdge hS d₀)
          (deleteEdge_preserves_diamondFree hS hDia d₀)
        have hvc := planar_deleteEdge_sameFace_vc_drop M hP d₀ hsame
        change (M'.numVertices : ℤ) - (M'.numComps : ℤ) = (M.numVertices : ℤ) - (M.numComps : ℤ) - 1 at hvc
        have hed := M.deleteEdge_numEdges d₀
        change M'.numEdges + 1 = M.numEdges at hed
        omega
      · push Not at hbr
        by_cases hconn : M.numComps = 1
        · have hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v := simple_bridgeless_vertexDeg_ge_two hbr
          have hf3_ge : ∀ f : M.Face, 3 ≤ M.faceDeg f := M.simple_faceDeg_ge_three hS hmin
          by_cases hadj3 : ∃ d : D, M.faceDeg (M.faceOf d) = 3 ∧ M.faceDeg (M.faceOf (M.α d)) = 3
          · obtain ⟨d, h1, h2⟩ := hadj3
            have ⟨hE3, hV3⟩ := simple_connected_diamondFree_adj_threeFaces_k3 hconn hS hDia d h1 h2
            rw [hconn]; omega
          · push Not at hadj3
            let F3 := Finset.univ.filter fun f : M.Face => M.faceDeg f = 3
            have hface_sum : 2 * M.numEdges ≥ 3 * F3.card + 4 * (M.numFaces - F3.card) := by
              have hsum := M.sum_face_deg_eq_two_edges
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : M.Face => M.faceDeg f = 3)] at hsum
              have hA : ∑ f ∈ F3, M.faceDeg f = 3 * F3.card := by
                calc ∑ f ∈ F3, M.faceDeg f = ∑ _f ∈ F3, 3 := Finset.sum_congr rfl fun f hf => (Finset.mem_filter.mp hf).2
                  _ = 3 * F3.card := by simp [mul_comm]
              have hB : 4 * (Finset.univ.filter fun f : M.Face => ¬ M.faceDeg f = 3).card ≤
                  ∑ f ∈ Finset.univ.filter (fun f : M.Face => ¬ M.faceDeg f = 3), M.faceDeg f := by
                calc 4 * (Finset.univ.filter fun f : M.Face => ¬ M.faceDeg f = 3).card
                    = ∑ _f ∈ Finset.univ.filter (fun f : M.Face => ¬ M.faceDeg f = 3), 4 := by simp [mul_comm]
                  _ ≤ ∑ f ∈ Finset.univ.filter (fun f : M.Face => ¬ M.faceDeg f = 3), M.faceDeg f :=
                      Finset.sum_le_sum fun f hf => by
                        have h3 := hf3_ge f; have hn3 := (Finset.mem_filter.mp hf).2; omega
              have hcard_not : (Finset.univ.filter fun f : M.Face => ¬ M.faceDeg f = 3).card =
                  M.numFaces - F3.card := by
                have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset M.Face))
                  (p := fun f => M.faceDeg f = 3)
                change F3.card + (Finset.univ.filter fun f : M.Face => ¬ M.faceDeg f = 3).card = M.numFaces at h
                omega
              rw [hcard_not] at hB
              change ∑ f ∈ F3, M.faceDeg f +
                ∑ f ∈ Finset.univ.filter (fun f : M.Face => ¬ M.faceDeg f = 3), M.faceDeg f = 2 * M.numEdges at hsum
              omega
            have hf3_bound : 3 * F3.card ≤ M.numEdges := three_mul_f3_le_numEdges M hadj3
            have heul := M.euler_formula_connected hconn hP
            have hF3_le : F3.card ≤ M.numFaces := Finset.card_le_univ F3
            have hsubF : F3.card + (M.numFaces - F3.card) = M.numFaces := Nat.add_sub_of_le hF3_le
            rw [hconn]; omega
        · have hC_ge2 : 2 ≤ M.numComps := by
            obtain ⟨d₀⟩ := hne
            have hpos : 0 < M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
            omega
          have hsumE : M.numEdges = ∑ c : M.Comp, (M.compSub c).numEdges := by
            have h2 := M.two_mul_numEdges_eq_card
            have h2c : ∀ c : M.Comp, 2 * (M.compSub c).numEdges = Fintype.card {d : D // M.compOf d = c} :=
              fun c => (M.compSub c).two_mul_numEdges_eq_card
            have htot : Fintype.card D = ∑ c : M.Comp, Fintype.card {d : D // M.compOf d = c} := by
              rw [← Fintype.card_sigma]
              exact Fintype.card_congr
                { toFun := fun d => ⟨M.compOf d, ⟨d, rfl⟩⟩
                  invFun := fun x => x.2.1
                  left_inv := fun _ => rfl
                  right_inv := fun ⟨_, ⟨_, rfl⟩⟩ => rfl }
            have h2sum : 2 * M.numEdges = 2 * ∑ c : M.Comp, (M.compSub c).numEdges := by
              rw [h2, htot, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => (h2c c).symm
            omega
          have hsumV : M.numVertices = ∑ c : M.Comp, (M.compSub c).numVertices :=
            numVertices_eq_sum_compSub M
          have hsumC : M.numComps = ∑ c : M.Comp, (M.compSub c).numComps := by
            calc M.numComps = ∑ _c : M.Comp, 1 := by simp [CombMap.numComps]
              _ = ∑ c : M.Comp, (M.compSub c).numComps :=
                  Finset.sum_congr rfl fun c _ => (M.compSub_numComps c).symm
          rw [hsumE, hsumV, hsumC]
          push_cast
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun c _ => ?_
          obtain ⟨c', _, hc'ne⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ : Finset M.Comp).card by exact hC_ge2) c
          obtain ⟨d', hd'⟩ := M.compOf_surjective c'
          have hlt : Fintype.card {d : D // M.compOf d = c} < n := by
            rw [← hn]
            exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective (b := d')
              fun ⟨x, hx⟩ => hc'ne (hd'.symm.trans ((congrArg M.compOf hx).symm.trans x.2))
          exact ih _ hlt (M.compSub c) rfl (M.isPlanarMap_compSub hP c) (M.isSimpleMap_compSub hS c)
            (compSub_preserves_diamondFree hS hDia c)

/-- Lift any hereditary edge-density bound (`2 * E_induced ≤ 5 * |S| - 1`, or `< (5/2) |S|`) to
4-degeneracy on `M.toSimpleGraph`. -/
lemma fourDegenerate_of_hereditary_edge_density (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    {α : ℝ} (hα : α < 5 / 2)
    (hdens : ∀ S : Finset M.Vertex,
      ((Finset.univ.filter fun e : M.FwdDarts => M.src e ∈ S ∧ M.tgt e ∈ S).card : ℝ) ≤
        α * (S.card : ℝ)) :
    ∀ S : Finset M.Vertex, S.Nonempty →
      ∃ v ∈ S, (S.filter (M.toSimpleGraph.Adj v)).card ≤ 4 := by
  intro S hSne
  by_contra hall
  push Not at hall
  let ES := Finset.univ.filter fun e : M.FwdDarts => M.src e ∈ S ∧ M.tgt e ∈ S
  have hhand : ∑ v ∈ S, (S.filter (M.toSimpleGraph.Adj v)).card = 2 * ES.card := by
    have hdeg_eq : ∀ v ∈ S, (S.filter (M.toSimpleGraph.Adj v)).card =
        (Finset.univ.filter fun d : D => M.vertOf d = v ∧ M.vertOf (M.α d) ∈ S).card := fun v _ =>
      (Finset.card_bij (fun d _ => M.vertOf (M.α d))
        (fun d hd => by
          obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp hd).2
          exact Finset.mem_filter.mpr ⟨ht, (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d, hs, rfl⟩⟩)
        (fun d₁ h1 d₂ h2 heq => hS.2 d₁ d₂
          ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) heq)
        (fun w hw => by
          obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
          obtain ⟨d, hds, hdt⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hadj
          exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hds, hdt.symm ▸ hwS⟩, hdt⟩)).symm
    have hbij : ∑ v ∈ S, (S.filter (M.toSimpleGraph.Adj v)).card =
        (Finset.univ.filter fun d : D => M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S).card := by
      rw [Finset.sum_congr rfl hdeg_eq, ← Finset.card_biUnion]
      · congr 1; ext d
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨v, hvS, hdv, ht⟩ => ⟨hdv.symm ▸ hvS, ht⟩, fun ⟨hs, ht⟩ => ⟨M.vertOf d, hs, rfl, ht⟩⟩
      · intro v₁ _ v₂ _ hne; exact Finset.disjoint_left.mpr fun d h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    have h2 : (Finset.univ.filter fun d : D => M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S).card = 2 * ES.card := by
      let Dpos := Finset.univ.filter fun d : D => M.dir d = true ∧ M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S
      let Dneg := Finset.univ.filter fun d : D => M.dir d = false ∧ M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S
      have hdisj : Disjoint Dpos Dneg := Finset.disjoint_left.mpr fun d h1 h2 => by
        have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; simp_all
      have hunion : Finset.univ.filter (fun d : D => M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S) = Dpos ∪ Dneg := by
        ext d; cases hd : M.dir d <;> simp [Dpos, Dneg, hd]
      have hcard_pos : Dpos.card = ES.card :=
        Finset.card_bij (fun d hd => ⟨d, (Finset.mem_filter.mp hd).2.1⟩)
          (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2.2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun e he => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, (Finset.mem_filter.mp he).2⟩, rfl⟩)
      have hcard_neg : Dneg.card = Dpos.card :=
        Finset.card_bij (fun d _ => M.α d)
          (fun d hd => by
            obtain ⟨hdir, hs, ht⟩ := (Finset.mem_filter.mp hd).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [M.dir_α, hdir]; rfl, ht, by simpa [M.α_invol] using hs⟩)
          (fun _ _ _ _ h => M.α.injective h)
          (fun d hd => by
            obtain ⟨hdir, hs, ht⟩ := (Finset.mem_filter.mp hd).2
            exact ⟨M.α d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [M.dir_α, hdir]; rfl, ht, by simpa [M.α_invol] using hs⟩, M.α_invol d⟩)
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_neg, hcard_pos]; omega
    calc ∑ v ∈ S, (S.filter (M.toSimpleGraph.Adj v)).card
        = ∑ v ∈ S, (Finset.univ.filter fun d : D => M.vertOf d = v ∧ M.vertOf (M.α d) ∈ S).card :=
          Finset.sum_congr rfl hdeg_eq
      _ = (Finset.univ.filter fun d : D => M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext d; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨v, hvS, h1, h2⟩ => ⟨h1.symm ▸ hvS, h2⟩, fun ⟨h1, h2⟩ => ⟨M.vertOf d, h1, rfl, h2⟩⟩
          · intro v₁ _ v₂ _ hne; exact Finset.disjoint_left.mpr fun d h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      _ = 2 * ES.card := h2
  have h5S : 5 * S.card ≤ 2 * ES.card := by
    rw [← hhand]
    calc 5 * S.card = ∑ _v ∈ S, 5 := by simp [mul_comm]
      _ ≤ ∑ v ∈ S, (S.filter (M.toSimpleGraph.Adj v)).card := Finset.sum_le_sum fun v hv => hall v hv
  have h5R : (5 : ℝ) * (S.card : ℝ) ≤ 2 * (ES.card : ℝ) := by exact_mod_cast h5S
  have hdR := hdens S
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSne
  nlinarith

/-- Hereditary induced edge density for `C₄`-free simple planar maps: `|E(G[S])| ≤ (15 / 7) |S|`. -/
theorem c4Free_planar_edge_density (M : OrientedCombMap D)
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) (hC4 : IsC4FreeMap M.toCombMap)
    (S : Finset M.Vertex) :
    ((Finset.univ.filter fun e : M.FwdDarts => M.src e ∈ S ∧ M.tgt e ∈ S).card : ℝ) ≤
      (15 / 7 : ℝ) * (S.card : ℝ) := by
  let keep : M.FwdDarts → Prop := fun e => M.src e ∈ S ∧ M.tgt e ∈ S
  obtain ⟨S', M', hP', hS', hdir', hα', hveq', hkeep', hαS'⟩ :=
    exists_submap_of_edgePred_local M keep hP hS
  have hC4' : IsC4FreeMap M'.toCombMap := by
    let proj : M'.Vertex → M.Vertex := Quotient.lift (fun x => M.vertOf x.1)
      (fun x y hsc => (hveq' x y).mp (orbitOf_eq_iff.mpr hsc))
    have hproj_inj : Function.Injective proj := fun a b h => by
      obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ a
      obtain ⟨y, rfl⟩ := orbitOf_surjective M'.σ b
      exact (hveq' x y).mpr h
    have hproj_adj : ∀ a b : M'.Vertex, M'.toSimpleGraph.Adj a b → M.toSimpleGraph.Adj (proj a) (proj b) := by
      intro a b hab
      obtain ⟨x, hx1, hx2⟩ := (M'.toSimpleGraph_adj_iff_of_simple hS').mp hab
      have ha : proj a = M.vertOf x.1 := by rw [← hx1]; rfl
      have hb : proj b = M.vertOf (M.α x.1) := by rw [← hx2]; rw [← hα' x]; rfl
      rw [ha, hb]; exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨x.1, rfl, rfl⟩
    intro v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 a01 a12 a23 a30
    exact hC4 (proj v₀) (proj v₁) (proj v₂) (proj v₃)
      (fun h => h01 (hproj_inj h)) (fun h => h02 (hproj_inj h)) (fun h => h03 (hproj_inj h))
      (fun h => h12 (hproj_inj h)) (fun h => h13 (hproj_inj h)) (fun h => h23 (hproj_inj h))
      (hproj_adj _ _ a01) (hproj_adj _ _ a12) (hproj_adj _ _ a23) (hproj_adj _ _ a30)
  have hE_eq : (Finset.univ.filter fun e : M.FwdDarts => M.src e ∈ S ∧ M.tgt e ∈ S).card = M'.numEdges := by
    rw [← M'.card_fwdDarts_eq_numEdges]
    exact (Finset.card_bij (fun (e' : M'.FwdDarts) _ => (⟨e'.1.1, by rw [← hdir']; exact e'.2⟩ : M.FwdDarts))
      (fun e' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hkeep' _).mp e'.1.2⟩)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun a : M.FwdDarts => a.1) h)))
      (fun e he => ⟨⟨⟨e.1, (hkeep' e).mpr (Finset.mem_filter.mp he).2⟩, by rw [hdir']; exact e.2⟩,
        Finset.mem_univ _, rfl⟩)).symm
  have hV_le : M'.numVertices ≤ S.card := by
    let proj : M'.Vertex → M.Vertex := Quotient.lift (fun x => M.vertOf x.1)
      (fun x y hsc => (hveq' x y).mp (orbitOf_eq_iff.mpr hsc))
    have hproj_inj : Function.Injective proj := fun a b h => by
      obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ a
      obtain ⟨y, rfl⟩ := orbitOf_surjective M'.σ b
      exact (hveq' x y).mpr h
    have hproj_mem : ∀ q : M'.Vertex, proj q ∈ S := fun q => by
      obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ q
      change M.vertOf x.1 ∈ S
      cases hd : M.dir x.1
      · have hαd : M.dir (M.α x.1) = true := by rw [M.dir_α, hd]; rfl
        have hk := (hkeep' ⟨M.α x.1, hαd⟩).mp (hαS' x.1 x.2)
        have htgt : M.tgt ⟨M.α x.1, hαd⟩ = M.vertOf x.1 := by unfold OrientedCombMap.tgt; simp [M.α_invol]
        exact htgt ▸ hk.2
      · exact ((hkeep' ⟨x.1, hd⟩).mp x.2).1
    exact Finset.card_le_card_of_injOn proj (fun q _ => hproj_mem q) (fun _ _ _ _ h => hproj_inj h)
  have h7 := c4Free_planar_numEdges_le M'.toCombMap hP' hS' hC4'
  have h7' : (7 : ℝ) * (M'.numEdges : ℝ) ≤ 15 * (M'.numVertices : ℝ) := by
    have : 7 * (M'.numEdges : ℤ) ≤ 15 * (M'.numVertices : ℤ) := by omega
    exact_mod_cast this
  have hV_R : (M'.numVertices : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hV_le
  rw [hE_eq]; linarith

/-- Hereditary induced edge density for diamond-free simple planar maps: `|E(G[S])| ≤ (12 / 5) |S|`. -/
theorem diamondFree_planar_edge_density (M : OrientedCombMap D)
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) (hDia : IsDiamondFreeMap M.toCombMap)
    (S : Finset M.Vertex) :
    ((Finset.univ.filter fun e : M.FwdDarts => M.src e ∈ S ∧ M.tgt e ∈ S).card : ℝ) ≤
      (12 / 5 : ℝ) * (S.card : ℝ) := by
  let keep : M.FwdDarts → Prop := fun e => M.src e ∈ S ∧ M.tgt e ∈ S
  obtain ⟨S', M', hP', hS', hdir', hα', hveq', hkeep', hαS'⟩ :=
    exists_submap_of_edgePred_local M keep hP hS
  have hDia' : IsDiamondFreeMap M'.toCombMap := by
    let proj : M'.Vertex → M.Vertex := Quotient.lift (fun x => M.vertOf x.1)
      (fun x y hsc => (hveq' x y).mp (orbitOf_eq_iff.mpr hsc))
    have hproj_inj : Function.Injective proj := fun a b h => by
      obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ a
      obtain ⟨y, rfl⟩ := orbitOf_surjective M'.σ b
      exact (hveq' x y).mpr h
    have hproj_adj : ∀ a b : M'.Vertex, M'.toSimpleGraph.Adj a b → M.toSimpleGraph.Adj (proj a) (proj b) := by
      intro a b hab
      obtain ⟨x, hx1, hx2⟩ := (M'.toSimpleGraph_adj_iff_of_simple hS').mp hab
      have ha : proj a = M.vertOf x.1 := by rw [← hx1]; rfl
      have hb : proj b = M.vertOf (M.α x.1) := by rw [← hx2]; rw [← hα' x]; rfl
      rw [ha, hb]; exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨x.1, rfl, rfl⟩
    intro u v w₁ w₂ huv hu1 hu2 hv1 hv2 h12 auv au1 av1 au2 av2
    exact hDia (proj u) (proj v) (proj w₁) (proj w₂)
      (fun h => huv (hproj_inj h)) (fun h => hu1 (hproj_inj h)) (fun h => hu2 (hproj_inj h))
      (fun h => hv1 (hproj_inj h)) (fun h => hv2 (hproj_inj h)) (fun h => h12 (hproj_inj h))
      (hproj_adj _ _ auv) (hproj_adj _ _ au1) (hproj_adj _ _ av1) (hproj_adj _ _ au2) (hproj_adj _ _ av2)
  have hE_eq : (Finset.univ.filter fun e : M.FwdDarts => M.src e ∈ S ∧ M.tgt e ∈ S).card = M'.numEdges := by
    rw [← M'.card_fwdDarts_eq_numEdges]
    exact (Finset.card_bij (fun (e' : M'.FwdDarts) _ => (⟨e'.1.1, by rw [← hdir']; exact e'.2⟩ : M.FwdDarts))
      (fun e' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hkeep' _).mp e'.1.2⟩)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun a : M.FwdDarts => a.1) h)))
      (fun e he => ⟨⟨⟨e.1, (hkeep' e).mpr (Finset.mem_filter.mp he).2⟩, by rw [hdir']; exact e.2⟩,
        Finset.mem_univ _, rfl⟩)).symm
  have hV_le : M'.numVertices ≤ S.card := by
    let proj : M'.Vertex → M.Vertex := Quotient.lift (fun x => M.vertOf x.1)
      (fun x y hsc => (hveq' x y).mp (orbitOf_eq_iff.mpr hsc))
    have hproj_inj : Function.Injective proj := fun a b h => by
      obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ a
      obtain ⟨y, rfl⟩ := orbitOf_surjective M'.σ b
      exact (hveq' x y).mpr h
    have hproj_mem : ∀ q : M'.Vertex, proj q ∈ S := fun q => by
      obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ q
      change M.vertOf x.1 ∈ S
      cases hd : M.dir x.1
      · have hαd : M.dir (M.α x.1) = true := by rw [M.dir_α, hd]; rfl
        have hk := (hkeep' ⟨M.α x.1, hαd⟩).mp (hαS' x.1 x.2)
        have htgt : M.tgt ⟨M.α x.1, hαd⟩ = M.vertOf x.1 := by unfold OrientedCombMap.tgt; simp [M.α_invol]
        exact htgt ▸ hk.2
      · exact ((hkeep' ⟨x.1, hd⟩).mp x.2).1
    exact Finset.card_le_card_of_injOn proj (fun q _ => hproj_mem q) (fun _ _ _ _ h => hproj_inj h)
  have h5 := diamondFree_planar_numEdges_le M'.toCombMap hP' hS' hDia'
  have h5' : (5 : ℝ) * (M'.numEdges : ℝ) ≤ 12 * (M'.numVertices : ℝ) := by
    have : 5 * (M'.numEdges : ℤ) ≤ 12 * (M'.numVertices : ℤ) := by omega
    exact_mod_cast this
  have hV_R : (M'.numVertices : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hV_le
  rw [hE_eq]; linarith

/-- **Theorem A.1(3)(i) (`c4Free_planar_vecChiF_le_84_37` — ZERO 4CT, ZERO BORODIN!):**
EVERY `C₄`-free simple planar orientation `M` (unrestricted intersecting directed `C₃`'s!)
has a random induced DAG with marginal `37 / 84` and **`HasFracAcyclicCover _ (84 / 37)`**
(`≈ 2.2703 < 7 / 3`). -/
theorem c4Free_planar_vecChiF_le_84_37 (M : OrientedCombMap D)
    [Nonempty M.Vertex]
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) (hC4 : IsC4FreeMap M.toCombMap) :
    HasRandomDAG (toDigraph M hS) (37 / 84) ∧
    (toDigraph M hS).HasFracAcyclicCover (84 / 37) := by
  have hdens := c4Free_planar_edge_density M hP hS hC4
  have h4deg := fourDegenerate_of_hereditary_edge_density M hS (by norm_num : (15 / 7 : ℝ) < 5 / 2) hdens
  obtain ⟨col, hcol⟩ := fourDegenerate_planar_four_colorable hP hS h4deg
  have hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e) := fun e => hcol e.1
  have hOr := toDigraph_isOriented M hS
  have hnoC4 : ∀ u₁ u₂ u₃ u₄ : M.Vertex,
      (toDigraph M hS).adj u₁ u₂ → (toDigraph M hS).adj u₂ u₃ →
      (toDigraph M hS).adj u₃ u₄ → (toDigraph M hS).adj u₄ u₁ →
      ¬ (col u₁ = col u₃ ∧ col u₂ = col u₄) := by
    intro u₁ u₂ u₃ u₄ a12 a23 a34 a41 ⟨h13, h24⟩
    have hadj : ∀ x y, (toDigraph M hS).adj x y → M.toSimpleGraph.Adj x y := fun x y ⟨e, hs, ht⟩ =>
      (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨e.1, hs, ht⟩
    have h12 : u₁ ≠ u₂ := M.toSimpleGraph.ne_of_adj (hadj _ _ a12)
    have h23 : u₂ ≠ u₃ := M.toSimpleGraph.ne_of_adj (hadj _ _ a23)
    have h34 : u₃ ≠ u₄ := M.toSimpleGraph.ne_of_adj (hadj _ _ a34)
    have h41 : u₄ ≠ u₁ := M.toSimpleGraph.ne_of_adj (hadj _ _ a41)
    have h13_ne : u₁ ≠ u₃ := fun h => hOr u₁ u₂ a12 (h ▸ a23)
    have h24_ne : u₂ ≠ u₄ := fun h => hOr u₂ u₃ a23 (h ▸ a34)
    exact hC4 u₁ u₂ u₃ u₄ h12 h13_ne h41.symm h23 h24_ne h34
      (hadj _ _ a12) (hadj _ _ a23) (hadj _ _ a34) (hadj _ _ a41)
  have hgirth : ∀ (i j : Fin 4) (C : Finset M.FwdDarts),
      M.IsSimpleDicycle C →
      (∀ e ∈ C, (col (M.src e) = i ∨ col (M.src e) = j) ∧
        (col (M.tgt e) = i ∨ col (M.tgt e) = j)) →
      6 ≤ C.card := fun i j C hC hbi =>
    (bipartite_simpleDicycle_card_ge_general M hS hprop hC hbi).2 hnoC4
  have h := hereditary_density_mColor_palette_vecChiF_le M hP hS
    (by norm_num : (0 : ℝ) ≤ 15 / 7) hdens (m := 4) (g := 6) (by decide) (by decide)
    (by norm_num) col hprop hgirth
  have hp : ((((4 : ℕ) : ℝ) - 1) - (15 / 7 : ℝ) / ((6 : ℕ) : ℝ)) / (((4 : ℕ).choose 2 : ℕ) : ℝ) =
      37 / 84 := by norm_num [Nat.choose]
  have hinv : (1 : ℝ) / (37 / 84) = 84 / 37 := by norm_num
  simpa only [hp, hinv] using h

/-- **Theorem A.1(3)(ii) (`diamondFree_noDirC4_planar_vecChiF_le_30_13` — ZERO 4CT, ZERO BORODIN!):**
EVERY diamond-free simple planar orientation `M` containing no directed 4-cycle has a random
induced DAG with marginal `13 / 30` and **`HasFracAcyclicCover _ (30 / 13)`** (`≈ 2.3077 < 7 / 3`). -/
theorem diamondFree_noDirC4_planar_vecChiF_le_30_13 (M : OrientedCombMap D)
    [Nonempty M.Vertex]
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hDia : IsDiamondFreeMap M.toCombMap)
    (hNoDirC4 : ∀ u₁ u₂ u₃ u₄ : M.Vertex,
      (toDigraph M hS).adj u₁ u₂ → (toDigraph M hS).adj u₂ u₃ →
      (toDigraph M hS).adj u₃ u₄ → (toDigraph M hS).adj u₄ u₁ → False) :
    HasRandomDAG (toDigraph M hS) (13 / 30) ∧
    (toDigraph M hS).HasFracAcyclicCover (30 / 13) := by
  have hdens := diamondFree_planar_edge_density M hP hS hDia
  have h4deg := fourDegenerate_of_hereditary_edge_density M hS (by norm_num : (12 / 5 : ℝ) < 5 / 2) hdens
  obtain ⟨col, hcol⟩ := fourDegenerate_planar_four_colorable hP hS h4deg
  have hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e) := fun e => hcol e.1
  have hgirth : ∀ (i j : Fin 4) (C : Finset M.FwdDarts),
      M.IsSimpleDicycle C →
      (∀ e ∈ C, (col (M.src e) = i ∨ col (M.src e) = j) ∧
        (col (M.tgt e) = i ∨ col (M.tgt e) = j)) →
      6 ≤ C.card := fun i j C hC hbi =>
    (bipartite_simpleDicycle_card_ge_general M hS hprop hC hbi).2
      (fun u₁ u₂ u₃ u₄ a1 a2 a3 a4 _ => hNoDirC4 u₁ u₂ u₃ u₄ a1 a2 a3 a4)
  have h := hereditary_density_mColor_palette_vecChiF_le M hP hS
    (by norm_num : (0 : ℝ) ≤ 12 / 5) hdens (m := 4) (g := 6) (by decide) (by decide)
    (by norm_num) col hprop hgirth
  have hp : ((((4 : ℕ) : ℝ) - 1) - (12 / 5 : ℝ) / ((6 : ℕ) : ℝ)) / (((4 : ℕ).choose 2 : ℕ) : ℝ) =
      13 / 30 := by norm_num [Nat.choose]
  have hinv : (1 : ℝ) / (13 / 30) = 30 / 13 := by norm_num
  simpa only [hp, hinv] using h

end SparsePlanarDensities

/-! ## Section 4: Theorem A.2(1) — Borodin 60-Palette Augmentation (`Δ ≤ 5 ⇒ 12 / 5` & `α_acyc ≥ ⌈(2n+1)/5⌉`) -/

section BorodinSixtyPalette

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Augmenting an acyclic 2-color pair `V_i ∪ V_j` by all vertices of a third color `k ∉ {i, j}`
having NO out-neighbor in `V_i ∪ V_j` (when `isSink = true`) or NO in-neighbor in `V_i ∪ V_j`
(when `isSink = false`) preserves acyclicity when `c` is proper on color `k` (`∀ u v, c u = k → c v = k → ¬ D.adj u v`)! -/
lemma borodin_augmented_set_isAcyclic (D : Digraph V) (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (i j k : Fin 5) (hki : k ≠ i) (hkj : k ≠ j) (isSink : Bool) :
    D.IsAcyclic (Finset.univ.filter fun v : V =>
      c v = i ∨ c v = j ∨
        (c v = k ∧ ∀ u : V, (c u = i ∨ c u = j) → if isSink then ¬ D.adj v u else ¬ D.adj u v)) := by
  let A := Finset.univ.filter fun v : V =>
    c v = i ∨ c v = j ∨
      (c v = k ∧ ∀ u : V, (c u = i ∨ c u = j) → if isSink then ¬ D.adj v u else ¬ D.adj u v)
  let B := Finset.univ.filter fun v : V => c v = i ∨ c v = j
  intro v hcyc
  -- Show no vertex `x` of color `k` in `A` can lie on a directed cycle in `A`:
  -- if `isSink = true`, `x` has NO out-neighbors in `A`; if `isSink = false`, `x` has NO in-neighbors in `A`!
  have hno_k_out : isSink = true → ∀ x ∈ A, c x = k → ∀ y ∈ A, ¬ D.adj x y := by
    intro hs x hx hxk y hy hxy
    have hxm := (Finset.mem_filter.mp hx).2
    have hym := (Finset.mem_filter.mp hy).2
    rcases hxm with hxi | hxj | ⟨_, hno⟩
    · exact hki (hxk.symm.trans hxi)
    · exact hkj (hxk.symm.trans hxj)
    · rcases hym with hyi | hyj | ⟨hyk, _⟩
      · have := hno y (Or.inl hyi); simp [hs] at this; exact this hxy
      · have := hno y (Or.inr hyj); simp [hs] at this; exact this hxy
      · exact hprop x y hxy (hxk.trans hyk.symm)
  have hno_k_in : isSink = false → ∀ y ∈ A, c y = k → ∀ x ∈ A, ¬ D.adj x y := by
    intro hs y hy hyk x hx hxy
    have hxm := (Finset.mem_filter.mp hx).2
    have hym := (Finset.mem_filter.mp hy).2
    rcases hym with hyi | hyj | ⟨_, hno⟩
    · exact hki (hyk.symm.trans hyi)
    · exact hkj (hyk.symm.trans hyj)
    · rcases hxm with hxi | hxj | ⟨hxk, _⟩
      · have := hno x (Or.inl hxi); simp [hs] at this; exact this hxy
      · have := hno x (Or.inr hxj); simp [hs] at this; exact this hxy
      · exact hprop x y hxy (hxk.trans hyk.symm)
  -- Cleanly lift `TransGen (D.stepIn A) a b` with a successor/predecessor to `B`:
  have hlift : ∀ a b : V, Relation.TransGen (D.stepIn A) a b →
      (∃ z, D.stepIn A b z) → (∃ z, D.stepIn A z a) → Relation.TransGen (D.stepIn B) a b := by
    intro a b htr
    induction htr with
    | @single y hab =>
      intro ⟨z1, hz1⟩ ⟨z2, hz2⟩
      have haB : a ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases (Finset.mem_filter.mp hab.1).2 with h | h | ⟨hak, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; cases hs : isSink
          · exact hno_k_in hs a hab.1 hak z2 hz2.1 hz2.2.2
          · exact hno_k_out hs a hab.1 hak y hab.2.1 hab.2.2⟩
      have hyB : y ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases (Finset.mem_filter.mp hab.2.1).2 with h | h | ⟨hyk, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; cases hs : isSink
          · exact hno_k_in hs y hab.2.1 hyk a hab.1 hab.2.2
          · exact hno_k_out hs y hab.2.1 hyk z1 hz1.2.1 hz1.2.2⟩
      exact Relation.TransGen.single ⟨haB, hyB, hab.2.2⟩
    | @tail y z hay hyz ih =>
      intro ⟨z1, hz1⟩ ⟨z2, hz2⟩
      have h1 := ih ⟨z, hyz⟩ ⟨z2, hz2⟩
      have hyB : y ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases (Finset.mem_filter.mp hyz.1).2 with h | h | ⟨hyk, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; cases hs : isSink
          · cases hay with
            | single h => exact hno_k_in hs y hyz.1 hyk a h.1 h.2.2
            | tail _ h => exact hno_k_in hs y hyz.1 hyk _ h.1 h.2.2
          · exact hno_k_out hs y hyz.1 hyk z hyz.2.1 hyz.2.2⟩
      have hzB : z ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases (Finset.mem_filter.mp hyz.2.1).2 with h | h | ⟨hzk, _⟩
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; cases hs : isSink
          · exact hno_k_in hs z hyz.2.1 hzk y hyz.1 hyz.2.2
          · exact hno_k_out hs z hyz.2.1 hzk z1 hz1.2.1 hz1.2.2⟩
      exact h1.tail ⟨hyB, hzB, hyz.2.2⟩
  have hex_out : ∃ z, D.stepIn A v z := by
    have hfirst : ∀ a b : V, Relation.TransGen (D.stepIn A) a b → ∃ z, D.stepIn A a z := fun a b h => by
      induction h with
      | single h => exact ⟨_, h⟩
      | tail _ _ ih => exact ih
    exact hfirst v v hcyc
  have hex_in : ∃ z, D.stepIn A z v := by
    cases hcyc with
    | single h => exact ⟨v, h⟩
    | tail _ h2 => exact ⟨_, h2⟩
  exact hacyc i j v (hlift v v hcyc hex_out hex_in)

/-- Exact integer bonus inequality for the 60-palette Borodin augmentation:
`((4 - r₁).choose 2 + (4 - r₂).choose 2 : ℤ) ≥ 6 - (r₁ + r₂)` for ALL `r₁, r₂ : ℕ`! -/
private lemma borodin_bonus_ge_six_sub (r₁ r₂ : ℕ) :
    (6 : ℤ) - ((r₁ + r₂ : ℕ) : ℤ) ≤ (((4 - r₁).choose 2 + (4 - r₂).choose 2 : ℕ) : ℤ) := by
  by_cases h1 : r₁ ≤ 5 <;> by_cases h2 : r₂ ≤ 5
  · interval_cases r₁ <;> interval_cases r₂ <;> decide
  · omega
  · omega
  · omega

/-- **Master 60-Palette Coverage Bound:**
For ANY finite oriented graph `D` with a proper dir-acyclic 5-coloring `c : V → Fin 5`, there exist
`60` acyclic subsets `A : Fin 60 → Finset V` such that every vertex `v` belongs to at least
`max 24 (30 - D.totDeg v)` of them (strictly `≥ 25` whenever `D.totDeg v ≤ 5`)! -/
theorem borodin_sixty_palette_coverage (D : Digraph V) (hOr : D.IsOriented)
    (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (A : I → Finset V),
      Fintype.card I = 60 ∧
      (∀ idx : I, D.IsAcyclic (A idx)) ∧
      (∀ v : V,
        (30 : ℤ) - (D.totDeg v : ℤ) ≤ ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℤ) ∧
        (D.totDeg v ≤ 5 → 25 ≤ (Finset.univ.filter fun idx : I => v ∈ A idx).card)) := by
  -- Index the 60 palettes by `(P, k, isSink)` with `P ⊆ Fin 5`, `|P| = 2`, `k ∉ P`, `isSink : Bool`.
  let pairs2 : Finset (Finset (Fin 5)) := Finset.univ.filter fun P : Finset (Fin 5) => P.card = 2
  let IdxFin : Finset (Finset (Fin 5) × Fin 5 × Bool) :=
    (pairs2 ×ˢ (Finset.univ : Finset (Fin 5)) ×ˢ (Finset.univ : Finset Bool)).filter
      fun t => t.2.1 ∉ t.1
  have hIdx_card : IdxFin.card = 60 := by decide
  let I := {t : Finset (Fin 5) × Fin 5 × Bool // t ∈ IdxFin}
  let A : I → Finset V := fun idx =>
    Finset.univ.filter fun v : V =>
      c v ∈ idx.1.1 ∨
        (c v = idx.1.2.1 ∧ ∀ u : V, c u ∈ idx.1.1 →
          if idx.1.2.2 then ¬ D.adj v u else ¬ D.adj u v)
  refine ⟨I, inferInstance, inferInstance, A, by rw [Fintype.card_coe, hIdx_card], ?_, ?_⟩
  · intro idx
    have hmem := Finset.mem_filter.mp idx.2
    have hP2 : idx.1.1.card = 2 := (Finset.mem_filter.mp (Finset.mem_product.mp hmem.1).1).2
    obtain ⟨i, j, _, hPeq⟩ := Finset.card_eq_two.mp hP2
    have hk_not : idx.1.2.1 ∉ ({i, j} : Finset (Fin 5)) := hPeq ▸ hmem.2
    have hki : idx.1.2.1 ≠ i := fun h => hk_not (by simp [h])
    have hkj : idx.1.2.1 ≠ j := fun h => hk_not (by simp [h])
    have hAeq : A idx = Finset.univ.filter fun v : V =>
        c v = i ∨ c v = j ∨
          (c v = idx.1.2.1 ∧ ∀ u : V, (c u = i ∨ c u = j) →
            if idx.1.2.2 then ¬ D.adj v u else ¬ D.adj u v) := by
      ext v; simp only [A, hPeq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, or_assoc]
    rw [hAeq]
    exact borodin_augmented_set_isAcyclic D c hprop hacyc i j idx.1.2.1 hki hkj idx.1.2.2
  · intro v
    let Cout : Finset (Fin 5) := (D.outNbrs v).image c
    let Cin : Finset (Fin 5) := (D.inNbrs v).image c
    have hcv_not_out : c v ∉ Cout := fun h => by
      obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp h
      exact hprop v u (D.mem_outNbrsOn.mp hu).2 hcu.symm
    have hcv_not_in : c v ∉ Cin := fun h => by
      obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp h
      exact hprop u v (D.mem_inNbrsOn.mp hu).2 hcu
    have hr1_le : Cout.card ≤ D.outDeg v := Finset.card_image_le
    have hr2_le : Cin.card ≤ D.inDeg v := Finset.card_image_le
    have htot_eq : D.totDeg v = D.outDeg v + D.inDeg v := by
      unfold Digraph.totDeg Digraph.outDeg Digraph.inDeg
      exact D.totDegOn_eq_add_of_oriented hOr Finset.univ v
    -- Count the three disjoint families covering `v`:
    -- (1) Base palettes `c v ∈ P` (24 total),
    -- (2) Sink-augmented palettes `c v = k ∉ P` and `Disjoint P Cout` (`C(4 - |Cout|, 2)`),
    -- (3) Source-augmented palettes `c v = k ∉ P` and `Disjoint P Cin` (`C(4 - |Cin|, 2)`).
    let Base := IdxFin.filter fun t => c v ∈ t.1
    let Sink := IdxFin.filter fun t => t.2.1 = c v ∧ t.2.2 = true ∧ Disjoint t.1 Cout
    let Src := IdxFin.filter fun t => t.2.1 = c v ∧ t.2.2 = false ∧ Disjoint t.1 Cin
    have hBase_card : Base.card = 24 := by
      have hconst : ∀ q : Fin 5, (IdxFin.filter fun t => q ∈ t.1).card = 24 := by decide
      exact hconst (c v)
    have hSink_card : Sink.card = (4 - Cout.card).choose 2 := by
      let rem : Finset (Fin 5) := (Finset.univ.erase (c v)) \ Cout
      have hrem_card : rem.card = 4 - Cout.card := by
        have hsub : Cout ⊆ Finset.univ.erase (c v) := fun q hq =>
          Finset.mem_erase.mpr ⟨fun h => hcv_not_out (h ▸ hq), Finset.mem_univ _⟩
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [← hrem_card, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        obtain ⟨htI, htk, _, hdisj⟩ := Finset.mem_filter.mp ht
        have hP2 : t.1.card = 2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp htI).1).1).2
        have hknot : t.2.1 ∉ t.1 := (Finset.mem_filter.mp htI).2
        refine Finset.mem_powersetCard.mpr ⟨fun q hq => ?_, hP2⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hknot (htk.symm ▸ h ▸ hq), Finset.mem_univ _⟩,
          Finset.disjoint_left.mp hdisj hq⟩
      · intro t₁ h1 t₂ h2 heq
        obtain ⟨_, hk1, hb1, _⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, hk2, hb2, _⟩ := Finset.mem_filter.mp h2
        exact Prod.ext heq (Prod.ext (hk1.trans hk2.symm) (hb1.trans hb2.symm))
      · intro P hP
        obtain ⟨hPsub, hP2⟩ := Finset.mem_powersetCard.mp hP
        have hcv_notP : c v ∉ P := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hPsub h)).1).1 rfl
        have hdisj : Disjoint P Cout := Finset.disjoint_left.mpr fun q hq => (Finset.mem_sdiff.mp (hPsub hq)).2
        have hmemI : (P, c v, true) ∈ IdxFin := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP2⟩,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hcv_notP⟩
        exact ⟨(P, c v, true), Finset.mem_filter.mpr ⟨hmemI, rfl, rfl, hdisj⟩, rfl⟩
    have hSrc_card : Src.card = (4 - Cin.card).choose 2 := by
      let rem : Finset (Fin 5) := (Finset.univ.erase (c v)) \ Cin
      have hrem_card : rem.card = 4 - Cin.card := by
        have hsub : Cin ⊆ Finset.univ.erase (c v) := fun q hq =>
          Finset.mem_erase.mpr ⟨fun h => hcv_not_in (h ▸ hq), Finset.mem_univ _⟩
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [← hrem_card, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        obtain ⟨htI, htk, _, hdisj⟩ := Finset.mem_filter.mp ht
        have hP2 : t.1.card = 2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp htI).1).1).2
        have hknot : t.2.1 ∉ t.1 := (Finset.mem_filter.mp htI).2
        refine Finset.mem_powersetCard.mpr ⟨fun q hq => ?_, hP2⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hknot (htk.symm ▸ h ▸ hq), Finset.mem_univ _⟩,
          Finset.disjoint_left.mp hdisj hq⟩
      · intro t₁ h1 t₂ h2 heq
        obtain ⟨_, hk1, hb1, _⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, hk2, hb2, _⟩ := Finset.mem_filter.mp h2
        exact Prod.ext heq (Prod.ext (hk1.trans hk2.symm) (hb1.trans hb2.symm))
      · intro P hP
        obtain ⟨hPsub, hP2⟩ := Finset.mem_powersetCard.mp hP
        have hcv_notP : c v ∉ P := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hPsub h)).1).1 rfl
        have hdisj : Disjoint P Cin := Finset.disjoint_left.mpr fun q hq => (Finset.mem_sdiff.mp (hPsub hq)).2
        have hmemI : (P, c v, false) ∈ IdxFin := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP2⟩,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hcv_notP⟩
        exact ⟨(P, c v, false), Finset.mem_filter.mpr ⟨hmemI, rfl, rfl, hdisj⟩, rfl⟩
    have hd1 : Disjoint Base Sink := Finset.disjoint_left.mpr fun t h1 h2 =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 ((Finset.mem_filter.mp h2).2.1.symm ▸ (Finset.mem_filter.mp h1).2)
    have hd2 : Disjoint (Base ∪ Sink) Src := Finset.disjoint_left.mpr fun t h1 h2 => by
      rcases Finset.mem_union.mp h1 with hb | hs
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
          ((Finset.mem_filter.mp h2).2.1.symm ▸ (Finset.mem_filter.mp hb).2)
      · have htrue := (Finset.mem_filter.mp hs).2.2.1
        have hfalse := (Finset.mem_filter.mp h2).2.2.1
        rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    have hcov_card : Base.card + Sink.card + Src.card ≤ (Finset.univ.filter fun idx : I => v ∈ A idx).card := by
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
      have hsubI : Base ∪ Sink ∪ Src ⊆ IdxFin :=
        Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.filter_subset _ _)
      let S_att : Finset {t // t ∈ Base ∪ Sink ∪ Src} := (Base ∪ Sink ∪ Src).attach
      let embed : {t // t ∈ Base ∪ Sink ∪ Src} → I := fun t => ⟨t.1, hsubI t.2⟩
      have hembed_inj : Function.Injective embed := fun a b h => by
        have hv : a.1 = b.1 := congrArg (Subtype.val : I → _) h
        exact Subtype.ext hv
      have hcard_att : (Base ∪ Sink ∪ Src).card = (S_att.image embed).card := by
        rw [Finset.card_image_of_injective S_att hembed_inj]
        exact (Finset.card_attach (s := Base ∪ Sink ∪ Src)).symm
      rw [hcard_att]
      refine Finset.card_le_card fun idx hidx => ?_
      obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp hidx
      change (⟨t, hsubI ht⟩ : I) ∈ Finset.univ.filter fun idx : I => v ∈ A idx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rcases Finset.mem_union.mp ht with h1 | h3
      · rcases Finset.mem_union.mp h1 with h1a | h2
        · exact Or.inl (Finset.mem_filter.mp h1a).2
        · obtain ⟨_, htk, htb, hdisj⟩ := Finset.mem_filter.mp h2
          right; refine ⟨htk.symm, fun u hu => ?_⟩
          rw [htb]; simp only [↓reduceIte]
          intro hadj
          exact Finset.disjoint_left.mp hdisj hu
            (Finset.mem_image.mpr ⟨u, D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
      · obtain ⟨_, htk, htb, hdisj⟩ := Finset.mem_filter.mp h3
        right; refine ⟨htk.symm, fun u hu => ?_⟩
        rw [htb]; simp only [Bool.false_eq_true, ↓reduceIte]
        intro hadj
        exact Finset.disjoint_left.mp hdisj hu
          (Finset.mem_image.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
    have hbon := borodin_bonus_ge_six_sub Cout.card Cin.card
    rw [hBase_card, hSink_card, hSrc_card] at hcov_card
    constructor
    · omega
    · intro hdeg5; omega

/-- **Theorem A.2(1a) (`planar_maxDeg_le_five_vecChiF_le_twelve_fifths`):**
For EVERY finite oriented graph `D` having a proper dir-acyclic 5-coloring (e.g. Borodin's
acyclic 5-coloring on any simple planar graph) with `Δ(D) ≤ 5`, the 60-palette augmentation proves
`HasRandomDAG D (5 / 12)` and **`D.HasFracAcyclicCover (12 / 5)`**! -/
theorem planar_maxDeg_le_five_vecChiF_le_twelve_fifths [Nonempty V]
    (D : Digraph V) (hOr : D.IsOriented)
    (c : V → Fin 5)
    (hprop : ∀ u v : V, D.adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j))
    (hdeg : ∀ v : V, D.totDeg v ≤ 5) :
    HasRandomDAG D (5 / 12) ∧ D.HasFracAcyclicCover (12 / 5) := by
  obtain ⟨I, _, _, A, hI60, hA_acyc, hA_cov⟩ := borodin_sixty_palette_coverage D hOr c hprop hacyc
  have hrand : HasRandomDAG D (5 / 12) := by
    rw [hasRandomDAG_iff_weighted_stability D (by norm_num : (0 : ℝ) < 5 / 12)]
    intro w hw hsum
    have havg : (25 : ℝ) ≤ ∑ idx : I, ∑ v ∈ A idx, w v := by
      have hswap : ∑ idx : I, ∑ v ∈ A idx, w v =
          ∑ v : V, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℝ) * w v := by
        calc ∑ idx : I, ∑ v ∈ A idx, w v
            = ∑ idx : I, ∑ v : V, if v ∈ A idx then w v else 0 :=
                Finset.sum_congr rfl fun idx _ => by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ v : V, ∑ idx : I, if v ∈ A idx then w v else 0 := Finset.sum_comm
          _ = ∑ v : V, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℝ) * w v :=
                Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      calc (25 : ℝ) = ∑ v : V, 25 * w v := by rw [← Finset.mul_sum, hsum, mul_one]
        _ ≤ ∑ v : V, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℝ) * w v :=
            Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast (hA_cov v).2 (hdeg v)) (hw v)
    have hIne : (Finset.univ : Finset I).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, hI60]; omega)
    obtain ⟨idx₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset I) (fun idx => ∑ v ∈ A idx, w v) hIne
    have hle : ∑ idx : I, ∑ v ∈ A idx, w v ≤ 60 * ∑ v ∈ A idx₀, w v := by
      calc ∑ idx : I, ∑ v ∈ A idx, w v
          ≤ ∑ _idx : I, ∑ v ∈ A idx₀, w v := Finset.sum_le_sum fun idx _ => hmax idx (Finset.mem_univ _)
        _ = 60 * ∑ v ∈ A idx₀, w v := by simp [hI60]
    exact ⟨A idx₀, hA_acyc idx₀, by linarith⟩
  refine ⟨hrand, ?_⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 5 / 12) hrand
  convert hfrac using 1; norm_num

/-- **Exact Simple Planar Edge Bound (`E ≤ 3 * V - 6` for `V ≥ 3`):**
For every simple planar `CombMap` with `3 ≤ M.numVertices`, `M.numEdges ≤ 3 * M.numVertices - 6`. -/
theorem simple_planar_numEdges_le_three_sub_six.{u} :
    ∀ {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.IsPlanarMap → M.IsSimpleMap → 3 ≤ M.numVertices → M.numEdges + 6 ≤ 3 * M.numVertices := by
  -- First prove `E + 5 * C ≤ 3 * V` for all simple planar maps, and `E + 6 ≤ 3 * V` when `C = 1 ∧ V ≥ 3`.
  have h5C : ∀ (n : ℕ) {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = n → M.IsPlanarMap → M.IsSimpleMap → M.numEdges + 5 * M.numComps ≤ 3 * M.numVertices := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro D _ _ M hn hP hS
      by_cases hemp : IsEmpty D
      · have hE : M.numEdges = 0 := by have := M.two_mul_numEdges_eq_card; simp [Fintype.card_eq_zero] at this; omega
        have hV : M.numVertices = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun v => by obtain ⟨d, _⟩ := orbitOf_surjective M.σ v; exact isEmptyElim d⟩
        have hC : M.numComps = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun c => by obtain ⟨d, _⟩ := M.compOf_surjective c; exact isEmptyElim d⟩
        omega
      · have hne : Nonempty D := not_isEmpty_iff.mp hemp
        by_cases hbr : ∃ d₀ : D, M.faceOf d₀ = M.faceOf (M.α d₀)
        · obtain ⟨d₀, hsame⟩ := hbr
          let M' := M.deleteEdge d₀
          have hlt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
            rw [← hn]
            exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective (b := d₀)
              fun ⟨x, hx⟩ => x.2.1 hx
          have hih := ih _ hlt M' rfl (M.isPlanarMap_deleteEdge hP d₀) (M.isSimpleMap_deleteEdge hS d₀)
          have hvc := planar_deleteEdge_sameFace_vc_drop M hP d₀ hsame
          change (M'.numVertices : ℤ) - (M'.numComps : ℤ) = (M.numVertices : ℤ) - (M.numComps : ℤ) - 1 at hvc
          have hed := M.deleteEdge_numEdges d₀
          change M'.numEdges + 1 = M.numEdges at hed
          have hvdrop : (M.numVertices : ℤ) - (M'.numVertices : ℤ) ≤ 2 := by
            have hv := numOrbits_spliceOutPair M.σ (M.α_ne d₀).symm
            change (M.numVertices : ℤ) - (M'.numVertices : ℤ) = _ at hv
            split_ifs at hv <;> omega
          omega
        · push Not at hbr
          by_cases hconn : M.numComps = 1
          · have hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v := simple_bridgeless_vertexDeg_ge_two hbr
            have hf3 : ∀ f : M.Face, 3 ≤ M.faceDeg f := M.simple_faceDeg_ge_three hS hmin
            have h3F : 3 * M.numFaces ≤ 2 * M.numEdges := by
              rw [← M.sum_face_deg_eq_two_edges]
              calc 3 * M.numFaces = ∑ _f : M.Face, 3 := by
                    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]; rfl
                _ ≤ ∑ f : M.Face, M.faceDeg f := Finset.sum_le_sum fun f _ => hf3 f
            have heul := M.euler_formula_connected hconn hP
            rw [hconn]; omega
          · have hC_ge2 : 2 ≤ M.numComps := by
              obtain ⟨d₀⟩ := hne
              have hpos : 0 < M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
              omega
            have hsumE : M.numEdges = ∑ c : M.Comp, (M.compSub c).numEdges := by
              have h2 := M.two_mul_numEdges_eq_card
              have h2c : ∀ c : M.Comp, 2 * (M.compSub c).numEdges = Fintype.card {d : D // M.compOf d = c} :=
                fun c => (M.compSub c).two_mul_numEdges_eq_card
              have htot : Fintype.card D = ∑ c : M.Comp, Fintype.card {d : D // M.compOf d = c} := by
                rw [← Fintype.card_sigma]
                exact Fintype.card_congr
                  { toFun := fun d => ⟨M.compOf d, ⟨d, rfl⟩⟩
                    invFun := fun x => x.2.1
                    left_inv := fun _ => rfl
                    right_inv := fun ⟨_, ⟨_, rfl⟩⟩ => rfl }
              have h2sum : 2 * M.numEdges = 2 * ∑ c : M.Comp, (M.compSub c).numEdges := by
                rw [h2, htot, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => (h2c c).symm
              omega
            have hsumV : M.numVertices = ∑ c : M.Comp, (M.compSub c).numVertices :=
              numVertices_eq_sum_compSub M
            have hsumC : M.numComps = ∑ c : M.Comp, (M.compSub c).numComps := by
              calc M.numComps = ∑ _c : M.Comp, 1 := by simp [CombMap.numComps]
                _ = ∑ c : M.Comp, (M.compSub c).numComps :=
                    Finset.sum_congr rfl fun c _ => (M.compSub_numComps c).symm
            rw [hsumE, hsumV, hsumC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun c _ => ?_
            obtain ⟨c', _, hc'ne⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ : Finset M.Comp).card by exact hC_ge2) c
            obtain ⟨d', hd'⟩ := M.compOf_surjective c'
            have hlt : Fintype.card {d : D // M.compOf d = c} < n := by
              rw [← hn]
              exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective (b := d')
                fun ⟨x, hx⟩ => hc'ne (hd'.symm.trans ((congrArg M.compOf hx).symm.trans x.2))
            exact ih _ hlt (M.compSub c) rfl (M.isPlanarMap_compSub hP c) (M.isSimpleMap_compSub hS c)
  intro D _ _ M hP hS hV3
  by_cases hC2 : 2 ≤ M.numComps
  · have h := h5C _ M rfl hP hS; omega
  · have hne : Nonempty D := by
      have hVpos : 0 < M.numVertices := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hVpos
      obtain ⟨d, _⟩ := orbitOf_surjective M.σ v
      exact ⟨d⟩
    have hconn : M.numComps = 1 := by
      obtain ⟨d₀⟩ := hne
      have hpos : 0 < M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
      omega
    by_cases hbr : ∃ d₀ : D, M.faceOf d₀ = M.faceOf (M.α d₀)
    · obtain ⟨d₀, hsame⟩ := hbr
      let M' := M.deleteEdge d₀
      have h5' := h5C _ M' rfl (M.isPlanarMap_deleteEdge hP d₀) (M.isSimpleMap_deleteEdge hS d₀)
      have hvc := planar_deleteEdge_sameFace_vc_drop M hP d₀ hsame
      change (M'.numVertices : ℤ) - (M'.numComps : ℤ) = (M.numVertices : ℤ) - (M.numComps : ℤ) - 1 at hvc
      have hed := M.deleteEdge_numEdges d₀
      change M'.numEdges + 1 = M.numEdges at hed
      have hvdrop : (M.numVertices : ℤ) - (M'.numVertices : ℤ) ≤ 1 := by
        -- Since `M.numVertices ≥ 3` and `M.numComps = 1`, `d₀` cannot be an isolated edge (`V = 2`)!
        have hv := numOrbits_spliceOutPair M.σ (M.α_ne d₀).symm
        change (M.numVertices : ℤ) - (M'.numVertices : ℤ) = _ at hv
        by_cases hiso : M.σ d₀ = d₀ ∧ M.σ (M.α d₀) = M.α d₀
        · exfalso
          have h2 : ∀ x : D, x = d₀ ∨ x = M.α d₀ := fun x => by
            have hsameC : M.compOf d₀ = M.compOf x := Fintype.card_le_one_iff.mp (by rw [← CombMap.numComps, hconn]) _ _
            have hrel := M.compOf_eq_iff.mp hsameC
            have hcl := M.compRel_invariant (P := fun z => z = d₀ ∨ z = M.α d₀)
              (fun p => by
                constructor
                · rintro (rfl | rfl)
                  · exact Or.inl hiso.1
                  · exact Or.inr hiso.2
                · rintro (h | h)
                  · exact Or.inl (M.σ.injective (h.trans hiso.1.symm))
                  · exact Or.inr (M.σ.injective (h.trans hiso.2.symm)))
              (fun p => by
                constructor
                · rintro (rfl | rfl)
                  · exact Or.inr rfl
                  · exact Or.inl (M.α_invol d₀)
                · rintro (h | h)
                  · exact Or.inr (by rw [← h, M.α_invol])
                  · exact Or.inl (M.α.injective h)) hrel
            exact hcl.mp (Or.inl rfl)
          have hVle2 : M.numVertices ≤ 2 := by
            have hsub : (Finset.univ : Finset M.Vertex) ⊆ {M.vertOf d₀, M.vertOf (M.α d₀)} := fun v _ => by
              obtain ⟨x, rfl⟩ := orbitOf_surjective M.σ v
              rcases h2 x with rfl | rfl <;> simp [CombMap.vertOf]
            exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
          omega
        · rw [ite_eq_right hiso] at hv
          split_ifs at hv <;> omega
      omega
    · push Not at hbr
      have hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v := simple_bridgeless_vertexDeg_ge_two hbr
      have hf3 : ∀ f : M.Face, 3 ≤ M.faceDeg f := M.simple_faceDeg_ge_three hS hmin
      have h3F : 3 * M.numFaces ≤ 2 * M.numEdges := by
        rw [← M.sum_face_deg_eq_two_edges]
        calc 3 * M.numFaces = ∑ _f : M.Face, 3 := by
              simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]; rfl
          _ ≤ ∑ f : M.Face, M.faceDeg f := Finset.sum_le_sum fun f _ => hf3 f
      have heul := M.euler_formula_connected hconn hP
      omega

/-- **Theorem A.2(1b) (`planar_maxInducedDAG_ge_two_fifths_plus`):**
For EVERY simple planar orientation `M` on `n ≥ 3` vertices having a proper dir-acyclic
5-coloring (Borodin's acyclic 5-coloring), there exists an induced DAG `A` with
**`2 * n + 1 ≤ 5 * A.card`** (i.e. `α_acyc(D) ≥ ⌈(2n + 1) / 5⌉`, strictly beating `⌈2n / 5⌉`
whenever `5 ∣ n`)! -/
theorem planar_maxInducedDAG_ge_two_fifths_plus {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hn3 : 3 ≤ Fintype.card M.Vertex)
    (c : M.Vertex → Fin 5)
    (hprop : ∀ u v : M.Vertex, (toDigraph M hS).adj u v → c u ≠ c v)
    (hacyc : ∀ i j : Fin 5, (toDigraph M hS).IsAcyclic
      (Finset.univ.filter fun v : M.Vertex => c v = i ∨ c v = j)) :
    ∃ A : Finset M.Vertex, (toDigraph M hS).IsAcyclic A ∧
      2 * Fintype.card M.Vertex + 1 ≤ 5 * A.card := by
  let Dm := toDigraph M hS
  have hOr := toDigraph_isOriented M hS
  obtain ⟨I, _, _, A, hI60, hA_acyc, hA_cov⟩ := borodin_sixty_palette_coverage Dm hOr c hprop hacyc
  -- Compute `∑ v, Dm.totDeg v = 2 * M.numEdges`.
  have hdeg_eq : ∀ v : M.Vertex, Dm.totDeg v = M.vertexDeg v := fun v => by
    unfold Digraph.totDeg Digraph.totDegOn Digraph.undirNbrsOn CombMap.vertexDeg orbitSize
    refine (Finset.card_bij (fun d _ => M.vertOf (M.α d)) ?_ ?_ ?_).symm
    · intro d hd
      have hdv : M.vertOf d = v := (Finset.mem_filter.mp hd).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases hdir : M.dir d
      · right
        have hαd : M.dir (M.α d) = true := by rw [M.dir_α, hdir]; rfl
        exact ⟨⟨M.α d, hαd⟩, rfl, by unfold OrientedCombMap.tgt; simpa [M.α_invol] using hdv⟩
      · left; exact ⟨⟨d, hdir⟩, hdv, rfl⟩
    · intro d₁ h1 d₂ h2 heq
      exact hS.2 d₁ d₂ ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq
    · intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨e, hs, ht⟩ | ⟨e, hs, ht⟩
      · exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, ht⟩
      · exact ⟨M.α e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, by rw [M.α_invol]; exact hs⟩
  have hsum_deg : ∑ v : M.Vertex, Dm.totDeg v = 2 * M.numEdges := by
    calc ∑ v : M.Vertex, Dm.totDeg v = ∑ v : M.Vertex, M.vertexDeg v := Finset.sum_congr rfl fun v _ => hdeg_eq v
      _ = 2 * M.numEdges := M.sum_vertex_deg_eq_two_edges
  have hE_le : M.numEdges + 6 ≤ 3 * M.numVertices :=
    simple_planar_numEdges_le_three_sub_six M.toCombMap hP hS hn3
  -- Sum `|A idx|` over all 60 palettes: `∑ idx, |A idx| ≥ 30 n - 2 E ≥ 24 n + 12`!
  have hsum_A : 24 * Fintype.card M.Vertex + 12 ≤ ∑ idx : I, (A idx).card := by
    have hswap : ∑ idx : I, (A idx).card = ∑ v : M.Vertex, (Finset.univ.filter fun idx : I => v ∈ A idx).card := by
      calc ∑ idx : I, (A idx).card
          = ∑ idx : I, ∑ v : M.Vertex, if v ∈ A idx then 1 else 0 :=
              Finset.sum_congr rfl fun idx _ => by rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]; congr 1; ext v; simp
        _ = ∑ v : M.Vertex, ∑ idx : I, if v ∈ A idx then 1 else 0 := Finset.sum_comm
        _ = ∑ v : M.Vertex, (Finset.univ.filter fun idx : I => v ∈ A idx).card :=
              Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
    have hZ : ∑ v : M.Vertex, ((30 : ℤ) - (Dm.totDeg v : ℤ)) ≤
        ∑ v : M.Vertex, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℤ) :=
      Finset.sum_le_sum fun v _ => (hA_cov v).1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hZ
    have hdegZ : ∑ v : M.Vertex, (Dm.totDeg v : ℤ) = 2 * (M.numEdges : ℤ) := by exact_mod_cast hsum_deg
    rw [hdegZ] at hZ
    have hsumZ : ((∑ idx : I, (A idx).card : ℕ) : ℤ) =
        ∑ v : M.Vertex, ((Finset.univ.filter fun idx : I => v ∈ A idx).card : ℤ) := by
      rw [hswap]; simp
    change M.numEdges + 6 ≤ 3 * Fintype.card M.Vertex at hE_le
    omega
  have hIne : (Finset.univ : Finset I).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, hI60]; omega)
  obtain ⟨idx₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset I) (fun idx => (A idx).card) hIne
  have hle : ∑ idx : I, (A idx).card ≤ 60 * (A idx₀).card := by
    calc ∑ idx : I, (A idx).card ≤ ∑ _idx : I, (A idx₀).card := Finset.sum_le_sum fun idx _ => hmax idx (Finset.mem_univ _)
      _ = 60 * (A idx₀).card := by simp [hI60]
  exact ⟨A idx₀, hA_acyc idx₀, by omega⟩

end BorodinSixtyPalette

/-! ## Section 5: Theorem A.2(2) — Continuous `MAD < 36 / 7` Transport Bound & Corollaries -/

section ContinuousMADBound

variable {V : Type*}

/-- Weighted bipartite matching duality via `DPCG.vonNeumann_minimax` + `TotalUnimodularity`. -/
private lemma weighted_bipartite_matching_duality_local [Fintype V] [DecidableEq V]
    {U W : Finset V} (hUW : Disjoint U W) (adj : V → V → Prop)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) {τ : ℝ}
    (hcov : ∀ C : Finset V, C ⊆ U ∪ W →
      (∀ u ∈ U, ∀ v ∈ W, adj u v → u ∈ C ∨ v ∈ C) → τ ≤ ∑ v ∈ C, w v) :
    ∃ f : V → V → ℝ,
      (∀ u v, 0 ≤ f u v) ∧
      (∀ u v, ¬ (u ∈ U ∧ v ∈ W ∧ adj u v) → f u v = 0) ∧
      (∀ u ∈ U, ∑ v ∈ W, f u v ≤ w u) ∧
      (∀ v ∈ W, ∑ u ∈ U, f u v ≤ w v) ∧
      τ ≤ ∑ u ∈ U, ∑ v ∈ W, f u v := by
  by_cases hτ0 : τ ≤ 0
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl, fun u _ => by simpa using hw u,
      fun v _ => by simpa using hw v, by simpa using hτ0⟩
  push Not at hτ0
  let SV : Finset V := (U ∪ W).filter (fun v => 0 < w v)
  let SE : Finset (V × V) := (U ×ˢ W).filter (fun e => adj e.1 e.2 ∧ 0 < w e.1 ∧ 0 < w e.2)
  let Z : Finset V := (U ∪ W).filter (fun v => w v = 0)
  have hZ_sum : ∑ v ∈ Z, w v = 0 :=
    Finset.sum_eq_zero fun v hv => (Finset.mem_filter.mp hv).2
  have hcov_pos : ∀ C' : Finset V, C' ⊆ SV →
      (∀ e ∈ SE, e.1 ∈ C' ∨ e.2 ∈ C') → τ ≤ ∑ v ∈ C', w v := by
    intro C' hC' hhit
    have hsub : C' ∪ Z ⊆ U ∪ W :=
      Finset.union_subset (hC'.trans (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hfull : ∀ u ∈ U, ∀ v ∈ W, adj u v → u ∈ C' ∪ Z ∨ v ∈ C' ∪ Z := by
      intro u hu v hv huv
      by_cases hwu : w u = 0
      · exact Or.inl (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hu, hwu⟩))
      by_cases hwv : w v = 0
      · exact Or.inr (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hv, hwv⟩))
      have he : (u, v) ∈ SE := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩,
        huv, lt_of_le_of_ne (hw u) (Ne.symm hwu), lt_of_le_of_ne (hw v) (Ne.symm hwv)⟩
      rcases hhit (u, v) he with h1 | h2
      · exact Or.inl (Finset.mem_union_left _ h1)
      · exact Or.inr (Finset.mem_union_left _ h2)
    have h1 := hcov (C' ∪ Z) hsub hfull
    have hdisj : Disjoint C' Z := Finset.disjoint_left.mpr fun v hvC hvZ => by
      have hpos : 0 < w v := (Finset.mem_filter.mp (hC' hvC)).2
      have hz0 : w v = 0 := (Finset.mem_filter.mp hvZ).2
      linarith
    rw [Finset.sum_union hdisj, hZ_sum, add_zero] at h1
    exact h1
  have hSE_ne : SE.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 := hcov_pos ∅ (Finset.empty_subset _) (fun e he => by rw [h] at he; exact absurd he (Finset.notMem_empty e))
    simp only [Finset.sum_empty] at h0
    linarith
  have hSV_ne : SV.Nonempty := by
    obtain ⟨e, he⟩ := hSE_ne
    have hmem := Finset.mem_filter.mp he
    exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_product.mp hmem.1).1, hmem.2.2.1⟩⟩
  let _instNE_SE : Nonempty {e // e ∈ SE} := ⟨⟨hSE_ne.choose, hSE_ne.choose_spec⟩⟩
  let _instNE_SV : Nonempty {v // v ∈ SV} := ⟨⟨hSV_ne.choose, hSV_ne.choose_spec⟩⟩
  let M : {e // e ∈ SE} → {v // v ∈ SV} → ℝ := fun e v =>
    (if v.1 = e.1.1 ∨ v.1 = e.1.2 then (1 : ℝ) else 0) / w v.1
  obtain ⟨x, hx⟩ := exists_rowMin_eq_vPrimal M
  obtain ⟨y, hy⟩ := exists_colMax_eq_vDual M
  have hminimax : vPrimal M = vDual M := vonNeumann_minimax M
  set γ : ℝ := vPrimal M
  have hγ_pos : 0 < γ := by
    have hkap : 0 < kappa M := by
      rw [kappa_eq]
      refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) ?_
      rw [Finset.lt_inf'_iff]
      intro e _
      have he1_SV : e.1.1 ∈ SV :=
        Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1,
          (Finset.mem_filter.mp e.2).2.2.1⟩
      have hterm : 0 < M e ⟨e.1.1, he1_SV⟩ := by
        dsimp only [M]
        simp only [true_or, ↓reduceIte]
        exact div_pos zero_lt_one (Finset.mem_filter.mp he1_SV).2
      have hnn : ∀ v : {v // v ∈ SV}, 0 ≤ M e v := fun v =>
        div_nonneg (by split_ifs <;> norm_num) (le_of_lt (Finset.mem_filter.mp v.2).2)
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := M e) (fun v _ => hnn v) (Finset.mem_univ (⟨e.1.1, he1_SV⟩ : {v // v ∈ SV})))
    exact lt_of_lt_of_le hkap (kappa_le_vPrimal M)
  let B_inc : Matrix {e // e ∈ SE} {v // v ∈ SV} ℤ := fun e v =>
    if v.1 = e.1.1 ∨ v.1 = e.1.2 then 1 else 0
  have hB_tu : IsTotallyUnimodular B_inc := by
    have hT : HasEquitableRowSigning B_inc.transpose := by
      intro S _
      refine ⟨fun v => if v.1 ∈ U then 1 else -1, fun v _ => by dsimp only; split_ifs <;> simp, fun e => ?_⟩
      have heU : e.1.1 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1
      have heW : e.1.2 ∈ W := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).2
      have he_ne : e.1.1 ≠ e.1.2 := fun h => Finset.disjoint_left.mp hUW heU (h ▸ heW)
      have he2_notU : e.1.2 ∉ U := fun h => Finset.disjoint_left.mp hUW h heW
      have he1_SV : e.1.1 ∈ SV :=
        Finset.mem_filter.mpr ⟨Finset.mem_union_left _ heU, (Finset.mem_filter.mp e.2).2.2.1⟩
      have he2_SV : e.1.2 ∈ SV :=
        Finset.mem_filter.mpr ⟨Finset.mem_union_right _ heW, (Finset.mem_filter.mp e.2).2.2.2⟩
      let v1 : {v // v ∈ SV} := ⟨e.1.1, he1_SV⟩
      let v2 : {v // v ∈ SV} := ⟨e.1.2, he2_SV⟩
      have hv_ne : v1 ≠ v2 := fun h => he_ne (congrArg Subtype.val h)
      have hsum_eq : ∑ v ∈ S, (if v.1 ∈ U then (1 : ℤ) else -1) * B_inc.transpose v e =
          (if v1 ∈ S then (1 : ℤ) else 0) + (if v2 ∈ S then (-1 : ℤ) else 0) := by
        have hsub : S ∩ {v1, v2} ⊆ S := Finset.inter_subset_left
        rw [← Finset.sum_subset hsub]
        · have hinter : S ∩ ({v1, v2} : Finset _) = ({v1, v2} : Finset _).filter (fun v => v ∈ S) := by
            ext v; simp [and_comm]
          rw [hinter, Finset.sum_filter, Finset.sum_pair hv_ne]
          change (if v1 ∈ S then (if v1.1 ∈ U then (1 : ℤ) else -1) * B_inc e v1 else 0) +
              (if v2 ∈ S then (if v2.1 ∈ U then (1 : ℤ) else -1) * B_inc e v2 else 0) = _
          simp [v1, v2, B_inc, heU, he2_notU]
        · intro v hvS hnot
          have h1 : v ≠ v1 := fun h => hnot (Finset.mem_inter.mpr ⟨hvS, by simp [h]⟩)
          have h2 : v ≠ v2 := fun h => hnot (Finset.mem_inter.mpr ⟨hvS, by simp [h]⟩)
          have hn1 : v.1 ≠ e.1.1 := fun h => h1 (Subtype.ext h)
          have hn2 : v.1 ≠ e.1.2 := fun h => h2 (Subtype.ext h)
          change (if v.1 ∈ U then (1 : ℤ) else -1) * B_inc e v = 0
          simp [B_inc, hn1, hn2]
      rw [hsum_eq, mem_pm_one_zero_iff]
      split_ifs <;> omega
    exact (isTotallyUnimodular_of_equitableRowSigning hT).transpose
  let z : {v // v ∈ SV} → ℝ := fun v => min 1 (x v / (γ * w v.1))
  have hz_mem : z ∈ BoxPoly B_inc (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 2) := by
    refine ⟨fun v => ⟨?_, ?_⟩, fun e => ?_⟩
    · dsimp only [z]; simp only [Int.cast_zero]
      exact le_min zero_le_one (div_nonneg (x.nonneg v)
        (mul_nonneg (le_of_lt hγ_pos) (le_of_lt (Finset.mem_filter.mp v.2).2)))
    · dsimp only [z]; simp only [Int.cast_one]; exact min_le_left _ _
    have heU : e.1.1 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1
    have heW : e.1.2 ∈ W := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).2
    have he_ne : e.1.1 ≠ e.1.2 := fun h => Finset.disjoint_left.mp hUW heU (h ▸ heW)
    have he1_SV : e.1.1 ∈ SV :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ heU, (Finset.mem_filter.mp e.2).2.2.1⟩
    have he2_SV : e.1.2 ∈ SV :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_right _ heW, (Finset.mem_filter.mp e.2).2.2.2⟩
    let v1 : {v // v ∈ SV} := ⟨e.1.1, he1_SV⟩
    let v2 : {v // v ∈ SV} := ⟨e.1.2, he2_SV⟩
    have hv_ne : v1 ≠ v2 := fun h => he_ne (congrArg Subtype.val h)
    have hsum_B : ∑ v : {v // v ∈ SV}, (B_inc e v : ℝ) * z v = z v1 + z v2 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({v1, v2} : Finset _))]
      · rw [Finset.sum_pair hv_ne]; simp [B_inc, v1, v2]
      · intro v _ hnot
        have hn1 : v.1 ≠ e.1.1 := fun h => hnot (by have : v = v1 := Subtype.ext h; simp [this])
        have hn2 : v.1 ≠ e.1.2 := fun h => hnot (by have : v = v2 := Subtype.ext h; simp [this])
        simp [B_inc, hn1, hn2]
    have hsum_M : matVec M x e = x v1 / w v1.1 + x v2 / w v2.1 := by
      unfold matVec
      rw [← Finset.sum_subset (Finset.subset_univ ({v1, v2} : Finset _))]
      · rw [Finset.sum_pair hv_ne]
        simp only [M, v1, v2, true_or, or_true, ↓reduceIte, one_div]; ring
      · intro v _ hnot
        have hn1 : v.1 ≠ e.1.1 := fun h => hnot (by have : v = v1 := Subtype.ext h; simp [this])
        have hn2 : v.1 ≠ e.1.2 := fun h => hnot (by have : v = v2 := Subtype.ext h; simp [this])
        simp [M, hn1, hn2]
    have hrow : γ ≤ x v1 / w v1.1 + x v2 / w v2.1 := by
      rw [← hsum_M, ← hx]; exact rowMin_le M x e
    have hdiv_ge : 1 ≤ x v1 / (γ * w v1.1) + x v2 / (γ * w v2.1) := by
      have h1 : (x v1 / w v1.1 + x v2 / w v2.1) / γ = x v1 / (γ * w v1.1) + x v2 / (γ * w v2.1) := by
        field_simp [ne_of_gt hγ_pos, ne_of_gt (Finset.mem_filter.mp he1_SV).2,
          ne_of_gt (Finset.mem_filter.mp he2_SV).2]
      rw [← h1, one_le_div hγ_pos]; exact hrow
    rw [hsum_B]
    have h01_1 : z v1 ≤ 1 := min_le_left _ _
    have h01_2 : z v2 ≤ 1 := min_le_left _ _
    have hge1 : 1 ≤ z v1 + z v2 := by
      have ha : 0 ≤ x v1 / (γ * w v1.1) := div_nonneg (x.nonneg v1)
        (mul_nonneg (le_of_lt hγ_pos) (le_of_lt (Finset.mem_filter.mp he1_SV).2))
      have hb : 0 ≤ x v2 / (γ * w v2.1) := div_nonneg (x.nonneg v2)
        (mul_nonneg (le_of_lt hγ_pos) (le_of_lt (Finset.mem_filter.mp he2_SV).2))
      dsimp only [z]
      rcases le_total 1 (x v1 / (γ * w v1.1)) with h1 | h1 <;>
        rcases le_total 1 (x v2 / (γ * w v2.1)) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]; linarith
      · rw [min_eq_left h1, min_eq_right h2]; linarith
      · rw [min_eq_right h1, min_eq_left h2]; linarith
      · rw [min_eq_right h1, min_eq_right h2]; exact hdiv_ge
    exact ⟨by simpa using hge1, by norm_num; linarith⟩
  obtain ⟨c_int, hc_mem, hc_min⟩ := tu_box_polytope_exists_int_min hB_tu
    (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun v => w v.1) ⟨z, hz_mem⟩
  let C' : Finset V := (Finset.univ.filter (fun v : {v // v ∈ SV} => c_int v = 1)).image Subtype.val
  have hC'_sub : C' ⊆ SV := fun v hv => by rcases Finset.mem_image.mp hv with ⟨v', _, rfl⟩; exact v'.2
  have hC'_hit : ∀ e ∈ SE, e.1 ∈ C' ∨ e.2 ∈ C' := by
    intro e he
    let e' : {e // e ∈ SE} := ⟨e, he⟩
    have heU : e.1 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    have heW : e.2 ∈ W := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
    have he_ne : e.1 ≠ e.2 := fun h => Finset.disjoint_left.mp hUW heU (h ▸ heW)
    have he1_SV : e.1 ∈ SV :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ heU, (Finset.mem_filter.mp he).2.2.1⟩
    have he2_SV : e.2 ∈ SV :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_right _ heW, (Finset.mem_filter.mp he).2.2.2⟩
    let v1 : {v // v ∈ SV} := ⟨e.1, he1_SV⟩
    let v2 : {v // v ∈ SV} := ⟨e.2, he2_SV⟩
    have hv_ne : v1 ≠ v2 := fun h => he_ne (congrArg Subtype.val h)
    have hrow := (hc_mem.2 e').1
    have hsum_B : ∑ v : {v // v ∈ SV}, (B_inc e' v : ℝ) * (c_int v : ℝ) =
        (c_int v1 : ℝ) + (c_int v2 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({v1, v2} : Finset _))]
      · rw [Finset.sum_pair hv_ne]; simp [B_inc, e', v1, v2]
      · intro v _ hnot
        have hn1 : v.1 ≠ e.1 := fun h => hnot (by have : v = v1 := Subtype.ext h; simp [this])
        have hn2 : v.1 ≠ e.2 := fun h => hnot (by have : v = v2 := Subtype.ext h; simp [this])
        simp [B_inc, e', hn1, hn2]
    rw [hsum_B] at hrow
    have h01 : ∀ v : {v // v ∈ SV}, c_int v = 0 ∨ c_int v = 1 := fun v => by
      have hb := hc_mem.1 v; dsimp only at hb
      have h0 : (0 : ℤ) ≤ c_int v := by exact_mod_cast hb.1
      have h1 : c_int v ≤ 1 := by exact_mod_cast hb.2
      omega
    have hge : 1 ≤ c_int v1 + c_int v2 := by
      have : ((1 : ℤ) : ℝ) ≤ ((c_int v1 + c_int v2 : ℤ) : ℝ) := by simpa using hrow
      exact_mod_cast this
    rcases h01 v1 with h1 | h1
    · have h2 : c_int v2 = 1 := by rcases h01 v2 with h | h <;> omega
      exact Or.inr (Finset.mem_image.mpr ⟨v2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
  have hC'_sum : ∑ v ∈ C', w v = ∑ v : {v // v ∈ SV}, w v.1 * (c_int v : ℝ) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hb := hc_mem.1 v; dsimp only at hb
    have h0 : (0 : ℤ) ≤ c_int v := by exact_mod_cast hb.1
    have h1 : c_int v ≤ 1 := by exact_mod_cast hb.2
    by_cases hc1 : c_int v = 1
    · simp [hc1]
    · have hc0 : c_int v = 0 := by omega
      simp [hc0]
  have hτ_le_invγ : τ ≤ 1 / γ := by
    calc τ ≤ ∑ v ∈ C', w v := hcov_pos C' hC'_sub hC'_hit
      _ = ∑ v : {v // v ∈ SV}, w v.1 * (c_int v : ℝ) := hC'_sum
      _ ≤ ∑ v : {v // v ∈ SV}, w v.1 * z v := hc_min z hz_mem
      _ ≤ ∑ v : {v // v ∈ SV}, w v.1 * (x v / (γ * w v.1)) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hw v.1)
      _ = ∑ v : {v // v ∈ SV}, x v / γ := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hwv : w v.1 ≠ 0 := ne_of_gt (Finset.mem_filter.mp v.2).2
            field_simp [hwv, ne_of_gt hγ_pos]
      _ = (∑ v : {v // v ∈ SV}, x v) / γ := by rw [Finset.sum_div]
      _ = 1 / γ := by rw [x.sum_eq_one]
  let f : V → V → ℝ := fun u v => if h : (u, v) ∈ SE then y ⟨(u, v), h⟩ / γ else 0
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v; dsimp only [f]
    split_ifs with h
    · exact div_nonneg (y.nonneg ⟨(u, v), h⟩) (le_of_lt hγ_pos)
    · exact le_rfl
  · intro u v hnot; dsimp only [f]
    have hnSE : (u, v) ∉ SE := fun h => by
      have hm := Finset.mem_filter.mp h; have hp := Finset.mem_product.mp hm.1
      exact hnot ⟨hp.1, hp.2, hm.2.1⟩
    simp [hnSE]
  · intro u hu
    by_cases hwu : 0 < w u
    · have hu_SV : u ∈ SV := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hu, hwu⟩
      have hcol := (le_colMax M y ⟨u, hu_SV⟩).trans (by rw [hy, ← hminimax])
      unfold matTVec at hcol
      have hsum_f : ∑ v ∈ W, f u v =
          (∑ e : {e // e ∈ SE}, if u = e.1.1 ∨ u = e.1.2 then y e else 0) / γ := by
        rw [Finset.sum_div]
        have h1 : ∑ e : {e // e ∈ SE}, (if u = e.1.1 ∨ u = e.1.2 then y e else 0) / γ =
            ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ SE} => e.1.1 = u), y e / γ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hne2 : u ≠ e.1.2 := fun h =>
            Finset.disjoint_left.mp hUW hu (h ▸ (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).2)
          by_cases h1 : e.1.1 = u <;> simp [h1, Ne.symm, hne2]
        rw [h1]
        have h2 : ∑ v ∈ W, f u v = ∑ v ∈ W.filter (fun v => (u, v) ∈ SE), f u v := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => by dsimp only [f]; split_ifs <;> rfl
        rw [h2]
        refine Finset.sum_bij (fun v hv => ⟨(u, v), (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_ ?_
        · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · intro _ _ _ _ heq; exact congrArg (fun x => x.1.2) heq
        · intro e he
          have he1 : e.1.1 = u := (Finset.mem_filter.mp he).2
          have heW : e.1.2 ∈ W := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).2
          refine ⟨e.1.2, Finset.mem_filter.mpr ⟨heW, by rw [← he1]; exact e.2⟩,
            Subtype.ext (Prod.ext he1.symm rfl)⟩
        · intro v hv; simp [f, (Finset.mem_filter.mp hv).2]
      rw [hsum_f]
      have hcol' : (∑ e : {e // e ∈ SE}, if u = e.1.1 ∨ u = e.1.2 then y e else 0) / w u ≤ γ := by
        rw [Finset.sum_div]
        refine le_trans ?_ hcol
        exact le_of_eq (Finset.sum_congr rfl fun e _ => by dsimp only [M]; split_ifs <;> ring)
      rw [div_le_iff₀ hγ_pos]
      rw [div_le_iff₀ hwu] at hcol'
      linarith
    · have h0 : ∑ v ∈ W, f u v = 0 := Finset.sum_eq_zero fun v _ => by
        have hnSE : (u, v) ∉ SE := fun h => hwu (Finset.mem_filter.mp h).2.2.1
        simp [f, hnSE]
      rw [h0]; exact hw u
  · intro v hv
    by_cases hwv : 0 < w v
    · have hv_SV : v ∈ SV := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hv, hwv⟩
      have hcol := (le_colMax M y ⟨v, hv_SV⟩).trans (by rw [hy, ← hminimax])
      unfold matTVec at hcol
      have hsum_f : ∑ u ∈ U, f u v =
          (∑ e : {e // e ∈ SE}, if v = e.1.1 ∨ v = e.1.2 then y e else 0) / γ := by
        rw [Finset.sum_div]
        have h1 : ∑ e : {e // e ∈ SE}, (if v = e.1.1 ∨ v = e.1.2 then y e else 0) / γ =
            ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ SE} => e.1.2 = v), y e / γ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hne1 : v ≠ e.1.1 := fun h =>
            Finset.disjoint_right.mp hUW hv (h ▸ (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1)
          by_cases h2 : e.1.2 = v <;> simp [h2, hne1, Ne.symm]
        rw [h1]
        have h2 : ∑ u ∈ U, f u v = ∑ u ∈ U.filter (fun u => (u, v) ∈ SE), f u v := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => by dsimp only [f]; split_ifs <;> rfl
        rw [h2]
        refine Finset.sum_bij (fun u hu => ⟨(u, v), (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · intro _ _ _ _ heq; exact congrArg (fun x => x.1.1) heq
        · intro e he
          have he2 : e.1.2 = v := (Finset.mem_filter.mp he).2
          have heU : e.1.1 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1
          refine ⟨e.1.1, Finset.mem_filter.mpr ⟨heU, by rw [← he2]; exact e.2⟩,
            Subtype.ext (Prod.ext rfl he2.symm)⟩
        · intro u hu; simp [f, (Finset.mem_filter.mp hu).2]
      rw [hsum_f]
      have hcol' : (∑ e : {e // e ∈ SE}, if v = e.1.1 ∨ v = e.1.2 then y e else 0) / w v ≤ γ := by
        rw [Finset.sum_div]
        refine le_trans ?_ hcol
        exact le_of_eq (Finset.sum_congr rfl fun e _ => by dsimp only [M]; split_ifs <;> ring)
      rw [div_le_iff₀ hγ_pos]
      rw [div_le_iff₀ hwv] at hcol'
      linarith
    · have h0 : ∑ u ∈ U, f u v = 0 := Finset.sum_eq_zero fun u _ => by
        have hnSE : (u, v) ∉ SE := fun h => hwv (Finset.mem_filter.mp h).2.2.2
        simp [f, hnSE]
      rw [h0]; exact hw v
  · have htot : ∑ u ∈ U, ∑ v ∈ W, f u v = 1 / γ := by
      rw [← Finset.sum_product']
      have h1 : ∑ e ∈ U ×ˢ W, f e.1 e.2 = ∑ e ∈ SE, f e.1 e.2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ hn => by simp [f, hn]
      rw [h1]
      have h2 : ∑ e ∈ SE, f e.1 e.2 = (∑ e : {e // e ∈ SE}, y e) / γ := by
        rw [Finset.sum_div, ← Finset.sum_attach SE]
        refine Finset.sum_congr rfl fun e _ => by simp [f, e.2]
      rw [h2, y.sum_eq_one]
    rw [htot]
    exact hτ_le_invγ

/-- Monotone vertex enumeration for a real weight function. -/
private lemma exists_monotone_equiv_local [Fintype V] (w : V → ℝ) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i j : Fin (Fintype.card V), i ≤ j → w (e i) ≤ w (e j) := by
  classical
  have hgen : ∀ n : ℕ, ∀ (S : Finset V), S.card = n →
      ∃ e : Fin n ≃ {v // v ∈ S}, ∀ i j : Fin n, i ≤ j → w (e i).1 ≤ w (e j).1 := by
    intro n
    induction n with
    | zero =>
      intro S hS
      have hempty : S = ∅ := Finset.card_eq_zero.mp hS
      refine ⟨⟨fun i => Fin.elim0 i, fun v => by
          rcases v with ⟨v, hv⟩; rw [hempty] at hv; exact absurd hv (Finset.notMem_empty v),
        fun i => Fin.elim0 i, fun v => by
          rcases v with ⟨v, hv⟩; rw [hempty] at hv; exact absurd hv (Finset.notMem_empty v)⟩,
        fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro S hS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmS, hm_min⟩ := Finset.exists_min_image S w hSne
      have hcard' : (S.erase m).card = n := by rw [Finset.card_erase_of_mem hmS, hS]; simp
      obtain ⟨e', he'_mono⟩ := ih (S.erase m) hcard'
      let toFun : Fin (n + 1) → {v // v ∈ S} := fun i =>
        if h0 : i.val = 0 then ⟨m, hmS⟩
        else ⟨(e' ⟨i.val - 1, by omega⟩).1, Finset.mem_of_mem_erase (e' ⟨i.val - 1, by omega⟩).2⟩
      let invFun : {v // v ∈ S} → Fin (n + 1) := fun v =>
        if hv : v.1 = m then ⟨0, Nat.succ_pos n⟩
        else ⟨(e'.symm ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).val + 1, by omega⟩
      have hleft : Function.LeftInverse invFun toFun := by
        intro i; dsimp only [toFun, invFun]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
        · simp only [h0, ↓reduceDIte]
          have hne : (e' ⟨i.val - 1, by omega⟩).1 ≠ m :=
            Finset.ne_of_mem_erase (e' ⟨i.val - 1, by omega⟩).2
          simp only [hne, ↓reduceDIte]
          have heq : e'.symm ⟨(e' ⟨i.val - 1, by omega⟩).1,
              Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (e' ⟨i.val - 1, by omega⟩).2⟩⟩ =
              ⟨i.val - 1, by omega⟩ := e'.symm_apply_apply _
          apply Fin.ext; dsimp only; rw [heq]; dsimp only; omega
      have hright : Function.RightInverse invFun toFun := by
        intro v; dsimp only [toFun, invFun]
        by_cases hv : v.1 = m
        · simp only [hv, ↓reduceDIte]; exact Subtype.ext hv.symm
        · simp only [hv, ↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
          apply Subtype.ext; dsimp only; rw [Fin.eta]
          exact congrArg Subtype.val (e'.apply_symm_apply ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩)
      refine ⟨⟨toFun, invFun, hleft, hright⟩, fun i j hij => ?_⟩
      change w (toFun i).1 ≤ w (toFun j).1; dsimp only [toFun]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte]
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceDIte]; exact le_rfl
        · simp only [hj0, ↓reduceDIte]
          exact hm_min _ (Finset.mem_of_mem_erase (e' ⟨j.val - 1, by omega⟩).2)
      · have hj0 : j.val ≠ 0 := by have : i.val ≤ j.val := hij; omega
        simp only [hi0, hj0, ↓reduceDIte]
        exact he'_mono ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
          (show i.val - 1 ≤ j.val - 1 by have : i.val ≤ j.val := hij; omega)
  obtain ⟨e, he⟩ := hgen (Fintype.card V) Finset.univ Finset.card_univ
  let eV : {v : V // v ∈ (Finset.univ : Finset V)} ≃ V :=
    ⟨Subtype.val, fun v => ⟨v, Finset.mem_univ v⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨e.trans eV, fun i j hij => he i j hij⟩

/-- Discrete layer-sum density bound for arbitrary real slope `d`. -/
private lemma layer_sum_edge_le_local [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] {d : ℝ}
    (hdeg : ∀ S : Finset V, (∑ u ∈ S, ∑ v ∈ S, if adj u v then (1 : ℝ) else 0) ≤ d * (S.card : ℝ))
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    (∑ u : V, ∑ v : V, if adj u v then min (w u) (w v) else 0) ≤ d * ∑ v : V, w v := by
  let n : ℕ := Fintype.card V
  obtain ⟨e, he_mono⟩ := exists_monotone_equiv_local w
  let Δ : Fin n → ℝ := fun k =>
    if hk : k.val = 0 then w (e k) else w (e k) - w (e ⟨k.val - 1, by omega⟩)
  have hΔ_nn : ∀ k : Fin n, 0 ≤ Δ k := fun k => by
    dsimp only [Δ]; split_ifs with hk
    · exact hw (e k)
    · linarith [he_mono ⟨k.val - 1, by omega⟩ k (show k.val - 1 ≤ k.val by omega)]
  have hw_eq : ∀ m : Fin n, w (e m) = ∑ k : Fin n, if k ≤ m then Δ k else 0 := by
    intro ⟨m, hm⟩
    induction m with
    | zero =>
      rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin n)]
      · simp [Δ]
      · intro k _ hkne
        have hgt : ¬ k ≤ ⟨0, hm⟩ := fun h => hkne (Fin.ext (Nat.eq_zero_of_le_zero h))
        simp [hgt]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ m ih =>
      have hprev := ih (by omega)
      have hsplit : (∑ k : Fin n, if k ≤ (⟨m + 1, hm⟩ : Fin n) then Δ k else 0) =
          Δ ⟨m + 1, hm⟩ + ∑ k : Fin n, if k ≤ (⟨m, by omega⟩ : Fin n) then Δ k else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        have hset : Finset.univ.filter (fun k : Fin n => k ≤ ⟨m + 1, hm⟩) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun k : Fin n => k ≤ ⟨m, by omega⟩)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff]; omega
        have hnot : (⟨m + 1, hm⟩ : Fin n) ∉ Finset.univ.filter (fun k : Fin n => k ≤ ⟨m, by omega⟩) := by
          simp [Fin.le_def]
        rw [hset, Finset.sum_insert hnot]
      rw [hsplit, ← hprev]; dsimp only [Δ]
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]; ring
  have hmin_eq : ∀ i j : Fin n,
      min (w (e i)) (w (e j)) = ∑ k : Fin n, if k ≤ i ∧ k ≤ j then Δ k else 0 := fun i j => by
    rcases le_total i j with hij | hji
    · rw [min_eq_left (he_mono i j hij), hw_eq i]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k ≤ i
      · simp [hki, hki.trans hij]
      · simp [hki]
    · rw [min_eq_right (he_mono j i hji), hw_eq j]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkj : k ≤ j
      · simp [hkj, hkj.trans hji]
      · simp [hkj]
  have hL : (∑ u : V, ∑ v : V, if adj u v then min (w u) (w v) else 0) =
      ∑ k : Fin n, Δ k * ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j), if adj (e i) (e j) then (1 : ℝ) else 0 := by
    rw [← Equiv.sum_comp e]; simp_rw [← Equiv.sum_comp e]
    calc ∑ i : Fin n, ∑ j : Fin n, (if adj (e i) (e j) then min (w (e i)) (w (e j)) else 0)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (if k ≤ i ∧ k ≤ j then Δ k * (if adj (e i) (e j) then (1 : ℝ) else 0) else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            by_cases hadj : adj (e i) (e j) <;> simp [hadj, hmin_eq i j]
      _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
            (if k ≤ i ∧ k ≤ j then Δ k * (if adj (e i) (e j) then (1 : ℝ) else 0) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            (if k ≤ i ∧ k ≤ j then Δ k * (if adj (e i) (e j) then (1 : ℝ) else 0) else 0) :=
          Finset.sum_comm
      _ = ∑ k : Fin n, Δ k * ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i),
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j),
              if adj (e i) (e j) then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hki : k ≤ i
          · simp only [hki, true_and, ↓reduceIte]
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by by_cases hkj : k ≤ j <;> simp [hkj]
          · simp [hki]
  rw [hL]
  have hstep_le : ∀ k : Fin n,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j),
          if adj (e i) (e j) then (1 : ℝ) else 0) ≤
      d * ((Finset.univ.filter (fun i : Fin n => k ≤ i)).card : ℝ) := fun k => by
    let Sk : Finset V := (Finset.univ.filter (fun i : Fin n => k ≤ i)).image e
    have hcard : Sk.card = (Finset.univ.filter (fun i : Fin n => k ≤ i)).card :=
      Finset.card_image_of_injective _ e.injective
    have hsum_img : ∑ u ∈ Sk, ∑ v ∈ Sk, (if adj u v then (1 : ℝ) else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j),
            if adj (e i) (e j) then (1 : ℝ) else 0 := by
      dsimp only [Sk]
      rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_image (fun _ _ _ _ h => e.injective h)
    rw [← hsum_img, ← hcard]; exact hdeg Sk
  calc (∑ k : Fin n, Δ k * ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j), if adj (e i) (e j) then (1 : ℝ) else 0)
      ≤ ∑ k : Fin n, Δ k * (d * ((Finset.univ.filter (fun i : Fin n => k ≤ i)).card : ℝ)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hstep_le k) (hΔ_nn k)
    _ = d * ∑ k : Fin n, ∑ i : Fin n, if k ≤ i then Δ k else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    _ = d * ∑ i : Fin n, w (e i) := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (hw_eq i).symm
    _ = d * ∑ v : V, w v := by rw [Equiv.sum_comp e w]

private lemma multTable_le_21_local (r c : ℕ) : multTable r c ≤ 21 := by
  rcases r with _ | _ | _ | r <;> rcases c with _ | _ | _ | _ | c <;> simp [multTable]

private lemma multInt_le_21_local (H P : Finset (Fin 5)) (j l : Fin 5) : multInt H P j l ≤ 21 :=
  multTable_le_21_local _ _

private lemma bonusInt_nonneg_local (t : ℕ) : 0 ≤ bonusInt t := by
  rcases t with _ | _ | _ | _ | _ | t <;> simp [bonusInt]

private def maskMemL (m : ℕ) (c : Fin 5) : Bool := (m >>> c.val) % 2 == 1

private def maskCardL (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Fin 5 => maskMemL m c = true)).card

private def maskInterCardL (m1 m2 : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Fin 5 => maskMemL m1 c = true ∧ maskMemL m2 c = true)).card

private def multMaskL (hm pm : ℕ) (j l : Fin 5) : ℤ :=
  multTable (maskInterCardL pm hm) ((if maskMemL hm j then 2 else 0) + (if maskMemL hm l then 1 else 0))

private def bitOfL (c : Fin 5) : ℕ := 1 <<< c.val

private lemma p53_role_id_zero_local :
    ∀ h : Fin 16,
      let hm : ℕ := 2 * h.val
      (∑ j : Fin 5, ∑ l : Fin 5,
        if j ≠ 0 ∧ l ≠ 0 ∧ j ≠ l then
          multMaskL hm (31 - bitOfL 0 - bitOfL j - bitOfL l) j l
        else 0) + (maskCardL hm : ℤ) * bonusInt (maskCardL hm) = 108 := by
  decide +kernel

private lemma p53_edge_ineq_01_local :
    ∀ h : Fin 8, ∀ k : Fin 16,
      let hm : ℕ := 2 + 4 * h.val
      let km : ℕ := (k.val % 2) + 4 * (k.val / 2)
      bonusInt (maskCardL hm) +
        (∑ j : Fin 5, ∑ k' : Fin 5, ∑ l : Fin 5,
          if j.val ≥ 2 ∧ k'.val ≥ 2 ∧ l.val ≥ 2 ∧ j ≠ k' ∧ j ≠ l ∧ k' ≠ l then
            max (0 : ℤ) (multMaskL hm (bitOfL 1 + bitOfL k') j l + multMaskL km (bitOfL 0 + bitOfL j) k' l)
          else 0) ≤ 84 := by
  decide +kernel

private lemma multInt_map_perm_local (σ : Equiv.Perm (Fin 5)) (H P : Finset (Fin 5)) (j l : Fin 5) :
    multInt (H.map σ.toEmbedding) (P.map σ.toEmbedding) (σ j) (σ l) = multInt H P j l := by
  have hinter : (P.map σ.toEmbedding ∩ H.map σ.toEmbedding).card = (P ∩ H).card := by
    have : P.map σ.toEmbedding ∩ H.map σ.toEmbedding = (P ∩ H).map σ.toEmbedding := by ext x; simp
    rw [this, Finset.card_map]
  simp only [multInt, hinter, Finset.mem_map_equiv, Equiv.symm_apply_apply]

private def setMaskL (S : Finset (Fin 5)) : ℕ := ∑ c ∈ S, 1 <<< c.val

private lemma maskMemL_setMaskL (S : Finset (Fin 5)) (c : Fin 5) :
    maskMemL (setMaskL S) c = decide (c ∈ S) := by
  have h1 : ∀ c : Fin 5, ∀ S : Finset (Fin 5),
      ((∑ x ∈ S, 1 <<< x.val) >>> c.val) % 2 = if c ∈ S then 1 else 0 := by
    intro c S
    have hpow : ∀ x : Fin 5, 1 <<< x.val = 2 ^ x.val := fun x => by fin_cases x <;> decide
    simp_rw [hpow]
    have hsplit : (∑ x ∈ S, 2 ^ x.val) =
        (∑ x ∈ S.filter (fun x : Fin 5 => x.val < c.val), 2 ^ x.val) +
        (if c ∈ S then 2 ^ c.val else 0) +
        (∑ x ∈ S.filter (fun x : Fin 5 => c.val < x.val), 2 ^ x.val) := by
      have h1 : S = (S.filter (fun x : Fin 5 => x.val < c.val)) ∪
          (S.filter (fun x : Fin 5 => x.val = c.val)) ∪
          (S.filter (fun x : Fin 5 => c.val < x.val)) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · intro hx; rcases lt_trichotomy x.val c.val with h | h | h
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inl (Or.inr ⟨hx, h⟩)
          · exact Or.inr ⟨hx, h⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hd1 : Disjoint (S.filter (fun x : Fin 5 => x.val < c.val))
          (S.filter (fun x : Fin 5 => x.val = c.val)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hd2 : Disjoint ((S.filter (fun x : Fin 5 => x.val < c.val)) ∪
          (S.filter (fun x : Fin 5 => x.val = c.val)))
          (S.filter (fun x : Fin 5 => c.val < x.val)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have hc := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_union.mp h1 with h | h <;>
            (have := (Finset.mem_filter.mp h).2; omega)
      conv_lhs => rw [h1, Finset.sum_union hd2, Finset.sum_union hd1]
      congr 2
      have hfilt : S.filter (fun x : Fin 5 => x.val = c.val) = if c ∈ S then {c} else ∅ := by
        ext x; split_ifs with hc
        · simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
          exact ⟨fun h => h.2, fun h => ⟨(Fin.ext h) ▸ hc, h⟩⟩
        · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hx h; exact hc ((Fin.ext h) ▸ hx)
      rw [hfilt]; split_ifs <;> simp
    have hlow : (∑ x ∈ S.filter (fun x : Fin 5 => x.val < c.val), 2 ^ x.val) < 2 ^ c.val :=
      (Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans_lt
        (by fin_cases c <;> decide)
    have hhi : ∃ q : ℕ, (∑ x ∈ S.filter (fun x : Fin 5 => c.val < x.val), 2 ^ x.val) =
        2 ^ (c.val + 1) * q :=
      Finset.dvd_sum fun x hx => Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt (Finset.mem_filter.mp hx).2)
    obtain ⟨q, hq⟩ := hhi
    rw [hsplit, hq, Nat.shiftRight_eq_div_pow]
    have hpos : 0 < 2 ^ c.val := by positivity
    have hpow2 : 2 ^ (c.val + 1) * q = 2 ^ c.val * (2 * q) := by rw [pow_succ]; ring
    rw [hpow2, Nat.add_mul_div_left _ _ hpos]
    by_cases hc : c ∈ S
    · simp only [hc, ↓reduceIte]
      have h1 : ((∑ x ∈ S.filter (fun x : Fin 5 => x.val < c.val), 2 ^ x.val) + 2 ^ c.val) / 2 ^ c.val = 1 := by
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlow]
      rw [h1]; omega
    · simp only [hc, ↓reduceIte, add_zero, Nat.div_eq_of_lt hlow]; omega
  dsimp only [maskMemL, setMaskL]; rw [h1 c S]
  by_cases hc : c ∈ S <;> simp [hc]

private lemma setMaskL_lt_32 (S : Finset (Fin 5)) : setMaskL S < 32 := by
  have h1 : setMaskL S ≤ setMaskL Finset.univ := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have h2 : setMaskL Finset.univ = 31 := by decide
  omega

private lemma maskCardL_setMaskL (S : Finset (Fin 5)) : maskCardL (setMaskL S) = S.card := by
  dsimp only [maskCardL]; congr 1; ext c; simp [maskMemL_setMaskL]

private lemma multMaskL_setMaskL (H P : Finset (Fin 5)) (j l : Fin 5) :
    multMaskL (setMaskL H) (setMaskL P) j l = multInt H P j l := by
  dsimp only [multMaskL, multInt, maskInterCardL]
  have hinter : Finset.univ.filter (fun c : Fin 5 =>
      maskMemL (setMaskL P) c = true ∧ maskMemL (setMaskL H) c = true) = P ∩ H := by
    ext c; simp [maskMemL_setMaskL]
  rw [hinter, maskMemL_setMaskL, maskMemL_setMaskL]
  by_cases hj : j ∈ H <;> by_cases hl : l ∈ H <;> simp [hj, hl]

private lemma p53_role_sum_local (c₀ : Fin 5) (H : Finset (Fin 5)) (hc₀ : c₀ ∉ H) :
    (∑ j : Fin 5, ∑ l : Fin 5,
      if j ≠ c₀ ∧ l ≠ c₀ ∧ j ≠ l then
        multInt H (Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l)) j l
      else 0) + (H.card : ℤ) * bonusInt H.card = 108 := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap c₀ 0
  let H' : Finset (Fin 5) := H.map σ.toEmbedding
  have h0H' : (0 : Fin 5) ∉ H' := fun h => by
    rcases Finset.mem_map.mp h with ⟨x, hx, hxeq⟩
    exact hc₀ ((σ.injective (hxeq.trans (Equiv.swap_apply_left c₀ 0).symm)) ▸ hx)
  have hH'_card : H'.card = H.card := Finset.card_map _
  have hmask_even : setMaskL H' % 2 = 0 := by
    have hm := maskMemL_setMaskL H' 0; simp only [h0H', decide_false] at hm
    change ((setMaskL H' >>> 0) % 2 == 1) = false at hm
    simp only [Nat.shiftRight_zero, beq_eq_false_iff_ne] at hm; omega
  have hlt : setMaskL H' / 2 < 16 := by have := setMaskL_lt_32 H'; omega
  have hbase := p53_role_id_zero_local ⟨setMaskL H' / 2, hlt⟩
  have hm_eq : 2 * (setMaskL H' / 2) = setMaskL H' := by omega
  dsimp only at hbase; rw [hm_eq, maskCardL_setMaskL, hH'_card] at hbase
  rw [← hbase]; congr 1
  rw [← Equiv.sum_comp σ.symm]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp σ.symm]; refine Finset.sum_congr rfl fun l _ => ?_
  have hc0_eq : σ.symm 0 = c₀ := Equiv.swap_apply_right c₀ 0
  have hcond : (σ.symm j ≠ c₀ ∧ σ.symm l ≠ c₀ ∧ σ.symm j ≠ σ.symm l) ↔ (j ≠ 0 ∧ l ≠ 0 ∧ j ≠ l) :=
    ⟨fun ⟨h1, h2, h3⟩ => ⟨fun h => h1 (h ▸ hc0_eq), fun h => h2 (h ▸ hc0_eq), fun h => h3 (congrArg σ.symm h)⟩,
     fun ⟨h1, h2, h3⟩ => ⟨fun h => h1 (σ.symm.injective (h.trans hc0_eq.symm)),
       fun h => h2 (σ.symm.injective (h.trans hc0_eq.symm)), fun h => h3 (σ.symm.injective h)⟩⟩
  split_ifs with h1 h2 h3
  · rw [← multInt_map_perm_local σ]; simp only [Equiv.apply_symm_apply]
    have hP_map : (Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ σ.symm j ∧ x ≠ σ.symm l)).map
        σ.toEmbedding = Finset.univ.filter (fun x : Fin 5 => x ≠ 0 ∧ x ≠ j ∧ x ≠ l) := by
      ext y; simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, b, c⟩ => ⟨fun h0 => a (h0 ▸ hc0_eq), fun hj => b (congrArg σ.symm hj), fun hl => c (congrArg σ.symm hl)⟩,
        fun ⟨a, b, c⟩ => ⟨fun h0 => a (σ.symm.injective (h0.trans hc0_eq.symm)),
          fun hj => b (σ.symm.injective hj), fun hl => c (σ.symm.injective hl)⟩⟩
    rw [hP_map, ← multMaskL_setMaskL]; congr 1
    rcases h2 with ⟨hj0, hl0, hjl⟩
    clear * - hj0 hl0 hjl
    fin_cases j <;> fin_cases l <;> first | contradiction | decide
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h3) h1
  · rfl

private lemma p53_edge_bound_local (c₀ c₁ : Fin 5) (hcne : c₀ ≠ c₁)
    (H K : Finset (Fin 5)) (hc₀H : c₀ ∉ H) (hc₁H : c₁ ∈ H) (hc₁K : c₁ ∉ K) :
    bonusInt H.card +
      (∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
        if j ≠ c₀ ∧ j ≠ c₁ ∧ k ≠ c₀ ∧ k ≠ c₁ ∧ l ≠ c₀ ∧ l ≠ c₁ ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
          max (0 : ℤ) (multInt H ({c₁, k} : Finset (Fin 5)) j l +
            multInt K ({c₀, j} : Finset (Fin 5)) k l)
        else 0) ≤ 84 := by
  let τ : Equiv.Perm (Fin 5) := Equiv.swap c₀ 0
  let σ : Equiv.Perm (Fin 5) := τ.trans (Equiv.swap (τ c₁) 1)
  have hτc1_ne0 : τ c₁ ≠ 0 := fun h => hcne (τ.injective (h.trans (Equiv.swap_apply_left c₀ 0).symm)).symm
  have hσ0 : σ c₀ = 0 := by
    dsimp only [σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_left c₀ 0, Equiv.swap_apply_of_ne_of_ne hτc1_ne0.symm (by decide)]
  have hσ1 : σ c₁ = 1 := Equiv.swap_apply_left (τ c₁) 1
  let H' : Finset (Fin 5) := H.map σ.toEmbedding
  let K' : Finset (Fin 5) := K.map σ.toEmbedding
  have h0H' : (0 : Fin 5) ∉ H' := fun h => by
    rcases Finset.mem_map.mp h with ⟨x, hx, hxeq⟩
    exact hc₀H ((σ.injective (hxeq.trans hσ0.symm)) ▸ hx)
  have h1H' : (1 : Fin 5) ∈ H' := Finset.mem_map.mpr ⟨c₁, hc₁H, hσ1⟩
  have h1K' : (1 : Fin 5) ∉ K' := fun h => by
    rcases Finset.mem_map.mp h with ⟨x, hx, hxeq⟩
    exact hc₁K ((σ.injective (hxeq.trans hσ1.symm)) ▸ hx)
  have hmH0 : setMaskL H' % 2 = 0 := by
    have hm := maskMemL_setMaskL H' 0; simp only [h0H', decide_false] at hm
    change ((setMaskL H' >>> 0) % 2 == 1) = false at hm
    simp only [Nat.shiftRight_zero, beq_eq_false_iff_ne] at hm; omega
  have hmH1 : (setMaskL H' / 2) % 2 = 1 := by
    have hm := maskMemL_setMaskL H' 1; simp only [h1H', decide_true] at hm
    change ((setMaskL H' >>> 1) % 2 == 1) = true at hm
    simp only [Nat.shiftRight_eq_div_pow, pow_one, beq_iff_eq] at hm; exact hm
  have hmK1 : (setMaskL K' / 2) % 2 = 0 := by
    have hm := maskMemL_setMaskL K' 1; simp only [h1K', decide_false] at hm
    change ((setMaskL K' >>> 1) % 2 == 1) = false at hm
    simp only [Nat.shiftRight_eq_div_pow, pow_one, beq_eq_false_iff_ne] at hm; omega
  have hH'_lt : setMaskL H' / 4 < 8 := by have := setMaskL_lt_32 H'; omega
  have hK'_idx_lt : setMaskL K' % 2 + 2 * (setMaskL K' / 4) < 16 := by have := setMaskL_lt_32 K'; omega
  have hbase := p53_edge_ineq_01_local ⟨setMaskL H' / 4, hH'_lt⟩
    ⟨setMaskL K' % 2 + 2 * (setMaskL K' / 4), hK'_idx_lt⟩
  dsimp only at hbase
  have hH_rec : 2 + 4 * (setMaskL H' / 4) = setMaskL H' := by omega
  have hK_rec : (setMaskL K' % 2 + 2 * (setMaskL K' / 4)) % 2 +
      4 * ((setMaskL K' % 2 + 2 * (setMaskL K' / 4)) / 2) = setMaskL K' := by omega
  rw [hH_rec, hK_rec, maskCardL_setMaskL, Finset.card_map] at hbase
  refine le_trans ?_ hbase
  refine le_of_eq (congrArg (bonusInt H.card + ·) ?_)
  rw [← Equiv.sum_comp σ.symm]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp σ.symm]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp σ.symm]; refine Finset.sum_congr rfl fun l _ => ?_
  have hσs0 : σ.symm 0 = c₀ := by rw [← hσ0, Equiv.symm_apply_apply]
  have hσs1 : σ.symm 1 = c₁ := by rw [← hσ1, Equiv.symm_apply_apply]
  have hne0 : ∀ x : Fin 5, σ.symm x ≠ c₀ ↔ x ≠ 0 := fun x =>
    ⟨fun h h' => h (h' ▸ hσs0), fun h h' => h (σ.symm.injective (h'.trans hσs0.symm))⟩
  have hne1 : ∀ x : Fin 5, σ.symm x ≠ c₁ ↔ x ≠ 1 := fun x =>
    ⟨fun h h' => h (h' ▸ hσs1), fun h h' => h (σ.symm.injective (h'.trans hσs1.symm))⟩
  have hge2 : ∀ x : Fin 5, (x ≠ 0 ∧ x ≠ 1) ↔ x.val ≥ 2 := fun x => by fin_cases x <;> decide
  have hcond : (σ.symm j ≠ c₀ ∧ σ.symm j ≠ c₁ ∧ σ.symm k ≠ c₀ ∧ σ.symm k ≠ c₁ ∧
      σ.symm l ≠ c₀ ∧ σ.symm l ≠ c₁ ∧ σ.symm j ≠ σ.symm k ∧ σ.symm j ≠ σ.symm l ∧
      σ.symm k ≠ σ.symm l) ↔
      (j.val ≥ 2 ∧ k.val ≥ 2 ∧ l.val ≥ 2 ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) := by
    simp only [hne0, hne1, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    have hj := hge2 j; have hk := hge2 k; have hl := hge2 l; tauto
  split_ifs with h1 h2 h3
  · congr 1
    rw [← multInt_map_perm_local σ H ({c₁, σ.symm k} : Finset (Fin 5)),
        ← multInt_map_perm_local σ K ({c₀, σ.symm j} : Finset (Fin 5))]
    simp only [Equiv.apply_symm_apply]
    have hP1 : ({c₁, σ.symm k} : Finset (Fin 5)).map σ.toEmbedding = {1, k} := by ext y; simp [hσ1]
    have hP2 : ({c₀, σ.symm j} : Finset (Fin 5)).map σ.toEmbedding = {0, j} := by ext y; simp [hσ0]
    rw [hP1, hP2, ← multMaskL_setMaskL, ← multMaskL_setMaskL]
    have hm1 : setMaskL ({1, k} : Finset (Fin 5)) = bitOfL 1 + bitOfL k := by
      have hk1 : (1 : Fin 5) ≠ k := by omega
      simp [setMaskL, Finset.sum_pair hk1, bitOfL]
    have hm2 : setMaskL ({0, j} : Finset (Fin 5)) = bitOfL 0 + bitOfL j := by
      have hj0 : (0 : Fin 5) ≠ j := by omega
      simp [setMaskL, Finset.sum_pair hj0, bitOfL]
    rw [hm1, hm2]
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h3) h1
  · rfl

private def p53Pairs2L : Finset (Finset (Fin 5)) :=
  Finset.univ.filter (fun P : Finset (Fin 5) => P.card = 2)

private def p53OrdPairsL : Finset (Finset (Fin 5) × Finset (Fin 5)) :=
  (p53Pairs2L ×ˢ p53Pairs2L).filter (fun AB => Disjoint AB.1 AB.2)

private def p53PairOfL (c₀ j l : Fin 5) : Finset (Fin 5) × Finset (Fin 5) :=
  ({c₀, j}, Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l))

private def p53TriplesL (c₀ c₁ : Fin 5) : Finset (Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter fun t =>
    t.1 ≠ c₀ ∧ t.1 ≠ c₁ ∧ t.2.1 ≠ c₀ ∧ t.2.1 ≠ c₁ ∧
    t.2.2 ≠ c₀ ∧ t.2.2 ≠ c₁ ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

private lemma p53_pairOfL_mem (c₀ j l : Fin 5) (hj : j ≠ c₀) (hl : l ≠ c₀) (hjl : j ≠ l) :
    p53PairOfL c₀ j l ∈ p53OrdPairsL ∧ c₀ ∈ (p53PairOfL c₀ j l).1 := by
  have hcard1 : ({c₀, j} : Finset (Fin 5)).card = 2 := Finset.card_pair hj.symm
  have hcard2 : (Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l)).card = 2 := by
    have heq : Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l) =
        Finset.univ \ ({c₀, j, l} : Finset (Fin 5)) := by ext x; simp [not_or]
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h3 : ({c₀, j, l} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hj.symm, hl.symm]), Finset.card_pair hjl]
    omega
  have hdisj : Disjoint ({c₀, j} : Finset (Fin 5))
      (Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l)) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have hm := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_insert.mp h1 with rfl | h1'
      · exact hm.1 rfl
      · exact hm.2.1 (Finset.mem_singleton.mp h1')
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard1⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard2⟩⟩, hdisj⟩, by simp [p53PairOfL]⟩

private lemma p53_pairOfL_inj (c₀ j₁ l₁ j₂ l₂ : Fin 5)
    (hj₁ : j₁ ≠ c₀) (hl₁ : l₁ ≠ c₀) (hjl₁ : j₁ ≠ l₁)
    (_hj₂ : j₂ ≠ c₀) (_hl₂ : l₂ ≠ c₀) (_hjl₂ : j₂ ≠ l₂)
    (heq : p53PairOfL c₀ j₁ l₁ = p53PairOfL c₀ j₂ l₂) : j₁ = j₂ ∧ l₁ = l₂ := by
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  dsimp only [p53PairOfL] at h1 h2
  have hj_eq : j₁ = j₂ := by
    have hmem : j₁ ∈ ({c₀, j₂} : Finset (Fin 5)) := h1 ▸ by simp
    rcases Finset.mem_insert.mp hmem with h | h
    · exact absurd h hj₁
    · exact Finset.mem_singleton.mp h
  subst hj_eq
  have hl_eq : l₁ = l₂ := by
    by_contra hne
    have hmem : l₁ ∈ Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j₁ ∧ x ≠ l₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₁, hjl₁.symm, hne⟩
    rw [← h2] at hmem; exact (Finset.mem_filter.mp hmem).2.2.2 rfl
  exact ⟨rfl, hl_eq⟩

private lemma p53_pairOfL_surj (c₀ : Fin 5) (AB : Finset (Fin 5) × Finset (Fin 5))
    (hAB : AB ∈ p53OrdPairsL) (hc₀ : c₀ ∈ AB.1) :
    ∃ j l : Fin 5, j ≠ c₀ ∧ l ≠ c₀ ∧ j ≠ l ∧ p53PairOfL c₀ j l = AB := by
  have hABm := Finset.mem_filter.mp hAB; have hABp := Finset.mem_product.mp hABm.1
  have hcard1 : AB.1.card = 2 := (Finset.mem_filter.mp hABp.1).2
  have hcard2 : AB.2.card = 2 := (Finset.mem_filter.mp hABp.2).2
  have herase : (AB.1.erase c₀).card = 1 := by rw [Finset.card_erase_of_mem hc₀, hcard1]
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp herase
  have hj_mem : j ∈ AB.1.erase c₀ := hj_eq ▸ Finset.mem_singleton_self j
  have hj_ne : j ≠ c₀ := Finset.ne_of_mem_erase hj_mem
  have hA_eq : ({c₀, j} : Finset (Fin 5)) = AB.1 := by
    have h1 : insert c₀ (AB.1.erase c₀) = AB.1 := Finset.insert_erase hc₀; rwa [hj_eq] at h1
  have hrem_card : (Finset.univ \ (AB.1 ∪ AB.2)).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hABm.2, hcard1, hcard2]
  obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hl_mem : l ∈ Finset.univ \ (AB.1 ∪ AB.2) := hl_eq ▸ Finset.mem_singleton_self l
  have hl_not : l ∉ AB.1 ∪ AB.2 := (Finset.mem_sdiff.mp hl_mem).2
  have hl_ne_c0 : l ≠ c₀ := fun h => hl_not (Finset.mem_union_left _ (h ▸ hc₀))
  have hl_ne_j : j ≠ l := fun h => hl_not (Finset.mem_union_left _ (h ▸ Finset.mem_of_mem_erase hj_mem))
  have hB_eq : Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l) = AB.2 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx0, hxj, hxl⟩
      have hxA : x ∉ AB.1 := by rw [← hA_eq]; simp [hx0, hxj]
      have hx_in : x ∈ AB.1 ∪ AB.2 := by
        by_contra hnot
        have : x ∈ Finset.univ \ (AB.1 ∪ AB.2) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩
        rw [hl_eq, Finset.mem_singleton] at this; exact hxl this
      exact (Finset.mem_union.mp hx_in).resolve_left hxA
    · intro hxB
      have hxA : x ∉ AB.1 := Finset.disjoint_right.mp hABm.2 hxB
      exact ⟨fun h => hxA (h ▸ hc₀), fun h => hxA (h ▸ Finset.mem_of_mem_erase hj_mem),
        fun h => hl_not (Finset.mem_union_right _ (h ▸ hxB))⟩
  exact ⟨j, l, hj_ne, hl_ne_c0, hl_ne_j, Prod.ext hA_eq hB_eq⟩

private lemma p53_triplesL_bij (c₀ c₁ : Fin 5) (hc01 : c₀ ≠ c₁)
    (g : Finset (Fin 5) × Finset (Fin 5) → ℝ) :
    (∑ AB ∈ p53OrdPairsL.filter (fun AB => c₀ ∈ AB.1 ∧ c₁ ∈ AB.2), g AB) =
      ∑ t ∈ p53TriplesL c₀ c₁, g ({c₀, t.1}, {c₁, t.2.1}) := by
  symm
  refine Finset.sum_bij (fun t _ => ({c₀, t.1}, {c₁, t.2.1})) ?_ ?_ ?_ ?_
  · intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2, h3, h4, _, _, h7, _, _⟩
    have hdisj : Disjoint ({c₀, t.1} : Finset (Fin 5)) ({c₁, t.2.1} : Finset (Fin 5)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hc01 h
        · exact h3 h.symm
        · exact h2 h
        · exact h7 h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair h1.symm⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair h4.symm⟩⟩, hdisj⟩, by simp⟩
  · intro t1 ht1 t2 ht2 heq
    rcases (Finset.mem_filter.mp ht1).2 with ⟨h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
    rcases (Finset.mem_filter.mp ht2).2 with ⟨_, _, _, _, h25, h26, _, h28, h29⟩
    have hf1 := congrArg Prod.fst heq; have hf2 := congrArg Prod.snd heq; dsimp only at hf1 hf2
    have hj : t1.1 = t2.1 := by
      have hm : t1.1 ∈ ({c₀, t2.1} : Finset (Fin 5)) := hf1 ▸ by simp
      rcases Finset.mem_insert.mp hm with h | h
      · exact absurd h h11
      · exact Finset.mem_singleton.mp h
    have hk : t1.2.1 = t2.2.1 := by
      have hm : t1.2.1 ∈ ({c₁, t2.2.1} : Finset (Fin 5)) := hf2 ▸ by simp
      rcases Finset.mem_insert.mp hm with h | h
      · exact absurd h h14
      · exact Finset.mem_singleton.mp h
    have hl : t1.2.2 = t2.2.2 := by
      have hcard : ({c₀, c₁, t1.1, t1.2.1} : Finset (Fin 5)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hc01, h11.symm, h13.symm]),
            Finset.card_insert_of_notMem (by simp [h12.symm, h14.symm]), Finset.card_pair h17]
      have hrem : (Finset.univ \ ({c₀, c₁, t1.1, t1.2.1} : Finset (Fin 5))).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrem
      have h1z : t1.2.2 = z := by
        have hm : t1.2.2 ∈ Finset.univ \ ({c₀, c₁, t1.1, t1.2.1} : Finset (Fin 5)) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h15, h16, h18.symm, h19.symm]⟩
        rw [hz, Finset.mem_singleton] at hm; exact hm
      have h2z : t2.2.2 = z := by
        have hm : t2.2.2 ∈ Finset.univ \ ({c₀, c₁, t1.1, t1.2.1} : Finset (Fin 5)) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hj, hk, h25, h26, h28.symm, h29.symm]⟩
        rw [hz, Finset.mem_singleton] at hm; exact hm
      exact h1z.trans h2z.symm
    exact Prod.ext hj (Prod.ext hk hl)
  · intro AB hAB
    have hABm := Finset.mem_filter.mp hAB
    obtain ⟨j, l, hj0, hl0, hjl, hEq⟩ := p53_pairOfL_surj c₀ AB hABm.1 hABm.2.1
    have hABf := Finset.mem_filter.mp hABm.1; have hABp := Finset.mem_product.mp hABf.1
    have hcard2 : AB.2.card = 2 := (Finset.mem_filter.mp hABp.2).2
    have her2 : (AB.2.erase c₁).card = 1 := by rw [Finset.card_erase_of_mem hABm.2.2, hcard2]
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp her2
    have hk_mem : k ∈ AB.2.erase c₁ := hk_eq ▸ Finset.mem_singleton_self k
    have hk1 : k ≠ c₁ := Finset.ne_of_mem_erase hk_mem
    have hB_eq : ({c₁, k} : Finset (Fin 5)) = AB.2 := by
      have h1 := Finset.insert_erase hABm.2.2; rwa [hk_eq] at h1
    have hA_eq : ({c₀, j} : Finset (Fin 5)) = AB.1 := congrArg Prod.fst hEq
    have hB_filt : Finset.univ.filter (fun x : Fin 5 => x ≠ c₀ ∧ x ≠ j ∧ x ≠ l) = AB.2 :=
      congrArg Prod.snd hEq
    have hc1_filt := (Finset.mem_filter.mp (hB_filt.symm ▸ hABm.2.2)).2
    have hk_filt := (Finset.mem_filter.mp (hB_filt.symm ▸ Finset.mem_of_mem_erase hk_mem)).2
    exact ⟨(j, k, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hj0, hc1_filt.2.1.symm, hk_filt.1, hk1, hl0, hc1_filt.2.2.symm,
      hk_filt.2.1.symm, hjl, hk_filt.2.2⟩, Prod.ext hA_eq hB_eq⟩
  · intro _ _; rfl

private lemma p53_triplesL_pairOf1 (c₀ c₁ : Fin 5) (hc01 : c₀ ≠ c₁)
    (t : Fin 5 × Fin 5 × Fin 5) (ht : t ∈ p53TriplesL c₀ c₁) :
    p53PairOfL c₀ t.1 t.2.2 = ({c₀, t.1}, {c₁, t.2.1}) := by
  rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  dsimp only [p53PairOfL]; refine Prod.ext rfl ?_
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx0, hxj, hxl⟩
    have hcard : ({c₀, c₁, t.1, t.2.1, t.2.2} : Finset (Fin 5)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hc01, h1.symm, h3.symm, h5.symm]),
          Finset.card_insert_of_notMem (by simp [h2.symm, h4.symm, h6.symm]),
          Finset.card_insert_of_notMem (by simp [h7, h8]), Finset.card_pair h9]
    have hall : ({c₀, c₁, t.1, t.2.1, t.2.2} : Finset (Fin 5)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hcard])
    have hx : x ∈ ({c₀, c₁, t.1, t.2.1, t.2.2} : Finset (Fin 5)) := hall ▸ Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
  · rintro (rfl | rfl)
    · exact ⟨hc01.symm, h2.symm, h6.symm⟩
    · exact ⟨h3, h7.symm, h9⟩

private lemma p53_triplesL_pairOf2 (c₀ c₁ : Fin 5) (hc01 : c₀ ≠ c₁)
    (t : Fin 5 × Fin 5 × Fin 5) (ht : t ∈ p53TriplesL c₀ c₁) :
    p53PairOfL c₁ t.2.1 t.2.2 = ({c₁, t.2.1}, {c₀, t.1}) := by
  rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have ht' : (t.2.1, t.1, t.2.2) ∈ p53TriplesL c₁ c₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, h3, h2, h1, h6, h5, h7.symm, h9, h8⟩
  exact p53_triplesL_pairOf1 c₁ c₀ hc01.symm (t.2.1, t.1, t.2.2) ht'

/-- **Theorem A.2(2) (`mad_lt_36_7_vecChiF_le`):**
Continuous parameterization of `PartialFourTrees.mad_le_five_42_17` to ANY crossing-edge
maximum average degree `d < 36 / 7`: if `D` is a finite nonempty oriented digraph having a
5-coloring `c : V → Fin 5` whose every 2-color union is acyclic and whose crossing-edge graph
satisfies `∀ S, 2 |E_cross(S)| ≤ d * |S|`, then
`HasRandomDAG D ((120 - 7 * d) / 210)`, **`D.HasFracAcyclicCover (210 / (120 - 7 * d))`**,
and **`210 / (120 - 7 * d) < 5 / 2`**! -/
theorem mad_lt_36_7_vecChiF_le [Fintype V] [Nonempty V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    (c : V → Fin 5)
    (hacyc : ∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter (fun v : V => c v = i ∨ c v = j)))
    {d : ℝ} (hd : d < 36 / 7)
    (hmad : ∀ S : Finset V,
      (∑ u ∈ S, ∑ v ∈ S, if (D.adj u v ∨ D.adj v u) ∧ c u ≠ c v then (1 : ℝ) else 0) ≤
        d * (S.card : ℝ)) :
    HasRandomDAG D ((120 - 7 * d) / 210) ∧
    D.HasFracAcyclicCover (210 / (120 - 7 * d)) ∧
    (210 / (120 - 7 * d) < 5 / 2) := by
  have hden_pos : 0 < 120 - 7 * d := by linarith
  have hp_pos : 0 < (120 - 7 * d) / 210 := by linarith
  have hlt_52 : 210 / (120 - 7 * d) < 5 / 2 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hrand : HasRandomDAG D ((120 - 7 * d) / 210) := by
    rw [hasRandomDAG_iff_weighted_stability D hp_pos]
    intro w hw hsum
    let Acyc : Finset (Finset V) := Finset.univ.filter D.IsAcyclic
    have hAcyc_ne : Acyc.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, D.isAcyclic_empty⟩⟩
    let a : ℝ := Acyc.sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
    obtain ⟨Aopt, hAopt_mem, hAopt_eq⟩ :=
      Finset.exists_mem_eq_sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
    have hAopt_acyc : D.IsAcyclic Aopt := (Finset.mem_filter.mp hAopt_mem).2
    have hle_a : ∀ X : Finset V, D.IsAcyclic X → ∑ v ∈ X, w v ≤ a := fun X hX =>
      Finset.le_sup' (fun S => ∑ v ∈ S, w v) (Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩)
    suffices ha_ge : (120 - 7 * d) / 210 ≤ a by exact ⟨Aopt, hAopt_acyc, by linarith⟩
    set ε : ℝ := a - 2 / 5
    let pairs2 := p53Pairs2L
    have hpairs2_card : pairs2.card = 10 := by decide
    let Vof (P : Finset (Fin 5)) : Finset V := Finset.univ.filter (fun v : V => c v ∈ P)
    have hVof_acyc : ∀ P ∈ pairs2, D.IsAcyclic (Vof P) := by
      intro P hP
      obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hP).2
      have hEq : Vof ({i, j} : Finset (Fin 5)) = Finset.univ.filter (fun v : V => c v = i ∨ c v = j) := by
        ext v; simp [Vof]
      rw [hEq]; exact hacyc i j
    let δ (P : Finset (Fin 5)) : ℝ := a - ∑ v ∈ Vof P, w v
    have hsum_Vof : ∑ P ∈ pairs2, ∑ v ∈ Vof P, w v = 4 := by
      have h1 : ∑ P ∈ pairs2, ∑ v ∈ Vof P, w v =
          ∑ v : V, ∑ P ∈ pairs2, (if c v ∈ P then w v else 0) := by
        simp_rw [Vof, Finset.sum_filter]; exact Finset.sum_comm
      rw [h1]
      have hcnt : ∀ c₀ : Fin 5, (pairs2.filter (fun P : Finset (Fin 5) => c₀ ∈ P)).card = 4 := by decide
      have h2 : ∀ v : V, ∑ P ∈ pairs2, (if c v ∈ P then w v else 0) = 4 * w v := fun v => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt (c v)]; norm_num
      simp_rw [h2, ← Finset.mul_sum, hsum]; ring
    have hsum_δ : ∑ P ∈ pairs2, δ P = 10 * ε := by
      simp_rw [δ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hpairs2_card, hsum_Vof]
      dsimp only [ε]; ring
    let ordPairs := p53OrdPairsL
    have hex_match : ∀ AB : Finset (Fin 5) × Finset (Fin 5), AB ∈ ordPairs →
        ∃ f : V → V → ℝ,
          (∀ u v, 0 ≤ f u v) ∧
          (∀ u v, ¬ (u ∈ Vof AB.1 ∧ v ∈ Vof AB.2 ∧ D.adj u v) → f u v = 0) ∧
          (∀ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f u v ≤ w u) ∧
          (∀ v ∈ Vof AB.2, ∑ u ∈ Vof AB.1, f u v ≤ w v) ∧
          (∑ u ∈ Vof AB.1, w u) + (∑ v ∈ Vof AB.2, w v) - a ≤
            ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f u v := by
      intro AB hAB
      have hABm := Finset.mem_filter.mp hAB; have hABp := Finset.mem_product.mp hABm.1
      have hdisj_V : Disjoint (Vof AB.1) (Vof AB.2) :=
        Finset.disjoint_left.mpr fun v h1 h2 =>
          Finset.disjoint_left.mp hABm.2 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      refine weighted_bipartite_matching_duality_local hdisj_V D.adj w hw ?_
      intro C hC hhit
      let R : Finset V := (Vof AB.1 ∪ Vof AB.2) \ C
      have hR_acyc : D.IsAcyclic R := by
        refine isAcyclic_of_rank_monotone (fun v => if v ∈ Vof AB.2 then 0 else 1) ?_ ?_
        · intro u hu v hv huv
          have huR := Finset.mem_sdiff.mp hu; have hvR := Finset.mem_sdiff.mp hv
          by_cases hu2 : u ∈ Vof AB.2
          · simp only [hu2, ↓reduceIte]; omega
          have hu1 : u ∈ Vof AB.1 := (Finset.mem_union.mp huR.1).resolve_right hu2
          by_cases hv2 : v ∈ Vof AB.2
          · exfalso; rcases hhit u hu1 v hv2 huv with huC | hvC
            · exact huR.2 huC
            · exact hvR.2 hvC
          simp [hu2, hv2]
        · intro r
          have hsub : R.filter (fun v => (if v ∈ Vof AB.2 then 0 else 1) = r) ⊆
              if r = 0 then Vof AB.2 else Vof AB.1 := by
            intro v hv; obtain ⟨hvR, hvr⟩ := Finset.mem_filter.mp hv
            by_cases hv2 : v ∈ Vof AB.2
            · simp only [hv2, ↓reduceIte] at hvr; subst hvr; simp [hv2]
            · simp only [hv2, ↓reduceIte] at hvr; subst hvr
              simp only [one_ne_zero, ↓reduceIte]
              exact (Finset.mem_union.mp (Finset.mem_sdiff.mp hvR).1).resolve_right hv2
          refine (?_ : D.IsAcyclic _).mono hsub
          split_ifs
          · exact hVof_acyc AB.2 hABp.2
          · exact hVof_acyc AB.1 hABp.1
      have hRa : ∑ v ∈ R, w v ≤ a := hle_a R hR_acyc
      have htot := Finset.sum_sdiff hC (f := w)
      rw [Finset.sum_union hdisj_V] at htot; dsimp only [R] at hRa; linarith
    choose f_raw hf_nn hf_supp hf_out hf_in hf_val using hex_match
    let f (AB : Finset (Fin 5) × Finset (Fin 5)) (u v : V) : ℝ :=
      if h : AB ∈ ordPairs then f_raw AB h u v else 0
    have hf_nn' : ∀ AB u v, 0 ≤ f AB u v := fun AB u v => by
      dsimp only [f]; split_ifs with h; exact hf_nn AB h u v; exact le_rfl
    have hf_le_min : ∀ AB u v, f AB u v ≤ min (w u) (w v) := fun AB u v => by
      dsimp only [f]; split_ifs with h
      · by_cases huv : u ∈ Vof AB.1 ∧ v ∈ Vof AB.2 ∧ D.adj u v
        · refine le_min ?_ ?_
          · exact (Finset.single_le_sum (fun v' _ => hf_nn AB h u v') huv.2.1).trans (hf_out AB h u huv.1)
          · exact (Finset.single_le_sum (fun u' _ => hf_nn AB h u' v) huv.1).trans (hf_in AB h v huv.2.1)
        · rw [hf_supp AB h u v huv]; exact le_min (hw u) (hw v)
      · exact le_min (hw u) (hw v)
    obtain ⟨e, he_mono⟩ := exists_monotone_equiv_local w
    have hlt_le : ∀ u v : V, (e.symm u).val < (e.symm v).val → w u ≤ w v := fun u v hlt => by
      simpa using he_mono (e.symm u) (e.symm v) (le_of_lt hlt)
    let Htail (u : V) : Finset (Fin 5) :=
      (Finset.univ.filter (fun v : V => (e.symm u).val < (e.symm v).val ∧ D.adj u v ∧ c u ≠ c v)).image c
    let Hhead (u : V) : Finset (Fin 5) :=
      (Finset.univ.filter (fun v : V => (e.symm u).val < (e.symm v).val ∧ D.adj v u ∧ c u ≠ c v)).image c
    have hcu_not_Htail : ∀ u : V, c u ∉ Htail u := fun u h => by
      rcases Finset.mem_image.mp h with ⟨v, hv, hcv⟩
      exact (Finset.mem_filter.mp hv).2.2.2 hcv.symm
    have hcu_not_Hhead : ∀ u : V, c u ∉ Hhead u := fun u h => by
      rcases Finset.mem_image.mp h with ⟨v, hv, hcv⟩
      exact (Finset.mem_filter.mp hv).2.2.2 hcv.symm
    let pairOf := p53PairOfL
    let coeffTail (u : V) (AB : Finset (Fin 5) × Finset (Fin 5)) : ℝ :=
      ∑ j : Fin 5, ∑ l : Fin 5,
        if j ≠ c u ∧ l ≠ c u ∧ j ≠ l ∧ pairOf (c u) j l = AB then
          (multInt (Htail u) AB.2 j l : ℝ)
        else 0
    let coeffHead (v : V) (AB : Finset (Fin 5) × Finset (Fin 5)) : ℝ :=
      ∑ k : Fin 5, ∑ l : Fin 5,
        if k ≠ c v ∧ l ≠ c v ∧ k ≠ l ∧ pairOf (c v) k l = (AB.2, AB.1) then
          (multInt (Hhead v) AB.1 k l : ℝ)
        else 0
    have hcoeffTail_eq : ∀ u : V, ∀ j l : Fin 5, j ≠ c u → l ≠ c u → j ≠ l →
        coeffTail u (pairOf (c u) j l) = (multInt (Htail u) (pairOf (c u) j l).2 j l : ℝ) := by
      intro u j l hj hl hjl; dsimp only [coeffTail]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single l]
        · simp [hj, hl, hjl]
        · intro l' _ hl'; split_ifs with hc
          · exact absurd (p53_pairOfL_inj (c u) j l' j l hc.1 hc.2.1 hc.2.2.1 hj hl hjl hc.2.2.2).2 hl'
          · rfl
        · intro h; exact absurd (Finset.mem_univ l) h
      · intro j' _ hj'; refine Finset.sum_eq_zero fun l' _ => ?_
        split_ifs with hc
        · exact absurd (p53_pairOfL_inj (c u) j' l' j l hc.1 hc.2.1 hc.2.2.1 hj hl hjl hc.2.2.2).1 hj'
        · rfl
      · intro h; exact absurd (Finset.mem_univ j) h
    have hcoeffHead_eq : ∀ v : V, ∀ k l : Fin 5, k ≠ c v → l ≠ c v → k ≠ l →
        coeffHead v ((pairOf (c v) k l).2, (pairOf (c v) k l).1) =
          (multInt (Hhead v) (pairOf (c v) k l).2 k l : ℝ) := by
      intro v k l hk hl hkl; dsimp only [coeffHead]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single l]
        · simp [hk, hl, hkl]
        · intro l' _ hl'; split_ifs with hc
          · exact absurd (p53_pairOfL_inj (c v) k l' k l hc.1 hc.2.1 hc.2.2.1 hk hl hkl hc.2.2.2).2 hl'
          · rfl
        · intro h; exact absurd (Finset.mem_univ l) h
      · intro k' _ hk'; refine Finset.sum_eq_zero fun l' _ => ?_
        split_ifs with hc
        · exact absurd (p53_pairOfL_inj (c v) k' l' k l hc.1 hc.2.1 hc.2.2.1 hk hl hkl hc.2.2.2).1 hk'
        · rfl
      · intro h; exact absurd (Finset.mem_univ k) h
    have hcoeffTail_le21 : ∀ u : V, ∀ AB ∈ ordPairs, u ∈ Vof AB.1 → coeffTail u AB ≤ 21 := by
      intro u AB hAB hu
      obtain ⟨j, l, hj, hl, hjl, rfl⟩ := p53_pairOfL_surj (c u) AB hAB (Finset.mem_filter.mp hu).2
      rw [hcoeffTail_eq u j l hj hl hjl]; exact_mod_cast multInt_le_21_local _ _ _ _
    have hcoeffHead_le21 : ∀ v : V, ∀ AB ∈ ordPairs, v ∈ Vof AB.2 → coeffHead v AB ≤ 21 := by
      intro v AB hAB hv
      have hm := Finset.mem_filter.mp hAB; have hp := Finset.mem_product.mp hm.1
      have hswap : (AB.2, AB.1) ∈ ordPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.2, hp.1⟩, hm.2.symm⟩
      obtain ⟨k, l, hk, hl, hkl, hEq⟩ := p53_pairOfL_surj (c v) (AB.2, AB.1) hswap (Finset.mem_filter.mp hv).2
      have hAB_eq : AB = ((pairOf (c v) k l).2, (pairOf (c v) k l).1) := by
        rcases AB with ⟨A, B⟩
        exact Prod.ext (congrArg Prod.snd hEq).symm (congrArg Prod.fst hEq).symm
      rw [hAB_eq, hcoeffHead_eq v k l hk hl hkl]; exact_mod_cast multInt_le_21_local _ _ _ _
    let S : ℝ :=
      (∑ AB ∈ ordPairs, ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2,
        (coeffTail u AB + coeffHead v AB) * f AB u v) +
      ∑ u : V, (((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) +
        ((Hhead u).card : ℝ) * (bonusInt (Hhead u).card : ℝ)) * w u
    have hS_lower : 216 - 1260 * ε ≤ S := by
      have hsplit : (∑ AB ∈ ordPairs, ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2,
          (coeffTail u AB + coeffHead v AB) * f AB u v) =
          (∑ u : V, ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
            coeffTail u AB * ∑ v ∈ Vof AB.2, f AB u v) +
          (∑ v : V, ∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
            coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v) := by
        simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
        · calc ∑ AB ∈ ordPairs, ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, coeffTail u AB * f AB u v
              = ∑ AB ∈ ordPairs, ∑ u : V, if c u ∈ AB.1 then coeffTail u AB * ∑ v ∈ Vof AB.2, f AB u v else 0 :=
                Finset.sum_congr rfl fun AB _ => by
                  dsimp only [Vof]; rw [Finset.sum_filter]
                  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [Finset.mul_sum]
            _ = ∑ u : V, ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
                  coeffTail u AB * ∑ v ∈ Vof AB.2, f AB u v := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun u _ => (Finset.sum_filter _ _).symm
        · calc ∑ AB ∈ ordPairs, ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, coeffHead v AB * f AB u v
              = ∑ AB ∈ ordPairs, ∑ v ∈ Vof AB.2, coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v :=
                Finset.sum_congr rfl fun AB _ => by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
            _ = ∑ AB ∈ ordPairs, ∑ v : V, if c v ∈ AB.2 then coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v else 0 :=
                Finset.sum_congr rfl fun AB _ => by dsimp only [Vof]; rw [Finset.sum_filter]
            _ = ∑ v : V, ∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
                  coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
      have htail_u : ∀ u : V,
          108 * w u - 21 * (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
            (w u - ∑ v ∈ Vof AB.2, f AB u v)) ≤
          (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
            coeffTail u AB * ∑ v ∈ Vof AB.2, f AB u v) +
          ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) * w u := by
        intro u
        have hstep1 : ∀ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
            coeffTail u AB * w u - 21 * (w u - ∑ v ∈ Vof AB.2, f AB u v) ≤
            coeffTail u AB * ∑ v ∈ Vof AB.2, f AB u v := fun AB hAB => by
          have hABm := Finset.mem_filter.mp hAB
          have hle21 := hcoeffTail_le21 u AB hABm.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hABm.2⟩)
          have hout : ∑ v ∈ Vof AB.2, f AB u v ≤ w u := by
            simp only [f, hABm.1, ↓reduceDIte]
            exact hf_out AB hABm.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hABm.2⟩)
          nlinarith
        have hsum_step := Finset.sum_le_sum hstep1
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum_step
        have hrole : (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1), coeffTail u AB) +
            ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) = 108 := by
          have hbij : ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1), coeffTail u AB =
              ∑ j : Fin 5, ∑ l : Fin 5,
                if j ≠ c u ∧ l ≠ c u ∧ j ≠ l then
                  (multInt (Htail u) (Finset.univ.filter (fun x : Fin 5 => x ≠ c u ∧ x ≠ j ∧ x ≠ l)) j l : ℝ)
                else 0 := by
            symm; rw [← Finset.sum_product', ← Finset.sum_filter]
            refine Finset.sum_bij (fun p _ => pairOf (c u) p.1 p.2) ?_ ?_ ?_ ?_
            · intro p hp
              have hpm := (Finset.mem_filter.mp hp).2
              have hpm' := p53_pairOfL_mem (c u) p.1 p.2 hpm.1 hpm.2.1 hpm.2.2
              exact Finset.mem_filter.mpr ⟨hpm'.1, hpm'.2⟩
            · intro p1 hp1 p2 hp2 heq
              have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
              have hinj := p53_pairOfL_inj (c u) p1.1 p1.2 p2.1 p2.2 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 heq
              exact Prod.ext hinj.1 hinj.2
            · intro AB hAB
              have hABm := Finset.mem_filter.mp hAB
              obtain ⟨j, l, hj, hl, hjl, heq⟩ := p53_pairOfL_surj (c u) AB hABm.1 hABm.2
              exact ⟨(j, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hl, hjl⟩, heq⟩
            · intro p hp
              have hpm := (Finset.mem_filter.mp hp).2
              rw [hcoeffTail_eq u p.1 p.2 hpm.1 hpm.2.1 hpm.2.2]; rfl
          rw [hbij]
          have hidR : (((∑ j : Fin 5, ∑ l : Fin 5,
              if j ≠ c u ∧ l ≠ c u ∧ j ≠ l then
                multInt (Htail u) (Finset.univ.filter (fun x : Fin 5 => x ≠ c u ∧ x ≠ j ∧ x ≠ l)) j l
              else 0) + ((Htail u).card : ℤ) * bonusInt (Htail u).card : ℤ) : ℝ) = (108 : ℝ) := by
            exact_mod_cast p53_role_sum_local (c u) (Htail u) (hcu_not_Htail u)
          simpa using hidR
        have hmul : ((∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1), coeffTail u AB) +
            ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ)) * w u = 108 * w u := by rw [hrole]
        linarith
      have hhead_v : ∀ v : V,
          108 * w v - 21 * (∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
            (w v - ∑ u ∈ Vof AB.1, f AB u v)) ≤
          (∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
            coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v) +
          ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ) * w v := by
        intro v
        have hstep1 : ∀ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
            coeffHead v AB * w v - 21 * (w v - ∑ u ∈ Vof AB.1, f AB u v) ≤
            coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v := fun AB hAB => by
          have hABm := Finset.mem_filter.mp hAB
          have hle21 := hcoeffHead_le21 v AB hABm.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hABm.2⟩)
          have hin : ∑ u ∈ Vof AB.1, f AB u v ≤ w v := by
            simp only [f, hABm.1, ↓reduceDIte]
            exact hf_in AB hABm.1 v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hABm.2⟩)
          nlinarith
        have hsum_step := Finset.sum_le_sum hstep1
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum_step
        have hrole : (∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2), coeffHead v AB) +
            ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ) = 108 := by
          have hbij : ∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2), coeffHead v AB =
              ∑ k : Fin 5, ∑ l : Fin 5,
                if k ≠ c v ∧ l ≠ c v ∧ k ≠ l then
                  (multInt (Hhead v) (Finset.univ.filter (fun x : Fin 5 => x ≠ c v ∧ x ≠ k ∧ x ≠ l)) k l : ℝ)
                else 0 := by
            symm; rw [← Finset.sum_product', ← Finset.sum_filter]
            refine Finset.sum_bij (fun p _ => ((pairOf (c v) p.1 p.2).2, (pairOf (c v) p.1 p.2).1)) ?_ ?_ ?_ ?_
            · intro p hp
              have hpm := (Finset.mem_filter.mp hp).2
              have hpm' := p53_pairOfL_mem (c v) p.1 p.2 hpm.1 hpm.2.1 hpm.2.2
              have hABm := Finset.mem_filter.mp hpm'.1; have hABp := Finset.mem_product.mp hABm.1
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hABp.2, hABp.1⟩, hABm.2.symm⟩, hpm'.2⟩
            · intro p1 hp1 p2 hp2 heq
              have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
              have heq' : pairOf (c v) p1.1 p1.2 = pairOf (c v) p2.1 p2.2 :=
                Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
              have hinj := p53_pairOfL_inj (c v) p1.1 p1.2 p2.1 p2.2 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 heq'
              exact Prod.ext hinj.1 hinj.2
            · intro AB hAB
              have hABm := Finset.mem_filter.mp hAB; have hABf := Finset.mem_filter.mp hABm.1
              have hABp := Finset.mem_product.mp hABf.1
              have hswap : (AB.2, AB.1) ∈ ordPairs :=
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hABp.2, hABp.1⟩, hABf.2.symm⟩
              obtain ⟨k, l, hk, hl, hkl, heq⟩ := p53_pairOfL_surj (c v) (AB.2, AB.1) hswap hABm.2
              refine ⟨(k, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hl, hkl⟩, ?_⟩
              rcases AB with ⟨A, B⟩; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
            · intro p hp
              have hpm := (Finset.mem_filter.mp hp).2
              rw [hcoeffHead_eq v p.1 p.2 hpm.1 hpm.2.1 hpm.2.2]; rfl
          rw [hbij]
          have hidR : (((∑ k : Fin 5, ∑ l : Fin 5,
              if k ≠ c v ∧ l ≠ c v ∧ k ≠ l then
                multInt (Hhead v) (Finset.univ.filter (fun x : Fin 5 => x ≠ c v ∧ x ≠ k ∧ x ≠ l)) k l
              else 0) + ((Hhead v).card : ℤ) * bonusInt (Hhead v).card : ℤ) : ℝ) = (108 : ℝ) := by
            exact_mod_cast p53_role_sum_local (c v) (Hhead v) (hcu_not_Hhead v)
          simpa using hidR
        have hmul : ((∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2), coeffHead v AB) +
            ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ)) * w v = 108 * w v := by rw [hrole]
        linarith
      have hslack_tail : ∑ u : V, ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
          (w u - ∑ v ∈ Vof AB.2, f AB u v) ≤ 30 * ε := by
        have hrew : ∑ u : V, ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
            (w u - ∑ v ∈ Vof AB.2, f AB u v) =
            ∑ AB ∈ ordPairs, ((∑ u ∈ Vof AB.1, w u) - ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f AB u v) := by
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun AB _ => by rw [← Finset.sum_filter, Finset.sum_sub_distrib]
        rw [hrew]
        calc ∑ AB ∈ ordPairs, ((∑ u ∈ Vof AB.1, w u) - ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f AB u v)
            ≤ ∑ AB ∈ ordPairs, δ AB.2 := Finset.sum_le_sum fun AB hAB => by
              have hv : (∑ u ∈ Vof AB.1, w u) + (∑ v ∈ Vof AB.2, w v) - a ≤
                  ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f AB u v := by
                simp only [f, hAB, ↓reduceDIte]; exact hf_val AB hAB
              dsimp only [δ]; linarith
          _ = 3 * ∑ B ∈ pairs2, δ B := by
              have hcntB : ∀ B ∈ pairs2, (pairs2.filter (fun A => Disjoint A B)).card = 3 := by decide
              calc ∑ AB ∈ ordPairs, δ AB.2
                  = ∑ A ∈ pairs2, ∑ B ∈ pairs2, if Disjoint A B then δ B else 0 := by
                    dsimp only [ordPairs, p53OrdPairsL, pairs2]; rw [Finset.sum_filter, Finset.sum_product]
                _ = ∑ B ∈ pairs2, ∑ A ∈ pairs2.filter (fun A => Disjoint A B), δ B := by
                    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun B _ => (Finset.sum_filter _ _).symm
                _ = ∑ B ∈ pairs2, 3 * δ B := Finset.sum_congr rfl fun B hB => by
                    rw [Finset.sum_const, nsmul_eq_mul, hcntB B hB]; norm_num
                _ = 3 * ∑ B ∈ pairs2, δ B := by rw [← Finset.mul_sum]
          _ = 30 * ε := by rw [hsum_δ]; ring
      have hslack_head : ∑ v : V, ∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
          (w v - ∑ u ∈ Vof AB.1, f AB u v) ≤ 30 * ε := by
        have hrew : ∑ v : V, ∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
            (w v - ∑ u ∈ Vof AB.1, f AB u v) =
            ∑ AB ∈ ordPairs, ((∑ v ∈ Vof AB.2, w v) - ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f AB u v) := by
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun AB _ => by
            rw [← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_comm]
        rw [hrew]
        calc ∑ AB ∈ ordPairs, ((∑ v ∈ Vof AB.2, w v) - ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f AB u v)
            ≤ ∑ AB ∈ ordPairs, δ AB.1 := Finset.sum_le_sum fun AB hAB => by
              have hv : (∑ u ∈ Vof AB.1, w u) + (∑ v ∈ Vof AB.2, w v) - a ≤
                  ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, f AB u v := by
                simp only [f, hAB, ↓reduceDIte]; exact hf_val AB hAB
              dsimp only [δ]; linarith
          _ = 3 * ∑ A ∈ pairs2, δ A := by
              have hcntA : ∀ A ∈ pairs2, (pairs2.filter (fun B => Disjoint A B)).card = 3 := by decide
              calc ∑ AB ∈ ordPairs, δ AB.1
                  = ∑ A ∈ pairs2, ∑ B ∈ pairs2, if Disjoint A B then δ A else 0 := by
                    dsimp only [ordPairs, p53OrdPairsL, pairs2]; rw [Finset.sum_filter, Finset.sum_product]
                _ = ∑ A ∈ pairs2, ∑ B ∈ pairs2.filter (fun B => Disjoint A B), δ A :=
                    Finset.sum_congr rfl fun A _ => (Finset.sum_filter _ _).symm
                _ = ∑ A ∈ pairs2, 3 * δ A := Finset.sum_congr rfl fun A hA => by
                    rw [Finset.sum_const, nsmul_eq_mul, hcntA A hA]; norm_num
                _ = 3 * ∑ A ∈ pairs2, δ A := by rw [← Finset.mul_sum]
          _ = 30 * ε := by rw [hsum_δ]; ring
      have hsum_t := Finset.sum_le_sum (s := Finset.univ) fun u _ => htail_u u
      have hsum_h := Finset.sum_le_sum (s := Finset.univ) fun v _ => hhead_v v
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, Finset.sum_add_distrib] at hsum_t hsum_h
      have hS_eq : S =
          ((∑ u : V, ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1),
              coeffTail u AB * ∑ v ∈ Vof AB.2, f AB u v) +
            ∑ u : V, ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) * w u) +
          ((∑ v : V, ∑ AB ∈ ordPairs.filter (fun AB => c v ∈ AB.2),
              coeffHead v AB * ∑ u ∈ Vof AB.1, f AB u v) +
            ∑ v : V, ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ) * w v) := by
        dsimp only [S]; rw [hsplit]
        have hbon : ∑ u : V, (((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) +
            ((Hhead u).card : ℝ) * (bonusInt (Hhead u).card : ℝ)) * w u =
            (∑ u : V, ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) * w u) +
            (∑ u : V, ((Hhead u).card : ℝ) * (bonusInt (Hhead u).card : ℝ) * w u) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
        rw [hbon]; ring
      linarith
    have hS_upper : S ≤ 42 * d := by
      have hbon_tail : ∑ u : V, ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) * w u ≤
          ∑ u : V, ∑ v : V,
            if (e.symm u).val < (e.symm v).val ∧ D.adj u v ∧ c u ≠ c v then
              (bonusInt (Htail u).card : ℝ) * w u
            else 0 := Finset.sum_le_sum fun u _ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcardR : ((Htail u).card : ℝ) ≤
            ((Finset.univ.filter (fun v : V => (e.symm u).val < (e.symm v).val ∧ D.adj u v ∧ c u ≠ c v)).card : ℝ) := by
          exact_mod_cast (Finset.card_image_le : (Htail u).card ≤ _)
        have hbn : (0 : ℝ) ≤ (bonusInt (Htail u).card : ℝ) * w u :=
          mul_nonneg (by exact_mod_cast bonusInt_nonneg_local _) (hw u)
        nlinarith
      have hbon_head : ∑ v : V, ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ) * w v ≤
          ∑ u : V, ∑ v : V,
            if (e.symm v).val < (e.symm u).val ∧ D.adj u v ∧ c u ≠ c v then
              (bonusInt (Hhead v).card : ℝ) * w v
            else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt_eq : Finset.univ.filter (fun u : V => (e.symm v).val < (e.symm u).val ∧ D.adj u v ∧ c u ≠ c v) =
            Finset.univ.filter (fun u : V => (e.symm v).val < (e.symm u).val ∧ D.adj u v ∧ c v ≠ c u) := by
          ext u; simp [ne_comm]
        rw [hfilt_eq]
        have hcardR : ((Hhead v).card : ℝ) ≤
            ((Finset.univ.filter (fun u : V => (e.symm v).val < (e.symm u).val ∧ D.adj u v ∧ c v ≠ c u)).card : ℝ) := by
          exact_mod_cast (Finset.card_image_le : (Hhead v).card ≤ _)
        have hbn : (0 : ℝ) ≤ (bonusInt (Hhead v).card : ℝ) * w v :=
          mul_nonneg (by exact_mod_cast bonusInt_nonneg_local _) (hw v)
        nlinarith
      have hmatch_group : (∑ AB ∈ ordPairs, ∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2,
          (coeffTail u AB + coeffHead v AB) * f AB u v) =
          ∑ u : V, ∑ v : V,
            if D.adj u v ∧ c u ≠ c v then
              ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                (coeffTail u AB + coeffHead v AB) * f AB u v
            else 0 := by
        have h1 : ∀ AB ∈ ordPairs,
            (∑ u ∈ Vof AB.1, ∑ v ∈ Vof AB.2, (coeffTail u AB + coeffHead v AB) * f AB u v) =
            ∑ u : V, ∑ v : V,
              if D.adj u v ∧ c u ≠ c v ∧ c u ∈ AB.1 ∧ c v ∈ AB.2 then
                (coeffTail u AB + coeffHead v AB) * f AB u v
              else 0 := fun AB hAB => by
          have hdisjAB : Disjoint AB.1 AB.2 := (Finset.mem_filter.mp hAB).2
          dsimp only [Vof]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : c u ∈ AB.1
          · simp only [hu, ↓reduceIte]; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : c v ∈ AB.2
            · have hcne : c u ≠ c v := fun h => Finset.disjoint_left.mp hdisjAB hu (h ▸ hv)
              by_cases hadj : D.adj u v
              · simp [hv, hadj, hcne]
              · have hf0 : f AB u v = 0 := by
                  simp only [f, hAB, ↓reduceDIte]; exact hf_supp AB hAB u v (fun h => hadj h.2.2)
                simp [hv, hadj, hf0]
            · simp [hv]
          · simp only [hu, ↓reduceIte]; symm; exact Finset.sum_eq_zero fun v _ => by simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : D.adj u v ∧ c u ≠ c v
        · have htrue : (D.adj u v ∧ c u ≠ c v) = True := eq_true h
          simp only [htrue, ↓reduceIte]; rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun AB _ => by simp [h.1, h.2]
        · simp only [h, ↓reduceIte]
          exact Finset.sum_eq_zero fun AB _ => by
            have hn : ¬ (D.adj u v ∧ c u ≠ c v ∧ c u ∈ AB.1 ∧ c v ∈ AB.2) := fun hx => h ⟨hx.1, hx.2.1⟩
            simp [hn]
      have harc_bound : ∀ u v : V, D.adj u v → c u ≠ c v →
          (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
              (coeffTail u AB + coeffHead v AB) * f AB u v) +
          (if (e.symm u).val < (e.symm v).val then (bonusInt (Htail u).card : ℝ) * w u else 0) +
          (if (e.symm v).val < (e.symm u).val then (bonusInt (Hhead v).card : ℝ) * w v else 0) ≤
          84 * min (w u) (w v) := by
        intro u v huv hcne
        have huv_ne : u ≠ v := fun h => hcne (congrArg c h)
        have hidx_ne : (e.symm u).val ≠ (e.symm v).val := fun h => huv_ne (e.symm.injective (Fin.ext h))
        let triples := p53TriplesL
        have hterm_le : ∀ AB : Finset (Fin 5) × Finset (Fin 5),
            (coeffTail u AB + coeffHead v AB) * f AB u v ≤
            max 0 (coeffTail u AB + coeffHead v AB) * min (w u) (w v) := fun AB =>
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hf_nn' AB u v)).trans
            (mul_le_mul_of_nonneg_left (hf_le_min AB u v) (le_max_left _ _))
        have hsum_le : (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
              (coeffTail u AB + coeffHead v AB) * f AB u v) ≤
            (∑ t ∈ triples (c u) (c v),
              max 0 (coeffTail u ({c u, t.1}, {c v, t.2.1}) +
                coeffHead v ({c u, t.1}, {c v, t.2.1}))) * min (w u) (w v) := by
          calc (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                  (coeffTail u AB + coeffHead v AB) * f AB u v)
              ≤ ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                  max 0 (coeffTail u AB + coeffHead v AB) * min (w u) (w v) :=
                Finset.sum_le_sum fun AB _ => hterm_le AB
            _ = (∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                  max 0 (coeffTail u AB + coeffHead v AB)) * min (w u) (w v) := by rw [← Finset.sum_mul]
            _ = (∑ t ∈ triples (c u) (c v),
                  max 0 (coeffTail u ({c u, t.1}, {c v, t.2.1}) +
                    coeffHead v ({c u, t.1}, {c v, t.2.1}))) * min (w u) (w v) := by
                rw [p53_triplesL_bij (c u) (c v) hcne]
        have hcoeff_sum_eq : (∑ t ∈ triples (c u) (c v),
              max 0 (coeffTail u ({c u, t.1}, {c v, t.2.1}) +
                coeffHead v ({c u, t.1}, {c v, t.2.1}))) =
            ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
              if j ≠ c u ∧ j ≠ c v ∧ k ≠ c u ∧ k ≠ c v ∧ l ≠ c u ∧ l ≠ c v ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
                max (0 : ℝ) ((multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l : ℝ) +
                  (multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l : ℝ))
              else 0 := by
          have htri_sum : ∀ F : Fin 5 → Fin 5 → Fin 5 → ℝ,
              (∑ t ∈ triples (c u) (c v), F t.1 t.2.1 t.2.2) =
              ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
                if j ≠ c u ∧ j ≠ c v ∧ k ≠ c u ∧ k ≠ c v ∧ l ≠ c u ∧ l ≠ c v ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
                  F j k l
                else 0 := fun F => by
            dsimp only [triples, p53TriplesL]; rw [Finset.sum_filter, Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun j _ => Fintype.sum_prod_type _
          rw [← htri_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have htm := (Finset.mem_filter.mp ht).2
          have h1 : pairOf (c u) t.1 t.2.2 = ({c u, t.1}, {c v, t.2.1}) :=
            p53_triplesL_pairOf1 (c u) (c v) hcne t ht
          have h2 : pairOf (c v) t.2.1 t.2.2 = ({c v, t.2.1}, {c u, t.1}) :=
            p53_triplesL_pairOf2 (c u) (c v) hcne t ht
          have hct : coeffTail u ({c u, t.1}, {c v, t.2.1}) =
              (multInt (Htail u) ({c v, t.2.1} : Finset (Fin 5)) t.1 t.2.2 : ℝ) := by
            rw [← h1, hcoeffTail_eq u t.1 t.2.2 htm.1 htm.2.2.2.2.1 htm.2.2.2.2.2.2.2.1, h1]
          have hch : coeffHead v ({c u, t.1}, {c v, t.2.1}) =
              (multInt (Hhead v) ({c u, t.1} : Finset (Fin 5)) t.2.1 t.2.2 : ℝ) := by
            have hswap : ({c u, t.1}, {c v, t.2.1}) =
                ((pairOf (c v) t.2.1 t.2.2).2, (pairOf (c v) t.2.1 t.2.2).1) := by rw [h2]
            rw [hswap, hcoeffHead_eq v t.2.1 t.2.2 htm.2.2.2.1 htm.2.2.2.2.2.1 htm.2.2.2.2.2.2.2.2, h2]
          rw [hct, hch]
        rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
        · have hmin_eq : min (w u) (w v) = w u := min_eq_left (hlt_le u v hlt)
          have hnotgt : ¬ (e.symm v).val < (e.symm u).val := by omega
          simp only [hlt, hnotgt, ↓reduceIte, add_zero]
          have hcv_Htail : c v ∈ Htail u :=
            Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt, huv, hcne⟩, rfl⟩
          have heb := p53_edge_bound_local (c u) (c v) hcne (Htail u) (Hhead v)
            (hcu_not_Htail u) hcv_Htail (hcu_not_Hhead v)
          have hebR : (bonusInt (Htail u).card : ℝ) +
              (∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
                if j ≠ c u ∧ j ≠ c v ∧ k ≠ c u ∧ k ≠ c v ∧ l ≠ c u ∧ l ≠ c v ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
                  max (0 : ℝ) ((multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l : ℝ) +
                    (multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l : ℝ))
                else 0) ≤ 84 := by
            have hcast : ((bonusInt (Htail u).card +
                ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
                  if j ≠ c u ∧ j ≠ c v ∧ k ≠ c u ∧ k ≠ c v ∧ l ≠ c u ∧ l ≠ c v ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
                    max (0 : ℤ) (multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l +
                      multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l)
                  else 0 : ℤ) : ℝ) ≤ (84 : ℝ) := by exact_mod_cast heb
            simpa [Int.cast_max] using hcast
          rw [hcoeff_sum_eq, hmin_eq] at hsum_le; rw [hmin_eq]; nlinarith [hw u]
        · have hmin_eq : min (w u) (w v) = w v := min_eq_right (hlt_le v u hgt)
          have hnotlt : ¬ (e.symm u).val < (e.symm v).val := by omega
          simp only [hnotlt, hgt, ↓reduceIte, add_zero]
          have hcu_Hhead : c u ∈ Hhead v :=
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hgt, huv, hcne.symm⟩, rfl⟩
          have heb := p53_edge_bound_local (c v) (c u) hcne.symm (Hhead v) (Htail u)
            (hcu_not_Hhead v) hcu_Hhead (hcu_not_Htail u)
          have hebR : (bonusInt (Hhead v).card : ℝ) +
              (∑ k : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5,
                if k ≠ c v ∧ k ≠ c u ∧ j ≠ c v ∧ j ≠ c u ∧ l ≠ c v ∧ l ≠ c u ∧ k ≠ j ∧ k ≠ l ∧ j ≠ l then
                  max (0 : ℝ) ((multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l : ℝ) +
                    (multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l : ℝ))
                else 0) ≤ 84 := by
            have hcast : ((bonusInt (Hhead v).card +
                ∑ k : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5,
                  if k ≠ c v ∧ k ≠ c u ∧ j ≠ c v ∧ j ≠ c u ∧ l ≠ c v ∧ l ≠ c u ∧ k ≠ j ∧ k ≠ l ∧ j ≠ l then
                    max (0 : ℤ) (multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l +
                      multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l)
                  else 0 : ℤ) : ℝ) ≤ (84 : ℝ) := by exact_mod_cast heb
            simpa [Int.cast_max] using hcast
          have hcomm_sum :
              (∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
                if j ≠ c u ∧ j ≠ c v ∧ k ≠ c u ∧ k ≠ c v ∧ l ≠ c u ∧ l ≠ c v ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then
                  max (0 : ℝ) ((multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l : ℝ) +
                    (multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l : ℝ))
                else 0) =
              ∑ k : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5,
                if k ≠ c v ∧ k ≠ c u ∧ j ≠ c v ∧ j ≠ c u ∧ l ≠ c v ∧ l ≠ c u ∧ k ≠ j ∧ k ≠ l ∧ j ≠ l then
                  max (0 : ℝ) ((multInt (Hhead v) ({c u, j} : Finset (Fin 5)) k l : ℝ) +
                    (multInt (Htail u) ({c v, k} : Finset (Fin 5)) j l : ℝ))
                else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun l _ => ?_
            have hiff : (j ≠ c u ∧ j ≠ c v ∧ k ≠ c u ∧ k ≠ c v ∧ l ≠ c u ∧ l ≠ c v ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) ↔
                (k ≠ c v ∧ k ≠ c u ∧ j ≠ c v ∧ j ≠ c u ∧ l ≠ c v ∧ l ≠ c u ∧ k ≠ j ∧ k ≠ l ∧ j ≠ l) :=
              ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h4, h3, h2, h1, h6, h5, h7.symm, h9, h8⟩,
               fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h4, h3, h2, h1, h6, h5, h7.symm, h9, h8⟩⟩
            split_ifs with h1 h2 h3
            · rw [add_comm]
            · exact absurd (hiff.mp h1) h2
            · exact absurd (hiff.mpr h3) h1
            · rfl
          rw [hcoeff_sum_eq, hcomm_sum, hmin_eq] at hsum_le; rw [hmin_eq]; nlinarith [hw v]
      have hS_le_Mw : S ≤ 84 * ∑ u : V, ∑ v : V,
          if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0 := by
        have hbon_split : ∑ u : V, (((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) +
            ((Hhead u).card : ℝ) * (bonusInt (Hhead u).card : ℝ)) * w u =
            (∑ u : V, ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) * w u) +
            (∑ v : V, ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ) * w v) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
        calc S = (∑ u : V, ∑ v : V,
              if D.adj u v ∧ c u ≠ c v then
                ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                  (coeffTail u AB + coeffHead v AB) * f AB u v
              else 0) +
              (∑ u : V, ((Htail u).card : ℝ) * (bonusInt (Htail u).card : ℝ) * w u) +
              (∑ v : V, ((Hhead v).card : ℝ) * (bonusInt (Hhead v).card : ℝ) * w v) := by
                dsimp only [S]; rw [hmatch_group, hbon_split]; ring
          _ ≤ (∑ u : V, ∑ v : V,
              if D.adj u v ∧ c u ≠ c v then
                ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                  (coeffTail u AB + coeffHead v AB) * f AB u v
              else 0) +
              (∑ u : V, ∑ v : V,
                if (e.symm u).val < (e.symm v).val ∧ D.adj u v ∧ c u ≠ c v then
                  (bonusInt (Htail u).card : ℝ) * w u
                else 0) +
              (∑ u : V, ∑ v : V,
                if (e.symm v).val < (e.symm u).val ∧ D.adj u v ∧ c u ≠ c v then
                  (bonusInt (Hhead v).card : ℝ) * w v
                else 0) := by linarith
          _ = ∑ u : V, ∑ v : V,
              ((if D.adj u v ∧ c u ≠ c v then
                  ∑ AB ∈ ordPairs.filter (fun AB => c u ∈ AB.1 ∧ c v ∈ AB.2),
                    (coeffTail u AB + coeffHead v AB) * f AB u v
                else 0) +
               (if (e.symm u).val < (e.symm v).val ∧ D.adj u v ∧ c u ≠ c v then
                  (bonusInt (Htail u).card : ℝ) * w u
                else 0) +
               (if (e.symm v).val < (e.symm u).val ∧ D.adj u v ∧ c u ≠ c v then
                  (bonusInt (Hhead v).card : ℝ) * w v
                else 0)) := by simp_rw [← Finset.sum_add_distrib]
          _ ≤ ∑ u : V, ∑ v : V, if D.adj u v ∧ c u ≠ c v then 84 * min (w u) (w v) else 0 := by
              refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
              by_cases h : D.adj u v ∧ c u ≠ c v
              · have htrue : (D.adj u v ∧ c u ≠ c v) = True := eq_true h
                simp only [htrue, and_true, ↓reduceIte]; exact harc_bound u v h.1 h.2
              · have hfalse : (D.adj u v ∧ c u ≠ c v) = False := eq_false h
                simp only [hfalse, and_false, ↓reduceIte]; norm_num
          _ = 84 * ∑ u : V, ∑ v : V, if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      have hlayer := layer_sum_edge_le_local (fun u v => (D.adj u v ∨ D.adj v u) ∧ c u ≠ c v) hmad w hw
      rw [hsum, mul_one] at hlayer
      have hdouble : 2 * (∑ u : V, ∑ v : V, if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0) =
          ∑ u : V, ∑ v : V, if (D.adj u v ∨ D.adj v u) ∧ c u ≠ c v then min (w u) (w v) else 0 := by
        have hswap : (∑ u : V, ∑ v : V, if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0) =
            ∑ u : V, ∑ v : V, if D.adj v u ∧ c u ≠ c v then min (w u) (w v) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp [ne_comm, min_comm]
        calc 2 * (∑ u : V, ∑ v : V, if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0)
            = (∑ u : V, ∑ v : V, if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0) +
              (∑ u : V, ∑ v : V, if D.adj v u ∧ c u ≠ c v then min (w u) (w v) else 0) := by rw [← hswap]; ring
          _ = ∑ u : V, ∑ v : V,
              ((if D.adj u v ∧ c u ≠ c v then min (w u) (w v) else 0) +
               (if D.adj v u ∧ c u ≠ c v then min (w u) (w v) else 0)) := by simp_rw [← Finset.sum_add_distrib]
          _ = ∑ u : V, ∑ v : V,
              if (D.adj u v ∨ D.adj v u) ∧ c u ≠ c v then min (w u) (w v) else 0 :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                by_cases h1 : D.adj u v
                · have h2 : ¬ D.adj v u := hOr u v h1
                  by_cases hc : c u ≠ c v <;> simp [h1, h2, hc]
                · by_cases h2 : D.adj v u <;> by_cases hc : c u ≠ c v <;> simp [h1, h2, hc]
      linarith
    dsimp only [ε] at hS_lower
    linarith
  refine ⟨hrand, ?_, hlt_52⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG hp_pos hrand
  have hinv : (1 : ℝ) / ((120 - 7 * d) / 210) = 210 / (120 - 7 * d) := by
    field_simp [ne_of_gt hden_pos]
  rwa [hinv] at hfrac

/-- Bridge from hereditary edge-density `|E(S)| ≤ α * |S|` on a simple oriented map to
crossing-edge `MAD ≤ 2 * α` on `toDigraph M hS`. -/
lemma mad_cross_le_of_edge_density {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    (c : M.Vertex → Fin 5) {α : ℝ}
    (hdens : ∀ S : Finset M.Vertex,
      ((Finset.univ.filter fun e : M.FwdDarts => M.src e ∈ S ∧ M.tgt e ∈ S).card : ℝ) ≤
        α * (S.card : ℝ)) :
    ∀ S : Finset M.Vertex,
      (∑ u ∈ S, ∑ v ∈ S,
        if ((toDigraph M hS).adj u v ∨ (toDigraph M hS).adj v u) ∧ c u ≠ c v then (1 : ℝ) else 0) ≤
      (2 * α) * (S.card : ℝ) := by
  intro S
  let Dm := toDigraph M hS
  have hOr := toDigraph_isOriented M hS
  have hdrop : (∑ u ∈ S, ∑ v ∈ S, if (Dm.adj u v ∨ Dm.adj v u) ∧ c u ≠ c v then (1 : ℝ) else 0) ≤
      ∑ u ∈ S, ∑ v ∈ S, if Dm.adj u v ∨ Dm.adj v u then (1 : ℝ) else 0 :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
      by_cases h1 : Dm.adj u v ∨ Dm.adj v u <;> by_cases h2 : c u ≠ c v <;> simp [h1, h2]
  have hsplit : (∑ u ∈ S, ∑ v ∈ S, if Dm.adj u v ∨ Dm.adj v u then (1 : ℝ) else 0) =
      2 * (∑ u ∈ S, ∑ v ∈ S, if Dm.adj u v then (1 : ℝ) else 0) := by
    have hswap : (∑ u ∈ S, ∑ v ∈ S, if Dm.adj u v then (1 : ℝ) else 0) =
        ∑ u ∈ S, ∑ v ∈ S, if Dm.adj v u then (1 : ℝ) else 0 := Finset.sum_comm
    calc (∑ u ∈ S, ∑ v ∈ S, if Dm.adj u v ∨ Dm.adj v u then (1 : ℝ) else 0)
        = ∑ u ∈ S, ∑ v ∈ S, ((if Dm.adj u v then (1 : ℝ) else 0) + (if Dm.adj v u then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
            by_cases h1 : Dm.adj u v
            · have h2 : ¬ Dm.adj v u := hOr u v h1; simp [h1, h2]
            · by_cases h2 : Dm.adj v u <;> simp [h1, h2]
      _ = (∑ u ∈ S, ∑ v ∈ S, if Dm.adj u v then (1 : ℝ) else 0) +
          (∑ u ∈ S, ∑ v ∈ S, if Dm.adj v u then (1 : ℝ) else 0) := by simp_rw [Finset.sum_add_distrib]
      _ = 2 * (∑ u ∈ S, ∑ v ∈ S, if Dm.adj u v then (1 : ℝ) else 0) := by rw [← hswap]; ring
  have hcard : (∑ u ∈ S, ∑ v ∈ S, if Dm.adj u v then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun e : M.FwdDarts => M.src e ∈ S ∧ M.tgt e ∈ S).card : ℝ) := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    symm
    refine Finset.card_bij (fun e _ => (M.src e, M.tgt e)) ?_ ?_ ?_
    · intro e he
      obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩, e, rfl, rfl⟩
    · intro e₁ _ e₂ _ heq
      have hs : M.vertOf e₁.1 = M.vertOf e₂.1 := congrArg Prod.fst heq
      have ht : M.vertOf (M.α e₁.1) = M.vertOf (M.α e₂.1) := congrArg Prod.snd heq
      exact Subtype.ext (hS.2 e₁.1 e₂.1 hs ht)
    · intro p hp
      obtain ⟨hpP, e, hs, ht⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm ▸ hp1, ht.symm ▸ hp2⟩, Prod.ext hs ht⟩
  have hd := hdens S
  linarith

/-- **Corollary A.2(2a) (`diamondFree_planar_vecChiF_le_175_72`):**
Every diamond-free simple planar orientation `M` (even WITH directed `C₄`'s!) having a
2-color-acyclic 5-coloring (Borodin's acyclic 5-coloring) obeys `MAD ≤ 24 / 5 < 36 / 7`,
`HasRandomDAG _ (72 / 175)`, and **`HasFracAcyclicCover _ (175 / 72)`** (`< 5 / 2`)! -/
theorem diamondFree_planar_vecChiF_le_175_72 {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) [Nonempty M.Vertex]
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hDia : IsDiamondFreeMap M.toCombMap)
    (c : M.Vertex → Fin 5)
    (hacyc : ∀ i j : Fin 5, (toDigraph M hS).IsAcyclic
      (Finset.univ.filter fun v : M.Vertex => c v = i ∨ c v = j)) :
    HasRandomDAG (toDigraph M hS) (72 / 175) ∧
    (toDigraph M hS).HasFracAcyclicCover (175 / 72) := by
  have hdens := diamondFree_planar_edge_density M hP hS hDia
  have hmad := mad_cross_le_of_edge_density M hS c hdens
  have h := mad_lt_36_7_vecChiF_le (toDigraph_isOriented M hS) c hacyc
    (d := 2 * (12 / 5 : ℝ)) (by norm_num) hmad
  have h1 : (120 - 7 * (2 * (12 / 5 : ℝ))) / 210 = 72 / 175 := by norm_num
  have h2 : 210 / (120 - 7 * (2 * (12 / 5 : ℝ))) = 175 / 72 := by norm_num
  exact ⟨h1 ▸ h.1, h2 ▸ h.2.1⟩

/-- **Small-Order Planar Hereditary Edge Density (`n ≤ 13 ⇒ |E(S)| ≤ (33 / 13) |S|`):**
Every simple planar orientation on at most `13` vertices satisfies `|E(G[S])| ≤ (33 / 13) |S|`
for every vertex subset `S`. -/
theorem planar_order_le_13_edge_density {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hn13 : Fintype.card M.Vertex ≤ 13) :
    ∀ S : Finset M.Vertex,
      ((Finset.univ.filter fun e : M.FwdDarts => M.src e ∈ S ∧ M.tgt e ∈ S).card : ℝ) ≤
        (33 / 13 : ℝ) * (S.card : ℝ) := by
  intro S
  let keep : M.FwdDarts → Prop := fun e => M.src e ∈ S ∧ M.tgt e ∈ S
  obtain ⟨S', M', hP', hS', hdir', hα', hveq', hkeep', _⟩ :=
    exists_submap_of_edgePred_local M keep hP hS
  have hE_eq : M'.numEdges = (Finset.univ.filter keep).card := by
    have h2 : 2 * M'.numEdges = Fintype.card {d : D // d ∈ S'} := M'.two_mul_numEdges_eq_card
    have hcard_fwd : Fintype.card M'.FwdDarts = (Finset.univ.filter keep).card := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun e _ => (⟨e.1.1, by rw [← hdir']; exact e.2⟩ : M.FwdDarts))
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hkeep' _).mp e.1.2⟩)
        (fun e₁ _ e₂ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : M.FwdDarts → D) h)))
        (fun e he => ⟨⟨⟨e.1, (hkeep' e).mpr (Finset.mem_filter.mp he).2⟩, by rw [hdir']; exact e.2⟩,
          Finset.mem_univ _, rfl⟩)
    have h2fwd : 2 * Fintype.card M'.FwdDarts = Fintype.card {d : D // d ∈ S'} := by
      let Dpos := Finset.univ.filter fun x : {d : D // d ∈ S'} => M'.dir x = true
      let Dneg := Finset.univ.filter fun x : {d : D // d ∈ S'} => M'.dir x = false
      have hdisj : Disjoint Dpos Dneg := Finset.disjoint_left.mpr fun x h1 h2 => by
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
        rw [a] at b; exact Bool.noConfusion b
      have hunion : Dpos ∪ Dneg = Finset.univ := by
        ext x; simp only [Dpos, Dneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases M'.dir x <;> simp
      have hneg_eq : Dneg.card = Dpos.card :=
        Finset.card_bij (fun x _ => M'.α x)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [M'.dir_α, (Finset.mem_filter.mp hx).2]; rfl⟩)
          (fun x₁ _ x₂ _ h => M'.α.injective h)
          (fun y hy => ⟨M'.α y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [M'.dir_α, (Finset.mem_filter.mp hy).2]; rfl⟩, M'.α_invol y⟩)
      have hpos_eq : Dpos.card = Fintype.card M'.FwdDarts := by
        rw [← Finset.card_univ]
        exact (Finset.card_bij (fun e _ => e.1)
          (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
          (fun e₁ _ e₂ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)).symm
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, hneg_eq, hpos_eq] at htot; omega
    omega
  have hV_le : M'.numVertices ≤ S.card := by
    have hinj : Function.Injective (fun v : M'.Vertex => M.vertOf (orbitOf_surjective M'.σ v).choose.1) := by
      intro v₁ v₂ h
      have h1 := (orbitOf_surjective M'.σ v₁).choose_spec
      have h2 := (orbitOf_surjective M'.σ v₂).choose_spec
      rw [← h1, ← h2]; exact (hveq' _ _).mpr h
    have himg_sub : (Finset.univ : Finset M'.Vertex).image
        (fun v => M.vertOf (orbitOf_surjective M'.σ v).choose.1) ⊆ S := by
      intro u hu
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
      let x := (orbitOf_surjective M'.σ v).choose
      by_cases hdx : M.dir x.1 = true
      · exact ((hkeep' ⟨x.1, hdx⟩).mp x.2).1
      · have hαx : M.dir (M.α x.1) = true := by rw [M.dir_α, Bool.eq_false_iff.mpr hdx]; rfl
        have hmem_α : M.α x.1 ∈ S' := by rw [← hα' x]; exact (M'.α x).2
        have ht := ((hkeep' ⟨M.α x.1, hαx⟩).mp hmem_α).2
        simpa [OrientedCombMap.tgt, M.α_invol] using ht
    calc M'.numVertices = (Finset.univ : Finset M'.Vertex).card := rfl
      _ = ((Finset.univ : Finset M'.Vertex).image
            (fun v => M.vertOf (orbitOf_surjective M'.σ v).choose.1)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S.card := Finset.card_le_card himg_sub
  have hS_le13 : S.card ≤ 13 := (Finset.card_le_univ S).trans hn13
  by_cases hV3 : 3 ≤ M'.numVertices
  · have hE3 := simple_planar_numEdges_le_three_sub_six M'.toCombMap hP' hS' hV3
    have hnat : 13 * (Finset.univ.filter keep).card ≤ 33 * S.card := by omega
    have hR : (13 : ℝ) * ((Finset.univ.filter keep).card : ℝ) ≤ 33 * (S.card : ℝ) := by exact_mod_cast hnat
    linarith
  · -- `M'.numVertices ≤ 2`, so `M'.numEdges ≤ 1` (and `= 0` if `M'.numVertices < 2`)!
    by_cases hE0 : M'.numEdges = 0
    · rw [← hE_eq, hE0]; simp
    · have hE_pos : 0 < M'.numEdges := Nat.pos_of_ne_zero hE0
      have hcard_pos : 0 < Fintype.card {d : D // d ∈ S'} := by
        have := M'.two_mul_numEdges_eq_card; omega
      obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hcard_pos
      have hV_ge2 : 2 ≤ M'.numVertices := by
        have hne : M'.vertOf x₀ ≠ M'.vertOf (M'.α x₀) := hS'.1 x₀
        have h2 : ({M'.vertOf x₀, M'.vertOf (M'.α x₀)} : Finset M'.Vertex).card = 2 := Finset.card_pair hne
        exact h2 ▸ Finset.card_le_univ _
      have hV_eq2 : M'.numVertices = 2 := by omega
      have hD_le2 : Fintype.card {d : D // d ∈ S'} ≤ 2 := by
        have hallV : ∀ v : M'.Vertex, v = M'.vertOf x₀ ∨ v = M'.vertOf (M'.α x₀) := fun v => by
          have hsub : ({M'.vertOf x₀, M'.vertOf (M'.α x₀)} : Finset M'.Vertex) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [Finset.card_pair (hS'.1 x₀)]; exact hV_eq2.symm)
          have hv : v ∈ ({M'.vertOf x₀, M'.vertOf (M'.α x₀)} : Finset M'.Vertex) := hsub ▸ Finset.mem_univ v
          simpa using hv
        have hallD : ∀ x : {d : D // d ∈ S'}, x = x₀ ∨ x = M'.α x₀ := fun x => by
          rcases hallV (M'.vertOf x) with h1 | h1 <;> rcases hallV (M'.vertOf (M'.α x)) with h2 | h2
          · exact absurd (h1.trans h2.symm) (hS'.1 x)
          · exact Or.inl (hS'.2 x x₀ h1 h2)
          · exact Or.inr (hS'.2 x (M'.α x₀) h1 (by rw [M'.α_invol]; exact h2))
          · exact absurd (h1.trans h2.symm) (hS'.1 x)
        have hsub : (Finset.univ : Finset {d : D // d ∈ S'}) ⊆ {x₀, M'.α x₀} := fun x _ => by
          rcases hallD x with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hE_le1 : M'.numEdges ≤ 1 := by have := M'.two_mul_numEdges_eq_card; omega
      have hnat : 13 * (Finset.univ.filter keep).card ≤ 33 * S.card := by omega
      have hR : (13 : ℝ) * ((Finset.univ.filter keep).card : ℝ) ≤ 33 * (S.card : ℝ) := by exact_mod_cast hnat
      linarith

/-- **Corollary A.2(2b) (`planar_order_le_13_vecChiF_le_455_183`):**
Every simple planar orientation `M` on `n ≤ 13` vertices having a 2-color-acyclic 5-coloring
(Borodin's acyclic 5-coloring) obeys `MAD ≤ 66 / 13 < 36 / 7`, `HasRandomDAG _ (183 / 455)`,
and **`HasFracAcyclicCover _ (455 / 183)`** (`< 5 / 2`)! -/
theorem planar_order_le_13_vecChiF_le_455_183 {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) [Nonempty M.Vertex]
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hn13 : Fintype.card M.Vertex ≤ 13)
    (c : M.Vertex → Fin 5)
    (hacyc : ∀ i j : Fin 5, (toDigraph M hS).IsAcyclic
      (Finset.univ.filter fun v : M.Vertex => c v = i ∨ c v = j)) :
    HasRandomDAG (toDigraph M hS) (183 / 455) ∧
    (toDigraph M hS).HasFracAcyclicCover (455 / 183) := by
  have hdens := planar_order_le_13_edge_density M hP hS hn13
  have hmad := mad_cross_le_of_edge_density M hS c hdens
  have h := mad_lt_36_7_vecChiF_le (toDigraph_isOriented M hS) c hacyc
    (d := 2 * (33 / 13 : ℝ)) (by norm_num) hmad
  have h1 : (120 - 7 * (2 * (33 / 13 : ℝ))) / 210 = 183 / 455 := by norm_num
  have h2 : 210 / (120 - 7 * (2 * (33 / 13 : ℝ))) = 455 / 183 := by norm_num
  exact ⟨h1 ▸ h.1, h2 ▸ h.2.1⟩

end ContinuousMADBound

/-! ## Section 6: Theorem A.3 — `C₄`-Free Planar Vertex-Disjoint Directed `C₃`'s (`vecChi ≤ 2` + `ES-QK`) -/

section VertexDisjointDirC3

/-- Directed triangles in `D` are pairwise vertex-disjoint: any two directed 3-cycles sharing a
vertex have the same 3-element vertex set. (Arbitrarily many edges between distinct directed
triangles, and arbitrarily intersecting transitive triangles, are allowed!) -/
def HasVertexDisjointDirC3 {V : Type*} [DecidableEq V] (D : Digraph V) : Prop :=
  ∀ a b₁ c₁ b₂ c₂ : V,
    D.adj a b₁ → D.adj b₁ c₁ → D.adj c₁ a →
    D.adj a b₂ → D.adj b₂ c₂ → D.adj c₂ a →
    ({a, b₁, c₁} : Finset V) = {a, b₂, c₂}

/-- Vertex degree in a simple oriented map equals `totDeg` in `toDigraph M hS`. -/
private lemma toDigraph_totDeg_eq_vertexDeg {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (hS : M.IsSimpleMap) (v : M.Vertex) :
    (toDigraph M hS).totDeg v = M.vertexDeg v := by
  unfold Digraph.totDeg Digraph.totDegOn Digraph.undirNbrsOn CombMap.vertexDeg orbitSize
  refine (Finset.card_bij (fun d _ => M.vertOf (M.α d)) ?_ ?_ ?_).symm
  · intro d hd
    have hdv : M.vertOf d = v := (Finset.mem_filter.mp hd).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases hdir : M.dir d
    · right
      have hαd : M.dir (M.α d) = true := by rw [M.dir_α, hdir]; rfl
      exact ⟨⟨M.α d, hαd⟩, rfl, by unfold OrientedCombMap.tgt; simpa [M.α_invol] using hdv⟩
    · left; exact ⟨⟨d, hdir⟩, hdv, rfl⟩
  · intro d₁ h1 d₂ h2 heq
    exact hS.2 d₁ d₂ ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq
  · intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨e, hs, ht⟩ | ⟨e, hs, ht⟩
    · exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, ht⟩
    · exact ⟨M.α e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, by rw [M.α_invol]; exact hs⟩

/-- In a cyclic order of length `k > 0`, any subset avoiding adjacent cyclic elements has size `≤ k / 2`. -/
private lemma cyclic_indep_card_le_half {k : ℕ} (hk : 0 < k) (I : Finset (Fin k))
    (hind : ∀ i ∈ I, (⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) ∉ I) :
    2 * I.card ≤ k := by
  let nxt : Fin k → Fin k := fun i => ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩
  have hnxt_inj : Function.Injective nxt := by
    intro a b hab
    have hv : (a.1 + 1) % k = (b.1 + 1) % k := congrArg Fin.val hab
    have ha := a.2; have hb := b.2
    apply Fin.ext
    by_cases ha1 : a.1 + 1 < k <;> by_cases hb1 : b.1 + 1 < k
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hv; omega
    · have hb_eq : b.1 + 1 = k := by omega
      rw [Nat.mod_eq_of_lt ha1, hb_eq, Nat.mod_self] at hv; omega
    · have ha_eq : a.1 + 1 = k := by omega
      rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hv; omega
    · omega
  have hdisj : Disjoint I (I.image nxt) := Finset.disjoint_right.mpr fun x hx hxI => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hind i hi hxI
  have hcard : 2 * I.card = (I ∪ I.image nxt).card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hnxt_inj]; omega
  rw [hcard]
  calc (I ∪ I.image nxt).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = k := by simp

/-- Exhaustive pure-kernel check for 5-faces with `≥ 2` vertices of degree `≥ 5`:
sum of per-edge charges (`0` on `(5+,5+)`, `1` on `(5+,4)`, `2` on `(4,4)`) is at most `6`. -/
private lemma fiveFace_kge2_send_le_six (b0 b1 b2 b3 b4 : Bool)
    (hk : 2 ≤ (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0)) :
    (if b0 && b1 then 0 else if b0 || b1 then 1 else 2) +
    (if b1 && b2 then 0 else if b1 || b2 then 1 else 2) +
    (if b2 && b3 then 0 else if b2 || b3 then 1 else 2) +
    (if b3 && b4 then 0 else if b3 || b4 then 1 else 2) +
    (if b4 && b0 then 0 else if b4 || b0 then 1 else 2) ≤ 6 := by
  revert b0 b1 b2 b3 b4 hk
  decide +kernel

/-- Structure of a 3-face in a simple `CombMap`: 3 distinct darts, 3 pairwise distinct vertices. -/
private lemma simple_threeFace_structure {D : Type*} [Fintype D] [DecidableEq D]
    {M : CombMap D} (hS : M.IsSimpleMap) {f : M.Face} (hf3 : M.faceDeg f = 3)
    (d₀ : D) (hd₀ : M.faceOf d₀ = f) :
    let e : Fin 3 → D := fun i => (M.φ ^ i.1) d₀
    let v : Fin 3 → M.Vertex := fun i => M.vertOf (e i)
    (∀ i : Fin 3, M.φ (e i) = e (i + 1)) ∧
    (∀ i : Fin 3, M.vertOf (M.α (e i)) = v (i + 1)) ∧
    (∀ i : Fin 3, M.faceOf (e i) = f) ∧
    Function.Injective e ∧
    Function.Injective v ∧
    (∀ i : Fin 3, M.toSimpleGraph.Adj (v i) (v (i + 1))) ∧
    (∀ d : D, M.faceOf d = f ↔ ∃ i : Fin 3, e i = d) := by
  have horb := orbit_pow_bijection_local M.φ d₀
  have hdeg : orbitSize M.φ (orbitOf M.φ d₀) = 3 := by
    change M.faceDeg (M.faceOf d₀) = 3; rw [hd₀]; exact hf3
  let e : Fin 3 → D := fun i => (M.φ ^ i.1) d₀
  let v : Fin 3 → M.Vertex := fun i => M.vertOf (e i)
  have he_step : ∀ i : Fin 3, M.φ (e i) = e (i + 1) := by
    intro i; fin_cases i
    · simp [e]
    · change M.φ ((M.φ ^ 1) d₀) = (M.φ ^ 2) d₀; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · change M.φ ((M.φ ^ 2) d₀) = (M.φ ^ 0) d₀
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show (2 + 1 : ℕ) = 3 by rfl, ← hdeg, horb.2.1]; simp
  have he_tgt : ∀ i : Fin 3, M.vertOf (M.α (e i)) = v (i + 1) := fun i => by
    rw [← combMap_vertOf_φ, he_step i]
  have he_face : ∀ i : Fin 3, M.faceOf (e i) = f := fun i => by
    rw [← hd₀]; exact orbitOf_eq_iff.mpr ⟨-(i.1 : ℤ), by simp [e]⟩
  have he_inj : Function.Injective e := fun i j hij => by
    have hinj := @horb.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij
    have hval : (⟨i.1, by omega⟩ : Fin (orbitSize M.φ (orbitOf M.φ d₀))).1 =
        (⟨j.1, by omega⟩ : Fin (orbitSize M.φ (orbitOf M.φ d₀))).1 := congrArg Fin.val hinj
    exact Fin.ext hval
  have hadj : ∀ i : Fin 3, M.toSimpleGraph.Adj (v i) (v (i + 1)) := fun i =>
    (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨e i, rfl, he_tgt i⟩
  have hv_inj : Function.Injective v := fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (M.toSimpleGraph.ne_of_adj (hadj 0))
    · exact absurd hij.symm (M.toSimpleGraph.ne_of_adj (hadj 2))
    · exact absurd hij.symm (M.toSimpleGraph.ne_of_adj (hadj 0))
    · rfl
    · exact absurd hij (M.toSimpleGraph.ne_of_adj (hadj 1))
    · exact absurd hij (M.toSimpleGraph.ne_of_adj (hadj 2))
    · exact absurd hij.symm (M.toSimpleGraph.ne_of_adj (hadj 1))
    · rfl
  have hmem : ∀ d : D, M.faceOf d = f ↔ ∃ i : Fin 3, e i = d := fun d => by
    rw [← hd₀]
    constructor
    · intro h; obtain ⟨i, hi⟩ := (horb.2.2 d).mp h; exact ⟨⟨i.1, by omega⟩, hi⟩
    · rintro ⟨i, rfl⟩; exact (horb.2.2 _).mpr ⟨⟨i.1, by omega⟩, rfl⟩
  exact ⟨he_step, he_tgt, he_face, he_inj, hv_inj, hadj, hmem⟩

/-- Structure of a 5-face in a simple bridgeless `CombMap`: 5 distinct darts and 5 pairwise
distinct vertices (zero 2-connectedness needed: distance 1 = loop, distance 2 = bridge!). -/
private lemma simple_bridgeless_fiveFace_structure {D : Type*} [Fintype D] [DecidableEq D]
    {M : CombMap D} (hS : M.IsSimpleMap)
    (hbr : ∀ d : D, M.faceOf d ≠ M.faceOf (M.α d))
    {f : M.Face} (hf5 : M.faceDeg f = 5) (d₀ : D) (hd₀ : M.faceOf d₀ = f) :
    let e : Fin 5 → D := fun i => (M.φ ^ i.1) d₀
    let v : Fin 5 → M.Vertex := fun i => M.vertOf (e i)
    (∀ i : Fin 5, M.φ (e i) = e (i + 1)) ∧
    (∀ i : Fin 5, M.vertOf (M.α (e i)) = v (i + 1)) ∧
    (∀ i : Fin 5, M.faceOf (e i) = f) ∧
    Function.Injective e ∧
    Function.Injective v ∧
    (∀ i : Fin 5, M.toSimpleGraph.Adj (v i) (v (i + 1))) ∧
    (∀ d : D, M.faceOf d = f ↔ ∃ i : Fin 5, e i = d) := by
  have horb := orbit_pow_bijection_local M.φ d₀
  have hdeg : orbitSize M.φ (orbitOf M.φ d₀) = 5 := by
    change M.faceDeg (M.faceOf d₀) = 5; rw [hd₀]; exact hf5
  let e : Fin 5 → D := fun i => (M.φ ^ i.1) d₀
  let v : Fin 5 → M.Vertex := fun i => M.vertOf (e i)
  have he_step : ∀ i : Fin 5, M.φ (e i) = e (i + 1) := by
    intro i; fin_cases i
    · simp [e]
    · change M.φ ((M.φ ^ 1) d₀) = (M.φ ^ 2) d₀; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · change M.φ ((M.φ ^ 2) d₀) = (M.φ ^ 3) d₀; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · change M.φ ((M.φ ^ 3) d₀) = (M.φ ^ 4) d₀; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · change M.φ ((M.φ ^ 4) d₀) = (M.φ ^ 0) d₀
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show (4 + 1 : ℕ) = 5 by rfl, ← hdeg, horb.2.1]; simp
  have he_tgt : ∀ i : Fin 5, M.vertOf (M.α (e i)) = v (i + 1) := fun i => by
    rw [← combMap_vertOf_φ, he_step i]
  have he_face : ∀ i : Fin 5, M.faceOf (e i) = f := fun i => by
    rw [← hd₀]; exact orbitOf_eq_iff.mpr ⟨-(i.1 : ℤ), by simp [e]⟩
  have he_inj : Function.Injective e := fun i j hij => by
    have hinj := @horb.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij
    have hval : (⟨i.1, by omega⟩ : Fin (orbitSize M.φ (orbitOf M.φ d₀))).1 =
        (⟨j.1, by omega⟩ : Fin (orbitSize M.φ (orbitOf M.φ d₀))).1 := congrArg Fin.val hinj
    exact Fin.ext hval
  have hadj : ∀ i : Fin 5, M.toSimpleGraph.Adj (v i) (v (i + 1)) := fun i =>
    (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨e i, rfl, he_tgt i⟩
  have hne1 : ∀ i : Fin 5, v i ≠ v (i + 1) := fun i => M.toSimpleGraph.ne_of_adj (hadj i)
  have hne2 : ∀ i : Fin 5, v i ≠ v (i + 2) := fun i heq => by
    have hidx : (i + 1) + 1 = i + 2 := add_assoc i 1 1
    have hα_eq : e (i + 1) = M.α (e i) := hS.2 (e (i + 1)) (M.α (e i))
      (he_tgt i).symm (by rw [he_tgt (i + 1), hidx, M.α_invol]; exact heq.symm)
    exact hbr (e i) (by rw [← hα_eq, ← he_step i]; exact (M.faceOf_φ (e i)).symm)
  have hv_inj : Function.Injective v := fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (hne1 0)
    · exact absurd hij (hne2 0)
    · exact absurd hij.symm (hne2 3)
    · exact absurd hij.symm (hne1 4)
    · exact absurd hij.symm (hne1 0)
    · rfl
    · exact absurd hij (hne1 1)
    · exact absurd hij (hne2 1)
    · exact absurd hij.symm (hne2 4)
    · exact absurd hij.symm (hne2 0)
    · exact absurd hij.symm (hne1 1)
    · rfl
    · exact absurd hij (hne1 2)
    · exact absurd hij (hne2 2)
    · exact absurd hij (hne2 3)
    · exact absurd hij.symm (hne2 1)
    · exact absurd hij.symm (hne1 2)
    · rfl
    · exact absurd hij (hne1 3)
    · exact absurd hij (hne1 4)
    · exact absurd hij (hne2 4)
    · exact absurd hij.symm (hne2 2)
    · exact absurd hij.symm (hne1 3)
    · rfl
  have hmem : ∀ d : D, M.faceOf d = f ↔ ∃ i : Fin 5, e i = d := fun d => by
    rw [← hd₀]
    constructor
    · intro h; obtain ⟨i, hi⟩ := (horb.2.2 d).mp h; exact ⟨⟨i.1, by omega⟩, hi⟩
    · rintro ⟨i, rfl⟩; exact (horb.2.2 _).mpr ⟨⟨i.1, by omega⟩, rfl⟩
  exact ⟨he_step, he_tgt, he_face, he_inj, hv_inj, hadj, hmem⟩

/-- In a minimal 3-dichromatic simple oriented map, every `(4, 4, 4)`-triangle (3-face whose 3
vertices all have degree 4) is a **directed `C₃`** (immediate from `transitive_triangle_exclusion`). -/
private lemma deg4_threeFace_is_dirC3 {D : Type*} [Fintype D] [DecidableEq D]
    {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    (hMin : (toDigraph M hS).IsMinimal3Dicritical)
    {a b c : M.Vertex} (hab : M.toSimpleGraph.Adj a b) (hbc : M.toSimpleGraph.Adj b c)
    (hca : M.toSimpleGraph.Adj c a)
    (hda : M.vertexDeg a = 4) (hdb : M.vertexDeg b = 4) (hdc : M.vertexDeg c = 4) :
    ((toDigraph M hS).adj a b ∧ (toDigraph M hS).adj b c ∧ (toDigraph M hS).adj c a) ∨
    ((toDigraph M hS).adj b a ∧ (toDigraph M hS).adj c b ∧ (toDigraph M hS).adj a c) := by
  let Dm := toDigraph M hS
  have h22 : ∀ v : M.Vertex, M.vertexDeg v = 4 → Dm.outDeg v = 2 ∧ Dm.inDeg v = 2 := fun v hv => by
    have hge := Dm.isMinimal3Dicritical_deg_ge_two hMin v
    have htot : Dm.totDeg v = Dm.outDeg v + Dm.inDeg v :=
      Dm.totDegOn_eq_add_of_oriented hMin.1 Finset.univ v
    have hdv : Dm.totDeg v = M.vertexDeg v := toDigraph_totDeg_eq_vertexDeg M hS v
    omega
  have ha22 := h22 a hda; have hb22 := h22 b hdb; have hc22 := h22 c hdc
  have hdir : ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → Dm.adj u v ∨ Dm.adj v u := fun u v h => by
    obtain ⟨d, hdu, hdv⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp h
    cases hd : M.dir d
    · right; exact ⟨⟨M.α d, by rw [M.dir_α, hd]; rfl⟩, hdv, by unfold OrientedCombMap.tgt; simpa [M.α_invol] using hdu⟩
    · left; exact ⟨⟨d, hd⟩, hdu, hdv⟩
  have hno_trans : ∀ x y z : M.Vertex, Dm.adj x y → Dm.adj y z → Dm.adj x z →
      Dm.outDeg x = 2 → Dm.inDeg z = 2 → M.vertexDeg y = 4 → False := fun x y z hxy hyz hxz hx hz hy => by
    have h6 := ((Dm.transitive_triangle_exclusion hMin hxy hyz hxz).2.2 hx hz).2.2
    have hdy : Dm.totDeg y = M.vertexDeg y := toDigraph_totDeg_eq_vertexDeg M hS y
    omega
  rcases hdir a b hab with h1 | h1 <;> rcases hdir b c hbc with h2 | h2 <;> rcases hdir c a hca with h3 | h3
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact False.elim (hno_trans a b c h1 h2 h3 ha22.1 hc22.2 hdb)
  · exact False.elim (hno_trans c a b h3 h1 h2 hc22.1 hb22.2 hda)
  · exact False.elim (hno_trans a c b h3 h2 h1 ha22.1 hb22.2 hdc)
  · exact False.elim (hno_trans b c a h2 h3 h1 hb22.1 ha22.2 hdc)
  · exact False.elim (hno_trans b a c h1 h3 h2 hb22.1 hc22.2 hda)
  · exact False.elim (hno_trans c b a h2 h1 h3 hc22.1 ha22.2 hdb)
  · exact Or.inr ⟨h1, h2, h3⟩

private lemma fin5_add_eq (x a b c : Fin 5) (h : a + b = c) : (x + a) + b = x + c := by
  rw [add_assoc, h]

private lemma fin5_add_ne (x a b : Fin 5) (h : a ≠ b) : x + a ≠ x + b :=
  fun heq => h (add_left_cancel heq)

private lemma fin5_exhaust (i j : Fin 5) :
    j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma fin5_cycNext_eq (j : Fin 5) : Digraph.cycNext (by omega : 0 < 5) j = j + 1 := by
  fin_cases j <;> decide

private lemma fin6_cycNext_eq (j : Fin 6) : Digraph.cycNext (by omega : 0 < 6) j = j + 1 := by
  fin_cases j <;> decide

private lemma fin6_vec_injective {α : Type*} (x0 x1 x2 x3 x4 x5 : α)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h05 : x0 ≠ x5)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h45 : x4 ≠ x5) :
    Function.Injective ![x0, x1, x2, x3, x4, x5] := by
  intro a b h
  by_cases hab : a = b
  · exact hab
  · exfalso
    fin_cases a <;> fin_cases b <;>
      first | exact hab rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›

/-- Polymorphic membership extraction from `HasVertexDisjointDirC3` avoiding `V`-specific `DecidableEq` unfolding. -/
private lemma hasVertexDisjointDirC3_mem_of_shared {V : Type*} [DecidableEq V]
    {D : Digraph V} (hDisj : HasVertexDisjointDirC3 D)
    {a b₁ c₁ b₂ c₂ : V}
    (h1 : (D.adj a b₁ ∧ D.adj b₁ c₁ ∧ D.adj c₁ a) ∨ (D.adj b₁ a ∧ D.adj c₁ b₁ ∧ D.adj a c₁))
    (h2 : (D.adj a b₂ ∧ D.adj b₂ c₂ ∧ D.adj c₂ a) ∨ (D.adj b₂ a ∧ D.adj c₂ b₂ ∧ D.adj a c₂)) :
    b₂ = a ∨ b₂ = b₁ ∨ b₂ = c₁ := by
  have hmem : ∀ {x y z u w : V}, ({x, y, z} : Finset V) = {x, u, w} →
      (u = x ∨ u = y ∨ u = z) ∧ (w = x ∨ w = y ∨ w = z) := by
    intro x y z u w h
    constructor
    · have hu : u ∈ ({x, y, z} : Finset V) := h.symm ▸ by simp
      simpa [Finset.mem_insert, Finset.mem_singleton] using hu
    · have hw : w ∈ ({x, y, z} : Finset V) := h.symm ▸ by simp
      simpa [Finset.mem_insert, Finset.mem_singleton] using hw
  rcases h1 with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ <;> rcases h2 with ⟨y1, y2, y3⟩ | ⟨y1, y2, y3⟩
  · exact (hmem (hDisj a b₁ c₁ b₂ c₂ x1 x2 x3 y1 y2 y3)).1
  · exact (hmem (hDisj a b₁ c₁ c₂ b₂ x1 x2 x3 y3 y2 y1)).2
  · rcases (hmem (hDisj a c₁ b₁ b₂ c₂ x3 x2 x1 y1 y2 y3)).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rcases (hmem (hDisj a c₁ b₁ c₂ b₂ x3 x2 x1 y3 y2 y1)).2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- Partition-sum identity over fibers of any map `g : α → β`. -/
private lemma fiber_sum_eq_local {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (w : α → ℤ) :
    ∑ b : β, ∑ d ∈ Finset.univ.filter (fun d : α => g d = b), w d = ∑ d : α, w d := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => by simp

/-- Number of `5+`-degree darts on face `f` (for a 3-face, exact number of `5+`-vertices). -/
private noncomputable def c4fBigCnt {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (f : M.Face) : ℕ :=
  (Finset.univ.filter fun d : D => M.faceOf d = f ∧ 5 ≤ M.vertexDeg (M.vertOf d)).card

/-- `×6`-scaled vertex-to-3-face discharging transfer (Rule R1). -/
private noncomputable def c4fR1 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d : D) : ℤ :=
  if 5 ≤ M.vertexDeg (M.vertOf d) ∧ M.faceDeg (M.faceOf d) = 3 then 3 else 0

/-- `×6`-scaled face-to-3-face discharging transfer across dart `d` (Rules R2 & R3). -/
private noncomputable def c4fR23 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d : D) : ℤ :=
  if M.faceDeg (M.faceOf (M.α d)) = 3 then
    if 6 ≤ M.faceDeg (M.faceOf d) then 2
    else if M.faceDeg (M.faceOf d) = 5 then
      if c4fBigCnt M (M.faceOf (M.α d)) = 0 then 2
      else if c4fBigCnt M (M.faceOf (M.α d)) = 1 then 1
      else 0
    else 0
  else 0

/-- Balance helper at a `(2,2)`-vertex `x` whose 4 distinct neighbors are `{a1, a2, b1, b2}`:
if `a1 → x → a2`, then `b1 → x → b2` or `b2 → x → b1`. -/
private lemma v22_four_neighbor_balance {D : Type*} [Fintype D] [DecidableEq D]
    {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    (hMin : (toDigraph M hS).IsMinimal3Dicritical)
    {x a1 a2 b1 b2 : M.Vertex} (hx4 : M.vertexDeg x = 4)
    (_h12 : a1 ≠ a2) (h13 : a1 ≠ b1) (h14 : a1 ≠ b2) (h23 : a2 ≠ b1) (h24 : a2 ≠ b2) (h34 : b1 ≠ b2)
    (ha1x : (toDigraph M hS).adj a1 x) (hxa2 : (toDigraph M hS).adj x a2)
    (hxb1 : M.toSimpleGraph.Adj x b1) (hxb2 : M.toSimpleGraph.Adj x b2) :
    ((toDigraph M hS).adj x b1 → (toDigraph M hS).adj b2 x) ∧
    ((toDigraph M hS).adj b1 x → (toDigraph M hS).adj x b2) := by
  let Dm := toDigraph M hS
  have hge := Dm.isMinimal3Dicritical_deg_ge_two hMin x
  have hadd : Dm.totDeg x = Dm.outDeg x + Dm.inDeg x :=
    Dm.totDegOn_eq_add_of_oriented hMin.1 Finset.univ x
  have htot : Dm.totDeg x = M.vertexDeg x := toDigraph_totDeg_eq_vertexDeg M hS x
  have hxout2 : Dm.outDeg x = 2 := by omega
  have hxin2 : Dm.inDeg x = 2 := by omega
  have hdir : ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → Dm.adj u v ∨ Dm.adj v u := fun u v h => by
    obtain ⟨d, hdu, hdv⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp h
    cases hd : M.dir d
    · right; exact ⟨⟨M.α d, by rw [M.dir_α, hd]; rfl⟩, hdv, by unfold OrientedCombMap.tgt; simpa [M.α_invol] using hdu⟩
    · left; exact ⟨⟨d, hd⟩, hdu, hdv⟩
  constructor
  · intro hxb1_dir
    rcases hdir x b2 hxb2 with hxb2_dir | hb2x_dir
    · exfalso
      have hsub : ({a2, b1, b2} : Finset M.Vertex) ⊆ Dm.outNbrs x := fun y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        refine Dm.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hy with rfl | rfl | rfl
        · exact hxa2
        · exact hxb1_dir
        · exact hxb2_dir
      have h3le : 3 ≤ Dm.outDeg x := by
        have h3 : ({a2, b1, b2} : Finset M.Vertex).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
        exact h3 ▸ Finset.card_le_card hsub
      omega
    · exact hb2x_dir
  · intro hb1x_dir
    rcases hdir x b2 hxb2 with hxb2_dir | hb2x_dir
    · exact hxb2_dir
    · exfalso
      have hsub : ({a1, b1, b2} : Finset M.Vertex) ⊆ Dm.inNbrs x := fun y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        refine Dm.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hy with rfl | rfl | rfl
        · exact ha1x
        · exact hb1x_dir
        · exact hb2x_dir
      have h3le : 3 ≤ Dm.inDeg x := by
        have h3 : ({a1, b1, b2} : Finset M.Vertex).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h13, h14]), Finset.card_pair h34]
        exact h3 ▸ Finset.card_le_card hsub
      omega

/-- Opposite 3-face structure across a dart `d` in a simple combinatorial map. -/
private lemma opp_threeFace_verts {D : Type*} [Fintype D] [DecidableEq D]
    {M : CombMap D} (hS : M.IsSimpleMap)
    (d : D) (h3 : M.faceDeg (M.faceOf (M.α d)) = 3) :
    let x0 := M.α d
    let x1 := M.φ x0
    let x2 := M.φ x1
    let w := M.vertOf x2
    x0 ≠ x1 ∧ M.faceOf x0 = M.faceOf (M.α d) ∧ M.faceOf x1 = M.faceOf (M.α d) ∧
    M.faceOf x2 = M.faceOf (M.α d) ∧
    M.vertOf x0 = M.vertOf (M.α d) ∧ M.vertOf x1 = M.vertOf d ∧
    M.toSimpleGraph.Adj (M.vertOf d) w ∧ M.toSimpleGraph.Adj w (M.vertOf (M.α d)) ∧
    w ≠ M.vertOf d ∧ w ≠ M.vertOf (M.α d) := by
  obtain ⟨_, _, hx_face, hx_inj, hxv_inj, hx_adj, _⟩ :=
    simple_threeFace_structure hS h3 (M.α d) rfl
  let x : Fin 3 → D := fun k => (M.φ ^ k.1) (M.α d)
  have hx0 : x 0 = M.α d := rfl
  have hx1 : x 1 = M.φ (M.α d) := by simp [x]
  have hx2 : x 2 = M.φ (M.φ (M.α d)) := by simp [x, pow_succ', Equiv.Perm.mul_apply]
  have h11 : (1 : Fin 3) + 1 = 2 := by decide
  have h21 : (2 : Fin 3) + 1 = 0 := by decide
  have hv0 : M.vertOf (x 0) = M.vertOf (M.α d) := rfl
  have hv1 : M.vertOf (x 1) = M.vertOf d := by rw [hx1, combMap_vertOf_φ, M.α_invol]
  refine ⟨fun h => by
      have : (0 : Fin 3) = 1 := hx_inj (hx0.trans (h.trans hx1.symm))
      exact absurd this (by decide),
    rfl, by rw [← hx1]; exact hx_face 1, by rw [← hx2]; exact hx_face 2,
    rfl, by rw [← hx1]; exact hv1, ?_, ?_, ?_, ?_⟩
  · have h12 := hx_adj 1
    change M.toSimpleGraph.Adj (M.vertOf (x 1)) (M.vertOf (x (1 + 1))) at h12
    rw [h11, hv1, hx2] at h12; exact h12
  · have h20 := hx_adj 2
    change M.toSimpleGraph.Adj (M.vertOf (x 2)) (M.vertOf (x (2 + 1))) at h20
    rw [h21, hv0, hx2] at h20; exact h20
  · intro heq
    have h12 : M.vertOf (x 2) = M.vertOf (x 1) := by rw [hx2, hv1]; exact heq
    exact absurd (hxv_inj h12) (by decide)
  · intro heq
    have h20 : M.vertOf (x 2) = M.vertOf (x 0) := by rw [hx2, hv0]; exact heq
    exact absurd (hxv_inj h20) (by decide)

/-- Bound on `c4fR23` across a dart on a 5-face in terms of `5+`-degree endpoints. -/
private lemma fiveFace_r23_big_bound {D : Type*} [Fintype D] [DecidableEq D]
    {M : CombMap D} (hS : M.IsSimpleMap)
    (d : D) (hf5 : M.faceDeg (M.faceOf d) = 5) :
    (5 ≤ M.vertexDeg (M.vertOf d) → 5 ≤ M.vertexDeg (M.vertOf (M.α d)) → c4fR23 M d = 0) ∧
    ((5 ≤ M.vertexDeg (M.vertOf d) ∨ 5 ≤ M.vertexDeg (M.vertOf (M.α d))) → c4fR23 M d ≤ 1) := by
  constructor
  · intro h5a h5b
    dsimp only [c4fR23]; rw [hf5]
    by_cases h3i : M.faceDeg (M.faceOf (M.α d)) = 3
    · obtain ⟨hne01, hf0, hf1, _, hv0, hv1, _, _, _, _⟩ := opp_threeFace_verts hS d h3i
      have hsub : ({M.α d, M.φ (M.α d)} : Finset D) ⊆
          Finset.univ.filter fun x : D => M.faceOf x = M.faceOf (M.α d) ∧ 5 ≤ M.vertexDeg (M.vertOf x) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0, hv0.symm ▸ h5b⟩
        · rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1, hv1.symm ▸ h5a⟩
      have hge2 : 2 ≤ c4fBigCnt M (M.faceOf (M.α d)) := by
        calc 2 = ({M.α d, M.φ (M.α d)} : Finset D).card := (Finset.card_pair hne01).symm
          _ ≤ c4fBigCnt M (M.faceOf (M.α d)) := Finset.card_le_card hsub
      have hne0 : c4fBigCnt M (M.faceOf (M.α d)) ≠ 0 := by omega
      have hne1 : c4fBigCnt M (M.faceOf (M.α d)) ≠ 1 := by omega
      simp [h3i, hne0, hne1]
    · simp [h3i]
  · intro h5
    dsimp only [c4fR23]; rw [hf5]
    by_cases h3i : M.faceDeg (M.faceOf (M.α d)) = 3
    · obtain ⟨_, hf0, hf1, _, hv0, hv1, _, _, _, _⟩ := opp_threeFace_verts hS d h3i
      have hge1 : 1 ≤ c4fBigCnt M (M.faceOf (M.α d)) := by
        rcases h5 with h5a | h5b
        · exact Finset.card_pos.mpr ⟨M.φ (M.α d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1, hv1.symm ▸ h5a⟩⟩
        · exact Finset.card_pos.mpr ⟨M.α d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0, hv0.symm ▸ h5b⟩⟩
      have hne0 : c4fBigCnt M (M.faceOf (M.α d)) ≠ 0 := by omega
      simp only [h3i, ↓reduceIte, show ¬ (6 ≤ 5) by omega, hne0]
      split_ifs <;> norm_num
    · simp [h3i]

/-- When a 5-face dart sends charge `2`, the opposite face is a `(4,4,4)`-directed `C₃`. -/
private lemma fiveFace_r23_eq2_dirC3 {D : Type*} [Fintype D] [DecidableEq D]
    {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    (hMin : (toDigraph M hS).IsMinimal3Dicritical)
    (d : D) (hf5 : M.faceDeg (M.faceOf d) = 5) (hr2 : c4fR23 M.toCombMap d = 2) :
    let u := M.vertOf d
    let v := M.vertOf (M.α d)
    let w := M.vertOf (M.φ (M.φ (M.α d)))
    M.faceDeg (M.faceOf (M.α d)) = 3 ∧
    M.vertexDeg u = 4 ∧ M.vertexDeg v = 4 ∧ M.vertexDeg w = 4 ∧
    M.toSimpleGraph.Adj u w ∧ M.toSimpleGraph.Adj w v ∧
    w ≠ u ∧ w ≠ v ∧
    (((toDigraph M hS).adj u v ∧ (toDigraph M hS).adj v w ∧ (toDigraph M hS).adj w u) ∨
     ((toDigraph M hS).adj v u ∧ (toDigraph M hS).adj w v ∧ (toDigraph M hS).adj u w)) := by
  let Dm := toDigraph M hS
  have hdeg_ge4 : ∀ x : M.Vertex, 4 ≤ M.vertexDeg x := fun x => by
    have hge := Dm.isMinimal3Dicritical_deg_ge_two hMin x
    have hadd : Dm.totDeg x = Dm.outDeg x + Dm.inDeg x :=
      Dm.totDegOn_eq_add_of_oriented hMin.1 Finset.univ x
    have hdv : Dm.totDeg x = M.vertexDeg x := toDigraph_totDeg_eq_vertexDeg M hS x; omega
  have h3i : M.faceDeg (M.faceOf (M.α d)) = 3 := by
    by_contra hne; dsimp only [c4fR23] at hr2; simp [hne] at hr2
  have hbig0 : c4fBigCnt M.toCombMap (M.faceOf (M.α d)) = 0 := by
    by_contra hne
    dsimp only [c4fR23] at hr2; rw [hf5] at hr2
    simp only [h3i, ↓reduceIte, show ¬ (6 ≤ 5) by omega, hne] at hr2
    split_ifs at hr2 <;> norm_num at hr2
  obtain ⟨_, hf0, hf1, hf2, hv0, hv1, hadj1, hadj2, hne1, hne2⟩ := opp_threeFace_verts hS d h3i
  have hdeg4_of : ∀ x : D, M.faceOf x = M.faceOf (M.α d) → M.vertexDeg (M.vertOf x) = 4 := fun x hx => by
    have hge := hdeg_ge4 (M.vertOf x)
    have hnot5 : ¬ 5 ≤ M.vertexDeg (M.vertOf x) := fun h5 => by
      have hpos : 0 < c4fBigCnt M.toCombMap (M.faceOf (M.α d)) :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, h5⟩⟩
      omega
    omega
  have hd_u : M.vertexDeg (M.vertOf d) = 4 := by rw [← hv1]; exact hdeg4_of _ hf1
  have hd_v : M.vertexDeg (M.vertOf (M.α d)) = 4 := by rw [← hv0]; exact hdeg4_of _ hf0
  have hd_w : M.vertexDeg (M.vertOf (M.φ (M.φ (M.α d)))) = 4 := hdeg4_of _ hf2
  have huv : M.toSimpleGraph.Adj (M.vertOf d) (M.vertOf (M.α d)) :=
    (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d, rfl, rfl⟩
  have hdir3 := deg4_threeFace_is_dirC3 hS hMin huv hadj2.symm hadj1.symm hd_u hd_v hd_w
  exact ⟨h3i, hd_u, hd_v, hd_w, hadj1, hadj2, hne1, hne2, hdir3⟩

/-- Case `k = 0` of `fiveFace_send_le_six`: on an all-degree-4 5-face, every edge sends at most `1`. -/
private lemma fiveFace_k0_r23_le_one {D : Type*} [Fintype D] [DecidableEq D]
    {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    (hMin : (toDigraph M hS).IsMinimal3Dicritical)
    (e : Fin 5 → D)
    (he_face : ∀ i : Fin 5, M.faceDeg (M.faceOf (e i)) = 5)
    (he_tgt : ∀ i : Fin 5, M.vertOf (M.α (e i)) = M.vertOf (e (i + 1)))
    (hv_inj : Function.Injective (fun i : Fin 5 => M.vertOf (e i)))
    (hadj : ∀ i : Fin 5, M.toSimpleGraph.Adj (M.vertOf (e i)) (M.vertOf (e (i + 1))))
    (hno_chord : ∀ i : Fin 5, ¬ M.toSimpleGraph.Adj (M.vertOf (e i)) (M.vertOf (e (i + 2))))
    (hall4 : ∀ i : Fin 5, M.vertexDeg (M.vertOf (e i)) = 4) (i : Fin 5) :
    c4fR23 M.toCombMap (e i) ≤ 1 := by
  let Dm := toDigraph M hS
  let v : Fin 5 → M.Vertex := fun j => M.vertOf (e j)
  have hOr : Dm.IsOriented := hMin.1
  have hV22_of_deg4 : ∀ x : M.Vertex, M.vertexDeg x = 4 → x ∈ Dm.V22 := fun x hx => by
    have hge := Dm.isMinimal3Dicritical_deg_ge_two hMin x
    have hadd : Dm.totDeg x = Dm.outDeg x + Dm.inDeg x :=
      Dm.totDegOn_eq_add_of_oriented hOr Finset.univ x
    have hdv : Dm.totDeg x = M.vertexDeg x := toDigraph_totDeg_eq_vertexDeg M hS x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
  have hUndir : ∀ a b : M.Vertex, M.toSimpleGraph.Adj a b → Dm.undirAdj a b := fun a b h => by
    obtain ⟨d, hdu, hdv⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp h
    cases hd : M.dir d
    · right; exact ⟨⟨M.α d, by rw [M.dir_α, hd]; rfl⟩, hdv, by unfold OrientedCombMap.tgt; simpa [M.α_invol] using hdu⟩
    · left; exact ⟨⟨d, hd⟩, hdu, hdv⟩
  by_contra hgt
  have hr2 : c4fR23 M.toCombMap (e i) = 2 := by
    have hle2 : c4fR23 M.toCombMap (e i) ≤ 2 := by dsimp only [c4fR23]; split_ifs <;> norm_num
    omega
  obtain ⟨_, _, _, hd_w, hadj_viw, hadj_wvi1, hw_ne1, hw_ne2, hdir3⟩ :=
    fiveFace_r23_eq2_dirC3 hS hMin (e i) (he_face i) hr2
  rw [he_tgt i] at hadj_wvi1 hw_ne2 hdir3
  let w := M.vertOf (M.φ (M.φ (M.α (e i))))
  have hw_not_v : ∀ j : Fin 5, w ≠ v j := fun j heq => by
    rcases fin5_exhaust i j with rfl | rfl | rfl | rfl | rfl
    · exact hw_ne1 heq
    · exact hw_ne2 heq
    · exact hno_chord i (by change M.toSimpleGraph.Adj (v i) (v (i + 2)); rw [← heq]; exact hadj_viw)
    · have hidx : (i + 3) + 2 = i := (fin5_add_eq i 3 2 0 (by decide)).trans (add_zero i)
      exact hno_chord (i + 3) (by
        change M.toSimpleGraph.Adj (v (i + 3)) (v ((i + 3) + 2))
        rw [hidx, ← heq]; exact hadj_viw.symm)
    · have hidx : (i + 4) + 2 = i + 1 := fin5_add_eq i 4 2 1 (by decide)
      exact hno_chord (i + 4) (by
        change M.toSimpleGraph.Adj (v (i + 4)) (v ((i + 4) + 2))
        rw [hidx, ← heq]; exact hadj_wvi1)
  let C5 : Fin 5 → M.Vertex := fun j => v (i + j)
  have hC5_cyc : Dm.IsSimpleCycleOn Dm.V22 (by omega : 3 ≤ 5) C5 := by
    refine ⟨fun a b h => add_left_cancel (hv_inj h),
      fun j => hV22_of_deg4 _ (hall4 _), fun j => ?_⟩
    rw [fin5_cycNext_eq j]; dsimp only [C5]; rw [← add_assoc]; exact hUndir _ _ (hadj (i + j))
  have hC5_dir := Dm.two_two_directed_cactus hMin 5 (by omega) C5 hC5_cyc
  let C6 : Fin 6 → M.Vertex := ![v i, w, v (i + 1), v (i + 2), v (i + 3), v (i + 4)]
  have hne_i : ∀ a b : Fin 5, a ≠ b → v (i + a) ≠ v (i + b) := fun a b h h' =>
    fin5_add_ne i a b h (hv_inj h')
  have hne_0 : ∀ k : Fin 5, k ≠ 0 → v i ≠ v (i + k) := fun k hk => by
    have h := hne_i 0 k hk.symm; rw [add_zero] at h; exact h
  have hC6_inj : Function.Injective C6 := fin6_vec_injective (v i) w (v (i + 1)) (v (i + 2)) (v (i + 3)) (v (i + 4))
    (hw_not_v i).symm (hne_0 1 (by decide)) (hne_0 2 (by decide)) (hne_0 3 (by decide)) (hne_0 4 (by decide))
    (hw_not_v (i + 1)) (hw_not_v (i + 2)) (hw_not_v (i + 3)) (hw_not_v (i + 4))
    (hne_i 1 2 (by decide)) (hne_i 1 3 (by decide)) (hne_i 1 4 (by decide))
    (hne_i 2 3 (by decide)) (hne_i 2 4 (by decide)) (hne_i 3 4 (by decide))
  have hC6_cyc : Dm.IsSimpleCycleOn Dm.V22 (by omega : 3 ≤ 6) C6 := by
    refine ⟨hC6_inj, fun j => ?_, fun j => ?_⟩
    · fin_cases j
      · exact hV22_of_deg4 _ (hall4 i)
      · exact hV22_of_deg4 _ hd_w
      · exact hV22_of_deg4 _ (hall4 (i + 1))
      · exact hV22_of_deg4 _ (hall4 (i + 2))
      · exact hV22_of_deg4 _ (hall4 (i + 3))
      · exact hV22_of_deg4 _ (hall4 (i + 4))
    · rw [fin6_cycNext_eq j]
      fin_cases j
      · change Dm.undirAdj (v i) w; exact hUndir _ _ hadj_viw
      · change Dm.undirAdj w (v (i + 1)); exact hUndir _ _ hadj_wvi1
      · change Dm.undirAdj (v (i + 1)) (v (i + 2))
        exact hUndir _ _ (by rw [← fin5_add_eq i 1 1 2 (by decide)]; exact hadj (i + 1))
      · change Dm.undirAdj (v (i + 2)) (v (i + 3))
        exact hUndir _ _ (by rw [← fin5_add_eq i 2 1 3 (by decide)]; exact hadj (i + 2))
      · change Dm.undirAdj (v (i + 3)) (v (i + 4))
        exact hUndir _ _ (by rw [← fin5_add_eq i 3 1 4 (by decide)]; exact hadj (i + 3))
      · change Dm.undirAdj (v (i + 4)) (v i)
        have h41 : (i + 4) + 1 = i := (fin5_add_eq i 4 1 0 (by decide)).trans (add_zero i)
        have h40 := hadj (i + 4); rw [h41] at h40
        exact hUndir _ _ h40
  have hC6_dir := Dm.two_two_directed_cactus hMin 6 (by omega) C6 hC6_cyc
  have hC5_0_1 : C5 (Digraph.cycNext (by omega : 0 < 5) 0) = v (i + 1) := by
    rw [fin5_cycNext_eq 0]; rfl
  have hC5_0 : C5 0 = v i := by dsimp only [C5]; rw [add_zero]
  have hC5_1_2 : C5 (Digraph.cycNext (by omega : 0 < 5) 1) = v (i + 2) := by
    rw [fin5_cycNext_eq 1]; rfl
  have hC6_0_1 : C6 (Digraph.cycNext (by omega : 0 < 6) 0) = w := by
    rw [fin6_cycNext_eq 0]; rfl
  have hC6_2_3 : C6 (Digraph.cycNext (by omega : 0 < 6) 2) = v (i + 2) := by
    rw [fin6_cycNext_eq 2]; rfl
  rcases hdir3 with ⟨h_i_i1, _, h_w_i⟩ | ⟨h_i1_i, _, h_i_w⟩
  · have h_i1_i2 : Dm.adj (v (i + 1)) (v (i + 2)) := by
      rcases hC5_dir with hfwd | hbwd
      · have h1 := hfwd 1; rw [hC5_1_2] at h1; exact h1
      · have h0 := hbwd 0; rw [hC5_0_1, hC5_0] at h0; exact False.elim (hOr _ _ h_i_i1 h0)
    rcases hC6_dir with hfwd | hbwd
    · have h0 := hfwd 0; rw [hC6_0_1] at h0; exact hOr _ _ h_w_i h0
    · have h2 := hbwd 2; rw [hC6_2_3] at h2; exact hOr _ _ h_i1_i2 h2
  · have h_i2_i1 : Dm.adj (v (i + 2)) (v (i + 1)) := by
      rcases hC5_dir with hfwd | hbwd
      · have h0 := hfwd 0; rw [hC5_0_1, hC5_0] at h0; exact False.elim (hOr _ _ h_i1_i h0)
      · have h1 := hbwd 1; rw [hC5_1_2] at h1; exact h1
    rcases hC6_dir with hfwd | hbwd
    · have h2 := hfwd 2; rw [hC6_2_3] at h2; exact hOr _ _ h_i2_i1 h2
    · have h0 := hbwd 0; rw [hC6_0_1] at h0; exact hOr _ _ h_i_w h0

/-- Case `k = 1` middle exclusion of `fiveFace_send_le_six`: if `a 1 = 2` and `a 3 = 2`, then `a 2 = 0`. -/
private lemma fiveFace_k1_mid_zero {D : Type*} [Fintype D] [DecidableEq D]
    {M : OrientedCombMap D} (hS : M.IsSimpleMap)
    (hC4 : IsC4FreeMap M.toCombMap)
    (hMin : (toDigraph M hS).IsMinimal3Dicritical)
    (hDisj : HasVertexDisjointDirC3 (toDigraph M hS))
    (e : Fin 5 → D)
    (he_face : ∀ i : Fin 5, M.faceDeg (M.faceOf (e i)) = 5)
    (he_tgt : ∀ i : Fin 5, M.vertOf (M.α (e i)) = M.vertOf (e (i + 1)))
    (hv_inj : Function.Injective (fun i : Fin 5 => M.vertOf (e i)))
    (hadj : ∀ i : Fin 5, M.toSimpleGraph.Adj (M.vertOf (e i)) (M.vertOf (e (i + 1))))
    (hno_chord : ∀ i : Fin 5, ¬ M.toSimpleGraph.Adj (M.vertOf (e i)) (M.vertOf (e (i + 2))))
    (r : Fin 5)
    (hu_deg4 : ∀ j : Fin 5, j ≠ 0 → M.vertexDeg (M.vertOf (e (r + j))) = 4)
    (ha1 : c4fR23 M.toCombMap (e (r + 1)) = 2)
    (ha3 : c4fR23 M.toCombMap (e (r + 3)) = 2) :
    c4fR23 M.toCombMap (e (r + 2)) = 0 := by
  let Dm := toDigraph M hS
  let u : Fin 5 → M.Vertex := fun j => M.vertOf (e (r + j))
  have hdir : ∀ a b : M.Vertex, M.toSimpleGraph.Adj a b → Dm.adj a b ∨ Dm.adj b a := fun a b h => by
    obtain ⟨d, hdu, hdv⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp h
    cases hd : M.dir d
    · right; exact ⟨⟨M.α d, by rw [M.dir_α, hd]; rfl⟩, hdv, by unfold OrientedCombMap.tgt; simpa [M.α_invol] using hdu⟩
    · left; exact ⟨⟨d, hd⟩, hdu, hdv⟩
  have hu_inj : Function.Injective u := fun x y h => add_left_cancel (hv_inj h)
  have hu_adj : ∀ j : Fin 5, M.toSimpleGraph.Adj (u j) (u (j + 1)) := fun j => by
    dsimp only [u]; rw [← add_assoc]; exact hadj (r + j)
  by_contra ha2_ne0
  have h3_2 : M.faceDeg (M.faceOf (M.α (e (r + 2)))) = 3 := by
    by_contra hne; dsimp only [c4fR23] at ha2_ne0; simp [hne] at ha2_ne0
  obtain ⟨_, _, _, _, hadj1a, hadj1b, hw1_ne1, hw1_ne2, hdir1⟩ :=
    fiveFace_r23_eq2_dirC3 hS hMin (e (r + 1)) (he_face (r + 1)) ha1
  obtain ⟨_, _, _, _, hadj3a, hadj3b, hw3_ne3, hw3_ne4, hdir3⟩ :=
    fiveFace_r23_eq2_dirC3 hS hMin (e (r + 3)) (he_face (r + 3)) ha3
  obtain ⟨_, _, _, _, _, _, hadj2a, hadj2b, hz_ne2, hz_ne3⟩ :=
    opp_threeFace_verts hS (e (r + 2)) h3_2
  let w1 := M.vertOf (M.φ (M.φ (M.α (e (r + 1)))))
  let w3 := M.vertOf (M.φ (M.φ (M.α (e (r + 3)))))
  let z := M.vertOf (M.φ (M.φ (M.α (e (r + 2)))))
  have hr11 : r + 1 + 1 = r + 2 := fin5_add_eq r 1 1 2 (by decide)
  have hr21 : r + 2 + 1 = r + 3 := fin5_add_eq r 2 1 3 (by decide)
  have hr31 : r + 3 + 1 = r + 4 := fin5_add_eq r 3 1 4 (by decide)
  rw [he_tgt (r + 1), hr11] at hadj1b hw1_ne2 hdir1
  rw [he_tgt (r + 2), hr21] at hadj2b hz_ne3
  rw [he_tgt (r + 3), hr31] at hadj3b hw3_ne4 hdir3
  change M.toSimpleGraph.Adj (u 1) w1 at hadj1a
  change M.toSimpleGraph.Adj w1 (u 2) at hadj1b
  change M.toSimpleGraph.Adj (u 3) w3 at hadj3a
  change M.toSimpleGraph.Adj w3 (u 4) at hadj3b
  change M.toSimpleGraph.Adj (u 2) z at hadj2a
  change M.toSimpleGraph.Adj z (u 3) at hadj2b
  change w1 ≠ u 1 at hw1_ne1
  change w1 ≠ u 2 at hw1_ne2
  change w3 ≠ u 3 at hw3_ne3
  change w3 ≠ u 4 at hw3_ne4
  change z ≠ u 2 at hz_ne2
  change z ≠ u 3 at hz_ne3
  have hu_ne : ∀ x y : Fin 5, x ≠ y → u x ≠ u y := fun x y h h' => h (hu_inj h')
  have hz_ne_u1 : z ≠ u 1 := fun h => hno_chord (r + 1) (by
    change M.toSimpleGraph.Adj (u 1) (M.vertOf (e ((r + 1) + 2)))
    rw [fin5_add_eq r 1 2 3 (by decide)]; change M.toSimpleGraph.Adj (u 1) (u 3); rw [← h]; exact hadj2b)
  have hz_ne_u4 : z ≠ u 4 := fun h => hno_chord (r + 2) (by
    change M.toSimpleGraph.Adj (u 2) (M.vertOf (e ((r + 2) + 2)))
    rw [fin5_add_eq r 2 2 4 (by decide)]; change M.toSimpleGraph.Adj (u 2) (u 4); rw [← h]; exact hadj2a)
  have hw1_ne_u3 : w1 ≠ u 3 := fun h => hno_chord (r + 1) (by
    change M.toSimpleGraph.Adj (u 1) (M.vertOf (e ((r + 1) + 2)))
    rw [fin5_add_eq r 1 2 3 (by decide)]; change M.toSimpleGraph.Adj (u 1) (u 3); rw [← h]; exact hadj1a)
  have hw3_ne_u2 : w3 ≠ u 2 := fun h => hno_chord (r + 2) (by
    change M.toSimpleGraph.Adj (u 2) (M.vertOf (e ((r + 2) + 2)))
    rw [fin5_add_eq r 2 2 4 (by decide)]; change M.toSimpleGraph.Adj (u 2) (u 4); rw [← h]; exact hadj3b)
  have hz_ne_w1 : z ≠ w1 := fun h =>
    hC4 (u 1) w1 (u 3) (u 2) (Ne.symm hw1_ne1) (hu_ne 1 3 (by decide)) (hu_ne 1 2 (by decide))
      hw1_ne_u3 hw1_ne2 (hu_ne 3 2 (by decide))
      hadj1a (h ▸ hadj2b) (hu_adj 2).symm (hu_adj 1).symm
  have hz_ne_w3 : z ≠ w3 := fun h =>
    hC4 (u 4) w3 (u 2) (u 3) (Ne.symm hw3_ne4) (hu_ne 4 2 (by decide)) (hu_ne 4 3 (by decide))
      hw3_ne_u2 hw3_ne3 (hu_ne 2 3 (by decide))
      hadj3b.symm (h ▸ hadj2a.symm) (hu_adj 2) (hu_adj 3)
  have hbal_u2 : (Dm.adj (u 2) (u 3) → Dm.adj z (u 2)) ∧ (Dm.adj (u 3) (u 2) → Dm.adj (u 2) z) := by
    rcases hdir1 with ⟨h12, h2w, _⟩ | ⟨h21, hw2, _⟩
    · exact v22_four_neighbor_balance hS hMin (hu_deg4 2 (by decide))
        (Ne.symm hw1_ne1) (hu_ne 1 3 (by decide)) hz_ne_u1.symm
        hw1_ne_u3 hz_ne_w1.symm hz_ne3.symm h12 h2w (hu_adj 2) hadj2a
    · exact v22_four_neighbor_balance hS hMin (hu_deg4 2 (by decide))
        hw1_ne1 hw1_ne_u3 hz_ne_w1.symm
        (hu_ne 1 3 (by decide)) hz_ne_u1.symm hz_ne3.symm hw2 h21 (hu_adj 2) hadj2a
  have hbal_u3 : (Dm.adj (u 3) (u 2) → Dm.adj z (u 3)) ∧ (Dm.adj (u 2) (u 3) → Dm.adj (u 3) z) := by
    rcases hdir3 with ⟨h34, _, hw3⟩ | ⟨h43, _, h3w⟩
    · exact v22_four_neighbor_balance hS hMin (hu_deg4 3 (by decide))
        hw3_ne4 hw3_ne_u2 hz_ne_w3.symm
        (hu_ne 4 2 (by decide)) hz_ne_u4.symm hz_ne2.symm hw3 h34 (hu_adj 2).symm hadj2b.symm
    · exact v22_four_neighbor_balance hS hMin (hu_deg4 3 (by decide))
        (Ne.symm hw3_ne4) (hu_ne 4 2 (by decide)) hz_ne_u4.symm
        hw3_ne_u2 hz_ne_w3.symm hz_ne2.symm h43 h3w (hu_adj 2).symm hadj2b.symm
  have hT2_dir : (Dm.adj (u 2) (u 3) ∧ Dm.adj (u 3) z ∧ Dm.adj z (u 2)) ∨
      (Dm.adj (u 3) (u 2) ∧ Dm.adj z (u 3) ∧ Dm.adj (u 2) z) := by
    rcases hdir (u 2) (u 3) (hu_adj 2) with h23 | h32
    · exact Or.inl ⟨h23, hbal_u3.2 h23, hbal_u2.1 h23⟩
    · exact Or.inr ⟨h32, hbal_u3.1 h32, hbal_u2.2 h32⟩
  have hdir1' : (Dm.adj (u 2) w1 ∧ Dm.adj w1 (u 1) ∧ Dm.adj (u 1) (u 2)) ∨
      (Dm.adj w1 (u 2) ∧ Dm.adj (u 1) w1 ∧ Dm.adj (u 2) (u 1)) := by
    rcases hdir1 with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
    · exact Or.inl ⟨x2, x3, x1⟩
    · exact Or.inr ⟨x2, x3, x1⟩
  rcases hasVertexDisjointDirC3_mem_of_shared hDisj hdir1' hT2_dir with hc | hc | hc
  · exact hu_ne 3 2 (by decide) hc
  · exact hw1_ne_u3 hc.symm
  · exact hu_ne 3 1 (by decide) hc

/-- **5-Face Discharging Bound (`∑_{d ∈ f} r23 d ≤ 6`):**
Every 5-face in a connected, simple, bridgeless, `C₄`-free minimal 3-dichromatic oriented map with
pairwise vertex-disjoint directed `C₃`'s sends total `×6`-charge at most `6`. -/
private lemma fiveFace_send_le_six {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    (hbr : ∀ d : D, M.faceOf d ≠ M.faceOf (M.α d))
    (hC4 : IsC4FreeMap M.toCombMap)
    (hMin : (toDigraph M hS).IsMinimal3Dicritical)
    (hDisj : HasVertexDisjointDirC3 (toDigraph M hS))
    (f : M.Face) (hf5 : M.faceDeg f = 5) :
    ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f), c4fR23 M.toCombMap d ≤ 6 := by
  let Dm := toDigraph M hS
  have hdeg_ge4 : ∀ v : M.Vertex, 4 ≤ M.vertexDeg v := fun v => by
    have hge := Dm.isMinimal3Dicritical_deg_ge_two hMin v
    have hadd : Dm.totDeg v = Dm.outDeg v + Dm.inDeg v :=
      Dm.totDegOn_eq_add_of_oriented hMin.1 Finset.univ v
    have hdv : Dm.totDeg v = M.vertexDeg v := toDigraph_totDeg_eq_vertexDeg M hS v; omega
  obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.φ f
  obtain ⟨_, he_tgt, he_face, he_inj, hv_inj, hadj, hmem⟩ :=
    simple_bridgeless_fiveFace_structure hS hbr hf5 d₀ hd₀
  let e : Fin 5 → D := fun i => (M.φ ^ i.1) d₀
  let v : Fin 5 → M.Vertex := fun i => M.vertOf (e i)
  have he_face5 : ∀ i : Fin 5, M.faceDeg (M.faceOf (e i)) = 5 := fun i => by rw [he_face i, hf5]
  have hsend_eq : ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f), c4fR23 M.toCombMap d =
      ∑ i : Fin 5, c4fR23 M.toCombMap (e i) := by
    symm
    refine Finset.sum_bij (fun i _ => e i)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_face i⟩)
      (fun i _ j _ h => he_inj h)
      (fun d hd => by obtain ⟨i, hi⟩ := (hmem d).mp (Finset.mem_filter.mp hd).2; exact ⟨i, Finset.mem_univ _, hi⟩)
      (fun _ _ => rfl)
  rw [hsend_eq]
  have hr23_le2 : ∀ i : Fin 5, c4fR23 M.toCombMap (e i) ≤ 2 := fun i => by
    dsimp only [c4fR23]; split_ifs <;> norm_num
  have hno_chord : ∀ i : Fin 5, ¬ M.toSimpleGraph.Adj (v i) (v (i + 2)) := fun i hch => by
    have hne : ∀ a b : Fin 5, a ≠ b → v (i + a) ≠ v (i + b) := fun a b h h' =>
      fin5_add_ne i a b h (hv_inj h')
    have hne0 : ∀ k : Fin 5, k ≠ 0 → v i ≠ v (i + k) := fun k hk => by
      have h := hne 0 k hk.symm; rw [add_zero] at h; exact h
    have h1 : (i + 2) + 1 = i + 3 := fin5_add_eq i 2 1 3 (by decide)
    have h2 : (i + 3) + 1 = i + 4 := fin5_add_eq i 3 1 4 (by decide)
    have h3 : (i + 4) + 1 = i := (fin5_add_eq i 4 1 0 (by decide)).trans (add_zero i)
    have ha2 := hadj (i + 2); rw [h1] at ha2
    have ha3 := hadj (i + 3); rw [h2] at ha3
    have ha4 := hadj (i + 4); rw [h3] at ha4
    exact hC4 (v i) (v (i + 2)) (v (i + 3)) (v (i + 4))
      (hne0 2 (by decide)) (hne0 3 (by decide)) (hne0 4 (by decide))
      (hne 2 3 (by decide)) (hne 2 4 (by decide)) (hne 3 4 (by decide))
      hch ha2 ha3 ha4
  let big5 : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 => 5 ≤ M.vertexDeg (v i)
  by_cases hk2 : 2 ≤ big5.card
  · let b : Fin 5 → Bool := fun i => decide (5 ≤ M.vertexDeg (v i))
    have hbi : ∀ i : Fin 5, c4fR23 M.toCombMap (e i) ≤
        ((if b i && b (i + 1) then 0 else if b i || b (i + 1) then 1 else 2 : ℕ) : ℤ) := fun i => by
      have hbb := fiveFace_r23_big_bound hS (e i) (he_face5 i)
      rw [he_tgt i] at hbb
      dsimp only [b]
      by_cases h1 : 5 ≤ M.vertexDeg (v i) <;> by_cases h2 : 5 ≤ M.vertexDeg (v (i + 1))
      · simp [h1, h2, hbb.1 h1 h2]
      · simp only [h1, h2, decide_true, decide_false, Bool.and_false, Bool.or_false, ↓reduceIte]
        exact hbb.2 (Or.inl h1)
      · simp only [h1, h2, decide_false, decide_true, Bool.false_and, Bool.false_or, ↓reduceIte]
        exact hbb.2 (Or.inr h2)
      · simp only [h1, h2, decide_false, Bool.false_and, Bool.false_or]
        exact hr23_le2 i
    have hcnt_eq : big5.card = (if b 0 then 1 else 0) + (if b 1 then 1 else 0) +
        (if b 2 then 1 else 0) + (if b 3 then 1 else 0) + (if b 4 then 1 else 0) := by
      have hfilt : big5 = Finset.univ.filter fun i : Fin 5 => b i = true := by
        ext i; simp [big5, b]
      have hsum1 : big5.card = ∑ i : Fin 5, if b i then 1 else 0 := by
        rw [hfilt, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hsum1, Fin.sum_univ_five]
    have hboundN := fiveFace_kge2_send_le_six (b 0) (b 1) (b 2) (b 3) (b 4) (hcnt_eq ▸ hk2)
    calc ∑ i : Fin 5, c4fR23 M.toCombMap (e i)
        ≤ ∑ i : Fin 5, ((if b i && b (i + 1) then 0 else if b i || b (i + 1) then 1 else 2 : ℕ) : ℤ) :=
          Finset.sum_le_sum fun i _ => hbi i
      _ = (((if b 0 && b 1 then 0 else if b 0 || b 1 then 1 else 2) +
            (if b 1 && b 2 then 0 else if b 1 || b 2 then 1 else 2) +
            (if b 2 && b 3 then 0 else if b 2 || b 3 then 1 else 2) +
            (if b 3 && b 4 then 0 else if b 3 || b 4 then 1 else 2) +
            (if b 4 && b 0 then 0 else if b 4 || b 0 then 1 else 2) : ℕ) : ℤ) := by
          rw [Fin.sum_univ_five]; push_cast; rfl
      _ ≤ 6 := by exact_mod_cast hboundN
  · by_cases hk0 : big5.card = 0
    · have hall4 : ∀ i : Fin 5, M.vertexDeg (v i) = 4 := fun i => by
        have hge := hdeg_ge4 (v i)
        have hnot : i ∉ big5 := by rw [Finset.card_eq_zero.mp hk0]; exact Finset.notMem_empty i
        have hlt : ¬ 5 ≤ M.vertexDeg (v i) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      calc ∑ i : Fin 5, c4fR23 M.toCombMap (e i)
          ≤ ∑ _i : Fin 5, (1 : ℤ) := Finset.sum_le_sum fun i _ =>
              fiveFace_k0_r23_le_one hS hMin e he_face5 he_tgt hv_inj hadj hno_chord hall4 i
        _ = 5 := by simp
        _ ≤ 6 := by norm_num
    · have hk1 : big5.card = 1 := by omega
      obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hk1
      have hr_big : 5 ≤ M.vertexDeg (v r) := by
        have hrmem : r ∈ big5 := by rw [hr_eq]; exact Finset.mem_singleton_self r
        exact (Finset.mem_filter.mp hrmem).2
      let a : Fin 5 → ℤ := fun j => c4fR23 M.toCombMap (e (r + j))
      have hu_deg4 : ∀ j : Fin 5, j ≠ 0 → M.vertexDeg (v (r + j)) = 4 := fun j hj => by
        have hge := hdeg_ge4 (v (r + j))
        have hnot : r + j ∉ big5 := by
          rw [hr_eq, Finset.mem_singleton]; intro heq
          exact hj (add_left_cancel (heq.trans (add_zero r).symm))
        have hlt : ¬ 5 ≤ M.vertexDeg (v (r + j)) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      have ha_sum : ∑ i : Fin 5, c4fR23 M.toCombMap (e i) = a 0 + a 1 + a 2 + a 3 + a 4 := by
        have hshift : ∑ i : Fin 5, c4fR23 M.toCombMap (e i) = ∑ j : Fin 5, a j :=
          (Equiv.sum_comp (Equiv.addLeft r) (fun i => c4fR23 M.toCombMap (e i))).symm
        rw [hshift, Fin.sum_univ_five]
      have ha0_le1 : a 0 ≤ 1 := by
        have hbb := fiveFace_r23_big_bound hS (e (r + 0)) (he_face5 (r + 0))
        exact hbb.2 (Or.inl (by simpa using hr_big))
      have ha4_le1 : a 4 ≤ 1 := by
        have hbb := fiveFace_r23_big_bound hS (e (r + 4)) (he_face5 (r + 4))
        rw [he_tgt (r + 4)] at hbb
        have h41 : (r + 4) + 1 = r := (fin5_add_eq r 4 1 0 (by decide)).trans (add_zero r)
        exact hbb.2 (Or.inr (by rw [h41]; exact hr_big))
      have hno_adj2 : ∀ j : Fin 5, ¬ (a j = 2 ∧ a (j + 1) = 2) := fun j ⟨h1, h2⟩ => by
        obtain ⟨_, _, _, _, hadj1a, _, _, _, hdir1⟩ :=
          fiveFace_r23_eq2_dirC3 hS hMin (e (r + j)) (he_face5 (r + j)) h1
        obtain ⟨_, _, _, _, _, _, _, _, hdir2⟩ :=
          fiveFace_r23_eq2_dirC3 hS hMin (e (r + (j + 1))) (he_face5 (r + (j + 1))) h2
        let w1 := M.vertOf (M.φ (M.φ (M.α (e (r + j)))))
        let w2 := M.vertOf (M.φ (M.φ (M.α (e (r + (j + 1))))))
        have hadd : r + j + 1 = r + (j + 1) := add_assoc r j 1
        rw [he_tgt (r + j), hadd] at hdir1
        rw [he_tgt (r + (j + 1))] at hdir2
        have hdir1' : (Dm.adj (v (r + (j + 1))) w1 ∧ Dm.adj w1 (v (r + j)) ∧ Dm.adj (v (r + j)) (v (r + (j + 1)))) ∨
            (Dm.adj w1 (v (r + (j + 1))) ∧ Dm.adj (v (r + j)) w1 ∧ Dm.adj (v (r + (j + 1))) (v (r + j))) := by
          rcases hdir1 with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
          · exact Or.inl ⟨x2, x3, x1⟩
          · exact Or.inr ⟨x2, x3, x1⟩
        have hdir2' : (Dm.adj (v (r + (j + 1))) (v (r + (j + 1) + 1)) ∧
              Dm.adj (v (r + (j + 1) + 1)) w2 ∧ Dm.adj w2 (v (r + (j + 1)))) ∨
            (Dm.adj (v (r + (j + 1) + 1)) (v (r + (j + 1))) ∧
              Dm.adj w2 (v (r + (j + 1) + 1)) ∧ Dm.adj (v (r + (j + 1))) w2) := hdir2
        have hstep2 : r + (j + 1) + 1 = (r + j) + 2 := by
          rw [← add_assoc r j 1, fin5_add_eq (r + j) 1 1 2 (by decide)]
        rcases hasVertexDisjointDirC3_mem_of_shared hDisj hdir1' hdir2' with hc | hc | hc
        · exact fin5_add_ne (r + j) 2 1 (by decide) (hstep2.symm.trans ((hv_inj hc).trans hadd.symm))
        · exact hno_chord (r + j) (by rw [← hstep2, hc]; exact hadj1a)
        · exact fin5_add_ne (r + j) 2 0 (by decide) (hstep2.symm.trans ((hv_inj hc).trans (add_zero (r + j)).symm))
      have hle1 := hr23_le2 (r + 1)
      have hle2 := hr23_le2 (r + 2)
      have hle3 := hr23_le2 (r + 3)
      have hna12 : ¬ (a 1 = 2 ∧ a 2 = 2) := by
        have h := hno_adj2 1; rwa [show (1 : Fin 5) + 1 = 2 by decide] at h
      have hna23 : ¬ (a 2 = 2 ∧ a 3 = 2) := by
        have h := hno_adj2 2; rwa [show (2 : Fin 5) + 1 = 3 by decide] at h
      change a 1 ≤ 2 at hle1; change a 2 ≤ 2 at hle2; change a 3 ≤ 2 at hle3
      rw [ha_sum]
      by_cases h12 : a 1 = 2
      · by_cases h32 : a 3 = 2
        · have h20 := fiveFace_k1_mid_zero hS hC4 hMin hDisj e he_face5 he_tgt hv_inj hadj hno_chord r hu_deg4 h12 h32
          change a 2 = 0 at h20; omega
        · omega
      · omega

/-- **Core Discharging Contradiction for Theorem A.3 (Zero 4CT, Zero Borodin):**
No connected, simple, planar, bridgeless, `C₄`-free oriented map `M` with pairwise vertex-disjoint
directed `C₃`'s can be minimal 3-dichromatic (`IsMinimal3Dicritical`). -/
private lemma c4Free_minimal3Dicritical_contradiction {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hbr : ∀ d : D, M.faceOf d ≠ M.faceOf (M.α d))
    (hC4 : IsC4FreeMap M.toCombMap)
    (hMin : (toDigraph M hS).IsMinimal3Dicritical)
    (hDisj : HasVertexDisjointDirC3 (toDigraph M hS)) : False := by
  let Dm := toDigraph M hS
  have hOr : Dm.IsOriented := hMin.1
  have htot_eq : ∀ v : M.Vertex, Dm.totDeg v = M.vertexDeg v := toDigraph_totDeg_eq_vertexDeg M hS
  have hdeg_ge4 : ∀ v : M.Vertex, 4 ≤ M.vertexDeg v := fun v => by
    have hge := Dm.isMinimal3Dicritical_deg_ge_two hMin v
    have hadd : Dm.totDeg v = Dm.outDeg v + Dm.inDeg v :=
      Dm.totDegOn_eq_add_of_oriented hOr Finset.univ v
    have hdv := htot_eq v; omega
  have hf3_ge : ∀ f : M.Face, 3 ≤ M.faceDeg f :=
    M.simple_faceDeg_ge_three hS (fun v => by have := hdeg_ge4 v; omega)
  have hf4_ne : ∀ f : M.Face, M.faceDeg f ≠ 4 := fun f hf4 =>
    simple_bridgeless_fourFace_c4 hS hbr f hf4 hC4
  have hnoadj3 : ∀ d : D, M.faceDeg (M.faceOf d) = 3 → M.faceDeg (M.faceOf (M.α d)) ≠ 3 := fun d h1 h2 => by
    have ⟨hE3, hV3⟩ := simple_connected_diamondFree_adj_threeFaces_k3 hconn hS
      (isDiamondFreeMap_of_isC4FreeMap hC4) d h1 h2
    have hsum : 4 * M.numVertices ≤ 2 * M.numEdges := by
      rw [← M.sum_vertex_deg_eq_two_edges]
      calc 4 * M.numVertices = ∑ _v : M.Vertex, 4 := by
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]; rfl
        _ ≤ ∑ v : M.Vertex, M.vertexDeg v := Finset.sum_le_sum fun v _ => hdeg_ge4 v
    omega
  let r1 := c4fR1 M.toCombMap
  let r23 := c4fR23 M.toCombMap
  let bigCnt := c4fBigCnt M.toCombMap
  let ch1V (v : M.Vertex) : ℤ :=
    6 * ((M.vertexDeg v : ℤ) - 4) - ∑ d ∈ Finset.univ.filter (fun d : D => M.vertOf d = v), r1 d
  let ch1F (f : M.Face) : ℤ :=
    6 * ((M.faceDeg f : ℤ) - 4) +
    (∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f), r1 d) +
    (∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf (M.α d) = f), r23 d) -
    (∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f), r23 d)
  have hsum_neg : (∑ v : M.Vertex, ch1V v) + (∑ f : M.Face, ch1F f) = -48 := by
    have heul := M.euler_discharging_four hconn hP
    have hV1 : ∑ v : M.Vertex, ch1V v =
        (∑ v : M.Vertex, 6 * ((M.vertexDeg v : ℤ) - 4)) - ∑ d : D, r1 d := by
      simp only [ch1V, Finset.sum_sub_distrib, fiber_sum_eq_local M.vertOf r1]
    have hF1 : ∑ f : M.Face, ch1F f =
        (∑ f : M.Face, 6 * ((M.faceDeg f : ℤ) - 4)) + ∑ d : D, r1 d := by
      simp only [ch1F, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        fiber_sum_eq_local M.faceOf r1, fiber_sum_eq_local (fun d => M.faceOf (M.α d)) r23,
        fiber_sum_eq_local M.faceOf r23]
      ring
    rw [hV1, hF1]
    have h6V : ∑ v : M.Vertex, 6 * ((M.vertexDeg v : ℤ) - 4) =
        -6 * ∑ v : M.Vertex, (4 - (M.vertexDeg v : ℤ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
    have h6F : ∑ f : M.Face, 6 * ((M.faceDeg f : ℤ) - 4) =
        -6 * ∑ f : M.Face, (4 - (M.faceDeg f : ℤ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [h6V, h6F]; linarith
  have hV_nonneg : ∀ v : M.Vertex, 0 ≤ ch1V v := by
    intro v
    dsimp only [ch1V]
    by_cases hv4 : M.vertexDeg v = 4
    · have h0 : ∑ d ∈ Finset.univ.filter (fun d : D => M.vertOf d = v), r1 d = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have hdv : M.vertOf d = v := (Finset.mem_filter.mp hd).2
          dsimp only [r1, c4fR1]; rw [hdv, hv4]; simp
      rw [hv4, h0]; norm_num
    · have hv5 : 5 ≤ M.vertexDeg v := by have := hdeg_ge4 v; omega
      obtain ⟨d₀, rfl⟩ := orbitOf_surjective M.σ v
      have horb := orbit_pow_bijection_local M.σ d₀
      let k : ℕ := orbitSize M.σ (orbitOf M.σ d₀)
      have hv5' : 5 ≤ M.vertexDeg (M.vertOf d₀) := hv5
      have hk_eq : k = M.vertexDeg (M.vertOf d₀) := rfl
      have hk_pos : 0 < k := by omega
      let cyc : Fin k → D := fun i => (M.σ ^ i.1) d₀
      have hcyc_step : ∀ i : Fin k, M.σ (cyc i) = cyc ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ := fun i => by
        by_cases hlt : i.1 + 1 < k
        · dsimp only [cyc]; rw [Nat.mod_eq_of_lt hlt, ← Equiv.Perm.mul_apply, ← pow_succ']
        · have hi_last : i.1 + 1 = k := by omega
          dsimp only [cyc]; rw [hi_last, Nat.mod_self, ← Equiv.Perm.mul_apply, ← pow_succ', hi_last, horb.2.1]; simp
      let I : Finset (Fin k) := Finset.univ.filter fun i : Fin k => M.faceDeg (M.faceOf (cyc i)) = 3
      have hI_ind : ∀ i ∈ I, (⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) ∉ I := fun i hi hnxt => by
        have h1 : M.faceDeg (M.faceOf (cyc i)) = 3 := (Finset.mem_filter.mp hi).2
        have h2 : M.faceDeg (M.faceOf (cyc ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)) = 3 :=
          (Finset.mem_filter.mp hnxt).2
        rw [← hcyc_step i] at h2
        exact hnoadj3 (M.σ (cyc i)) h2 (by rw [M.faceOf_α_σ (cyc i)]; exact h1)
      have h2I : 2 * I.card ≤ k := cyclic_indep_card_le_half hk_pos I hI_ind
      have hsum_r1 : ∑ d ∈ Finset.univ.filter (fun d : D => M.vertOf d = M.vertOf d₀), r1 d =
          3 * (I.card : ℤ) := by
        have hbij : ∑ d ∈ Finset.univ.filter (fun d : D => M.vertOf d = M.vertOf d₀), r1 d =
            ∑ i : Fin k, r1 (cyc i) := by
          symm
          refine Finset.sum_bij (fun i _ => cyc i)
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (horb.2.2 _).mpr ⟨i, rfl⟩⟩)
            (fun i _ j _ h => horb.1 h)
            (fun d hd => by obtain ⟨i, hi⟩ := (horb.2.2 d).mp (Finset.mem_filter.mp hd).2; exact ⟨i, Finset.mem_univ _, hi⟩)
            (fun _ _ => rfl)
        rw [hbij]
        have hrew : ∑ i : Fin k, r1 (cyc i) = ∑ i ∈ I, (3 : ℤ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hv_i : M.vertOf (cyc i) = M.vertOf d₀ := (horb.2.2 _).mpr ⟨i, rfl⟩
          dsimp only [r1, c4fR1]; rw [hv_i]
          by_cases h3 : M.faceDeg (M.faceOf (cyc i)) = 3 <;> simp [hv5', h3]
        rw [hrew, Finset.sum_const, nsmul_eq_mul]; ring
      change 0 ≤ 6 * ((M.vertexDeg (M.vertOf d₀) : ℤ) - 4) -
        ∑ d ∈ Finset.univ.filter (fun d : D => M.vertOf d = M.vertOf d₀), r1 d
      rw [hsum_r1]; omega
  have hF_nonneg : ∀ f : M.Face, 0 ≤ ch1F f := by
    intro f
    have hf3 := hf3_ge f; have hf4 := hf4_ne f
    by_cases h3 : M.faceDeg f = 3
    · have hsend0 : ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f), r23 d = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have hdf : M.faceOf d = f := (Finset.mem_filter.mp hd).2
          dsimp only [r23, c4fR23]; rw [hdf, h3]; simp
      have hr1_eq : ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f), r1 d = 3 * (bigCnt f : ℤ) := by
        calc ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f), r1 d
            = ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f),
                if 5 ≤ M.vertexDeg (M.vertOf d) then (3 : ℤ) else 0 :=
              Finset.sum_congr rfl fun d hd => by
                have hdf : M.faceOf d = f := (Finset.mem_filter.mp hd).2
                dsimp only [r1, c4fR1]; rw [hdf, h3]; simp
          _ = ∑ _d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f ∧ 5 ≤ M.vertexDeg (M.vertOf d)), (3 : ℤ) := by
              rw [← Finset.sum_filter]; congr 1; ext d; simp [and_comm]
          _ = 3 * (bigCnt f : ℤ) := by simp [bigCnt, c4fBigCnt, mul_comm]
      have hcard_in : (Finset.univ.filter fun d : D => M.faceOf (M.α d) = f).card = 3 := by
        calc (Finset.univ.filter fun d : D => M.faceOf (M.α d) = f).card
            = (Finset.univ.filter fun d : D => M.faceOf d = f).card :=
              Finset.card_bij (fun d _ => M.α d)
                (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩)
                (fun _ _ _ _ h => M.α.injective h)
                (fun x hx => ⟨M.α x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rw [M.α_invol]; exact (Finset.mem_filter.mp hx).2⟩, M.α_invol x⟩)
          _ = 3 := h3
      have hr23_nn : ∀ d : D, 0 ≤ r23 d := fun d => by dsimp only [r23, c4fR23]; split_ifs <;> norm_num
      have hopp_ge5 : ∀ d : D, M.faceOf (M.α d) = f → 5 ≤ M.faceDeg (M.faceOf d) := fun d hd => by
        have hne3 : M.faceDeg (M.faceOf d) ≠ 3 := fun h => by
          have := hnoadj3 d h; rw [hd] at this; exact this h3
        have hge := hf3_ge (M.faceOf d); have hne4 := hf4_ne (M.faceOf d); omega
      dsimp only [ch1F]; rw [h3, hsend0, hr1_eq]
      by_cases hm2 : 2 ≤ bigCnt f
      · have hrec_nn : 0 ≤ ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf (M.α d) = f), r23 d :=
          Finset.sum_nonneg fun d _ => hr23_nn d
        omega
      · by_cases hm1 : bigCnt f = 1
        · have hrec_ge3 : 3 ≤ ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf (M.α d) = f), r23 d := by
            calc (3 : ℤ) = ∑ _d ∈ Finset.univ.filter (fun d : D => M.faceOf (M.α d) = f), (1 : ℤ) := by
                  simp [hcard_in]
              _ ≤ ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf (M.α d) = f), r23 d :=
                  Finset.sum_le_sum fun d hd => by
                    have hαf : M.faceOf (M.α d) = f := (Finset.mem_filter.mp hd).2
                    have hge5 := hopp_ge5 d hαf
                    dsimp only [r23, c4fR23]; change _ ≤ (if M.faceDeg (M.faceOf (M.α d)) = 3 then _ else _)
                    rw [hαf, h3]
                    have hm1' : c4fBigCnt M.toCombMap f = 1 := hm1
                    by_cases h6 : 6 ≤ M.faceDeg (M.faceOf d)
                    · simp [h6]
                    · have h5 : M.faceDeg (M.faceOf d) = 5 := by omega
                      simp [h5, hm1']
          omega
        · have hm0 : bigCnt f = 0 := by omega
          have hrec_ge6 : 6 ≤ ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf (M.α d) = f), r23 d := by
            calc (6 : ℤ) = ∑ _d ∈ Finset.univ.filter (fun d : D => M.faceOf (M.α d) = f), (2 : ℤ) := by
                  simp [hcard_in]
              _ ≤ ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf (M.α d) = f), r23 d :=
                  Finset.sum_le_sum fun d hd => by
                    have hαf : M.faceOf (M.α d) = f := (Finset.mem_filter.mp hd).2
                    have hge5 := hopp_ge5 d hαf
                    dsimp only [r23, c4fR23]; rw [hαf, h3]
                    have hm0' : c4fBigCnt M.toCombMap f = 0 := hm0
                    by_cases h6 : 6 ≤ M.faceDeg (M.faceOf d)
                    · simp [h6]
                    · have h5 : M.faceDeg (M.faceOf d) = 5 := by omega
                      simp [h5, hm0']
          omega
    · have hf5_ge : 5 ≤ M.faceDeg f := by omega
      have hr1_0 : ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f), r1 d = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have hdf : M.faceOf d = f := (Finset.mem_filter.mp hd).2
          dsimp only [r1, c4fR1]; rw [hdf]; simp [h3]
      have hrec0 : ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf (M.α d) = f), r23 d = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have hdf : M.faceOf (M.α d) = f := (Finset.mem_filter.mp hd).2
          dsimp only [r23, c4fR23]; rw [hdf]; simp [h3]
      by_cases h6 : 6 ≤ M.faceDeg f
      · have hsend_le : ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f), r23 d ≤ 2 * (M.faceDeg f : ℤ) := by
          calc ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f), r23 d
              ≤ ∑ _d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f), (2 : ℤ) :=
                Finset.sum_le_sum fun d _ => by dsimp only [r23, c4fR23]; split_ifs <;> norm_num
            _ = 2 * (M.faceDeg f : ℤ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; change ((M.faceDeg f : ℕ) : ℤ) * 2 = _; ring
        dsimp only [ch1F]; rw [hr1_0, hrec0]; omega
      · have hf5 : M.faceDeg f = 5 := by omega
        have hsend_le6 := fiveFace_send_le_six M hS hbr hC4 hMin hDisj f hf5
        change ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f), r23 d ≤ 6 at hsend_le6
        dsimp only [ch1F]; rw [hf5, hr1_0, hrec0]; omega
  have hsum_nn : 0 ≤ (∑ v : M.Vertex, ch1V v) + (∑ f : M.Face, ch1F f) :=
    add_nonneg (Finset.sum_nonneg fun v _ => hV_nonneg v) (Finset.sum_nonneg fun f _ => hF_nonneg f)
  linarith

/-- Helper: gluing two acyclic 2-colorings across a 1-way cut (`A` to `B` only, zero arcs `B → A`). -/
private lemma isAcyclicColoring_two_of_oneWay_cut {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (A : Finset V)
    (hcut : ∀ u v : V, D.adj u v → u ∉ A → v ∈ A → False)
    (colA colB : V → Fin 2)
    (hA : D.IsAcyclicColoringOn A 2 colA)
    (hB : D.IsAcyclicColoringOn Aᶜ 2 colB) :
    D.IsAcyclicColoring 2 (fun v => if v ∈ A then colA v else colB v) := by
  let col : V → Fin 2 := fun v => if v ∈ A then colA v else colB v
  intro i v hcyc
  let S := Finset.univ.filter fun x : V => col x = i
  -- Once a walk in `S` leaves `A` (enters `Aᶜ`), it can never re-enter `A`!
  have hstay_out : ∀ x y : V, Relation.TransGen (D.stepIn S) x y → x ∉ A → y ∉ A := fun x y h => by
    induction h with
    | single hxy => intro hx hy; exact hcut _ _ hxy.2.2 hx hy
    | tail _ hyz ih => intro hx hz; exact hcut _ _ hyz.2.2 (ih hx) hz
  by_cases hvA : v ∈ A
  · -- Every vertex on the cycle from `v` back to `v` lies in `A`!
    have hliftA : ∀ x y : V, Relation.TransGen (D.stepIn S) x y →
        (∀ w : V, (w = x ∨ Relation.TransGen (D.stepIn S) x w) →
          (w = y ∨ Relation.TransGen (D.stepIn S) w y) → w ∈ A) →
        Relation.TransGen (D.stepIn (A.filter fun z => colA z = i)) x y := by
      intro x y h
      induction h with
      | @single y hxy =>
        intro hin
        have hxA : x ∈ A := hin x (Or.inl rfl) (Or.inr (Relation.TransGen.single hxy))
        have hyA : y ∈ A := hin y (Or.inr (Relation.TransGen.single hxy)) (Or.inl rfl)
        have hx_i : colA x = i := by simpa [col, hxA] using (Finset.mem_filter.mp hxy.1).2
        have hy_i : colA y = i := by simpa [col, hyA] using (Finset.mem_filter.mp hxy.2.1).2
        exact Relation.TransGen.single
          ⟨Finset.mem_filter.mpr ⟨hxA, hx_i⟩, Finset.mem_filter.mpr ⟨hyA, hy_i⟩, hxy.2.2⟩
      | @tail y z hxy hyz ih =>
        intro hin
        have h1 := ih (fun w hxw hwy => hin w hxw (Or.inr (by
          rcases hwy with rfl | hwy
          · exact Relation.TransGen.single hyz
          · exact hwy.tail hyz)))
        have hyA : y ∈ A := hin y (Or.inr hxy) (Or.inr (Relation.TransGen.single hyz))
        have hzA : z ∈ A := hin z (Or.inr (hxy.tail hyz)) (Or.inl rfl)
        have hy_i : colA y = i := by simpa [col, hyA] using (Finset.mem_filter.mp hyz.1).2
        have hz_i : colA z = i := by simpa [col, hzA] using (Finset.mem_filter.mp hyz.2.1).2
        exact h1.tail ⟨Finset.mem_filter.mpr ⟨hyA, hy_i⟩, Finset.mem_filter.mpr ⟨hzA, hz_i⟩, hyz.2.2⟩
    exact hA i v (hliftA v v hcyc fun w _ hwv => by
      by_contra hwNotA
      rcases hwv with rfl | hwv
      · exact hwNotA hvA
      · exact hstay_out w v hwv hwNotA hvA)
  · -- Every vertex on the cycle from `v ∉ A` back to `v` lies in `Aᶜ`!
    have hliftB : ∀ x y : V, Relation.TransGen (D.stepIn S) x y →
        (∀ w : V, (w = x ∨ Relation.TransGen (D.stepIn S) x w) → w ∉ A) →
        Relation.TransGen (D.stepIn (Aᶜ.filter fun z => colB z = i)) x y := by
      intro x y h
      induction h with
      | @single y hxy =>
        intro hout
        have hxNotA : x ∉ A := hout x (Or.inl rfl)
        have hyNotA : y ∉ A := hout y (Or.inr (Relation.TransGen.single hxy))
        have hx_i : colB x = i := by simpa [col, hxNotA] using (Finset.mem_filter.mp hxy.1).2
        have hy_i : colB y = i := by simpa [col, hyNotA] using (Finset.mem_filter.mp hxy.2.1).2
        exact Relation.TransGen.single
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hxNotA, hx_i⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hyNotA, hy_i⟩, hxy.2.2⟩
      | @tail y z hxy hyz ih =>
        intro hout
        have h1 := ih hout
        have hyNotA : y ∉ A := hout y (Or.inr hxy)
        have hzNotA : z ∉ A := hout z (Or.inr (hxy.tail hyz))
        have hy_i : colB y = i := by simpa [col, hyNotA] using (Finset.mem_filter.mp hyz.1).2
        have hz_i : colB z = i := by simpa [col, hzNotA] using (Finset.mem_filter.mp hyz.2.1).2
        exact h1.tail
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hyNotA, hy_i⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hzNotA, hz_i⟩, hyz.2.2⟩
    exact hB i v (hliftB v v hcyc fun w hvw => by
      rcases hvw with rfl | hvw
      · exact hvA
      · exact hstay_out v w hvw hvA)

/-- Every minimal 3-dichromatic simple planar oriented map is connected and bridgeless! -/
private lemma minimal3Dicritical_planar_connected_bridgeless {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) [Nonempty M.Vertex]
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hMin : (toDigraph M hS).IsMinimal3Dicritical) :
    M.numComps = 1 ∧ ∀ d : D, M.faceOf d ≠ M.faceOf (M.α d) := by
  let Dm := toDigraph M hS
  have hdeg_ge4 : ∀ v : M.Vertex, 4 ≤ M.vertexDeg v := fun v => by
    have hge := Dm.isMinimal3Dicritical_deg_ge_two hMin v
    have hadd : Dm.totDeg v = Dm.outDeg v + Dm.inDeg v :=
      Dm.totDegOn_eq_add_of_oriented hMin.1 Finset.univ v
    have hdv : Dm.totDeg v = M.vertexDeg v := toDigraph_totDeg_eq_vertexDeg M hS v
    omega
  have hproper_2col : ∀ A : Finset M.Vertex, A ≠ Finset.univ →
      ∃ col : M.Vertex → Fin 2, Dm.IsAcyclicColoringOn A 2 col := fun A hne => by
    have hex : ∃ w : M.Vertex, w ∉ A := by
      by_contra hall; push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨w, hw⟩ := hex
    obtain ⟨col, hcol⟩ := hMin.2.2 w
    refine ⟨col, Dm.isAcyclicColoringOn_mono ?_ hcol⟩
    intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h => hw (h ▸ hx)
  have hconn : M.numComps = 1 := by
    obtain ⟨v₀⟩ := ‹Nonempty M.Vertex›
    obtain ⟨d₀, _⟩ := orbitOf_surjective M.σ v₀
    have hpos : 0 < M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
    by_contra hne1
    have hge2 : 2 ≤ M.numComps := by omega
    let c₀ := M.compOf d₀
    let A : Finset M.Vertex := Finset.univ.filter fun v : M.Vertex =>
      ∃ x : D, M.vertOf x = v ∧ M.compOf x = c₀
    have hA_ne : A.Nonempty := ⟨M.vertOf d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d₀, rfl, rfl⟩⟩
    obtain ⟨c₁, _, hc1_ne⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ : Finset M.Comp).card by exact hge2) c₀
    obtain ⟨d₁, hd1⟩ := M.compOf_surjective c₁
    have hA_ne_univ : A ≠ Finset.univ := fun heq => by
      have hm : M.vertOf d₁ ∈ A := heq ▸ Finset.mem_univ _
      obtain ⟨x, hxv, hxc⟩ := (Finset.mem_filter.mp hm).2
      have hrel := M.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp hxv)
      exact hc1_ne (hd1.symm.trans ((M.compOf_eq_iff.mpr hrel).symm.trans hxc))
    have hAc_ne_univ : Aᶜ ≠ Finset.univ := fun heq => by
      obtain ⟨v, hv⟩ := hA_ne
      exact Finset.mem_compl.mp (heq ▸ Finset.mem_univ v) hv
    obtain ⟨colA, hcolA⟩ := hproper_2col A hA_ne_univ
    obtain ⟨colB, hcolB⟩ := hproper_2col Aᶜ hAc_ne_univ
    have hcut : ∀ u v : M.Vertex, Dm.adj u v → u ∉ A → v ∈ A → False := fun u v ⟨e, hs, ht⟩ hu hv => by
      obtain ⟨x, hxv, hxc⟩ := (Finset.mem_filter.mp hv).2
      have hrel1 := M.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp (ht.trans hxv.symm))
      have hcomp_e : M.compOf e.1 = c₀ := (M.compOf_α e.1).symm.trans ((M.compOf_eq_iff.mpr hrel1).trans hxc)
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, hs, hcomp_e⟩)
    exact hMin.2.1 ⟨_, isAcyclicColoring_two_of_oneWay_cut A hcut colA colB hcolA hcolB⟩
  refine ⟨hconn, fun d₀ hsame => ?_⟩
  let M' := M.toCombMap.deleteEdge d₀
  let D' := {d : D // d ≠ d₀ ∧ d ≠ M.α d₀}
  have hnot_fix : ∀ x : D, M.σ x ≠ x := fun x hfix => by
    have h1 : M.vertexDeg (M.vertOf x) = 1 := by
      have hsub : Finset.univ.filter (fun y => orbitOf M.σ y = orbitOf M.σ x) = {x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.σ x y).mp (orbitOf_eq_iff.mp h.symm)
          rw [← hn]; clear hn h y
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
        · rintro rfl; rfl
      change (Finset.univ.filter fun y => orbitOf M.σ y = orbitOf M.σ x).card = 1
      rw [hsub]; simp
    have := hdeg_ge4 (M.vertOf x); omega
  have hnot_swap : ¬ (M.σ d₀ = M.α d₀ ∧ M.σ (M.α d₀) = d₀) := fun h =>
    hS.1 d₀ (by rw [← h.1]; exact (M.vertOf_σ d₀).symm)
  have hV_eq : M'.numVertices = M.numVertices := by
    have hv := numOrbits_spliceOutPair M.σ (M.α_ne d₀).symm
    change (M.numVertices : ℤ) - (M'.numVertices : ℤ) = _ at hv
    have h1 := hnot_fix d₀; have h2 := hnot_fix (M.α d₀)
    split_ifs at hv with hA hB
    · exact absurd hA.1 h1
    · rcases hB with hb | hb | hb
      · exact absurd hb.1 h1
      · exact absurd hb.2 h2
      · exact absurd hb hnot_swap
    · omega
  have hC'_eq2 : M'.numComps = 2 := by
    have hvc := planar_deleteEdge_sameFace_vc_drop M.toCombMap hP d₀ hsame
    change (M'.numVertices : ℤ) - (M'.numComps : ℤ) = (M.numVertices : ℤ) - (M.numComps : ℤ) - 1 at hvc
    omega
  obtain ⟨c₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < M'.numComps)
  have hC'_gt1 : 1 < (Finset.univ : Finset M'.Comp).card := by change 1 < M'.numComps; omega
  obtain ⟨c₁, _, hc1_ne⟩ := Finset.exists_mem_ne hC'_gt1 c₀
  obtain ⟨x₀, hx0⟩ := M'.compOf_surjective c₀
  obtain ⟨x₁, hx1⟩ := M'.compOf_surjective c₁
  let A : Finset M.Vertex := Finset.univ.filter fun v : M.Vertex =>
    ∃ x : D', M.vertOf x.1 = v ∧ M'.compOf x = c₀
  have hsame_comp : ∀ x y : D', M.vertOf x.1 = M.vertOf y.1 → M'.compOf x = M'.compOf y := fun x y h =>
    M'.compOf_eq_iff.mpr (M'.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp ((M.toCombMap.deleteEdge_vertOf_eq_iff d₀ x y).mpr h)))
  have hA_ne : A.Nonempty := ⟨M.vertOf x₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀, rfl, hx0⟩⟩
  have hA_ne_univ : A ≠ Finset.univ := fun heq => by
    obtain ⟨y, hyv, hyc⟩ := (Finset.mem_filter.mp (heq ▸ Finset.mem_univ (M.vertOf x₁.1))).2
    exact hc1_ne (hx1.symm.trans ((hsame_comp x₁ y hyv.symm).trans hyc))
  have hAc_ne_univ : Aᶜ ≠ Finset.univ := fun heq => by
    obtain ⟨v, hv⟩ := hA_ne
    exact Finset.mem_compl.mp (heq ▸ Finset.mem_univ v) hv
  have hnon_bridge : ∀ e : M.FwdDarts, e.1 ≠ d₀ → e.1 ≠ M.α d₀ →
      (M.src e ∈ A ↔ M.tgt e ∈ A) := fun e h1 h2 => by
    let xe : D' := ⟨e.1, h1, h2⟩
    have hα_comp : M'.compOf xe = M'.compOf (M'.α xe) := (M'.compOf_α xe).symm
    constructor <;> intro h
    · obtain ⟨y, hyv, hyc⟩ := (Finset.mem_filter.mp h).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, M'.α xe, rfl, ?_⟩
      exact hα_comp.symm.trans ((hsame_comp xe y hyv.symm).trans hyc)
    · obtain ⟨y, hyv, hyc⟩ := (Finset.mem_filter.mp h).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, xe, rfl, ?_⟩
      exact hα_comp.trans ((hsame_comp (M'.α xe) y hyv.symm).trans hyc)
  obtain ⟨colA, hcolA⟩ := hproper_2col A hA_ne_univ
  obtain ⟨colB, hcolB⟩ := hproper_2col Aᶜ hAc_ne_univ
  let e₀ : M.FwdDarts :=
    if h : M.dir d₀ = true then ⟨d₀, h⟩
    else ⟨M.α d₀, by rw [M.dir_α, Bool.eq_false_iff.mpr h]; rfl⟩
  have he₀_unique : ∀ e : M.FwdDarts, (e.1 = d₀ ∨ e.1 = M.α d₀) → e = e₀ := fun e hor => by
    dsimp only [e₀]
    by_cases h : M.dir d₀ = true
    · rw [dite_eq_left h]
      rcases hor with heq | heq
      · exact Subtype.ext heq
      · exfalso; have := e.2; rw [heq, M.dir_α, h] at this; exact Bool.noConfusion this
    · rw [dite_eq_right h]
      rcases hor with heq | heq
      · exfalso; exact h (heq ▸ e.2)
      · exact Subtype.ext heq
  by_cases hsrcA : M.src e₀ ∈ A
  · have hcut : ∀ u v : M.Vertex, Dm.adj u v → u ∉ A → v ∈ A → False := fun u v ⟨e, hs, ht⟩ hu hv => by
      by_cases hbr_e : e.1 = d₀ ∨ e.1 = M.α d₀
      · have heq := he₀_unique e hbr_e; rw [heq] at hs; exact hu (hs ▸ hsrcA)
      · push Not at hbr_e
        exact hu (hs ▸ (hnon_bridge e hbr_e.1 hbr_e.2).mpr (ht.symm ▸ hv))
    exact hMin.2.1 ⟨_, isAcyclicColoring_two_of_oneWay_cut A hcut colA colB hcolA hcolB⟩
  · have hcut : ∀ u v : M.Vertex, Dm.adj u v → u ∉ Aᶜ → v ∈ Aᶜ → False := fun u v ⟨e, hs, ht⟩ hu hv => by
      have huA : u ∈ A := by simpa using hu
      have hvNotA : v ∉ A := Finset.mem_compl.mp hv
      by_cases hbr_e : e.1 = d₀ ∨ e.1 = M.α d₀
      · have heq := he₀_unique e hbr_e; rw [heq] at hs; exact hsrcA (hs.symm ▸ huA)
      · push Not at hbr_e
        exact hvNotA (ht ▸ (hnon_bridge e hbr_e.1 hbr_e.2).mp (hs.symm ▸ huA))
    have hcolA' : Dm.IsAcyclicColoringOn (Aᶜ)ᶜ 2 colA := by simpa using hcolA
    exact hMin.2.1 ⟨_, isAcyclicColoring_two_of_oneWay_cut Aᶜ hcut colB colA hcolB hcolA'⟩

/-- **Theorem A.3 (`c4Free_planar_vertexDisjoint_dirC3_vecChi_le_two`, Zero 4CT, Zero Borodin):**
Every `C₄`-free simple planar orientation `M` whose directed `C₃`'s are pairwise vertex-disjoint
(distance `≥ 1` — arbitrarily many arcs between directed `C₃`'s allowed!) has an integral
acyclic 2-coloring `∃ col : M.Vertex → Fin 2, (toDigraph M hS).IsAcyclicColoring 2 col`! -/
theorem c4Free_planar_vertexDisjoint_dirC3_vecChi_le_two {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hC4 : IsC4FreeMap M.toCombMap)
    (hDisj : HasVertexDisjointDirC3 (toDigraph M hS)) :
    ∃ col : M.Vertex → Fin 2, (toDigraph M hS).IsAcyclicColoring 2 col := by
  let Dm := toDigraph M hS
  by_contra hno
  have hex_bad : ∃ k : ℕ, ∃ S : Finset M.Vertex, S.card = k ∧
      ¬ ∃ col : M.Vertex → Fin 2, Dm.IsAcyclicColoringOn S 2 col :=
    ⟨Fintype.card M.Vertex, Finset.univ, Finset.card_univ, hno⟩
  obtain ⟨S, hScard, hS_bad⟩ := Nat.find_spec hex_bad
  have hS_min : ∀ T : Finset M.Vertex, T.card < S.card →
      ∃ col : M.Vertex → Fin 2, Dm.IsAcyclicColoringOn T 2 col := fun T hlt => by
    by_contra hT; exact Nat.find_min hex_bad (hScard ▸ hlt) ⟨T, rfl, hT⟩
  let D_S : Digraph {v : M.Vertex // v ∈ S} :=
    { adj := fun x y => Dm.adj x.1 y.1
      loopless := fun x => Dm.loopless x.1 }
  have hD_S_min : D_S.IsMinimal3Dicritical := by
    refine ⟨fun x y h1 h2 => toDigraph_isOriented M hS x.1 y.1 h1 h2, ?_, ?_⟩
    · rintro ⟨colS, hcolS⟩
      apply hS_bad
      refine ⟨fun v => if h : v ∈ S then colS ⟨v, h⟩ else 0, fun i v hcyc => ?_⟩
      have hlift : ∀ x y : M.Vertex,
          Relation.TransGen (Dm.stepIn (S.filter fun z => (if h : z ∈ S then colS ⟨z, h⟩ else 0) = i)) x y →
          ∀ (hx : x ∈ S) (hy : y ∈ S),
          Relation.TransGen (D_S.stepIn (Finset.univ.filter fun z => colS z = i)) ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y h
        induction h with
        | single hxy =>
          intro hx hy
          have hxi : colS ⟨x, hx⟩ = i := by simpa [hx] using (Finset.mem_filter.mp hxy.1).2
          have hyi : colS ⟨_, hy⟩ = i := by simpa [hy] using (Finset.mem_filter.mp hxy.2.1).2
          exact Relation.TransGen.single ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩, hxy.2.2⟩
        | @tail b c hxb hbc ih =>
          intro hx hc
          have hb : b ∈ S := (Finset.mem_filter.mp hbc.1).1
          have hbi : colS ⟨b, hb⟩ = i := by simpa [hb] using (Finset.mem_filter.mp hbc.1).2
          have hci : colS ⟨c, hc⟩ = i := by simpa [hc] using (Finset.mem_filter.mp hbc.2.1).2
          exact (ih hx hb).tail ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩, hbc.2.2⟩
      have hvS : v ∈ S := by
        cases hcyc with
        | single h => exact (Finset.mem_filter.mp h.1).1
        | tail _ h => exact (Finset.mem_filter.mp h.2.1).1
      exact hcolS i ⟨v, hvS⟩ (hlift v v hcyc hvS hvS)
    · intro x
      have hlt : (S.erase x.1).card < S.card := Finset.card_erase_lt_of_mem x.2
      obtain ⟨col, hcol⟩ := hS_min (S.erase x.1) hlt
      refine ⟨fun y => col y.1, fun i y hcyc => ?_⟩
      have hlift : ∀ {A₁ : Finset {v : M.Vertex // v ∈ S}},
          (∀ z ∈ A₁, z ≠ x ∧ col z.1 = i) →
          ∀ a b : {v : M.Vertex // v ∈ S},
          Relation.TransGen (D_S.stepIn A₁) a b →
          Relation.TransGen (Dm.stepIn ((S.erase x.1).filter fun z => col z = i)) a.1 b.1 := by
        intro A₁ hA₁ a b h
        induction h with
        | @single b hab =>
          have h1 := hA₁ a hab.1; have h2 := hA₁ b hab.2.1
          exact Relation.TransGen.single
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq => h1.1 (Subtype.ext heq), a.2⟩, h1.2⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq => h2.1 (Subtype.ext heq), b.2⟩, h2.2⟩,
             hab.2.2⟩
        | @tail b c _ hbc ih =>
          have h1 := hA₁ b hbc.1; have h2 := hA₁ c hbc.2.1
          exact ih.tail
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq => h1.1 (Subtype.ext heq), b.2⟩, h1.2⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq => h2.1 (Subtype.ext heq), c.2⟩, h2.2⟩,
             hbc.2.2⟩
      exact hcol i y.1 (hlift (fun z hz => by
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hz
        exact hz) y y hcyc)
  have hS_has_edge : ∀ v ∈ S, ∃ w ∈ S, Dm.adj v w := fun v hv => by
    have hge : 2 ≤ (D_S.outNbrs ⟨v, hv⟩).card := (D_S.isMinimal3Dicritical_deg_ge_two hD_S_min ⟨v, hv⟩).1
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (D_S.outNbrs ⟨v, hv⟩).card)
    exact ⟨w.1, w.2, (D_S.mem_outNbrsOn.mp hw).2⟩
  let keep : M.FwdDarts → Prop := fun e => M.src e ∈ S ∧ M.tgt e ∈ S
  obtain ⟨S', M_S, hPS, hSS, hdirS, hαS, hveqS, hkeepS, hS'_α⟩ :=
    exists_submap_of_edgePred_local M keep hP hS
  have hvert_in_S : ∀ x : {d : D // d ∈ S'}, M.vertOf x.1 ∈ S := fun x => by
    by_cases hdx : M.dir x.1 = true
    · exact ((hkeepS ⟨x.1, hdx⟩).mp x.2).1
    · have hαx : M.dir (M.α x.1) = true := by rw [M.dir_α, Bool.eq_false_iff.mpr hdx]; rfl
      have ht := ((hkeepS ⟨M.α x.1, hαx⟩).mp (hS'_α x.1 x.2)).2
      simpa [OrientedCombMap.tgt, M.α_invol] using ht
  have hex_dart_of_S : ∀ v ∈ S, ∃ x : {d : D // d ∈ S'}, M.vertOf x.1 = v := fun v hv => by
    obtain ⟨w, hwS, e, hes, het⟩ := hS_has_edge v hv
    exact ⟨⟨e.1, (hkeepS e).mpr ⟨hes.symm ▸ hv, het.symm ▸ hwS⟩⟩, hes⟩
  let toS : M_S.Vertex → {v : M.Vertex // v ∈ S} := fun v =>
    ⟨M.vertOf (orbitOf_surjective M_S.σ v).choose.1, hvert_in_S _⟩
  let ofS : {v : M.Vertex // v ∈ S} → M_S.Vertex := fun v =>
    M_S.vertOf (hex_dart_of_S v.1 v.2).choose
  have htoS_vert : ∀ x : {d : D // d ∈ S'}, (toS (M_S.vertOf x)).1 = M.vertOf x.1 := fun x =>
    (hveqS _ x).mp (orbitOf_surjective M_S.σ (M_S.vertOf x)).choose_spec
  let eqvS : M_S.Vertex ≃ {v : M.Vertex // v ∈ S} :=
    { toFun := toS
      invFun := ofS
      left_inv := fun v => by
        obtain ⟨x, rfl⟩ := orbitOf_surjective M_S.σ v
        dsimp only [ofS]
        have hx : M_S.vertOf (hex_dart_of_S (toS (M_S.vertOf x)).1 (toS (M_S.vertOf x)).2).choose = M_S.vertOf x :=
          (hveqS _ x).mpr
            ((hex_dart_of_S (toS (M_S.vertOf x)).1 (toS (M_S.vertOf x)).2).choose_spec.trans (htoS_vert x))
        exact hx
      right_inv := fun v => Subtype.ext ((htoS_vert _).trans (hex_dart_of_S v.1 v.2).choose_spec) }
  let DmS := toDigraph M_S hSS
  have hadj_eqv : ∀ u v : M_S.Vertex, DmS.adj u v ↔ D_S.adj (eqvS u) (eqvS v) := fun u v => by
    constructor
    · rintro ⟨e, hs, ht⟩
      change M_S.vertOf e.1 = u at hs
      change M_S.vertOf (M_S.α e.1) = v at ht
      refine ⟨⟨e.1.1, by rw [← hdirS]; exact e.2⟩, ?_, ?_⟩
      · change M.vertOf e.1.1 = (toS u).1; rw [← hs, htoS_vert]
      · change M.vertOf (M.α e.1.1) = (toS v).1; rw [← hαS e.1, ← ht, htoS_vert]
    · rintro ⟨e, hs, ht⟩
      have heS' : e.1 ∈ S' := (hkeepS e).mpr ⟨hs.symm ▸ (eqvS u).2, ht.symm ▸ (eqvS v).2⟩
      refine ⟨⟨⟨e.1, heS'⟩, by rw [hdirS]; exact e.2⟩, ?_, ?_⟩
      · apply eqvS.injective; apply Subtype.ext; exact (htoS_vert _).trans hs
      · apply eqvS.injective; apply Subtype.ext
        change (toS (M_S.vertOf (M_S.α ⟨e.1, heS'⟩))).1 = (eqvS v).1
        rw [htoS_vert, hαS]; exact ht
  have hDmS_min : DmS.IsMinimal3Dicritical := by
    refine ⟨toDigraph_isOriented M_S hSS, ?_, ?_⟩
    · rintro ⟨col, hcol⟩
      exact hD_S_min.2.1 ⟨col ∘ eqvS.symm, isAcyclicColoring_of_equiv eqvS.symm
        (fun x y => by simpa [Equiv.apply_symm_apply] using (hadj_eqv (eqvS.symm x) (eqvS.symm y)).symm) hcol⟩
    · intro v
      obtain ⟨col, hcol⟩ := hD_S_min.2.2 (eqvS v)
      refine ⟨col ∘ eqvS, fun i u hcyc => ?_⟩
      have hlift : ∀ {A₁ : Finset M_S.Vertex} {B₁ : Finset {v : M.Vertex // v ∈ S}},
          (∀ z ∈ A₁, eqvS z ∈ B₁) →
          ∀ x y : M_S.Vertex,
          Relation.TransGen (DmS.stepIn A₁) x y →
          Relation.TransGen (D_S.stepIn B₁) (eqvS x) (eqvS y) := by
        intro A₁ B₁ hAB x y h
        induction h with
        | @single y hxy =>
          exact Relation.TransGen.single ⟨hAB x hxy.1, hAB y hxy.2.1, (hadj_eqv _ _).mp hxy.2.2⟩
        | @tail b c _ hbc ih =>
          exact ih.tail ⟨hAB b hbc.1, hAB c hbc.2.1, (hadj_eqv _ _).mp hbc.2.2⟩
      refine hcol i (eqvS u) (hlift ?_ u u hcyc)
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Function.comp_apply] at hz ⊢
      exact ⟨fun heq => hz.1 (eqvS.injective heq), hz.2⟩
  have hC4S : IsC4FreeMap M_S.toCombMap := by
    intro v1 v2 v3 v4 h12 h13 h14 h23 h24 h34 a12 a23 a34 a41
    have hadjM : ∀ x y : M_S.Vertex, M_S.toSimpleGraph.Adj x y → M.toSimpleGraph.Adj (eqvS x).1 (eqvS y).1 := fun x y h => by
      obtain ⟨d, hdx, hdy⟩ := (M_S.toSimpleGraph_adj_iff_of_simple hSS).mp h
      exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr
        ⟨d.1, (htoS_vert d).symm.trans (congrArg (fun z => (toS z).1) hdx),
         by rw [← hαS d]; exact (htoS_vert (M_S.α d)).symm.trans (congrArg (fun z => (toS z).1) hdy)⟩
    have hneM : ∀ x y : M_S.Vertex, x ≠ y → (eqvS x).1 ≠ (eqvS y).1 := fun x y h heq =>
      h (eqvS.injective (Subtype.ext heq))
    exact hC4 _ _ _ _ (hneM _ _ h12) (hneM _ _ h13) (hneM _ _ h14) (hneM _ _ h23) (hneM _ _ h24) (hneM _ _ h34)
      (hadjM _ _ a12) (hadjM _ _ a23) (hadjM _ _ a34) (hadjM _ _ a41)
  have hDisjS : HasVertexDisjointDirC3 DmS := fun a b₁ c₁ b₂ c₂ h1 h2 h3 g1 g2 g3 => by
    have h := hDisj (eqvS a).1 (eqvS b₁).1 (eqvS c₁).1 (eqvS b₂).1 (eqvS c₂).1
      ((hadj_eqv _ _).mp h1) ((hadj_eqv _ _).mp h2) ((hadj_eqv _ _).mp h3)
      ((hadj_eqv _ _).mp g1) ((hadj_eqv _ _).mp g2) ((hadj_eqv _ _).mp g3)
    ext x
    have hx := Finset.ext_iff.mp h (eqvS x).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    constructor <;> intro hm
    · rcases hx.mp (by rcases hm with rfl | rfl | rfl <;> simp) with h' | h' | h'
      · exact Or.inl (eqvS.injective (Subtype.ext h'))
      · exact Or.inr (Or.inl (eqvS.injective (Subtype.ext h')))
      · exact Or.inr (Or.inr (eqvS.injective (Subtype.ext h')))
    · rcases hx.mpr (by rcases hm with rfl | rfl | rfl <;> simp) with h' | h' | h'
      · exact Or.inl (eqvS.injective (Subtype.ext h'))
      · exact Or.inr (Or.inl (eqvS.injective (Subtype.ext h')))
      · exact Or.inr (Or.inr (eqvS.injective (Subtype.ext h')))
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hS_bad ⟨fun _ => 0, fun i v hcyc => by
      cases hcyc with
      | single h => rw [hemp] at h; exact Finset.notMem_empty _ (Finset.mem_filter.mp h.1).1
      | tail _ h => rw [hemp] at h; exact Finset.notMem_empty _ (Finset.mem_filter.mp h.1).1⟩
  have : Nonempty M_S.Vertex := ⟨eqvS.symm ⟨hS_ne.choose, hS_ne.choose_spec⟩⟩
  obtain ⟨hconnS, hbrS⟩ := minimal3Dicritical_planar_connected_bridgeless M_S hPS hSS hDmS_min
  exact c4Free_minimal3Dicritical_contradiction M_S hconnS hPS hSS hbrS hC4S hDmS_min hDisjS

/-- **Theorem A.3 `ES-QK` Export (`c4Free_planar_vertexDisjoint_dirC3_es_qk`, Digons Allowed!):**
For ANY finite nonempty sink-free digraph `H` (arbitrary digons and unbounded degrees allowed!)
whose asymmetric part `H.asym` is isomorphic to `toDigraph M hS` for a `C₄`-free simple planar
orientation `M` with pairwise vertex-disjoint directed `C₃`'s, ALL EIGHT `ES-QK` half-bounds
(including weighted half-weight quasi-kernels) hold unconditionally! -/
theorem c4Free_planar_vertexDisjoint_dirC3_es_qk {V D : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype D] [DecidableEq D]
    (H : Digraph V) (hsf : H.IsSinkFree)
    (M : OrientedCombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hC4 : IsC4FreeMap M.toCombMap)
    (hDisj : HasVertexDisjointDirC3 (toDigraph M hS))
    (e : V ≃ M.Vertex)
    (hadj : ∀ u v : V, H.asym.adj u v ↔ (toDigraph M hS).adj (e u) (e v)) :
    have : Nonempty (DATG.Core.DPCG.QKSet (DATG.Core.Bridges.hrToDPCG H) 2) :=
      DATG.Core.Bridges.nonempty_qkSet_two (DATG.Core.Bridges.hrToDPCG H)
    H.asym.HasFracAcyclicCover 2 ∧
    (DATG.Core.Bridges.hrToCov H).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (DATG.Core.Bridges.hrToCov H).gammaCov ∧
    (1 / 2 : ℝ) ≤ DATG.Core.DPCG.gammaCov (DATG.Core.Bridges.hrToDPCG H) 2 ∧
    DATG.Core.DPCG.vQK (DATG.Core.Bridges.hrToDPCG H) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (DATG.Core.Bridges.hrToCov H).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, H.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, H.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨col, hcol⟩ := c4Free_planar_vertexDisjoint_dirC3_vecChi_le_two M hP hS hC4 hDisj
  exact es_qk_full_of_asym_two_dicoloring H hsf ⟨col ∘ e, isAcyclicColoring_of_equiv e hadj hcol⟩

end VertexDisjointDirC3

end DATG.Targets.NL.HereditaryAndC4Free
