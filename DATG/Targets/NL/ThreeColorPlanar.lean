/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.PlanarDuality
import DATG.Core.DirectedTreewidth
import DATG.Core.SpectralGap
import DATG.Core.IndependentSets
import Mathlib.Tactic

/-!
# DATG.Targets.NL.ThreeColorPlanar — General Planar Palette Bounds & Hoffman Spectral Theorems

Lean 4.35 certification of **Helium B6 Theorem 2.1** and its Astra #121 §4.3 generalizations:

1. **General Planar `m`-Color Palette Bound (`planar_mColor_palette_weighted_bound`,
   `planar_mColor_palette_vecChiF_le`):**
   For every simple planar oriented combinatorial map `M` properly colored with `m ≥ 2` colors in
   which every bichromatic simple directed cycle has length `≥ g ≥ 1`, and every nonnegative vertex
   weight `w` of total `W`, there is an induced DAG of weight at least
   `((m - 1) - 3 / g) / C(m, 2) * W` (no connectedness hypothesis required!).
2. **Componentwise Unconditional Specializations (`_uncond`) & Legacy Wrappers:**
   - `(m, g) = (3, 4)`: `threeColorable_planar_vecChiF_le_twelve_fifths_uncond` (`vecChiF ≤ 12 / 5`).
   - `(m, g) = (3, 6)`: `threeColorable_planar_noBichromC4_vecChiF_le_two_uncond` (`vecChiF ≤ 2`).
   - `(m, g) = (4, 6)`: `fourColorable_planar_noBichromC4_vecChiF_le_twelve_fifths` (`vecChiF ≤ 12 / 5`).
   - `fourColorable_planar_extremal_mass_barrier_uncond` (almost-3-colorable mass barrier).
   - Backward-compatible wrappers retaining `_hconn : M.numComps = 1` for downstream callers.
3. **Weighted Planar Hoffman & Triangle-Free Subcubic Spectral Bounds:**
   - `weighted_hoffman_minEig_le_of_coloring`: `μ_min(D⁻¹/² W D⁻¹/²) ≤ -1 / (c - 1)` for every
     `c`-colorable (`c ≥ 2`) real symmetric weight matrix `W` with positive row sums.
   - `planar_weighted_normAdj_minEig_le_neg_quarter`: `μ_min(D⁻¹/² W D⁻¹/²) ≤ -1 / 4` for every
     nonempty simple planar combinatorial map via algebraic Heawood 5-coloring.
   - `triangleFree_subcubic_regular_minEig_le`: `λ_min(A_G) ≤ -(5 / 9) * d` for every nonempty
     triangle-free `d`-regular simple graph with `1 ≤ d ≤ 3` via Staton's `5 / 14` + Hoffman.
-/

namespace DATG.Targets.NL.ThreeColorPlanar

open DATG.Core.PlanarDuality
open DATG.Core.HoleRotation
open DATG.Core.DirectedTreewidth
open DATG.Core
open scoped BigOperators Classical Matrix

/-! ## Section 1: Map-to-Digraph Bridge & Simple Planar Edge Density -/

section MapBridge

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The finite simple oriented digraph induced by a simple oriented combinatorial map `M`
(delegated to `DATG.Core.PlanarDuality.OrientedCombMap.toDigraph`). -/
abbrev toDigraph (M : OrientedCombMap D) (hS : M.IsSimpleMap) : Digraph M.Vertex :=
  OrientedCombMap.toDigraph M hS

/-- Every simple oriented combinatorial map induces an oriented (digon-free) digraph. -/
lemma toDigraph_isOriented (M : OrientedCombMap D) (hS : M.IsSimpleMap) :
    (toDigraph M hS).IsOriented :=
  OrientedCombMap.toDigraph_isOriented M hS

/-- Component restriction preserves `vertOf` equality. -/
private lemma compSub_vertOf_eq_iff (M : CombMap D) (c : M.Comp)
    (x y : {d : D // M.compOf d = c}) :
    (M.compSub c).vertOf x = (M.compSub c).vertOf y ↔ M.vertOf x.1 = M.vertOf y.1 :=
  M.compSub_vertOf_eq_iff c x y

/-- Component restriction preserves simplicity. -/
private lemma isSimpleMap_compSub {M : CombMap D} (hS : M.IsSimpleMap) (c : M.Comp) :
    (M.compSub c).IsSimpleMap :=
  M.isSimpleMap_compSub hS c

/-- **Global Simple Planar Edge Bound (`E ≤ 3 * V`):**
Delegated to `DATG.Core.PlanarDuality.CombMap.simple_planar_numEdges_le_three_mul`. -/
theorem simple_planar_numEdges_le_three_mul.{u} :
    ∀ {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.IsPlanarMap → M.IsSimpleMap → M.numEdges ≤ 3 * M.numVertices :=
  CombMap.simple_planar_numEdges_le_three_mul

/-- Component restriction of an `OrientedCombMap`
(delegated to `DATG.Core.PlanarDuality.OrientedCombMap.compSubOriented`). -/
abbrev compSubOriented (M : OrientedCombMap D) (c : M.Comp) :
    OrientedCombMap {d : D // M.compOf d = c} :=
  OrientedCombMap.compSubOriented M c

/-- Iterative edge filtering preserving planarity, simplicity, orientation, and vertex identity. -/
private lemma exists_submap_of_edgePred.{u} :
    ∀ {D : Type u} [Fintype D] [DecidableEq D] (M : OrientedCombMap D)
      (keep : M.FwdDarts → Prop),
      M.IsPlanarMap → M.IsSimpleMap →
      ∃ (S : Finset D) (M' : OrientedCombMap {d : D // d ∈ S}),
        M'.IsPlanarMap ∧ M'.IsSimpleMap ∧
        (∀ x : {d : D // d ∈ S}, M'.dir x = M.dir x.1) ∧
        (∀ x : {d : D // d ∈ S}, (M'.α x).1 = M.α x.1) ∧
        (∀ x y : {d : D // d ∈ S}, M'.vertOf x = M'.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1) ∧
        (∀ e : M.FwdDarts, e.1 ∈ S ↔ keep e) ∧
        (∀ d ∈ S, M.α d ∈ S) := by
  suffices h : ∀ (k : ℕ) {D : Type u} [Fintype D] [DecidableEq D] (M : OrientedCombMap D)
      (keep : M.FwdDarts → Prop),
      (Finset.univ.filter fun e : M.FwdDarts => ¬ keep e).card = k →
      M.IsPlanarMap → M.IsSimpleMap →
      ∃ (S : Finset D) (M' : OrientedCombMap {d : D // d ∈ S}),
        M'.IsPlanarMap ∧ M'.IsSimpleMap ∧
        (∀ x : {d : D // d ∈ S}, M'.dir x = M.dir x.1) ∧
        (∀ x : {d : D // d ∈ S}, (M'.α x).1 = M.α x.1) ∧
        (∀ x y : {d : D // d ∈ S}, M'.vertOf x = M'.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1) ∧
        (∀ e : M.FwdDarts, e.1 ∈ S ↔ keep e) ∧
        (∀ d ∈ S, M.α d ∈ S) by
    intro D _ _ M keep hP hS
    exact h _ M keep rfl hP hS
  intro k
  induction k with
  | zero =>
    intro D _ _ M keep hk hP hS
    have hall : ∀ e : M.FwdDarts, keep e := by
      intro e
      by_contra hnot
      have hpos : 0 < (Finset.univ.filter fun e' : M.FwdDarts => ¬ keep e').card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
      omega
    let eqv : {d : D // d ∈ (Finset.univ : Finset D)} ≃ D := Equiv.subtypeUnivEquiv Finset.mem_univ
    let M' : OrientedCombMap {d : D // d ∈ (Finset.univ : Finset D)} :=
      { α := eqv.trans (M.α.trans eqv.symm)
        σ := eqv.trans (M.σ.trans eqv.symm)
        α_invol := fun x => Subtype.ext (M.α_invol x.1)
        α_ne := fun x h => M.α_ne x.1 (congrArg Subtype.val h)
        dir := fun x => M.dir x.1
        dir_α := fun x => M.dir_α x.1 }
    have hV : M'.numVertices = M.numVertices := by
      unfold CombMap.numVertices
      have hconj : M'.σ = eqv.symm.symm.trans (M.σ.trans eqv.symm) := rfl
      exact numOrbits_conj_equiv eqv.symm M.σ
    have hE : M'.numEdges = M.numEdges := by
      unfold CombMap.numEdges
      exact numOrbits_conj_equiv eqv.symm M.α
    have hφ : M'.φ = eqv.symm.symm.trans (M.φ.trans eqv.symm) := by
      ext x; rfl
    have hF : M'.numFaces = M.numFaces := by
      unfold CombMap.numFaces; rw [hφ]; exact numOrbits_conj_equiv eqv.symm M.φ
    have hC : M'.numComps = M.numComps := by
      unfold CombMap.numComps
      refine Fintype.card_congr
        { toFun := Quotient.lift (fun x => M.compOf x.1) fun x y hrel =>
            M.compOf_eq_iff.mpr (by
              induction hrel with
              | rel u v huv => rcases huv with rfl | rfl; exact M.compRel_σ _; exact M.compRel_α _
              | refl u => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          invFun := Quotient.lift (fun d => M'.compOf ⟨d, Finset.mem_univ d⟩) fun d₁ d₂ hrel =>
            M'.compOf_eq_iff.mpr (by
              induction hrel with
              | rel u v huv => rcases huv with rfl | rfl; exact M'.compRel_σ _; exact M'.compRel_α _
              | refl u => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          left_inv := fun c => by obtain ⟨x, rfl⟩ := M'.compOf_surjective c; rfl
          right_inv := fun c => by obtain ⟨d, rfl⟩ := M.compOf_surjective c; rfl }
    have hP' : M'.IsPlanarMap := by
      unfold CombMap.IsPlanarMap CombMap.eulerChar at hP ⊢
      rw [hV, hE, hF, hC]; exact hP
    have hveq : ∀ x y : {d : D // d ∈ (Finset.univ : Finset D)},
        M'.vertOf x = M'.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1 := fun x y => by
      simp only [CombMap.vertOf, orbitOf_eq_iff]
      exact CombMap.restrictSub_sameCycle_iff M.σ M'.σ (fun _ => rfl) x y
    have hS' : M'.IsSimpleMap :=
      ⟨fun x h => hS.1 x.1 ((hveq x (M'.α x)).mp h),
       fun x y h1 h2 => Subtype.ext (hS.2 x.1 y.1 ((hveq x y).mp h1) ((hveq (M'.α x) (M'.α y)).mp h2))⟩
    exact ⟨Finset.univ, M', hP', hS', fun _ => rfl, fun _ => rfl, hveq,
      fun e => by simp [hall e], fun _ _ => Finset.mem_univ _⟩
  | succ k ih =>
    intro D _ _ M keep hk hP hS
    have hne : (Finset.univ.filter fun e : M.FwdDarts => ¬ keep e).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀⟩ := hne
    have hnot₀ : ¬ keep e₀ := (Finset.mem_filter.mp he₀).2
    let M₁ := M.deleteEdge e₀.1
    let keep₁ : M₁.FwdDarts → Prop := fun e => keep ⟨e.1.1, e.2⟩
    have hcard₁ : (Finset.univ.filter fun e : M₁.FwdDarts => ¬ keep₁ e).card = k := by
      have hbij : (Finset.univ.filter fun e : M₁.FwdDarts => ¬ keep₁ e).card =
          ((Finset.univ.filter fun e : M.FwdDarts => ¬ keep e).erase e₀).card := by
        refine Finset.card_bij (fun e _ => (⟨e.1.1, e.2⟩ : M.FwdDarts))
          (fun e he => Finset.mem_erase.mpr
            ⟨fun heq => e.1.2.1 (congrArg Subtype.val heq),
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩⟩)
          (fun e₁ _ e₂ _ heq => Subtype.ext (Subtype.ext (congrArg (fun a : M.FwdDarts => a.1) heq)))
          (fun e he => by
            obtain ⟨hne_e, hmem_e⟩ := Finset.mem_erase.mp he
            have hne1 : e.1 ≠ e₀.1 := fun h => hne_e (Subtype.ext h)
            have hne2 : e.1 ≠ M.α e₀.1 := fun h => by
              have hd := congrArg M.dir h
              rw [e.2, M.dir_α, e₀.2] at hd; exact Bool.noConfusion hd
            exact ⟨⟨⟨e.1, hne1, hne2⟩, e.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem_e).2⟩, rfl⟩)
      rw [hbij, Finset.card_erase_of_mem he₀, hk]; omega
    have hP₁ : M₁.IsPlanarMap := M.toCombMap.isPlanarMap_deleteEdge hP e₀.1
    have hS₁ : M₁.IsSimpleMap := M.toCombMap.isSimpleMap_deleteEdge hS e₀.1
    obtain ⟨S₁, M', hP', hS', hdir', hα', hveq', hkeep', hαS₁⟩ := ih M₁ keep₁ hcard₁ hP₁ hS₁
    let S : Finset D := S₁.image Subtype.val
    let eeq : {d : D // d ∈ S} ≃ {x : {d : D // d ≠ e₀.1 ∧ d ≠ M.α e₀.1} // x ∈ S₁} :=
      { toFun := fun d =>
          let hx : ∃ x ∈ S₁, x.1 = d.1 := Finset.mem_image.mp d.2
          ⟨hx.choose, hx.choose_spec.1⟩
        invFun := fun x => ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
        left_inv := fun d => Subtype.ext (Finset.mem_image.mp d.2).choose_spec.2
        right_inv := fun x => Subtype.ext (Subtype.ext (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩)).choose_spec.2) }
    let M'' : OrientedCombMap {d : D // d ∈ S} :=
      { α := eeq.trans (M'.α.trans eeq.symm)
        σ := eeq.trans (M'.σ.trans eeq.symm)
        α_invol := fun d => eeq.injective (by simp [M'.α_invol])
        α_ne := fun d h => M'.α_ne (eeq d) (by simpa using congrArg eeq h)
        dir := fun d => M'.dir (eeq d)
        dir_α := fun d => by simp [M'.dir_α] }
    have heeq_val : ∀ d : {d : D // d ∈ S}, (eeq d).1.1 = d.1 :=
      fun d => (Finset.mem_image.mp d.2).choose_spec.2
    have hV : M''.numVertices = M'.numVertices := numOrbits_conj_equiv eeq.symm M'.σ
    have hE : M''.numEdges = M'.numEdges := numOrbits_conj_equiv eeq.symm M'.α
    have hφ : M''.φ = eeq.trans (M'.φ.trans eeq.symm) := by
      ext d
      change (eeq.symm (M'.σ⁻¹ (eeq (eeq.symm (M'.α (eeq d)))))).1 =
        (eeq.symm (M'.σ⁻¹ (M'.α (eeq d)))).1
      simp
    have hF : M''.numFaces = M'.numFaces := by
      unfold CombMap.numFaces; rw [hφ]; exact numOrbits_conj_equiv eeq.symm M'.φ
    have hC : M''.numComps = M'.numComps := by
      unfold CombMap.numComps
      refine Fintype.card_congr
        { toFun := Quotient.lift (fun d => M'.compOf (eeq d)) fun x y hrel =>
            M'.compOf_eq_iff.mpr (by
              induction hrel with
              | rel u v huv =>
                rcases huv with rfl | rfl
                · simp [M'', M'.compRel_σ]
                · simp [M'', M'.compRel_α]
              | refl u => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          invFun := Quotient.lift (fun x => M''.compOf (eeq.symm x)) fun x y hrel =>
            M''.compOf_eq_iff.mpr (by
              induction hrel with
              | rel u v huv =>
                rcases huv with rfl | rfl
                · have h1 : eeq.symm (M'.σ u) = M''.σ (eeq.symm u) := by simp [M'']
                  rw [h1]; exact M''.compRel_σ _
                · have h1 : eeq.symm (M'.α u) = M''.α (eeq.symm u) := by simp [M'']
                  rw [h1]; exact M''.compRel_α _
              | refl u => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          left_inv := fun c => by obtain ⟨d, rfl⟩ := M''.compOf_surjective c; change M''.compOf (eeq.symm (eeq d)) = _; simp
          right_inv := fun c => by obtain ⟨x, rfl⟩ := M'.compOf_surjective c; change M'.compOf (eeq (eeq.symm x)) = _; simp }
    have hP'' : M''.IsPlanarMap := by
      unfold CombMap.IsPlanarMap CombMap.eulerChar at hP' ⊢
      rw [hV, hE, hF, hC]; exact hP'
    have hveq'' : ∀ x y : {d : D // d ∈ S}, M''.vertOf x = M''.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1 := by
      intro x y
      have hsc : M''.σ.SameCycle x y ↔ M'.σ.SameCycle (eeq x) (eeq y) := by
        have hpow : ∀ (m : ℤ) (z : {d : D // d ∈ S}), (M''.σ ^ m) z = eeq.symm ((M'.σ ^ m) (eeq z)) := by
          intro m z
          induction m using Int.induction_on generalizing z with
          | zero => simp
          | succ r ihr =>
            rw [zpow_add, zpow_one, Equiv.Perm.mul_apply,
              show M''.σ z = eeq.symm (M'.σ (eeq z)) from rfl, ihr,
              show eeq (eeq.symm (M'.σ (eeq z))) = M'.σ (eeq z) from eeq.apply_symm_apply _]
            simp [zpow_add, Equiv.Perm.mul_apply]
          | pred r ihr =>
            have hinv : ∀ w, M''.σ⁻¹ w = eeq.symm (M'.σ⁻¹ (eeq w)) := fun w =>
              M''.σ.injective (by
                have h1 : M''.σ (M''.σ⁻¹ w) = w := M''.σ.apply_symm_apply w
                have h2 : M''.σ (eeq.symm (M'.σ⁻¹ (eeq w))) = w := by
                  change eeq.symm (M'.σ (eeq (eeq.symm (M'.σ⁻¹ (eeq w))))) = w
                  simp
                exact h1.trans h2.symm)
            simp only [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
            rw [hinv, ihr, eeq.apply_symm_apply]
        constructor <;> rintro ⟨m, hm⟩
        · refine ⟨m, ?_⟩
          have := congrArg eeq hm; rw [hpow m x, eeq.apply_symm_apply] at this; exact this
        · exact ⟨m, by rw [hpow m x, hm, eeq.symm_apply_apply]⟩
      rw [CombMap.vertOf, CombMap.vertOf, orbitOf_eq_iff, hsc, ← orbitOf_eq_iff,
        show orbitOf M'.σ (eeq x) = M'.vertOf (eeq x) from rfl,
        show orbitOf M'.σ (eeq y) = M'.vertOf (eeq y) from rfl,
        hveq', show M₁.vertOf (eeq x).1 = M₁.vertOf (eeq y).1 ↔ M.vertOf (eeq x).1.1 = M.vertOf (eeq y).1.1 from
          M.toCombMap.deleteEdge_vertOf_eq_iff e₀.1 (eeq x).1 (eeq y).1,
        heeq_val x, heeq_val y]
    have hα'' : ∀ x : {d : D // d ∈ S}, (M''.α x).1 = M.α x.1 := fun x => by
      change (M'.α (eeq x)).1.1 = M.α x.1
      rw [hα' (eeq x)]; exact congrArg M.α (heeq_val x)
    have hS'' : M''.IsSimpleMap :=
      ⟨fun x h => hS.1 x.1 (by rw [← hα'' x]; exact (hveq'' x (M''.α x)).mp h),
       fun x y h1 h2 => Subtype.ext (hS.2 x.1 y.1 ((hveq'' x y).mp h1) (by
          rw [← hα'' x, ← hα'' y]; exact (hveq'' (M''.α x) (M''.α y)).mp h2))⟩
    have hdir'' : ∀ x : {d : D // d ∈ S}, M''.dir x = M.dir x.1 := fun x => by
      change M'.dir (eeq x) = M.dir x.1
      rw [hdir' (eeq x)]; exact congrArg M.dir (heeq_val x)
    have hkeep'' : ∀ e : M.FwdDarts, e.1 ∈ S ↔ keep e := by
      intro e
      constructor
      · intro hm
        obtain ⟨x, hxS, hxv⟩ := Finset.mem_image.mp hm
        have hdirx : M₁.dir x = true := by change M.dir x.1 = true; rw [hxv]; exact e.2
        have hk := (hkeep' ⟨x, hdirx⟩).mp hxS
        have heq : (⟨x.1, hdirx⟩ : M.FwdDarts) = e := Subtype.ext hxv
        rwa [← heq]
      · intro hk
        have hne_e : e ≠ e₀ := fun h => hnot₀ (h ▸ hk)
        have hne1 : e.1 ≠ e₀.1 := fun h => hne_e (Subtype.ext h)
        have hne2 : e.1 ≠ M.α e₀.1 := fun h => by
          have hd := congrArg M.dir h
          rw [e.2, M.dir_α, e₀.2] at hd; exact Bool.noConfusion hd
        have hxS : (⟨e.1, hne1, hne2⟩ : {d : D // d ≠ e₀.1 ∧ d ≠ M.α e₀.1}) ∈ S₁ :=
          (hkeep' ⟨⟨e.1, hne1, hne2⟩, e.2⟩).mpr hk
        exact Finset.mem_image.mpr ⟨⟨e.1, hne1, hne2⟩, hxS, rfl⟩
    have hαS'' : ∀ d ∈ S, M.α d ∈ S := by
      intro d hd
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_image.mpr ⟨M₁.α x, hαS₁ x hxS, rfl⟩
    exact ⟨S, M'', hP'', hS'', hdir'', hα'', hveq'', hkeep'', hαS''⟩

/-- **Discrete Planar Layer Identity (`∑ min(w(u), w(v)) ≤ 3 * ∑ w(v)`):**
For every simple planar oriented combinatorial map `M` and every integer vertex weight
`w : M.Vertex → ℕ`, the total edge capacity `∑ min(w(src e), w(tgt e))` is at most `3 * ∑ w(v)`. -/
theorem planar_layer_capacity_le_three_mul (M : OrientedCombMap D)
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) (w : M.Vertex → ℕ) :
    (∑ e : M.FwdDarts, min (w (M.src e)) (w (M.tgt e))) ≤ 3 * ∑ v : M.Vertex, w v := by
  let W : ℕ := Finset.univ.sup w
  have hmin_layer : ∀ a b : ℕ, a ≤ W → b ≤ W →
      min a b = ∑ t ∈ Finset.Icc 1 W, if t ≤ a ∧ t ≤ b then 1 else 0 := by
    intro a b ha hb
    rw [← Finset.card_filter]
    have hset : (Finset.Icc 1 W).filter (fun t => t ≤ a ∧ t ≤ b) = Finset.Icc 1 (min a b) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hset, Nat.card_Icc]; omega
  have hval_layer : ∀ a : ℕ, a ≤ W → a = ∑ t ∈ Finset.Icc 1 W, if t ≤ a then 1 else 0 := by
    intro a ha
    rw [← Finset.card_filter]
    have hset : (Finset.Icc 1 W).filter (fun t => t ≤ a) = Finset.Icc 1 a := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hset, Nat.card_Icc]; omega
  calc ∑ e : M.FwdDarts, min (w (M.src e)) (w (M.tgt e))
      = ∑ e : M.FwdDarts, ∑ t ∈ Finset.Icc 1 W, if t ≤ w (M.src e) ∧ t ≤ w (M.tgt e) then 1 else 0 :=
          Finset.sum_congr rfl fun e _ => hmin_layer _ _
            (Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _))
    _ = ∑ t ∈ Finset.Icc 1 W, ∑ e : M.FwdDarts, if t ≤ w (M.src e) ∧ t ≤ w (M.tgt e) then 1 else 0 :=
          Finset.sum_comm
    _ ≤ ∑ t ∈ Finset.Icc 1 W, 3 * (∑ v : M.Vertex, if t ≤ w v then 1 else 0) := by
          refine Finset.sum_le_sum fun t _ => ?_
          let keep : M.FwdDarts → Prop := fun e => t ≤ w (M.src e) ∧ t ≤ w (M.tgt e)
          obtain ⟨S, M', hP', hS', hdir', hα', hveq', hkeep', hαS'⟩ :=
            exists_submap_of_edgePred M keep hP hS
          have hE_eq : (∑ e : M.FwdDarts, if t ≤ w (M.src e) ∧ t ≤ w (M.tgt e) then 1 else 0) =
              M'.numEdges := by
            rw [← M'.card_fwdDarts_eq_numEdges, ← Finset.card_filter]
            refine (Finset.card_bij (fun (e' : M'.FwdDarts) _ => (⟨e'.1.1, by rw [← hdir']; exact e'.2⟩ : M.FwdDarts))
              (fun e' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hkeep' _).mp e'.1.2⟩)
              (fun e₁ _ e₂ _ heq => Subtype.ext (Subtype.ext (congrArg (fun a : M.FwdDarts => a.1) heq)))
              (fun e he => by
                have hk := (Finset.mem_filter.mp he).2
                have hm := (hkeep' e).mpr hk
                exact ⟨⟨⟨e.1, hm⟩, by rw [hdir']; exact e.2⟩, Finset.mem_univ _, rfl⟩)).symm
          have hV_le : M'.numVertices ≤ (∑ v : M.Vertex, if t ≤ w v then 1 else 0) := by
            rw [← Finset.card_filter]
            let proj : M'.Vertex → M.Vertex := Quotient.lift (fun x => M.vertOf x.1)
              (fun x y hsc => (hveq' x y).mp (orbitOf_eq_iff.mpr hsc))
            have hproj_inj : Function.Injective proj := by
              intro q₁ q₂ h
              obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ q₁
              obtain ⟨y, rfl⟩ := orbitOf_surjective M'.σ q₂
              exact (hveq' x y).mpr h
            have hproj_mem : ∀ q : M'.Vertex, t ≤ w (proj q) := by
              intro q
              obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ q
              change t ≤ w (M.vertOf x.1)
              cases hd : M.dir x.1
              · have hαd : M.dir (M.α x.1) = true := by rw [M.dir_α, hd]; rfl
                have hαm : M.α x.1 ∈ S := hαS' x.1 x.2
                have hk := (hkeep' ⟨M.α x.1, hαd⟩).mp hαm
                have htgt : M.tgt ⟨M.α x.1, hαd⟩ = M.vertOf x.1 := by
                  unfold OrientedCombMap.tgt; simp [M.α_invol]
                exact htgt ▸ hk.2
              · exact ((hkeep' ⟨x.1, hd⟩).mp x.2).1
            calc M'.numVertices = (Finset.univ : Finset M'.Vertex).card := rfl
              _ ≤ (Finset.univ.filter fun v : M.Vertex => t ≤ w v).card :=
                  Finset.card_le_card_of_injOn proj
                    (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hproj_mem q⟩)
                    (fun q₁ _ q₂ _ h => hproj_inj h)
          rw [hE_eq]
          exact (simple_planar_numEdges_le_three_mul M'.toCombMap hP' hS').trans (Nat.mul_le_mul_left 3 hV_le)
    _ = 3 * ∑ t ∈ Finset.Icc 1 W, ∑ v : M.Vertex, if t ≤ w v then 1 else 0 :=
          (Finset.mul_sum ..).symm
    _ = 3 * ∑ v : M.Vertex, ∑ t ∈ Finset.Icc 1 W, if t ≤ w v then 1 else 0 := by
          rw [Finset.sum_comm]
    _ = 3 * ∑ v : M.Vertex, w v := by
          congr 1; exact Finset.sum_congr rfl fun v _ => (hval_layer _ (Finset.le_sup (Finset.mem_univ _))).symm

end MapBridge

/-! ## Section 2: Cycle-Length Lower Bound in Bipartite Oriented Maps -/

section BipartiteCycles

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Extracting a cyclic vertex sequence from a simple directed cycle of an `OrientedCombMap`. -/
private lemma simpleDicycle_cycle_walk (M : OrientedCombMap D)
    {C : Finset M.FwdDarts} (hC : M.IsSimpleDicycle C) :
    ∃ (k : ℕ) (e : Fin k → M.FwdDarts) (_hk : 1 ≤ k),
      k = C.card ∧
      (∀ i : Fin k, e i ∈ C) ∧
      Function.Injective e ∧
      (∀ i : Fin k, M.tgt (e i) = M.src (e ⟨(i.1 + 1) % k, Nat.mod_lt _ _hk⟩)) := by
  obtain ⟨e₀, he₀⟩ := hC.1.1
  have hnext_ex : ∀ a ∈ C, ∃ b ∈ C, M.src b = M.tgt a := by
    intro a ha
    have hin : 1 ≤ M.inDegC C (M.tgt a) :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    have hout : 1 ≤ M.outDegC C (M.tgt a) := by rw [hC.1.2]; exact hin
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hout
    exact ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩
  let next : M.FwdDarts → M.FwdDarts := fun a =>
    if ha : a ∈ C then (hnext_ex a ha).choose else a
  have hnext_mem : ∀ a ∈ C, next a ∈ C := fun a ha => by
    simp only [next, ha, ↓reduceDIte]; exact (hnext_ex a ha).choose_spec.1
  have hnext_src : ∀ a ∈ C, M.src (next a) = M.tgt a := fun a ha => by
    simp only [next, ha, ↓reduceDIte]; exact (hnext_ex a ha).choose_spec.2
  have hnext_uniq : ∀ a ∈ C, ∀ b ∈ C, M.src b = M.tgt a → b = next a := fun a ha b hb hs => by
    have hle := hC.2.1 (M.tgt a)
    exact Finset.card_le_one.mp hle b (Finset.mem_filter.mpr ⟨hb, hs⟩)
      (next a) (Finset.mem_filter.mpr ⟨hnext_mem a ha, hnext_src a ha⟩)
  have hpow_mem : ∀ r : ℕ, next^[r] e₀ ∈ C := fun r => by
    induction r with
    | zero => exact he₀
    | succ r ih => rw [Function.iterate_succ_apply']; exact hnext_mem _ ih
  -- `next` is injective on `C`.
  have hnext_inj : ∀ a ∈ C, ∀ b ∈ C, next a = next b → a = b := fun a ha b hb heq => by
    have htgt : M.tgt a = M.tgt b := by
      rw [← hnext_src a ha, ← hnext_src b hb, heq]
    have hin : M.inDegC C (M.tgt a) ≤ 1 := by rw [← hC.1.2]; exact hC.2.1 _
    exact Finset.card_le_one.mp hin a (Finset.mem_filter.mpr ⟨ha, rfl⟩)
      b (Finset.mem_filter.mpr ⟨hb, htgt.symm⟩)
  -- Find the least positive return time `k` with `next^[k] e₀ = e₀`.
  have hrep : ∃ r : ℕ, 0 < r ∧ next^[r] e₀ = e₀ := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun r : ℕ => next^[r] e₀)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (by omega)
    have hcancel : ∀ s d : ℕ, next^[s + d] e₀ = next^[s] e₀ → next^[d] e₀ = e₀ := by
      intro s
      induction s with
      | zero => intro d h; simpa using h
      | succ s ihs =>
        intro d h
        rw [show s + 1 + d = (s + d) + 1 by omega, Function.iterate_succ_apply',
          Function.iterate_succ_apply'] at h
        exact ihs d (hnext_inj _ (hpow_mem _) _ (hpow_mem _) h)
    exact ⟨j - i, by omega, hcancel i (j - i) (by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq.symm)⟩
  let k := Nat.find hrep
  have hk_pos : 0 < k := (Nat.find_spec hrep).1
  have hk_ret : next^[k] e₀ = e₀ := (Nat.find_spec hrep).2
  have hinj_fin : Function.Injective (fun i : Fin k => next^[i.1] e₀) := by
    intro i j heq
    have hno_lt : ∀ a b : Fin k, a.1 < b.1 → next^[a.1] e₀ ≠ next^[b.1] e₀ := by
      intro a b hlt hab
      have hcancel : ∀ s d : ℕ, next^[s + d] e₀ = next^[s] e₀ → next^[d] e₀ = e₀ := by
        intro s
        induction s with
        | zero => intro d h; simpa using h
        | succ s ihs =>
          intro d h
          rw [show s + 1 + d = (s + d) + 1 by omega, Function.iterate_succ_apply',
            Function.iterate_succ_apply'] at h
          exact ihs d (hnext_inj _ (hpow_mem _) _ (hpow_mem _) h)
      have hret' := hcancel a.1 (b.1 - a.1) (by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact hab.symm)
      exact Nat.find_min hrep (by omega : b.1 - a.1 < k) ⟨by omega, hret'⟩
    rcases lt_trichotomy i.1 j.1 with hlt | he | hgt
    · exact absurd heq (hno_lt i j hlt)
    · exact Fin.ext he
    · exact absurd heq.symm (hno_lt j i hgt)
  -- The orbit `O = {next^[i] e₀ | i < k}` is a nonempty balanced subset of `C`, so `O = C`!
  let e : Fin k → M.FwdDarts := fun i => next^[i.1] e₀
  let O : Finset M.FwdDarts := Finset.univ.image e
  have hO_sub : O ⊆ C := fun a ha => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha; exact hpow_mem i.1
  have hO_ne : O.Nonempty := ⟨e ⟨0, hk_pos⟩, Finset.mem_image.mpr ⟨⟨0, hk_pos⟩, Finset.mem_univ _, rfl⟩⟩
  have hstep : ∀ i : Fin k, M.tgt (e i) = M.src (e ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
    intro i
    by_cases hlast : i.1 + 1 = k
    · have hm : (i.1 + 1) % k = 0 := by rw [hlast, Nat.mod_self]
      have hret : next (e i) = e ⟨0, hk_pos⟩ := by
        dsimp only [e]
        rw [← Function.iterate_succ_apply' next i.1 e₀, Nat.succ_eq_add_one, hlast, hk_ret,
          Function.iterate_zero_apply]
      rw [show (⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨0, hk_pos⟩ from Fin.ext hm,
        ← hret, hnext_src _ (hpow_mem _)]
    · have hm : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hn : next (e i) = e ⟨i.1 + 1, by omega⟩ := by
        dsimp only [e]; rw [← Function.iterate_succ_apply' next i.1 e₀]
      rw [show (⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨i.1 + 1, by omega⟩ from Fin.ext hm,
        ← hn, hnext_src _ (hpow_mem _)]
  have hO_bal : ∀ v : M.Vertex, M.outDegC O v = M.inDegC O v := by
    intro v
    unfold OrientedCombMap.outDegC OrientedCombMap.inDegC
    let prev : Fin k → Fin k := fun i => ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hk_pos⟩
    have hprev_next : ∀ i : Fin k, (⟨((prev i).1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i := fun i => by
      apply Fin.ext; dsimp only [prev]
      by_cases h0 : i.1 = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k), Nat.sub_add_cancel hk_pos, Nat.mod_self]
      · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.1 - 1 < k), Nat.sub_add_cancel (by omega),
          Nat.mod_eq_of_lt i.2]
    refine Finset.card_bij
      (fun a ha => e (prev (Finset.mem_image.mp (Finset.mem_filter.mp ha).1).choose))
      (fun a ha => by
        obtain ⟨haO, hsrc⟩ := Finset.mem_filter.mp ha
        have hspec := (Finset.mem_image.mp haO).choose_spec
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
        rw [hstep, hprev_next, hspec.2, hsrc])
      (fun a₁ ha₁ a₂ ha₂ heq => by
        have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp ha₁).1).choose_spec
        have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp ha₂).1).choose_spec
        have hpeq := hinj_fin heq
        have hieq : (Finset.mem_image.mp (Finset.mem_filter.mp ha₁).1).choose =
            (Finset.mem_image.mp (Finset.mem_filter.mp ha₂).1).choose := by
          rw [← hprev_next (Finset.mem_image.mp (Finset.mem_filter.mp ha₁).1).choose,
            ← hprev_next (Finset.mem_image.mp (Finset.mem_filter.mp ha₂).1).choose, hpeq]
        rw [← h1.2, ← h2.2, hieq])
      (fun b hb => by
        obtain ⟨hbO, htgt⟩ := Finset.mem_filter.mp hb
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hbO
        let j : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩
        have ha_mem : e j ∈ O.filter (fun a => M.src a = v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, (hstep i).symm.trans htgt⟩
        refine ⟨e j, ha_mem, ?_⟩
        have hch : (Finset.mem_image.mp (Finset.mem_filter.mp ha_mem).1).choose = j :=
          hinj_fin (Finset.mem_image.mp (Finset.mem_filter.mp ha_mem).1).choose_spec.2
        rw [hch]; congr 1; apply Fin.ext; dsimp only [prev, j]
        by_cases hlast : i.1 + 1 = k
        · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < k), show i.1 + 1 + k - 1 = i.1 + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
  have hO_eq : O = C := hC.2.2 O hO_sub ⟨hO_ne, hO_bal⟩
  have hcard : k = C.card := by
    rw [← hO_eq, Finset.card_image_of_injective _ hinj_fin, Finset.card_fin]
  exact ⟨k, e, hk_pos, hcard, fun i => hpow_mem i.1, hinj_fin, hstep⟩

/-- Length lower bound (`≥ 4`, or `≥ 6` with no bichromatic `C₄`) for every simple directed cycle
in a bichromatic pair of a properly colored simple oriented planar map. -/
private lemma bipartite_simpleDicycle_card_ge (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    {col : M.Vertex → Fin 4} (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e))
    {i j : Fin 4} (_hij : i ≠ j)
    (hbi : ∀ e : M.FwdDarts, (col (M.src e) = i ∨ col (M.src e) = j) ∧
      (col (M.tgt e) = i ∨ col (M.tgt e) = j))
    (hnoC4 : Bool)
    (hno4 : hnoC4 = true → ∀ u₁ u₂ u₃ u₄ : M.Vertex,
      (toDigraph M hS).adj u₁ u₂ → (toDigraph M hS).adj u₂ u₃ →
      (toDigraph M hS).adj u₃ u₄ → (toDigraph M hS).adj u₄ u₁ →
      ¬ (col u₁ = col u₃ ∧ col u₂ = col u₄))
    {C : Finset M.FwdDarts} (hC : M.IsSimpleDicycle C) :
    (if hnoC4 then 6 else 4) ≤ C.card := by
  obtain ⟨k, e, hk1, hcard, _, _, hstep⟩ := simpleDicycle_cycle_walk M hC
  rw [← hcard]
  have hOr := toDigraph_isOriented M hS
  have halt : ∀ r : ℕ, (hr : r < k) →
      col (M.src (e ⟨r, hr⟩)) =
        if r % 2 = 0 then col (M.src (e ⟨0, hk1⟩))
        else if col (M.src (e ⟨0, hk1⟩)) = i then j else i := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ihr =>
      intro hr
      have hprev := ihr (by omega)
      have hs : M.tgt (e ⟨r, by omega⟩) = M.src (e ⟨r + 1, hr⟩) := by
        have := hstep ⟨r, by omega⟩
        rwa [show (⟨(r + 1) % k, Nat.mod_lt _ hk1⟩ : Fin k) = ⟨r + 1, hr⟩ from
          Fin.ext (Nat.mod_eq_of_lt hr)] at this
      have hne : col (M.src (e ⟨r, by omega⟩)) ≠ col (M.src (e ⟨r + 1, hr⟩)) := by
        rw [← hs]; exact hprop _
      have h0mem := (hbi (e ⟨0, hk1⟩)).1
      have hrmem := (hbi (e ⟨r + 1, hr⟩)).1
      by_cases hpar : r % 2 = 0
      · have hpar' : (r + 1) % 2 ≠ 0 := by omega
        simp only [hpar, ↓reduceIte] at hprev
        simp only [hpar', ↓reduceIte]
        rcases h0mem with h0 | h0 <;> rcases hrmem with hr' | hr' <;> simp_all
      · have hpar' : (r + 1) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte] at hprev
        simp only [hpar', ↓reduceIte]
        rcases h0mem with h0 | h0 <;> rcases hrmem with hr' | hr' <;> simp_all
  have heven : k % 2 = 0 := by
    by_contra hodd
    have hlast := halt (k - 1) (by omega)
    have hpar_last : (k - 1) % 2 = 0 := by omega
    simp only [hpar_last, ↓reduceIte] at hlast
    have hclose : M.tgt (e ⟨k - 1, by omega⟩) = M.src (e ⟨0, hk1⟩) := by
      have := hstep ⟨k - 1, by omega⟩
      rwa [show (⟨(k - 1 + 1) % k, Nat.mod_lt _ hk1⟩ : Fin k) = ⟨0, hk1⟩ from
        Fin.ext (by dsimp only; rw [Nat.sub_add_cancel hk1, Nat.mod_self])] at this
    have hne := hprop (e ⟨k - 1, by omega⟩)
    rw [hclose, hlast] at hne; exact hne rfl
  have hne2 : k ≠ 2 := by
    intro h2
    have h01 : M.tgt (e ⟨0, hk1⟩) = M.src (e ⟨1, by omega⟩) := by
      have := hstep ⟨0, hk1⟩
      rwa [show (⟨(0 + 1) % k, Nat.mod_lt _ hk1⟩ : Fin k) = ⟨1, by omega⟩ from
        Fin.ext (by simp [h2])] at this
    have h10 : M.tgt (e ⟨1, by omega⟩) = M.src (e ⟨0, hk1⟩) := by
      have := hstep ⟨1, by omega⟩
      rwa [show (⟨(1 + 1) % k, Nat.mod_lt _ hk1⟩ : Fin k) = ⟨0, hk1⟩ from
        Fin.ext (by simp [h2])] at this
    exact hOr _ _ ⟨e ⟨0, hk1⟩, rfl, h01⟩ ⟨e ⟨1, by omega⟩, rfl, h10⟩
  have hge4 : 4 ≤ k := by omega
  cases hnoC4 with
  | false => simpa using hge4
  | true =>
    simp only [↓reduceIte]
    have hne4 : k ≠ 4 := by
      intro h4
      have hst : ∀ r : ℕ, (hr : r < 4) →
          (toDigraph M hS).adj (M.src (e ⟨r, by omega⟩)) (M.src (e ⟨(r + 1) % 4, by omega⟩)) := by
        intro r hr
        refine ⟨e ⟨r, by omega⟩, rfl, ?_⟩
        have := hstep ⟨r, by omega⟩
        have hidx : (⟨(r + 1) % k, Nat.mod_lt _ hk1⟩ : Fin k) = ⟨(r + 1) % 4, by omega⟩ :=
          Fin.ext (by dsimp only; rw [h4])
        rwa [hidx] at this
      have hc02 : col (M.src (e ⟨0, by omega⟩)) = col (M.src (e ⟨2, by omega⟩)) := by
        have := halt 2 (by omega); simpa using this.symm
      have hc13 : col (M.src (e ⟨1, by omega⟩)) = col (M.src (e ⟨3, by omega⟩)) := by
        have h1 := halt 1 (by omega); have h3 := halt 3 (by omega)
        simp only [show (1 : ℕ) % 2 ≠ 0 by omega, ↓reduceIte] at h1 h3
        exact h1.trans h3.symm
      exact hno4 rfl _ _ _ _ (hst 0 (by omega)) (hst 1 (by omega)) (hst 2 (by omega)) (hst 3 (by omega))
        ⟨hc02, hc13⟩
    omega

/-- Extract a nonempty simple directed cycle in a submap from any directed cycle in `toDigraph`
whose vertices all stay inside `U` (and whose edges are kept by `keep`). -/
private lemma exists_fas_hit_of_not_acyclic (M : OrientedCombMap D) (hS : M.IsSimpleMap)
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
  -- From `TransGen (Dm.stepIn (U \ X)) v v`, extract a nonempty finite cyclic sequence of arcs in `S`.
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
            have h2 : (l ++ [e])[i + 1] = e := by
              simp [hi_eq]
            rw [h1, h2, hlast, hs],
        by rw [List.head_append_of_ne_nil hlne, hhd],
        by simp [ht]⟩
  obtain ⟨l, hlne, hmem, hchain, hhd, hlast⟩ := hwalk hcyc
  -- Lift every arc of `l` into `M'.FwdDarts`, producing a nonempty balanced arc set `E'`.
  let liftE (e : M.FwdDarts) (he : e ∈ l) : M'.FwdDarts :=
    ⟨⟨e.1, hkeep e (Finset.mem_sdiff.mp (hmem e he).1).1 (Finset.mem_sdiff.mp (hmem e he).2).1⟩,
      by rw [hdir']; exact e.2⟩
  let Elist : List M'.FwdDarts := l.attach.map fun ⟨e, he⟩ => liftE e he
  let E' : Finset M'.FwdDarts := Elist.toFinset
  have hE'_ne : E'.Nonempty := by
    refine ⟨liftE (l.head hlne) (List.head_mem hlne), List.mem_toFinset.mpr ?_⟩
    exact List.mem_map.mpr ⟨⟨l.head hlne, List.head_mem hlne⟩, List.mem_attach _ _, rfl⟩
  -- Build a balanced `IsDicycle` inside `M'` directly from the closed walk `l`.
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
  -- Find a nonempty `IsDicycle` in a single component `c` of `M'`: take a sub-walk of minimum
  -- length that closes up (hence all `cycE` in it are distinct — or just track the component `c`
  -- and count multiplicity via `Fin`!).
  -- Since `hcyc_step` connects consecutive darts, all `cycE i` lie in the SAME component `c₀` of `M'`!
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
  -- Extract a minimal closed sub-walk of `cycE` (so all its arcs are pairwise distinct, giving `outDeg = inDeg`!).
  let Mc := compSubOriented M' c₀
  let cycC : Fin len → Mc.FwdDarts := fun i => ⟨⟨(cycE i).1, hall_c0 i⟩, (cycE i).2⟩
  have hcycC_step : ∀ i : Fin len,
      Mc.tgt (cycC i) = Mc.src (cycC ⟨(i.1 + 1) % len, Nat.mod_lt _ hlen_pos⟩) := by
    intro i
    have hs := hcyc_step i
    change M'.vertOf (M'.α (cycE i).1) = M'.vertOf (cycE ⟨(i.1 + 1) % len, Nat.mod_lt _ hlen_pos⟩).1 at hs
    exact (compSub_vertOf_eq_iff M'.toCombMap c₀ _ _).mpr hs
  -- Existence of a simple (vertex-nodup) closed arc-walk of length `m ≥ 1` using only arcs of `cycC`.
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
      have hm'_lt : m' < m := by omega
      let f' : Fin m' → Mc.FwdDarts := fun r => f ⟨i.1 + r.1, by omega⟩
      have hf'_step : ∀ r : Fin m', Mc.tgt (f' r) = Mc.src (f' ⟨(r.1 + 1) % m', Nat.mod_lt _ hm'_pos⟩) := by
        intro r
        by_cases hlast' : r.1 + 1 = m'
        · have hmod : (r.1 + 1) % m' = 0 := by rw [hlast', Nat.mod_self]
          have hstep_f := hfstep ⟨i.1 + r.1, by omega⟩
          have hidx1 : (⟨(i.1 + r.1 + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = j := by
            apply Fin.ext; dsimp only; rw [show i.1 + r.1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
          have hidx2 : (⟨(r.1 + 1) % m', Nat.mod_lt _ hm'_pos⟩ : Fin m') = ⟨0, hm'_pos⟩ := Fin.ext hmod
          rw [hidx2]; dsimp only [f']
          rw [hstep_f, hidx1, ← hij]
          congr 1
        · have hmod : (r.1 + 1) % m' = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hstep_f := hfstep ⟨i.1 + r.1, by omega⟩
          have hidx1 : (⟨(i.1 + r.1 + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = ⟨i.1 + (r.1 + 1), by omega⟩ := by
            apply Fin.ext; dsimp only; rw [show i.1 + r.1 + 1 = i.1 + (r.1 + 1) by omega, Nat.mod_eq_of_lt (by omega)]
          have hidx2 : (⟨(r.1 + 1) % m', Nat.mod_lt _ hm'_pos⟩ : Fin m') = ⟨r.1 + 1, by omega⟩ := Fin.ext hmod
          rw [hidx2]; dsimp only [f']; rw [hstep_f, hidx1]
      exact Nat.find_min hPex hm'_lt ⟨hm'_pos, f', fun r => hfsub ⟨i.1 + r.1, by omega⟩, hf'_step⟩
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
    have hprev_next : ∀ i : Fin m, (⟨((i.1 + m - 1) % m + 1) % m, Nat.mod_lt _ hm1⟩ : Fin m) = i := fun i => by
      apply Fin.ext; dsimp only
      by_cases h0 : i.1 = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel hm1, Nat.mod_self]
      · rw [show i.1 + m - 1 = (i.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.1 - 1 < m), Nat.sub_add_cancel (by omega),
          Nat.mod_eq_of_lt i.2]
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
          exact Fin.ext (by
            have hv := congrArg Fin.val hieq
            dsimp only at hv
            rw [hv])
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

end BipartiteCycles

/-! ## Section 3: Master Weighted Theorem & Helium B6 Theorem 2.1 -/

section MainTheorems

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Master weighted stability bound for any properly `4`-colored simple planar oriented
combinatorial map `M` restricted to its first `3` color classes `V₀ ∪ V₁ ∪ V₂`:
- with no extra hypothesis (`hnoC4 = false`), `a_w(M) ≥ (5 / 12) * w(V₀ ∪ V₁ ∪ V₂)`;
- with no bichromatic directed `4`-cycle (`hnoC4 = true`), `a_w(M) ≥ (1 / 2) * w(V₀ ∪ V₁ ∪ V₂)`. -/
private theorem threeColor_planar_master_weighted (M : OrientedCombMap D)
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (col : M.Vertex → Fin 4)
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e))
    (hnoC4 : Bool)
    (hno4 : hnoC4 = true → ∀ u₁ u₂ u₃ u₄ : M.Vertex,
      (toDigraph M hS).adj u₁ u₂ → (toDigraph M hS).adj u₂ u₃ →
      (toDigraph M hS).adj u₃ u₄ → (toDigraph M hS).adj u₄ u₁ →
      ¬ (col u₁ = col u₃ ∧ col u₂ = col u₄))
    (w : M.Vertex → ℝ) (hw : ∀ v : M.Vertex, 0 ≤ w v) :
    ∃ A : Finset M.Vertex, (toDigraph M hS).IsAcyclic A ∧
      (if hnoC4 then (1 / 2 : ℝ) else 5 / 12) *
        (∑ v ∈ Finset.univ.filter (fun v : M.Vertex => col v ≠ 3), w v) ≤
      ∑ v ∈ A, w v := by
  let Dm := toDigraph M hS
  let Acyc : Finset (Finset M.Vertex) := Finset.univ.filter Dm.IsAcyclic
  have hAcyc_ne : Acyc.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Dm.isAcyclic_empty⟩⟩
  let a : ℝ := Acyc.sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
  obtain ⟨Aopt, hAopt_mem, hAopt_eq⟩ := Finset.exists_mem_eq_sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
  have hAopt_acyc : Dm.IsAcyclic Aopt := (Finset.mem_filter.mp hAopt_mem).2
  have hle_a : ∀ X : Finset M.Vertex, Dm.IsAcyclic X → ∑ v ∈ X, w v ≤ a := fun X hX =>
    Finset.le_sup' (fun X => ∑ v ∈ X, w v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩)
  let V012 : Finset M.Vertex := Finset.univ.filter fun v => col v ≠ 3
  let W012 : ℝ := ∑ v ∈ V012, w v
  let g : ℕ := if hnoC4 then 6 else 4
  have hg_pos : (0 : ℝ) < (g : ℝ) := by cases hnoC4 <;> norm_num [g]
  suffices hgoal : ((2 - 3 / (g : ℝ)) / 3) * W012 ≤ a by
    refine ⟨Aopt, hAopt_acyc, ?_⟩
    have hc : (if hnoC4 then (1 / 2 : ℝ) else 5 / 12) = (2 - 3 / (g : ℝ)) / 3 := by
      cases hnoC4 <;> norm_num [g]
    rw [hc]; linarith
  -- Integer scaling `wN v = ⌊N * w v⌋` for arbitrarily large `N ≥ 1`.
  have hstepN : ∀ N : ℕ, 1 ≤ N →
      (2 * (g : ℝ)) * (W012 - (Fintype.card M.Vertex : ℝ) / (N : ℝ)) - 3 * W012 ≤
        (3 * (g : ℝ)) * a := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let wN : M.Vertex → ℕ := fun v => if col v = 3 then 0 else Nat.floor ((N : ℝ) * w v)
    have hwN_le : ∀ v : M.Vertex, (wN v : ℝ) ≤ (N : ℝ) * (if col v = 3 then 0 else w v) := by
      intro v; dsimp only [wN]; split_ifs
      · simp
      · exact Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (hw v))
    have hwN_gt : ∀ v ∈ V012, (N : ℝ) * w v - 1 ≤ (wN v : ℝ) := by
      intro v hv
      have hne3 : col v ≠ 3 := (Finset.mem_filter.mp hv).2
      dsimp only [wN]; rw [ite_eq_right hne3]
      linarith [Nat.lt_floor_add_one ((N : ℝ) * w v)]
    let cap : M.FwdDarts → ℕ := fun e => min (wN (M.src e)) (wN (M.tgt e))
    let pairs : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun p => p.1 < p.2
    have hpair_bound : ∀ p ∈ pairs,
        ∃ (Pij : ℕ),
          g * Pij ≤ ∑ e ∈ Finset.univ.filter (fun e : M.FwdDarts =>
              (col (M.src e) = p.1.castSucc ∨ col (M.src e) = p.2.castSucc) ∧
              (col (M.tgt e) = p.1.castSucc ∨ col (M.tgt e) = p.2.castSucc)), cap e ∧
          (∑ v ∈ Finset.univ.filter (fun v : M.Vertex =>
              col v = p.1.castSucc ∨ col v = p.2.castSucc), (wN v : ℝ)) - (Pij : ℝ) ≤ (N : ℝ) * a := by
      intro p hp
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      let i : Fin 4 := p.1.castSucc
      let j : Fin 4 := p.2.castSucc
      have hij : i ≠ j := fun h => ne_of_lt hp_lt (Fin.ext (by simpa [i, j] using congrArg Fin.val h))
      let U : Finset M.Vertex := Finset.univ.filter fun v => col v = i ∨ col v = j
      let keep : M.FwdDarts → Prop := fun e => (col (M.src e) = i ∨ col (M.src e) = j) ∧
        (col (M.tgt e) = i ∨ col (M.tgt e) = j)
      obtain ⟨S, M', hP', hS', hdir', hα', hveq', hkeep', hαS⟩ :=
        exists_submap_of_edgePred M keep hP hS
      -- Apply Planar Younger's Theorem on each connected component of `M'`.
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
      -- Cycle-length lower bound `g * Pij ≤ ∑_{e ∈ E_{ij}} cap e`.
      have hgP : g * Pij ≤ ∑ e ∈ Finset.univ.filter keep, cap e := by
        have hcomp_le : ∀ c : M'.Comp,
            g * (∑ e ∈ Fc c, capC c e) ≤ ∑ e : (compSubOriented M' c).FwdDarts, capC c e := by
          intro c
          let Mc := compSubOriented M' c
          let projC : Mc.Vertex → M.Vertex :=
            Quotient.lift (fun x => M.vertOf x.1.1) fun x y hsc =>
              (hveq' x.1 y.1).mp ((compSub_vertOf_eq_iff M'.toCombMap c x y).mp (orbitOf_eq_iff.mpr hsc))
          let colC : Mc.Vertex → Fin 4 := fun u => col (projC u)
          have hSc : Mc.IsSimpleMap := isSimpleMap_compSub hS' c
          have hcolC_src : ∀ e : Mc.FwdDarts,
              colC (Mc.src e) = col (M.src ⟨e.1.1.1, by rw [← hdir']; exact e.2⟩) := fun _ => rfl
          have hcolC_tgt : ∀ e : Mc.FwdDarts,
              colC (Mc.tgt e) = col (M.tgt ⟨e.1.1.1, by rw [← hdir']; exact e.2⟩) := fun e => by
            change col (M.vertOf (M'.α e.1.1).1) = col (M.vertOf (M.α e.1.1.1))
            rw [hα']
          have hpropC : ∀ e : Mc.FwdDarts, colC (Mc.src e) ≠ colC (Mc.tgt e) := fun e => by
            rw [hcolC_src, hcolC_tgt]; exact hprop _
          have hbiC : ∀ e : Mc.FwdDarts, (colC (Mc.src e) = i ∨ colC (Mc.src e) = j) ∧
              (colC (Mc.tgt e) = i ∨ colC (Mc.tgt e) = j) := fun e => by
            rw [hcolC_src, hcolC_tgt]
            exact (hkeep' ⟨e.1.1.1, by rw [← hdir']; exact e.2⟩).mp e.1.1.2
          have hno4C : hnoC4 = true → ∀ u₁ u₂ u₃ u₄ : Mc.Vertex,
              (toDigraph Mc hSc).adj u₁ u₂ → (toDigraph Mc hSc).adj u₂ u₃ →
              (toDigraph Mc hSc).adj u₃ u₄ → (toDigraph Mc hSc).adj u₄ u₁ →
              ¬ (colC u₁ = colC u₃ ∧ colC u₂ = colC u₄) := by
            intro htrue u₁ u₂ u₃ u₄ ⟨e1, hs1, ht1⟩ ⟨e2, hs2, ht2⟩ ⟨e3, hs3, ht3⟩ ⟨e4, hs4, ht4⟩ hcol
            have hstepM : ∀ (a b : Mc.Vertex) (e : Mc.FwdDarts), Mc.src e = a → Mc.tgt e = b →
                (toDigraph M hS).adj (projC a) (projC b) := fun a b e hs ht => by
              refine ⟨⟨e.1.1.1, by rw [← hdir']; exact e.2⟩, ?_, ?_⟩
              · rw [← hs]; rfl
              · rw [← ht]; change M.vertOf (M.α e.1.1.1) = M.vertOf (M'.α e.1.1).1; rw [hα']
            exact hno4 htrue (projC u₁) (projC u₂) (projC u₃) (projC u₄)
              (hstepM _ _ e1 hs1 ht1) (hstepM _ _ e2 hs2 ht2)
              (hstepM _ _ e3 hs3 ht3) (hstepM _ _ e4 hs4 ht4) hcol
          calc g * (∑ e ∈ Fc c, capC c e)
              = ∑ _idx : Fin (∑ e ∈ Fc c, capC c e), g := by simp [mul_comm]
            _ ≤ ∑ idx : Fin (∑ e ∈ Fc c, capC c e), (Cc c idx).card :=
                Finset.sum_le_sum fun idx _ =>
                  bipartite_simpleDicycle_card_ge Mc hSc hpropC hij hbiC hnoC4 hno4C (hCc c idx)
            _ = ∑ idx : Fin (∑ e ∈ Fc c, capC c e), ∑ e : Mc.FwdDarts, if e ∈ Cc c idx then 1 else 0 :=
                Finset.sum_congr rfl fun idx _ => by simp
            _ = ∑ e : Mc.FwdDarts, ∑ idx : Fin (∑ e ∈ Fc c, capC c e), if e ∈ Cc c idx then 1 else 0 :=
                Finset.sum_comm
            _ ≤ ∑ e : Mc.FwdDarts, capC c e := Finset.sum_le_sum fun e _ => hcapC c e
        have hsum_comps : ∑ c : M'.Comp, ∑ e : (compSubOriented M' c).FwdDarts, capC c e =
            ∑ e ∈ Finset.univ.filter keep, cap e := by
          have hsig : ∑ c : M'.Comp, ∑ e : (compSubOriented M' c).FwdDarts, capC c e =
              ∑ p ∈ (Finset.univ : Finset M'.Comp).sigma (fun c => (Finset.univ : Finset (compSubOriented M' c).FwdDarts)),
                cap ⟨p.2.1.1.1, by rw [← hdir']; exact p.2.2⟩ :=
            (Finset.sum_sigma (Finset.univ : Finset M'.Comp) (fun c => (Finset.univ : Finset (compSubOriented M' c).FwdDarts))
              (fun p => cap ⟨p.2.1.1.1, by rw [← hdir']; exact p.2.2⟩)).symm
          rw [hsig]
          refine Finset.sum_bij
            (fun p _ => (⟨p.2.1.1.1, by rw [← hdir']; exact p.2.2⟩ : M.FwdDarts))
            (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hkeep' _).mp p.2.1.1.2⟩)
            (fun p₁ _ p₂ _ heq => by
              have hval : p₁.2.1.1.1 = p₂.2.1.1.1 := congrArg (fun a : M.FwdDarts => a.1) heq
              have hceq : p₁.1 = p₂.1 := by
                rw [← p₁.2.1.2, ← p₂.2.1.2]
                exact congrArg M'.compOf (Subtype.ext hval)
              rcases p₁ with ⟨c₁, e₁⟩; rcases p₂ with ⟨c₂, e₂⟩
              dsimp only at hceq hval; subst hceq
              exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext (Subtype.ext hval)))))
            (fun e he => by
              have hm := (hkeep' e).mpr (Finset.mem_filter.mp he).2
              let x : {d : D // d ∈ S} := ⟨e.1, hm⟩
              exact ⟨⟨M'.compOf x, ⟨⟨x, rfl⟩, by change M'.dir x = true; rw [hdir']; exact e.2⟩⟩,
                Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)
        calc g * Pij = ∑ c : M'.Comp, g * (∑ e ∈ Fc c, capC c e) := Finset.mul_sum ..
          _ ≤ ∑ c : M'.Comp, ∑ e : (compSubOriented M' c).FwdDarts, capC c e :=
              Finset.sum_le_sum fun c _ => hcomp_le c
          _ = ∑ e ∈ Finset.univ.filter keep, cap e := hsum_comps
      -- Form `Xij ⊆ U` by choosing one cheaper endpoint (under `wN`) from every `e ∈ Fc c`.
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
        have hbi_le : ∀ {α β : Type _} [DecidableEq β] (s : Finset α) (t : α → Finset β) (f : β → ℕ),
            ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
          intro α β _ s t f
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
        exists_fas_hit_of_not_acyclic M hS S M' hdir' hα' hveq' U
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
              ≤ ∑ v ∈ U \ X, (N : ℝ) * w v := Finset.sum_le_sum fun v _ => by
                have h := hwN_le v; split_ifs at h with h3
                · linarith [mul_nonneg (le_of_lt hN_pos) (hw v)]
                · exact h
            _ = (N : ℝ) * ∑ v ∈ U \ X, w v := (Finset.mul_sum ..).symm
            _ ≤ (N : ℝ) * a := mul_le_mul_of_nonneg_left (hle_a (U \ X) hUX_acyc) (le_of_lt hN_pos)
        linarith
      exact ⟨Pij, hgP, hUX_wt⟩
    -- Sum over the 3 pairs `(0,1), (0,2), (1,2)`.
    let Pfn : Fin 3 × Fin 3 → ℕ := fun p => if hp : p ∈ pairs then (hpair_bound p hp).choose else 0
    have hP_cap : (g : ℝ) * (∑ p ∈ pairs, (Pfn p : ℝ)) ≤ 3 * (∑ v : M.Vertex, (wN v : ℝ)) := by
      have hdisj : (pairs : Set (Fin 3 × Fin 3)).PairwiseDisjoint (fun p =>
          Finset.univ.filter fun e : M.FwdDarts =>
            (col (M.src e) = p.1.castSucc ∨ col (M.src e) = p.2.castSucc) ∧
            (col (M.tgt e) = p.1.castSucc ∨ col (M.tgt e) = p.2.castSucc)) := by
        intro p₁ hp₁ p₂ hp₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
        have hp1 := (Finset.mem_filter.mp hp₁).2
        have hp2 := (Finset.mem_filter.mp hp₂).2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        have hnp := hprop e
        apply hne
        rcases h1'.1 with a1 | a1 <;> rcases h1'.2 with b1 | b1 <;>
        rcases h2'.1 with a2 | a2 <;> rcases h2'.2 with b2 | b2 <;>
        (apply Prod.ext <;> apply Fin.ext <;>
          (have := congrArg Fin.val (a1.symm.trans a2);
           have := congrArg Fin.val (b1.symm.trans b2);
           simp only [Fin.val_castSucc] at *; omega))
      have hnat : g * (∑ p ∈ pairs, Pfn p) ≤ 3 * ∑ v : M.Vertex, wN v := by
        calc g * (∑ p ∈ pairs, Pfn p) = ∑ p ∈ pairs, g * Pfn p := Finset.mul_sum ..
          _ ≤ ∑ p ∈ pairs, ∑ e ∈ Finset.univ.filter (fun e : M.FwdDarts =>
                (col (M.src e) = p.1.castSucc ∨ col (M.src e) = p.2.castSucc) ∧
                (col (M.tgt e) = p.1.castSucc ∨ col (M.tgt e) = p.2.castSucc)), cap e :=
              Finset.sum_le_sum fun p hp => by
                dsimp only [Pfn]; rw [dite_eq_left hp]; exact (hpair_bound p hp).choose_spec.1
          _ = ∑ e ∈ pairs.biUnion (fun p => Finset.univ.filter fun e : M.FwdDarts =>
                (col (M.src e) = p.1.castSucc ∨ col (M.src e) = p.2.castSucc) ∧
                (col (M.tgt e) = p.1.castSucc ∨ col (M.tgt e) = p.2.castSucc)), cap e :=
              (Finset.sum_biUnion hdisj).symm
          _ ≤ ∑ e : M.FwdDarts, cap e :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ ≤ 3 * ∑ v : M.Vertex, wN v := planar_layer_capacity_le_three_mul M hP hS wN
      exact_mod_cast hnat
    have hsum_wN_pairs : ∑ p ∈ pairs, ∑ v ∈ Finset.univ.filter (fun v : M.Vertex =>
        col v = p.1.castSucc ∨ col v = p.2.castSucc), (wN v : ℝ) = 2 * ∑ v : M.Vertex, (wN v : ℝ) := by
      have hp_card : ∀ c : Fin 3, (pairs.filter fun p => p.1 = c ∨ p.2 = c).card = 2 := by decide
      calc ∑ p ∈ pairs, ∑ v ∈ Finset.univ.filter (fun v : M.Vertex =>
            col v = p.1.castSucc ∨ col v = p.2.castSucc), (wN v : ℝ)
          = ∑ p ∈ pairs, ∑ v : M.Vertex, if col v = p.1.castSucc ∨ col v = p.2.castSucc then (wN v : ℝ) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
        _ = ∑ v : M.Vertex, ∑ p ∈ pairs, if col v = p.1.castSucc ∨ col v = p.2.castSucc then (wN v : ℝ) else 0 :=
            Finset.sum_comm
        _ = ∑ v : M.Vertex, 2 * (wN v : ℝ) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            match hv : col v with
            | ⟨0, _⟩ =>
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hfilt : pairs.filter (fun p => (⟨0, by omega⟩ : Fin 4) = p.1.castSucc ∨ (⟨0, by omega⟩ : Fin 4) = p.2.castSucc) =
                  pairs.filter (fun p => p.1 = 0 ∨ p.2 = 0) := by
                ext p; simp only [Finset.mem_filter, Fin.ext_iff, Fin.val_castSucc]; exact and_congr_right fun _ => or_congr eq_comm eq_comm
              rw [hfilt, hp_card 0]; norm_num
            | ⟨1, _⟩ =>
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hfilt : pairs.filter (fun p => (⟨1, by omega⟩ : Fin 4) = p.1.castSucc ∨ (⟨1, by omega⟩ : Fin 4) = p.2.castSucc) =
                  pairs.filter (fun p => p.1 = 1 ∨ p.2 = 1) := by
                ext p; simp only [Finset.mem_filter, Fin.ext_iff, Fin.val_castSucc]; exact and_congr_right fun _ => or_congr eq_comm eq_comm
              rw [hfilt, hp_card 1]; norm_num
            | ⟨2, _⟩ =>
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hfilt : pairs.filter (fun p => (⟨2, by omega⟩ : Fin 4) = p.1.castSucc ∨ (⟨2, by omega⟩ : Fin 4) = p.2.castSucc) =
                  pairs.filter (fun p => p.1 = 2 ∨ p.2 = 2) := by
                ext p; simp only [Finset.mem_filter, Fin.ext_iff, Fin.val_castSucc]; exact and_congr_right fun _ => or_congr eq_comm eq_comm
              rw [hfilt, hp_card 2]; norm_num
            | ⟨3, _⟩ =>
              have h0 : wN v = 0 := by
                dsimp only [wN]
                rw [ite_eq_left (Fin.ext (by exact congrArg Fin.val hv))]
              simp [h0]
            | ⟨n + 4, hn⟩ => omega
        _ = 2 * ∑ v : M.Vertex, (wN v : ℝ) := (Finset.mul_sum ..).symm
    have hsum_3Na : (2 * ∑ v : M.Vertex, (wN v : ℝ)) - (∑ p ∈ pairs, (Pfn p : ℝ)) ≤ 3 * ((N : ℝ) * a) := by
      have hpairs_c : pairs.card = 3 := by decide
      calc (2 * ∑ v : M.Vertex, (wN v : ℝ)) - (∑ p ∈ pairs, (Pfn p : ℝ))
          = ∑ p ∈ pairs, ((∑ v ∈ Finset.univ.filter (fun v : M.Vertex =>
              col v = p.1.castSucc ∨ col v = p.2.castSucc), (wN v : ℝ)) - (Pfn p : ℝ)) := by
            rw [Finset.sum_sub_distrib, hsum_wN_pairs]
        _ ≤ ∑ _p ∈ pairs, (N : ℝ) * a := Finset.sum_le_sum fun p hp => by
            dsimp only [Pfn]; rw [dite_eq_left hp]; exact (hpair_bound p hp).choose_spec.2
        _ = 3 * ((N : ℝ) * a) := by simp [hpairs_c]
    have hsum_wN_le : ∑ v : M.Vertex, (wN v : ℝ) ≤ (N : ℝ) * W012 := by
      calc ∑ v : M.Vertex, (wN v : ℝ)
          ≤ ∑ v : M.Vertex, (N : ℝ) * (if col v = 3 then 0 else w v) :=
            Finset.sum_le_sum fun v _ => hwN_le v
        _ = (N : ℝ) * ∑ v : M.Vertex, (if col v = 3 then 0 else w v) := (Finset.mul_sum ..).symm
        _ = (N : ℝ) * W012 := by
            congr 1; dsimp only [W012, V012]; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ => by by_cases h : col v = 3 <;> simp [h]
    have hsum_wN_ge : (N : ℝ) * W012 - (Fintype.card M.Vertex : ℝ) ≤ ∑ v : M.Vertex, (wN v : ℝ) := by
      calc (N : ℝ) * W012 - (Fintype.card M.Vertex : ℝ)
          ≤ (N : ℝ) * W012 - (V012.card : ℝ) := by
            have : V012.card ≤ Fintype.card M.Vertex := Finset.card_le_univ V012
            have : (V012.card : ℝ) ≤ (Fintype.card M.Vertex : ℝ) := by exact_mod_cast this
            linarith
        _ = ∑ v ∈ V012, ((N : ℝ) * w v - 1) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [W012]
        _ ≤ ∑ v ∈ V012, (wN v : ℝ) := Finset.sum_le_sum fun v hv => hwN_gt v hv
        _ ≤ ∑ v : M.Vertex, (wN v : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
    -- Combine: `(3 * g) * (N * a) ≥ (2 * g) * (N * W012 - |V|) - 3 * (N * W012)`, divide by `N`.
    have hcomb : (2 * (g : ℝ)) * ((N : ℝ) * W012 - (Fintype.card M.Vertex : ℝ)) - 3 * ((N : ℝ) * W012) ≤
        (3 * (g : ℝ)) * ((N : ℝ) * a) := by
      nlinarith
    have hdiv : (2 * (g : ℝ)) * (W012 - (Fintype.card M.Vertex : ℝ) / (N : ℝ)) - 3 * W012 ≤
        (3 * (g : ℝ)) * a := by
      have h1 := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (le_of_lt hN_pos))
      field_simp [ne_of_gt hN_pos] at h1 ⊢
      linarith
    exact hdiv
  -- Send `N → ∞`.
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (2 * (g : ℝ) - 3) * W012 - (3 * (g : ℝ)) * a
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have h1 : (3 * (g : ℝ)) * a < (2 * (g : ℝ) - 3) * W012 := by
      have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 3 * (g : ℝ) by linarith)
      field_simp [ne_of_gt hg_pos] at this
      linarith
    linarith
  obtain ⟨N, hNgt⟩ := exists_nat_gt ((2 * (g : ℝ)) * (Fintype.card M.Vertex : ℝ) / ε)
  have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hN1
  have hbound := hstepN (N + 1) hN1
  have hmul : (2 * (g : ℝ)) * (Fintype.card M.Vertex : ℝ) < ε * ((N + 1 : ℕ) : ℝ) := by
    have : (2 * (g : ℝ)) * (Fintype.card M.Vertex : ℝ) / ε < ((N + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    linarith [(div_lt_iff₀ hε_pos).mp this]
  have hsmall : (2 * (g : ℝ)) * ((Fintype.card M.Vertex : ℝ) / ((N + 1 : ℕ) : ℝ)) < ε := by
    rw [show (2 * (g : ℝ)) * ((Fintype.card M.Vertex : ℝ) / ((N + 1 : ℕ) : ℝ)) =
      (2 * (g : ℝ)) * (Fintype.card M.Vertex : ℝ) / ((N + 1 : ℕ) : ℝ) by ring]
    exact (div_lt_iff₀ hNpos).mpr hmul
  dsimp only [ε] at hsmall
  linarith

/-- **Helium B6 Theorem 2.1(1) (Componentwise, No Connectedness Needed) —
All `3`-Colorable Planar Oriented Maps (`vecChiF ≤ 12 / 5`):**
Every properly `3`-colorable simple planar oriented combinatorial map `M` admits a random induced
DAG with marginal `5 / 12` and `HasFracAcyclicCover (12 / 5)`. -/
theorem threeColorable_planar_vecChiF_le_twelve_fifths_uncond (M : OrientedCombMap D)
    [Nonempty M.Vertex]
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (col : M.Vertex → Fin 3)
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e)) :
    HasRandomDAG (toDigraph M hS) (5 / 12) ∧
    (toDigraph M hS).HasFracAcyclicCover (12 / 5) := by
  have hrand : HasRandomDAG (toDigraph M hS) (5 / 12) := by
    rw [hasRandomDAG_iff_weighted_stability (toDigraph M hS) (by norm_num : (0 : ℝ) < 5 / 12)]
    intro w hw hsum
    let col4 : M.Vertex → Fin 4 := fun v => (col v).castSucc
    have hprop4 : ∀ e : M.FwdDarts, col4 (M.src e) ≠ col4 (M.tgt e) := fun e h =>
      hprop e (Fin.ext (by simpa [col4] using congrArg Fin.val h))
    obtain ⟨A, hA, hwt⟩ := threeColor_planar_master_weighted M hP hS col4 hprop4 false
      (by simp) w hw
    have huniv : Finset.univ.filter (fun v : M.Vertex => col4 v ≠ 3) = Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, col4]
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [huniv, hsum] at hwt
    exact ⟨A, hA, by simpa using hwt⟩
  exact ⟨hrand, by
    simpa [show (1 : ℝ) / (5 / 12) = 12 / 5 by norm_num] using
      hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 5 / 12) hrand⟩

/-- **Helium B6 Theorem 2.1(1) — All `3`-Colorable Planar Oriented Maps (`vecChiF ≤ 12 / 5`):**
Backward-compatible wrapper retaining `_hconn : M.numComps = 1`. -/
theorem threeColorable_planar_vecChiF_le_twelve_fifths (M : OrientedCombMap D)
    [Nonempty M.Vertex]
    (_hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (col : M.Vertex → Fin 3)
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e)) :
    HasRandomDAG (toDigraph M hS) (5 / 12) ∧
    (toDigraph M hS).HasFracAcyclicCover (12 / 5) :=
  threeColorable_planar_vecChiF_le_twelve_fifths_uncond M hP hS col hprop

/-- **Helium B6 Theorem 2.1(2) (Componentwise, No Connectedness Needed) —
`3`-Colorable Planar, No Bichromatic `C₄` (`vecChiF ≤ 2`):**
Every properly `3`-colorable simple planar oriented combinatorial map `M` with no bichromatic
directed `4`-cycle admits a random induced DAG with marginal `1 / 2` and
`HasFracAcyclicCover 2`. -/
theorem threeColorable_planar_noBichromC4_vecChiF_le_two_uncond (M : OrientedCombMap D)
    [Nonempty M.Vertex]
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (col : M.Vertex → Fin 3)
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e))
    (hnoC4 : ∀ u₁ u₂ u₃ u₄ : M.Vertex,
      (toDigraph M hS).adj u₁ u₂ → (toDigraph M hS).adj u₂ u₃ →
      (toDigraph M hS).adj u₃ u₄ → (toDigraph M hS).adj u₄ u₁ →
      ¬ (col u₁ = col u₃ ∧ col u₂ = col u₄)) :
    HasRandomDAG (toDigraph M hS) (1 / 2) ∧
    (toDigraph M hS).HasFracAcyclicCover 2 := by
  have hrand : HasRandomDAG (toDigraph M hS) (1 / 2) := by
    rw [hasRandomDAG_iff_weighted_stability (toDigraph M hS) (by norm_num : (0 : ℝ) < 1 / 2)]
    intro w hw hsum
    let col4 : M.Vertex → Fin 4 := fun v => (col v).castSucc
    have hprop4 : ∀ e : M.FwdDarts, col4 (M.src e) ≠ col4 (M.tgt e) := fun e h =>
      hprop e (Fin.ext (by simpa [col4] using congrArg Fin.val h))
    have hno4 : ∀ u₁ u₂ u₃ u₄ : M.Vertex,
        (toDigraph M hS).adj u₁ u₂ → (toDigraph M hS).adj u₂ u₃ →
        (toDigraph M hS).adj u₃ u₄ → (toDigraph M hS).adj u₄ u₁ →
        ¬ (col4 u₁ = col4 u₃ ∧ col4 u₂ = col4 u₄) := fun u₁ u₂ u₃ u₄ h1 h2 h3 h4 ⟨hc1, hc2⟩ =>
      hnoC4 u₁ u₂ u₃ u₄ h1 h2 h3 h4
        ⟨Fin.ext (by simpa [col4] using congrArg Fin.val hc1),
         Fin.ext (by simpa [col4] using congrArg Fin.val hc2)⟩
    obtain ⟨A, hA, hwt⟩ := threeColor_planar_master_weighted M hP hS col4 hprop4 true
      (fun _ => hno4) w hw
    have huniv : Finset.univ.filter (fun v : M.Vertex => col4 v ≠ 3) = Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, col4]
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [huniv, hsum] at hwt
    exact ⟨A, hA, by simpa using hwt⟩
  exact ⟨hrand, by
    simpa [show (1 : ℝ) / (1 / 2) = 2 by norm_num] using
      hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 1 / 2) hrand⟩

/-- **Helium B6 Theorem 2.1(2) — `3`-Colorable Planar, No Bichromatic `C₄` (`vecChiF ≤ 2`):**
Backward-compatible wrapper retaining `_hconn : M.numComps = 1`. -/
theorem threeColorable_planar_noBichromC4_vecChiF_le_two (M : OrientedCombMap D)
    [Nonempty M.Vertex]
    (_hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (col : M.Vertex → Fin 3)
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e))
    (hnoC4 : ∀ u₁ u₂ u₃ u₄ : M.Vertex,
      (toDigraph M hS).adj u₁ u₂ → (toDigraph M hS).adj u₂ u₃ →
      (toDigraph M hS).adj u₃ u₄ → (toDigraph M hS).adj u₄ u₁ →
      ¬ (col u₁ = col u₃ ∧ col u₂ = col u₄)) :
    HasRandomDAG (toDigraph M hS) (1 / 2) ∧
    (toDigraph M hS).HasFracAcyclicCover 2 :=
  threeColorable_planar_noBichromC4_vecChiF_le_two_uncond M hP hS col hprop hnoC4

/-- **Helium B6 Theorem 2.1(3) (Componentwise, No Connectedness Needed) —
Almost-`3`-Colorable Threshold & Extremal Mass Barrier:**
For every properly `4`-colorable simple planar oriented combinatorial map `M` and every vertex
probability weight `w` (`w ≥ 0`, `∑ w = 1`), there is an induced DAG of weight at least
`(5 / 12) * (1 - w(V₃))`; in particular, `w(V₃) < 1 / 25` forces `a_w(M) > 2 / 5`. -/
theorem fourColorable_planar_extremal_mass_barrier_uncond (M : OrientedCombMap D)
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (col : M.Vertex → Fin 4)
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e))
    (w : M.Vertex → ℝ) (hw : ∀ v : M.Vertex, 0 ≤ w v) (hsum : ∑ v : M.Vertex, w v = 1) :
    (∃ A : Finset M.Vertex, (toDigraph M hS).IsAcyclic A ∧
      (5 / 12 : ℝ) * (1 - ∑ v ∈ Finset.univ.filter (fun v : M.Vertex => col v = 3), w v) ≤
        ∑ v ∈ A, w v) ∧
    ((∑ v ∈ Finset.univ.filter (fun v : M.Vertex => col v = 3), w v) < 1 / 25 →
      ∃ A : Finset M.Vertex, (toDigraph M hS).IsAcyclic A ∧ (2 / 5 : ℝ) < ∑ v ∈ A, w v) := by
  obtain ⟨A, hA, hwt⟩ := threeColor_planar_master_weighted M hP hS col hprop false (by simp) w hw
  have hpart : ∑ v ∈ Finset.univ.filter (fun v : M.Vertex => col v ≠ 3), w v +
      ∑ v ∈ Finset.univ.filter (fun v : M.Vertex => col v = 3), w v = 1 := by
    rw [← hsum, add_comm]
    exact Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset M.Vertex) (fun v => col v = 3) w
  have hge : (5 / 12 : ℝ) * (1 - ∑ v ∈ Finset.univ.filter (fun v : M.Vertex => col v = 3), w v) ≤
      ∑ v ∈ A, w v := by
    simp only [Bool.false_eq_true, ↓reduceIte] at hwt
    linarith
  exact ⟨⟨A, hA, hge⟩, fun hlt => ⟨A, hA, by linarith⟩⟩

/-- **Helium B6 Theorem 2.1(3) — Almost-`3`-Colorable Threshold & Extremal Mass Barrier:**
Backward-compatible wrapper retaining `_hconn : M.numComps = 1`. -/
theorem fourColorable_planar_extremal_mass_barrier (M : OrientedCombMap D)
    (_hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (col : M.Vertex → Fin 4)
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e))
    (w : M.Vertex → ℝ) (hw : ∀ v : M.Vertex, 0 ≤ w v) (hsum : ∑ v : M.Vertex, w v = 1) :
    (∃ A : Finset M.Vertex, (toDigraph M hS).IsAcyclic A ∧
      (5 / 12 : ℝ) * (1 - ∑ v ∈ Finset.univ.filter (fun v : M.Vertex => col v = 3), w v) ≤
        ∑ v ∈ A, w v) ∧
    ((∑ v ∈ Finset.univ.filter (fun v : M.Vertex => col v = 3), w v) < 1 / 25 →
      ∃ A : Finset M.Vertex, (toDigraph M hS).IsAcyclic A ∧ (2 / 5 : ℝ) < ∑ v ∈ A, w v) :=
  fourColorable_planar_extremal_mass_barrier_uncond M hP hS col hprop w hw hsum

end MainTheorems

/-! ## Section 4: General Planar `m`-Color Palette Weight Bound (`Astra #121 §4.3`) -/

section GeneralPaletteBound

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Lifting a simple directed cycle from a component of an edge-filtered submap `M'` back to `M`
preserves simplicity and cardinality. -/
private lemma isSimpleDicycle_lift_compSub (M : OrientedCombMap D)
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
  let projC : Mc.Vertex → M.Vertex :=
    Quotient.lift (fun x => M.vertOf x.1.1) fun x y hsc =>
      (hveq' x.1 y.1).mp ((compSub_vertOf_eq_iff M'.toCombMap c x y).mp (orbitOf_eq_iff.mpr hsc))
  have hproj_inj : Function.Injective projC := by
    intro q₁ q₂ h
    obtain ⟨x, rfl⟩ := orbitOf_surjective Mc.σ q₁
    obtain ⟨y, rfl⟩ := orbitOf_surjective Mc.σ q₂
    exact (compSub_vertOf_eq_iff M'.toCombMap c x y).mpr ((hveq' x.1 y.1).mpr h)
  have hsrc : ∀ e : Mc.FwdDarts, M.src (lift e) = projC (Mc.src e) := fun _ => rfl
  have htgt : ∀ e : Mc.FwdDarts, M.tgt (lift e) = projC (Mc.tgt e) := fun e => by
    change M.vertOf (M.α e.1.1.1) = M.vertOf (M'.α e.1.1).1
    rw [hα']
  have hout_eq : ∀ (A : Finset Mc.FwdDarts) (v : M.Vertex),
      M.outDegC (A.image lift) v =
        if h : ∃ w : Mc.Vertex, projC w = v then Mc.outDegC A h.choose else 0 := by
    intro A v
    unfold OrientedCombMap.outDegC
    split_ifs with hv
    · refine (Finset.card_bij (fun e _ => lift e)
        (fun e he => by
          obtain ⟨heA, hs⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heA, rfl⟩, by
            rw [hsrc, hs, hv.choose_spec]⟩)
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
      M.inDegC (A.image lift) v =
        if h : ∃ w : Mc.Vertex, projC w = v then Mc.inDegC A h.choose else 0 := by
    intro A v
    unfold OrientedCombMap.inDegC
    split_ifs with hv
    · refine (Finset.card_bij (fun e _ => lift e)
        (fun e he => by
          obtain ⟨heA, ht⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heA, rfl⟩, by
            rw [htgt, ht, hv.choose_spec]⟩)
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
      ext e'
      simp only [Finset.mem_image, A, Finset.mem_filter]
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
      have hch : hex.choose = w := hproj_inj hex.choose_spec
      rwa [hch] at hbal
    have hA_eq : A = Cc := hCc.2.2 A (Finset.filter_subset _ _) ⟨hA_ne, hA_bal⟩
    rw [← hA_img, hA_eq]

/-- For ANY proper `m`-coloring of a simple oriented planar map `M`, every bichromatic simple
directed cycle has length at least `4` (and at least `6` if `M` has no bichromatic `C₄`). -/
theorem bipartite_simpleDicycle_card_ge_general (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    {m : ℕ} {col : M.Vertex → Fin m}
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e))
    {i j : Fin m}
    {C : Finset M.FwdDarts} (hC : M.IsSimpleDicycle C)
    (hbi : ∀ e ∈ C, (col (M.src e) = i ∨ col (M.src e) = j) ∧
      (col (M.tgt e) = i ∨ col (M.tgt e) = j)) :
    4 ≤ C.card ∧
    ((∀ u₁ u₂ u₃ u₄ : M.Vertex,
      (toDigraph M hS).adj u₁ u₂ → (toDigraph M hS).adj u₂ u₃ →
      (toDigraph M hS).adj u₃ u₄ → (toDigraph M hS).adj u₄ u₁ →
      ¬ (col u₁ = col u₃ ∧ col u₂ = col u₄)) → 6 ≤ C.card) := by
  obtain ⟨k, e, hk1, hcard, hmem, _, hstep⟩ := simpleDicycle_cycle_walk M hC
  rw [← hcard]
  have hOr := toDigraph_isOriented M hS
  have halt : ∀ r : ℕ, (hr : r < k) →
      col (M.src (e ⟨r, hr⟩)) =
        if r % 2 = 0 then col (M.src (e ⟨0, hk1⟩))
        else if col (M.src (e ⟨0, hk1⟩)) = i then j else i := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ihr =>
      intro hr
      have hprev := ihr (by omega)
      have hs : M.tgt (e ⟨r, by omega⟩) = M.src (e ⟨r + 1, hr⟩) := by
        have := hstep ⟨r, by omega⟩
        rwa [show (⟨(r + 1) % k, Nat.mod_lt _ hk1⟩ : Fin k) = ⟨r + 1, hr⟩ from
          Fin.ext (Nat.mod_eq_of_lt hr)] at this
      have hne : col (M.src (e ⟨r, by omega⟩)) ≠ col (M.src (e ⟨r + 1, hr⟩)) := by
        rw [← hs]; exact hprop _
      have h0mem := (hbi (e ⟨0, hk1⟩) (hmem _)).1
      have hrmem := (hbi (e ⟨r + 1, hr⟩) (hmem _)).1
      by_cases hpar : r % 2 = 0
      · have hpar' : (r + 1) % 2 ≠ 0 := by omega
        simp only [hpar, ↓reduceIte] at hprev
        simp only [hpar', ↓reduceIte]
        rcases h0mem with h0 | h0 <;> rcases hrmem with hr' | hr' <;> simp_all
      · have hpar' : (r + 1) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte] at hprev
        simp only [hpar', ↓reduceIte]
        rcases h0mem with h0 | h0 <;> rcases hrmem with hr' | hr' <;> simp_all
  have heven : k % 2 = 0 := by
    by_contra hodd
    have hlast := halt (k - 1) (by omega)
    have hpar_last : (k - 1) % 2 = 0 := by omega
    simp only [hpar_last, ↓reduceIte] at hlast
    have hclose : M.tgt (e ⟨k - 1, by omega⟩) = M.src (e ⟨0, hk1⟩) := by
      have := hstep ⟨k - 1, by omega⟩
      rwa [show (⟨(k - 1 + 1) % k, Nat.mod_lt _ hk1⟩ : Fin k) = ⟨0, hk1⟩ from
        Fin.ext (by dsimp only; rw [Nat.sub_add_cancel hk1, Nat.mod_self])] at this
    have hne := hprop (e ⟨k - 1, by omega⟩)
    rw [hclose, hlast] at hne; exact hne rfl
  have hne2 : k ≠ 2 := by
    intro h2
    have h01 : M.tgt (e ⟨0, hk1⟩) = M.src (e ⟨1, by omega⟩) := by
      have := hstep ⟨0, hk1⟩
      rwa [show (⟨(0 + 1) % k, Nat.mod_lt _ hk1⟩ : Fin k) = ⟨1, by omega⟩ from
        Fin.ext (by simp [h2])] at this
    have h10 : M.tgt (e ⟨1, by omega⟩) = M.src (e ⟨0, hk1⟩) := by
      have := hstep ⟨1, by omega⟩
      rwa [show (⟨(1 + 1) % k, Nat.mod_lt _ hk1⟩ : Fin k) = ⟨0, hk1⟩ from
        Fin.ext (by simp [h2])] at this
    exact hOr _ _ ⟨e ⟨0, hk1⟩, rfl, h01⟩ ⟨e ⟨1, by omega⟩, rfl, h10⟩
  have hge4 : 4 ≤ k := by omega
  refine ⟨hge4, fun hno4 => ?_⟩
  have hne4 : k ≠ 4 := by
    intro h4
    have hst : ∀ r : ℕ, (hr : r < 4) →
        (toDigraph M hS).adj (M.src (e ⟨r, by omega⟩)) (M.src (e ⟨(r + 1) % 4, by omega⟩)) := by
      intro r hr
      refine ⟨e ⟨r, by omega⟩, rfl, ?_⟩
      have := hstep ⟨r, by omega⟩
      have hidx : (⟨(r + 1) % k, Nat.mod_lt _ hk1⟩ : Fin k) = ⟨(r + 1) % 4, by omega⟩ :=
        Fin.ext (by dsimp only; rw [h4])
      rwa [hidx] at this
    have hc02 : col (M.src (e ⟨0, by omega⟩)) = col (M.src (e ⟨2, by omega⟩)) := by
      have := halt 2 (by omega); simpa using this.symm
    have hc13 : col (M.src (e ⟨1, by omega⟩)) = col (M.src (e ⟨3, by omega⟩)) := by
      have h1 := halt 1 (by omega); have h3 := halt 3 (by omega)
      simp only [show (1 : ℕ) % 2 ≠ 0 by omega, ↓reduceIte] at h1 h3
      exact h1.trans h3.symm
    exact hno4 _ _ _ _ (hst 0 (by omega)) (hst 1 (by omega)) (hst 2 (by omega)) (hst 3 (by omega))
      ⟨hc02, hc13⟩
  omega

/-- **Astra #121 §4.3 — General Planar `m`-Color Palette Weight Bound:**
For every simple planar oriented combinatorial map `M` properly colored with `m ≥ 2` colors in
which every bichromatic simple directed cycle has length at least `g ≥ 1`, and every nonnegative
vertex weight `w : M.Vertex → ℝ` of total weight `W = ∑ v, w v`, there exists an induced DAG
`A ⊆ M.Vertex` of weight at least `((m - 1) - 3 / g) / C(m, 2) * W` (equivalently
`((m - 1) - 3 / g) / (m * (m - 1) / 2) * W`). -/
theorem planar_mColor_palette_weighted_bound (M : OrientedCombMap D)
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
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
      (((m : ℝ) - 1) - 3 / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ) * (∑ v : M.Vertex, w v) ≤
        ∑ v ∈ A, w v := by
  let Dm := toDigraph M hS
  let W : ℝ := ∑ v : M.Vertex, w v
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun v _ => hw v
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hch_pos : 0 < m.choose 2 := Nat.choose_pos hm
  have hchR_pos : (0 : ℝ) < ((m.choose 2 : ℕ) : ℝ) := by exact_mod_cast hch_pos
  by_cases hcoeff : ((m : ℝ) - 1) - 3 / (g : ℝ) ≤ 0
  · refine ⟨∅, Dm.isAcyclic_empty, ?_⟩
    simp only [Finset.sum_empty]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hcoeff hchR_pos.le) hW_nn
  push Not at hcoeff
  have hnum_pos : (0 : ℝ) < ((m : ℝ) - 1) * (g : ℝ) - 3 := by
    have h1 := mul_lt_mul_of_pos_right hcoeff hg_pos
    rw [zero_mul, sub_mul, div_mul_cancel₀ _ (ne_of_gt hg_pos)] at h1
    exact h1
  let Acyc : Finset (Finset M.Vertex) := Finset.univ.filter Dm.IsAcyclic
  have hAcyc_ne : Acyc.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Dm.isAcyclic_empty⟩⟩
  let a : ℝ := Acyc.sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
  obtain ⟨Aopt, hAopt_mem, hAopt_eq⟩ := Finset.exists_mem_eq_sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
  have hAopt_acyc : Dm.IsAcyclic Aopt := (Finset.mem_filter.mp hAopt_mem).2
  have hle_a : ∀ X : Finset M.Vertex, Dm.IsAcyclic X → ∑ v ∈ X, w v ≤ a := fun X hX =>
    Finset.le_sup' (fun X => ∑ v ∈ X, w v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX⟩)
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
        obtain ⟨hp_p, hpc⟩ := Finset.mem_filter.mp hp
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
  suffices hgoal : (((m : ℝ) - 1) - 3 / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ) * W ≤ a by
    exact ⟨Aopt, hAopt_acyc, hAopt_eq.symm ▸ hgoal⟩
  have hstepN : ∀ N : ℕ, 1 ≤ N →
      (((m : ℝ) - 1) * (g : ℝ) - 3) * (W - (Fintype.card M.Vertex : ℝ) / (N : ℝ)) ≤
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
      obtain ⟨S, M', hP', hS', hdir', hα', hveq', hkeep', _⟩ :=
        exists_submap_of_edgePred M keep hP hS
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
                  obtain ⟨hsim, hcard⟩ := isSimpleDicycle_lift_compSub M S M' hdir' hα' hveq' c (hCc c idx)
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
        have hbi_le : ∀ {α β : Type _} [DecidableEq β] (s : Finset α) (t : α → Finset β) (f : β → ℕ),
            ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
          intro α β _ s t f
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
        exists_fas_hit_of_not_acyclic M hS S M' hdir' hα' hveq' U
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
    have hP_cap : (g : ℝ) * (∑ p ∈ pairs, (Pfn p : ℝ)) ≤ 3 * (∑ v : M.Vertex, (wN v : ℝ)) := by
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
      have hnat : g * (∑ p ∈ pairs, Pfn p) ≤ 3 * ∑ v : M.Vertex, wN v := by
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
          _ ≤ 3 * ∑ v : M.Vertex, wN v := planar_layer_capacity_le_three_mul M hP hS wN
      exact_mod_cast hnat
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
    have hcomb1 : (((m : ℝ) - 1) * (g : ℝ) - 3) * (∑ v : M.Vertex, (wN v : ℝ)) ≤
        (g : ℝ) * ((m.choose 2 : ℕ) : ℝ) * ((N : ℝ) * a) := by
      have hmulg := mul_le_mul_of_nonneg_left hsum_cNa hg_pos.le
      nlinarith
    have hcomb2 : (((m : ℝ) - 1) * (g : ℝ) - 3) * ((N : ℝ) * W - (Fintype.card M.Vertex : ℝ)) ≤
        (g : ℝ) * ((m.choose 2 : ℕ) : ℝ) * ((N : ℝ) * a) :=
      (mul_le_mul_of_nonneg_left hsum_wN_ge hnum_pos.le).trans hcomb1
    have hdiv := mul_le_mul_of_nonneg_left hcomb2 (inv_nonneg.mpr hN_pos.le)
    field_simp [ne_of_gt hN_pos] at hdiv ⊢
    linarith
  by_contra hlt
  push Not at hlt
  let K : ℝ := ((m : ℝ) - 1) * (g : ℝ) - 3
  let ε : ℝ := K * W - (g : ℝ) * ((m.choose 2 : ℕ) : ℝ) * a
  have hε_pos : 0 < ε := by
    have h1 := mul_lt_mul_of_pos_left hlt (mul_pos hg_pos hchR_pos)
    have h2 : (g : ℝ) * ((m.choose 2 : ℕ) : ℝ) *
        ((((m : ℝ) - 1) - 3 / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ) * W) = K * W := by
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

/-- **General Planar `m`-Color Palette Fractional Dichromatic Corollary:**
When `((m - 1) - 3 / g) > 0`, the weighted palette bound immediately yields `HasRandomDAG` and
`HasFracAcyclicCover` with the reciprocal fractional dichromatic bound
`C(m, 2) / ((m - 1) - 3 / g)`. -/
theorem planar_mColor_palette_vecChiF_le (M : OrientedCombMap D)
    [Nonempty M.Vertex]
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {m g : ℕ} (hm : 2 ≤ m) (hg : 1 ≤ g)
    (hpos : 0 < ((m : ℝ) - 1) - 3 / (g : ℝ))
    (col : M.Vertex → Fin m)
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e))
    (hgirth : ∀ (i j : Fin m) (C : Finset M.FwdDarts),
      M.IsSimpleDicycle C →
      (∀ e ∈ C, (col (M.src e) = i ∨ col (M.src e) = j) ∧
        (col (M.tgt e) = i ∨ col (M.tgt e) = j)) →
      g ≤ C.card) :
    let p : ℝ := (((m : ℝ) - 1) - 3 / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ)
    HasRandomDAG (toDigraph M hS) p ∧ (toDigraph M hS).HasFracAcyclicCover (1 / p) := by
  have hch_pos : (0 : ℝ) < ((m.choose 2 : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hp_pos : 0 < (((m : ℝ) - 1) - 3 / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ) :=
    div_pos hpos hch_pos
  have hrand : HasRandomDAG (toDigraph M hS)
      ((((m : ℝ) - 1) - 3 / (g : ℝ)) / ((m.choose 2 : ℕ) : ℝ)) := by
    rw [hasRandomDAG_iff_weighted_stability (toDigraph M hS) hp_pos]
    intro w hw hsum
    obtain ⟨A, hA, hwt⟩ := planar_mColor_palette_weighted_bound M hP hS hm hg col hprop hgirth w hw
    rw [hsum, mul_one] at hwt
    exact ⟨A, hA, hwt⟩
  exact ⟨hrand, hasFracAcyclicCover_of_hasRandomDAG hp_pos hrand⟩

/-- **Direct `4`-Color No-Bichromatic-`C₄` Planar Bound (`(m, g) = (4, 6) ⇒ vecChiF ≤ 12 / 5`):**
Direct specialization of `planar_mColor_palette_vecChiF_le` bypassing any real cycle-packing
duality premise. -/
theorem fourColorable_planar_noBichromC4_vecChiF_le_twelve_fifths (M : OrientedCombMap D)
    [Nonempty M.Vertex]
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (col : M.Vertex → Fin 4)
    (hprop : ∀ e : M.FwdDarts, col (M.src e) ≠ col (M.tgt e))
    (hnoC4 : ∀ u₁ u₂ u₃ u₄ : M.Vertex,
      (toDigraph M hS).adj u₁ u₂ → (toDigraph M hS).adj u₂ u₃ →
      (toDigraph M hS).adj u₃ u₄ → (toDigraph M hS).adj u₄ u₁ →
      ¬ (col u₁ = col u₃ ∧ col u₂ = col u₄)) :
    HasRandomDAG (toDigraph M hS) (5 / 12) ∧
    (toDigraph M hS).HasFracAcyclicCover (12 / 5) := by
  have hgirth : ∀ (i j : Fin 4) (C : Finset M.FwdDarts),
      M.IsSimpleDicycle C →
      (∀ e ∈ C, (col (M.src e) = i ∨ col (M.src e) = j) ∧
        (col (M.tgt e) = i ∨ col (M.tgt e) = j)) →
      6 ≤ C.card := fun i j C hC hbi =>
    (bipartite_simpleDicycle_card_ge_general M hS hprop hC hbi).2 hnoC4
  have h := planar_mColor_palette_vecChiF_le M hP hS (m := 4) (g := 6) (by decide) (by decide)
    (by norm_num) col hprop hgirth
  have hp : ((((4 : ℕ) : ℝ) - 1) - 3 / ((6 : ℕ) : ℝ)) / (((4 : ℕ).choose 2 : ℕ) : ℝ) = 5 / 12 := by
    norm_num [Nat.choose]
  have hinv : (1 : ℝ) / (5 / 12) = 12 / 5 := by norm_num
  simpa only [hp, hinv] using h

end GeneralPaletteBound

/-! ## Section 5: Planar Weighted Hoffman & Triangle-Free Subcubic Spectral Bounds (`Astra #121 §4.3`) -/

section PlanarAndSubcubicSpectra

/-- **General `c`-Colorable Weighted Hoffman Eigenvalue Bound (`μ_min ≤ -1 / (c - 1)`):**
For every nonempty finite real symmetric weight matrix `W` with strictly positive row sums
`wdeg W v > 0` and any proper `c`-coloring (`c ≥ 2`, zero weight on monochromatic pairs),
the minimum eigenvalue of the normalized adjacency matrix `D⁻¹/² W D⁻¹/²` satisfies
`μ_min ≤ -1 / (c - 1)`. -/
theorem weighted_hoffman_minEig_le_of_coloring {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hdeg : ∀ v : V, 0 < SpectralGap.wdeg W v)
    {c : ℕ} (hc : 2 ≤ c)
    (col : V → Fin c) (hprop : ∀ u v : V, col u = col v → W u v = 0) :
    SpectralGap.minEig (SpectralGap.normAdj_isHermitian hW) ≤ -1 / ((c : ℝ) - 1) := by
  set M := SpectralGap.normAdj W
  have hM : M.IsHermitian := SpectralGap.normAdj_isHermitian hW
  -- First establish strict negativity `μ_min < 0` via the Rayleigh quotient of `e_{u₀} - e_{v₀}`
  -- for a strictly positive off-diagonal entry `W u₀ v₀ > 0`.
  have hμ_neg : SpectralGap.minEig hM < 0 := by
    obtain ⟨u₀⟩ := ‹Nonempty V›
    have hpos_sum : 0 < ∑ v : V, W u₀ v := hdeg u₀
    have hex_pos : ∃ v₀ : V, 0 < W u₀ v₀ := by
      by_contra hno; push Not at hno
      have hle : ∑ v : V, W u₀ v ≤ 0 := Finset.sum_nonpos fun v _ => hno v
      linarith
    obtain ⟨v₀, hv₀_pos⟩ := hex_pos
    have huv_ne : u₀ ≠ v₀ := fun heq => by
      subst heq
      have h0 := hprop u₀ u₀ rfl
      linarith
    let x : V → ℝ := fun z => if z = u₀ then 1 else if z = v₀ then -1 else 0
    have hxx : x ⬝ᵥ x = 2 := by
      simp only [dotProduct, x]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v₀⟩)]
      have hrest : ∑ z ∈ (Finset.univ.erase u₀).erase v₀,
          (if z = u₀ then (1 : ℝ) else if z = v₀ then -1 else 0) *
          (if z = u₀ then (1 : ℝ) else if z = v₀ then -1 else 0) = 0 :=
        Finset.sum_eq_zero fun z hz => by
          have hz1 : z ≠ v₀ := (Finset.mem_erase.mp hz).1
          have hz2 : z ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
          simp [hz1, hz2]
      rw [hrest]
      simp [huv_ne.symm]
      norm_num
    have hMu : M u₀ u₀ = 0 := by simp [M, SpectralGap.normAdj, hprop u₀ u₀ rfl]
    have hMv : M v₀ v₀ = 0 := by simp [M, SpectralGap.normAdj, hprop v₀ v₀ rfl]
    have hMuv_pos : 0 < M u₀ v₀ := by
      simp only [M, SpectralGap.normAdj, Matrix.of_apply]
      have hsu : 0 < (Real.sqrt (SpectralGap.wdeg W u₀))⁻¹ :=
        inv_pos.mpr (Real.sqrt_pos.mpr (hdeg u₀))
      have hsv : 0 < (Real.sqrt (SpectralGap.wdeg W v₀))⁻¹ :=
        inv_pos.mpr (Real.sqrt_pos.mpr (hdeg v₀))
      exact mul_pos (mul_pos hsu hv₀_pos) hsv
    have hMvu_eq : M v₀ u₀ = M u₀ v₀ := by
      have h := congr_fun (congr_fun hM.eq u₀) v₀
      simpa [Matrix.conjTranspose_apply, star_trivial] using h
    have hMx : ∀ z : V, (M *ᵥ x) z = M z u₀ - M z v₀ := by
      intro z
      simp only [Matrix.mulVec, dotProduct, x]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v₀⟩)]
      have hrest : ∑ w ∈ (Finset.univ.erase u₀).erase v₀,
          M z w * (if w = u₀ then (1 : ℝ) else if w = v₀ then -1 else 0) = 0 :=
        Finset.sum_eq_zero fun w hw => by
          have hw1 : w ≠ v₀ := (Finset.mem_erase.mp hw).1
          have hw2 : w ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
          simp [hw1, hw2]
      rw [hrest]
      simp [huv_ne.symm]
      ring
    have hxMx : x ⬝ᵥ (M *ᵥ x) = -(2 * M u₀ v₀) := by
      simp only [dotProduct, hMx, x]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v₀⟩)]
      have hrest : ∑ z ∈ (Finset.univ.erase u₀).erase v₀,
          (if z = u₀ then (1 : ℝ) else if z = v₀ then -1 else 0) * (M z u₀ - M z v₀) = 0 :=
        Finset.sum_eq_zero fun z hz => by
          have hz1 : z ≠ v₀ := (Finset.mem_erase.mp hz).1
          have hz2 : z ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
          simp [hz1, hz2]
      rw [hrest]
      simp [huv_ne.symm, hMu, hMv, hMvu_eq]
      ring
    have hray := SpectralGap.minEig_le_rayleigh hM x
    rw [hxx, hxMx] at hray
    linarith
  have hhoff := SpectralGap.weighted_hoffman_chromatic_bound hW hdeg hμ_neg col hprop
  have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  have hneg_pos : (0 : ℝ) < -SpectralGap.minEig hM := by linarith
  have h1 : 1 / (-SpectralGap.minEig hM) ≤ (c : ℝ) - 1 := by linarith
  have h2 : 1 ≤ ((c : ℝ) - 1) * (-SpectralGap.minEig hM) := by
    have := (div_le_iff₀ hneg_pos).mp h1
    linarith
  have h3 : 1 / ((c : ℝ) - 1) ≤ -SpectralGap.minEig hM := (div_le_iff₀ hc1_pos).mpr (by linarith)
  rw [neg_div]
  linarith

/-- **Planar Weighted Hoffman Spectral Bound (`μ_min(D⁻¹/² W D⁻¹/²) ≤ -1 / 4`):**
For every nonempty simple planar combinatorial map `M` and every real symmetric weight matrix `W`
supported on edges of `M` with all row sums strictly positive, Heawood's algebraic 5-color theorem
(`CombMap.planar_five_colorable`) forces **`μ_min(D⁻¹/² W D⁻¹/²) ≤ -1 / 4`**! -/
theorem planar_weighted_normAdj_minEig_le_neg_quarter {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) [Nonempty M.Vertex]
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {W : Matrix M.Vertex M.Vertex ℝ} (hW : W.IsHermitian)
    (hdeg : ∀ v : M.Vertex, 0 < SpectralGap.wdeg W v)
    (hsupp : ∀ u v : M.Vertex, W u v ≠ 0 → ∃ d : D, M.vertOf d = u ∧ M.vertOf (M.α d) = v) :
    SpectralGap.minEig (SpectralGap.normAdj_isHermitian hW) ≤ -(1 / 4 : ℝ) := by
  obtain ⟨col, hcol⟩ := M.planar_five_colorable hP hS
  have hprop : ∀ u v : M.Vertex, col u = col v → W u v = 0 := by
    intro u v huv
    by_contra hne
    obtain ⟨d, rfl, rfl⟩ := hsupp u v hne
    exact hcol d huv
  have h := weighted_hoffman_minEig_le_of_coloring hW hdeg (by decide : 2 ≤ 5) col hprop
  norm_num at h
  linarith

/-- Real `{0, 1}` adjacency matrix of a finite simple graph `G`. -/
noncomputable def simpleGraphAdjMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Matrix V V ℝ :=
  Matrix.of fun u v => if G.Adj u v then 1 else 0

lemma simpleGraphAdjMatrix_isHermitian {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    (simpleGraphAdjMatrix G).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, simpleGraphAdjMatrix, Matrix.of_apply,
    G.adj_comm]

/-- **Triangle-Free Subcubic Regular Spectral Bound (`λ_min(A_G) ≤ -(5 / 9) * d`):**
For every nonempty finite triangle-free `d`-regular simple graph `G` with `1 ≤ d ≤ 3`, combining
**Staton's `5 / 14` Theorem** (`IndependentSets.staton_subcubic_triangleFree_indep`) with
**Hoffman's Ratio Bound** (`SpectralGap.hoffman_ratio_bound`) proves
**`λ_min(A_G) ≤ -(5 / 9) * d`**! -/
theorem triangleFree_subcubic_regular_minEig_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (htf : G.CliqueFree 3) (hreg : ∀ v : V, G.degree v = d) :
    SpectralGap.minEig (simpleGraphAdjMatrix_isHermitian G) ≤ -(5 / 9 : ℝ) * (d : ℝ) := by
  let A := simpleGraphAdjMatrix G
  have hA : A.IsHermitian := simpleGraphAdjMatrix_isHermitian G
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hrow : ∀ v : V, ∑ u : V, A v u = (d : ℝ) := by
    intro v
    calc ∑ u : V, A v u
        = ∑ u : V, if u ∈ G.neighborFinset v then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun u _ => by simp [A, simpleGraphAdjMatrix, SimpleGraph.mem_neighborFinset]
      _ = ((G.neighborFinset v).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (d : ℝ) := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  have hlam_neg : SpectralGap.minEig hA < 0 := by
    obtain ⟨u₀⟩ := ‹Nonempty V›
    have hnb_pos : 0 < (G.neighborFinset u₀).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u₀]; omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hnb_pos
    have hadj : G.Adj u₀ v₀ := (SimpleGraph.mem_neighborFinset G u₀ v₀).mp hv₀
    have huv_ne : u₀ ≠ v₀ := G.ne_of_adj hadj
    let x : V → ℝ := fun z => if z = u₀ then 1 else if z = v₀ then -1 else 0
    have hxx : x ⬝ᵥ x = 2 := by
      simp only [dotProduct, x]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v₀⟩)]
      have hrest : ∑ z ∈ (Finset.univ.erase u₀).erase v₀,
          (if z = u₀ then (1 : ℝ) else if z = v₀ then -1 else 0) *
          (if z = u₀ then (1 : ℝ) else if z = v₀ then -1 else 0) = 0 :=
        Finset.sum_eq_zero fun z hz => by
          have hz1 : z ≠ v₀ := (Finset.mem_erase.mp hz).1
          have hz2 : z ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
          simp [hz1, hz2]
      rw [hrest]; simp [huv_ne.symm]; norm_num
    have hAx : ∀ z : V, (A *ᵥ x) z = A z u₀ - A z v₀ := by
      intro z
      simp only [Matrix.mulVec, dotProduct, x]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v₀⟩)]
      have hrest : ∑ w ∈ (Finset.univ.erase u₀).erase v₀,
          A z w * (if w = u₀ then (1 : ℝ) else if w = v₀ then -1 else 0) = 0 :=
        Finset.sum_eq_zero fun w hw => by
          have hw1 : w ≠ v₀ := (Finset.mem_erase.mp hw).1
          have hw2 : w ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
          simp [hw1, hw2]
      rw [hrest]; simp [huv_ne.symm]; ring
    have hxAx : x ⬝ᵥ (A *ᵥ x) = -2 := by
      simp only [dotProduct, hAx, x]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v₀⟩)]
      have hrest : ∑ z ∈ (Finset.univ.erase u₀).erase v₀,
          (if z = u₀ then (1 : ℝ) else if z = v₀ then -1 else 0) * (A z u₀ - A z v₀) = 0 :=
        Finset.sum_eq_zero fun z hz => by
          have hz1 : z ≠ v₀ := (Finset.mem_erase.mp hz).1
          have hz2 : z ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
          simp [hz1, hz2]
      rw [hrest]
      have hAu : A u₀ u₀ = 0 := by simp [A, simpleGraphAdjMatrix]
      have hAv : A v₀ v₀ = 0 := by simp [A, simpleGraphAdjMatrix]
      have hAuv : A u₀ v₀ = 1 := by simp [A, simpleGraphAdjMatrix, hadj]
      have hAvu : A v₀ u₀ = 1 := by simp [A, simpleGraphAdjMatrix, hadj.symm]
      simp [huv_ne.symm, hAu, hAv, hAuv, hAvu]
      norm_num
    have hray := SpectralGap.minEig_le_rayleigh hA x
    rw [hxx, hxAx] at hray
    linarith
  obtain ⟨S, hSind, hScard⟩ := IndependentSets.exists_maxIndep G
  have hstat_nat : 5 * Fintype.card V ≤ 14 * S.card := by
    rw [hScard]
    exact IndependentSets.staton_subcubic_triangleFree_indep G htf (fun v => by rw [hreg v]; exact hd3)
  have hstat : (5 : ℝ) * (Fintype.card V : ℝ) ≤ 14 * (S.card : ℝ) := by exact_mod_cast hstat_nat
  have hS0 : ∀ u ∈ S, ∀ v ∈ S, A u v = 0 := fun u hu v hv => by
    simp [A, simpleGraphAdjMatrix, hSind u hu v hv]
  have hhoff := SpectralGap.hoffman_ratio_bound hA hd_pos hrow hlam_neg hS0
  set lm : ℝ := SpectralGap.minEig hA
  have hdenom : 0 < (d : ℝ) - lm := by linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : (S.card : ℝ) * ((d : ℝ) - lm) ≤ (Fintype.card V : ℝ) * (-lm) :=
    (le_div_iff₀ hdenom).mp hhoff
  have h5mul : (5 : ℝ) * (Fintype.card V : ℝ) * ((d : ℝ) - lm) ≤
      14 * (Fintype.card V : ℝ) * (-lm) := by
    have h1 := mul_le_mul_of_nonneg_right hstat hdenom.le
    nlinarith
  have hcancel : 5 * ((d : ℝ) - lm) ≤ 14 * (-lm) := by nlinarith
  linarith

end PlanarAndSubcubicSpectra

end DATG.Targets.NL.ThreeColorPlanar
