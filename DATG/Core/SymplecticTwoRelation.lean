/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.MatroidIntersection
import DATG.Core.WeightedRectangles
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# DATG.Core.SymplecticTwoRelation — Linear Matroids, Symplectic Trace Form & Two-Relation Inequality

Pure finite-relation, linear-matroid, and symplectic-form engine proving the unweighted and
weighted reflexive two-relation inequalities unconditionally, and discharging
`DATG.Core.WeightedRectangles.TwoRelationIneq` and its downstream corollaries:

## Scholarly Attribution
- **Chang, Feng, and Zhao** (`arXiv:2612.38920v2`, Dec 25, 2026), Theorems 1.3 & 1.5, Corollary 1.6,
  and Sections 2–5: minimal counterexample slot graph, subspace dimension inequality, `ZMod 2`
  uniform counting with integer-to-complex minor lift, normalized block-matrix solutions, and the
  alternating symplectic trace form contradiction.
- **P. Hall** (1935), *On representatives of subsets*, J. London Math. Soc. 10(1), 26–30
  (used via Mathlib's `Finset.all_card_le_biUnion_card_iff_existsInjective'`).
- **R. Rado** (1942), *A theorem on independence relations*, Q. J. Math. 13, 83–89
  (used via `DATG.Core.MatroidIntersection.rado_transversal_iff_of_matroid_intersection`).

## Main Contents
1. **Linear Matroid Bridge (`linearMatroid`, `rado_linear_transversal_iff`):**
   Finite linear matroid of a vector family over any field `K`, rank equal to `Module.finrank` of
   the span, and Rado's linear-independent transversal theorem bridged directly from
   `DATG.Core.MatroidIntersection.rado_transversal_iff_of_matroid_intersection`.
2. **Reflexive Compatible Relations & Weight Blowup (`Section 2`):**
   Compatibility algebra (Lemma 2.1) and reduction of the real-weighted two-relation inequality to
   the unweighted finite inequality on `Fin n` via integer blowup, rational scaling, and density.
3. **Minimal Counterexample, Slot Matching & Subspace Dimension Inequality (`Section 3`):**
   Pair-deletion bound (Lemma 3.1), bipartite slot graph and Hall matching (Lemmas 3.2–3.3), and
   the general-field subspace dimension inequality (Lemma 3.4).
4. **Generic Block Matrices, `ZMod 2` Counting, Minor Lift & Normalized Solutions (`Section 4`):**
   Genericity via nonzero `MvPolynomial` over `ℂ`, matching-determinant surjectivity and row-space
   dimensions (Lemma 4.1), dependence spaces (Definition 4.2, Lemma 4.3), exact `ZMod 2` counting
   and `ℤ`-to-`ℂ` minor lift (Lemma 4.4, Corollary 4.5), and normalized solutions via Rado's
   theorem and block-diagonal rescaling (Definition 4.6, Theorem 4.7, Lemma 4.8).
5. **Alternating Symplectic Trace Form & Contradiction (`Section 5`):**
   Trace-pairing orthogonal complement, alternating form `ω((X, Y), (X', Y')) = tr(X Y' - Y X')`,
   rank identities (Lemma 5.1), `Ω_{P,Q}` pullback ranks (Lemma 5.2), kernel characterization
   `X P⁻¹ ∈ ℛ` (Lemma 5.3), rank-one row updates preserving invertibility, and contradiction.
6. **Main Theorems & Unconditional Discharges (`Section 6`):**
   - `twoRelationIneq_proved` : `DATG.Core.WeightedRectangles.TwoRelationIneq.{u}`
   - `exists_real_weighted_secondOutN_ge_inN_uncond`
   - `exists_respectsCuts_uncond`
   - `split_exists_dom_uncond`
-/

open Finset
open scoped BigOperators Classical Matrix

namespace DATG.Core.SymplecticTwoRelation

open DATG.Core.Coverage
open DATG.Core.DPCG
open DATG.Core.MatroidIntersection
open DATG.Core.WeightedRectangles

/-! ## Section 1: Linear Matroid Bridge & Rado's Theorem for Vector Spaces -/

section LinearMatroid

variable {K W E ι : Type*} [Field K] [AddCommGroup W] [Module K W]
variable [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

omit [Fintype E] in
private lemma linearIndep_insert_iff_not_mem_span {v : E → W} {I : Finset E} {e : E}
    (he : e ∉ I) (hI : LinearIndependent K (fun x : I => v x.1)) :
    LinearIndependent K (fun x : (insert e I : Finset E) => v x.1) ↔
      v e ∉ Submodule.span K (v '' (I : Set E)) := by
  let emb : {x // x ∈ I} ↪ {x // x ∈ insert e I} :=
    ⟨fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : {y // y ∈ insert e I} => z.1) h)⟩
  have hpart : (insert e I).attach =
      insert ⟨e, Finset.mem_insert_self e I⟩ (I.attach.map emb) := by
    ext ⟨x, hx⟩
    constructor
    · intro _
      rcases Finset.mem_insert.mp hx with rfl | hxI
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxI⟩, Finset.mem_attach _ _, rfl⟩)
    · intro _; exact Finset.mem_attach _ _
  have hnotmem_att : (⟨e, Finset.mem_insert_self e I⟩ : {x // x ∈ insert e I}) ∉
      I.attach.map emb := by
    simp only [Finset.mem_map, not_exists, not_and]
    intro x _ hxe
    have hval : x.1 = e := congrArg (fun z : {y // y ∈ insert e I} => z.1) hxe
    exact he (hval ▸ x.2)
  constructor
  · intro hIns hmem
    have hmem' : v e ∈ Submodule.span K (Set.range (fun x : I => v x.1)) := by
      have hset : Set.range (fun x : I => v x.1) = v '' (I : Set E) := by
        ext w; simp
      rwa [hset]
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem'
    obtain ⟨c, hc⟩ := hmem'
    rw [Finsupp.sum_fintype c (fun i a => a • v i.1) (fun _ => zero_smul K _)] at hc
    let g : {x : E // x ∈ insert e I} → K := fun ⟨x, hxI⟩ =>
      if hx : x = e then (1 : K) else -(c ⟨x, (Finset.mem_insert.mp hxI).resolve_left hx⟩)
    have hsum : ∑ x : (insert e I : Finset E), g x • v x.1 = 0 := by
      change ∑ x ∈ (insert e I).attach, g x • v x.1 = 0
      rw [hpart, Finset.sum_insert hnotmem_att, Finset.sum_map]
      have hge : g ⟨e, Finset.mem_insert_self e I⟩ = 1 := by simp [g]
      have hrest : ∑ x ∈ I.attach, g (emb x) • v (emb x).1 = -∑ x : I, c x • v x.1 := by
        rw [← Finset.sum_neg_distrib]
        change ∑ x ∈ I.attach, g (emb x) • v x.1 = ∑ x ∈ I.attach, -(c x • v x.1)
        refine Finset.sum_congr rfl fun x _ => ?_
        have hne : x.1 ≠ e := fun h => he (h ▸ x.2)
        change (if hx : x.1 = e then (1 : K) else -(c ⟨x.1, _⟩)) • v x.1 = -(c x • v x.1)
        rw [dite_eq_right hne, neg_smul]
      rw [hge, one_smul, hrest, hc, add_neg_cancel]
    have hzero := (Fintype.linearIndependent_iff.mp hIns) g hsum ⟨e, Finset.mem_insert_self e I⟩
    simp [g] at hzero
  · intro hnot
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : g ⟨e, Finset.mem_insert_self e I⟩ • v e +
        ∑ x : I, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • v x.1 = 0 := by
      have hg' : ∑ x ∈ (insert e I).attach, g x • v x.1 = 0 := hg
      rw [hpart, Finset.sum_insert hnotmem_att, Finset.sum_map] at hg'
      exact hg'
    have hge : g ⟨e, Finset.mem_insert_self e I⟩ = 0 := by
      by_contra hne
      have hve : v e = ∑ x : I, (-(g ⟨e, Finset.mem_insert_self e I⟩)⁻¹ *
          g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) • v x.1 := by
        have h1 : g ⟨e, Finset.mem_insert_self e I⟩ • v e =
            -(∑ x : I, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • v x.1) :=
          eq_neg_of_add_eq_zero_left hsplit
        have h2 := congrArg (fun w => (g ⟨e, Finset.mem_insert_self e I⟩)⁻¹ • w) h1
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum] at h2
        rw [h2, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_smul, neg_mul, neg_smul]
      apply hnot
      rw [hve]
      refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨x.1, x.2, rfl⟩
    rw [hge, zero_smul, zero_add] at hsplit
    have hIzero := (Fintype.linearIndependent_iff.mp hI)
      (fun x => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) hsplit
    intro ⟨x, hx⟩
    rcases Finset.mem_insert.mp hx with rfl | hxI
    · exact hge
    · exact hIzero ⟨x, hxI⟩

/-- The finite linear matroid induced by a family of vectors `v : E → W` over a field `K`. -/
noncomputable def linearMatroid (K : Type*) [Field K] {W E : Type*}
    [AddCommGroup W] [Module K W] [Fintype E] [DecidableEq E]
    (v : E → W) : FinMatroid E where
  Indep I := LinearIndependent K (fun x : I => v x.1)
  indep_empty := by
    rw [Fintype.linearIndependent_iff]
    intro _ _ ⟨_, hx⟩
    exact (Finset.notMem_empty _ hx).elim
  indep_subset := by
    intro I J hIJ hJ
    refine hJ.comp (fun x : I => ⟨x.1, hIJ x.2⟩) ?_
    intro _ _ hab
    exact Subtype.ext (congrArg (fun z : J => z.1) hab)
  indep_aug := by
    intro I J hI hJ hlt
    by_contra hno
    push Not at hno
    have hspan_le : Submodule.span K (v '' (J : Set E)) ≤ Submodule.span K (v '' (I : Set E)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨e, heJ, rfl⟩
      by_cases heI : e ∈ I
      · exact Submodule.subset_span ⟨e, heI, rfl⟩
      · have hnotInd : ¬ LinearIndependent K (fun x : (insert e I : Finset E) => v x.1) :=
          hno e (Finset.mem_sdiff.mpr ⟨heJ, heI⟩)
        have hmem := (linearIndep_insert_iff_not_mem_span heI hI).not.mp hnotInd
        exact not_not.mp hmem
    have : Module.Finite K (Submodule.span K (v '' (I : Set E))) :=
      Module.Finite.span_of_finite K (I.finite_toSet.image v)
    have hrank_le : Module.finrank K (Submodule.span K (v '' (J : Set E))) ≤
        Module.finrank K (Submodule.span K (v '' (I : Set E))) :=
      Submodule.finrank_mono hspan_le
    have hcardJ : Module.finrank K (Submodule.span K (v '' (J : Set E))) = J.card := by
      have hset : v '' (J : Set E) = Set.range (fun x : J => v x.1) := by ext w; simp
      rw [hset, finrank_span_eq_card hJ, Fintype.card_coe]
    have hcardI : Module.finrank K (Submodule.span K (v '' (I : Set E))) = I.card := by
      have hset : v '' (I : Set E) = Set.range (fun x : I => v x.1) := by ext w; simp
      rw [hset, finrank_span_eq_card hI, Fintype.card_coe]
    omega

/-- The rank of a subset in `linearMatroid K v` equals the dimension of its linear span. -/
theorem linearMatroid_rank_eq_finrank_span (K : Type*) [Field K] {W E : Type*}
    [AddCommGroup W] [Module K W] [Fintype E] [DecidableEq E]
    (v : E → W) (S : Finset E) :
    (linearMatroid K v).rank S = Module.finrank K (Submodule.span K (v '' (S : Set E))) := by
  have : Module.Finite K (Submodule.span K (v '' (S : Set E))) :=
    Module.Finite.span_of_finite K (S.finite_toSet.image v)
  apply le_antisymm
  · refine (linearMatroid K v).rank_le_of_forall fun I hIS hI => ?_
    have hsub : Submodule.span K (v '' (I : Set E)) ≤ Submodule.span K (v '' (S : Set E)) :=
      Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hIS))
    have hcardI : Module.finrank K (Submodule.span K (v '' (I : Set E))) = I.card := by
      have hset : v '' (I : Set E) = Set.range (fun x : I => v x.1) := by ext w; simp
      rw [hset, finrank_span_eq_card hI, Fintype.card_coe]
    exact hcardI ▸ Submodule.finrank_mono hsub
  · obtain ⟨s, hsSub, hsSpan, hsInd⟩ := exists_linearIndependent K (v '' (S : Set E))
    have hsFin : s.Finite := (S.finite_toSet.image v).subset hsSub
    let sF : Finset W := hsFin.toFinset
    have hex : ∀ w : W, w ∈ sF → ∃ e ∈ S, v e = w := fun w hw => by
      have hmem : w ∈ v '' (S : Set E) := hsSub (hsFin.mem_toFinset.mp hw)
      simpa using hmem
    have hpick_spec : ∀ w (hw : w ∈ sF), Classical.choose (hex w hw) ∈ S ∧
        v (Classical.choose (hex w hw)) = w := fun w hw => Classical.choose_spec (hex w hw)
    let I : Finset E := sF.attach.image fun w => Classical.choose (hex w.1 w.2)
    have hIS : I ⊆ S := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨w, _, rfl⟩
      exact (hpick_spec w.1 w.2).1
    have hImg : v '' (I : Set E) = s := by
      ext w
      constructor
      · rintro ⟨e, heI, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp heI) with ⟨u, _, rfl⟩
        rw [(hpick_spec u.1 u.2).2]
        exact hsFin.mem_toFinset.mp u.2
      · intro hw
        have hwF : w ∈ sF := hsFin.mem_toFinset.mpr hw
        refine ⟨Classical.choose (hex w hwF), ?_, (hpick_spec w hwF).2⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨w, hwF⟩, Finset.mem_attach _ _, rfl⟩)
    have hInj : Set.InjOn v (I : Set E) := by
      intro e₁ he₁ e₂ he₂ hv
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨w₂, _, rfl⟩
      have hw : w₁.1 = w₂.1 := by
        rw [← (hpick_spec w₁.1 w₁.2).2, ← (hpick_spec w₂.1 w₂.2).2, hv]
      have : w₁ = w₂ := Subtype.ext hw
      rw [this]
    have hIind : (linearMatroid K v).Indep I := by
      change LinearIndependent K (fun x : I => v x.1)
      let φ : I → s := fun x => ⟨v x.1, by rw [← hImg]; exact ⟨x.1, x.2, rfl⟩⟩
      have hφ_inj : Function.Injective φ := fun a b h =>
        Subtype.ext (hInj a.2 b.2 (congrArg Subtype.val h))
      exact hsInd.comp φ hφ_inj
    have hcard_eq : I.card = sF.card := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_attach
      · intro w₁ _ w₂ _ heq
        have hv : v (Classical.choose (hex w₁.1 w₁.2)) = v (Classical.choose (hex w₂.1 w₂.2)) :=
          congrArg v heq
        rw [(hpick_spec w₁.1 w₁.2).2, (hpick_spec w₂.1 w₂.2).2] at hv
        exact Subtype.ext hv
    have hs_card : Module.finrank K (Submodule.span K (v '' (S : Set E))) = sF.card := by
      rw [← hsSpan]
      have : Fintype s := hsFin.fintype
      have hrange : Set.range ((↑) : s → W) = s := Subtype.range_coe
      rw [← hrange, finrank_span_eq_card hsInd, ← Fintype.card_coe sF]
      refine Fintype.card_of_bijective
        (f := fun x : s => (⟨x.1, hsFin.mem_toFinset.mpr x.2⟩ : sF)) ?_
      constructor
      · intro _ _ h; exact Subtype.ext (congrArg (fun z : sF => z.1) h)
      · intro b; exact ⟨⟨b.1, hsFin.mem_toFinset.mp b.2⟩, rfl⟩
    rw [hs_card, ← hcard_eq]
    exact (linearMatroid K v).card_le_rank hIS hIind

/-- **Rado's Transversal Theorem (1942) for vector spaces** (Chang–Feng–Zhao Theorem 4.7),
deduced directly from `DATG.Core.MatroidIntersection.rado_transversal_iff_of_matroid_intersection`. -/
theorem rado_linear_transversal_iff (K : Type*) [Field K] {W E ι : Type*}
    [AddCommGroup W] [Module K W] [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
    (v : E → W) (S : ι → Finset E) :
    (∃ f : ι → E, (∀ i, f i ∈ S i) ∧ Function.Injective f ∧ LinearIndependent K (fun i => v (f i))) ↔
      ∀ J : Finset ι,
        J.card ≤ Module.finrank K (Submodule.span K (v '' ((J.biUnion S : Finset E) : Set E))) := by
  have h := rado_transversal_iff_of_matroid_intersection (linearMatroid K v) S
  simp_rw [linearMatroid_rank_eq_finrank_span] at h
  rw [← h]
  constructor
  · rintro ⟨f, hfS, hfinj, hfind⟩
    refine ⟨f, hfS, hfinj, ?_⟩
    let img : Finset E := Finset.univ.image f
    let φ : img → ι := fun x => Classical.choose (Finset.mem_image.mp x.2)
    have hφ_spec : ∀ x : img, f (φ x) = x.1 := fun x =>
      (Classical.choose_spec (Finset.mem_image.mp x.2)).2
    have hφ_inj : Function.Injective φ := fun a b hab =>
      Subtype.ext (by rw [← hφ_spec a, ← hφ_spec b, hab])
    have heq : (fun x : img => v x.1) = (fun i => v (f i)) ∘ φ := by
      funext x; simp [hφ_spec x]
    change LinearIndependent K (fun x : img => v x.1)
    rw [heq]
    exact hfind.comp φ hφ_inj
  · rintro ⟨f, hfS, hfinj, hfind⟩
    refine ⟨f, hfS, hfinj, ?_⟩
    let ψ : ι → (Finset.univ.image f : Finset E) :=
      fun i => ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    have hψ_inj : Function.Injective ψ := fun a b hab =>
      hfinj (congrArg Subtype.val hab)
    exact hfind.comp ψ hψ_inj

end LinearMatroid

/-! ## Section 2: Reflexive Compatible Relations & Reduction to the Unweighted Case -/

section Relations

variable {V : Type*}

/-- Relational composition `AB`. -/
private def relProd (A B : V → V → Prop) (i k : V) : Prop :=
  ∃ j : V, A i j ∧ B j k

/-- Symmetric composition `C = AB ∪ BA`. -/
private def relC (A B : V → V → Prop) (i k : V) : Prop :=
  relProd A B i k ∨ relProd B A i k

/-- Off-diagonal part `A° = A \ Δ`. -/
private def relOff (A : V → V → Prop) (i j : V) : Prop :=
  A i j ∧ i ≠ j

/-- Compatibility predicate: `A` and `B` are reflexive and `A ∩ Bᵀ ⊆ Δ`. -/
private def Compatible (A B : V → V → Prop) : Prop :=
  (∀ v : V, A v v) ∧ (∀ v : V, B v v) ∧ (∀ u v : V, A u v → B v u → u = v)

private lemma mem_relC_of_left {A B : V → V → Prop} (hB : ∀ v, B v v) {i j : V}
    (h : A i j) : relC A B i j :=
  Or.inl ⟨j, h, hB j⟩

private lemma mem_relC_of_right {A B : V → V → Prop} (hA : ∀ v, A v v) {i j : V}
    (h : B i j) : relC A B i j :=
  Or.inr ⟨j, h, hA j⟩

private lemma relC_refl {A B : V → V → Prop} (h : Compatible A B) (i : V) :
    relC A B i i :=
  mem_relC_of_left h.2.1 (h.1 i)

private lemma relOff_C_of_offA_B {A B : V → V → Prop} (h : Compatible A B) {i k : V}
    (hp : relProd (relOff A) B i k) : relOff (relC A B) i k := by
  rcases hp with ⟨j, ⟨hij, hne⟩, hjk⟩
  refine ⟨Or.inl ⟨j, hij, hjk⟩, fun hik => hne ?_⟩
  subst hik
  exact h.2.2 i j hij hjk

private lemma relOff_C_of_A_offB {A B : V → V → Prop} (h : Compatible A B) {i k : V}
    (hp : relProd A (relOff B) i k) : relOff (relC A B) i k := by
  rcases hp with ⟨j, hij, hjk, hne⟩
  refine ⟨Or.inl ⟨j, hij, hjk⟩, fun hik => hne ?_⟩
  subst hik
  exact (h.2.2 i j hij hjk).symm

private lemma relOff_C_of_offB_A {A B : V → V → Prop} (h : Compatible A B) {i k : V}
    (hp : relProd (relOff B) A i k) : relOff (relC A B) i k := by
  rcases hp with ⟨j, ⟨hij, hne⟩, hjk⟩
  refine ⟨Or.inr ⟨j, hij, hjk⟩, fun hik => hne ?_⟩
  subst hik
  exact (h.2.2 j i hjk hij).symm

private lemma relOff_C_of_B_offA {A B : V → V → Prop} (h : Compatible A B) {i k : V}
    (hp : relProd B (relOff A) i k) : relOff (relC A B) i k := by
  rcases hp with ⟨j, hij, hjk, hne⟩
  refine ⟨Or.inr ⟨j, hij, hjk⟩, fun hik => hne ?_⟩
  subst hik
  exact h.2.2 j i hjk hij

private lemma relOff_C_iff {A B : V → V → Prop} (h : Compatible A B) (i k : V) :
    relOff (relC A B) i k ↔ relProd (relOff A) B i k ∨ relProd (relOff B) A i k := by
  constructor
  · rintro ⟨hC, hik⟩
    rcases hC with ⟨j, hij, hjk⟩ | ⟨j, hij, hjk⟩
    · by_cases hji : i = j
      · subst hji; exact Or.inr ⟨k, ⟨hjk, hik⟩, h.1 k⟩
      · exact Or.inl ⟨j, ⟨hij, hji⟩, hjk⟩
    · by_cases hji : i = j
      · subst hji; exact Or.inl ⟨k, ⟨hjk, hik⟩, h.2.1 k⟩
      · exact Or.inr ⟨j, ⟨hij, hji⟩, hjk⟩
  · rintro (hp | hp)
    · exact relOff_C_of_offA_B h hp
    · exact relOff_C_of_offB_A h hp

/-- Neighborhood set `Γ(i) = {j : Fin n | Γ i j}`. -/
private noncomputable def relSet {n : ℕ} (Γ : Fin n → Fin n → Prop) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => Γ i j

private lemma mem_relSet {n : ℕ} {Γ : Fin n → Fin n → Prop} {i j : Fin n} :
    j ∈ relSet Γ i ↔ Γ i j := by
  simp [relSet]

/-- Unweighted two-relation inequality statement on `Fin n`. -/
private def UnweightedIneq (n : ℕ) : Prop :=
  0 < n → ∀ (A B : Fin n → Fin n → Prop), Compatible A B →
    ∃ i : Fin n,
      (relSet A i).card + (relSet B i).card ≤ (relSet (relC A B) i).card + 1

private lemma unweighted_implies_nat_pos {n : ℕ} (hn : 0 < n)
    (hunw : ∀ m : ℕ, UnweightedIneq m)
    {A B : Fin n → Fin n → Prop} (hAB : Compatible A B)
    {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) :
    ∃ i : Fin n,
      (∑ j ∈ relSet A i, w j) + (∑ j ∈ relSet B i, w j) ≤
      (∑ j ∈ relSet (relC A B) i, w j) + w i := by
  let V' := Σ i : Fin n, Fin (w i)
  let N := Fintype.card V'
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨⟨⟨0, hn⟩, ⟨0, hw ⟨0, hn⟩⟩⟩⟩
  let e : V' ≃ Fin N := Fintype.equivFin V'
  let blow : (Fin n → Fin n → Prop) → V' → V' → Prop := fun Γ x y =>
    x = y ∨ (x.1 ≠ y.1 ∧ Γ x.1 y.1)
  let A' : Fin N → Fin N → Prop := fun u v => blow A (e.symm u) (e.symm v)
  let B' : Fin N → Fin N → Prop := fun u v => blow B (e.symm u) (e.symm v)
  have hComp' : Compatible A' B' := by
    refine ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, ?_⟩
    intro u v h1 h2
    rcases h1 with heq | ⟨hne, hA⟩
    · exact e.symm.injective heq
    · rcases h2 with heq | ⟨_, hB⟩
      · exact (hne (congrArg Sigma.fst heq.symm)).elim
      · exact (hne (hAB.2.2 _ _ hA hB)).elim
  obtain ⟨u, hu⟩ := hunw N hNpos A' B' hComp'
  let x : V' := e.symm u
  refine ⟨x.1, ?_⟩
  have hcard_blow : ∀ (Γ : Fin n → Fin n → Prop), Γ x.1 x.1 →
      (Finset.univ.filter fun v : V' => blow Γ x v).card + w x.1 =
        (∑ j ∈ relSet Γ x.1, w j) + 1 := by
    intro Γ hrefl
    let offSet : Finset V' :=
      ((relSet Γ x.1).erase x.1).sigma (fun j => (Finset.univ : Finset (Fin (w j))))
    have hEq : (Finset.univ.filter fun v : V' => blow Γ x v) = insert x offSet := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, blow]
      have hmem_off : y ∈ offSet ↔ x.1 ≠ y.1 ∧ Γ x.1 y.1 := by
        dsimp only [offSet]
        rw [Finset.mem_sigma, Finset.mem_erase, mem_relSet]
        simp only [Finset.mem_univ, and_true, ne_comm]
      rw [hmem_off, eq_comm (a := y)]
    have hx_not : x ∉ offSet := by
      intro hx
      dsimp only [offSet] at hx
      rw [Finset.mem_sigma, Finset.mem_erase] at hx
      exact hx.1.1 rfl
    rw [hEq, Finset.card_insert_of_notMem hx_not, Finset.card_sigma]
    have hsum : ∑ j ∈ (relSet Γ x.1).erase x.1, (Finset.univ : Finset (Fin (w j))).card + w x.1 =
        ∑ j ∈ relSet Γ x.1, w j := by
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [add_comm]
      exact Finset.add_sum_erase (relSet Γ x.1) w (mem_relSet.mpr hrefl)
    omega
  have hC_char : ∀ y : V', relC (blow A) (blow B) x y ↔ blow (relC A B) x y := by
    intro y
    constructor
    · rintro (⟨z, hz1, hz2⟩ | ⟨z, hz1, hz2⟩)
      · rcases hz1 with rfl | ⟨hne1, hA1⟩
        · rcases hz2 with rfl | ⟨hne2, hB2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne2, mem_relC_of_right hAB.1 hB2⟩
        · rcases hz2 with rfl | ⟨_, hB2⟩
          · exact Or.inr ⟨hne1, mem_relC_of_left hAB.2.1 hA1⟩
          · by_cases hxy : x.1 = y.1
            · exact (hne1 (hAB.2.2 x.1 z.1 hA1 (hxy ▸ hB2))).elim
            · exact Or.inr ⟨hxy, Or.inl ⟨z.1, hA1, hB2⟩⟩
      · rcases hz1 with rfl | ⟨hne1, hB1⟩
        · rcases hz2 with rfl | ⟨hne2, hA2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne2, mem_relC_of_left hAB.2.1 hA2⟩
        · rcases hz2 with rfl | ⟨_, hA2⟩
          · exact Or.inr ⟨hne1, mem_relC_of_right hAB.1 hB1⟩
          · by_cases hxy : x.1 = y.1
            · exact (hne1 (hAB.2.2 z.1 x.1 (hxy ▸ hA2) hB1).symm).elim
            · exact Or.inr ⟨hxy, Or.inr ⟨z.1, hB1, hA2⟩⟩
    · rintro (rfl | ⟨hne, hC⟩)
      · exact Or.inl ⟨x, Or.inl rfl, Or.inl rfl⟩
      · have hOC : relOff (relC A B) x.1 y.1 := ⟨hC, hne⟩
        rcases (relOff_C_iff hAB x.1 y.1).mp hOC with ⟨j, ⟨hAxj, hxj⟩, hBjy⟩ | ⟨j, ⟨hBxj, hxj⟩, hAjy⟩
        · by_cases hjy : j = y.1
          · subst hjy
            exact Or.inl ⟨y, Or.inr ⟨hne, hAxj⟩, Or.inl rfl⟩
          · exact Or.inl ⟨⟨j, ⟨0, hw j⟩⟩, Or.inr ⟨hxj, hAxj⟩, Or.inr ⟨hjy, hBjy⟩⟩
        · by_cases hjy : j = y.1
          · subst hjy
            exact Or.inr ⟨y, Or.inr ⟨hne, hBxj⟩, Or.inl rfl⟩
          · exact Or.inr ⟨⟨j, ⟨0, hw j⟩⟩, Or.inr ⟨hxj, hBxj⟩, Or.inr ⟨hjy, hAjy⟩⟩
  have hA_eq : (relSet A' u).card = (Finset.univ.filter fun y : V' => blow A x y).card :=
    Finset.card_bij (fun v _ => e.symm v)
      (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_relSet.mp hv⟩)
      (fun _ _ _ _ h => e.symm.injective h)
      (fun y hy => ⟨e y, mem_relSet.mpr (by simpa [A', x] using (Finset.mem_filter.mp hy).2), by simp⟩)
  have hB_eq : (relSet B' u).card = (Finset.univ.filter fun y : V' => blow B x y).card :=
    Finset.card_bij (fun v _ => e.symm v)
      (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_relSet.mp hv⟩)
      (fun _ _ _ _ h => e.symm.injective h)
      (fun y hy => ⟨e y, mem_relSet.mpr (by simpa [B', x] using (Finset.mem_filter.mp hy).2), by simp⟩)
  have hC_eq : (relSet (relC A' B') u).card =
      (Finset.univ.filter fun y : V' => blow (relC A B) x y).card := by
    have h1 : (relSet (relC A' B') u).card =
        (Finset.univ.filter fun y : V' => relC (blow A) (blow B) x y).card := by
      refine Finset.card_bij (fun v _ => e.symm v) ?_ ?_ ?_
      · intro v hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases mem_relSet.mp hv with ⟨z, hz1, hz2⟩ | ⟨z, hz1, hz2⟩
        · exact Or.inl ⟨e.symm z, hz1, hz2⟩
        · exact Or.inr ⟨e.symm z, hz1, hz2⟩
      · intro v₁ _ v₂ _ h; exact e.symm.injective h
      · intro y hy
        refine ⟨e y, mem_relSet.mpr ?_, by simp⟩
        rcases (Finset.mem_filter.mp hy).2 with ⟨z, hz1, hz2⟩ | ⟨z, hz1, hz2⟩
        · exact Or.inl ⟨e z, by simpa [A', x] using hz1, by simpa [B'] using hz2⟩
        · exact Or.inr ⟨e z, by simpa [B', x] using hz1, by simpa [A'] using hz2⟩
    rw [h1]
    congr 1; ext y; simp [hC_char y]
  have hca := hcard_blow A (hAB.1 x.1)
  have hcb := hcard_blow B (hAB.2.1 x.1)
  have hcc := hcard_blow (relC A B) (relC_refl hAB x.1)
  rw [hA_eq, hB_eq, hC_eq] at hu
  omega

private lemma unweighted_implies_real {n : ℕ} (hn : 0 < n)
    (hunw : ∀ m : ℕ, UnweightedIneq m)
    {A B : Fin n → Fin n → Prop} (hAB : Compatible A B)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ i : Fin n,
      (∑ j ∈ relSet A i, w j) + (∑ j ∈ relSet B i, w j) ≤
      (∑ j ∈ relSet (relC A B) i, w j) + w i := by
  have hrat : ∀ q : Fin n → ℚ, (∀ i, 0 < q i) →
      ∃ i : Fin n,
        (∑ j ∈ relSet A i, q j) + (∑ j ∈ relSet B i, q j) ≤
        (∑ j ∈ relSet (relC A B) i, q j) + q i := by
    intro q hq
    let D : ℕ := ∏ i : Fin n, (q i).den
    have hDpos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
    have hdvd : ∀ i : Fin n, (q i).den ∣ D := fun i =>
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    let m : Fin n → ℕ := fun i => ((q i).num * (D / (q i).den : ℕ)).toNat
    have hm_cast : ∀ i : Fin n, (m i : ℚ) = q i * (D : ℚ) := by
      intro i
      have hnum_pos : 0 < (q i).num := Rat.num_pos.mpr (hq i)
      have hnn : 0 ≤ (q i).num * (D / (q i).den : ℕ) := by positivity
      have hcast : (m i : ℚ) = ((q i).num : ℚ) * ((D / (q i).den : ℕ) : ℚ) := by
        dsimp only [m]
        have ht : (((q i).num * (D / (q i).den : ℕ)).toNat : ℤ) = (q i).num * (D / (q i).den : ℕ) :=
          Int.toNat_of_nonneg hnn
        rw [← Int.cast_natCast (R := ℚ), ht, Int.cast_mul, Int.cast_natCast]
      rw [hcast]
      have hDmul : ((q i).den : ℚ) * ((D / (q i).den : ℕ) : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' (hdvd i)
      have hq_eq : q i * ((q i).den : ℚ) = ((q i).num : ℚ) := by
        rw [Rat.mul_den_eq_num]
      rw [← hDmul, ← mul_assoc, hq_eq]
    have hm_pos : ∀ i : Fin n, 0 < m i := by
      intro i
      have : (0 : ℚ) < (m i : ℚ) := by
        rw [hm_cast i]
        exact mul_pos (hq i) (Nat.cast_pos.mpr hDpos)
      exact_mod_cast this
    obtain ⟨i, hi⟩ := unweighted_implies_nat_pos hn hunw hAB hm_pos
    refine ⟨i, ?_⟩
    have hiq : (∑ j ∈ relSet A i, (m j : ℚ)) + (∑ j ∈ relSet B i, (m j : ℚ)) ≤
        (∑ j ∈ relSet (relC A B) i, (m j : ℚ)) + (m i : ℚ) := by
      exact_mod_cast hi
    simp_rw [hm_cast, ← Finset.sum_mul] at hiq
    have hDposq : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hDpos
    nlinarith
  by_contra hno
  push Not at hno
  let gap : Fin n → ℝ := fun i =>
    (∑ j ∈ relSet A i, w j) + (∑ j ∈ relSet B i, w j) -
      ((∑ j ∈ relSet (relC A B) i, w j) + w i)
  have hgap_pos : ∀ i : Fin n, 0 < gap i := fun i => sub_pos.mpr (hno i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hne gap
  have hδ_pos : 0 < δ := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne gap
    dsimp only [δ]; rw [hi₀]; exact hgap_pos i₀
  let ε : ℝ := δ / ((n : ℝ) + 2)
  have hε_pos : 0 < ε := by positivity
  have hpick : ∀ i : Fin n, ∃ q : ℚ, w i < (q : ℝ) ∧ (q : ℝ) < w i + ε := fun i =>
    exists_rat_btwn (lt_add_of_pos_right (w i) hε_pos)
  choose q hq_lo hq_hi using hpick
  have hq_pos : ∀ i : Fin n, 0 < q i := by
    intro i
    have : (0 : ℝ) < (q i : ℝ) := lt_of_le_of_lt (hw i) (hq_lo i)
    exact_mod_cast this
  obtain ⟨i, hi⟩ := hrat q hq_pos
  have hir : (∑ j ∈ relSet A i, (q j : ℝ)) + (∑ j ∈ relSet B i, (q j : ℝ)) ≤
      (∑ j ∈ relSet (relC A B) i, (q j : ℝ)) + (q i : ℝ) := by
    exact_mod_cast hi
  have hA_ge : ∑ j ∈ relSet A i, w j ≤ ∑ j ∈ relSet A i, (q j : ℝ) :=
    Finset.sum_le_sum fun j _ => le_of_lt (hq_lo j)
  have hB_ge : ∑ j ∈ relSet B i, w j ≤ ∑ j ∈ relSet B i, (q j : ℝ) :=
    Finset.sum_le_sum fun j _ => le_of_lt (hq_lo j)
  have hC_le : ∑ j ∈ relSet (relC A B) i, (q j : ℝ) ≤
      (∑ j ∈ relSet (relC A B) i, w j) + (n : ℝ) * ε := by
    calc ∑ j ∈ relSet (relC A B) i, (q j : ℝ)
        ≤ ∑ j ∈ relSet (relC A B) i, (w j + ε) :=
          Finset.sum_le_sum fun j _ => le_of_lt (hq_hi j)
      _ = (∑ j ∈ relSet (relC A B) i, w j) + ((relSet (relC A B) i).card : ℝ) * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ j ∈ relSet (relC A B) i, w j) + (n : ℝ) * ε := by
          have hc : ((relSet (relC A B) i).card : ℝ) ≤ (n : ℝ) := by
            have := Finset.card_le_univ (relSet (relC A B) i)
            rw [Fintype.card_fin] at this
            exact_mod_cast this
          nlinarith
  have hδ_le : δ ≤ gap i := Finset.inf'_le gap (Finset.mem_univ i)
  have hε_bound : ((n : ℝ) + 1) * ε < δ := by
    dsimp only [ε]
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  have hqi := hq_hi i
  dsimp only [gap] at hδ_le
  linarith

end Relations

/-! ## Section 3: Minimal Counterexample, Slot Matching & Subspace Dimension Inequality -/

section MinCounterexample

/-- Two-copy slot type `{0, 1} × Fin n` (`0` = first step in `A`, `1` = first step in `B`). -/
private abbrev Slot (n : ℕ) := Fin 2 × Fin n

/-- Total number of ordered pairs in a relation on `Fin n`. -/
private noncomputable def relCard {n : ℕ} (Γ : Fin n → Fin n → Prop) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => Γ p.1 p.2).card

/-- Adjacency in the bipartite slot graph: `(0, j) ~ y ↔ B j y`, `(1, j) ~ y ↔ A j y`. -/
private def slotAdj {n : ℕ} (A B : Fin n → Fin n → Prop) (s : Slot n) (y : Fin n) : Prop :=
  if s.1 = 0 then B s.2 y else A s.2 y

/-- Membership in `S_i`: `(0, j) ∈ S_i ↔ A i j`, `(1, j) ∈ S_i ↔ B i j`. -/
private def slotMem {n : ℕ} (A B : Fin n → Fin n → Prop) (i : Fin n) (s : Slot n) : Prop :=
  if s.1 = 0 then A i s.2 else B i s.2

/-- Membership in `S_i° = S_i \ {(0, i), (1, i)}`. -/
private def slotMemO {n : ℕ} (A B : Fin n → Fin n → Prop) (i : Fin n) (s : Slot n) : Prop :=
  slotMem A B i s ∧ s.2 ≠ i

private noncomputable def slotsOf {n : ℕ} (A B : Fin n → Fin n → Prop) (i : Fin n) :
    Finset (Slot n) :=
  Finset.univ.filter (slotMem A B i)

private noncomputable def slotsOfO {n : ℕ} (A B : Fin n → Fin n → Prop) (i : Fin n) :
    Finset (Slot n) :=
  Finset.univ.filter (slotMemO A B i)

private noncomputable def slotNbrs {n : ℕ} (A B : Fin n → Fin n → Prop) (S : Finset (Slot n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun y => ∃ s ∈ S, slotAdj A B s y

private lemma mem_slotsOf {n : ℕ} {A B : Fin n → Fin n → Prop} {i : Fin n} {s : Slot n} :
    s ∈ slotsOf A B i ↔ slotMem A B i s := by
  simp [slotsOf]

private lemma mem_slotsOfO {n : ℕ} {A B : Fin n → Fin n → Prop} {i : Fin n} {s : Slot n} :
    s ∈ slotsOfO A B i ↔ slotMemO A B i s := by
  simp [slotsOfO]

private lemma mem_slotNbrs {n : ℕ} {A B : Fin n → Fin n → Prop} {S : Finset (Slot n)} {y : Fin n} :
    y ∈ slotNbrs A B S ↔ ∃ s ∈ S, slotAdj A B s y := by
  simp [slotNbrs]

private lemma slotMem_refl {n : ℕ} {A B : Fin n → Fin n → Prop} (h : Compatible A B)
    (t : Fin 2) (i : Fin n) : slotMem A B i (t, i) := by
  by_cases ht : t = 0
  · simp [slotMem, ht, h.1 i]
  · simp [slotMem, ht, h.2.1 i]

private lemma slot_two_step {n : ℕ} {A B : Fin n → Fin n → Prop} {i y : Fin n} {s : Slot n}
    (hm : slotMem A B i s) (ha : slotAdj A B s y) : relC A B i y := by
  rcases s with ⟨t, j⟩
  by_cases ht : t = 0
  · simp only [slotMem, slotAdj, ht, ↓reduceIte] at hm ha
    exact Or.inl ⟨j, hm, ha⟩
  · simp only [slotMem, slotAdj, ht, ↓reduceIte] at hm ha
    exact Or.inr ⟨j, hm, ha⟩

/-- Lemma 3.2 (full version): `N(S_i) = C(i)`. -/
private lemma slotNbrs_slotsOf {n : ℕ} {A B : Fin n → Fin n → Prop} (i : Fin n) :
    slotNbrs A B (slotsOf A B i) = relSet (relC A B) i := by
  ext y
  simp only [mem_slotNbrs, mem_slotsOf, mem_relSet]
  constructor
  · rintro ⟨s, hm, ha⟩
    exact slot_two_step hm ha
  · rintro (⟨j, hA, hB⟩ | ⟨j, hB, hA⟩)
    · exact ⟨(0, j), by simp [slotMem, hA], by simp [slotAdj, hB]⟩
    · exact ⟨(1, j), by simp [slotMem, hB], by simp [slotAdj, hA]⟩

/-- Lemma 3.2 (off-diagonal version): `N(S_i°) = C°(i)`. -/
private lemma slotNbrs_slotsOfO {n : ℕ} {A B : Fin n → Fin n → Prop} (h : Compatible A B)
    (i : Fin n) :
    slotNbrs A B (slotsOfO A B i) = relSet (relOff (relC A B)) i := by
  ext y
  simp only [mem_slotNbrs, mem_slotsOfO, mem_relSet, relOff_C_iff h]
  constructor
  · rintro ⟨⟨t, j⟩, ⟨hm, hne⟩, ha⟩
    by_cases ht : t = 0
    · simp only [slotMem, slotAdj, ht, ↓reduceIte] at hm ha
      exact Or.inl ⟨j, ⟨hm, hne.symm⟩, ha⟩
    · simp only [slotMem, slotAdj, ht, ↓reduceIte] at hm ha
      exact Or.inr ⟨j, ⟨hm, hne.symm⟩, ha⟩
  · rintro (⟨j, ⟨hA, hne⟩, hB⟩ | ⟨j, ⟨hB, hne⟩, hA⟩)
    · exact ⟨(0, j), ⟨by simp [slotMem, hA], hne.symm⟩, by simp [slotAdj, hB]⟩
    · exact ⟨(1, j), ⟨by simp [slotMem, hB], hne.symm⟩, by simp [slotAdj, hA]⟩

private lemma card_slotsOf {n : ℕ} (A B : Fin n → Fin n → Prop) (i : Fin n) :
    (slotsOf A B i).card = (relSet A i).card + (relSet B i).card := by
  let s0 : Finset (Slot n) := (relSet A i).map ⟨fun j => (0, j), fun _ _ h => congrArg Prod.snd h⟩
  let s1 : Finset (Slot n) := (relSet B i).map ⟨fun j => (1, j), fun _ _ h => congrArg Prod.snd h⟩
  have hEq : slotsOf A B i = s0 ∪ s1 := by
    ext ⟨t, j⟩
    fin_cases t
    · simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and, slotMem, Fin.zero_eta,
        ↓reduceIte, Finset.mem_union, s0, s1, Finset.mem_map, mem_relSet]
      refine ⟨fun h => Or.inl ⟨j, h, rfl⟩, ?_⟩
      rintro (⟨a, ha, hEq'⟩ | ⟨_, _, hEq'⟩)
      · have haj : a = j := congrArg Prod.snd hEq'
        exact haj ▸ ha
      · exact absurd (congrArg Prod.fst hEq') one_ne_zero
    · simp only [slotsOf, Finset.mem_filter, Finset.mem_univ, true_and, slotMem, Fin.mk_one,
        one_ne_zero, ↓reduceIte, Finset.mem_union, s0, s1, Finset.mem_map, mem_relSet]
      refine ⟨fun h => Or.inr ⟨j, h, rfl⟩, ?_⟩
      rintro (⟨_, _, hEq'⟩ | ⟨a, ha, hEq'⟩)
      · exact absurd (congrArg Prod.fst hEq') zero_ne_one
      · have haj : a = j := congrArg Prod.snd hEq'
        exact haj ▸ ha
  have hdisj : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    rcases Finset.mem_map.mp h0 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h1 with ⟨_, _, h⟩
    have h01 := congrArg Prod.fst h
    exact one_ne_zero h01
  rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma card_slotsOfO {n : ℕ} {A B : Fin n → Fin n → Prop} (h : Compatible A B)
    (i : Fin n) :
    (slotsOfO A B i).card + 2 = (relSet A i).card + (relSet B i).card := by
  have hEq : slotsOf A B i = insert (0, i) (insert (1, i) (slotsOfO A B i)) := by
    ext ⟨t, j⟩
    fin_cases t
    · simp only [mem_slotsOf, slotMem, Fin.zero_eta, ↓reduceIte, Finset.mem_insert, Prod.mk.injEq,
        true_and, zero_ne_one, false_and, false_or, mem_slotsOfO, slotMemO]
      constructor
      · intro hA; by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr ⟨hA, hji⟩
      · rintro (rfl | ⟨hA, _⟩)
        · exact h.1 j
        · exact hA
    · simp only [mem_slotsOf, slotMem, Fin.mk_one, one_ne_zero, ↓reduceIte, Finset.mem_insert,
        Prod.mk.injEq, false_and, true_and, false_or, mem_slotsOfO, slotMemO]
      constructor
      · intro hB; by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr ⟨hB, hji⟩
      · rintro (rfl | ⟨hB, _⟩)
        · exact h.2.1 j
        · exact hB
  have h0 : ((0 : Fin 2), i) ∉ insert ((1 : Fin 2), i) (slotsOfO A B i) := by
    simp [mem_slotsOfO, slotMemO]
  have h1 : ((1 : Fin 2), i) ∉ slotsOfO A B i := by
    simp [mem_slotsOfO, slotMemO]
  have hc := card_slotsOf A B i
  rw [hEq, Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1] at hc
  omega

private lemma card_relSet_sdiff_slots {n : ℕ} {A B A' B' : Fin n → Fin n → Prop} (i : Fin n) :
    (slotsOf A B i \ slotsOf A' B' i).card =
      (relSet A i \ relSet A' i).card + (relSet B i \ relSet B' i).card := by
  let s0 : Finset (Slot n) :=
    (relSet A i \ relSet A' i).map ⟨fun j => (0, j), fun _ _ h => congrArg Prod.snd h⟩
  let s1 : Finset (Slot n) :=
    (relSet B i \ relSet B' i).map ⟨fun j => (1, j), fun _ _ h => congrArg Prod.snd h⟩
  have hEq : slotsOf A B i \ slotsOf A' B' i = s0 ∪ s1 := by
    ext ⟨t, j⟩
    fin_cases t
    · simp only [Finset.mem_sdiff, mem_slotsOf, slotMem, Fin.zero_eta, ↓reduceIte,
        Finset.mem_union, s0, s1, Finset.mem_map, mem_relSet]
      refine ⟨fun h => Or.inl ⟨j, h, rfl⟩, ?_⟩
      rintro (⟨a, ha, hEq'⟩ | ⟨_, _, hEq'⟩)
      · have haj : a = j := congrArg Prod.snd hEq'
        exact haj ▸ ha
      · exact absurd (congrArg Prod.fst hEq') one_ne_zero
    · simp only [Finset.mem_sdiff, mem_slotsOf, slotMem, Fin.mk_one, one_ne_zero, ↓reduceIte,
        Finset.mem_union, s0, s1, Finset.mem_map, mem_relSet]
      refine ⟨fun h => Or.inr ⟨j, h, rfl⟩, ?_⟩
      rintro (⟨_, _, hEq'⟩ | ⟨a, ha, hEq'⟩)
      · exact absurd (congrArg Prod.fst hEq') zero_ne_one
      · have haj : a = j := congrArg Prod.snd hEq'
        exact haj ▸ ha
  have hdisj : Disjoint s0 s1 := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    rcases Finset.mem_map.mp h0 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h1 with ⟨_, _, h⟩
    have h01 := congrArg Prod.fst h
    exact one_ne_zero h01
  rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Minimal counterexample package on `Fin n`. -/
private structure MinCounter (n : ℕ) where
  hn : 0 < n
  A : Fin n → Fin n → Prop
  B : Fin n → Fin n → Prop
  compat : Compatible A B
  bad : ∀ i : Fin n, (relSet (relC A B) i).card + 1 < (relSet A i).card + (relSet B i).card
  minimal : ∀ A' B' : Fin n → Fin n → Prop, Compatible A' B' →
    relCard A' + relCard B' < relCard A + relCard B →
    ∃ i : Fin n, (relSet A' i).card + (relSet B' i).card ≤ (relSet (relC A' B') i).card + 1

private noncomputable def MinCounter.eps {n : ℕ} (M : MinCounter n) (i : Fin n) : ℕ :=
  (relSet M.A i).card + (relSet M.B i).card - (relSet (relC M.A M.B) i).card - 1

private noncomputable def MinCounter.epsSum {n : ℕ} (M : MinCounter n) (J : Finset (Fin n)) : ℕ :=
  ∑ i ∈ J, M.eps i

private lemma MinCounter.eps_pos {n : ℕ} (M : MinCounter n) (i : Fin n) : 1 ≤ M.eps i := by
  have := M.bad i; dsimp only [MinCounter.eps]; omega

private lemma MinCounter.card_slots_eq {n : ℕ} (M : MinCounter n) (i : Fin n) :
    (relSet M.A i).card + (relSet M.B i).card =
      (relSet (relC M.A M.B) i).card + 1 + M.eps i := by
  have := M.bad i; dsimp only [MinCounter.eps]; omega

/-- Lemma 3.1: deleting pairs from a minimal counterexample produces a vertex where the loss in
`A(i)` and `B(i)` exceeds the loss in `C(i)` by at least `ε_i`. -/
private lemma MinCounter.delete_lemma {n : ℕ} (M : MinCounter n)
    {A' B' : Fin n → Fin n → Prop}
    (hAsub : ∀ u v, A' u v → M.A u v) (hBsub : ∀ u v, B' u v → M.B u v)
    (hArefl : ∀ v, A' v v) (hBrefl : ∀ v, B' v v)
    (hne : (∃ u v, M.A u v ∧ ¬ A' u v) ∨ (∃ u v, M.B u v ∧ ¬ B' u v)) :
    ∃ i : Fin n,
      (relSet (relC M.A M.B) i \ relSet (relC A' B') i).card + M.eps i ≤
      (relSet M.A i \ relSet A' i).card + (relSet M.B i \ relSet B' i).card := by
  have hcomp' : Compatible A' B' :=
    ⟨hArefl, hBrefl, fun u v h1 h2 => M.compat.2.2 u v (hAsub u v h1) (hBsub v u h2)⟩
  have hcard_le_A : relCard A' ≤ relCard M.A := Finset.card_le_card fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hAsub p.1 p.2 hp
  have hcard_le_B : relCard B' ≤ relCard M.B := Finset.card_le_card fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hBsub p.1 p.2 hp
  have hcard_lt : relCard A' + relCard B' < relCard M.A + relCard M.B := by
    rcases hne with ⟨u, v, h1, h2⟩ | ⟨u, v, h1, h2⟩
    · have hlt : relCard A' < relCard M.A := Finset.card_lt_card <|
        Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hAsub p.1 p.2 hp,
          fun heq => h2 (by
            have : (u, v) ∈ Finset.univ.filter (fun p : Fin n × Fin n => A' p.1 p.2) := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            exact (Finset.mem_filter.mp this).2)⟩
      omega
    · have hlt : relCard B' < relCard M.B := Finset.card_lt_card <|
        Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hBsub p.1 p.2 hp,
          fun heq => h2 (by
            have : (u, v) ∈ Finset.univ.filter (fun p : Fin n × Fin n => B' p.1 p.2) := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            exact (Finset.mem_filter.mp this).2)⟩
      omega
  obtain ⟨i, hi⟩ := M.minimal A' B' hcomp' hcard_lt
  refine ⟨i, ?_⟩
  have hsubA : relSet A' i ⊆ relSet M.A i := fun j hj => mem_relSet.mpr (hAsub i j (mem_relSet.mp hj))
  have hsubB : relSet B' i ⊆ relSet M.B i := fun j hj => mem_relSet.mpr (hBsub i j (mem_relSet.mp hj))
  have hsubC : relSet (relC A' B') i ⊆ relSet (relC M.A M.B) i := fun j hj => by
    rcases mem_relSet.mp hj with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
    · exact mem_relSet.mpr (Or.inl ⟨k, hAsub i k h1, hBsub k j h2⟩)
    · exact mem_relSet.mpr (Or.inr ⟨k, hBsub i k h1, hAsub k j h2⟩)
  have hcsA := Finset.card_sdiff_add_card_eq_card hsubA
  have hcsB := Finset.card_sdiff_add_card_eq_card hsubB
  have hcsC := Finset.card_sdiff_add_card_eq_card hsubC
  have heps := M.card_slots_eq i
  omega

/-- Lemma 3.3: Hall matching `μ : C°(i) → S_i°` with `μ(y) ~ y` for every `y ∈ C°(i)`. -/
private lemma MinCounter.exists_slot_matching {n : ℕ} (M : MinCounter n) (i : Fin n) :
    ∃ μ : Fin n → Slot n,
      (∀ y ∈ relSet (relOff (relC M.A M.B)) i,
        μ y ∈ slotsOfO M.A M.B i ∧ slotAdj M.A M.B (μ y) y) ∧
      Set.InjOn μ (relSet (relOff (relC M.A M.B)) i : Set (Fin n)) := by
  let Co := relSet (relOff (relC M.A M.B)) i
  let t : {y // y ∈ Co} → Finset (Slot n) :=
    fun y => (slotsOfO M.A M.B i).filter fun s => slotAdj M.A M.B s y.1
  have hHall : ∀ T : Finset {y // y ∈ Co}, T.card ≤ (T.biUnion t).card := by
    intro T
    by_cases hT : T.Nonempty
    · let ST : Finset (Slot n) := T.biUnion t
      have hST_sub : ST ⊆ slotsOfO M.A M.B i := by
        intro s hs
        rcases Finset.mem_biUnion.mp hs with ⟨y, _, hy⟩
        exact (Finset.mem_filter.mp hy).1
      have hST_ne : ST.Nonempty := by
        obtain ⟨y₀, hy₀⟩ := hT
        have hmem : y₀.1 ∈ slotNbrs M.A M.B (slotsOfO M.A M.B i) := by
          rw [slotNbrs_slotsOfO M.compat i]; exact y₀.2
        rcases mem_slotNbrs.mp hmem with ⟨s, hs, hsa⟩
        exact ⟨s, Finset.mem_biUnion.mpr ⟨y₀, hy₀, Finset.mem_filter.mpr ⟨hs, hsa⟩⟩⟩
      let A' : Fin n → Fin n → Prop := fun u v => M.A u v ∧ ¬ (u = i ∧ (0, v) ∈ ST)
      let B' : Fin n → Fin n → Prop := fun u v => M.B u v ∧ ¬ (u = i ∧ (1, v) ∈ ST)
      have hArefl : ∀ v, A' v v := fun v => ⟨M.compat.1 v, fun ⟨hvi, hmem⟩ => by
        subst hvi; exact (mem_slotsOfO.mp (hST_sub hmem)).2 rfl⟩
      have hBrefl : ∀ v, B' v v := fun v => ⟨M.compat.2.1 v, fun ⟨hvi, hmem⟩ => by
        subst hvi; exact (mem_slotsOfO.mp (hST_sub hmem)).2 rfl⟩
      have hne : (∃ u v, M.A u v ∧ ¬ A' u v) ∨ (∃ u v, M.B u v ∧ ¬ B' u v) := by
        obtain ⟨⟨tp, j⟩, hst⟩ := hST_ne
        have hsm := (mem_slotsOfO.mp (hST_sub hst)).1
        fin_cases tp
        · left; exact ⟨i, j, by simpa [slotMem] using hsm, fun h => h.2 ⟨rfl, hst⟩⟩
        · right; exact ⟨i, j, by simpa [slotMem] using hsm, fun h => h.2 ⟨rfl, hst⟩⟩
      obtain ⟨k, hk⟩ := M.delete_lemma (fun _ _ h => h.1) (fun _ _ h => h.1) hArefl hBrefl hne
      have hki : k = i := by
        by_contra hne_k
        have hA0 : (relSet M.A k \ relSet A' k).card = 0 := by
          rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          intro j hj; exact mem_relSet.mpr ⟨mem_relSet.mp hj, fun h => hne_k h.1⟩
        have hB0 : (relSet M.B k \ relSet B' k).card = 0 := by
          rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          intro j hj; exact mem_relSet.mpr ⟨mem_relSet.mp hj, fun h => hne_k h.1⟩
        have heps := M.eps_pos k
        omega
      subst hki
      have hdel_eq : (relSet M.A k \ relSet A' k).card + (relSet M.B k \ relSet B' k).card =
          ST.card := by
        rw [← card_relSet_sdiff_slots k]
        congr 1; ext ⟨tp, j⟩
        fin_cases tp
        · simp only [Finset.mem_sdiff, mem_slotsOf, slotMem, Fin.zero_eta, ↓reduceIte, A']
          constructor
          · rintro ⟨hA, hnot⟩
            by_contra hns
            exact hnot ⟨hA, fun ⟨_, hs⟩ => hns hs⟩
          · intro hmem
            have hA : M.A k j := by simpa [slotMem] using (mem_slotsOfO.mp (hST_sub hmem)).1
            exact ⟨hA, fun h => h.2 ⟨trivial, hmem⟩⟩
        · simp only [Finset.mem_sdiff, mem_slotsOf, slotMem, Fin.mk_one, one_ne_zero, ↓reduceIte, B']
          constructor
          · rintro ⟨hB, hnot⟩
            by_contra hns
            exact hnot ⟨hB, fun ⟨_, hs⟩ => hns hs⟩
          · intro hmem
            have hB : M.B k j := by simpa [slotMem] using (mem_slotsOfO.mp (hST_sub hmem)).1
            exact ⟨hB, fun h => h.2 ⟨trivial, hmem⟩⟩
      have hT_sub : T.image Subtype.val ⊆ relSet (relC M.A M.B) k \ relSet (relC A' B') k := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨y', hy'T, rfl⟩
        have hyC : relOff (relC M.A M.B) k y'.1 := mem_relSet.mp y'.2
        refine Finset.mem_sdiff.mpr ⟨mem_relSet.mpr hyC.1, fun hC' => ?_⟩
        rcases mem_relSet.mp hC' with ⟨j, hAj, hBjy⟩ | ⟨j, hBj, hAjy⟩
        · by_cases hjk : j = k
          · subst hjk
            have hmemO : ((1 : Fin 2), y'.1) ∈ slotsOfO M.A M.B j :=
              mem_slotsOfO.mpr ⟨by simp [slotMem, hBjy.1], hyC.2.symm⟩
            have hadj : slotAdj M.A M.B (1, y'.1) y'.1 := by simp [slotAdj, M.compat.1 y'.1]
            have hst : ((1 : Fin 2), y'.1) ∈ ST :=
              Finset.mem_biUnion.mpr ⟨y', hy'T, Finset.mem_filter.mpr ⟨hmemO, hadj⟩⟩
            exact hBjy.2 ⟨rfl, hst⟩
          · have hmemO : ((0 : Fin 2), j) ∈ slotsOfO M.A M.B k :=
              mem_slotsOfO.mpr ⟨by simp [slotMem, hAj.1], hjk⟩
            have hadj : slotAdj M.A M.B (0, j) y'.1 := by simp [slotAdj, hBjy.1]
            have hst : ((0 : Fin 2), j) ∈ ST :=
              Finset.mem_biUnion.mpr ⟨y', hy'T, Finset.mem_filter.mpr ⟨hmemO, hadj⟩⟩
            exact hAj.2 ⟨rfl, hst⟩
        · by_cases hjk : j = k
          · subst hjk
            have hmemO : ((0 : Fin 2), y'.1) ∈ slotsOfO M.A M.B j :=
              mem_slotsOfO.mpr ⟨by simp [slotMem, hAjy.1], hyC.2.symm⟩
            have hadj : slotAdj M.A M.B (0, y'.1) y'.1 := by simp [slotAdj, M.compat.2.1 y'.1]
            have hst : ((0 : Fin 2), y'.1) ∈ ST :=
              Finset.mem_biUnion.mpr ⟨y', hy'T, Finset.mem_filter.mpr ⟨hmemO, hadj⟩⟩
            exact hAjy.2 ⟨rfl, hst⟩
          · have hmemO : ((1 : Fin 2), j) ∈ slotsOfO M.A M.B k :=
              mem_slotsOfO.mpr ⟨by simp [slotMem, hBj.1], hjk⟩
            have hadj : slotAdj M.A M.B (1, j) y'.1 := by simp [slotAdj, hAjy.1]
            have hst : ((1 : Fin 2), j) ∈ ST :=
              Finset.mem_biUnion.mpr ⟨y', hy'T, Finset.mem_filter.mpr ⟨hmemO, hadj⟩⟩
            exact hBj.2 ⟨rfl, hst⟩
      have hTcard : T.card ≤ (relSet (relC M.A M.B) k \ relSet (relC A' B') k).card := by
        have := Finset.card_le_card hT_sub
        rwa [Finset.card_image_of_injective _ Subtype.val_injective] at this
      have heps := M.eps_pos k
      change T.card ≤ ST.card
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      simp
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  refine ⟨fun y => if hy : y ∈ Co then f ⟨y, hy⟩ else (0, y), ?_, ?_⟩
  · intro y hy
    dsimp only
    rw [dite_eq_left hy]
    exact Finset.mem_filter.mp (hfmem ⟨y, hy⟩)
  · intro y₁ hy₁ y₂ hy₂ heq
    have hy1 : y₁ ∈ Co := Finset.mem_coe.mp hy₁
    have hy2 : y₂ ∈ Co := Finset.mem_coe.mp hy₂
    simp only [hy1, hy2, ↓reduceDIte] at heq
    exact congrArg Subtype.val (hfinj heq)

/-! ### Subspace helpers for Lemma 3.4 -/

section SubspaceHelpers

variable (K : Type*) [Field K] {n : ℕ}

/-- Coordinate subspace `K^T = {u : Fin n → K | ∀ i ∉ T, u i = 0}`. -/
private def coordSub (T : Finset (Fin n)) : Submodule K (Fin n → K) where
  carrier := {u | ∀ i, i ∉ T → u i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha i hi := by simp [ha i hi]

/-- Zero-sum hyperplane `H(T) = {u ∈ K^T | ∑ i ∈ T, u i = 0}`. -/
private def zeroSumSub (T : Finset (Fin n)) : Submodule K (Fin n → K) where
  carrier := {u | (∀ i, i ∉ T → u i = 0) ∧ ∑ i ∈ T, u i = 0}
  add_mem' ha hb := ⟨fun i hi => by simp [ha.1 i hi, hb.1 i hi],
    by simp [Finset.sum_add_distrib, ha.2, hb.2]⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' c _ ha := ⟨fun i hi => by simp [ha.1 i hi],
    by simp [← Finset.mul_sum, ha.2]⟩

private lemma zeroSumSub_le_coordSub (T : Finset (Fin n)) :
    zeroSumSub K T ≤ coordSub K T :=
  fun _ hu => hu.1

private lemma zeroSumSub_mono {S T : Finset (Fin n)} (hST : S ⊆ T) :
    zeroSumSub K S ≤ zeroSumSub K T := by
  intro u hu
  refine ⟨fun i hi => hu.1 i (fun h => hi (hST h)), ?_⟩
  rw [← Finset.sum_sdiff hST]
  have h0 : ∑ i ∈ T \ S, u i = 0 := Finset.sum_eq_zero fun i hi =>
    hu.1 i (Finset.mem_sdiff.mp hi).2
  rw [h0, zero_add, hu.2]

private lemma single_mem_coordSub {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T) :
    Pi.single i (1 : K) ∈ coordSub K T := fun j hj => by
  have hji : j ≠ i := fun h => hj (h ▸ hi)
  exact Pi.single_eq_of_ne hji 1

private lemma single_not_mem_zeroSumSub {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T) :
    Pi.single i (1 : K) ∉ zeroSumSub K T := by
  intro hmem
  have hsum := hmem.2
  rw [Finset.sum_eq_single i] at hsum
  · simp at hsum
  · intro j _ hji; exact Pi.single_eq_of_ne hji 1
  · intro h; exact (h hi).elim

private lemma coordSub_eq_span_single (T : Finset (Fin n)) :
    coordSub K T = Submodule.span K (Set.range (fun i : T => Pi.single i.1 (1 : K))) := by
  apply le_antisymm
  · intro u hu
    have hu_eq : u = ∑ i : T, u i.1 • Pi.single i.1 (1 : K) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j ∈ T
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro i _ hne
          have hji : j ≠ i.1 := fun h => hne (Subtype.ext h.symm)
          simp [Pi.single_eq_of_ne hji]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [hu j hj]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        have hji : j ≠ i.1 := fun h => hj (h ▸ i.2)
        simp [Pi.single_eq_of_ne hji]
    rw [hu_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact single_mem_coordSub K i.2

private lemma finrank_coordSub (T : Finset (Fin n)) :
    Module.finrank K (coordSub K T) = T.card := by
  rw [coordSub_eq_span_single K T, finrank_span_eq_card, Fintype.card_coe]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrFun hg i.1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  rw [Finset.sum_eq_single i] at this
  · simpa using this
  · intro j _ hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Subtype.ext h.symm)
    simp [Pi.single_eq_of_ne hne']
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma finrank_zeroSumSub {T : Finset (Fin n)} (hT : T.Nonempty) :
    Module.finrank K (zeroSumSub K T) + 1 = T.card := by
  let φ : coordSub K T →ₗ[K] K :=
    { toFun := fun u => ∑ i ∈ T, u.1 i
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [← Finset.mul_sum] }
  have hsurj : LinearMap.range φ = ⊤ := by
    apply le_antisymm le_top
    intro c _
    obtain ⟨i₀, hi₀⟩ := hT
    refine ⟨⟨c • Pi.single i₀ (1 : K), Submodule.smul_mem _ c (single_mem_coordSub K hi₀)⟩, ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact (h hi₀).elim
  have hker_eq : Module.finrank K (LinearMap.ker φ) = Module.finrank K (zeroSumSub K T) := by
    let e : LinearMap.ker φ ≃ₗ[K] zeroSumSub K T :=
      { toFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun u => ⟨⟨u.1, u.2.1⟩, u.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_self, hker_eq, finrank_coordSub K T] at hrn
  omega

private lemma finrank_zeroSumSub_empty :
    Module.finrank K (zeroSumSub K (∅ : Finset (Fin n))) = 0 := by
  have hbot : zeroSumSub K (∅ : Finset (Fin n)) = ⊥ := by
    ext u
    simp only [zeroSumSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Finset.notMem_empty, not_false_eq_true, forall_const, Finset.sum_empty,
      and_true, Submodule.mem_bot]
    exact ⟨fun h => funext h, fun h => by rw [h]; intro; rfl⟩
  rw [hbot, finrank_bot]

private lemma finrank_sup_single_of_notMem {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) {x : V} (hx : x ∉ U) :
    Module.finrank K (U ⊔ Submodule.span K {x} : Submodule K V) = Module.finrank K U + 1 := by
  have hne : x ≠ 0 := fun h => hx (h ▸ U.zero_mem)
  have hinf : U ⊓ Submodule.span K {x} = ⊥ := by
    ext y
    simp only [Submodule.mem_inf, Submodule.mem_span_singleton, Submodule.mem_bot]
    constructor
    · rintro ⟨hyU, c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        apply hx
        have := U.smul_mem c⁻¹ hyU
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    · rintro rfl; exact ⟨U.zero_mem, 0, by simp⟩
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {x})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne] at hmod
  exact hmod

private lemma finrank_sup_single_le {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) (x : V) :
    Module.finrank K (U ⊔ Submodule.span K {x} : Submodule K V) ≤ Module.finrank K U + 1 := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {x})
  have hle : Module.finrank K (Submodule.span K {x}) ≤ 1 := by
    by_cases hx : x = 0
    · rw [hx, Submodule.span_zero_singleton, finrank_bot]; omega
    · rw [finrank_span_singleton hx]
  omega

/-- Slot incidence subset `J_s = {i ∈ J | s ∈ S_i}`. -/
private noncomputable def Js (A B : Fin n → Fin n → Prop) (J : Finset (Fin n)) (s : Slot n) :
    Finset (Fin n) :=
  J.filter fun i => slotMem A B i s

/-- Endpoint incidence subset `J^y = {i ∈ J | y ∈ C(i)}`. -/
private noncomputable def Jy (A B : Fin n → Fin n → Prop) (J : Finset (Fin n)) (y : Fin n) :
    Finset (Fin n) :=
  J.filter fun i => relC A B i y

private lemma Js_subset_Jy {A B : Fin n → Fin n → Prop} {J : Finset (Fin n)}
    {s : Slot n} {y : Fin n} (hsy : slotAdj A B s y) :
    Js A B J s ⊆ Jy A B J y := by
  intro i hi
  rcases Finset.mem_filter.mp hi with ⟨hiJ, hm⟩
  exact Finset.mem_filter.mpr ⟨hiJ, slot_two_step hm hsy⟩

/-- Lemma 3.4: For any field `K`, `J ⊆ Fin n`, and subspaces `U_s ≤ H(J_s)` with
`W_y = ∑_{s ~ y} U_s`, we have `∑_s dim U_s - ∑_y dim W_y ≤ ε(J)`, strictly if some `U_s ≠ H(J_s)`. -/
private lemma MinCounter.dim_ineq_subspaces {n : ℕ} (M : MinCounter n)
    (J : Finset (Fin n))
    (U : Slot n → Submodule K (Fin n → K))
    (hU : ∀ s : Slot n, U s ≤ zeroSumSub K (Js M.A M.B J s)) :
    let W : Fin n → Submodule K (Fin n → K) :=
      fun y => ⨆ (s : Slot n) (_ : slotAdj M.A M.B s y), U s
    (∑ s : Slot n, (Module.finrank K (U s) : ℤ)) -
      (∑ y : Fin n, (Module.finrank K (W y) : ℤ)) ≤ (M.epsSum J : ℤ) ∧
    ((∃ s : Slot n, U s ≠ zeroSumSub K (Js M.A M.B J s)) →
      (∑ s : Slot n, (Module.finrank K (U s) : ℤ)) -
        (∑ y : Fin n, (Module.finrank K (W y) : ℤ)) < (M.epsSum J : ℤ)) := by
  intro W
  let eVec : Fin n → (Fin n → K) := fun i => Pi.single i (1 : K)
  let Incid : Finset (Fin n × Slot n) :=
    Finset.univ.filter fun p => p.1 ∈ J ∧ slotMem M.A M.B p.1 p.2
  let Pi0 : Finset (Fin n × Slot n) :=
    Finset.univ.filter fun p => p.1 ∈ J ∧ p.2.2 = p.1
  have hPi0_sub : Pi0 ⊆ Incid := by
    intro ⟨i, t, j⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hiJ, hji⟩
    change j = i at hji
    subst hji
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiJ, slotMem_refl M.compat t j⟩
  let UM : Finset (Fin n × Slot n) → Slot n → Submodule K (Fin n → K) :=
    fun S s => U s ⊔ ⨆ (i : Fin n) (_ : (i, s) ∈ S), Submodule.span K {eVec i}
  let WM : Finset (Fin n × Slot n) → Fin n → Submodule K (Fin n → K) :=
    fun S y => W y ⊔ (if y ∈ J then Submodule.span K {eVec y} else ⊥) ⊔
      ⨆ (p : Fin n × Slot n) (_ : p ∈ S ∧ p ∉ Pi0 ∧ slotAdj M.A M.B p.2 y),
        Submodule.span K {eVec p.1}
  let beta : Finset (Fin n × Slot n) → ℤ := fun S =>
    (∑ s : Slot n, (Module.finrank K (UM S s) : ℤ)) -
      (∑ y : Fin n, (Module.finrank K (WM S y) : ℤ))
  let Miss : Finset (Fin n × Slot n) → Finset (Fin n × Slot n) :=
    fun S => Incid.filter fun p => eVec p.1 ∉ UM S p.2
  let AM : Finset (Fin n × Slot n) → Fin n → Fin n → Prop :=
    fun S i j => M.A i j ∧ (i, (0, j)) ∉ Miss S
  let BM : Finset (Fin n × Slot n) → Fin n → Fin n → Prop :=
    fun S i j => M.B i j ∧ (i, (1, j)) ∉ Miss S
  have hW_le_H : ∀ y : Fin n, W y ≤ zeroSumSub K (Jy M.A M.B J y) := fun y =>
    iSup₂_le fun s hsy => (hU s).trans (zeroSumSub_mono K (Js_subset_Jy hsy))
  have hUM_le_coord : ∀ (S : Finset (Fin n × Slot n)), S ⊆ Incid → ∀ s : Slot n,
      UM S s ≤ coordSub K (Js M.A M.B J s) := by
    intro S hS s
    refine sup_le ((hU s).trans (zeroSumSub_le_coordSub K _)) (iSup₂_le fun i hi => ?_)
    rw [Submodule.span_singleton_le_iff_mem]
    rcases (Finset.mem_filter.mp (hS hi)).2 with ⟨hiJ, hm⟩
    exact single_mem_coordSub K (Finset.mem_filter.mpr ⟨hiJ, hm⟩)
  have hWM_le_coord : ∀ (S : Finset (Fin n × Slot n)), S ⊆ Incid → ∀ y : Fin n,
      WM S y ≤ coordSub K (Jy M.A M.B J y) := by
    intro S hS y
    refine sup_le (sup_le ((hW_le_H y).trans (zeroSumSub_le_coordSub K _)) ?_) (iSup₂_le fun p hp => ?_)
    · by_cases hy : y ∈ J
      · simp only [hy, ↓reduceIte, Submodule.span_singleton_le_iff_mem]
        exact single_mem_coordSub K (Finset.mem_filter.mpr ⟨hy, relC_refl M.compat y⟩)
      · simp [hy]
    · rw [Submodule.span_singleton_le_iff_mem]
      rcases (Finset.mem_filter.mp (hS hp.1)).2 with ⟨hiJ, hm⟩
      exact single_mem_coordSub K (Finset.mem_filter.mpr ⟨hiJ, slot_two_step hm hp.2.2⟩)
  have hmemUM_of : ∀ (S : Finset (Fin n × Slot n)) (s : Slot n) (i : Fin n),
      (i, s) ∈ S → eVec i ∈ UM S s := fun S s i hi =>
    (le_sup_right : (⨆ j : Fin n, ⨆ (_ : (j, s) ∈ S), Submodule.span K {eVec j}) ≤ UM S s)
      (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
        (Submodule.subset_span (Set.mem_singleton _))))
  have hAM_refl : ∀ (S : Finset (Fin n × Slot n)), Pi0 ⊆ S → ∀ v : Fin n, AM S v v := by
    intro S hPi0 v
    refine ⟨M.compat.1 v, fun hmiss => ?_⟩
    have hvJ : v ∈ J := (Finset.mem_filter.mp (Finset.mem_filter.mp hmiss).1).2.1
    have hmemS : (v, ((0 : Fin 2), v)) ∈ S :=
      hPi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvJ, rfl⟩)
    exact (Finset.mem_filter.mp hmiss).2 (hmemUM_of S (0, v) v hmemS)
  have hBM_refl : ∀ (S : Finset (Fin n × Slot n)), Pi0 ⊆ S → ∀ v : Fin n, BM S v v := by
    intro S hPi0 v
    refine ⟨M.compat.2.1 v, fun hmiss => ?_⟩
    have hvJ : v ∈ J := (Finset.mem_filter.mp (Finset.mem_filter.mp hmiss).1).2.1
    have hmemS : (v, ((1 : Fin 2), v)) ∈ S :=
      hPi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvJ, rfl⟩)
    exact (Finset.mem_filter.mp hmiss).2 (hmemUM_of S (1, v) v hmemS)
  -- Initial value: `beta Pi0 = beta0 + J.card`
  have hbeta_Pi0 : beta Pi0 =
      (∑ s : Slot n, (Module.finrank K (U s) : ℤ)) -
        (∑ y : Fin n, (Module.finrank K (W y) : ℤ)) + (J.card : ℤ) := by
    have hUM_sum : ∑ s : Slot n, (Module.finrank K (UM Pi0 s) : ℤ) =
        (∑ s : Slot n, (Module.finrank K (U s) : ℤ)) + 2 * (J.card : ℤ) := by
      have hterm : ∀ s : Slot n, (Module.finrank K (UM Pi0 s) : ℤ) =
          (Module.finrank K (U s) : ℤ) + if s.2 ∈ J then 1 else 0 := by
        intro ⟨t, j⟩
        by_cases hj : j ∈ J
        · have hsup : UM Pi0 (t, j) = U (t, j) ⊔ Submodule.span K {eVec j} := by
            dsimp only [UM]
            congr 1
            apply le_antisymm
            · refine iSup₂_le fun i hi => ?_
              rcases (Finset.mem_filter.mp hi).2 with ⟨_, hEq⟩
              rw [show i = j from hEq.symm]
            · exact le_iSup₂_of_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, rfl⟩) le_rfl
          have hj_Js : j ∈ Js M.A M.B J (t, j) :=
            Finset.mem_filter.mpr ⟨hj, slotMem_refl M.compat t j⟩
          have hnot : eVec j ∉ U (t, j) := fun hm =>
            single_not_mem_zeroSumSub K hj_Js (hU (t, j) hm)
          rw [hsup, finrank_sup_single_of_notMem K (U (t, j)) hnot]
          simp [hj]
        · have hsup : UM Pi0 (t, j) = U (t, j) := by
            dsimp only [UM]
            have hbot : (⨆ (i : Fin n) (_ : (i, (t, j)) ∈ Pi0), Submodule.span K {eVec i}) = ⊥ := by
              refine le_antisymm (iSup₂_le fun i hi => ?_) bot_le
              rcases (Finset.mem_filter.mp hi).2 with ⟨hiJ, hEq⟩
              change j = i at hEq
              exact (hj (hEq.symm ▸ hiJ)).elim
            rw [hbot, sup_bot_eq]
          rw [hsup]
          simp [hj]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      have hcnt : ∑ s : Slot n, (if s.2 ∈ J then (1 : ℤ) else 0) =
          ∑ _t : Fin 2, ∑ j : Fin n, if j ∈ J then (1 : ℤ) else 0 := Fintype.sum_prod_type _
      rw [hcnt]
      simp [Finset.univ_inter]
    have hWM_sum : ∑ y : Fin n, (Module.finrank K (WM Pi0 y) : ℤ) =
        (∑ y : Fin n, (Module.finrank K (W y) : ℤ)) + (J.card : ℤ) := by
      have hterm : ∀ y : Fin n, (Module.finrank K (WM Pi0 y) : ℤ) =
          (Module.finrank K (W y) : ℤ) + if y ∈ J then 1 else 0 := by
        intro y
        have hsup_eq : WM Pi0 y = W y ⊔ (if y ∈ J then Submodule.span K {eVec y} else ⊥) := by
          dsimp only [WM]
          have hbot : (⨆ (p : Fin n × Slot n) (_ : p ∈ Pi0 ∧ p ∉ Pi0 ∧ slotAdj M.A M.B p.2 y),
              Submodule.span K {eVec p.1}) = ⊥ :=
            le_antisymm (iSup₂_le fun _ hp => (hp.2.1 hp.1).elim) bot_le
          rw [hbot, sup_bot_eq]
        rw [hsup_eq]
        by_cases hy : y ∈ J
        · have hy_eq : W y ⊔ (if y ∈ J then Submodule.span K {eVec y} else ⊥) =
              W y ⊔ Submodule.span K {eVec y} := by simp [hy]
          rw [hy_eq]
          have hy_Jy : y ∈ Jy M.A M.B J y :=
            Finset.mem_filter.mpr ⟨hy, relC_refl M.compat y⟩
          have hnot : eVec y ∉ W y := fun hm =>
            single_not_mem_zeroSumSub K hy_Jy (hW_le_H y hm)
          rw [finrank_sup_single_of_notMem K (W y) hnot]
          simp [hy]
        · have hy_eq : W y ⊔ (if y ∈ J then Submodule.span K {eVec y} else ⊥) = W y := by
            simp [hy]
          rw [hy_eq]; simp [hy]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      simp [Finset.univ_inter]
    dsimp only [beta]
    rw [hUM_sum, hWM_sum]
    ring
  -- Claim A helper: `e_i ∈ WM S y` whenever `i ∈ J` and `(i, y) ∈ AM S ∪ BM S`
  have hsingle_WM : ∀ (S : Finset (Fin n × Slot n)),
      ∀ (i y : Fin n), i ∈ J → (AM S i y ∨ BM S i y) → eVec i ∈ WM S y := by
    intro S i y hiJ hab
    have hstep : ∀ (s : Slot n), s.2 = y → (i, s) ∈ Incid → (i, s) ∉ Miss S →
        slotAdj M.A M.B s y → eVec i ∈ WM S y := by
      intro s hs2 hinc hnotMiss hsy
      have hmemUM : eVec i ∈ UM S s := by
        by_contra hnot
        exact hnotMiss (Finset.mem_filter.mpr ⟨hinc, hnot⟩)
      have hUM_le : UM S s ≤ WM S y := by
        refine sup_le ((le_iSup_of_le s (le_iSup_of_le hsy (le_refl (U s)))).trans
          (le_sup_left.trans le_sup_left)) ?_
        refine iSup₂_le fun h hh => ?_
        by_cases hhp : (h, s) ∈ Pi0
        · rcases (Finset.mem_filter.mp hhp).2 with ⟨hhJ, hEq⟩
          have hhy : h = y := hEq.symm.trans hs2
          subst hhy
          rw [Submodule.span_singleton_le_iff_mem]
          exact ((by simp [hhJ] : Submodule.span K {eVec h} ≤
            if h ∈ J then Submodule.span K {eVec h} else ⊥).trans
            (le_sup_right.trans le_sup_left)) (Submodule.subset_span (Set.mem_singleton _))
        · rw [Submodule.span_singleton_le_iff_mem]
          have hmem : eVec h ∈ ⨆ (p : Fin n × Slot n)
              (_ : p ∈ S ∧ p ∉ Pi0 ∧ slotAdj M.A M.B p.2 y), Submodule.span K {eVec p.1} :=
            Submodule.mem_iSup_of_mem (h, s) (Submodule.mem_iSup_of_mem ⟨hh, hhp, hsy⟩
              (Submodule.subset_span (Set.mem_singleton _)))
          exact (le_sup_right : _ ≤ WM S y) hmem
      exact hUM_le hmemUM
    rcases hab with hA | hB
    · exact hstep (0, y) rfl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiJ, by simp [slotMem, hA.1]⟩)
        hA.2 (by simp [slotAdj, M.compat.2.1 y])
    · exact hstep (1, y) rfl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiJ, by simp [slotMem, hB.1]⟩)
        hB.2 (by simp [slotAdj, M.compat.1 y])
  -- Claim A: `e_i ∈ WM S y` for all `i ∈ J` and `y ∈ CM(i)`
  have hclaimA : ∀ (S : Finset (Fin n × Slot n)),
      ∀ (i y : Fin n), i ∈ J → relC (AM S) (BM S) i y → eVec i ∈ WM S y := by
    intro S i y hiJ hC
    have hstep2 : ∀ (s : Slot n), (i, s) ∈ Incid → (i, s) ∉ Miss S →
        slotAdj M.A M.B s y → (s.2 ∈ J → eVec s.2 ∈ WM S y) → eVec i ∈ WM S y := by
      intro s hinc hnotMiss hsy hmid
      have hmemUM : eVec i ∈ UM S s := by
        by_contra hnot
        exact hnotMiss (Finset.mem_filter.mpr ⟨hinc, hnot⟩)
      have hUM_le : UM S s ≤ WM S y := by
        refine sup_le ((le_iSup_of_le s (le_iSup_of_le hsy (le_refl (U s)))).trans
          (le_sup_left.trans le_sup_left)) ?_
        refine iSup₂_le fun h hh => ?_
        by_cases hhp : (h, s) ∈ Pi0
        · rcases (Finset.mem_filter.mp hhp).2 with ⟨hhJ, hEq⟩
          change s.2 = h at hEq
          rw [Submodule.span_singleton_le_iff_mem, ← hEq]
          exact hmid (hEq.symm ▸ hhJ)
        · rw [Submodule.span_singleton_le_iff_mem]
          have hmem : eVec h ∈ ⨆ (p : Fin n × Slot n)
              (_ : p ∈ S ∧ p ∉ Pi0 ∧ slotAdj M.A M.B p.2 y), Submodule.span K {eVec p.1} :=
            Submodule.mem_iSup_of_mem (h, s) (Submodule.mem_iSup_of_mem ⟨hh, hhp, hsy⟩
              (Submodule.subset_span (Set.mem_singleton _)))
          exact (le_sup_right : _ ≤ WM S y) hmem
      exact hUM_le hmemUM
    rcases hC with ⟨j, hAij, hBjy⟩ | ⟨j, hBij, hAjy⟩
    · exact hstep2 (0, j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiJ, by simp [slotMem, hAij.1]⟩)
        hAij.2 (by simp [slotAdj, hBjy.1]) (fun hjJ => hsingle_WM S j y hjJ (Or.inr hBjy))
    · exact hstep2 (1, j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiJ, by simp [slotMem, hBij.1]⟩)
        hBij.2 (by simp [slotAdj, hAjy.1]) (fun hjJ => hsingle_WM S j y hjJ (Or.inl hAjy))
  -- Claim B: if `Miss S` is nonempty, strictly enlarge `S` while increasing `beta` by ≥ 1
  have hclaimB : ∀ (S : Finset (Fin n × Slot n)), Pi0 ⊆ S → S ⊆ Incid → (Miss S).Nonempty →
      ∃ S' : Finset (Fin n × Slot n),
        S ⊂ S' ∧ S' ⊆ Incid ∧ beta S + 1 ≤ beta S' := by
    intro S hPi0 hS hMiss
    have hne : (∃ u v, M.A u v ∧ ¬ AM S u v) ∨ (∃ u v, M.B u v ∧ ¬ BM S u v) := by
      obtain ⟨⟨i, t, j⟩, hmiss⟩ := hMiss
      have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp hmiss).1).2.2
      fin_cases t
      · left; exact ⟨i, j, by simpa [slotMem] using hm, fun h => h.2 hmiss⟩
      · right; exact ⟨i, j, by simpa [slotMem] using hm, fun h => h.2 hmiss⟩
    obtain ⟨i, hi⟩ := M.delete_lemma (fun _ _ h => h.1) (fun _ _ h => h.1)
      (hAM_refl S hPi0) (hBM_refl S hPi0) hne
    let Sstar : Finset (Slot n) := Finset.univ.filter fun s => (i, s) ∈ Miss S
    have hSstar_card : Sstar.card =
        (relSet M.A i \ relSet (AM S) i).card + (relSet M.B i \ relSet (BM S) i).card := by
      rw [← card_relSet_sdiff_slots i]
      congr 1; ext ⟨t, j⟩
      fin_cases t
      · simp only [Sstar, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          mem_slotsOf, slotMem, Fin.zero_eta, ↓reduceIte, AM]
        constructor
        · intro hmiss
          have hA : M.A i j := by
            simpa [slotMem] using (Finset.mem_filter.mp (Finset.mem_filter.mp hmiss).1).2.2
          exact ⟨hA, fun h => h.2 hmiss⟩
        · rintro ⟨hA, hnot⟩
          by_contra hnm; exact hnot ⟨hA, hnm⟩
      · simp only [Sstar, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          mem_slotsOf, slotMem, Fin.mk_one, one_ne_zero, ↓reduceIte, BM]
        constructor
        · intro hmiss
          have hB : M.B i j := by
            simpa [slotMem] using (Finset.mem_filter.mp (Finset.mem_filter.mp hmiss).1).2.2
          exact ⟨hB, fun h => h.2 hmiss⟩
        · rintro ⟨hB, hnot⟩
          by_contra hnm; exact hnot ⟨hB, hnm⟩
    have hSstar_ne : Sstar.Nonempty := by
      have heps := M.eps_pos i
      exact Finset.card_pos.mp (by omega)
    let newPairs : Finset (Fin n × Slot n) :=
      Sstar.map ⟨fun s => (i, s), fun _ _ h => congrArg Prod.snd h⟩
    let S' : Finset (Fin n × Slot n) := S ∪ newPairs
    have hnew_disj : ∀ p ∈ newPairs, p ∉ S := by
      intro p hp hpS
      rcases Finset.mem_map.mp hp with ⟨s, hs, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2 (hmemUM_of S s i hpS)
    have hS_ssub : S ⊂ S' := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq => ?_⟩
      obtain ⟨s₀, hs₀⟩ := hSstar_ne
      have hp : (i, s₀) ∈ newPairs := Finset.mem_map.mpr ⟨s₀, hs₀, rfl⟩
      exact hnew_disj (i, s₀) hp (heq ▸ Finset.mem_union_right _ hp)
    have hS'_sub : S' ⊆ Incid := by
      refine Finset.union_subset hS fun p hp => ?_
      rcases Finset.mem_map.mp hp with ⟨s, hs, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).1
    have hnew_not_Pi0 : ∀ s ∈ Sstar, (i, s) ∉ Pi0 := by
      intro s hs hp0
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2 (hmemUM_of S s i (hPi0 hp0))
    have hUM_gain : ∑ s : Slot n, (Module.finrank K (UM S' s) : ℤ) =
        (∑ s : Slot n, (Module.finrank K (UM S s) : ℤ)) + (Sstar.card : ℤ) := by
      have hterm : ∀ s : Slot n, (Module.finrank K (UM S' s) : ℤ) =
          (Module.finrank K (UM S s) : ℤ) + if s ∈ Sstar then 1 else 0 := by
        intro s
        by_cases hs : s ∈ Sstar
        · have hsup : UM S' s = UM S s ⊔ Submodule.span K {eVec i} := by
            apply le_antisymm
            · refine sup_le (le_sup_left.trans le_sup_left) (iSup₂_le fun h hh => ?_)
              rcases Finset.mem_union.mp hh with hhS | hhNew
              · rw [Submodule.span_singleton_le_iff_mem]
                exact (le_sup_left : UM S s ≤ UM S s ⊔ Submodule.span K {eVec i}) (hmemUM_of S s h hhS)
              · rcases Finset.mem_map.mp hhNew with ⟨s', _, heq⟩
                have hi_eq : h = i := (congrArg Prod.fst heq).symm
                rw [hi_eq]; exact le_sup_right
            · refine sup_le (sup_le le_sup_left (iSup₂_le fun h hhS => by
                rw [Submodule.span_singleton_le_iff_mem]
                exact hmemUM_of S' s h (Finset.mem_union_left _ hhS))) ?_
              rw [Submodule.span_singleton_le_iff_mem]
              exact hmemUM_of S' s i (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨s, hs, rfl⟩))
          have hnot : eVec i ∉ UM S s :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2
          rw [hsup, finrank_sup_single_of_notMem K (UM S s) hnot]
          simp [hs]
        · have heq : UM S' s = UM S s := by
            apply le_antisymm
            · refine sup_le le_sup_left (iSup₂_le fun h hh => ?_)
              rcases Finset.mem_union.mp hh with hhS | hhNew
              · rw [Submodule.span_singleton_le_iff_mem]
                exact hmemUM_of S s h hhS
              · rcases Finset.mem_map.mp hhNew with ⟨s', hs', heq'⟩
                have hss : s' = s := congrArg Prod.snd heq'
                exact (hs (hss ▸ hs')).elim
            · refine sup_le le_sup_left (iSup₂_le fun h hhS => ?_)
              rw [Submodule.span_singleton_le_iff_mem]
              exact hmemUM_of S' s h (Finset.mem_union_left _ hhS)
          rw [heq]
          simp [hs]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      simp [Finset.univ_inter]
    have hWM_loss : ∑ y : Fin n, (Module.finrank K (WM S' y) : ℤ) ≤
        (∑ y : Fin n, (Module.finrank K (WM S y) : ℤ)) +
          ((relSet (relC M.A M.B) i \ relSet (relC (AM S) (BM S)) i).card : ℤ) := by
      have hterm : ∀ y : Fin n, (Module.finrank K (WM S' y) : ℤ) ≤
          (Module.finrank K (WM S y) : ℤ) +
            if y ∈ relSet (relC M.A M.B) i \ relSet (relC (AM S) (BM S)) i then 1 else 0 := by
        intro y
        by_cases hy : y ∈ relSet (relC M.A M.B) i \ relSet (relC (AM S) (BM S)) i
        · have hle : WM S' y ≤ WM S y ⊔ Submodule.span K {eVec i} := by
            refine sup_le (le_sup_left.trans le_sup_left) (iSup₂_le fun p hp => ?_)
            rcases Finset.mem_union.mp hp.1 with hpS | hpNew
            · rw [Submodule.span_singleton_le_iff_mem]
              exact (le_sup_left : WM S y ≤ WM S y ⊔ Submodule.span K {eVec i})
                ((le_sup_right : _ ≤ WM S y) (Submodule.mem_iSup_of_mem p
                  (Submodule.mem_iSup_of_mem ⟨hpS, hp.2.1, hp.2.2⟩
                    (Submodule.subset_span (Set.mem_singleton _)))))
            · rcases Finset.mem_map.mp hpNew with ⟨s, _, rfl⟩
              exact le_sup_right
          have hfr := (Submodule.finrank_mono hle).trans (finrank_sup_single_le K (WM S y) (eVec i))
          simp only [hy, ↓reduceIte]
          exact_mod_cast hfr
        · have hle : WM S' y ≤ WM S y := by
            refine sup_le le_sup_left (iSup₂_le fun p hp => ?_)
            rcases Finset.mem_union.mp hp.1 with hpS | hpNew
            · rw [Submodule.span_singleton_le_iff_mem]
              exact (le_sup_right : _ ≤ WM S y) (Submodule.mem_iSup_of_mem p
                (Submodule.mem_iSup_of_mem ⟨hpS, hp.2.1, hp.2.2⟩
                  (Submodule.subset_span (Set.mem_singleton _))))
            · rcases Finset.mem_map.mp hpNew with ⟨s, hs, rfl⟩
              have hinc := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).1
              rcases (Finset.mem_filter.mp hinc).2 with ⟨hiJ, hm⟩
              have hyC : y ∈ relSet (relC M.A M.B) i :=
                mem_relSet.mpr (slot_two_step hm hp.2.2)
              have hyCM : relC (AM S) (BM S) i y := by
                by_contra hnot
                exact hy (Finset.mem_sdiff.mpr ⟨hyC, fun hm' => hnot (mem_relSet.mp hm')⟩)
              rw [Submodule.span_singleton_le_iff_mem]
              exact hclaimA S i y hiJ hyCM
          have hfr := Submodule.finrank_mono hle
          simp only [hy, ↓reduceIte, add_zero]
          exact_mod_cast hfr
      calc ∑ y : Fin n, (Module.finrank K (WM S' y) : ℤ)
          ≤ ∑ y : Fin n, ((Module.finrank K (WM S y) : ℤ) +
              if y ∈ relSet (relC M.A M.B) i \ relSet (relC (AM S) (BM S)) i then 1 else 0) :=
            Finset.sum_le_sum fun y _ => hterm y
        _ = (∑ y : Fin n, (Module.finrank K (WM S y) : ℤ)) +
              ((relSet (relC M.A M.B) i \ relSet (relC (AM S) (BM S)) i).card : ℤ) := by
            rw [Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
              nsmul_eq_mul, mul_one]
            congr 2; ext y; simp
    refine ⟨S', hS_ssub, hS'_sub, ?_⟩
    have heps := M.eps_pos i
    dsimp only [beta]
    omega
  -- Termination by induction on `(Incid \ S).card`
  have hterm : ∀ k : ℕ, ∀ S : Finset (Fin n × Slot n),
      Pi0 ⊆ S → S ⊆ Incid → (Incid \ S).card = k →
      ∃ Sinf : Finset (Fin n × Slot n),
        Pi0 ⊆ Sinf ∧ Sinf ⊆ Incid ∧ Miss Sinf = ∅ ∧ beta S ≤ beta Sinf ∧
        ((Miss S).Nonempty → beta S + 1 ≤ beta Sinf) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hPi0 hS hk
      by_cases hM : (Miss S).Nonempty
      · obtain ⟨S', hssub, hS'sub, hgain⟩ := hclaimB S hPi0 hS hM
        have hlt : (Incid \ S').card < k := by
          rw [← hk]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ?_)
          constructor
          · exact Finset.sdiff_subset_sdiff Subset.rfl (le_of_lt hssub)
          · intro heq
            obtain ⟨p, hpS', hpS⟩ := Finset.exists_of_ssubset hssub
            have hmem : p ∈ Incid \ S := Finset.mem_sdiff.mpr ⟨hS'sub hpS', hpS⟩
            rw [← heq] at hmem
            exact (Finset.mem_sdiff.mp hmem).2 hpS'
        obtain ⟨Sinf, h1, h2, h3, h4, _⟩ := ih _ hlt S' (hPi0.trans (le_of_lt hssub)) hS'sub rfl
        exact ⟨Sinf, h1, h2, h3, by omega, fun _ => by omega⟩
      · exact ⟨S, hPi0, hS, Finset.not_nonempty_iff_eq_empty.mp hM, le_rfl,
          fun hne => (hM hne).elim⟩
  obtain ⟨Sinf, hPi0_inf, hinf_sub, hMiss_empty, hbeta_le, hbeta_lt⟩ :=
    hterm (Incid \ Pi0).card Pi0 Subset.rfl hPi0_sub rfl
  -- Compute `beta Sinf = J.card + epsSum J`
  have hbeta_inf : beta Sinf = (J.card : ℤ) + (M.epsSum J : ℤ) := by
    have hUM_eq : ∀ s : Slot n, UM Sinf s = coordSub K (Js M.A M.B J s) := by
      intro s
      apply le_antisymm (hUM_le_coord Sinf hinf_sub s)
      rw [coordSub_eq_span_single K (Js M.A M.B J s)]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      have hinc : (i.1, s) ∈ Incid :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.2).1,
          (Finset.mem_filter.mp i.2).2⟩
      by_contra hnot
      have hmem : (i.1, s) ∈ Miss Sinf := Finset.mem_filter.mpr ⟨hinc, hnot⟩
      rw [hMiss_empty] at hmem
      exact Finset.notMem_empty _ hmem
    have hAM_eq : AM Sinf = M.A := by
      funext i j; simp [AM, hMiss_empty]
    have hBM_eq : BM Sinf = M.B := by
      funext i j; simp [BM, hMiss_empty]
    have hWM_eq : ∀ y : Fin n, WM Sinf y = coordSub K (Jy M.A M.B J y) := by
      intro y
      apply le_antisymm (hWM_le_coord Sinf hinf_sub y)
      rw [coordSub_eq_span_single K (Jy M.A M.B J y)]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      have hi := Finset.mem_filter.mp i.2
      have hC : relC (AM Sinf) (BM Sinf) i.1 y := by rw [hAM_eq, hBM_eq]; exact hi.2
      exact hclaimA Sinf i.1 y hi.1 hC
    have hsumU : ∑ s : Slot n, (Module.finrank K (UM Sinf s) : ℤ) =
        ∑ i ∈ J, ((relSet M.A i).card + (relSet M.B i).card : ℤ) := by
      have h1 : ∑ s : Slot n, (Module.finrank K (UM Sinf s) : ℤ) =
          ∑ s : Slot n, ((Js M.A M.B J s).card : ℤ) :=
        Finset.sum_congr rfl fun s _ => by rw [hUM_eq s, finrank_coordSub K]
      rw [h1]
      have hswap : ∑ s : Slot n, ((Js M.A M.B J s).card : ℤ) =
          ∑ i ∈ J, ((slotsOf M.A M.B i).card : ℤ) := by
        have hL : ∑ s : Slot n, ((Js M.A M.B J s).card : ℤ) =
            ∑ s : Slot n, ∑ i ∈ J, if slotMem M.A M.B i s then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [Js]
        rw [hL, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [slotsOf]
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact_mod_cast card_slotsOf M.A M.B i
    have hsumW : ∑ y : Fin n, (Module.finrank K (WM Sinf y) : ℤ) =
        ∑ i ∈ J, ((relSet (relC M.A M.B) i).card : ℤ) := by
      have h1 : ∑ y : Fin n, (Module.finrank K (WM Sinf y) : ℤ) =
          ∑ y : Fin n, ((Jy M.A M.B J y).card : ℤ) :=
        Finset.sum_congr rfl fun y _ => by rw [hWM_eq y, finrank_coordSub K]
      rw [h1]
      have hL : ∑ y : Fin n, ((Jy M.A M.B J y).card : ℤ) =
          ∑ y : Fin n, ∑ i ∈ J, if relC M.A M.B i y then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [Jy]
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [relSet]
    dsimp only [beta]
    rw [hsumU, hsumW, ← Finset.sum_sub_distrib]
    have heq_sum : ∑ i ∈ J, (((relSet M.A i).card + (relSet M.B i).card : ℤ) -
        ((relSet (relC M.A M.B) i).card : ℤ)) = ∑ i ∈ J, (1 + (M.eps i : ℤ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have := M.card_slots_eq i
      omega
    rw [heq_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp [MinCounter.epsSum]
  constructor
  · linarith
  · rintro ⟨s₀, hs₀⟩
    have hlt_sub : U s₀ < zeroSumSub K (Js M.A M.B J s₀) := lt_of_le_of_ne (hU s₀) hs₀
    have hJne : (Js M.A M.B J s₀).Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have h0 : Module.finrank K (zeroSumSub K (Js M.A M.B J s₀)) = 0 := by
        rw [hE, finrank_zeroSumSub_empty]
      have hlt := Submodule.finrank_lt_finrank_of_lt hlt_sub
      omega
    have hfr_U : Module.finrank K (U s₀) + 2 ≤ (Js M.A M.B J s₀).card := by
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt_sub
      have h2 := finrank_zeroSumSub K hJne
      omega
    have hfr_UM : Module.finrank K (UM Pi0 s₀) ≤ Module.finrank K (U s₀) + 1 := by
      rcases s₀ with ⟨t, j⟩
      by_cases hj : j ∈ J
      · have hsup : UM Pi0 (t, j) = U (t, j) ⊔ Submodule.span K {eVec j} := by
          dsimp only [UM]; congr 1
          apply le_antisymm
          · refine iSup₂_le fun i hi => ?_
            rcases (Finset.mem_filter.mp hi).2 with ⟨_, hEq⟩
            rw [show i = j from hEq.symm]
          · exact le_iSup₂_of_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, rfl⟩) le_rfl
        rw [hsup]; exact finrank_sup_single_le K (U (t, j)) (eVec j)
      · have hsup : UM Pi0 (t, j) = U (t, j) := by
          dsimp only [UM]
          have hbot : (⨆ (i : Fin n) (_ : (i, (t, j)) ∈ Pi0), Submodule.span K {eVec i}) = ⊥ := by
            refine le_antisymm (iSup₂_le fun i hi => ?_) bot_le
            rcases (Finset.mem_filter.mp hi).2 with ⟨hiJ, hEq⟩
            change j = i at hEq
            exact (hj (hEq.symm ▸ hiJ)).elim
          rw [hbot, sup_bot_eq]
        rw [hsup]; omega
    have hmiss_ne : (Miss Pi0).Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have heq_coord : UM Pi0 s₀ = coordSub K (Js M.A M.B J s₀) := by
        apply le_antisymm (hUM_le_coord Pi0 hPi0_sub s₀)
        rw [coordSub_eq_span_single K (Js M.A M.B J s₀)]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        have hinc : (i.1, s₀) ∈ Incid :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.2).1,
            (Finset.mem_filter.mp i.2).2⟩
        by_contra hnot
        have hm : (i.1, s₀) ∈ Miss Pi0 := Finset.mem_filter.mpr ⟨hinc, hnot⟩
        rw [hE] at hm; exact Finset.notMem_empty _ hm
      rw [heq_coord, finrank_coordSub K] at hfr_UM
      omega
    have := hbeta_lt hmiss_ne
    linarith

end SubspaceHelpers

end MinCounterexample

/-! ## Section 4: Generic Block Matrices, `ZMod 2` Counting, Minor Lift & Normalized Solutions -/

section BlockMatrices

/-- Free-entry index type for pairs `(E, F)` of `nr × nr` block matrices supported on `(A, B)`. -/
private abbrev FreeIdx {n : ℕ} (A B : Fin n → Fin n → Prop) (r : ℕ) :=
  {p : (Slot n × Fin r) × (Fin n × Fin r) // slotAdj A B p.1.1 p.2.1}

/-- The stacked slot matrix `G(E, F)` indexed by `(Slot n × Fin r) × (Fin n × Fin r)`. -/
private noncomputable def matG {n r : ℕ} {A B : Fin n → Fin n → Prop} {K : Type*} [Zero K]
    (f : FreeIdx A B r → K) : Matrix (Slot n × Fin r) (Fin n × Fin r) K :=
  fun p q => if h : slotAdj A B p.1 q.1 then f ⟨(p, q), h⟩ else 0

/-- The first block matrix `E`, extracted from the negated second half of `G(E, F)`. -/
private noncomputable def matE {n r : ℕ} {A B : Fin n → Fin n → Prop} {K : Type*} [Ring K]
    (f : FreeIdx A B r → K) : Matrix (Fin n × Fin r) (Fin n × Fin r) K :=
  fun p q => -matG f ((1, p.1), p.2) q

/-- The second block matrix `F`, extracted from the first half of `G(E, F)`. -/
private noncomputable def matF {n r : ℕ} {A B : Fin n → Fin n → Prop} {K : Type*} [Zero K]
    (f : FreeIdx A B r → K) : Matrix (Fin n × Fin r) (Fin n × Fin r) K :=
  fun p q => matG f ((0, p.1), p.2) q

/-- Block-support predicate: `X (i, a) (j, b) = 0` whenever `¬ Γ i j`. -/
private def IsSupported {n r : ℕ} {K : Type*} [Zero K] (Γ : Fin n → Fin n → Prop)
    (X : Matrix (Fin n × Fin r) (Fin n × Fin r) K) : Prop :=
  ∀ i j : Fin n, ¬ Γ i j → ∀ a b : Fin r, X (i, a) (j, b) = 0

/-- Row-vector support predicate: `v (j, b) = 0` whenever `¬ T j`. -/
private def VecSupported {n r : ℕ} {K : Type*} [Zero K] (T : Fin n → Prop)
    (v : Fin n × Fin r → K) : Prop :=
  ∀ j : Fin n, ¬ T j → ∀ b : Fin r, v (j, b) = 0

/-- Slot-vector support predicate: `ℓ (s, a) = 0` whenever `¬ S s`. -/
private def SlotVecSupported {n r : ℕ} {K : Type*} [Zero K] (S : Slot n → Prop)
    (ℓ : Slot n × Fin r → K) : Prop :=
  ∀ s : Slot n, ¬ S s → ∀ a : Fin r, ℓ (s, a) = 0

/-- Combine row `α` of `X` and row `α` of `Y` into a slot row vector `(X, Y)_α`. -/
private def pairRow {n r : ℕ} {K : Type*}
    (X Y : Matrix (Fin n × Fin r) (Fin n × Fin r) K) (α : Fin n × Fin r) :
    Slot n × Fin r → K :=
  fun p => if p.1.1 = 0 then X α (p.1.2, p.2) else Y α (p.1.2, p.2)

/-- Extract the `i`-th diagonal `r × r` block. -/
private def diagBlock {n r : ℕ} {K : Type*}
    (X : Matrix (Fin n × Fin r) (Fin n × Fin r) K) (i : Fin n) : Matrix (Fin r) (Fin r) K :=
  fun a b => X (i, a) (i, b)

/-- Assemble a block-diagonal matrix from `D : Fin n → Matrix (Fin r) (Fin r) K`. -/
private def blockDiag {n r : ℕ} {K : Type*} [Zero K]
    (D : Fin n → Matrix (Fin r) (Fin r) K) : Matrix (Fin n × Fin r) (Fin n × Fin r) K :=
  fun p q => if p.1 = q.1 then D p.1 p.2 q.2 else 0

private lemma matG_map {n r : ℕ} {A B : Fin n → Fin n → Prop} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : FreeIdx A B r → R) :
    (matG f).map φ = matG (φ ∘ f) := by
  ext p q; dsimp [matG]; split_ifs <;> simp

private lemma matE_supported {n r : ℕ} {A B : Fin n → Fin n → Prop} {K : Type*} [Ring K]
    (f : FreeIdx A B r → K) : IsSupported A (matE f) := by
  intro i j hnot a b
  simp [matE, matG, slotAdj, hnot]

private lemma matF_supported {n r : ℕ} {A B : Fin n → Fin n → Prop} {K : Type*} [Zero K]
    (f : FreeIdx A B r → K) : IsSupported B (matF f) := by
  intro i j hnot a b
  simp [matF, matG, slotAdj, hnot]

private lemma matE_matF_surj {n r : ℕ} {A B : Fin n → Fin n → Prop} {K : Type*} [Ring K]
    {P Q : Matrix (Fin n × Fin r) (Fin n × Fin r) K}
    (hP : IsSupported A P) (hQ : IsSupported B Q) :
    ∃ f : FreeIdx A B r → K, matE f = P ∧ matF f = Q := by
  refine ⟨fun x => if x.1.1.1.1 = 0 then Q (x.1.1.1.2, x.1.1.2) x.1.2
    else -P (x.1.1.1.2, x.1.1.2) x.1.2, ?_, ?_⟩
  · ext ⟨i, a⟩ ⟨j, b⟩
    dsimp [matE, matG]
    by_cases h : A i j
    · have ha : slotAdj A B (1, i) j := by simp [slotAdj, h]
      simp [ha]
    · have ha : ¬ slotAdj A B (1, i) j := by simp [slotAdj, h]
      simp [ha, hP i j h a b]
  · ext ⟨i, a⟩ ⟨j, b⟩
    dsimp [matF, matG]
    by_cases h : B i j
    · have ha : slotAdj A B (0, i) j := by simp [slotAdj, h]
      simp [ha]
    · have ha : ¬ slotAdj A B (0, i) j := by simp [slotAdj, h]
      simp [ha, hQ i j h a b]

private lemma isSupported_mul {n r : ℕ} {K : Type*} [NonUnitalNonAssocSemiring K]
    {Γ₁ Γ₂ : Fin n → Fin n → Prop}
    {X Y : Matrix (Fin n × Fin r) (Fin n × Fin r) K}
    (hX : IsSupported Γ₁ X) (hY : IsSupported Γ₂ Y) :
    IsSupported (relProd Γ₁ Γ₂) (X * Y) := by
  intro i k hnot a c
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases h1 : Γ₁ i j
  · have h2 : ¬ Γ₂ j k := fun h2 => hnot ⟨j, h1, h2⟩
    rw [hY j k h2 b c, mul_zero]
  · rw [hX i j h1 a b, zero_mul]

private lemma isSupported_mono {n r : ℕ} {K : Type*} [Zero K]
    {Γ₁ Γ₂ : Fin n → Fin n → Prop} (hsub : ∀ i j, Γ₁ i j → Γ₂ i j)
    {X : Matrix (Fin n × Fin r) (Fin n × Fin r) K} (hX : IsSupported Γ₁ X) :
    IsSupported Γ₂ X :=
  fun i j hnot a b => hX i j (fun h => hnot (hsub i j h)) a b

private lemma isSupported_add {n r : ℕ} {K : Type*} [AddZeroClass K] {Γ : Fin n → Fin n → Prop}
    {X Y : Matrix (Fin n × Fin r) (Fin n × Fin r) K}
    (hX : IsSupported Γ X) (hY : IsSupported Γ Y) : IsSupported Γ (X + Y) :=
  fun i j hnot a b => by simp [hX i j hnot a b, hY i j hnot a b]

private lemma isSupported_sub {n r : ℕ} {K : Type*} [SubNegZeroMonoid K] {Γ : Fin n → Fin n → Prop}
    {X Y : Matrix (Fin n × Fin r) (Fin n × Fin r) K}
    (hX : IsSupported Γ X) (hY : IsSupported Γ Y) : IsSupported Γ (X - Y) :=
  fun i j hnot a b => by simp [hX i j hnot a b, hY i j hnot a b]

private lemma isSupported_smul {n r : ℕ} {K : Type*} [Semiring K] {Γ : Fin n → Fin n → Prop}
    (c : K) {X : Matrix (Fin n × Fin r) (Fin n × Fin r) K} (hX : IsSupported Γ X) :
    IsSupported Γ (c • X) :=
  fun i j hnot a b => by simp [hX i j hnot a b]

private lemma trace_eq_zero_of_isSupported_off {n r : ℕ} {K : Type*} [CommRing K]
    {Γ : Fin n → Fin n → Prop} (hoff : ∀ i, ¬ Γ i i)
    {X : Matrix (Fin n × Fin r) (Fin n × Fin r) K} (hX : IsSupported Γ X) :
    X.trace = 0 := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_eq_zero fun ⟨i, a⟩ _ => hX i i (hoff i) a a

private lemma isSupported_blockDiag_mul {n r : ℕ} {K : Type*} [CommRing K]
    {Γ : Fin n → Fin n → Prop} (D : Fin n → Matrix (Fin r) (Fin r) K)
    {X : Matrix (Fin n × Fin r) (Fin n × Fin r) K} (hX : IsSupported Γ X) :
    IsSupported Γ (blockDiag D * X) := by
  intro i j hnot a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
  by_cases hik : i = k
  · subst hik; rw [hX i j hnot c b, mul_zero]
  · simp [blockDiag, hik]

private lemma diagBlock_blockDiag_mul {n r : ℕ} {K : Type*} [CommRing K]
    (D : Fin n → Matrix (Fin r) (Fin r) K)
    (X : Matrix (Fin n × Fin r) (Fin n × Fin r) K) (i : Fin n) :
    diagBlock (blockDiag D * X) i = D i * diagBlock X i := by
  ext a b
  simp only [diagBlock, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp [blockDiag]
  · intro k _ hki; simp [blockDiag, hki.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pairRow_vecMul_matG {n r : ℕ} {A B : Fin n → Fin n → Prop} {K : Type*} [CommRing K]
    (f : FreeIdx A B r → K) (X Y : Matrix (Fin n × Fin r) (Fin n × Fin r) K) (α : Fin n × Fin r) :
    Matrix.vecMul (pairRow X Y α) (matG f) = (X * matF f - Y * matE f) α := by
  ext q
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.sub_apply, Matrix.mul_apply]
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, pairRow, ↓reduceIte, one_ne_zero, matF, matE, mul_neg,
    Finset.sum_neg_distrib, sub_neg_eq_add]

private lemma pairRow_supported_iff {n r : ℕ} {A B : Fin n → Fin n → Prop} {K : Type*} [Zero K]
    (X Y : Matrix (Fin n × Fin r) (Fin n × Fin r) K) :
    (∀ i a, SlotVecSupported (slotMem A B i) (pairRow X Y (i, a))) ↔
      IsSupported A X ∧ IsSupported B Y := by
  constructor
  · intro h
    constructor
    · intro i j hnot a b
      simpa [pairRow, slotMem, hnot] using h i a (0, j) (by simp [slotMem, hnot]) b
    · intro i j hnot a b
      simpa [pairRow, slotMem, hnot] using h i a (1, j) (by simp [slotMem, hnot]) b
  · rintro ⟨hX, hY⟩ i a ⟨t, j⟩ hnot b
    fin_cases t
    · simp only [slotMem, Fin.isValue] at hnot
      simp [pairRow, hX i j hnot a b]
    · simp only [slotMem, Fin.isValue] at hnot
      simp [pairRow, hY i j hnot a b]

private lemma pairRow_supportedO_iff {n r : ℕ} {A B : Fin n → Fin n → Prop} {K : Type*} [Zero K]
    (X Y : Matrix (Fin n × Fin r) (Fin n × Fin r) K) :
    (∀ i a, SlotVecSupported (slotMemO A B i) (pairRow X Y (i, a))) ↔
      IsSupported (relOff A) X ∧ IsSupported (relOff B) Y := by
  constructor
  · intro h
    constructor
    · intro i j hnot a b
      have hn : ¬ slotMemO A B i (0, j) := by
        rintro ⟨hA, hne⟩; exact hnot ⟨by simpa [slotMem] using hA, hne.symm⟩
      simpa [pairRow] using h i a (0, j) hn b
    · intro i j hnot a b
      have hn : ¬ slotMemO A B i (1, j) := by
        rintro ⟨hB, hne⟩; exact hnot ⟨by simpa [slotMem] using hB, hne.symm⟩
      simpa [pairRow] using h i a (1, j) hn b
  · rintro ⟨hX, hY⟩ i a ⟨t, j⟩ hnot b
    fin_cases t
    · have hn : ¬ relOff A i j := by
        rintro ⟨hA, hne⟩; exact hnot ⟨by simp [slotMem, hA], hne.symm⟩
      simp [pairRow, hX i j hn a b]
    · have hn : ¬ relOff B i j := by
        rintro ⟨hB, hne⟩; exact hnot ⟨by simp [slotMem, hB], hne.symm⟩
      simp [pairRow, hY i j hn a b]

private lemma vecMul_matG_supported {n r : ℕ} {A B : Fin n → Fin n → Prop} {K : Type*} [CommRing K]
    (f : FreeIdx A B r → K) {S : Finset (Slot n)} {ℓ : Slot n × Fin r → K}
    (hℓ : SlotVecSupported (· ∈ S) ℓ) :
    VecSupported (· ∈ slotNbrs A B S) (Matrix.vecMul ℓ (matG f)) := by
  intro y hnot b
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type (f := fun p : Slot n × Fin r => ℓ p * matG f p (y, b))]
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => ?_
  by_cases hs : s ∈ S
  · have ha : ¬ slotAdj A B s y := fun ha => hnot (mem_slotNbrs.mpr ⟨s, hs, ha⟩)
    simp [matG, ha]
  · rw [hℓ s hs a, zero_mul]

/-- Extract a nonzero `q × q` minor from any matrix of rank `≥ q` over a field `K`. -/
private lemma exists_det_submatrix_ne_zero_of_rank_ge {K α β : Type*} [Field K]
    [Fintype α] [Fintype β] {M : Matrix α β K} {q : ℕ} (hq : q ≤ M.rank) :
    ∃ (row : Fin q → α) (col : Fin q → β), (M.submatrix row col).det ≠ 0 := by
  have hrow_rank : q ≤ Module.finrank K (Submodule.span K (Set.range M.row)) := by
    rwa [← Matrix.rank_eq_finrank_span_row]
  obtain ⟨sr, hsr_sub, hsr_span, hsr_ind⟩ := exists_linearIndependent K (Set.range M.row)
  have hsr_fin : sr.Finite := (Set.finite_range _).subset hsr_sub
  have hcard_sr : q ≤ hsr_fin.toFinset.card := by
    have : Fintype sr := hsr_fin.fintype
    have heq : Module.finrank K (Submodule.span K (Set.range M.row)) = hsr_fin.toFinset.card := by
      rw [← hsr_span]
      have h1 : Module.finrank K (Submodule.span K sr) = Fintype.card sr := by
        conv_lhs => rw [← Subtype.range_coe (s := sr)]
        exact finrank_span_eq_card hsr_ind
      rw [h1, ← Fintype.card_coe hsr_fin.toFinset]
      exact Fintype.card_of_bijective (f := fun x : sr => (⟨x.1, hsr_fin.mem_toFinset.mpr x.2⟩ : hsr_fin.toFinset))
        ⟨fun _ _ h => Subtype.ext (congrArg (fun z : hsr_fin.toFinset => z.1) h),
          fun b => ⟨⟨b.1, hsr_fin.mem_toFinset.mp b.2⟩, rfl⟩⟩
    omega
  obtain ⟨subR, hsubR_sub, hsubR_card⟩ := Finset.exists_subset_card_eq hcard_sr
  let rowEquiv : Fin q ≃ subR := (Fintype.equivFinOfCardEq (by simp [hsubR_card])).symm
  let row : Fin q → α := fun i =>
    Classical.choose (hsr_sub (hsr_fin.mem_toFinset.mp (hsubR_sub (rowEquiv i).2)))
  have hrow_eq : ∀ i : Fin q, M.row (row i) = (rowEquiv i).1 := fun i =>
    Classical.choose_spec (hsr_sub (hsr_fin.mem_toFinset.mp (hsubR_sub (rowEquiv i).2)))
  have hrow_ind : LinearIndependent K (fun i : Fin q => M.row (row i)) := by
    let φ : Fin q → sr := fun i => ⟨(rowEquiv i).1, hsr_fin.mem_toFinset.mp (hsubR_sub (rowEquiv i).2)⟩
    have hφ_inj : Function.Injective φ := fun _ _ h =>
      rowEquiv.injective (Subtype.ext (congrArg (fun z : sr => z.1) h))
    have hfn : (fun i : Fin q => M.row (row i)) = ((↑) : sr → β → K) ∘ φ := funext hrow_eq
    rw [hfn]
    exact hsr_ind.comp φ hφ_inj
  let M' : Matrix (Fin q) β K := M.submatrix row id
  have hM'_rank : M'.rank = q := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hfn : M'.row = (fun i : Fin q => M.row (row i)) := rfl
    rw [hfn, finrank_span_eq_card hrow_ind, Fintype.card_fin]
  have hcol_rank : q ≤ Module.finrank K (Submodule.span K (Set.range M'.col)) := by
    rw [← Matrix.rank_eq_finrank_span_cols, hM'_rank]
  obtain ⟨sc, hsc_sub, hsc_span, hsc_ind⟩ := exists_linearIndependent K (Set.range M'.col)
  have hsc_fin : sc.Finite := (Set.finite_range _).subset hsc_sub
  have hcard_sc : q ≤ hsc_fin.toFinset.card := by
    have : Fintype sc := hsc_fin.fintype
    have heq : Module.finrank K (Submodule.span K (Set.range M'.col)) = hsc_fin.toFinset.card := by
      rw [← hsc_span]
      have h1 : Module.finrank K (Submodule.span K sc) = Fintype.card sc := by
        conv_lhs => rw [← Subtype.range_coe (s := sc)]
        exact finrank_span_eq_card hsc_ind
      rw [h1, ← Fintype.card_coe hsc_fin.toFinset]
      exact Fintype.card_of_bijective (f := fun x : sc => (⟨x.1, hsc_fin.mem_toFinset.mpr x.2⟩ : hsc_fin.toFinset))
        ⟨fun _ _ h => Subtype.ext (congrArg (fun z : hsc_fin.toFinset => z.1) h),
          fun b => ⟨⟨b.1, hsc_fin.mem_toFinset.mp b.2⟩, rfl⟩⟩
    omega
  obtain ⟨subC, hsubC_sub, hsubC_card⟩ := Finset.exists_subset_card_eq hcard_sc
  let colEquiv : Fin q ≃ subC := (Fintype.equivFinOfCardEq (by simp [hsubC_card])).symm
  let col : Fin q → β := fun j =>
    Classical.choose (hsc_sub (hsc_fin.mem_toFinset.mp (hsubC_sub (colEquiv j).2)))
  have hcol_eq : ∀ j : Fin q, M'.col (col j) = (colEquiv j).1 := fun j =>
    Classical.choose_spec (hsc_sub (hsc_fin.mem_toFinset.mp (hsubC_sub (colEquiv j).2)))
  have hcol_ind : LinearIndependent K (fun j : Fin q => (M.submatrix row col).transpose j) := by
    let ψ : Fin q → sc := fun j => ⟨(colEquiv j).1, hsc_fin.mem_toFinset.mp (hsubC_sub (colEquiv j).2)⟩
    have hψ_inj : Function.Injective ψ := fun _ _ h =>
      colEquiv.injective (Subtype.ext (congrArg (fun z : sc => z.1) h))
    have hfn : (fun j : Fin q => (M.submatrix row col).transpose j) =
        ((↑) : sc → Fin q → K) ∘ ψ := funext hcol_eq
    rw [hfn]
    exact hsc_ind.comp ψ hψ_inj
  refine ⟨row, col, ?_⟩
  have hunit : IsUnit (M.submatrix row col).transpose := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hlin : LinearIndependent K (fun j : Fin q => (M.submatrix row col).transpose j) := hcol_ind
    have hinj : Function.Injective (M.submatrix row col).transpose.vecMulLinear := by
      intro x y hxy
      have h0 : (M.submatrix row col).transpose.vecMulLinear (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      have hsum : ∑ j : Fin q, (x - y) j • (M.submatrix row col).transpose j = 0 := by
        funext i
        have hi := congrFun h0 i
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
          Matrix.transpose_apply, Matrix.submatrix_apply, Pi.sub_apply, Pi.zero_apply] at hi
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.transpose_apply, Matrix.submatrix_apply, Pi.sub_apply] using hi
      have hzero := (Fintype.linearIndependent_iff.mp hlin) (x - y) hsum
      funext j; exact sub_eq_zero.mp (hzero j)
    have hbij : Function.Bijective (M.submatrix row col).transpose.vecMulLinear :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hsurj := hbij.2
    have hleft : ∀ i : Fin q, ∃ v : Fin q → K,
        Matrix.vecMul v (M.submatrix row col).transpose = Pi.single i 1 := fun i =>
      hsurj (Pi.single i 1)
    choose v hv using hleft
    let B : Matrix (Fin q) (Fin q) K := Matrix.of v
    have hmul : B * (M.submatrix row col).transpose = 1 := by
      ext i j; simpa [B, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.one_apply,
        Pi.single_apply, eq_comm] using congrFun (hv i) j
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv'.mpr ⟨B.det, hdet⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose] at hunit
  exact hunit.ne_zero

private lemma rank_ge_of_det_submatrix_ne_zero {K α β : Type*} [Field K]
    [Fintype α] [Fintype β] {M : Matrix α β K} {q : ℕ}
    {row : Fin q → α} {col : Fin q → β} (hdet : (M.submatrix row col).det ≠ 0) :
    q ≤ M.rank := by
  have hcol_ind_sub : LinearIndependent K (fun j : Fin q => (M.submatrix row col).transpose j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hvm : Matrix.vecMul g (M.submatrix row col).transpose = 0 := by
      funext i; simpa [Matrix.vecMul, dotProduct] using congrFun hg i
    have hunit : IsUnit (M.submatrix row col).transpose := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact hdet.isUnit
    have h1 := congrArg (fun v => Matrix.vecMul v ((M.submatrix row col).transpose)⁻¹) hvm
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (by
      rw [Matrix.det_transpose]; exact hdet.isUnit), Matrix.vecMul_one, Matrix.zero_vecMul] at h1
    intro j; exact congrFun h1 j
  have hcol_ind : LinearIndependent K (fun j : Fin q => M.transpose (col j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ j : Fin q, g j • (M.submatrix row col).transpose j = 0 := by
      funext i
      simpa [Finset.sum_apply, Pi.smul_apply] using congrFun hg (row i)
    exact (Fintype.linearIndependent_iff.mp hcol_ind_sub) g hg'
  rw [Matrix.rank_eq_finrank_span_cols]
  have hle : Submodule.span K (Set.range (fun j : Fin q => M.transpose (col j))) ≤
      Submodule.span K (Set.range M.transpose) :=
    Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨col j, rfl⟩)
  have hfr : Module.finrank K (Submodule.span K (Set.range (fun j : Fin q => M.transpose (col j)))) = q := by
    rw [finrank_span_eq_card hcol_ind, Fintype.card_fin]
  exact hfr ▸ Submodule.finrank_mono hle

private lemma isUnit_of_vecMul_inj {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι K} (hinj : ∀ c : ι → K, Matrix.vecMul c P = 0 → c = 0) :
    IsUnit P := by
  have hlinj : Function.Injective P.vecMulLinear := by
    intro x y hxy
    have h0 : Matrix.vecMul (x - y) P = 0 := by
      change P.vecMulLinear (x - y) = 0
      rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hinj (x - y) h0)
  have hsurj := LinearMap.injective_iff_surjective.mp hlinj
  choose v hv using fun i : ι => hsurj (Pi.single i 1)
  let B : Matrix ι ι K := Matrix.of v
  have hmul : B * P = 1 := by
    ext i j
    simpa [B, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.one_apply,
      Pi.single_apply, eq_comm] using congrFun (hv i) j
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_exists_inv'.mpr ⟨B.det, hdet⟩)

private lemma exists_eval_ne_zero_complex {σ : Type*} {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    ∃ f : σ → ℂ, MvPolynomial.eval f p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun f => by rw [h f, map_zero])

/-- Genericity predicate over `ℂ`: holds whenever some nonzero complex multivariate polynomial
in the free entries does not vanish. -/
private def IsGeneric {n : ℕ} (A B : Fin n → Fin n → Prop) (r : ℕ)
    (P : (FreeIdx A B r → ℂ) → Prop) : Prop :=
  ∃ p : MvPolynomial (FreeIdx A B r) ℂ, p ≠ 0 ∧ ∀ f, MvPolynomial.eval f p ≠ 0 → P f

private lemma IsGeneric.and {n r : ℕ} {A B : Fin n → Fin n → Prop}
    {P Q : (FreeIdx A B r → ℂ) → Prop}
    (hP : IsGeneric A B r P) (hQ : IsGeneric A B r Q) :
    IsGeneric A B r (fun f => P f ∧ Q f) := by
  rcases hP with ⟨p, hp, hPp⟩
  rcases hQ with ⟨q, hq, hQq⟩
  refine ⟨p * q, mul_ne_zero hp hq, fun f hf => ?_⟩
  rw [map_mul] at hf
  exact ⟨hPp f (left_ne_zero_of_mul hf), hQq f (right_ne_zero_of_mul hf)⟩

private lemma IsGeneric.exists {n r : ℕ} {A B : Fin n → Fin n → Prop}
    {P : (FreeIdx A B r → ℂ) → Prop} (hP : IsGeneric A B r P) :
    ∃ f : FreeIdx A B r → ℂ, P f := by
  rcases hP with ⟨p, hp, hPp⟩
  obtain ⟨f, hf⟩ := exists_eval_ne_zero_complex hp
  exact ⟨f, hPp f hf⟩

private lemma IsGeneric.of_true {n r : ℕ} {A B : Fin n → Fin n → Prop}
    {P : (FreeIdx A B r → ℂ) → Prop} (h : ∀ f, P f) :
    IsGeneric A B r P :=
  ⟨1, one_ne_zero, fun f _ => h f⟩

private lemma IsGeneric.forall_fintype {n r : ℕ} {A B : Fin n → Fin n → Prop}
    {ι : Type*} [Fintype ι] {P : ι → (FreeIdx A B r → ℂ) → Prop}
    (h : ∀ i : ι, IsGeneric A B r (P i)) :
    IsGeneric A B r (fun f => ∀ i : ι, P i f) := by
  choose p hp hPp using h
  refine ⟨∏ i : ι, p i, Finset.prod_ne_zero_iff.mpr (fun i _ => hp i), fun f hf i => ?_⟩
  rw [map_prod] at hf
  exact hPp i f (Finset.prod_ne_zero_iff.mp hf i (Finset.mem_univ i))

/-- Ambient subspace `𝒳 = {(X, Y) | X supported on A°, Y supported on B°}`. -/
private def spaceX {n : ℕ} (M : MinCounter n) (r : ℕ) :
    Submodule ℂ (Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ ×
      Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ) where
  carrier := {p | IsSupported (relOff M.A) p.1 ∧ IsSupported (relOff M.B) p.2}
  add_mem' ha hb := ⟨isSupported_add ha.1 hb.1, isSupported_add ha.2 hb.2⟩
  zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  smul_mem' c _ ha := ⟨isSupported_smul c ha.1, isSupported_smul c ha.2⟩

/-- Ambient subspace `𝒵 = {Z | Z supported on C°}`. -/
private def spaceZ {n : ℕ} (M : MinCounter n) (r : ℕ) :
    Submodule ℂ (Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ) where
  carrier := {Z | IsSupported (relOff (relC M.A M.B)) Z}
  add_mem' ha hb := isSupported_add ha hb
  zero_mem' := fun _ _ _ _ _ => rfl
  smul_mem' c _ ha := isSupported_smul c ha

/-- The linear map `Φ(X, Y) = X F - Y E : 𝒳 → 𝒵`. -/
private noncomputable def mapPhi {n : ℕ} (M : MinCounter n) (r : ℕ)
    (f : FreeIdx M.A M.B r → ℂ) : spaceX M r →ₗ[ℂ] spaceZ M r where
  toFun p := ⟨p.1.1 * matF f - p.1.2 * matE f,
    isSupported_sub
      (isSupported_mono (fun _ _ h => relOff_C_of_offA_B M.compat h)
        (isSupported_mul p.2.1 (matF_supported f)))
      (isSupported_mono (fun _ _ h => relOff_C_of_offB_A M.compat h)
        (isSupported_mul p.2.2 (matE_supported f)))⟩
  map_add' p q := by
    apply Subtype.ext
    change (p.1.1 + q.1.1) * matF f - (p.1.2 + q.1.2) * matE f =
      (p.1.1 * matF f - p.1.2 * matE f) + (q.1.1 * matF f - q.1.2 * matE f)
    rw [add_mul, add_mul]; abel
  map_smul' c p := by
    apply Subtype.ext
    change (c • p.1.1) * matF f - (c • p.1.2) * matE f =
      c • (p.1.1 * matF f - p.1.2 * matE f)
    rw [smul_mul_assoc, smul_mul_assoc, smul_sub]

/-- Row-kernel subspace `L_i = {ℓ ∈ ℂ^{Slot × [r]} | supp(ℓ) ⊆ S_i ∧ ℓ G = 0}`. -/
private noncomputable def spaceL {n : ℕ} (M : MinCounter n) (r : ℕ)
    (f : FreeIdx M.A M.B r → ℂ) (i : Fin n) : Submodule ℂ (Slot n × Fin r → ℂ) where
  carrier := {ℓ | SlotVecSupported (slotMem M.A M.B i) ℓ ∧ Matrix.vecMul ℓ (matG f) = 0}
  add_mem' ha hb := ⟨fun s hs a => by simp [ha.1 s hs a, hb.1 s hs a],
    by rw [Matrix.add_vecMul, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, Matrix.zero_vecMul _⟩
  smul_mem' c _ ha := ⟨fun s hs a => by simp [ha.1 s hs a],
    by rw [Matrix.smul_vecMul, ha.2, smul_zero]⟩

private def vecSuppSub {n r : ℕ} (T : Finset (Fin n)) : Submodule ℂ (Fin n × Fin r → ℂ) where
  carrier := {v | VecSupported (· ∈ T) v}
  add_mem' ha hb j hnot b := by simp [ha j hnot b, hb j hnot b]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ ha j hnot b := by simp [ha j hnot b]

private def slotVecSuppSub {n r : ℕ} (S : Finset (Slot n)) : Submodule ℂ (Slot n × Fin r → ℂ) where
  carrier := {ℓ | SlotVecSupported (· ∈ S) ℓ}
  add_mem' ha hb s hnot a := by simp [ha s hnot a, hb s hnot a]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ ha s hnot a := by simp [ha s hnot a]

private lemma finrank_vecSupported {n r : ℕ} (T : Finset (Fin n)) :
    Module.finrank ℂ (vecSuppSub (r := r) T) = r * T.card := by
  let e : vecSuppSub (r := r) T ≃ₗ[ℂ] (T × Fin r → ℂ) :=
    { toFun := fun v p => v.1 (p.1.1, p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun q => if hq : q.1 ∈ T then g (⟨q.1, hq⟩, q.2) else 0,
        fun j hnot b => by simp [hnot]⟩
      left_inv := fun v => by
        apply Subtype.ext; funext ⟨j, b⟩
        by_cases hj : j ∈ T
        · simp [hj]
        · simp [hj, v.2 j hj b]
      right_inv := fun g => by funext ⟨⟨j, hj⟩, b⟩; simp [hj] }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
    Module.finrank_self, mul_one, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, mul_comm]

private lemma finrank_slotVecSupported {n r : ℕ} (S : Finset (Slot n)) :
    Module.finrank ℂ (slotVecSuppSub (r := r) S) = r * S.card := by
  let e : slotVecSuppSub (r := r) S ≃ₗ[ℂ] (S × Fin r → ℂ) :=
    { toFun := fun ℓ p => ℓ.1 (p.1.1, p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun q => if hq : q.1 ∈ S then g (⟨q.1, hq⟩, q.2) else 0,
        fun s hnot a => by simp [hnot]⟩
      left_inv := fun ℓ => by
        apply Subtype.ext; funext ⟨s, a⟩
        by_cases hs : s ∈ S
        · simp [hs]
        · simp [hs, ℓ.2 s hs a]
      right_inv := fun g => by funext ⟨⟨s, hs⟩, a⟩; simp [hs] }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
    Module.finrank_self, mul_one, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, mul_comm]

/-- Lemma 4.1: generic properties of `(E, F)` over `ℂ`. -/
private lemma MinCounter.generic_lemma_4_1 {n : ℕ} (M : MinCounter n) (r : ℕ) :
    IsGeneric M.A M.B r (fun f =>
      IsUnit (matE f) ∧
      (∀ i : Fin n, IsUnit (diagBlock (matE f) i)) ∧
      (∀ i : Fin n, ∀ v : Fin n × Fin r → ℂ,
        VecSupported (· ∈ relSet (relOff (relC M.A M.B)) i) v →
        ∃ ℓ : Slot n × Fin r → ℂ,
          SlotVecSupported (· ∈ slotsOfO M.A M.B i) ℓ ∧ Matrix.vecMul ℓ (matG f) = v) ∧
      Function.Surjective (mapPhi M r f) ∧
      (Module.finrank ℂ (LinearMap.ker (mapPhi M r f)) + Module.finrank ℂ (spaceZ M r) =
        Module.finrank ℂ (spaceX M r)) ∧
      (∀ i : Fin n, Module.finrank ℂ (spaceL M r f i) = r * (1 + M.eps i))) := by
  -- Witness `f₀` with `matE f₀ = 1`
  obtain ⟨fId, hfIdE, _⟩ := matE_matF_surj (r := r) (A := M.A) (B := M.B) (K := ℂ)
    (P := 1) (Q := 0)
    (fun i j hnot a b => by
      have hij : i ≠ j := fun h => hnot (h ▸ M.compat.1 i)
      simp [hij])
    (fun _ _ _ _ _ => rfl)
  have hgE : IsGeneric M.A M.B r (fun f => IsUnit (matE f)) := by
    let p : MvPolynomial (FreeIdx M.A M.B r) ℂ := (matE MvPolynomial.X).det
    have hev : ∀ f, MvPolynomial.eval f p = (matE f).det := fun f => by
      dsimp only [p]
      rw [RingHom.map_det]
      congr 1; ext ⟨i, a⟩ ⟨j, b⟩
      simp [RingHom.mapMatrix_apply, matE, matG]
      split_ifs <;> simp
    have hne : p ≠ 0 := fun h0 => by
      have := hev fId; rw [h0, map_zero, hfIdE, Matrix.det_one] at this; exact one_ne_zero this.symm
    exact ⟨p, hne, fun f hf => (Matrix.isUnit_iff_isUnit_det _).mpr ((hev f ▸ hf).isUnit)⟩
  have hgEii : ∀ i : Fin n, IsGeneric M.A M.B r (fun f => IsUnit (diagBlock (matE f) i)) := by
    intro i
    let p : MvPolynomial (FreeIdx M.A M.B r) ℂ := (diagBlock (matE MvPolynomial.X) i).det
    have hev : ∀ f, MvPolynomial.eval f p = (diagBlock (matE f) i).det := fun f => by
      dsimp only [p]
      rw [RingHom.map_det]
      congr 1; ext a b
      simp [RingHom.mapMatrix_apply, diagBlock, matE, matG]
      split_ifs <;> simp
    have hne : p ≠ 0 := fun h0 => by
      have := hev fId
      rw [h0, map_zero, hfIdE] at this
      have h1 : diagBlock (1 : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ) i = 1 := by
        ext a b; simp [diagBlock, Matrix.one_apply]
      rw [h1, Matrix.det_one] at this
      exact one_ne_zero this.symm
    exact ⟨p, hne, fun f hf => (Matrix.isUnit_iff_isUnit_det _).mpr ((hev f ▸ hf).isUnit)⟩
  -- For each `i`, matching determinant `det G_i ≠ 0`
  have hgMatch : ∀ i : Fin n, IsGeneric M.A M.B r (fun f =>
      ∀ v : Fin n × Fin r → ℂ,
        VecSupported (· ∈ relSet (relOff (relC M.A M.B)) i) v →
        ∃ ℓ : Slot n × Fin r → ℂ,
          SlotVecSupported (· ∈ slotsOfO M.A M.B i) ℓ ∧ Matrix.vecMul ℓ (matG f) = v) := by
    intro i
    obtain ⟨μ, hμ_mem, hμ_inj⟩ := M.exists_slot_matching i
    let Co := relSet (relOff (relC M.A M.B)) i
    let idx := Co × Fin r
    let subG : ∀ {K : Type} [Zero K], (FreeIdx M.A M.B r → K) → Matrix idx idx K :=
      fun f p q => matG f (μ p.1.1, p.2) (q.1.1, q.2)
    let p : MvPolynomial (FreeIdx M.A M.B r) ℂ :=
      (subG (K := MvPolynomial (FreeIdx M.A M.B r) ℂ) MvPolynomial.X).det
    have hev : ∀ f, MvPolynomial.eval f p = (subG f).det := fun f => by
      dsimp only [p]
      rw [RingHom.map_det]
      congr 1; ext ⟨y1, a⟩ ⟨y2, b⟩
      change (MvPolynomial.eval f)
        (matG (MvPolynomial.X : FreeIdx M.A M.B r → MvPolynomial (FreeIdx M.A M.B r) ℂ)
          (μ y1.1, a) (y2.1, b)) = matG f (μ y1.1, a) (y2.1, b)
      dsimp only [matG]
      split_ifs <;> simp
    let f₀ : FreeIdx M.A M.B r → ℂ := fun x =>
      if x.1.2.1 ∈ Co ∧ x.1.1.1 = μ x.1.2.1 ∧ x.1.1.2 = x.1.2.2 then 1 else 0
    have hsubG0 : subG f₀ = 1 := by
      ext ⟨⟨y₁, hy₁⟩, a⟩ ⟨⟨y₂, hy₂⟩, b⟩
      have hadj : slotAdj M.A M.B (μ y₁) y₁ := (hμ_mem y₁ hy₁).2
      have h1 : ((⟨y₁, hy₁⟩, a) : idx) = (⟨y₂, hy₂⟩, b) ↔ y₁ = y₂ ∧ a = b := by
        simp [Subtype.ext_iff]
      by_cases heq : y₁ = y₂
      · subst heq
        simp only [subG, matG, hadj, ↓reduceDIte, f₀, hy₁, true_and, Matrix.one_apply, h1]
      · simp only [subG, matG, f₀, Matrix.one_apply, h1, heq, false_and, ↓reduceIte]
        split_ifs with hA hcond
        · exact (heq (hμ_inj hy₂ hy₁ hcond.2.1.symm).symm).elim
        · rfl
        · rfl
    have hne : p ≠ 0 := fun h0 => by
      have := hev f₀; rw [h0, map_zero, hsubG0, Matrix.det_one] at this; exact one_ne_zero this.symm
    refine ⟨p, hne, fun f hf v hv => ?_⟩
    have hdet : IsUnit (subG f).det := (hev f ▸ hf).isUnit
    let vC : idx → ℂ := fun q => v (q.1.1, q.2)
    let u : idx → ℂ := Matrix.vecMul vC (subG f)⁻¹
    let ℓ : Slot n × Fin r → ℂ := fun x =>
      if h : ∃ y : Co, μ y.1 = x.1 then u (Classical.choose h, x.2) else 0
    refine ⟨ℓ, ?_, ?_⟩
    · intro s hs a
      dsimp only [ℓ]
      split_ifs with h
      · rcases Classical.choose_spec h with hEq
        exact (hs (hEq ▸ (hμ_mem (Classical.choose h).1 (Classical.choose h).2).1)).elim
      · rfl
    · have hsupp_ℓ : SlotVecSupported (· ∈ slotsOfO M.A M.B i) ℓ := by
        intro s hs a
        dsimp only [ℓ]
        split_ifs with h
        · exact (hs (Classical.choose_spec h ▸ (hμ_mem _ (Classical.choose h).2).1)).elim
        · rfl
      have hsupp_out : VecSupported (· ∈ Co) (Matrix.vecMul ℓ (matG f)) := by
        have h := vecMul_matG_supported f hsupp_ℓ
        rwa [slotNbrs_slotsOfO M.compat i] at h
      funext ⟨y, b⟩
      by_cases hy : y ∈ Co
      · have hval : Matrix.vecMul ℓ (matG f) (y, b) = Matrix.vecMul u (subG f) (⟨y, hy⟩, b) := by
          simp only [Matrix.vecMul, dotProduct]
          have hL : ∑ x : Slot n × Fin r, ℓ x * matG f x (y, b) =
              ∑ x ∈ Finset.univ.filter (fun x : Slot n × Fin r => ∃ z : Co, μ z.1 = x.1),
                ℓ x * matG f x (y, b) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            change (if h : ∃ z : Co, μ z.1 = x.1 then u (Classical.choose h, x.2) else 0) *
              matG f x (y, b) = 0
            rw [dite_eq_right hx, zero_mul]
          rw [hL]
          refine Finset.sum_bij (fun x hx =>
            (Classical.choose (Finset.mem_filter.mp hx).2, x.2)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ hx₁ x₂ hx₂ heq
            have h1 := Classical.choose_spec (Finset.mem_filter.mp hx₁).2
            have h2 := Classical.choose_spec (Finset.mem_filter.mp hx₂).2
            have ⟨hfst, hsnd⟩ := Prod.mk.inj heq
            exact Prod.ext (h1.symm.trans (by rw [hfst]; exact h2)) hsnd
          · intro ⟨z, a⟩ _
            have hx : (μ z.1, a) ∈ Finset.univ.filter
                (fun x : Slot n × Fin r => ∃ w : Co, μ w.1 = x.1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, rfl⟩
            refine ⟨(μ z.1, a), hx, Prod.ext ?_ rfl⟩
            exact Subtype.ext (hμ_inj (Classical.choose (Finset.mem_filter.mp hx).2).2 z.2
              (Classical.choose_spec (Finset.mem_filter.mp hx).2))
          · intro x hx
            have h1 := (Finset.mem_filter.mp hx).2
            simp only [ℓ, h1, ↓reduceDIte, subG, Classical.choose_spec h1]
        rw [hval]
        have huG : Matrix.vecMul u (subG f) = vC := by
          dsimp only [u]; rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
        exact congrFun huG (⟨y, hy⟩, b)
      · rw [hsupp_out y hy b, hv y hy b]
  have hall := (hgE.and (IsGeneric.forall_fintype hgEii)).and (IsGeneric.forall_fintype hgMatch)
  rcases hall with ⟨p, hp, hPp⟩
  refine ⟨p, hp, fun f hf => ?_⟩
  obtain ⟨⟨hEu, hEii⟩, hM⟩ := hPp f hf
  have hsurj : Function.Surjective (mapPhi M r f) := by
    intro ⟨Z, hZ⟩
    have hex : ∀ α : Fin n × Fin r, ∃ ℓ : Slot n × Fin r → ℂ,
        SlotVecSupported (· ∈ slotsOfO M.A M.B α.1) ℓ ∧ Matrix.vecMul ℓ (matG f) = Z α := fun α =>
      hM α.1 (Z α) (fun j hnot b => hZ α.1 j (fun h => hnot (mem_relSet.mpr h)) α.2 b)
    choose ℓ hℓ_supp hℓ_eq using hex
    let X : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ := fun α q => ℓ α ((0, q.1), q.2)
    let Y : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ := fun α q => ℓ α ((1, q.1), q.2)
    have hpr : ∀ α, pairRow X Y α = ℓ α := fun α => by
      funext ⟨⟨t, j⟩, b⟩; fin_cases t <;> simp [pairRow, X, Y]
    have hXY : (X, Y) ∈ spaceX M r := (pairRow_supportedO_iff X Y).mp fun i a => by
      rw [hpr (i, a)]
      intro s hs b
      exact hℓ_supp (i, a) s (fun hm => hs (mem_slotsOfO.mp hm)) b
    refine ⟨⟨(X, Y), hXY⟩, Subtype.ext ?_⟩
    funext α
    have := pairRow_vecMul_matG f X Y α
    rw [hpr α, hℓ_eq α] at this
    exact this.symm
  have hrn : Module.finrank ℂ (LinearMap.ker (mapPhi M r f)) + Module.finrank ℂ (spaceZ M r) =
      Module.finrank ℂ (spaceX M r) := by
    have h := LinearMap.finrank_range_add_finrank_ker (mapPhi M r f)
    have hrg : LinearMap.range (mapPhi M r f) = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrg, finrank_top, add_comm] at h
    exact h
  have hdimL : ∀ i : Fin n, Module.finrank ℂ (spaceL M r f i) = r * (1 + M.eps i) := by
    intro i
    let ψ : slotVecSuppSub (r := r) (slotsOf M.A M.B i) →ₗ[ℂ]
        vecSuppSub (r := r) (relSet (relC M.A M.B) i) :=
      { toFun := fun ℓ => ⟨Matrix.vecMul ℓ.1 (matG f), by
          have h := vecMul_matG_supported f ℓ.2
          rwa [slotNbrs_slotsOf i] at h⟩
        map_add' := fun a b => Subtype.ext (by
          change Matrix.vecMul (a.1 + b.1) (matG f) =
            Matrix.vecMul a.1 (matG f) + Matrix.vecMul b.1 (matG f)
          rw [Matrix.add_vecMul])
        map_smul' := fun c a => Subtype.ext (by
          change Matrix.vecMul (c • a.1) (matG f) = c • Matrix.vecMul a.1 (matG f)
          rw [Matrix.smul_vecMul]) }
    have hψ_surj : Function.Surjective ψ := by
      intro ⟨x, hx⟩
      let x₀ : Fin r → ℂ := fun b => x (i, b)
      let u₀ : Fin r → ℂ := Matrix.vecMul x₀ (-(diagBlock (matE f) i)⁻¹)
      let ℓ' : Slot n × Fin r → ℂ := fun p => if p.1 = (1, i) then u₀ p.2 else 0
      have hℓ'_supp : SlotVecSupported (· ∈ slotsOf M.A M.B i) ℓ' := by
        intro s hs a
        dsimp only [ℓ']
        split_ifs with hEq
        · exact (hs (hEq ▸ mem_slotsOf.mpr (slotMem_refl M.compat 1 i))).elim
        · rfl
      have hℓ'_diag : ∀ b : Fin r, Matrix.vecMul ℓ' (matG f) (i, b) = x (i, b) := by
        intro b
        rw [Matrix.vecMul, dotProduct,
          Fintype.sum_prod_type (f := fun p : Slot n × Fin r => ℓ' p * matG f p (i, b))]
        rw [Finset.sum_eq_single (1, i)]
        · have hmat : ∀ a : Fin r, matG f ((1, i), a) (i, b) = -diagBlock (matE f) i a b := by
            intro a; simp [diagBlock, matE]
          have hsum : ∑ a : Fin r, ℓ' ((1, i), a) * matG f ((1, i), a) (i, b) =
              Matrix.vecMul u₀ (-diagBlock (matE f) i) b := by
            simp [Matrix.vecMul, dotProduct, ℓ', hmat]
          rw [hsum]
          have hdet_i : IsUnit (diagBlock (matE f) i).det :=
            (Matrix.isUnit_iff_isUnit_det _).mp (hEii i)
          have hinv : Matrix.vecMul u₀ (-diagBlock (matE f) i) = x₀ := by
            dsimp only [u₀]
            rw [Matrix.vecMul_vecMul, neg_mul_neg, Matrix.nonsing_inv_mul _ hdet_i, Matrix.vecMul_one]
          exact congrFun hinv b
        · intro s _ hs; simp [ℓ', hs]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hrem_supp : VecSupported (· ∈ relSet (relOff (relC M.A M.B)) i)
          (x - Matrix.vecMul ℓ' (matG f)) := by
        intro j hnot b
        by_cases hji : j = i
        · subst hji; simp [hℓ'_diag b]
        · have hnotC : j ∉ relSet (relC M.A M.B) i := fun hC =>
            hnot (mem_relSet.mpr ⟨mem_relSet.mp hC, Ne.symm hji⟩)
          have h1 := hx j hnotC b
          have h2 : Matrix.vecMul ℓ' (matG f) (j, b) = 0 := by
            have := vecMul_matG_supported f hℓ'_supp j (by rwa [slotNbrs_slotsOf i]) b
            exact this
          simp [h1, h2]
      obtain ⟨ℓ'', hℓ''_suppO, hℓ''_eq⟩ := hM i (x - Matrix.vecMul ℓ' (matG f)) hrem_supp
      have hℓ''_supp : SlotVecSupported (· ∈ slotsOf M.A M.B i) ℓ'' := fun s hs a =>
        hℓ''_suppO s (fun hO => hs (mem_slotsOf.mpr (mem_slotsOfO.mp hO).1)) a
      refine ⟨⟨ℓ' + ℓ'', fun s hs a => by simp [hℓ'_supp s hs a, hℓ''_supp s hs a]⟩, Subtype.ext ?_⟩
      change Matrix.vecMul (ℓ' + ℓ'') (matG f) = x
      rw [Matrix.add_vecMul, hℓ''_eq, add_sub_cancel]
    have hker_eq : Module.finrank ℂ (LinearMap.ker ψ) = Module.finrank ℂ (spaceL M r f i) := by
      let e : LinearMap.ker ψ ≃ₗ[ℂ] spaceL M r f i :=
        { toFun := fun ℓ => ⟨ℓ.1.1, fun s hs a => ℓ.1.2 s (by simpa [mem_slotsOf] using hs) a,
            congrArg Subtype.val ℓ.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun ℓ => ⟨⟨ℓ.1, fun s hs a => ℓ.2.1 s (by simpa [mem_slotsOf] using hs) a⟩,
            Subtype.ext ℓ.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    have hrn_ψ := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, hker_eq,
      finrank_vecSupported, finrank_slotVecSupported] at hrn_ψ
    have hcs := card_slotsOf M.A M.B i
    have heps := M.card_slots_eq i
    have hmul : r * (slotsOf M.A M.B i).card =
        r * (relSet (relC M.A M.B) i).card + r * (1 + M.eps i) := by
      rw [← mul_add, hcs, heps]; ring
    omega
  exact ⟨hEu, hEii, hM, hsurj, hrn, hdimL⟩

/-! ### Dependence spaces, `ZMod 2` counting, and `ℤ`-to-`ℂ` minor lift (Section 4.3) -/

/-- Type of `J`-arrays: families `h_{s, a} ∈ H(J_s) ⊆ K^{Fin n}`. -/
private abbrev JArray (K : Type*) [Field K] {n : ℕ} (M : MinCounter n)
    (J : Finset (Fin n)) (r : ℕ) :=
  ∀ (s : Slot n) (_a : Fin r), zeroSumSub K (Js M.A M.B J s)

/-- The dependence space `D_J(E, F)` (Definition 4.2). -/
private noncomputable def depSpace (K : Type*) [Field K] {n : ℕ} (M : MinCounter n)
    (J : Finset (Fin n)) (r : ℕ) (f : FreeIdx M.A M.B r → K) :
    Submodule K (JArray K M J r) where
  carrier := {h | ∀ (y : Fin n) (b : Fin r),
    ∑ s ∈ Finset.univ.filter (fun s : Slot n => slotAdj M.A M.B s y),
      ∑ a : Fin r, matG f (s, a) (y, b) • (h s a).1 = 0}
  add_mem' {a b} ha hb y b' := by
    have hrew : ∑ s ∈ Finset.univ.filter (fun s : Slot n => slotAdj M.A M.B s y),
        ∑ a' : Fin r, matG f (s, a') (y, b') • ((a + b) s a').1 =
        (∑ s ∈ Finset.univ.filter (fun s : Slot n => slotAdj M.A M.B s y),
          ∑ a' : Fin r, matG f (s, a') (y, b') • (a s a').1) +
        (∑ s ∈ Finset.univ.filter (fun s : Slot n => slotAdj M.A M.B s y),
          ∑ a' : Fin r, matG f (s, a') (y, b') • (b s a').1) := by
      simp_rw [← Finset.sum_add_distrib, ← smul_add]
      rfl
    change ∑ s ∈ Finset.univ.filter (fun s : Slot n => slotAdj M.A M.B s y),
      ∑ a' : Fin r, matG f (s, a') (y, b') • ((a + b) s a').1 = 0
    rw [hrew, ha y b', hb y b', add_zero]
  zero_mem' y b := by simp
  smul_mem' c h hh y b := by
    have hrew : ∑ s ∈ Finset.univ.filter (fun s : Slot n => slotAdj M.A M.B s y),
        ∑ a : Fin r, matG f (s, a) (y, b) • ((c • h) s a).1 =
        c • ∑ s ∈ Finset.univ.filter (fun s : Slot n => slotAdj M.A M.B s y),
          ∑ a : Fin r, matG f (s, a) (y, b) • (h s a).1 := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change matG f (s, a) (y, b) • (c • (h s a).1) = c • (matG f (s, a) (y, b) • (h s a).1)
      rw [smul_comm]
    rw [hrew, hh y b, smul_zero]

/-- Lemma 4.3: `dim (∑_{i ∈ J} L_i) + dim D_J(E, F) = ∑_{i ∈ J} dim L_i`. -/
private lemma MinCounter.finrank_sup_spaceL {n : ℕ} (M : MinCounter n)
    (J : Finset (Fin n)) (r : ℕ) (f : FreeIdx M.A M.B r → ℂ) :
    Module.finrank ℂ (⨆ i : J, spaceL M r f i.1 : Submodule ℂ (Slot n × Fin r → ℂ)) +
      Module.finrank ℂ (depSpace ℂ M J r f) =
      ∑ i ∈ J, Module.finrank ℂ (spaceL M r f i) := by
  let Smap : (∀ i : J, spaceL M r f i.1) →ₗ[ℂ] (Slot n × Fin r → ℂ) :=
    { toFun := fun ℓ => ∑ i : J, (ℓ i).1
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.smul_sum] }
  have hrange : LinearMap.range Smap = ⨆ i : J, spaceL M r f i.1 := by
    apply le_antisymm
    · rintro _ ⟨ℓ, rfl⟩
      exact Submodule.sum_mem _ fun i _ => le_iSup (fun j : J => spaceL M r f j.1) i (ℓ i).2
    · refine iSup_le fun i v hv => ?_
      refine ⟨fun j => if h : j = i then h ▸ ⟨v, hv⟩ else 0, ?_⟩
      change ∑ j : J, ((if h : j = i then h ▸ (⟨v, hv⟩ : spaceL M r f i.1) else 0) :
        spaceL M r f j.1).1 = v
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hker_equiv : LinearMap.ker Smap ≃ₗ[ℂ] depSpace ℂ M J r f :=
    { toFun := fun ℓ =>
        ⟨fun s a => ⟨fun i => if hi : i ∈ J then (ℓ.1 ⟨i, hi⟩).1 (s, a) else 0,
          ⟨fun i hnot => by
              by_cases hi : i ∈ J
              · simp only [hi, ↓reduceDIte]
                have hns : ¬ slotMem M.A M.B i s := fun hm => hnot (Finset.mem_filter.mpr ⟨hi, hm⟩)
                exact (ℓ.1 ⟨i, hi⟩).2.1 s hns a
              · simp [hi],
            by
              have hsum : ∑ i ∈ Js M.A M.B J s,
                  (if hi : i ∈ J then (ℓ.1 ⟨i, hi⟩).1 (s, a) else 0) =
                  ∑ i : J, (ℓ.1 i).1 (s, a) := by
                have h1 : ∑ i ∈ Js M.A M.B J s,
                    (if hi : i ∈ J then (ℓ.1 ⟨i, hi⟩).1 (s, a) else 0) =
                    ∑ i ∈ J, (if hi : i ∈ J then (ℓ.1 ⟨i, hi⟩).1 (s, a) else 0) := by
                  refine Finset.sum_subset (Finset.filter_subset _ J) fun i hiJ hnot => ?_
                  simp only [hiJ, ↓reduceDIte]
                  have hns : ¬ slotMem M.A M.B i s := fun hm => hnot (Finset.mem_filter.mpr ⟨hiJ, hm⟩)
                  exact (ℓ.1 ⟨i, hiJ⟩).2.1 s hns a
                rw [h1, ← Finset.sum_coe_sort J]
                refine Finset.sum_congr rfl fun i _ => by simp [i.2]
              rw [hsum]
              simpa [Smap, Finset.sum_apply] using congrFun ℓ.2 (s, a)⟩⟩,
          fun y b => by
            funext i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            by_cases hi : i ∈ J
            · simp only [hi, ↓reduceDIte]
              have h0 := congrFun (ℓ.1 ⟨i, hi⟩).2.2 (y, b)
              rw [Matrix.vecMul, dotProduct,
                Fintype.sum_prod_type (f := fun p : Slot n × Fin r =>
                  (ℓ.1 ⟨i, hi⟩).1 p * matG f p (y, b))] at h0
              have hfilt : ∑ s ∈ Finset.univ.filter (fun s : Slot n => slotAdj M.A M.B s y),
                  ∑ a : Fin r, matG f (s, a) (y, b) * (ℓ.1 ⟨i, hi⟩).1 (s, a) =
                  ∑ s : Slot n, ∑ a : Fin r, matG f (s, a) (y, b) * (ℓ.1 ⟨i, hi⟩).1 (s, a) := by
                refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
                exact Finset.sum_eq_zero fun a _ => by simp [matG, hs]
              rw [hfilt]
              have hswap : ∑ s : Slot n, ∑ a : Fin r, matG f (s, a) (y, b) * (ℓ.1 ⟨i, hi⟩).1 (s, a) =
                  ∑ s : Slot n, ∑ a : Fin r, (ℓ.1 ⟨i, hi⟩).1 (s, a) * matG f (s, a) (y, b) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
              rw [hswap]
              exact h0
            · simp [hi]⟩
      map_add' := fun a b => by
        apply Subtype.ext; funext s a'; apply Subtype.ext; funext i
        by_cases hi : i ∈ J <;> simp [hi]
      map_smul' := fun c a => by
        apply Subtype.ext; funext s a'; apply Subtype.ext; funext i
        by_cases hi : i ∈ J <;> simp [hi]
      invFun := fun h =>
        ⟨fun i => ⟨fun p => (h.1 p.1 p.2).1 i.1,
          ⟨fun s hs a => (h.1 s a).2.1 i.1 (fun hm => hs (Finset.mem_filter.mp hm).2),
            funext fun ⟨y, b⟩ => by
              have h0 := congrFun (h.2 y b) i.1
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
              rw [Matrix.vecMul, dotProduct,
                Fintype.sum_prod_type (f := fun p : Slot n × Fin r =>
                  (h.1 p.1 p.2).1 i.1 * matG f p (y, b))]
              have hfilt : ∑ s : Slot n, ∑ a : Fin r, (h.1 s a).1 i.1 * matG f (s, a) (y, b) =
                  ∑ s ∈ Finset.univ.filter (fun s : Slot n => slotAdj M.A M.B s y),
                    ∑ a : Fin r, (h.1 s a).1 i.1 * matG f (s, a) (y, b) := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
                exact Finset.sum_eq_zero fun a _ => by simp [matG, hs]
              rw [hfilt]
              have h0' : ∑ s ∈ Finset.univ.filter (fun s : Slot n => slotAdj M.A M.B s y),
                  ∑ a : Fin r, (h.1 s a).1 i.1 * matG f (s, a) (y, b) = 0 := by
                rw [Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _]
                exact h0
              rw [h0']; rfl⟩⟩,
          by
            change ∑ i : J, _ = 0
            funext ⟨s, a⟩
            simp only [Finset.sum_apply, Pi.zero_apply]
            have h1 : ∑ i : J, (h.1 s a).1 i.1 = ∑ i ∈ J, (h.1 s a).1 i :=
              Finset.sum_coe_sort J (fun i => (h.1 s a).1 i)
            rw [h1, ← Finset.sum_sdiff (Finset.filter_subset (fun i => slotMem M.A M.B i s) J)]
            change (∑ i ∈ J \ Js M.A M.B J s, (h.1 s a).1 i) +
              (∑ i ∈ Js M.A M.B J s, (h.1 s a).1 i) = 0
            have h0 : ∑ i ∈ J \ Js M.A M.B J s, (h.1 s a).1 i = 0 :=
              Finset.sum_eq_zero fun i hi => (h.1 s a).2.1 i (Finset.mem_sdiff.mp hi).2
            rw [h0, zero_add, (h.1 s a).2.2]⟩
      left_inv := fun ℓ => by
        apply Subtype.ext; funext i; apply Subtype.ext; funext ⟨s, a⟩
        simp [i.2]
      right_inv := fun h => by
        apply Subtype.ext; funext s a; apply Subtype.ext; funext i
        by_cases hi : i ∈ J
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          exact ((h.1 s a).2.1 i (fun hm => hi (Finset.mem_filter.mp hm).1)).symm }
  have hrn := LinearMap.finrank_range_add_finrank_ker Smap
  rw [hrange, hker_equiv.finrank_eq, Module.finrank_pi_fintype] at hrn
  have hsum : ∑ i : J, Module.finrank ℂ (spaceL M r f i.1) =
      ∑ i ∈ J, Module.finrank ℂ (spaceL M r f i) :=
    Finset.sum_coe_sort J (fun i => Module.finrank ℂ (spaceL M r f i))
  rwa [hsum] at hrn

private lemma card_eq_two_pow_finrank (W : Type*) [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
  let b := Module.finBasis (ZMod 2) W
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Exact uniform counting over `ZMod 2` (proof of first half of Lemma 4.4). -/
private lemma MinCounter.exists_zmod2_depSpace_le {n : ℕ} (M : MinCounter n)
    (J : Finset (Fin n)) (r : ℕ)
    (hr : Fintype.card (∀ s : Slot n, Submodule (ZMod 2) (zeroSumSub (ZMod 2) (Js M.A M.B J s))) <
      2 ^ r) :
    ∃ f : FreeIdx M.A M.B r → ZMod 2,
      Module.finrank (ZMod 2) (depSpace (ZMod 2) M J r f) ≤ r * M.epsSum J := by
  let SubFam := ∀ s : Slot n, Submodule (ZMod 2) (zeroSumSub (ZMod 2) (Js M.A M.B J s))
  let N := Fintype.card (FreeIdx M.A M.B r)
  let colIdx (y : Fin n) := {s : Slot n // slotAdj M.A M.B s y} × Fin r
  let freeEquiv : (FreeIdx M.A M.B r → ZMod 2) ≃ ∀ q : Fin n × Fin r, colIdx q.1 → ZMod 2 :=
    { toFun := fun f q p => f ⟨((p.1.1, p.2), q), p.1.2⟩
      invFun := fun g x => g x.1.2 (⟨x.1.1.1, x.2⟩, x.1.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- For a fixed `h`, count `f` with `h ∈ depSpace f` by factoring across columns `(y, b)`.
  let WyOf (h : JArray (ZMod 2) M J r) (y : Fin n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    ⨆ (s : Slot n) (_ : slotAdj M.A M.B s y),
      Submodule.span (ZMod 2) (Set.range fun a : Fin r => (h s a).1)
  have hcount_h : ∀ h : JArray (ZMod 2) M J r,
      (Finset.univ.filter fun f : FreeIdx M.A M.B r → ZMod 2 =>
        h ∈ depSpace (ZMod 2) M J r f).card *
        2 ^ (r * ∑ y : Fin n, Module.finrank (ZMod 2) (WyOf h y)) = 2 ^ N := by
    intro h
    let ψ (y : Fin n) : (colIdx y → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := fun g => ∑ p : colIdx y, g p • (h p.1.1 p.2).1
        map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a => by simp [mul_smul, Finset.smul_sum] }
    have hrange_ψ : ∀ y : Fin n, LinearMap.range (ψ y) = WyOf h y := by
      intro y
      apply le_antisymm
      · rintro _ ⟨g, rfl⟩
        refine Submodule.sum_mem _ fun ⟨⟨s, hs⟩, a⟩ _ => Submodule.smul_mem _ _ ?_
        exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs (Submodule.subset_span ⟨a, rfl⟩))
      · refine iSup₂_le fun s hs => Submodule.span_le.mpr ?_
        rintro _ ⟨a, rfl⟩
        let e0 : colIdx y → ZMod 2 := Pi.single (⟨s, hs⟩, a) (1 : ZMod 2)
        refine ⟨e0, ?_⟩
        change ∑ p : colIdx y, e0 p • (h p.1.1 p.2).1 = (h s a).1
        rw [Finset.sum_eq_single (⟨s, hs⟩, a)]
        · simp [e0]
        · intro p _ hp; simp [e0, Pi.single_eq_of_ne hp]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hmem_iff : ∀ f : FreeIdx M.A M.B r → ZMod 2,
        h ∈ depSpace (ZMod 2) M J r f ↔ ∀ q : Fin n × Fin r, freeEquiv f q ∈ LinearMap.ker (ψ q.1) := by
      intro f
      constructor
      · intro hh ⟨y, b⟩
        change ∑ p : colIdx y, freeEquiv f (y, b) p • (h p.1.1 p.2).1 = 0
        have h0 := hh y b
        rw [Fintype.sum_prod_type]
        convert h0 using 1
        symm
        rw [← Finset.sum_coe_sort (Finset.univ.filter fun s : Slot n => slotAdj M.A M.B s y)]
        refine Finset.sum_bij (fun s _ => ⟨s.1, (Finset.mem_filter.mp s.2).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ heq => Subtype.ext (congrArg (fun z : {s // slotAdj M.A M.B s y} => z.1) heq))
          (fun s _ => ⟨⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩, Finset.mem_univ _, rfl⟩)
          (fun s _ => by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hs : slotAdj M.A M.B s.1 y := (Finset.mem_filter.mp s.2).2
            simp [freeEquiv, matG, hs])
      · intro hall y b
        have h0 := hall (y, b)
        change ∑ p : colIdx y, freeEquiv f (y, b) p • (h p.1.1 p.2).1 = 0 at h0
        rw [Fintype.sum_prod_type] at h0
        convert h0 using 1
        rw [← Finset.sum_coe_sort (Finset.univ.filter fun s : Slot n => slotAdj M.A M.B s y)]
        refine Finset.sum_bij (fun s _ => ⟨s.1, (Finset.mem_filter.mp s.2).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ heq => Subtype.ext (congrArg (fun z : {s // slotAdj M.A M.B s y} => z.1) heq))
          (fun s _ => ⟨⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩, Finset.mem_univ _, rfl⟩)
          (fun s _ => by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hs : slotAdj M.A M.B s.1 y := (Finset.mem_filter.mp s.2).2
            simp [freeEquiv, matG, hs])
    have hcard_eq : (Finset.univ.filter fun f : FreeIdx M.A M.B r → ZMod 2 =>
        h ∈ depSpace (ZMod 2) M J r f).card =
        ∏ q : Fin n × Fin r, Fintype.card (LinearMap.ker (ψ q.1)) := by
      have h1 : (Finset.univ.filter fun f : FreeIdx M.A M.B r → ZMod 2 =>
          h ∈ depSpace (ZMod 2) M J r f).card =
          Fintype.card (∀ q : Fin n × Fin r, LinearMap.ker (ψ q.1)) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_of_bijective (f := fun f q =>
          ⟨freeEquiv f.1 q, (hmem_iff f.1).mp (Finset.mem_filter.mp f.2).2 q⟩) ?_
        constructor
        · intro a b hab
          apply Subtype.ext; apply freeEquiv.injective; funext q
          exact congrArg Subtype.val (congrFun hab q)
        · intro g
          refine ⟨⟨freeEquiv.symm (fun q => (g q).1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hmem_iff _).mpr fun q => by simp⟩⟩, ?_⟩
          funext q; apply Subtype.ext; simp
      rw [h1, Fintype.card_pi]
    rw [hcard_eq]
    have hpow_ker : ∀ q : Fin n × Fin r,
        Fintype.card (LinearMap.ker (ψ q.1)) * 2 ^ Module.finrank (ZMod 2) (WyOf h q.1) =
        2 ^ Fintype.card (colIdx q.1) := by
      intro q
      rw [card_eq_two_pow_finrank, ← pow_add, ← hrange_ψ q.1, add_comm,
        LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi_fintype,
        Finset.sum_const, smul_eq_mul, Module.finrank_self, mul_one, Finset.card_univ]
    have hprod := Finset.prod_congr (s₁ := (Finset.univ : Finset (Fin n × Fin r))) rfl
      (fun q _ => hpow_ker q)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
    have hsum_wy : ∑ q : Fin n × Fin r, Module.finrank (ZMod 2) (WyOf h q.1) =
        r * ∑ y : Fin n, Module.finrank (ZMod 2) (WyOf h y) := by
      rw [Fintype.sum_prod_type]
      calc ∑ y : Fin n, ∑ _b : Fin r, Module.finrank (ZMod 2) (WyOf h y)
          = ∑ y : Fin n, r * Module.finrank (ZMod 2) (WyOf h y) :=
            Finset.sum_congr rfl fun y _ => by simp
        _ = r * ∑ y : Fin n, Module.finrank (ZMod 2) (WyOf h y) := (Finset.mul_sum ..).symm
    have hsum_N : ∑ q : Fin n × Fin r, Fintype.card (colIdx q.1) = N := by
      dsimp only [N]
      have hEquiv : FreeIdx M.A M.B r ≃ Σ q : Fin n × Fin r, colIdx q.1 :=
        { toFun := fun x => ⟨x.1.2, (⟨x.1.1.1, x.2⟩, x.1.1.2)⟩
          invFun := fun p => ⟨((p.2.1.1, p.2.2), p.1), p.2.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr hEquiv, Fintype.card_sigma]
    rw [hsum_wy, hsum_N] at hprod
    exact hprod
  -- Group `h` by `U(h) : SubFam`
  let Uof (h : JArray (ZMod 2) M J r) : SubFam :=
    fun s => Submodule.span (ZMod 2) (Set.range fun a : Fin r => h s a)
  let Utop : SubFam := fun _ => ⊤
  let dU (U : SubFam) : ℕ := ∑ s : Slot n, Module.finrank (ZMod 2) (U s)
  let WySub (U : SubFam) (y : Fin n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    ⨆ (s : Slot n) (_ : slotAdj M.A M.B s y), (U s).map (zeroSumSub (ZMod 2) (Js M.A M.B J s)).subtype
  let dW (U : SubFam) : ℕ := ∑ y : Fin n, Module.finrank (ZMod 2) (WySub U y)
  have hWy_eq : ∀ h : JArray (ZMod 2) M J r, WyOf h = WySub (Uof h) := by
    intro h; funext y
    dsimp only [WyOf, WySub, Uof]
    refine iSup_congr fun s => iSup_congr fun _ => ?_
    rw [Submodule.map_span]
    congr 1; ext v; simp
  have hcard_fiber : ∀ U : SubFam,
      (Finset.univ.filter fun h : JArray (ZMod 2) M J r => Uof h = U).card ≤ 2 ^ (r * dU U) := by
    intro U
    have hcard_pi : Fintype.card (∀ s : Slot n, Fin r → U s) = 2 ^ (r * dU U) := by
      rw [Fintype.card_pi]
      simp_rw [Fintype.card_fun, Fintype.card_fin, card_eq_two_pow_finrank, ← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1; dsimp only [dU]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← hcard_pi, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun h s a => ⟨h.1 s a, by
        have hEq : Uof h.1 = U := (Finset.mem_filter.mp h.2).2
        have hmem : h.1 s a ∈ Uof h.1 s := Submodule.subset_span ⟨a, rfl⟩
        exact (congrFun hEq s) ▸ hmem⟩) ?_
    intro a b hab
    apply Subtype.ext; funext s a'
    exact congrArg Subtype.val (congrFun (congrFun hab s) a')
  -- Expected number of elements of `depSpace f` in `ℚ`
  have hdouble : (∑ f : FreeIdx M.A M.B r → ZMod 2,
      (Fintype.card (depSpace (ZMod 2) M J r f) : ℚ)) =
      ∑ h : JArray (ZMod 2) M J r,
        ((Finset.univ.filter fun f : FreeIdx M.A M.B r → ZMod 2 =>
          h ∈ depSpace (ZMod 2) M J r f).card : ℚ) := by
    have hL : ∑ f : FreeIdx M.A M.B r → ZMod 2, (Fintype.card (depSpace (ZMod 2) M J r f) : ℚ) =
        ∑ f : FreeIdx M.A M.B r → ZMod 2, ∑ h : JArray (ZMod 2) M J r,
          if h ∈ depSpace (ZMod 2) M J r f then (1 : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun f _ => ?_
      have hc : Fintype.card (depSpace (ZMod 2) M J r f) =
          (Finset.univ.filter fun h : JArray (ZMod 2) M J r =>
            h ∈ depSpace (ZMod 2) M J r f).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_of_bijective
          (f := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩)
          ⟨fun _ _ h => Subtype.ext (Subtype.mk.inj h),
            fun y => ⟨⟨y.1, (Finset.mem_filter.mp y.2).2⟩, rfl⟩⟩
      rw [hc]; simp
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => by simp
  have hterm_h : ∀ h : JArray (ZMod 2) M J r,
      ((Finset.univ.filter fun f : FreeIdx M.A M.B r → ZMod 2 =>
        h ∈ depSpace (ZMod 2) M J r f).card : ℚ) =
      (2 : ℚ) ^ N / (2 : ℚ) ^ (r * dW (Uof h)) := by
    intro h
    have hc := hcount_h h
    rw [hWy_eq h] at hc
    have hne : (2 : ℚ) ^ (r * dW (Uof h)) ≠ 0 := by positivity
    rw [eq_div_iff hne]
    exact_mod_cast hc
  have hsum_bound : (∑ f : FreeIdx M.A M.B r → ZMod 2,
      (Fintype.card (depSpace (ZMod 2) M J r f) : ℚ)) <
      (2 : ℚ) ^ N * (2 : ℚ) ^ (r * M.epsSum J + 1) := by
    rw [hdouble]
    simp_rw [hterm_h]
    have hgroup : ∑ h : JArray (ZMod 2) M J r, (2 : ℚ) ^ N / (2 : ℚ) ^ (r * dW (Uof h)) =
        ∑ U : SubFam, ∑ h ∈ Finset.univ.filter (fun h : JArray (ZMod 2) M J r => Uof h = U),
          (2 : ℚ) ^ N / (2 : ℚ) ^ (r * dW U) := by
      have hpart : (Finset.univ : Finset (JArray (ZMod 2) M J r)) =
          Finset.univ.biUnion (fun U : SubFam => Finset.univ.filter fun h => Uof h = U) := by
        ext h; simp
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun h hh => by
          rw [(Finset.mem_filter.mp hh).2]
      · intro U₁ _ U₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    rw [hgroup]
    have hU_term : ∀ U : SubFam,
        (∑ _h ∈ Finset.univ.filter (fun h : JArray (ZMod 2) M J r => Uof h = U),
          (2 : ℚ) ^ N / (2 : ℚ) ^ (r * dW U)) ≤
        (2 : ℚ) ^ N * (2 : ℚ) ^ ((r : ℤ) * ((dU U : ℤ) - (dW U : ℤ))) := by
      intro U
      rw [Finset.sum_const, nsmul_eq_mul]
      have hfib : ((Finset.univ.filter fun h : JArray (ZMod 2) M J r => Uof h = U).card : ℚ) ≤
          (2 : ℚ) ^ (r * dU U) := by exact_mod_cast hcard_fiber U
      have hpow_eq : (2 : ℚ) ^ (r * dU U) * ((2 : ℚ) ^ N / (2 : ℚ) ^ (r * dW U)) =
          (2 : ℚ) ^ N * (2 : ℚ) ^ ((r : ℤ) * ((dU U : ℤ) - (dW U : ℤ))) := by
        have h2 : (2 : ℚ) ≠ 0 := by norm_num
        rw [show (2 : ℚ) ^ (r * dU U) * ((2 : ℚ) ^ N / (2 : ℚ) ^ (r * dW U)) =
          (2 : ℚ) ^ N * ((2 : ℚ) ^ (r * dU U) / (2 : ℚ) ^ (r * dW U)) by ring]
        congr 1
        rw [← zpow_natCast (2 : ℚ) (r * dU U), ← zpow_natCast (2 : ℚ) (r * dW U),
          ← zpow_sub₀ h2]
        congr 1; push_cast; ring
      have hnn : (0 : ℚ) ≤ (2 : ℚ) ^ N / (2 : ℚ) ^ (r * dW U) := by positivity
      exact (mul_le_mul_of_nonneg_right hfib hnn).trans (le_of_eq hpow_eq)
    have hlem34 : ∀ U : SubFam,
        (dU U : ℤ) - (dW U : ℤ) ≤ (M.epsSum J : ℤ) ∧
        (U ≠ Utop → (dU U : ℤ) - (dW U : ℤ) ≤ (M.epsSum J : ℤ) - 1) := by
      intro U
      let U' : Slot n → Submodule (ZMod 2) (Fin n → ZMod 2) :=
        fun s => (U s).map (zeroSumSub (ZMod 2) (Js M.A M.B J s)).subtype
      have hU'_le : ∀ s, U' s ≤ zeroSumSub (ZMod 2) (Js M.A M.B J s) := fun s _ hx => by
        rcases hx with ⟨y, _, rfl⟩; exact y.2
      have hdim_eq : (∑ s : Slot n, (Module.finrank (ZMod 2) (U' s) : ℤ)) = (dU U : ℤ) := by
        dsimp only [dU]; push_cast
        refine Finset.sum_congr rfl fun s _ => ?_
        exact_mod_cast Submodule.finrank_map_subtype_eq _ (U s)
      have h34 := M.dim_ineq_subspaces (ZMod 2) J U' hU'_le
      dsimp only at h34
      rw [hdim_eq] at h34
      have hWy_def : (∑ y : Fin n, (Module.finrank (ZMod 2)
          ((⨆ (s : Slot n) (_ : slotAdj M.A M.B s y), U' s) : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℤ)) = (dW U : ℤ) := by
        dsimp only [dW, WySub, U']; push_cast; rfl
      rw [hWy_def] at h34
      refine ⟨h34.1, fun hne => ?_⟩
      have hex : ∃ s : Slot n, U' s ≠ zeroSumSub (ZMod 2) (Js M.A M.B J s) := by
        by_contra hall; push Not at hall; apply hne; funext s
        apply le_antisymm le_top; intro y _
        have hy : y.1 ∈ U' s := (hall s).symm ▸ y.2
        rcases hy with ⟨y', hy', hval⟩
        exact (Subtype.ext hval : y' = y) ▸ hy'
      linarith [h34.2 hex]
    have hsplit : ∑ U : SubFam, (2 : ℚ) ^ ((r : ℤ) * ((dU U : ℤ) - (dW U : ℤ))) <
        (2 : ℚ) ^ (r * M.epsSum J + 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Utop)]
      have htop_le : (2 : ℚ) ^ ((r : ℤ) * ((dU Utop : ℤ) - (dW Utop : ℤ))) ≤
          (2 : ℚ) ^ ((r * M.epsSum J : ℕ) : ℤ) := by
        refine zpow_le_zpow_right₀ (by norm_num) ?_
        have h1 := (hlem34 Utop).1
        push_cast; nlinarith
      have hrest_le : ∑ U ∈ Finset.univ.erase Utop,
          (2 : ℚ) ^ ((r : ℤ) * ((dU U : ℤ) - (dW U : ℤ))) ≤
          ((Finset.univ.erase Utop).card : ℚ) * (2 : ℚ) ^ ((r : ℤ) * ((M.epsSum J : ℤ) - 1)) := by
        calc ∑ U ∈ Finset.univ.erase Utop, (2 : ℚ) ^ ((r : ℤ) * ((dU U : ℤ) - (dW U : ℤ)))
            ≤ ∑ _U ∈ Finset.univ.erase Utop, (2 : ℚ) ^ ((r : ℤ) * ((M.epsSum J : ℤ) - 1)) :=
              Finset.sum_le_sum fun U hU =>
                zpow_le_zpow_right₀ (by norm_num) (by
                  have h1 := (hlem34 U).2 (Finset.ne_of_mem_erase hU)
                  nlinarith)
          _ = ((Finset.univ.erase Utop).card : ℚ) *
                (2 : ℚ) ^ ((r : ℤ) * ((M.epsSum J : ℤ) - 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_lt : ((Finset.univ.erase Utop).card : ℚ) < (2 : ℚ) ^ (r : ℤ) := by
        have h1 : (Finset.univ.erase Utop).card ≤ Fintype.card SubFam := by
          have := Finset.card_le_univ (Finset.univ.erase Utop); exact this
        rw [zpow_natCast]
        exact_mod_cast lt_of_le_of_lt h1 hr
      have hprod_lt : ((Finset.univ.erase Utop).card : ℚ) *
          (2 : ℚ) ^ ((r : ℤ) * ((M.epsSum J : ℤ) - 1)) <
          (2 : ℚ) ^ ((r * M.epsSum J : ℕ) : ℤ) := by
        have hpos : (0 : ℚ) < (2 : ℚ) ^ ((r : ℤ) * ((M.epsSum J : ℤ) - 1)) := by positivity
        calc ((Finset.univ.erase Utop).card : ℚ) *
              (2 : ℚ) ^ ((r : ℤ) * ((M.epsSum J : ℤ) - 1))
            < (2 : ℚ) ^ (r : ℤ) * (2 : ℚ) ^ ((r : ℤ) * ((M.epsSum J : ℤ) - 1)) :=
              mul_lt_mul_of_pos_right hcard_lt hpos
          _ = (2 : ℚ) ^ ((r * M.epsSum J : ℕ) : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; push_cast; ring
      have hadd_eq : (2 : ℚ) ^ ((r * M.epsSum J : ℕ) : ℤ) + (2 : ℚ) ^ ((r * M.epsSum J : ℕ) : ℤ) =
          (2 : ℚ) ^ (r * M.epsSum J + 1) := by
        rw [zpow_natCast, pow_succ]; ring
      linarith
    calc ∑ U : SubFam, ∑ h ∈ Finset.univ.filter (fun h : JArray (ZMod 2) M J r => Uof h = U),
            (2 : ℚ) ^ N / (2 : ℚ) ^ (r * dW U)
        ≤ ∑ U : SubFam, (2 : ℚ) ^ N * (2 : ℚ) ^ ((r : ℤ) * ((dU U : ℤ) - (dW U : ℤ))) :=
          Finset.sum_le_sum fun U _ => hU_term U
      _ = (2 : ℚ) ^ N * ∑ U : SubFam, (2 : ℚ) ^ ((r : ℤ) * ((dU U : ℤ) - (dW U : ℤ))) :=
          (Finset.mul_sum _ _ _).symm
      _ < (2 : ℚ) ^ N * (2 : ℚ) ^ (r * M.epsSum J + 1) :=
          mul_lt_mul_of_pos_left hsplit (by positivity)
  have hex_f : ∃ f : FreeIdx M.A M.B r → ZMod 2,
      (Fintype.card (depSpace (ZMod 2) M J r f) : ℚ) < (2 : ℚ) ^ (r * M.epsSum J + 1) := by
    by_contra hall; push Not at hall
    have hge : (2 : ℚ) ^ N * (2 : ℚ) ^ (r * M.epsSum J + 1) ≤
        ∑ f : FreeIdx M.A M.B r → ZMod 2, (Fintype.card (depSpace (ZMod 2) M J r f) : ℚ) := by
      calc (2 : ℚ) ^ N * (2 : ℚ) ^ (r * M.epsSum J + 1)
          = ∑ _f : FreeIdx M.A M.B r → ZMod 2, (2 : ℚ) ^ (r * M.epsSum J + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, ZMod.card]
            push_cast; rfl
        _ ≤ ∑ f : FreeIdx M.A M.B r → ZMod 2, (Fintype.card (depSpace (ZMod 2) M J r f) : ℚ) :=
            Finset.sum_le_sum fun f _ => hall f
    linarith
  obtain ⟨f, hf⟩ := hex_f
  refine ⟨f, ?_⟩
  rw [card_eq_two_pow_finrank] at hf
  have hlt : 2 ^ Module.finrank (ZMod 2) (depSpace (ZMod 2) M J r f) < 2 ^ (r * M.epsSum J + 1) := by
    exact_mod_cast hf
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  omega

/-- Lift a single `J`'s `ZMod 2` rank bound to a generic complex polynomial bound. -/
private lemma MinCounter.generic_depSpace_le_of_zmod2 {n : ℕ} (M : MinCounter n)
    (J : Finset (Fin n)) (r : ℕ)
    (hf2 : ∃ f : FreeIdx M.A M.B r → ZMod 2,
      Module.finrank (ZMod 2) (depSpace (ZMod 2) M J r f) ≤ r * M.epsSum J) :
    IsGeneric M.A M.B r (fun f =>
      Module.finrank ℂ (depSpace ℂ M J r f) ≤ r * M.epsSum J) := by
  -- Pick a distinguished base element `i_s ∈ J_s` whenever `J_s` is nonempty.
  let baseOf (s : Slot n) : Fin n :=
    if h : (Js M.A M.B J s).Nonempty then h.choose else ⟨0, M.hn⟩
  have hbase_mem : ∀ s : Slot n, (Js M.A M.B J s).Nonempty → baseOf s ∈ Js M.A M.B J s := by
    intro s hs; simp only [baseOf, hs, ↓reduceDIte]; exact hs.choose_spec
  let CoordIdx := Σ s : Slot n, Fin r × {i : Fin n // i ∈ Js M.A M.B J s ∧ i ≠ baseOf s}
  let RowIdx := Fin n × Fin r × Fin n
  let Theta : ∀ {R : Type} [CommRing R],
      (FreeIdx M.A M.B r → R) → Matrix RowIdx CoordIdx R :=
    fun f ⟨y, b, k⟩ ⟨s, a, i⟩ =>
      if slotAdj M.A M.B s y then
        (if k = i.1 then matG f (s, a) (y, b) else 0) -
        (if k = baseOf s then matG f (s, a) (y, b) else 0)
      else 0
  have hTheta_map : ∀ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
      (f : FreeIdx M.A M.B r → R), (Theta f).map φ = Theta (fun x => φ (f x)) := by
    intro R S _ _ φ f; ext ⟨y, b, k⟩ ⟨s, a, i⟩
    change φ (if slotAdj M.A M.B s y then
        (if k = i.1 then matG f (s, a) (y, b) else 0) -
        (if k = baseOf s then matG f (s, a) (y, b) else 0)
      else 0) =
      if slotAdj M.A M.B s y then
        (if k = i.1 then matG (fun x => φ (f x)) (s, a) (y, b) else 0) -
        (if k = baseOf s then matG (fun x => φ (f x)) (s, a) (y, b) else 0)
      else 0
    split_ifs <;> simp [matG, *]
  have hdim_eq : ∀ (K : Type) [Field K] (f : FreeIdx M.A M.B r → K),
      Module.finrank K (depSpace K M J r f) + (Theta f).rank = Fintype.card CoordIdx := by
    intro K _ f
    -- Linear equivalence `(CoordIdx → K) ≃ₗ[K] JArray K M J r`
    let toArr : (CoordIdx → K) ≃ₗ[K] JArray K M J r :=
      { toFun := fun c s a =>
          ⟨fun k => if hk : k ∈ Js M.A M.B J s then
              if hkb : k = baseOf s then
                -(∑ i : {i : Fin n // i ∈ Js M.A M.B J s ∧ i ≠ baseOf s}, c ⟨s, a, i⟩)
              else c ⟨s, a, ⟨k, hk, hkb⟩⟩
            else 0,
            ⟨fun k hnot => by simp [hnot],
              by
                by_cases hne : (Js M.A M.B J s).Nonempty
                · have hb := hbase_mem s hne
                  rw [← Finset.add_sum_erase _ _ hb]
                  simp only [hb, ↓reduceDIte]
                  have hrest : ∑ k ∈ (Js M.A M.B J s).erase (baseOf s),
                      (if hk : k ∈ Js M.A M.B J s then
                        if hkb : k = baseOf s then
                          -(∑ i : {i : Fin n // i ∈ Js M.A M.B J s ∧ i ≠ baseOf s}, c ⟨s, a, i⟩)
                        else c ⟨s, a, ⟨k, hk, hkb⟩⟩
                      else 0) =
                      ∑ i : {i : Fin n // i ∈ Js M.A M.B J s ∧ i ≠ baseOf s}, c ⟨s, a, i⟩ := by
                    symm
                    refine Finset.sum_bij (fun i _ => i.1)
                      (fun i _ => Finset.mem_erase.mpr ⟨i.2.2, i.2.1⟩)
                      (fun _ _ _ _ h => Subtype.ext h)
                      (fun k hk => ⟨⟨k, (Finset.mem_erase.mp hk).2, (Finset.mem_erase.mp hk).1⟩,
                        Finset.mem_univ _, rfl⟩)
                      (fun i _ => by simp [i.2.1, i.2.2])
                  rw [hrest, neg_add_cancel]
                · exact Finset.sum_eq_zero fun k hk => (hne ⟨k, hk⟩).elim⟩⟩
        map_add' := fun c₁ c₂ => by
          funext s a; apply Subtype.ext; funext k
          by_cases hk : k ∈ Js M.A M.B J s
          · by_cases hkb : k = baseOf s
            · subst hkb
              simp only [Submodule.coe_add, Pi.add_apply, hk, ↓reduceDIte, eq_self,
                Finset.sum_add_distrib]
              ring
            · simp [hk, hkb]
          · simp [hk]
        map_smul' := fun t c => by
          funext s a; apply Subtype.ext; funext k
          by_cases hk : k ∈ Js M.A M.B J s
          · by_cases hkb : k = baseOf s
            · simp [hkb, Finset.mul_sum]
            · simp [hk, hkb]
          · simp [hk]
        invFun := fun h ⟨s, a, i⟩ => (h s a).1 i.1
        left_inv := fun c => by funext ⟨s, a, i⟩; simp [i.2.1, i.2.2]
        right_inv := fun h => by
          funext s a; apply Subtype.ext; funext k
          by_cases hk : k ∈ Js M.A M.B J s
          · by_cases hkb : k = baseOf s
            · subst hkb
              simp only [hk, ↓reduceDIte]
              have hsum := (h s a).2.2
              rw [← Finset.add_sum_erase _ _ hk] at hsum
              have hrest : ∑ i : {i : Fin n // i ∈ Js M.A M.B J s ∧ i ≠ baseOf s}, (h s a).1 i.1 =
                  ∑ j ∈ (Js M.A M.B J s).erase (baseOf s), (h s a).1 j := by
                refine Finset.sum_bij (fun i _ => i.1)
                  (fun i _ => Finset.mem_erase.mpr ⟨i.2.2, i.2.1⟩)
                  (fun _ _ _ _ heq => Subtype.ext heq)
                  (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).2, (Finset.mem_erase.mp hj).1⟩,
                    Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)
              rw [hrest]
              exact (eq_neg_of_add_eq_zero_right (by rwa [add_comm] at hsum)).symm
            · simp [hk, hkb]
          · simp [hk, (h s a).2.1 k hk] }
    have hmulVec_eq : ∀ (c : CoordIdx → K) (y : Fin n) (b : Fin r) (k : Fin n),
        (Theta f).mulVecLin c (y, b, k) =
        (∑ s ∈ Finset.univ.filter (fun s : Slot n => slotAdj M.A M.B s y),
          ∑ a : Fin r, matG f (s, a) (y, b) • (toArr c s a).1) k := by
      intro c y b k
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
      have hsplit : ∑ s : Slot n, ∑ p : Fin r × {i : Fin n // i ∈ Js M.A M.B J s ∧ i ≠ baseOf s},
            Theta f (y, b, k) ⟨s, p⟩ * c ⟨s, p⟩ =
          ∑ s : Slot n, if slotAdj M.A M.B s y then
            ∑ a : Fin r, matG f (s, a) (y, b) * (toArr c s a).1 k else 0 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Fintype.sum_prod_type]
        by_cases hsy : slotAdj M.A M.B s y
        · simp only [hsy, ↓reduceIte]
          refine Finset.sum_congr rfl fun a _ => ?_
          change ∑ i : {i : Fin n // i ∈ Js M.A M.B J s ∧ i ≠ baseOf s},
            (if slotAdj M.A M.B s y then
              (if k = i.1 then matG f (s, a) (y, b) else 0) -
              (if k = baseOf s then matG f (s, a) (y, b) else 0)
            else 0) * c ⟨s, (a, i)⟩ = matG f (s, a) (y, b) * (toArr c s a).1 k
          simp only [hsy, ↓reduceIte]
          by_cases hk : k ∈ Js M.A M.B J s
          · by_cases hkb : k = baseOf s
            · subst hkb
              simp only [toArr, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
                hk, ↓reduceDIte, ↓reduceIte, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => by simp [i.2.2.symm]
            · simp only [toArr, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
                hk, hkb, ↓reduceDIte, ↓reduceIte]
              rw [Finset.sum_eq_single ⟨k, hk, hkb⟩]
              · simp
              · intro i _ hne
                have hki : k ≠ i.1 := fun h => hne (Subtype.ext h.symm)
                simp [hki]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
          · simp only [toArr, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
              hk, ↓reduceDIte, mul_zero]
            refine Finset.sum_eq_zero fun i _ => ?_
            have hki : k ≠ i.1 := fun h => hk (h ▸ i.2.1)
            have hkb : k ≠ baseOf s := fun h => hk (h ▸ hbase_mem s ⟨i.1, i.2.1⟩)
            simp [hki, hkb]
        · simp [Theta, hsy]
      rw [hsplit, ← Finset.sum_filter]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hker_equiv : LinearMap.ker (Theta f).mulVecLin ≃ₗ[K] depSpace K M J r f :=
      { toFun := fun c => ⟨toArr c.1, fun y b => funext fun k => by
          rw [← hmulVec_eq c.1 y b k]; exact congrFun c.2 (y, b, k)⟩
        map_add' := fun a b => Subtype.ext (map_add toArr a.1 b.1)
        map_smul' := fun t a => Subtype.ext (map_smul toArr t a.1)
        invFun := fun h => ⟨toArr.symm h.1, funext fun ⟨y, b, k⟩ => by
          rw [hmulVec_eq (toArr.symm h.1) y b k, toArr.apply_symm_apply]
          exact congrFun (h.2 y b) k⟩
        left_inv := fun c => Subtype.ext (toArr.symm_apply_apply c.1)
        right_inv := fun h => Subtype.ext (toArr.apply_symm_apply h.1) }
    have hrn := LinearMap.finrank_range_add_finrank_ker (Theta f).mulVecLin
    have hrank_eq : (Theta f).rank = Module.finrank K (Theta f).mulVecLin.range := by
      rw [Matrix.rank_eq_finrank_range_toLin (Theta f) (Pi.basisFun K RowIdx) (Pi.basisFun K CoordIdx)]
      rfl
    rw [← hrank_eq, hker_equiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
      Module.finrank_self, mul_one, Finset.card_univ, add_comm] at hrn
    exact hrn
  let q : ℕ := Fintype.card CoordIdx - r * M.epsSum J
  by_cases hq : q = 0
  · refine IsGeneric.of_true fun f => ?_
    have := hdim_eq ℂ f
    omega
  · obtain ⟨f₀, hf₀⟩ := hf2
    have hrank_ge : q ≤ (Theta f₀).rank := by
      have := hdim_eq (ZMod 2) f₀; omega
    obtain ⟨row, col, hdet⟩ := exists_det_submatrix_ne_zero_of_rank_ge hrank_ge
    let pZ : MvPolynomial (FreeIdx M.A M.B r) ℤ := ((Theta MvPolynomial.X).submatrix row col).det
    let φ2 : MvPolynomial (FreeIdx M.A M.B r) ℤ →+* ZMod 2 :=
      (MvPolynomial.eval f₀).comp (MvPolynomial.map (Int.castRingHom (ZMod 2)))
    have hφ2_ne : φ2 pZ ≠ 0 := by
      have hmap : φ2 pZ = ((Theta f₀).submatrix row col).det := by
        dsimp only [pZ]
        rw [RingHom.map_det]
        congr 1; ext a b
        have hcomp : (fun x => φ2 (MvPolynomial.X x)) = f₀ := by
          funext x; simp [φ2]
        have := congrFun (congrFun (hTheta_map φ2 MvPolynomial.X) (row a)) (col b)
        simpa [RingHom.mapMatrix_apply, hcomp] using this
      rwa [hmap]
    have hpZ_ne : pZ ≠ 0 := fun h0 => hφ2_ne (by rw [h0, map_zero])
    let pC : MvPolynomial (FreeIdx M.A M.B r) ℂ := MvPolynomial.map (Int.castRingHom ℂ) pZ
    have hpC_ne : pC ≠ 0 := fun h0 => hpZ_ne <|
      MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by rwa [map_zero])
    refine ⟨pC, hpC_ne, fun f hf => ?_⟩
    let φC : MvPolynomial (FreeIdx M.A M.B r) ℤ →+* ℂ :=
      (MvPolynomial.eval f).comp (MvPolynomial.map (Int.castRingHom ℂ))
    have hdetC : ((Theta f).submatrix row col).det ≠ 0 := by
      have hmap : φC pZ = ((Theta f).submatrix row col).det := by
        dsimp only [pZ]
        rw [RingHom.map_det]
        congr 1; ext a b
        have hcomp : (fun x => φC (MvPolynomial.X x)) = f := by
          funext x; simp [φC]
        have := congrFun (congrFun (hTheta_map φC MvPolynomial.X) (row a)) (col b)
        simpa [RingHom.mapMatrix_apply, hcomp] using this
      rw [← hmap]; exact hf
    have hrankC : q ≤ (Theta f).rank := rank_ge_of_det_submatrix_ne_zero hdetC
    have := hdim_eq ℂ f
    omega

/-- Lemma 4.4: there exists `r > 0` such that generically `dim D_J(E, F) ≤ r ε(J)` for all `J`. -/
private lemma MinCounter.exists_r_generic_depSpace_le {n : ℕ} (M : MinCounter n) :
    ∃ r : ℕ, 0 < r ∧ IsGeneric M.A M.B r (fun f =>
      ∀ J : Finset (Fin n), Module.finrank ℂ (depSpace ℂ M J r f) ≤ r * M.epsSum J) := by
  let κ : ℕ := Finset.univ.sup fun J : Finset (Fin n) =>
    Fintype.card (∀ s : Slot n, Submodule (ZMod 2) (zeroSumSub (ZMod 2) (Js M.A M.B J s)))
  let r : ℕ := κ + 1
  have hr_pos : 0 < r := Nat.succ_pos κ
  have hlt : ∀ J : Finset (Fin n),
      Fintype.card (∀ s : Slot n, Submodule (ZMod 2) (zeroSumSub (ZMod 2) (Js M.A M.B J s))) <
        2 ^ r := fun J =>
    lt_of_le_of_lt (Finset.le_sup (f := fun J : Finset (Fin n) =>
      Fintype.card (∀ s : Slot n, Submodule (ZMod 2) (zeroSumSub (ZMod 2) (Js M.A M.B J s))))
      (Finset.mem_univ J)) (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := κ))
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ κ)))
  refine ⟨r, hr_pos, IsGeneric.forall_fintype fun J => ?_⟩
  exact M.generic_depSpace_le_of_zmod2 J r (M.exists_zmod2_depSpace_le J r (hlt J))

/-- Normalized solution `(P, Q)` for `(E, F)` (Definition 4.6). -/
private def IsNormalised {n : ℕ} (M : MinCounter n) (r : ℕ)
    (f : FreeIdx M.A M.B r → ℂ)
    (P Q : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ) : Prop :=
  IsSupported M.A P ∧ IsSupported M.B Q ∧ P * matF f = Q * matE f ∧
  IsUnit P ∧ ∀ i : Fin n, diagBlock P i = 1

/-- Corollary 4.5 + Lemma 4.8: existence of a normalized solution generically. -/
private lemma MinCounter.exists_normalised_of_props {n : ℕ} (M : MinCounter n) (r : ℕ)
    (f : FreeIdx M.A M.B r → ℂ)
    (hEu : IsUnit (matE f))
    (hEii : ∀ i : Fin n, IsUnit (diagBlock (matE f) i))
    (hsurj : Function.Surjective (mapPhi M r f))
    (hdimL : ∀ i : Fin n, Module.finrank ℂ (spaceL M r f i) = r * (1 + M.eps i))
    (hdep : ∀ J : Finset (Fin n), Module.finrank ℂ (depSpace ℂ M J r f) ≤ r * M.epsSum J) :
    ∃ P Q : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ, IsNormalised M r f P Q := by
  -- Corollary 4.5
  have hcor45 : ∀ J : Finset (Fin n),
      r * J.card ≤ Module.finrank ℂ (⨆ i : J, spaceL M r f i.1 : Submodule ℂ (Slot n × Fin r → ℂ)) := by
    intro J
    have h43 := M.finrank_sup_spaceL J r f
    have hsum : ∑ i ∈ J, Module.finrank ℂ (spaceL M r f i) = r * J.card + r * M.epsSum J := by
      simp_rw [hdimL]
      rw [← Finset.mul_sum]
      simp_rw [add_comm 1]
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, mul_add]
      simp [MinCounter.epsSum, add_comm]
    have hd := hdep J
    omega
  -- Stage 1: Rado's theorem yields `(P', Q')` with `P'` invertible.
  let Eidx := Σ i : Fin n, Fin (Module.finrank ℂ (spaceL M r f i))
  let vVec : Eidx → (Slot n × Fin r → ℂ) :=
    fun p => (Module.finBasis ℂ (spaceL M r f p.1) p.2).1
  let Sfam : Fin n × Fin r → Finset Eidx :=
    fun α => Finset.univ.filter fun p => p.1 = α.1
  have hrado : ∀ T : Finset (Fin n × Fin r),
      T.card ≤ Module.finrank ℂ (Submodule.span ℂ (vVec '' ((T.biUnion Sfam : Finset Eidx) : Set Eidx))) := by
    intro T
    let J : Finset (Fin n) := T.image Prod.fst
    have hT_le : T.card ≤ r * J.card := by
      have hsub : T ⊆ J.product Finset.univ := fun ⟨i, a⟩ h =>
        Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(i, a), h, rfl⟩, Finset.mem_univ a⟩
      calc T.card ≤ (J.product (Finset.univ : Finset (Fin r))).card := Finset.card_le_card hsub
        _ = J.card * r := by simp
        _ = r * J.card := mul_comm _ _
    have hspan_eq : Submodule.span ℂ (vVec '' ((T.biUnion Sfam : Finset Eidx) : Set Eidx)) =
        (⨆ i : J, spaceL M r f i.1 : Submodule ℂ (Slot n × Fin r → ℂ)) := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨⟨i, k⟩, hmem, rfl⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hmem) with ⟨α, hαT, hαS⟩
        have hi_eq : i = α.1 := (Finset.mem_filter.mp hαS).2
        have hiJ : i ∈ J := hi_eq ▸ Finset.mem_image.mpr ⟨α, hαT, rfl⟩
        exact le_iSup (fun j : J => spaceL M r f j.1) ⟨i, hiJ⟩
          (Module.finBasis ℂ (spaceL M r f i) k).2
      · refine iSup_le fun ⟨i, hiJ⟩ w hw => ?_
        rcases Finset.mem_image.mp hiJ with ⟨α, hαT, rfl⟩
        let b := Module.finBasis ℂ (spaceL M r f α.1)
        have hw_eq : w = ∑ k : Fin (Module.finrank ℂ (spaceL M r f α.1)), b.repr ⟨w, hw⟩ k • (b k).1 := by
          have h := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩).symm
          change w = ↑(∑ k : Fin (Module.finrank ℂ (spaceL M r f α.1)), b.repr ⟨w, hw⟩ k • b k) at h
          rw [AddSubmonoidClass.coe_finsetSum] at h
          exact h
        rw [hw_eq]
        refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨⟨α.1, k⟩, Finset.mem_coe.mpr ?_, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨α, hαT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rw [hspan_eq]
    exact hT_le.trans (hcor45 J)
  obtain ⟨sel, hsel_mem, _, hsel_ind⟩ := (rado_linear_transversal_iff ℂ vVec Sfam).mpr hrado
  let P' : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ := fun α q => vVec (sel α) ((0, q.1), q.2)
  let Q' : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ := fun α q => vVec (sel α) ((1, q.1), q.2)
  have hpr' : ∀ α, pairRow P' Q' α = vVec (sel α) := fun α => by
    funext ⟨⟨t, j⟩, b⟩; fin_cases t <;> simp [pairRow, P', Q']
  have hsel_inL : ∀ α : Fin n × Fin r, vVec (sel α) ∈ spaceL M r f α.1 := fun α => by
    have hfst : (sel α).1 = α.1 := (Finset.mem_filter.mp (hsel_mem α)).2
    rw [← hfst]
    exact (Module.finBasis ℂ (spaceL M r f (sel α).1) (sel α).2).2
  have hPQ'_supp : IsSupported M.A P' ∧ IsSupported M.B Q' :=
    (pairRow_supported_iff P' Q').mp fun i a => by
      rw [hpr' (i, a)]; exact (hsel_inL (i, a)).1
  have hPQ'_eq : P' * matF f = Q' * matE f := by
    apply sub_eq_zero.mp; funext α
    rw [← pairRow_vecMul_matG f P' Q' α, hpr' α]
    exact (hsel_inL α).2
  have hP'_unit : IsUnit P' := isUnit_of_vecMul_inj (P := P') fun c hc => by
    have hcomb : ∑ α : Fin n × Fin r, c α • vVec (sel α) =
        fun p => if p.1.1 = 0 then (0 : ℂ) else Matrix.vecMul c Q' (p.1.2, p.2) := by
      funext ⟨⟨t, j⟩, b⟩
      fin_cases t
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [show (if (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 then (0 : ℂ) else Matrix.vecMul c Q' (j, b)) = 0 from rfl]
        have hcj : Matrix.vecMul c P' (j, b) = 0 := congrFun hc (j, b)
        rw [Matrix.vecMul, dotProduct] at hcj
        exact hcj
      · simp [Q', Matrix.vecMul, dotProduct]
    have hG0 : Matrix.vecMul (∑ α : Fin n × Fin r, c α • vVec (sel α)) (matG f) = 0 := by
      have : Matrix.vecMul (∑ α : Fin n × Fin r, c α • vVec (sel α)) (matG f) =
          ∑ α : Fin n × Fin r, c α • Matrix.vecMul (vVec (sel α)) (matG f) := by
        funext q
        simp [Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [this]
      exact Finset.sum_eq_zero fun α _ => by rw [(hsel_inL α).2, smul_zero]
    rw [hcomb] at hG0
    have hcQE : Matrix.vecMul (Matrix.vecMul c Q') (matE f) = 0 := by
      funext q
      have h0 := congrFun hG0 q
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at h0
      rw [Fin.sum_univ_two] at h0
      simp only [Fin.isValue, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add,
        one_ne_zero] at h0
      rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
      have hneg : ∑ j : Fin n, ∑ b : Fin r,
          Matrix.vecMul c Q' (j, b) * matE f (j, b) q =
          -(∑ j : Fin n, ∑ b : Fin r, Matrix.vecMul c Q' (j, b) * matG f ((1, j), b) q) := by
        simp [matE, mul_neg, Finset.sum_neg_distrib]
      simp only [Pi.zero_apply]
      rw [hneg]
      have h0' : ∑ j : Fin n, ∑ b : Fin r, Matrix.vecMul c Q' (j, b) * matG f ((1, j), b) q = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fintype.sum_prod_type] using h0
      rw [h0', neg_zero]
    have hcQ : Matrix.vecMul c Q' = 0 := by
      have := congrArg (fun v => Matrix.vecMul v (matE f)⁻¹) hcQE
      rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hEu), Matrix.vecMul_one, Matrix.zero_vecMul] at this
    have hsum0 : ∑ α : Fin n × Fin r, c α • vVec (sel α) = 0 := by
      rw [hcomb, hcQ]; funext ⟨⟨t, _⟩, _⟩; fin_cases t <;> rfl
    exact funext ((Fintype.linearIndependent_iff.mp hsel_ind) c hsum0)
  -- Stage 2: solution `(P'', Q'')` with identity diagonal blocks.
  let Q0 : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ :=
    blockDiag fun i => diagBlock (matF f) i * (diagBlock (matE f) i)⁻¹
  let Z0 : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ := matF f - Q0 * matE f
  have hQ0_supp : IsSupported M.B Q0 := fun i j hnot a b => by
    have hij : i ≠ j := fun h => hnot (h ▸ M.compat.2.1 i)
    simp [Q0, blockDiag, hij]
  have hZ0_mem : Z0 ∈ spaceZ M r := by
    intro i j hnot a b
    by_cases hij : i = j
    · subst hij
      have hdiag : diagBlock Z0 i = 0 := by
        dsimp only [Z0]
        change diagBlock (matF f) i - diagBlock (Q0 * matE f) i = 0
        rw [diagBlock_blockDiag_mul, mul_assoc,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hEii i)),
          mul_one, sub_self]
      exact congrFun (congrFun hdiag a) b
    · have hnotB : ¬ M.B i j := fun hB => hnot ⟨mem_relC_of_right M.compat.1 hB, hij⟩
      have hnotA : ¬ M.A i j := fun hA => hnot ⟨mem_relC_of_left M.compat.2.1 hA, hij⟩
      have hF0 : matF f (i, a) (j, b) = 0 := matF_supported f i j hnotB a b
      have hQE0 : (Q0 * matE f) (i, a) (j, b) = 0 :=
        isSupported_blockDiag_mul _ (matE_supported f) i j hnotA a b
      simp [Z0, hF0, hQE0]
  obtain ⟨⟨⟨X0, Y0⟩, hXY0⟩, hphi0⟩ := hsurj ⟨-Z0, Submodule.neg_mem _ hZ0_mem⟩
  let P'' : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ := 1 + X0
  let Q'' : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ := Q0 + Y0
  have hP''_supp : IsSupported M.A P'' :=
    isSupported_add (fun i j hnot a b => by
      have hij : i ≠ j := fun h => hnot (h ▸ M.compat.1 i)
      simp [hij])
      (isSupported_mono (fun _ _ h => h.1) hXY0.1)
  have hQ''_supp : IsSupported M.B Q'' :=
    isSupported_add hQ0_supp (isSupported_mono (fun _ _ h => h.1) hXY0.2)
  have hP''_diag : ∀ i : Fin n, diagBlock P'' i = 1 := fun i => by
    ext a b
    have hX0 : X0 (i, a) (i, b) = 0 := hXY0.1 i i (fun h => h.2 rfl) a b
    simp [P'', diagBlock, Matrix.one_apply, hX0]
  have hPQ''_eq : P'' * matF f = Q'' * matE f := by
    have hval : X0 * matF f - Y0 * matE f = -(matF f - Q0 * matE f) := congrArg Subtype.val hphi0
    dsimp only [P'', Q'']
    rw [add_mul, one_mul, add_mul]
    have : matF f + X0 * matF f - (Q0 * matE f + Y0 * matE f) =
        (X0 * matF f - Y0 * matE f) + (matF f - Q0 * matE f) := by abel
    apply sub_eq_zero.mp; rw [this, hval, neg_add_cancel]
  -- Stage 3: convex combination `Pt(t)` and block-diagonal normalization `Ψ`.
  let Pt (R : Type) [CommRing R] (φ : ℂ →+* R) (t : R) :
      Matrix (Fin n × Fin r) (Fin n × Fin r) R :=
    (1 - t) • P'.map φ + t • P''.map φ
  let polyAll : Polynomial ℂ :=
    (Pt (Polynomial ℂ) Polynomial.C Polynomial.X).det *
      ∏ i : Fin n, (diagBlock (Pt (Polynomial ℂ) Polynomial.C Polynomial.X) i).det
  have hPt_eval : ∀ t : ℂ,
      (Pt (Polynomial ℂ) Polynomial.C Polynomial.X).map (Polynomial.evalRingHom t) =
        Pt ℂ (RingHom.id ℂ) t := fun t => by
    ext p q; simp [Pt]; ring
  have hpoly_ne : polyAll ≠ 0 := by
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    · intro h0
      have hev : Polynomial.eval 0 (Pt (Polynomial ℂ) Polynomial.C Polynomial.X).det =
          (Pt ℂ (RingHom.id ℂ) 0).det := by
        change Polynomial.evalRingHom 0 (Pt (Polynomial ℂ) Polynomial.C Polynomial.X).det = _
        rw [RingHom.map_det]
        congr 1; exact hPt_eval 0
      rw [h0, Polynomial.eval_zero] at hev
      simp [Pt] at hev
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hP'_unit).ne_zero hev.symm
    · intro h0
      have hev : Polynomial.eval 1 (diagBlock (Pt (Polynomial ℂ) Polynomial.C Polynomial.X) i).det =
          (diagBlock (Pt ℂ (RingHom.id ℂ) 1) i).det := by
        change Polynomial.evalRingHom 1
          (diagBlock (Pt (Polynomial ℂ) Polynomial.C Polynomial.X) i).det = _
        rw [RingHom.map_det]
        congr 1; ext a b; simp [RingHom.mapMatrix_apply, diagBlock, Pt]
      rw [h0, Polynomial.eval_zero] at hev
      have h1 : diagBlock (Pt ℂ (RingHom.id ℂ) 1) i = 1 := by simp [Pt, hP''_diag i]
      rw [h1, Matrix.det_one] at hev
      exact one_ne_zero hev.symm
  obtain ⟨t, ht⟩ : ∃ t : ℂ, Polynomial.eval t polyAll ≠ 0 := by
    by_contra hall; push Not at hall
    exact hpoly_ne (Polynomial.funext fun t => by rw [hall t, Polynomial.eval_zero])
  let P_t := Pt ℂ (RingHom.id ℂ) t
  let Q_t : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ := (1 - t) • Q' + t • Q''
  have hPt_eval_det : P_t.det ≠ 0 := by
    have h1 : Polynomial.eval t (Pt (Polynomial ℂ) Polynomial.C Polynomial.X).det ≠ 0 := by
      dsimp only [polyAll] at ht; rw [Polynomial.eval_mul] at ht; exact left_ne_zero_of_mul ht
    have h2 : Polynomial.eval t (Pt (Polynomial ℂ) Polynomial.C Polynomial.X).det = P_t.det := by
      change Polynomial.evalRingHom t (Pt (Polynomial ℂ) Polynomial.C Polynomial.X).det = _
      rw [RingHom.map_det]
      congr 1; exact hPt_eval t
    rwa [← h2]
  have hPt_diag_det : ∀ i : Fin n, (diagBlock P_t i).det ≠ 0 := fun i => by
    have h1 : Polynomial.eval t
        (diagBlock (Pt (Polynomial ℂ) Polynomial.C Polynomial.X) i).det ≠ 0 := by
      dsimp only [polyAll] at ht; rw [Polynomial.eval_mul, Polynomial.eval_prod] at ht
      exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) i (Finset.mem_univ i)
    have h2 : Polynomial.eval t
        (diagBlock (Pt (Polynomial ℂ) Polynomial.C Polynomial.X) i).det = (diagBlock P_t i).det := by
      change Polynomial.evalRingHom t
        (diagBlock (Pt (Polynomial ℂ) Polynomial.C Polynomial.X) i).det = _
      rw [RingHom.map_det]
      congr 1; ext a b; simp [RingHom.mapMatrix_apply, diagBlock, P_t, Pt]; ring
    rwa [← h2]
  let Ψ : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ := blockDiag fun i => (diagBlock P_t i)⁻¹
  have hΨ_unit : IsUnit Ψ := by
    have hinv_eq : Ψ * blockDiag (fun i => diagBlock P_t i) = 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · have h1 := congrFun (congrFun
            (Matrix.nonsing_inv_mul (diagBlock P_t i) (hPt_diag_det i).isUnit) a) b
          simpa [Ψ, blockDiag, Matrix.mul_apply, Matrix.one_apply] using h1
        · intro k _ hki; simp [Ψ, blockDiag, hki.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have h0 : ∑ k : Fin n, ∑ c : Fin r,
            Ψ (i, a) (k, c) * blockDiag (fun l => diagBlock P_t l) (k, c) (j, b) = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => by
            by_cases hik : i = k
            · subst hik; simp [blockDiag, hij]
            · simp [Ψ, blockDiag, hik]
        simpa [Matrix.one_apply, hij] using h0
    have hdet := congrArg Matrix.det hinv_eq
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_exists_inv.mpr ⟨_, hdet⟩)
  have hPt_unit : IsUnit P_t := (Matrix.isUnit_iff_isUnit_det _).mpr hPt_eval_det.isUnit
  have hPt_supp : IsSupported M.A P_t :=
    isSupported_add (isSupported_smul _ hPQ'_supp.1) (isSupported_smul _ hP''_supp)
  have hQt_supp : IsSupported M.B Q_t :=
    isSupported_add (isSupported_smul _ hPQ'_supp.2) (isSupported_smul _ hQ''_supp)
  have hPtQt_eq : P_t * matF f = Q_t * matE f := by
    dsimp only [P_t, Pt, Q_t]
    have hmap_id : ∀ M : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ,
        M.map (RingHom.id ℂ) = M := fun _ => by ext p q; rfl
    simp only [hmap_id, add_mul, smul_mul_assoc, hPQ'_eq, hPQ''_eq]
  refine ⟨Ψ * P_t, Ψ * Q_t, isSupported_blockDiag_mul _ hPt_supp,
    isSupported_blockDiag_mul _ hQt_supp, ?_, hΨ_unit.mul hPt_unit, ?_⟩
  · rw [mul_assoc, mul_assoc, hPtQt_eq]
  · intro i
    rw [diagBlock_blockDiag_mul, Matrix.nonsing_inv_mul _ (hPt_diag_det i).isUnit]

end BlockMatrices

/-! ## Section 5: Alternating Symplectic Trace Form & Proof of Theorem 1.3 -/

section SymplecticProof

private abbrev MatC (n r : ℕ) := Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ
private abbrev PairC (n r : ℕ) := MatC n r × MatC n r

/-- Trace-pairing orthogonal complement `ℛ = {R | ∀ Z ∈ 𝒵, tr(RZ) = 0}`. -/
private def spaceR {n : ℕ} (M : MinCounter n) (r : ℕ) : Submodule ℂ (MatC n r) where
  carrier := {R | ∀ Z ∈ spaceZ M r, (R * Z).trace = 0}
  add_mem' ha hb Z hZ := by rw [add_mul, Matrix.trace_add, ha Z hZ, hb Z hZ, add_zero]
  zero_mem' Z _ := by rw [zero_mul, Matrix.trace_zero]
  smul_mem' c R hR Z hZ := by rw [smul_mul_assoc, Matrix.trace_smul, hR Z hZ, smul_zero]

private def singleMat {n r : ℕ} (β α : Fin n × Fin r) : MatC n r :=
  fun x y => if x = β ∧ y = α then 1 else 0

private lemma trace_mul_singleMat {n r : ℕ} (X : MatC n r) (α β : Fin n × Fin r) :
    (X * singleMat β α).trace = X α β := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, singleMat]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · simp
    · intro γ _ hγ; simp [hγ]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro δ _ hδ
    exact Finset.sum_eq_zero fun γ _ => by simp [hδ]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma finrank_spaceR_add_spaceZ {n : ℕ} (M : MinCounter n) (r : ℕ) :
    Module.finrank ℂ (spaceR M r) + Module.finrank ℂ (spaceZ M r) = (n * r) ^ 2 := by
  have hchar : ∀ R : MatC n r, R ∈ spaceR M r ↔
      ∀ p : (Fin n × Fin r) × (Fin n × Fin r),
        relOff (relC M.A M.B) p.2.1 p.1.1 → R p.1 p.2 = 0 := by
    intro R
    constructor
    · intro hR ⟨α, β⟩ hC
      let Z : MatC n r := singleMat β α
      have hZ : Z ∈ spaceZ M r := fun i j hnot a b => by
        dsimp only [Z, singleMat]
        split_ifs with h1
        · exfalso; apply hnot
          have hi : i = β.1 := congrArg Prod.fst h1.1
          have hj : j = α.1 := congrArg Prod.fst h1.2
          rwa [hi, hj]
        · rfl
      have htr := hR Z hZ
      rwa [trace_mul_singleMat] at htr
    · intro hzero Z hZ
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
      by_cases hC : relOff (relC M.A M.B) β.1 α.1
      · rw [hzero (α, β) hC, zero_mul]
      · rw [hZ β.1 α.1 hC β.2 α.2, mul_zero]
  let P (p : (Fin n × Fin r) × (Fin n × Fin r)) : Prop := relOff (relC M.A M.B) p.2.1 p.1.1
  let eR : spaceR M r ≃ₗ[ℂ] ({p // ¬ P p} → ℂ) :=
    { toFun := fun R p => R.1 p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun α β => if h : ¬ P (α, β) then g ⟨(α, β), h⟩ else 0,
        (hchar _).mpr fun p hp => dite_eq_right (not_not.mpr hp)⟩
      left_inv := fun R => by
        apply Subtype.ext; ext α β
        by_cases h : ¬ P (α, β)
        · simp [h]
        · simp [h, (hchar R.1).mp R.2 (α, β) (not_not.mp h)]
      right_inv := fun g => by funext ⟨⟨α, β⟩, h⟩; simp [h] }
  let eZ : spaceZ M r ≃ₗ[ℂ] ({p // P p} → ℂ) :=
    { toFun := fun Z p => Z.1 p.1.2 p.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun β α => if h : P (α, β) then g ⟨(α, β), h⟩ else 0,
        fun i j hnot a b => by simp [P, hnot]⟩
      left_inv := fun Z => by
        apply Subtype.ext; ext β α
        by_cases h : P (α, β)
        · simp [h]
        · simp [h, Z.2 β.1 α.1 h β.2 α.2]
      right_inv := fun g => by funext ⟨⟨α, β⟩, h⟩; simp [h] }
  rw [eR.finrank_eq, eZ.finrank_eq, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, smul_eq_mul, Module.finrank_self, mul_one,
    Finset.card_univ, Fintype.card_subtype_compl]
  have hle : Fintype.card {p // P p} ≤ Fintype.card ((Fin n × Fin r) × (Fin n × Fin r)) :=
    Fintype.card_subtype_le P
  have htot : Fintype.card ((Fin n × Fin r) × (Fin n × Fin r)) = (n * r) ^ 2 := by
    simp [sq]
  omega

/-- Standard alternating symplectic form `ω((X, Y), (X', Y')) = tr(X Y' - Y X')`. -/
private def sympForm (n r : ℕ) : PairC n r →ₗ[ℂ] PairC n r →ₗ[ℂ] ℂ where
  toFun z :=
    { toFun := fun z' => (z.1 * z'.2 - z.2 * z'.1).trace
      map_add' := fun a b => by
        change (z.1 * (a.2 + b.2) - z.2 * (a.1 + b.1)).trace = _
        rw [mul_add, mul_add, show z.1 * a.2 + z.1 * b.2 - (z.2 * a.1 + z.2 * b.1) =
          (z.1 * a.2 - z.2 * a.1) + (z.1 * b.2 - z.2 * b.1) by abel, Matrix.trace_add]
      map_smul' := fun c a => by
        change (z.1 * (c • a.2) - z.2 * (c • a.1)).trace = _
        rw [mul_smul_comm, mul_smul_comm, ← smul_sub, Matrix.trace_smul, RingHom.id_apply] }
  map_add' a b := by
    apply LinearMap.ext; intro z'
    change ((a.1 + b.1) * z'.2 - (a.2 + b.2) * z'.1).trace = _
    rw [add_mul, add_mul, show a.1 * z'.2 + b.1 * z'.2 - (a.2 * z'.1 + b.2 * z'.1) =
      (a.1 * z'.2 - a.2 * z'.1) + (b.1 * z'.2 - b.2 * z'.1) by abel, Matrix.trace_add]
    rfl
  map_smul' c a := by
    apply LinearMap.ext; intro z'
    change ((c • a.1) * z'.2 - (c • a.2) * z'.1).trace = _
    rw [smul_mul_assoc, smul_mul_assoc, ← smul_sub, Matrix.trace_smul, RingHom.id_apply]
    rfl

private lemma sympForm_skew {n r : ℕ} (z z' : PairC n r) :
    sympForm n r z z' = -sympForm n r z' z := by
  dsimp only [sympForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm z.1 z'.2,
    Matrix.trace_mul_comm z.2 z'.1]
  ring

private lemma sympForm_nondeg {n r : ℕ} {z : PairC n r}
    (h : ∀ z' : PairC n r, sympForm n r z z' = 0) : z = 0 := by
  have htr0 : ∀ X : MatC n r, (∀ Y : MatC n r, (X * Y).trace = 0) → X = 0 := by
    intro X hX; ext α β
    have hval := hX (singleMat β α)
    rwa [trace_mul_singleMat] at hval
  apply Prod.ext
  · exact htr0 z.1 fun Y => by simpa [sympForm] using h (0, Y)
  · exact htr0 z.2 fun X => by
      have := h (X, 0); simp [sympForm] at this; exact this

/-- Symplectic orthogonal complement `W⊥`. -/
private def sympOrth {n r : ℕ} (W : Submodule ℂ (PairC n r)) : Submodule ℂ (PairC n r) where
  carrier := {z | ∀ z' ∈ W, sympForm n r z z' = 0}
  add_mem' ha hb z' hz' := by rw [map_add, LinearMap.add_apply, ha z' hz', hb z' hz', add_zero]
  zero_mem' z' _ := by rw [map_zero, LinearMap.zero_apply]
  smul_mem' c z hz z' hz' := by rw [map_smul, LinearMap.smul_apply, hz z' hz', smul_zero]

/-- Restriction of `ω` to `W` as a map `W →ₗ[ℂ] Dual W`. -/
private def restrictSymp {n r : ℕ} (W : Submodule ℂ (PairC n r)) :
    W →ₗ[ℂ] Module.Dual ℂ W :=
  W.subtype.dualMap.comp ((sympForm n r).comp W.subtype)

/-- Symplectic rank `rk(W) = dim range (restrictSymp W)`. -/
private noncomputable def sympRank {n r : ℕ} (W : Submodule ℂ (PairC n r)) : ℕ :=
  Module.finrank ℂ (LinearMap.range (restrictSymp W))

/-- Lemma 5.1(i): `rk(W) + dim(W ∩ W⊥) = dim W`. -/
private lemma sympRank_add_finrank_inf_orth {n r : ℕ} (W : Submodule ℂ (PairC n r)) :
    sympRank W + Module.finrank ℂ (W ⊓ sympOrth W : Submodule ℂ (PairC n r)) =
      Module.finrank ℂ W := by
  have hker : Module.finrank ℂ (LinearMap.ker (restrictSymp W)) =
      Module.finrank ℂ (W ⊓ sympOrth W : Submodule ℂ (PairC n r)) := by
    let e : LinearMap.ker (restrictSymp W) ≃ₗ[ℂ] (W ⊓ sympOrth W : Submodule ℂ (PairC n r)) :=
      { toFun := fun w => ⟨w.1.1, w.1.2, fun z' hz' => by
          have := LinearMap.congr_fun w.2 ⟨z', hz'⟩
          exact this⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨⟨w.1, w.2.1⟩, LinearMap.ext fun z' => w.2.2 z'.1 z'.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [← hker]
  exact LinearMap.finrank_range_add_finrank_ker (restrictSymp W)

/-- Lemma 5.1(ii): `dim W⊥ + dim W = 2 (nr)²` and `(W⊥)⊥ = W`. -/
private lemma finrank_sympOrth_add {n r : ℕ} (W : Submodule ℂ (PairC n r)) :
    Module.finrank ℂ (sympOrth W) + Module.finrank ℂ W = 2 * (n * r) ^ 2 := by
  have hpair_dim : Module.finrank ℂ (PairC n r) = 2 * (n * r) ^ 2 := by
    rw [Module.finrank_prod]
    have hmat : Module.finrank ℂ (MatC n r) = (n * r) ^ 2 := by
      rw [show Module.finrank ℂ (MatC n r) =
        Module.finrank ℂ (Fin n × Fin r → Fin n × Fin r → ℂ) from rfl,
        Module.finrank_pi_fintype]
      simp [sq]
    rw [hmat]; ring
  have hfull_surj : Function.Surjective (sympForm n r) := by
    have hinj : Function.Injective (sympForm n r) := fun a b hab =>
      sub_eq_zero.mp (sympForm_nondeg fun z' => by
        rw [map_sub, LinearMap.sub_apply, hab, sub_self])
    have hdim_eq : Module.finrank ℂ (PairC n r) = Module.finrank ℂ (Module.Dual ℂ (PairC n r)) :=
      (Subspace.dual_finrank_eq (K := ℂ) (V := PairC n r)).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj
  have hres_surj : Function.Surjective W.subtype.dualMap := by
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
    let ret : PairC n r →ₗ[ℂ] W := Submodule.projectionOnto W C hC
    have hret : ret.comp W.subtype = LinearMap.id :=
      LinearMap.ext fun w => Submodule.projectionOnto_apply_left hC w
    intro φ
    refine ⟨φ.comp ret, LinearMap.ext fun w => ?_⟩
    change φ (ret w.1) = φ w
    congr 1; exact LinearMap.congr_fun hret w
  let ψ : PairC n r →ₗ[ℂ] Module.Dual ℂ W := W.subtype.dualMap.comp (sympForm n r)
  have hψ_surj : Function.Surjective ψ := hres_surj.comp hfull_surj
  have hker_eq : LinearMap.ker ψ = sympOrth W := by
    ext z; simp only [LinearMap.mem_ker, sympOrth, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    exact ⟨fun h z' hz' => LinearMap.congr_fun h ⟨z', hz'⟩,
      fun h => LinearMap.ext fun z' => h z'.1 z'.2⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq,
    hker_eq, hpair_dim, add_comm] at hrn
  exact hrn

private lemma sympOrth_sympOrth {n r : ℕ} (W : Submodule ℂ (PairC n r)) :
    sympOrth (sympOrth W) = W := by
  have hle : W ≤ sympOrth (sympOrth W) := fun z hz z' hz' => by
    rw [sympForm_skew, hz' z hz, neg_zero]
  have h1 := finrank_sympOrth_add W
  have h2 := finrank_sympOrth_add (sympOrth W)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma finrank_map_eq_of_inj {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] {f : U →ₗ[ℂ] V} (hf : Function.Injective f) (S : Submodule ℂ U) :
    Module.finrank ℂ (S.map f) = Module.finrank ℂ S :=
  (Submodule.equivMapOfInjective f hf S).symm.finrank_eq

/-- Lemma 5.1(iii): `W' ≤ W → rk(W') ≤ rk(W)`. -/
private lemma sympRank_mono {n r : ℕ} {W' W : Submodule ℂ (PairC n r)} (h : W' ≤ W) :
    sympRank W' ≤ sympRank W := by
  let inc : W' →ₗ[ℂ] W := Submodule.inclusion h
  have hfac : restrictSymp W' = inc.dualMap.comp ((restrictSymp W).comp inc) :=
    LinearMap.ext fun x => LinearMap.ext fun y => rfl
  dsimp only [sympRank]
  rw [hfac]
  calc Module.finrank ℂ (LinearMap.range (inc.dualMap.comp ((restrictSymp W).comp inc)))
      ≤ Module.finrank ℂ (LinearMap.range ((restrictSymp W).comp inc)) := by
        have hrg : LinearMap.range (inc.dualMap.comp ((restrictSymp W).comp inc)) =
            (LinearMap.range ((restrictSymp W).comp inc)).map inc.dualMap :=
          LinearMap.range_comp _ _
        rw [hrg]; exact Submodule.finrank_map_le _ _
    _ ≤ Module.finrank ℂ (LinearMap.range (restrictSymp W)) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

/-- Lemma 5.1(iv): pullback rank equals `sympRank (range g)`. -/
private lemma finrank_pullback_symp {n r : ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (g : U →ₗ[ℂ] PairC n r) :
    Module.finrank ℂ (LinearMap.range (g.dualMap.comp ((sympForm n r).comp g))) =
      sympRank (LinearMap.range g) := by
  let gR : U →ₗ[ℂ] LinearMap.range g := g.rangeRestrict
  have hgR_surj : Function.Surjective gR := fun y =>
    ⟨y.2.choose, Subtype.ext y.2.choose_spec⟩
  have hfac : g.dualMap.comp ((sympForm n r).comp g) =
      gR.dualMap.comp ((restrictSymp (LinearMap.range g)).comp gR) :=
    LinearMap.ext fun u => LinearMap.ext fun u' => rfl
  have hdual_inj : Function.Injective gR.dualMap := fun φ ψ h => LinearMap.ext fun w => by
    obtain ⟨u, rfl⟩ := hgR_surj w
    exact LinearMap.congr_fun h u
  rw [hfac]
  have hrg1 : LinearMap.range (gR.dualMap.comp ((restrictSymp (LinearMap.range g)).comp gR)) =
      (LinearMap.range ((restrictSymp (LinearMap.range g)).comp gR)).map gR.dualMap :=
    LinearMap.range_comp _ _
  have hrg2 : LinearMap.range ((restrictSymp (LinearMap.range g)).comp gR) =
      LinearMap.range (restrictSymp (LinearMap.range g)) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hgR_surj)
  rw [hrg1, hrg2]
  exact finrank_map_eq_of_inj hdual_inj _

/-- Lemma 5.1(v): if `W = W₁ ⊔ W₂` and `W₂ ≤ W⊥`, then `rk(W) = rk(W₁)`. -/
private lemma sympRank_sup_of_le_orth {n r : ℕ}
    {W₁ W₂ : Submodule ℂ (PairC n r)} (h2 : W₂ ≤ sympOrth (W₁ ⊔ W₂)) :
    sympRank (W₁ ⊔ W₂) = sympRank W₁ := by
  let g : (W₁ × W₂) →ₗ[ℂ] PairC n r := W₁.subtype.coprod W₂.subtype
  have hrg : LinearMap.range g = W₁ ⊔ W₂ := by
    apply le_antisymm
    · rintro _ ⟨⟨x₁, x₂⟩, rfl⟩
      exact Submodule.add_mem _ (Submodule.mem_sup_left x₁.2) (Submodule.mem_sup_right x₂.2)
    · intro z hz
      rcases Submodule.mem_sup.mp hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      exact ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), rfl⟩
  rw [← hrg, ← finrank_pullback_symp g]
  have hmap_eq : g.dualMap.comp ((sympForm n r).comp g) =
      (LinearMap.fst ℂ W₁ W₂).dualMap.comp ((restrictSymp W₁).comp (LinearMap.fst ℂ W₁ W₂)) := by
    apply LinearMap.ext; rintro ⟨x₁, x₂⟩
    apply LinearMap.ext; rintro ⟨y₁, y₂⟩
    change sympForm n r (x₁.1 + x₂.1) (y₁.1 + y₂.1) = sympForm n r x₁.1 y₁.1
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    have h1 : sympForm n r x₁.1 y₂.1 = 0 := by
      rw [sympForm_skew, h2 y₂.2 x₁.1 (Submodule.mem_sup_left x₁.2), neg_zero]
    have h2' : sympForm n r x₂.1 y₁.1 = 0 := h2 x₂.2 y₁.1 (Submodule.mem_sup_left y₁.2)
    have h3 : sympForm n r x₂.1 y₂.1 = 0 := h2 x₂.2 y₂.1 (Submodule.mem_sup_right y₂.2)
    rw [h1, h2', h3]; ring
  rw [hmap_eq]
  have hfst_surj : Function.Surjective (LinearMap.fst ℂ W₁ W₂) := fun x => ⟨(x, 0), rfl⟩
  have hdual_inj : Function.Injective (LinearMap.fst ℂ W₁ W₂).dualMap := fun φ ψ h =>
    LinearMap.ext fun x => LinearMap.congr_fun h (x, 0)
  rw [LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hfst_surj)]
  exact finrank_map_eq_of_inj hdual_inj _

/-- Bilinear form `Ω_{P, Q}(R, R') = tr(R P R' Q - R Q R' P)` on `spaceR`. -/
private def omegaForm {n : ℕ} (M : MinCounter n) (r : ℕ)
    (P Q : MatC n r) : spaceR M r →ₗ[ℂ] spaceR M r →ₗ[ℂ] ℂ where
  toFun R :=
    { toFun := fun R' => (R.1 * P * R'.1 * Q - R.1 * Q * R'.1 * P).trace
      map_add' := fun a b => by
        change (R.1 * P * (a.1 + b.1) * Q - R.1 * Q * (a.1 + b.1) * P).trace = _
        simp only [mul_add, add_mul, Matrix.trace_sub, Matrix.trace_add]; ring
      map_smul' := fun c a => by
        change (R.1 * P * (c • a.1) * Q - R.1 * Q * (c • a.1) * P).trace = _
        simp only [mul_smul_comm, smul_mul_assoc, Matrix.trace_sub, Matrix.trace_smul,
          RingHom.id_apply, smul_eq_mul]; ring }
  map_add' a b := by
    apply LinearMap.ext; intro R'
    change ((a.1 + b.1) * P * R'.1 * Q - (a.1 + b.1) * Q * R'.1 * P).trace =
      (a.1 * P * R'.1 * Q - a.1 * Q * R'.1 * P).trace +
      (b.1 * P * R'.1 * Q - b.1 * Q * R'.1 * P).trace
    simp only [add_mul, Matrix.trace_sub, Matrix.trace_add]; ring
  map_smul' c a := by
    apply LinearMap.ext; intro R'
    change ((c • a.1) * P * R'.1 * Q - (c • a.1) * Q * R'.1 * P).trace =
      c * (a.1 * P * R'.1 * Q - a.1 * Q * R'.1 * P).trace
    simp only [smul_mul_assoc, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]; ring

private noncomputable def omegaRank {n : ℕ} (M : MinCounter n) (r : ℕ)
    (P Q : MatC n r) : ℕ :=
  Module.finrank ℂ (LinearMap.range (omegaForm M r P Q))

/-- Lemma 5.2 (left action): `rk {(RP, RQ) : R ∈ ℛ} = rank Ω_{P, Q}`. -/
private lemma sympRank_leftMul {n : ℕ} (M : MinCounter n) (r : ℕ) (P Q : MatC n r) :
    let g : spaceR M r →ₗ[ℂ] PairC n r :=
      { toFun := fun R => (R.1 * P, R.1 * Q)
        map_add' := fun a b => Prod.ext (add_mul a.1 b.1 P) (add_mul a.1 b.1 Q)
        map_smul' := fun c a => Prod.ext (smul_mul_assoc c a.1 P) (smul_mul_assoc c a.1 Q) }
    sympRank (LinearMap.range g) = omegaRank M r P Q := by
  intro g
  rw [← finrank_pullback_symp g]
  have heq : g.dualMap.comp ((sympForm n r).comp g) = omegaForm M r P Q := by
    apply LinearMap.ext; intro R; apply LinearMap.ext; intro R'
    change (R.1 * P * (R'.1 * Q) - R.1 * Q * (R'.1 * P)).trace =
      (R.1 * P * R'.1 * Q - R.1 * Q * R'.1 * P).trace
    simp only [mul_assoc]
  rw [heq]; rfl

/-- Lemma 5.2 (right action): `rk {(PR, QR) : R ∈ ℛ} = rank Ω_{P, Q}`. -/
private lemma sympRank_rightMul {n : ℕ} (M : MinCounter n) (r : ℕ) (P Q : MatC n r) :
    let g : spaceR M r →ₗ[ℂ] PairC n r :=
      { toFun := fun R => (P * R.1, Q * R.1)
        map_add' := fun a b => Prod.ext (mul_add P a.1 b.1) (mul_add Q a.1 b.1)
        map_smul' := fun c a => Prod.ext (mul_smul_comm c P a.1) (mul_smul_comm c Q a.1) }
    sympRank (LinearMap.range g) = omegaRank M r P Q := by
  intro g
  rw [← finrank_pullback_symp g]
  have hneg : g.dualMap.comp ((sympForm n r).comp g) = -(omegaForm M r P Q) := by
    apply LinearMap.ext; intro R; apply LinearMap.ext; intro R'
    change (P * R.1 * (Q * R'.1) - Q * R.1 * (P * R'.1)).trace =
      -((R.1 * P * R'.1 * Q - R.1 * Q * R'.1 * P).trace)
    rw [Matrix.trace_sub, Matrix.trace_sub,
      show P * R.1 * (Q * R'.1) = P * (R.1 * Q * R'.1) by simp [mul_assoc],
      Matrix.trace_mul_comm P (R.1 * Q * R'.1),
      show Q * R.1 * (P * R'.1) = Q * (R.1 * P * R'.1) by simp [mul_assoc],
      Matrix.trace_mul_comm Q (R.1 * P * R'.1)]
    ring
  rw [hneg, LinearMap.range_neg]; rfl

/-- Generic maximality of `rank Ω_{E, F}` among all supported pairs `(E, F)`. -/
private lemma MinCounter.exists_max_omegaRank_generic {n : ℕ} (M : MinCounter n) (r : ℕ) :
    ∃ ρ : ℕ, (∀ P Q : MatC n r, IsSupported M.A P → IsSupported M.B Q → omegaRank M r P Q ≤ ρ) ∧
      IsGeneric M.A M.B r (fun f => omegaRank M r (matE f) (matF f) = ρ) := by
  let fZero : FreeIdx M.A M.B r → ℂ := 0
  let vals : Finset ℕ := (Finset.range (Module.finrank ℂ (spaceR M r) + 1)).filter fun k =>
    ∃ f : FreeIdx M.A M.B r → ℂ, omegaRank M r (matE f) (matF f) = k
  have hvals_ne : vals.Nonempty := by
    refine ⟨omegaRank M r (matE fZero) (matF fZero),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, fZero, rfl⟩⟩
    have hle : omegaRank M r (matE fZero) (matF fZero) ≤
        Module.finrank ℂ (Module.Dual ℂ (spaceR M r)) :=
      Submodule.finrank_le (LinearMap.range (omegaForm M r (matE fZero) (matF fZero)))
    rw [Subspace.dual_finrank_eq] at hle; omega
  let ρ : ℕ := vals.max' hvals_ne
  have hρ_mem : ρ ∈ vals := Finset.max'_mem vals hvals_ne
  obtain ⟨f₀, hf₀⟩ := (Finset.mem_filter.mp hρ_mem).2
  have hρ_max : ∀ P Q : MatC n r, IsSupported M.A P → IsSupported M.B Q → omegaRank M r P Q ≤ ρ := by
    intro P Q hP hQ
    obtain ⟨f, rfl, rfl⟩ := matE_matF_surj hP hQ
    refine Finset.le_max' vals _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, f, rfl⟩)
    have hle : omegaRank M r (matE f) (matF f) ≤ Module.finrank ℂ (Module.Dual ℂ (spaceR M r)) :=
      Submodule.finrank_le _
    rw [Subspace.dual_finrank_eq] at hle; omega
  refine ⟨ρ, hρ_max, ?_⟩
  let bR := Module.finBasis ℂ (spaceR M r)
  -- Directly define `matOm` over any `ℂ`-algebra `R` via `algebraMap ℂ R`.
  let matOmC : ∀ (R : Type) [CommRing R] [Algebra ℂ R],
      (FreeIdx M.A M.B r → R) →
      Matrix (Fin (Module.finrank ℂ (spaceR M r))) (Fin (Module.finrank ℂ (spaceR M r))) R :=
    fun R _ _ f a c =>
      let Ra := (bR a).1.map (algebraMap ℂ R)
      let Rc := (bR c).1.map (algebraMap ℂ R)
      (Ra * matE f * Rc * matF f - Ra * matF f * Rc * matE f).trace
  have hrank_eq : ∀ f : FreeIdx M.A M.B r → ℂ, (matOmC ℂ f).rank = omegaRank M r (matE f) (matF f) := by
    intro f
    let k := Module.finrank ℂ (spaceR M r)
    have hmat_entry : ∀ a c : Fin k, matOmC ℂ f a c = omegaForm M r (matE f) (matF f) (bR a) (bR c) :=
      fun a c => by simp [matOmC, omegaForm]
    let eDual : Module.Dual ℂ (spaceR M r) ≃ₗ[ℂ] (Fin k → ℂ) :=
      { toFun := fun φ c => φ (bR c)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun g => bR.constr ℂ g
        left_inv := fun φ => bR.ext fun c => by simp
        right_inv := fun g => funext fun c => by simp }
    have hrange_eq : LinearMap.range ((matOmC ℂ f).transpose.mulVecLin) =
        (LinearMap.range (omegaForm M r (matE f) (matF f))).map eDual.toLinearMap := by
      ext v
      simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨omegaForm M r (matE f) (matF f) (∑ a : Fin k, x a • bR a), ⟨_, rfl⟩, ?_⟩
        funext c
        change (omegaForm M r (matE f) (matF f) (∑ a : Fin k, x a • bR a)) (bR c) =
          Matrix.mulVec (matOmC ℂ f)ᵀ x c
        rw [map_sum, LinearMap.sum_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.transpose_apply, hmat_entry, mul_comm]
      · rintro ⟨_, ⟨R, rfl⟩, rfl⟩
        refine ⟨bR.repr R, ?_⟩
        funext c
        change Matrix.mulVec (matOmC ℂ f)ᵀ (bR.repr R) c =
          (omegaForm M r (matE f) (matF f) R) (bR c)
        conv_rhs => rw [← bR.sum_repr R]
        rw [map_sum, LinearMap.sum_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Matrix.transpose_apply, hmat_entry, mul_comm]
    rw [← Matrix.rank_transpose,
      Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)]
    change Module.finrank ℂ (LinearMap.range (matOmC ℂ f).transpose.mulVecLin) = _
    rw [hrange_eq]
    exact finrank_map_eq_of_inj eDual.injective _
  have hrank0 : ρ ≤ (matOmC ℂ f₀).rank := by rw [hrank_eq f₀, hf₀]
  obtain ⟨row, col, hdet0⟩ := exists_det_submatrix_ne_zero_of_rank_ge hrank0
  let p : MvPolynomial (FreeIdx M.A M.B r) ℂ :=
    ((matOmC (MvPolynomial (FreeIdx M.A M.B r) ℂ) MvPolynomial.X).submatrix row col).det
  have hev : ∀ f : FreeIdx M.A M.B r → ℂ, MvPolynomial.eval f p = ((matOmC ℂ f).submatrix row col).det := by
    intro f
    dsimp only [p]
    rw [RingHom.map_det]
    congr 1; ext a c
    have hmap_tr : ∀ (X : Matrix (Fin n × Fin r) (Fin n × Fin r) (MvPolynomial (FreeIdx M.A M.B r) ℂ)),
        MvPolynomial.eval f X.trace = (X.map (MvPolynomial.eval f)).trace := fun X => by
      simp [Matrix.trace, Matrix.diag]
    have hmap_sub : ∀ (X Y : Matrix (Fin n × Fin r) (Fin n × Fin r) (MvPolynomial (FreeIdx M.A M.B r) ℂ)),
        (X - Y).map (MvPolynomial.eval f) = X.map (MvPolynomial.eval f) - Y.map (MvPolynomial.eval f) :=
      fun _ _ => by ext p q; simp
    have hmap_mul : ∀ (X Y : Matrix (Fin n × Fin r) (Fin n × Fin r) (MvPolynomial (FreeIdx M.A M.B r) ℂ)),
        (X * Y).map (MvPolynomial.eval f) = X.map (MvPolynomial.eval f) * Y.map (MvPolynomial.eval f) :=
      fun _ _ => by ext p q; simp [Matrix.mul_apply]
    have hE_ev : (matE (MvPolynomial.X : FreeIdx M.A M.B r → MvPolynomial _ ℂ)).map
        (MvPolynomial.eval f) = matE f := by
      ext x y; simp [matE, matG]; split_ifs <;> simp
    have hF_ev : (matF (MvPolynomial.X : FreeIdx M.A M.B r → MvPolynomial _ ℂ)).map
        (MvPolynomial.eval f) = matF f := by
      ext x y; simp [matF, matG]; split_ifs <;> simp
    have hR_ev : ∀ i, (((bR i).1.map (algebraMap ℂ (MvPolynomial (FreeIdx M.A M.B r) ℂ))).map
        (MvPolynomial.eval f)) = (bR i).1 := fun i => by ext x y; simp
    change MvPolynomial.eval f
      ((matOmC (MvPolynomial (FreeIdx M.A M.B r) ℂ) MvPolynomial.X) (row a) (col c)) =
      matOmC ℂ f (row a) (col c)
    dsimp only [matOmC]
    rw [hmap_tr, hmap_sub]
    simp only [hmap_mul, hE_ev, hF_ev, hR_ev]
    have hC_id : ∀ i, (bR i).1.map (algebraMap ℂ ℂ) = (bR i).1 := fun i => by ext x y; simp
    simp only [hC_id]
  have hp_ne : p ≠ 0 := fun h0 => hdet0 (by rw [← hev f₀, h0, map_zero])
  refine ⟨p, hp_ne, fun f hf => ?_⟩
  have hge : ρ ≤ omegaRank M r (matE f) (matF f) := by
    rw [← hrank_eq f]
    exact rank_ge_of_det_submatrix_ne_zero (hev f ▸ hf)
  exact le_antisymm (hρ_max (matE f) (matF f) (matE_supported f) (matF_supported f)) hge

/-- Lemma 5.3: if `(P, Q)` is a normalized solution and `(X, Y) ∈ ker Φ`, then `X P⁻¹ ∈ ℛ`. -/
private lemma MinCounter.mem_spaceR_of_mem_ker_phi {n : ℕ} (M : MinCounter n) (r : ℕ)
    (ρ : ℕ) (f : FreeIdx M.A M.B r → ℂ)
    (hρ_max : ∀ P Q : MatC n r, IsSupported M.A P → IsSupported M.B Q → omegaRank M r P Q ≤ ρ)
    (hρ_eq : omegaRank M r (matE f) (matF f) = ρ)
    (hdimKer : Module.finrank ℂ (LinearMap.ker (mapPhi M r f)) + Module.finrank ℂ (spaceZ M r) =
      Module.finrank ℂ (spaceX M r))
    {P Q : MatC n r} (hnorm : IsNormalised M r f P Q)
    {p : spaceX M r} (hp : p ∈ LinearMap.ker (mapPhi M r f)) :
    p.1.1 * P⁻¹ ∈ spaceR M r := by
  let gY : spaceR M r →ₗ[ℂ] PairC n r :=
    { toFun := fun R => (R.1 * P, R.1 * Q)
      map_add' := fun a b => Prod.ext (add_mul a.1 b.1 P) (add_mul a.1 b.1 Q)
      map_smul' := fun c a => Prod.ext (smul_mul_assoc c a.1 P) (smul_mul_assoc c a.1 Q) }
  let gW' : spaceR M r →ₗ[ℂ] PairC n r :=
    { toFun := fun R => (matE f * R.1, matF f * R.1)
      map_add' := fun a b => Prod.ext (mul_add _ a.1 b.1) (mul_add _ a.1 b.1)
      map_smul' := fun c a => Prod.ext (mul_smul_comm c _ a.1) (mul_smul_comm c _ a.1) }
  let Ysub : Submodule ℂ (PairC n r) := LinearMap.range gY
  let Wsub : Submodule ℂ (PairC n r) := spaceX M r ⊔ Ysub
  let W'sub : Submodule ℂ (PairC n r) := LinearMap.range gW'
  have hoffC : ∀ i : Fin n, ¬ relOff (relC M.A M.B) i i := fun _ h => h.2 rfl
  -- Orthogonality 1: `𝒳 ⊆ W⊥`
  have hX_orth : spaceX M r ≤ sympOrth Wsub := by
    intro ⟨X, Y⟩ hXY z hz
    rcases Submodule.mem_sup.mp hz with ⟨⟨X', Y'⟩, hX'Y', w, hw, rfl⟩
    rw [map_add]
    have h1 : sympForm n r (X, Y) (X', Y') = 0 := by
      dsimp only [sympForm, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.trace_sub,
        trace_eq_zero_of_isSupported_off hoffC
          (isSupported_mono (fun _ _ h => relOff_C_of_offA_B M.compat
            (let ⟨j, h1, h2⟩ := h; ⟨j, h1, h2.1⟩)) (isSupported_mul hXY.1 hX'Y'.2)),
        trace_eq_zero_of_isSupported_off hoffC
          (isSupported_mono (fun _ _ h => relOff_C_of_offB_A M.compat
            (let ⟨j, h1, h2⟩ := h; ⟨j, h1, h2.1⟩)) (isSupported_mul hXY.2 hX'Y'.1)),
        sub_self]
    have h2 : sympForm n r (X, Y) w = 0 := by
      rcases hw with ⟨R, rfl⟩
      rw [sympForm_skew]
      change -((R.1 * P * Y - R.1 * Q * X).trace) = 0
      rw [show R.1 * P * Y - R.1 * Q * X = R.1 * (P * Y - Q * X) by
        rw [mul_sub, mul_assoc, mul_assoc]]
      have hPYQX : P * Y - Q * X ∈ spaceZ M r :=
        isSupported_sub
          (isSupported_mono (fun _ _ h => relOff_C_of_A_offB M.compat h)
            (isSupported_mul hnorm.1 hXY.2))
          (isSupported_mono (fun _ _ h => relOff_C_of_B_offA M.compat h)
            (isSupported_mul hnorm.2.1 hXY.1))
      rw [R.2 _ hPYQX, neg_zero]
    rw [h1, h2, add_zero]
  -- Orthogonality 2: `W' ⊆ W⊥`
  have hW'_orth : W'sub ≤ sympOrth Wsub := by
    rintro _ ⟨R, rfl⟩ z hz
    rcases Submodule.mem_sup.mp hz with ⟨⟨X, Y⟩, hXY, w, hw, rfl⟩
    rw [map_add]
    have h1 : sympForm n r (matE f * R.1, matF f * R.1) (X, Y) = 0 := by
      rw [sympForm_skew]
      change -((X * (matF f * R.1) - Y * (matE f * R.1)).trace) = 0
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, Matrix.trace_mul_comm _ R.1]
      have hmem : X * matF f - Y * matE f ∈ spaceZ M r := (mapPhi M r f ⟨(X, Y), hXY⟩).2
      rw [R.2 _ hmem, neg_zero]
    have h2 : sympForm n r (matE f * R.1, matF f * R.1) w = 0 := by
      rcases hw with ⟨R', rfl⟩
      rw [sympForm_skew]
      change -((R'.1 * P * (matF f * R.1) - R'.1 * Q * (matE f * R.1)).trace) = 0
      rw [show R'.1 * P * (matF f * R.1) - R'.1 * Q * (matE f * R.1) =
        R'.1 * (P * matF f - Q * matE f) * R.1 by simp [mul_sub, sub_mul, mul_assoc],
        hnorm.2.2.1, sub_self, mul_zero, zero_mul, Matrix.trace_zero, neg_zero]
    rw [show gW' R = (matE f * R.1, matF f * R.1) from rfl, h1, h2, add_zero]
  -- Comparison of ranks
  have hrk_W : sympRank Wsub ≤ ρ := by
    have hcomm : Wsub = Ysub ⊔ spaceX M r := sup_comm _ _
    rw [hcomm, sympRank_sup_of_le_orth (hcomm ▸ hX_orth), sympRank_leftMul]
    exact hρ_max P Q hnorm.1 hnorm.2.1
  have hrk_orth : ρ ≤ sympRank (sympOrth Wsub) := by
    rw [← hρ_eq, ← sympRank_rightMul M r (matE f) (matF f)]
    exact sympRank_mono hW'_orth
  have hdim_W : Module.finrank ℂ Wsub ≤ (n * r) ^ 2 := by
    have h1 := sympRank_add_finrank_inf_orth Wsub
    have h2 := sympRank_add_finrank_inf_orth (sympOrth Wsub)
    rw [sympOrth_sympOrth, inf_comm] at h2
    have h3 := finrank_sympOrth_add Wsub
    omega
  -- Dimension of `Ysub`
  have hgY_inj : Function.Injective gY := fun R₁ R₂ heq => by
    apply Subtype.ext
    have h1 : R₁.1 * P = R₂.1 * P := congrArg Prod.fst heq
    have h2 := congrArg (· * P⁻¹) h1
    rwa [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hnorm.2.2.2.1), mul_one, mul_one] at h2
  have hdim_Y : Module.finrank ℂ Ysub = Module.finrank ℂ (spaceR M r) :=
    (LinearEquiv.ofInjective gY hgY_inj).finrank_eq.symm
  have hdim_R := finrank_spaceR_add_spaceZ M r
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (spaceX M r) Ysub
  change Module.finrank ℂ Wsub + Module.finrank ℂ (spaceX M r ⊓ Ysub : Submodule ℂ (PairC n r)) =
    Module.finrank ℂ (spaceX M r) + Module.finrank ℂ Ysub at hmod
  have hsub_ker : (spaceX M r ⊓ Ysub : Submodule ℂ (PairC n r)) ≤
      (LinearMap.ker (mapPhi M r f)).map (spaceX M r).subtype := by
    rintro z ⟨hzX, ⟨R, rfl⟩⟩
    refine ⟨⟨gY R, hzX⟩, Subtype.ext ?_, rfl⟩
    change R.1 * P * matF f - R.1 * Q * matE f = 0
    rw [mul_assoc, mul_assoc, ← mul_sub, hnorm.2.2.1, sub_self, mul_zero]
  have hdim_ker_map : Module.finrank ℂ ((LinearMap.ker (mapPhi M r f)).map (spaceX M r).subtype) =
      Module.finrank ℂ (LinearMap.ker (mapPhi M r f)) :=
    Submodule.finrank_map_subtype_eq _ _
  have heq_ker : (spaceX M r ⊓ Ysub : Submodule ℂ (PairC n r)) =
      (LinearMap.ker (mapPhi M r f)).map (spaceX M r).subtype :=
    Submodule.eq_of_le_of_finrank_eq hsub_ker (by
      have hle : Module.finrank ℂ (spaceX M r ⊓ Ysub : Submodule ℂ (PairC n r)) ≤
          Module.finrank ℂ (LinearMap.ker (mapPhi M r f)) :=
        hdim_ker_map ▸ Submodule.finrank_mono hsub_ker
      rw [hdim_ker_map]
      omega)
  have hp_mem : p.1 ∈ (spaceX M r ⊓ Ysub : Submodule ℂ (PairC n r)) := by
    rw [heq_ker]; exact ⟨p, hp, rfl⟩
  rcases hp_mem.2 with ⟨R, hR⟩
  have hRP : R.1 * P = p.1.1 := congrArg Prod.fst hR
  have hR_eq : p.1.1 * P⁻¹ = R.1 := by
    rw [← hRP, mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hnorm.2.2.2.1), mul_one]
  rw [hR_eq]; exact R.2

/-- Section 5.4: no minimal counterexample can exist. -/
private lemma MinCounter.false_elim {n : ℕ} (M : MinCounter n) : False := by
  obtain ⟨r, hr_pos, hgDep⟩ := M.exists_r_generic_depSpace_le
  obtain ⟨ρ, hρ_max, hgOm⟩ := M.exists_max_omegaRank_generic r
  obtain ⟨f, ⟨⟨hEu, hEii, _, hsurj, hdimKer, hdimL⟩, hdep⟩, hρ_eq⟩ :=
    ((M.generic_lemma_4_1 r).and hgDep |>.and hgOm).exists
  obtain ⟨P₀, Q₀, hnorm₀⟩ := M.exists_normalised_of_props r f hEu hEii hsurj hdimL hdep
  -- Step 1: for every row `α = (i, a)`, construct a nonzero one-row kernel pair `(X_α, Y_α)`.
  have hex_row : ∀ α : Fin n × Fin r,
      ∃ x y : Fin n × Fin r → ℂ,
        VecSupported (· ∈ relSet (relOff M.A) α.1) x ∧
        VecSupported (· ∈ relSet (relOff M.B) α.1) y ∧
        Matrix.vecMul x (matF f) - Matrix.vecMul y (matE f) = 0 ∧
        x ≠ 0 := by
    intro ⟨i, a⟩
    let Dom := vecSuppSub (r := r) (relSet (relOff M.A) i) ×
      vecSuppSub (r := r) (relSet (relOff M.B) i)
    let Cod := vecSuppSub (r := r) (relSet (relOff (relC M.A M.B)) i)
    let ψ : Dom →ₗ[ℂ] Cod :=
      { toFun := fun p => ⟨Matrix.vecMul p.1.1 (matF f) - Matrix.vecMul p.2.1 (matE f),
          fun j hnot b => by
            have h1 : Matrix.vecMul p.1.1 (matF f) (j, b) = 0 := by
              simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
              refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
              by_cases hk : k ∈ relSet (relOff M.A) i
              · have hB : ¬ M.B k j := fun hB =>
                  hnot (mem_relSet.mpr (relOff_C_of_offA_B M.compat ⟨k, mem_relSet.mp hk, hB⟩))
                rw [matF_supported f k j hB c b, mul_zero]
              · rw [p.1.2 k hk c, zero_mul]
            have h2 : Matrix.vecMul p.2.1 (matE f) (j, b) = 0 := by
              simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
              refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
              by_cases hk : k ∈ relSet (relOff M.B) i
              · have hA : ¬ M.A k j := fun hA =>
                  hnot (mem_relSet.mpr (relOff_C_of_offB_A M.compat ⟨k, mem_relSet.mp hk, hA⟩))
                rw [matE_supported f k j hA c b, mul_zero]
              · rw [p.2.2 k hk c, zero_mul]
            simp [h1, h2]⟩
        map_add' := fun p q => Subtype.ext (by
          change Matrix.vecMul (p.1.1 + q.1.1) (matF f) - Matrix.vecMul (p.2.1 + q.2.1) (matE f) =
            (Matrix.vecMul p.1.1 (matF f) - Matrix.vecMul p.2.1 (matE f)) +
            (Matrix.vecMul q.1.1 (matF f) - Matrix.vecMul q.2.1 (matE f))
          rw [Matrix.add_vecMul, Matrix.add_vecMul]; abel)
        map_smul' := fun c p => Subtype.ext (by
          change Matrix.vecMul (c • p.1.1) (matF f) - Matrix.vecMul (c • p.2.1) (matE f) =
            c • (Matrix.vecMul p.1.1 (matF f) - Matrix.vecMul p.2.1 (matE f))
          rw [Matrix.smul_vecMul, Matrix.smul_vecMul, smul_sub]) }
    have hdim_gt : Module.finrank ℂ Cod < Module.finrank ℂ Dom := by
      rw [Module.finrank_prod, finrank_vecSupported, finrank_vecSupported, finrank_vecSupported]
      have hcA : (relSet (relOff M.A) i).card + 1 = (relSet M.A i).card := by
        have hEq : relSet M.A i = insert i (relSet (relOff M.A) i) := by
          ext j; simp only [mem_relSet, Finset.mem_insert, relOff]
          exact ⟨fun h => by by_cases hji : j = i; exact Or.inl hji; exact Or.inr ⟨h, Ne.symm hji⟩,
            fun h => h.elim (fun heq => heq ▸ M.compat.1 i) (fun h' => h'.1)⟩
        have hnot : i ∉ relSet (relOff M.A) i := fun h => (mem_relSet.mp h).2 rfl
        rw [hEq, Finset.card_insert_of_notMem hnot]
      have hcB : (relSet (relOff M.B) i).card + 1 = (relSet M.B i).card := by
        have hEq : relSet M.B i = insert i (relSet (relOff M.B) i) := by
          ext j; simp only [mem_relSet, Finset.mem_insert, relOff]
          exact ⟨fun h => by by_cases hji : j = i; exact Or.inl hji; exact Or.inr ⟨h, Ne.symm hji⟩,
            fun h => h.elim (fun heq => heq ▸ M.compat.2.1 i) (fun h' => h'.1)⟩
        have hnot : i ∉ relSet (relOff M.B) i := fun h => (mem_relSet.mp h).2 rfl
        rw [hEq, Finset.card_insert_of_notMem hnot]
      have hcC : (relSet (relOff (relC M.A M.B)) i).card + 1 = (relSet (relC M.A M.B) i).card := by
        have hEq : relSet (relC M.A M.B) i = insert i (relSet (relOff (relC M.A M.B)) i) := by
          ext j; simp only [mem_relSet, Finset.mem_insert, relOff]
          exact ⟨fun h => by by_cases hji : j = i; exact Or.inl hji; exact Or.inr ⟨h, Ne.symm hji⟩,
            fun h => h.elim (fun heq => heq ▸ relC_refl M.compat i) (fun h' => h'.1)⟩
        have hnot : i ∉ relSet (relOff (relC M.A M.B)) i := fun h => (mem_relSet.mp h).2 rfl
        rw [hEq, Finset.card_insert_of_notMem hnot]
      have hbad := M.bad i
      nlinarith
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker ψ) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      have hle : Module.finrank ℂ (LinearMap.range ψ) ≤ Module.finrank ℂ Cod :=
        Submodule.finrank_le _
      omega
    have hne_bot : LinearMap.ker ψ ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hker_pos; omega
    obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hmem, hne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hxy0 : Matrix.vecMul x (matF f) - Matrix.vecMul y (matE f) = 0 := congrArg Subtype.val hmem
    have hx_ne : x ≠ 0 := fun hx0 => by
      rw [hx0, Matrix.zero_vecMul, zero_sub, neg_eq_zero] at hxy0
      have hy0 : y = 0 := by
        have := congrArg (fun v => Matrix.vecMul v (matE f)⁻¹) hxy0
        rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp hEu), Matrix.vecMul_one, Matrix.zero_vecMul] at this
      exact hne0 (Prod.ext (Subtype.ext hx0) (Subtype.ext hy0))
    exact ⟨x, y, hx, hy, hxy0, hx_ne⟩
  choose xRow yRow hxSupp hySupp hxyEq hxNe using hex_row
  -- Step 2: pick `z : Fin n × Fin r → ℂ` with `dotProduct (xRow α) z ≠ 0` for all `α`.
  let polyZ : MvPolynomial (Fin n × Fin r) ℂ :=
    ∏ α : Fin n × Fin r, ∑ β : Fin n × Fin r, MvPolynomial.C (xRow α β) * MvPolynomial.X β
  have hpolyZ_ne : polyZ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α _ h0 => by
    have hne : ∃ β : Fin n × Fin r, xRow α β ≠ 0 := by
      by_contra hall; push Not at hall; exact hxNe α (funext hall)
    obtain ⟨β₀, hβ₀⟩ := hne
    have hev : MvPolynomial.eval (Pi.single β₀ (1 : ℂ))
        (∑ β : Fin n × Fin r, MvPolynomial.C (xRow α β) * MvPolynomial.X β) = xRow α β₀ := by
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [Finset.sum_eq_single β₀]
      · simp
      · intro β _ hβ; simp [Pi.single_eq_of_ne hβ]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [h0, map_zero] at hev
    exact hβ₀ hev.symm
  obtain ⟨z, hz⟩ := exists_eval_ne_zero_complex hpolyZ_ne
  have hdot_ne : ∀ α : Fin n × Fin r, dotProduct (xRow α) z ≠ 0 := fun α => by
    dsimp only [polyZ] at hz
    rw [map_prod] at hz
    have h := Finset.prod_ne_zero_iff.mp hz α (Finset.mem_univ α)
    simpa [dotProduct, map_sum, map_mul] using h
  -- Step 3: changing one row preserves normalization.
  let Xmat (α : Fin n × Fin r) : MatC n r := fun β γ => if β = α then xRow α γ else 0
  let Ymat (α : Fin n × Fin r) : MatC n r := fun β γ => if β = α then yRow α γ else 0
  have hXY_ker : ∀ α : Fin n × Fin r,
      ∃ p : spaceX M r, p.1 = (Xmat α, Ymat α) ∧ p ∈ LinearMap.ker (mapPhi M r f) := by
    intro α
    have hX : IsSupported (relOff M.A) (Xmat α) := fun i j hnot a b => by
      dsimp only [Xmat]; split_ifs with hEq
      · have hi : i = α.1 := congrArg Prod.fst hEq
        exact hxSupp α j (fun hm => hnot (hi ▸ mem_relSet.mp hm)) b
      · rfl
    have hY : IsSupported (relOff M.B) (Ymat α) := fun i j hnot a b => by
      dsimp only [Ymat]; split_ifs with hEq
      · have hi : i = α.1 := congrArg Prod.fst hEq
        exact hySupp α j (fun hm => hnot (hi ▸ mem_relSet.mp hm)) b
      · rfl
    refine ⟨⟨(Xmat α, Ymat α), hX, hY⟩, rfl, Subtype.ext ?_⟩
    funext β
    change (Xmat α * matF f - Ymat α * matE f) β = 0
    by_cases hβ : β = α
    · subst hβ
      funext γ
      have h1 : (Xmat β * matF f) β γ = Matrix.vecMul (xRow β) (matF f) γ := by
        rw [Matrix.mul_apply]; simp [Matrix.vecMul, dotProduct, Xmat]
      have h2 : (Ymat β * matE f) β γ = Matrix.vecMul (yRow β) (matE f) γ := by
        rw [Matrix.mul_apply]; simp [Matrix.vecMul, dotProduct, Ymat]
      change (Xmat β * matF f) β γ - (Ymat β * matE f) β γ = 0
      rw [h1, h2]; exact congrFun (hxyEq β) γ
    · funext γ
      change (Xmat α * matF f) β γ - (Ymat α * matE f) β γ = 0
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp [Xmat, Ymat, hβ]
  have hupdate : ∀ {P Q : MatC n r}, IsNormalised M r f P Q →
      ∀ (α : Fin n × Fin r) (t : ℂ),
      IsNormalised M r f (P + t • Xmat α) (Q + t • Ymat α) := by
    intro P Q hnorm α t
    obtain ⟨p, hp_eq, hp_ker⟩ := hXY_ker α
    have hXsupp : IsSupported (relOff M.A) (Xmat α) := by
      have h1 : p.1.1 = Xmat α := congrArg Prod.fst hp_eq
      exact h1 ▸ p.2.1
    have hYsupp : IsSupported (relOff M.B) (Ymat α) := by
      have h1 : p.1.2 = Ymat α := congrArg Prod.snd hp_eq
      exact h1 ▸ p.2.2
    have hRmem : Xmat α * P⁻¹ ∈ spaceR M r := by
      have := M.mem_spaceR_of_mem_ker_phi r ρ f hρ_max hρ_eq hdimKer hnorm hp_ker
      rwa [hp_eq] at this
    let R : MatC n r := Xmat α * P⁻¹
    have hPsub1 : P - 1 ∈ spaceZ M r := fun i j hnot a b => by
      by_cases hij : i = j
      · subst hij
        have hd := congrFun (congrFun (hnorm.2.2.2.2 i) a) b
        simp [diagBlock, Matrix.one_apply] at hd
        simp [Matrix.one_apply, hd]
      · have hnotA : ¬ M.A i j := fun hA => hnot ⟨mem_relC_of_left M.compat.2.1 hA, hij⟩
        simp [hij, hnorm.1 i j hnotA a b]
    have htrR : R.trace = 0 := by
      have h1 : R * P = Xmat α := by
        dsimp only [R]; rw [mul_assoc, Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).mp hnorm.2.2.2.1), mul_one]
      have h2 : R = R * P - R * (P - 1) := by rw [mul_sub, mul_one]; abel
      rw [h2, Matrix.trace_sub, h1,
        trace_eq_zero_of_isSupported_off (fun _ h => h.2 rfl) hXsupp,
        hRmem (P - 1) hPsub1, sub_self]
    have hRrow : ∀ β γ : Fin n × Fin r, β ≠ α → R β γ = 0 := fun β γ hβ => by
      change (Xmat α * P⁻¹) β γ = 0
      rw [Matrix.mul_apply]; simp [Xmat, hβ]
    have hRdiag : R α α = 0 := by
      rw [← htrR]
      simp only [Matrix.trace, Matrix.diag]
      symm
      rw [Finset.sum_eq_single α]
      · intro β _ hβ; exact hRrow β β hβ
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hRsq : R * R = 0 := by
      ext β γ
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun δ _ => ?_
      by_cases hδ : δ = α
      · subst hδ
        by_cases hβ : β = δ
        · subst hβ; rw [hRdiag, zero_mul]
        · rw [hRrow β δ hβ, zero_mul]
      · rw [hRrow δ γ hδ, mul_zero]
    have hunit1 : IsUnit (1 + t • R) := by
      have hinv : (1 + t • R) * (1 - t • R) = 1 := by
        rw [mul_sub, add_mul, add_mul, one_mul, one_mul, mul_one,
          smul_mul_assoc, mul_smul_comm, hRsq, smul_zero, smul_zero]
        abel
      have hdet := congrArg Matrix.det hinv
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_exists_inv.mpr ⟨_, hdet⟩)
    have hfac : P + t • Xmat α = (1 + t • R) * P := by
      rw [add_mul, one_mul, smul_mul_assoc]
      congr 2; dsimp only [R]
      rw [mul_assoc, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hnorm.2.2.2.1), mul_one]
    have hphi_val : Xmat α * matF f - Ymat α * matE f = 0 := by
      have h0 : p.1.1 * matF f - p.1.2 * matE f = 0 := congrArg Subtype.val hp_ker
      rw [hp_eq] at h0; exact h0
    refine ⟨isSupported_add hnorm.1 (isSupported_smul t (isSupported_mono (fun _ _ h => h.1) hXsupp)),
      isSupported_add hnorm.2.1 (isSupported_smul t (isSupported_mono (fun _ _ h => h.1) hYsupp)),
      ?_, hfac ▸ hunit1.mul hnorm.2.2.2.1, ?_⟩
    · rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, hnorm.2.2.1]
      apply sub_eq_zero.mp
      rw [show Q * matE f + t • (Xmat α * matF f) - (Q * matE f + t • (Ymat α * matE f)) =
        t • (Xmat α * matF f - Ymat α * matE f) by rw [smul_sub]; abel, hphi_val, smul_zero]
    · intro i; ext a b
      have h0 := hXsupp i i (fun h => h.2 rfl) a b
      simpa [diagBlock, h0] using congrFun (congrFun (hnorm.2.2.2.2 i) a) b
  -- Step 4: zero out rows of `P z` one by one by `Finset.induction_on`.
  have hind : ∀ s : Finset (Fin n × Fin r),
      ∃ P Q : MatC n r, IsNormalised M r f P Q ∧ ∀ β ∈ s, P.mulVec z β = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨P₀, Q₀, hnorm₀, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert α s hα ih =>
      obtain ⟨P, Q, hnorm, hzero⟩ := ih
      let t : ℂ := -(P.mulVec z α) / dotProduct (xRow α) z
      refine ⟨P + t • Xmat α, Q + t • Ymat α, hupdate hnorm α t, ?_⟩
      intro β hβ
      rcases Finset.mem_insert.mp hβ with rfl | hβs
      · simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hstep : ∀ i, (P β i + t * Xmat β β i) * z i = P β i * z i + t * (xRow β i * z i) :=
          fun i => by simp only [Xmat, ↓reduceIte]; ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        change P.mulVec z β + t * dotProduct (xRow β) z = 0
        dsimp only [t]
        rw [div_mul_cancel₀ _ (hdot_ne β), add_neg_cancel]
      · have hne : β ≠ α := fun h => hα (h ▸ hβs)
        have hstep : ∀ i, (P + t • Xmat α) β i * z i = P β i * z i := fun i => by
          rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          change (P β i + t * (if β = α then xRow α i else 0)) * z i = P β i * z i
          simp [hne]
        simpa only [Matrix.mulVec, dotProduct, hstep] using hzero β hβs
  obtain ⟨Pm, _, hnorm_m, hzero_m⟩ := hind Finset.univ
  have hPmz : Pm.mulVec z = 0 := funext fun β => hzero_m β (Finset.mem_univ β)
  have hz0 : z = 0 := by
    have := congrArg (fun v => Pm⁻¹.mulVec v) hPmz
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hnorm_m.2.2.2.1),
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
  have α₀ : Fin n × Fin r := (⟨0, M.hn⟩, ⟨0, hr_pos⟩)
  exact hdot_ne α₀ (by rw [hz0, dotProduct_zero])

end SymplecticProof

/-! ## Section 6: Main Theorems & Unconditional `WeightedRectangles` Discharges -/

section MainTheorems

/-- **Chang–Feng–Zhao Theorem 1.3** on `Fin n`: for any `n > 0` and compatible reflexive relations
`A, B` on `Fin n` (`A ∩ Bᵀ ⊆ Δ`), some `i` satisfies `|A(i)| + |B(i)| ≤ |(AB ∪ BA)(i)| + 1`. -/
private theorem unweightedIneq_fin (n : ℕ) : UnweightedIneq n := by
  intro hn
  by_contra hno
  push Not at hno
  have hex : ∃ k : ℕ, ∃ A B : Fin n → Fin n → Prop, Compatible A B ∧
      (∀ i : Fin n, (relSet (relC A B) i).card + 1 < (relSet A i).card + (relSet B i).card) ∧
      relCard A + relCard B = k := by
    obtain ⟨A, B, hAB, hbad⟩ := hno
    exact ⟨relCard A + relCard B, A, B, hAB, hbad, rfl⟩
  let k₀ := Nat.find hex
  obtain ⟨A, B, hAB, hbad, hk₀⟩ := Nat.find_spec hex
  have hmin : ∀ A' B' : Fin n → Fin n → Prop, Compatible A' B' →
      relCard A' + relCard B' < relCard A + relCard B →
      ∃ i : Fin n, (relSet A' i).card + (relSet B' i).card ≤ (relSet (relC A' B') i).card + 1 := by
    intro A' B' hAB' hlt
    by_contra hbad'
    push Not at hbad'
    rw [hk₀] at hlt
    exact Nat.find_min hex hlt ⟨A', B', hAB', hbad', rfl⟩
  exact (⟨hn, A, B, hAB, hbad, hmin⟩ : MinCounter n).false_elim

/-- **Chang–Feng–Zhao Theorem 1.5** (`arXiv:2612.38920v2`, Dec 25, 2026), unconditionally
discharging `DATG.Core.WeightedRectangles.TwoRelationIneq.{u}` in every universe `u`. -/
theorem twoRelationIneq_proved.{u} : TwoRelationIneq.{u} := by
  intro V _ _ _ A B w hw hA hB hCompat
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  let e : V ≃ Fin n := Fintype.equivFin V
  let A' : Fin n → Fin n → Prop := fun i j => A (e.symm i) (e.symm j)
  let B' : Fin n → Fin n → Prop := fun i j => B (e.symm i) (e.symm j)
  have hComp' : Compatible A' B' :=
    ⟨fun i => hA (e.symm i), fun i => hB (e.symm i),
      fun i j h1 h2 => e.symm.injective (hCompat _ _ h1 h2)⟩
  obtain ⟨i, hi⟩ := unweighted_implies_real hn unweightedIneq_fin hComp'
    (w := fun k => w (e.symm k)) (fun k => hw (e.symm k))
  refine ⟨e.symm i, ?_⟩
  have hsum_eq : ∀ {inst : DecidablePred (fun j : V => A (e.symm i) j)},
      (∑ j ∈ @Finset.filter V (fun j => A (e.symm i) j) inst Finset.univ, w j) =
      ∑ k ∈ relSet A' i, w (e.symm k) := by
    intro inst
    exact Finset.sum_bij (fun j _ => e j)
      (fun j hj => mem_relSet.mpr (by simpa [A'] using (Finset.mem_filter.mp hj).2))
      (fun _ _ _ _ h => e.injective h)
      (fun k hk => ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [A'] using mem_relSet.mp hk⟩, by simp⟩)
      (fun j _ => by simp)
  have hsum_B : ∀ {inst : DecidablePred (fun j : V => B (e.symm i) j)},
      (∑ j ∈ @Finset.filter V (fun j => B (e.symm i) j) inst Finset.univ, w j) =
      ∑ k ∈ relSet B' i, w (e.symm k) := by
    intro inst
    exact Finset.sum_bij (fun j _ => e j)
      (fun j hj => mem_relSet.mpr (by simpa [B'] using (Finset.mem_filter.mp hj).2))
      (fun _ _ _ _ h => e.injective h)
      (fun k hk => ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [B'] using mem_relSet.mp hk⟩, by simp⟩)
      (fun j _ => by simp)
  have hsum_C : ∀ {inst : DecidablePred (fun j : V =>
        (∃ k, A (e.symm i) k ∧ B k j) ∨ (∃ k, B (e.symm i) k ∧ A k j))},
      (∑ j ∈ @Finset.filter V (fun j =>
        (∃ k, A (e.symm i) k ∧ B k j) ∨ (∃ k, B (e.symm i) k ∧ A k j)) inst Finset.univ, w j) =
      ∑ k ∈ relSet (relC A' B') i, w (e.symm k) := by
    intro inst
    exact Finset.sum_bij (fun j _ => e j)
      (fun j hj => mem_relSet.mpr <| by
        rcases (Finset.mem_filter.mp hj).2 with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
        · exact Or.inl ⟨e k, by simpa [A'] using h1, by simpa [B'] using h2⟩
        · exact Or.inr ⟨e k, by simpa [B'] using h1, by simpa [A'] using h2⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun k hk => ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases mem_relSet.mp hk with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
        · exact Or.inl ⟨e.symm m, h1, h2⟩
        · exact Or.inr ⟨e.symm m, h1, h2⟩⟩, by simp⟩)
      (fun j _ => by simp)
  rwa [hsum_eq, hsum_B, hsum_C]

/-- **Unconditional Real-Weighted Second Out-Neighborhood Dominance** (Chang–Feng–Zhao
Corollary 1.6): every finite nonempty oriented graph with nonnegative real vertex weights has a
vertex whose second out-neighborhood weighs at least as much as its in-neighborhood. -/
theorem exists_real_weighted_secondOutN_ge_inN_uncond.{u}
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hD : GaloisResidual.IsOriented D) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ v : V, (∑ u ∈ D.inN {v}, w u) ≤ (∑ u ∈ GaloisResidual.secondOutN D v, w u) :=
  exists_real_weighted_secondOutN_ge_inN_of_twoRelationIneq twoRelationIneq_proved hD hw

/-- **Unconditional Weighted-Rectangle Existence Theorem:** every finite nonempty tournament `T`
with nonnegative real weights `w : Y → ℝ` admits a single attachment-independent king-supported
probability distribution `p : Simplex Y` satisfying `RespectsCuts T w p`. -/
theorem exists_respectsCuts_uncond.{u}
    {Y : Type u} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {T : Digraph Y} (hT : GaloisResidual.IsTournament T) {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) :
    ∃ p : Simplex Y, (∀ h, ¬ T.IsOutKing h → p h = 0) ∧ RespectsCuts T w p :=
  exists_respectsCuts_of_twoRelationIneq twoRelationIneq_proved hT hw

/-- **Unconditional Split-Orientation Dominance Theorem:** every finite oriented split graph
`D` on `Y ⊕ X` (with `Y` nonempty) and arbitrary nonnegative real weights `w : Y ⊕ X → ℝ` has
either an independent-side vertex dominating on `Y` alone or an out-king of `T` dominating its
full in-neighborhood in `D`. -/
theorem split_exists_dom_uncond.{u}
    {Y X : Type u} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype X] [DecidableEq X]
    {D : Digraph (Y ⊕ X)} {T : Digraph Y}
    (hS : IsSplitOriented D T) {w : Y ⊕ X → ℝ} (hw : ∀ v, 0 ≤ w v) :
    (∃ x : X,
      (∑ u ∈ D.inN {Sum.inr x}, w u) ≤
        (∑ y ∈ bPlus T (splitOutShore D x), w (Sum.inl y))) ∨
    (∃ y : Y, T.IsOutKing y ∧
      (∑ u ∈ D.inN {Sum.inl y}, w u) ≤ (∑ u ∈ GaloisResidual.secondOutN D (Sum.inl y), w u)) :=
  split_exists_dom_of_twoRelationIneq twoRelationIneq_proved hS hw

end MainTheorems

end DATG.Core.SymplecticTwoRelation

