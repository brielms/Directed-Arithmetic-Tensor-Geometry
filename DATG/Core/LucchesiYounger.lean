/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.CutFlow
import DATG.Core.TotalUnimodularity

/-!
# DATG.Core.LucchesiYounger — Cross-Free Uncrossing, Submodular Flows & Lucchesi–Younger Minimax

Pure, maximum-generality uncrossing, submodular-flow integrality, and dicut-packing /
dijoin-covering minimax engine for Directed Arithmetic Tensor Geometry (DATG) — zero
conjecture-specific specialization:

1. **Cross-Free Uncrossing Engine (`Section 1`):**
   - Crossing pairs (`Crosses`), crossing families (`IsCrossingFamily`), crossing-submodular
     (`IsCrossingSubmodular`) and crossing-supermodular (`IsCrossingSupermodular`) set functions.
   - Exact quadratic potential identity
     `|U ∩ W|² + |U ∪ W|² = |U|² + |W|² + 2 |U \ W| |W \ U|` and non-crossing propagation.
   - Unconditional integer (`exists_crossFree_uncross_nat`) and real
     (`exists_crossFree_uncross_real`) uncrossing termination preserving total mass, all vertex
     marginals, and crossing-submodular / supermodular objectives.
   - Direct dicut-packing uncrossing (`exists_crossFree_dicut_packing_nat`,
     `exists_crossFree_dicut_packing_real`).
2. **Cross-Free Basis Extraction, Cross-Free Signed-Cut TU, Edmonds–Giles Submodular-Flow
   Integrality, & Frank's Cross-Free Dual Rounding (`Section 2`):**
   - `exists_crossFree_span_basis`: any crossing-closed family with crossing-modular row map
     contains a cross-free subfamily with identical linear span.
   - `crossFree_signedCut_isTotallyUnimodular`: the signed cut incidence matrix of any cross-free
     family on any directed multigraph is totally unimodular.
   - `crossing_tight_boxPoly_exists_int_min`, `edmonds_giles_submodular_flow_int_min`,
     `edmonds_giles_supermodular_flow_int_min`, and `frank_crossing_supermodular_dual_rounding`.
3. **Lucchesi–Younger Min-Max Theorem (1978), Fractional Dijoin Packing, & Non-Tight Cross-Free Peeling
   (`Section 3`):**
   - `dijoin_polytope_exists_int_min`: exact `{0, 1}`-integrality of the dijoin polytope for
     arbitrary real arc weights.
   - `dicut_packing_integrality`: exact quadruple minimax
     `tauDJ = tauStarDJ = nuStarDC = nuDC`.
   - `lucchesi_younger_weighted` and `lucchesi_younger_unweighted` (with cross-free optimal
     dicut-packing witnesses) plus `exists_crossFree_optimal_dicut_packing`.
   - `fractional_dijoin_packing_eq_tauDC`: exact unconditional fractional dijoin-packing equality
     `ν*_dj(D, w) = τ_dc(D, w)` for all `w : A → ℕ`.
   - `hasDijoinPacking_of_crossFree_nontight`: two-sided cross-free submodular-flow peeling
     proving `HasDijoinPacking D w k` whenever the strictly non-tight dicut family
     `{U | k < w(δ⁺(U))}` is cross-free.
-/

namespace DATG.Core.LucchesiYounger

open scoped BigOperators Classical Matrix
open DATG.Core.CutFlow DATG.Core.TotalUnimodularity

/-! ## Section 1: Crossing Pairs, Crossing Families, & Uncrossing Engine -/

section CrossingEngine

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two subsets `U, W ⊆ V` cross if all four Venn regions `U ∩ W`, `U \ W`, `W \ U`, and
`V \ (U ∪ W)` are nonempty. -/
def Crosses (U W : Finset V) : Prop :=
  (U ∩ W).Nonempty ∧ U ∪ W ≠ Finset.univ ∧ ¬ U ⊆ W ∧ ¬ W ⊆ U

/-- A family of subsets of `V` is a crossing family if it is closed under `∩` and `∪` of every
crossing pair. -/
def IsCrossingFamily (ℱ : Finset (Finset V)) : Prop :=
  ∀ U ∈ ℱ, ∀ W ∈ ℱ, Crosses U W → U ∩ W ∈ ℱ ∧ U ∪ W ∈ ℱ

/-- A set function `f : Finset V → ℤ` is crossing-submodular on `ℱ` if
`f(U ∩ W) + f(U ∪ W) ≤ f(U) + f(W)` for every crossing pair `U, W ∈ ℱ`. -/
def IsCrossingSubmodular (ℱ : Finset (Finset V)) (f : Finset V → ℤ) : Prop :=
  ∀ U ∈ ℱ, ∀ W ∈ ℱ, Crosses U W → f (U ∩ W) + f (U ∪ W) ≤ f U + f W

/-- A set function `p : Finset V → ℤ` is crossing-supermodular on `ℱ` if
`p(U) + p(W) ≤ p(U ∩ W) + p(U ∪ W)` for every crossing pair `U, W ∈ ℱ`. -/
def IsCrossingSupermodular (ℱ : Finset (Finset V)) (p : Finset V → ℤ) : Prop :=
  ∀ U ∈ ℱ, ∀ W ∈ ℱ, Crosses U W → p U + p W ≤ p (U ∩ W) + p (U ∪ W)

lemma not_crosses_iff (U W : Finset V) :
    ¬ Crosses U W ↔ U ⊆ W ∨ W ⊆ U ∨ Disjoint U W ∨ U ∪ W = Finset.univ := by
  rw [Crosses, Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  tauto

lemma isCrossFree_iff_no_crossing (ℱ : Finset (Finset V)) :
    IsCrossFree ℱ ↔ ∀ U ∈ ℱ, ∀ W ∈ ℱ, ¬ Crosses U W := by
  simp only [IsCrossFree, not_crosses_iff]
  constructor <;> intro h U hU W hW <;> convert h U hU W hW

lemma crosses_symm {U W : Finset V} (h : Crosses U W) : Crosses W U := by
  rcases h with ⟨hinter, hunion, h1, h2⟩
  refine ⟨?_, ?_, h2, h1⟩
  · simpa [Finset.inter_comm] using hinter
  · simpa [Finset.union_comm] using hunion

lemma crosses_ne {U W : Finset V} (h : Crosses U W) : U ≠ W :=
  fun heq => h.2.2.1 (heq ▸ Finset.Subset.refl U)

lemma crosses_sdiff_left_nonempty {U W : Finset V} (h : Crosses U W) : (U \ W).Nonempty :=
  Finset.sdiff_nonempty.mpr h.2.2.1

lemma crosses_sdiff_right_nonempty {U W : Finset V} (h : Crosses U W) : (W \ U).Nonempty :=
  Finset.sdiff_nonempty.mpr h.2.2.2

lemma crosses_inter_ne_left {U W : Finset V} (h : Crosses U W) : U ∩ W ≠ U := by
  intro heq
  exact h.2.2.1 (Finset.inter_eq_left.mp heq)

lemma crosses_inter_ne_right {U W : Finset V} (h : Crosses U W) : U ∩ W ≠ W := by
  intro heq
  exact h.2.2.2 (Finset.inter_eq_right.mp heq)

lemma crosses_union_ne_left {U W : Finset V} (h : Crosses U W) : U ∪ W ≠ U := by
  intro heq
  exact h.2.2.2 (Finset.union_eq_left.mp heq)

lemma crosses_union_ne_right {U W : Finset V} (h : Crosses U W) : U ∪ W ≠ W := by
  intro heq
  exact h.2.2.1 (Finset.union_eq_right.mp heq)

lemma crosses_inter_ne_union {U W : Finset V} (h : Crosses U W) : U ∩ W ≠ U ∪ W := by
  intro heq
  apply h.2.2.1
  intro x hx
  have hx1 : x ∈ U ∪ W := Finset.mem_union_left W hx
  rw [← heq] at hx1
  exact (Finset.mem_inter.mp hx1).2

lemma not_crosses_inter_right (U W : Finset V) : ¬ Crosses (U ∩ W) W := by
  rw [not_crosses_iff]
  exact Or.inl Finset.inter_subset_right

lemma not_crosses_union_right (U W : Finset V) : ¬ Crosses (U ∪ W) W := by
  rw [not_crosses_iff]
  exact Or.inr (Or.inl Finset.subset_union_right)

omit [Fintype V] in
/-- Exact quadratic cardinality identity:
`|U ∩ W|² + |U ∪ W|² = |U|² + |W|² + 2 |U \ W| |W \ U|`. -/
theorem card_sq_inter_add_union (U W : Finset V) :
    (U ∩ W).card ^ 2 + (U ∪ W).card ^ 2 =
      U.card ^ 2 + W.card ^ 2 + 2 * (U \ W).card * (W \ U).card := by
  have hU : U.card = (U ∩ W).card + (U \ W).card := by
    rw [add_comm, Finset.card_sdiff_add_card_inter]
  have hW : W.card = (U ∩ W).card + (W \ U).card := by
    rw [Finset.inter_comm, add_comm, Finset.card_sdiff_add_card_inter]
  have hUcupW : (U ∪ W).card + (U ∩ W).card = U.card + W.card :=
    Finset.card_union_add_card_inter U W
  have hcup : (U ∪ W).card = (U ∩ W).card + (U \ W).card + (W \ U).card := by omega
  rw [hU, hW, hcup]
  ring

/-- Strict quadratic potential increase on any crossing pair. -/
theorem crosses_card_sq_strict_lt {U W : Finset V} (h : Crosses U W) :
    U.card ^ 2 + W.card ^ 2 < (U ∩ W).card ^ 2 + (U ∪ W).card ^ 2 := by
  rw [card_sq_inter_add_union]
  have h1 : 0 < (U \ W).card := Finset.card_pos.mpr (crosses_sdiff_left_nonempty h)
  have h2 : 0 < (W \ U).card := Finset.card_pos.mpr (crosses_sdiff_right_nonempty h)
  have hprod : 0 < 2 * (U \ W).card * (W \ U).card := by positivity
  omega

/-- Non-crossing propagation to `X ∩ Y`: if `X` crosses `Y` and `Z` crosses neither `X` nor `Y`,
then `Z` does not cross `X ∩ Y`. -/
theorem not_crosses_inter_of_not_crosses {X Y Z : Finset V}
    (hXY : Crosses X Y) (hZY : ¬ Crosses Z Y) (hZX : ¬ Crosses Z X) :
    ¬ Crosses Z (X ∩ Y) := by
  rw [not_crosses_iff] at hZY hZX ⊢
  rcases hZX with hZXsub | hXZsub | hZXdisj | hZXuniv
  · rcases hZY with hZYsub | hYZsub | hZYdisj | hZYuniv
    · exact Or.inl (Finset.subset_inter hZXsub hZYsub)
    · exact Or.inr (Or.inl (Finset.inter_subset_right.trans hYZsub))
    · exact Or.inr (Or.inr (Or.inl (hZYdisj.mono_right Finset.inter_subset_right)))
    · exfalso
      apply hXY.2.1
      rw [Finset.eq_univ_iff_forall]
      intro v
      have hv : v ∈ Z ∪ Y := hZYuniv ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv with h | h
      · exact Finset.mem_union_left Y (hZXsub h)
      · exact Finset.mem_union_right X h
  · exact Or.inr (Or.inl (Finset.inter_subset_left.trans hXZsub))
  · exact Or.inr (Or.inr (Or.inl (hZXdisj.mono_right Finset.inter_subset_left)))
  · rcases hZY with hZYsub | hYZsub | hZYdisj | hZYuniv
    · exfalso
      apply hXY.2.1
      rw [Finset.eq_univ_iff_forall]
      intro v
      have hv : v ∈ Z ∪ X := hZXuniv ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv with h | h
      · exact Finset.mem_union_right X (hZYsub h)
      · exact Finset.mem_union_left Y h
    · exact Or.inr (Or.inl (Finset.inter_subset_right.trans hYZsub))
    · exact Or.inr (Or.inr (Or.inl (hZYdisj.mono_right Finset.inter_subset_right)))
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [Finset.union_inter_distrib_left, hZXuniv, hZYuniv, Finset.inter_univ]

/-- Non-crossing propagation to `X ∪ Y`: if `X` crosses `Y` and `Z` crosses neither `X` nor `Y`,
then `Z` does not cross `X ∪ Y`. -/
theorem not_crosses_union_of_not_crosses {X Y Z : Finset V}
    (hXY : Crosses X Y) (hZY : ¬ Crosses Z Y) (hZX : ¬ Crosses Z X) :
    ¬ Crosses Z (X ∪ Y) := by
  rw [not_crosses_iff] at hZY hZX ⊢
  rcases hZX with hZXsub | hXZsub | hZXdisj | hZXuniv
  · exact Or.inl (hZXsub.trans Finset.subset_union_left)
  · rcases hZY with hZYsub | hYZsub | hZYdisj | hZYuniv
    · exact False.elim (hXY.2.2.1 (hXZsub.trans hZYsub))
    · exact Or.inr (Or.inl (Finset.union_subset hXZsub hYZsub))
    · exfalso
      rcases hXY.1 with ⟨v, hv⟩
      rcases Finset.mem_inter.mp hv with ⟨hvX, hvY⟩
      exact Finset.disjoint_left.mp hZYdisj (hXZsub hvX) hvY
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [Finset.eq_univ_iff_forall]
      intro v
      have hv : v ∈ Z ∪ Y := hZYuniv ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
  · rcases hZY with hZYsub | hYZsub | hZYdisj | hZYuniv
    · exact Or.inl (hZYsub.trans Finset.subset_union_right)
    · exfalso
      rcases hXY.1 with ⟨v, hv⟩
      rcases Finset.mem_inter.mp hv with ⟨hvX, hvY⟩
      exact Finset.disjoint_left.mp hZXdisj (hYZsub hvY) hvX
    · exact Or.inr (Or.inr (Or.inl (Finset.disjoint_union_right.mpr ⟨hZXdisj, hZYdisj⟩)))
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [Finset.eq_univ_iff_forall]
      intro v
      have hv : v ∈ Z ∪ Y := hZYuniv ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [Finset.eq_univ_iff_forall]
    intro v
    have hv : v ∈ Z ∪ X := hZXuniv ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)

omit [Fintype V] in
/-- Vertex-indicator modularity over any additive commutative monoid. -/
lemma vertex_indicator_modularity {M : Type*} [AddCommMonoid M] [One M]
    (U W : Finset V) (v : V) :
    (if v ∈ U ∩ W then (1 : M) else 0) + (if v ∈ U ∪ W then 1 else 0) =
    (if v ∈ U then 1 else 0) + (if v ∈ W then 1 else 0) := by
  by_cases hU : v ∈ U <;> by_cases hW : v ∈ W <;> simp [hU, hW]

/-- The finite family of all proper nonempty dicut shores of `D`. -/
noncomputable def dicutShores {A : Type*} [Fintype A] (D : MultiDigraph V A) : Finset (Finset V) :=
  Finset.univ.filter (IsDicutShore D)

lemma mem_dicutShores {A : Type*} [Fintype A] {D : MultiDigraph V A} {U : Finset V} :
    U ∈ dicutShores D ↔ IsDicutShore D U := by
  simp [dicutShores]

/-- The family of all dicut shores of any finite directed multigraph is a crossing family. -/
theorem isCrossingFamily_dicutShores {A : Type*} [Fintype A] (D : MultiDigraph V A) :
    IsCrossingFamily (dicutShores D) := by
  intro U hU W hW hcross
  simp only [mem_dicutShores] at hU hW ⊢
  exact ⟨isDicutShore_inter hU hW hcross.1, isDicutShore_union hU hW hcross.2.1⟩

/-- Helper for rewriting finite sums over `ℱ` after an uncrossing shift on four distinct elements
`U, W, U ∩ W, U ∪ W ∈ ℱ`. -/
private lemma sum_uncross_shift_real {α : Type*} [DecidableEq α]
    (ℱ : Finset α) {a b c d : α}
    (ha : a ∈ ℱ) (hb : b ∈ ℱ) (hc : c ∈ ℱ) (hd : d ∈ ℱ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (g : α → ℝ) (y : α → ℝ) (δ : ℝ) :
    let y' : α → ℝ := fun x =>
      if x = a then y a - δ
      else if x = b then y b - δ
      else if x = c then y c + δ
      else if x = d then y d + δ
      else y x
    ∑ x ∈ ℱ, g x * y' x =
      (∑ x ∈ ℱ, g x * y x) + δ * (g c + g d - g a - g b) := by
  intro y'
  have hdiff : ∀ x ∈ ℱ, g x * y' x - g x * y x =
      (if x = c then δ * g c else 0) + (if x = d then δ * g d else 0) -
      (if x = a then δ * g a else 0) - (if x = b then δ * g b else 0) := by
    intro x _
    dsimp only [y']
    by_cases hxa : x = a
    · subst hxa; simp [hab, hac, had]; ring
    · by_cases hxb : x = b
      · subst hxb; simp [hxa, hbc, hbd]; ring
      · by_cases hxc : x = c
        · subst hxc; simp [hxa, hxb, hcd]; ring
        · by_cases hxd : x = d
          · subst hxd; simp [hxa, hxb, hxc]; ring
          · simp [hxa, hxb, hxc, hxd]
  have hsum : ∑ x ∈ ℱ, (g x * y' x - g x * y x) = δ * (g c + g d - g a - g b) := by
    rw [Finset.sum_congr rfl hdiff]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ha, hb, hc, hd, ite_true]
    ring
  rw [Finset.sum_sub_distrib] at hsum
  linarith

/-- **Real Cross-Free Uncrossing Theorem:**
For any crossing family `ℱ`, any crossing-submodular `f : Finset V → ℤ`, and any nonnegative
weight `y : Finset V → ℝ` supported on `ℱ`, there exists `y' : Finset V → ℝ` supported on `ℱ`
with cross-free positive support, identical total mass, identical vertex marginals on every `v`,
and `∑ f U * y' U ≤ ∑ f U * y U`. -/
theorem exists_crossFree_uncross_real (ℱ : Finset (Finset V)) (hℱ : IsCrossingFamily ℱ)
    (f : Finset V → ℤ) (hf : IsCrossingSubmodular ℱ f)
    (y : Finset V → ℝ) (hy_nn : ∀ U, 0 ≤ y U) (hy_supp : ∀ U, 0 < y U → U ∈ ℱ) :
    ∃ y' : Finset V → ℝ,
      (∀ U, 0 ≤ y' U) ∧
      (∀ U, 0 < y' U → U ∈ ℱ) ∧
      IsCrossFree (Finset.univ.filter fun U => 0 < y' U) ∧
      (∑ U ∈ ℱ, y' U = ∑ U ∈ ℱ, y U) ∧
      (∀ v : V, ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y' U =
                ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y U) ∧
      (∑ U ∈ ℱ, (f U : ℝ) * y' U ≤ ∑ U ∈ ℱ, (f U : ℝ) * y U) := by
  let S : ℝ := ∑ U ∈ ℱ, y U
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun U _ => hy_nn U
  let K : Set (Finset V → ℝ) :=
    {y' | (∀ U, 0 ≤ y' U) ∧
          (∀ U, U ∉ ℱ → y' U = 0) ∧
          (∑ U ∈ ℱ, y' U = S) ∧
          (∀ v : V, ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y' U =
                    ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y U) ∧
          (∑ U ∈ ℱ, (f U : ℝ) * y' U ≤ ∑ U ∈ ℱ, (f U : ℝ) * y U)}
  have hy_mem : y ∈ K := by
    refine ⟨hy_nn, fun U hU => ?_, rfl, fun _ => rfl, le_rfl⟩
    by_contra hne
    exact hU (hy_supp U (lt_of_le_of_ne (hy_nn U) (Ne.symm hne)))
  have hK_sub : K ⊆ Set.univ.pi (fun _ : Finset V => Set.Icc (0 : ℝ) S) := by
    intro y' hy' U _
    refine ⟨hy'.1 U, ?_⟩
    by_cases hU : U ∈ ℱ
    · calc y' U ≤ ∑ W ∈ ℱ, y' W := Finset.single_le_sum (fun W _ => hy'.1 W) hU
        _ = S := hy'.2.2.1
    · rw [hy'.2.1 U hU]; exact hS_nn
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {y' : Finset V → ℝ | ∀ U, 0 ≤ y' U} := by
      have : {y' : Finset V → ℝ | ∀ U, 0 ≤ y' U} = ⋂ U, {y' | 0 ≤ y' U} := by ext; simp
      rw [this]; exact isClosed_iInter fun U => isClosed_le continuous_const (continuous_apply U)
    have h2 : IsClosed {y' : Finset V → ℝ | ∀ U, U ∉ ℱ → y' U = 0} := by
      have : {y' : Finset V → ℝ | ∀ U, U ∉ ℱ → y' U = 0} =
          ⋂ U, ⋂ (_ : U ∉ ℱ), {y' | y' U = 0} := by ext; simp
      rw [this]
      exact isClosed_iInter fun U => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply U) continuous_const
    have h3 : IsClosed {y' : Finset V → ℝ | ∑ U ∈ ℱ, y' U = S} :=
      isClosed_eq (continuous_finsetSum _ fun U _ => continuous_apply U) continuous_const
    have h4 : IsClosed {y' : Finset V → ℝ | ∀ v : V,
        ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y' U =
        ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y U} := by
      have : {y' : Finset V → ℝ | ∀ v : V,
          ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y' U =
          ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y U} =
          ⋂ v : V, {y' | ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y' U =
                         ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y U} := by ext; simp
      rw [this]
      exact isClosed_iInter fun v => isClosed_eq
        (continuous_finsetSum _ fun U _ => continuous_const.mul (continuous_apply U))
        continuous_const
    have h5 : IsClosed {y' : Finset V → ℝ |
        ∑ U ∈ ℱ, (f U : ℝ) * y' U ≤ ∑ U ∈ ℱ, (f U : ℝ) * y U} :=
      isClosed_le (continuous_finsetSum _ fun U _ => continuous_const.mul (continuous_apply U))
        continuous_const
    have hK_eq : K = {y' | ∀ U, 0 ≤ y' U} ∩
        ({y' | ∀ U, U ∉ ℱ → y' U = 0} ∩
        ({y' | ∑ U ∈ ℱ, y' U = S} ∩
        ({y' | ∀ v : V, ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y' U =
                        ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y U} ∩
         {y' | ∑ U ∈ ℱ, (f U : ℝ) * y' U ≤ ∑ U ∈ ℱ, (f U : ℝ) * y U}))) := by
      ext y'; simp [K]
    rw [hK_eq]
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hK_comp : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  let Φ : (Finset V → ℝ) → ℝ := fun y' => ∑ U ∈ ℱ, ((U.card : ℝ) ^ 2) * y' U
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun U _ => continuous_const.mul (continuous_apply U)
  obtain ⟨yStar, hyStarK, hyStar_max⟩ := hK_comp.exists_isMaxOn ⟨y, hy_mem⟩ hΦ_cont.continuousOn
  have hyStar_supp : ∀ U, 0 < yStar U → U ∈ ℱ := fun U hpos => by
    by_contra hnot
    linarith [hyStarK.2.1 U hnot]
  refine ⟨yStar, hyStarK.1, hyStar_supp, ?_, hyStarK.2.2.1, hyStarK.2.2.2.1, hyStarK.2.2.2.2⟩
  rw [isCrossFree_iff_no_crossing]
  intro U hU W hW hcross
  have hUpos : 0 < yStar U := (Finset.mem_filter.mp hU).2
  have hWpos : 0 < yStar W := (Finset.mem_filter.mp hW).2
  have hUℱ : U ∈ ℱ := hyStar_supp U hUpos
  have hWℱ : W ∈ ℱ := hyStar_supp W hWpos
  obtain ⟨hIℱ, hUcupℱ⟩ := hℱ U hUℱ W hWℱ hcross
  let δ : ℝ := min (yStar U) (yStar W)
  have hδ_pos : 0 < δ := lt_min hUpos hWpos
  have hneUW : U ≠ W := crosses_ne hcross
  have hneUI : U ≠ U ∩ W := (crosses_inter_ne_left hcross).symm
  have hneUU : U ≠ U ∪ W := (crosses_union_ne_left hcross).symm
  have hneWI : W ≠ U ∩ W := (crosses_inter_ne_right hcross).symm
  have hneWU : W ≠ U ∪ W := (crosses_union_ne_right hcross).symm
  have hneIU : U ∩ W ≠ U ∪ W := crosses_inter_ne_union hcross
  let yNew : Finset V → ℝ := fun X =>
    if X = U then yStar U - δ
    else if X = W then yStar W - δ
    else if X = U ∩ W then yStar (U ∩ W) + δ
    else if X = U ∪ W then yStar (U ∪ W) + δ
    else yStar X
  have hyNewK : yNew ∈ K := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X
      dsimp only [yNew]
      split_ifs
      · linarith [min_le_left (yStar U) (yStar W)]
      · linarith [min_le_right (yStar U) (yStar W)]
      · linarith [hyStarK.1 (U ∩ W)]
      · linarith [hyStarK.1 (U ∪ W)]
      · exact hyStarK.1 X
    · intro X hX
      have hXU : X ≠ U := fun h => hX (h ▸ hUℱ)
      have hXW : X ≠ W := fun h => hX (h ▸ hWℱ)
      have hXI : X ≠ U ∩ W := fun h => hX (h ▸ hIℱ)
      have hXcup : X ≠ U ∪ W := fun h => hX (h ▸ hUcupℱ)
      simp only [yNew, hXU, hXW, hXI, hXcup, ite_false]
      exact hyStarK.2.1 X hX
    · have h1 := sum_uncross_shift_real ℱ hUℱ hWℱ hIℱ hUcupℱ
        hneUW hneUI hneUU hneWI hneWU hneIU (fun _ => (1 : ℝ)) yStar δ
      simp only [one_mul] at h1
      have hsumStar : ∑ x ∈ ℱ, yStar x = S := hyStarK.2.2.1
      change ∑ x ∈ ℱ, yNew x = S
      rw [h1, hsumStar]
      ring
    · intro v
      have h1 := sum_uncross_shift_real ℱ hUℱ hWℱ hIℱ hUcupℱ
        hneUW hneUI hneUU hneWI hneWU hneIU
        (fun X => if v ∈ X then (1 : ℝ) else 0) yStar δ
      have hmod := vertex_indicator_modularity (M := ℝ) U W v
      have hsumStar := hyStarK.2.2.2.1 v
      change ∑ x ∈ ℱ, (if v ∈ x then (1 : ℝ) else 0) * yNew x = _
      rw [h1, hsumStar, hmod]
      ring
    · have h1 := sum_uncross_shift_real ℱ hUℱ hWℱ hIℱ hUcupℱ
        hneUW hneUI hneUU hneWI hneWU hneIU (fun X => (f X : ℝ)) yStar δ
      have hsub_R : (f (U ∩ W) : ℝ) + (f (U ∪ W) : ℝ) ≤ (f U : ℝ) + (f W : ℝ) := by
        exact_mod_cast hf U hUℱ W hWℱ hcross
      have hsumStar := hyStarK.2.2.2.2
      change ∑ x ∈ ℱ, (f x : ℝ) * yNew x ≤ _
      rw [h1]
      nlinarith
  have hΦ_inc : Φ yStar < Φ yNew := by
    have h1 := sum_uncross_shift_real ℱ hUℱ hWℱ hIℱ hUcupℱ
      hneUW hneUI hneUU hneWI hneWU hneIU (fun X => ((X.card : ℝ) ^ 2)) yStar δ
    have hlt_N : U.card ^ 2 + W.card ^ 2 < (U ∩ W).card ^ 2 + (U ∪ W).card ^ 2 :=
      crosses_card_sq_strict_lt hcross
    have hlt_R : (U.card : ℝ) ^ 2 + (W.card : ℝ) ^ 2 <
        ((U ∩ W).card : ℝ) ^ 2 + ((U ∪ W).card : ℝ) ^ 2 := by
      exact_mod_cast hlt_N
    dsimp only [Φ]
    rw [h1]
    nlinarith
  exact not_lt_of_ge (hyStar_max hyNewK) hΦ_inc

/-- Crossing-supermodular variant of `exists_crossFree_uncross_real` (nondecreasing `∑ p U * y U`). -/
theorem exists_crossFree_uncross_real_supermodular (ℱ : Finset (Finset V)) (hℱ : IsCrossingFamily ℱ)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular ℱ p)
    (y : Finset V → ℝ) (hy_nn : ∀ U, 0 ≤ y U) (hy_supp : ∀ U, 0 < y U → U ∈ ℱ) :
    ∃ y' : Finset V → ℝ,
      (∀ U, 0 ≤ y' U) ∧
      (∀ U, 0 < y' U → U ∈ ℱ) ∧
      IsCrossFree (Finset.univ.filter fun U => 0 < y' U) ∧
      (∑ U ∈ ℱ, y' U = ∑ U ∈ ℱ, y U) ∧
      (∀ v : V, ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y' U =
                ∑ U ∈ ℱ, (if v ∈ U then (1 : ℝ) else 0) * y U) ∧
      (∑ U ∈ ℱ, (p U : ℝ) * y U ≤ ∑ U ∈ ℱ, (p U : ℝ) * y' U) := by
  have hf : IsCrossingSubmodular ℱ (fun U => -p U) := fun U hU W hW hc => by
    have := hp U hU W hW hc; dsimp only; omega
  obtain ⟨y', hnn, hsupp, hcf, hsum, hmarg, hobj⟩ :=
    exists_crossFree_uncross_real ℱ hℱ (fun U => -p U) hf y hy_nn hy_supp
  refine ⟨y', hnn, hsupp, hcf, hsum, hmarg, ?_⟩
  simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at hobj
  linarith

/-- **Pure-Integer Cross-Free Uncrossing Theorem (`ℕ`):**
Every integer weight vector `y : Finset V → ℕ` supported on a crossing family `ℱ` uncrosses
into a cross-free integer vector `y' : Finset V → ℕ` with identical total mass, identical vertex
marginals on every `v`, and nonincreasing crossing-submodular cost `∑ f U * y' U ≤ ∑ f U * y U`. -/
theorem exists_crossFree_uncross_nat (ℱ : Finset (Finset V)) (hℱ : IsCrossingFamily ℱ)
    (f : Finset V → ℤ) (hf : IsCrossingSubmodular ℱ f)
    (y : Finset V → ℕ) (hy_supp : ∀ U, 0 < y U → U ∈ ℱ) :
    ∃ y' : Finset V → ℕ,
      (∀ U, 0 < y' U → U ∈ ℱ) ∧
      IsCrossFree (Finset.univ.filter fun U => 0 < y' U) ∧
      (∑ U ∈ ℱ, y' U = ∑ U ∈ ℱ, y U) ∧
      (∀ v : V, ∑ U ∈ ℱ, (if v ∈ U then y' U else 0) =
                ∑ U ∈ ℱ, (if v ∈ U then y U else 0)) ∧
      (∑ U ∈ ℱ, f U * (y' U : ℤ) ≤ ∑ U ∈ ℱ, f U * (y U : ℤ)) := by
  let S : ℕ := ∑ U ∈ ℱ, y U
  let Valid : (Finset V → ℕ) → Prop := fun y' =>
    (∀ U, 0 < y' U → U ∈ ℱ) ∧
    (∑ U ∈ ℱ, y' U = S) ∧
    (∀ v : V, ∑ U ∈ ℱ, (if v ∈ U then y' U else 0) =
              ∑ U ∈ ℱ, (if v ∈ U then y U else 0)) ∧
    (∑ U ∈ ℱ, f U * (y' U : ℤ) ≤ ∑ U ∈ ℱ, f U * (y U : ℤ))
  let Φ : (Finset V → ℕ) → ℕ := fun y' => ∑ U ∈ ℱ, U.card ^ 2 * y' U
  let M : ℕ := (Fintype.card V) ^ 2 * S
  have hΦ_le : ∀ y', Valid y' → Φ y' ≤ M := by
    intro y' hy'
    calc Φ y' = ∑ U ∈ ℱ, U.card ^ 2 * y' U := rfl
      _ ≤ ∑ U ∈ ℱ, (Fintype.card V) ^ 2 * y' U :=
          Finset.sum_le_sum fun U _ => Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left (Finset.card_le_univ U) 2)
      _ = (Fintype.card V) ^ 2 * ∑ U ∈ ℱ, y' U := by rw [Finset.mul_sum]
      _ = M := by rw [hy'.2.1]
  have hy_valid : Valid y := ⟨hy_supp, rfl, fun _ => rfl, le_rfl⟩
  let P : ℕ → Prop := fun k => ∃ y', Valid y' ∧ Φ y' = k
  obtain ⟨yStar, hyStar_valid, hyStar_Φ⟩ :=
    Nat.findGreatest_spec (P := P) (m := Φ y) (hΦ_le y hy_valid) ⟨y, hy_valid, rfl⟩
  have hyStar_max : ∀ y', Valid y' → Φ y' ≤ Φ yStar := by
    intro y' hy'
    rw [hyStar_Φ]
    exact Nat.le_findGreatest (hΦ_le y' hy') ⟨y', hy', rfl⟩
  refine ⟨yStar, hyStar_valid.1, ?_, hyStar_valid.2.1, hyStar_valid.2.2.1, hyStar_valid.2.2.2⟩
  rw [isCrossFree_iff_no_crossing]
  intro U hU W hW hcross
  have hUpos : 0 < yStar U := (Finset.mem_filter.mp hU).2
  have hWpos : 0 < yStar W := (Finset.mem_filter.mp hW).2
  have hUℱ : U ∈ ℱ := hyStar_valid.1 U hUpos
  have hWℱ : W ∈ ℱ := hyStar_valid.1 W hWpos
  obtain ⟨hIℱ, hUcupℱ⟩ := hℱ U hUℱ W hWℱ hcross
  let δ : ℕ := min (yStar U) (yStar W)
  have hδ_pos : 0 < δ := lt_min hUpos hWpos
  have hδU : δ ≤ yStar U := min_le_left _ _
  have hδW : δ ≤ yStar W := min_le_right _ _
  have hneUW : U ≠ W := crosses_ne hcross
  have hneUI : U ≠ U ∩ W := (crosses_inter_ne_left hcross).symm
  have hneUU : U ≠ U ∪ W := (crosses_union_ne_left hcross).symm
  have hneWI : W ≠ U ∩ W := (crosses_inter_ne_right hcross).symm
  have hneWU : W ≠ U ∪ W := (crosses_union_ne_right hcross).symm
  have hneIU : U ∩ W ≠ U ∪ W := crosses_inter_ne_union hcross
  let yNew : Finset V → ℕ := fun X =>
    if X = U then yStar U - δ
    else if X = W then yStar W - δ
    else if X = U ∩ W then yStar (U ∩ W) + δ
    else if X = U ∪ W then yStar (U ∪ W) + δ
    else yStar X
  have hyNew_cast : ∀ X : Finset V, (yNew X : ℝ) =
      if X = U then (yStar U : ℝ) - (δ : ℝ)
      else if X = W then (yStar W : ℝ) - (δ : ℝ)
      else if X = U ∩ W then (yStar (U ∩ W) : ℝ) + (δ : ℝ)
      else if X = U ∪ W then (yStar (U ∪ W) : ℝ) + (δ : ℝ)
      else (yStar X : ℝ) := by
    intro X
    dsimp only [yNew]
    split_ifs <;> simp [Nat.cast_sub hδU, Nat.cast_sub hδW]
  have hyNew_valid : Valid yNew := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X hXpos
      by_cases hXℱ : X ∈ ℱ
      · exact hXℱ
      · exfalso
        have hXU : X ≠ U := fun h => hXℱ (h ▸ hUℱ)
        have hXW : X ≠ W := fun h => hXℱ (h ▸ hWℱ)
        have hXI : X ≠ U ∩ W := fun h => hXℱ (h ▸ hIℱ)
        have hXcup : X ≠ U ∪ W := fun h => hXℱ (h ▸ hUcupℱ)
        simp only [yNew, hXU, hXW, hXI, hXcup, ite_false] at hXpos
        exact hXℱ (hyStar_valid.1 X hXpos)
    · have h1 := sum_uncross_shift_real ℱ hUℱ hWℱ hIℱ hUcupℱ
        hneUW hneUI hneUU hneWI hneWU hneIU (fun _ => (1 : ℝ)) (fun X => (yStar X : ℝ)) (δ : ℝ)
      have hcast : ((∑ X ∈ ℱ, yNew X : ℕ) : ℝ) = ((S : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        have hrew : ∑ X ∈ ℱ, (yNew X : ℝ) = ∑ X ∈ ℱ, (1 : ℝ) * (yNew X : ℝ) := by simp
        rw [hrew]
        have hcong : ∑ X ∈ ℱ, (1 : ℝ) * (yNew X : ℝ) =
            ∑ X ∈ ℱ, (1 : ℝ) * (if X = U then (yStar U : ℝ) - (δ : ℝ)
              else if X = W then (yStar W : ℝ) - (δ : ℝ)
              else if X = U ∩ W then (yStar (U ∩ W) : ℝ) + (δ : ℝ)
              else if X = U ∪ W then (yStar (U ∪ W) : ℝ) + (δ : ℝ)
              else (yStar X : ℝ)) :=
          Finset.sum_congr rfl fun X _ => by rw [hyNew_cast X]
        rw [hcong, h1]
        have hsumStar : ∑ X ∈ ℱ, (yStar X : ℝ) = (S : ℝ) := by
          exact_mod_cast hyStar_valid.2.1
        simp only [one_mul]
        linarith
      exact_mod_cast hcast
    · intro v
      have h1 := sum_uncross_shift_real ℱ hUℱ hWℱ hIℱ hUcupℱ
        hneUW hneUI hneUU hneWI hneWU hneIU
        (fun X => if v ∈ X then (1 : ℝ) else 0) (fun X => (yStar X : ℝ)) (δ : ℝ)
      have hmod := vertex_indicator_modularity (M := ℝ) U W v
      have hcast : ((∑ X ∈ ℱ, if v ∈ X then yNew X else 0 : ℕ) : ℝ) =
          ((∑ X ∈ ℱ, if v ∈ X then y X else 0 : ℕ) : ℝ) := by
        have hL : ((∑ X ∈ ℱ, if v ∈ X then yNew X else 0 : ℕ) : ℝ) =
            ∑ X ∈ ℱ, (if v ∈ X then (1 : ℝ) else 0) * (yNew X : ℝ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun X _ => by split_ifs <;> simp
        have hR : ((∑ X ∈ ℱ, if v ∈ X then yStar X else 0 : ℕ) : ℝ) =
            ∑ X ∈ ℱ, (if v ∈ X then (1 : ℝ) else 0) * (yStar X : ℝ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun X _ => by split_ifs <;> simp
        have hStar : ((∑ X ∈ ℱ, if v ∈ X then yStar X else 0 : ℕ) : ℝ) =
            ((∑ X ∈ ℱ, if v ∈ X then y X else 0 : ℕ) : ℝ) := by
          exact_mod_cast hyStar_valid.2.2.1 v
        rw [hL]
        have hcong : ∑ X ∈ ℱ, (if v ∈ X then (1 : ℝ) else 0) * (yNew X : ℝ) =
            ∑ X ∈ ℱ, (if v ∈ X then (1 : ℝ) else 0) *
              (if X = U then (yStar U : ℝ) - (δ : ℝ)
              else if X = W then (yStar W : ℝ) - (δ : ℝ)
              else if X = U ∩ W then (yStar (U ∩ W) : ℝ) + (δ : ℝ)
              else if X = U ∪ W then (yStar (U ∪ W) : ℝ) + (δ : ℝ)
              else (yStar X : ℝ)) :=
          Finset.sum_congr rfl fun X _ => by rw [hyNew_cast X]
        rw [hcong, h1, ← hR, hStar, hmod]
        ring
      exact_mod_cast hcast
    · have h1 := sum_uncross_shift_real ℱ hUℱ hWℱ hIℱ hUcupℱ
        hneUW hneUI hneUU hneWI hneWU hneIU
        (fun X => (f X : ℝ)) (fun X => (yStar X : ℝ)) (δ : ℝ)
      have hsub_R : (f (U ∩ W) : ℝ) + (f (U ∪ W) : ℝ) ≤ (f U : ℝ) + (f W : ℝ) := by
        exact_mod_cast hf U hUℱ W hWℱ hcross
      have hStar_R : ∑ X ∈ ℱ, (f X : ℝ) * (yStar X : ℝ) ≤ ∑ X ∈ ℱ, (f X : ℝ) * (y X : ℝ) := by
        exact_mod_cast hyStar_valid.2.2.2
      have hNew_R : ∑ X ∈ ℱ, (f X : ℝ) * (yNew X : ℝ) ≤ ∑ X ∈ ℱ, (f X : ℝ) * (y X : ℝ) := by
        have hcong : ∑ X ∈ ℱ, (f X : ℝ) * (yNew X : ℝ) =
            ∑ X ∈ ℱ, (f X : ℝ) *
              (if X = U then (yStar U : ℝ) - (δ : ℝ)
              else if X = W then (yStar W : ℝ) - (δ : ℝ)
              else if X = U ∩ W then (yStar (U ∩ W) : ℝ) + (δ : ℝ)
              else if X = U ∪ W then (yStar (U ∪ W) : ℝ) + (δ : ℝ)
              else (yStar X : ℝ)) :=
          Finset.sum_congr rfl fun X _ => by rw [hyNew_cast X]
        rw [hcong, h1]
        have hδ_nn : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg δ
        nlinarith
      exact_mod_cast hNew_R
  have hΦ_lt : Φ yStar < Φ yNew := by
    have h1 := sum_uncross_shift_real ℱ hUℱ hWℱ hIℱ hUcupℱ
      hneUW hneUI hneUU hneWI hneWU hneIU
      (fun X => ((X.card : ℝ) ^ 2)) (fun X => (yStar X : ℝ)) (δ : ℝ)
    have hlt_R : (U.card : ℝ) ^ 2 + (W.card : ℝ) ^ 2 <
        ((U ∩ W).card : ℝ) ^ 2 + ((U ∪ W).card : ℝ) ^ 2 := by
      exact_mod_cast crosses_card_sq_strict_lt hcross
    have hδ_pos_R : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ_pos
    have hΦ_R : (Φ yStar : ℝ) < (Φ yNew : ℝ) := by
      have hL : (Φ yNew : ℝ) = ∑ X ∈ ℱ, ((X.card : ℝ) ^ 2) * (yNew X : ℝ) := by
        simp [Φ]
      have hR : (Φ yStar : ℝ) = ∑ X ∈ ℱ, ((X.card : ℝ) ^ 2) * (yStar X : ℝ) := by
        simp [Φ]
      rw [hL, hR]
      have hcong : ∑ X ∈ ℱ, ((X.card : ℝ) ^ 2) * (yNew X : ℝ) =
          ∑ X ∈ ℱ, ((X.card : ℝ) ^ 2) *
            (if X = U then (yStar U : ℝ) - (δ : ℝ)
            else if X = W then (yStar W : ℝ) - (δ : ℝ)
            else if X = U ∩ W then (yStar (U ∩ W) : ℝ) + (δ : ℝ)
            else if X = U ∪ W then (yStar (U ∪ W) : ℝ) + (δ : ℝ)
            else (yStar X : ℝ)) :=
        Finset.sum_congr rfl fun X _ => by rw [hyNew_cast X]
      rw [hcong, h1]
      nlinarith
    exact_mod_cast hΦ_R
  exact absurd (hyStar_max yNew hyNew_valid) (not_le.mpr hΦ_lt)

end CrossingEngine

/-! ## Section 2: Cross-Free Basis Extraction, Signed-Cut TU & Submodular-Flow Integrality -/

section SubmodularFlows

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
/-- **Cross-Free Basis Extraction Theorem (Edmonds–Giles / Schrijver):**
For any crossing-closed finite family `𝒯` and any row map `row : Finset V → (A → ℝ)` that is
modular on crossing pairs in `𝒯`, there exists a cross-free subfamily `ℒ ⊆ 𝒯` whose rows span
the exact same subspace as the rows of `𝒯`. -/
theorem exists_crossFree_span_basis (𝒯 : Finset (Finset V)) (h𝒯 : IsCrossingFamily 𝒯)
    (row : Finset V → A → ℝ)
    (hmod : ∀ U ∈ 𝒯, ∀ W ∈ 𝒯, Crosses U W →
      ∀ a : A, row (U ∩ W) a + row (U ∪ W) a = row U a + row W a) :
    ∃ ℒ : Finset (Finset V),
      ℒ ⊆ 𝒯 ∧
      IsCrossFree ℒ ∧
      Submodule.span ℝ (row '' (ℒ : Set (Finset V))) =
        Submodule.span ℝ (row '' (𝒯 : Set (Finset V))) := by
  let Good : Finset (Finset (Finset V)) :=
    𝒯.powerset.filter fun ℒ =>
      IsCrossFree ℒ ∧ LinearIndependent ℝ (fun U : {U : Finset V // U ∈ ℒ} => row U.1)
  have hemp_good : (∅ : Finset (Finset V)) ∈ Good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset 𝒯), ?_, ?_⟩
    · intro U hU; exact False.elim (Finset.notMem_empty U hU)
    · exact linearIndependent_empty_type
  obtain ⟨ℒ, hℒ_mem, hℒ_max⟩ := Good.exists_max_image Finset.card ⟨∅, hemp_good⟩
  rcases Finset.mem_filter.mp hℒ_mem with ⟨hℒ_pow, hℒ_cf, hℒ_li⟩
  have hℒ_sub : ℒ ⊆ 𝒯 := Finset.mem_powerset.mp hℒ_pow
  refine ⟨ℒ, hℒ_sub, hℒ_cf, le_antisymm
    (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hℒ_sub))) ?_⟩
  rw [Submodule.span_le]
  rintro _ ⟨X₀, hX₀, rfl⟩
  by_contra hnot_span
  let Bad : Finset (Finset V) :=
    𝒯.filter fun X => row X ∉ Submodule.span ℝ (row '' (ℒ : Set (Finset V)))
  have hBad_ne : Bad.Nonempty := ⟨X₀, Finset.mem_filter.mpr ⟨hX₀, hnot_span⟩⟩
  let crossCount : Finset V → ℕ := fun X => (ℒ.filter fun Y => Crosses X Y).card
  obtain ⟨X, hX_bad, hX_min⟩ := Bad.exists_min_image crossCount hBad_ne
  rcases Finset.mem_filter.mp hX_bad with ⟨hX𝒯, hX_nospan⟩
  by_cases hzero : crossCount X = 0
  · -- `X` crosses no set in `ℒ`: adjoin `X` to `ℒ` to contradict maximality of `ℒ.card`.
    have hX_not_mem : X ∉ ℒ := fun hmem =>
      hX_nospan (Submodule.subset_span ⟨X, hmem, rfl⟩)
    have hX_nocross : ∀ Y ∈ ℒ, ¬ Crosses X Y := by
      intro Y hY hc
      have hpos : 0 < crossCount X :=
        Finset.card_pos.mpr ⟨Y, Finset.mem_filter.mpr ⟨hY, hc⟩⟩
      omega
    have hins_cf : IsCrossFree (insert X ℒ) := by
      rw [isCrossFree_iff_no_crossing]
      intro U hU W hW
      rcases Finset.mem_insert.mp hU with rfl | hUℒ <;>
        rcases Finset.mem_insert.mp hW with rfl | hWℒ
      · intro hc; exact crosses_ne hc rfl
      · exact hX_nocross W hWℒ
      · intro hc; exact hX_nocross U hUℒ (crosses_symm hc)
      · exact (isCrossFree_iff_no_crossing ℒ).mp hℒ_cf U hUℒ W hWℒ
    have hins_li : LinearIndependent ℝ
        (fun U : {U : Finset V // U ∈ insert X ℒ} => row U.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hX_mem_ins : X ∈ insert X ℒ := Finset.mem_insert_self X ℒ
      let xSub : {U : Finset V // U ∈ insert X ℒ} := ⟨X, hX_mem_ins⟩
      have hcoeff0 : g xSub = 0 := by
        by_contra hgx
        have hsum_eq : g xSub • row X =
            -(∑ U ∈ (Finset.univ.erase xSub), g U • row U.1) := by
          have h1 := Finset.add_sum_erase Finset.univ (fun U => g U • row U.1) (Finset.mem_univ xSub)
          rw [hg] at h1
          exact eq_neg_of_add_eq_zero_left h1
        have hmem_span : row X ∈ Submodule.span ℝ (row '' (ℒ : Set (Finset V))) := by
          have hrow_eq : row X = (g xSub)⁻¹ • (-(∑ U ∈ Finset.univ.erase xSub, g U • row U.1)) := by
            rw [← hsum_eq, inv_smul_smul₀ hgx]
          rw [hrow_eq]
          refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun U hU => ?_))
          refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          have hne : U ≠ xSub := (Finset.mem_erase.mp hU).1
          have hUℒ : U.1 ∈ ℒ := (Finset.mem_insert.mp U.2).resolve_left
            (fun hEq => hne (Subtype.ext hEq))
          exact ⟨U.1, hUℒ, rfl⟩
        exact hX_nospan hmem_span
      have hsum_rest : ∑ U : {U : Finset V // U ∈ ℒ},
          g ⟨U.1, Finset.mem_insert_of_mem U.2⟩ • row U.1 = 0 := by
        have h1 := Finset.add_sum_erase Finset.univ (fun U => g U • row U.1) (Finset.mem_univ xSub)
        rw [hcoeff0, zero_smul, zero_add] at h1
        rw [← hg, ← h1]
        symm
        refine Finset.sum_bij (fun U hU => ⟨U.1, (Finset.mem_insert.mp U.2).resolve_left
          (fun hEq => (Finset.mem_erase.mp hU).1 (Subtype.ext hEq))⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun U₁ _ U₂ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun U _ => ⟨⟨U.1, Finset.mem_insert_of_mem U.2⟩,
            Finset.mem_erase.mpr ⟨fun hEq => hX_not_mem (by
              have h' : U.1 = X := Subtype.mk.inj hEq
              exact h' ▸ U.2),
              Finset.mem_univ _⟩, rfl⟩)
          (fun U _ => rfl)
      have hrest0 := Fintype.linearIndependent_iff.mp hℒ_li _ hsum_rest
      intro U
      by_cases hUX : U = xSub
      · rw [hUX]; exact hcoeff0
      · have hUℒ : U.1 ∈ ℒ := (Finset.mem_insert.mp U.2).resolve_left
          (fun hEq => hUX (Subtype.ext hEq))
        exact hrest0 ⟨U.1, hUℒ⟩
    have hins_good : insert X ℒ ∈ Good :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hX𝒯 hℒ_sub),
        hins_cf, hins_li⟩
    have hcard_le := hℒ_max (insert X ℒ) hins_good
    rw [Finset.card_insert_of_notMem hX_not_mem] at hcard_le
    omega
  · -- `crossCount X > 0`: pick `Y ∈ ℒ` crossing `X` and descend to `X ∩ Y` or `X ∪ Y`.
    have hpos : 0 < (ℒ.filter fun Y => Crosses X Y).card := Nat.pos_of_ne_zero hzero
    obtain ⟨Y, hY_flt⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_filter.mp hY_flt with ⟨hYℒ, hXY⟩
    have hY𝒯 : Y ∈ 𝒯 := hℒ_sub hYℒ
    obtain ⟨hI𝒯, hU𝒯⟩ := h𝒯 X hX𝒯 Y hY𝒯 hXY
    have hrow_add : row (X ∩ Y) + row (X ∪ Y) = row X + row Y := funext (hmod X hX𝒯 Y hY𝒯 hXY)
    have hY_span : row Y ∈ Submodule.span ℝ (row '' (ℒ : Set (Finset V))) :=
      Submodule.subset_span ⟨Y, hYℒ, rfl⟩
    have hor_bad : row (X ∩ Y) ∉ Submodule.span ℝ (row '' (ℒ : Set (Finset V))) ∨
        row (X ∪ Y) ∉ Submodule.span ℝ (row '' (ℒ : Set (Finset V))) := by
      by_contra hboth
      push Not at hboth
      apply hX_nospan
      have hX_eq : row X = (row (X ∩ Y) + row (X ∪ Y)) - row Y := by
        ext a; have := congrFun hrow_add a; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; linarith
      rw [hX_eq]
      exact Submodule.sub_mem _ (Submodule.add_mem _ hboth.1 hboth.2) hY_span
    have hcount_inter : crossCount (X ∩ Y) < crossCount X := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro Z hZ
        rcases Finset.mem_filter.mp hZ with ⟨hZℒ, hIZ⟩
        refine Finset.mem_filter.mpr ⟨hZℒ, ?_⟩
        by_contra hXZ
        have hZY : ¬ Crosses Z Y := (isCrossFree_iff_no_crossing ℒ).mp hℒ_cf Z hZℒ Y hYℒ
        exact not_crosses_inter_of_not_crosses hXY hZY (fun hc => hXZ (crosses_symm hc))
          (crosses_symm hIZ)
      · intro heq
        have hY_in : Y ∈ ℒ.filter (fun Z => Crosses (X ∩ Y) Z) := heq.symm ▸ hY_flt
        exact not_crosses_inter_right X Y (Finset.mem_filter.mp hY_in).2
    have hcount_union : crossCount (X ∪ Y) < crossCount X := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro Z hZ
        rcases Finset.mem_filter.mp hZ with ⟨hZℒ, hUZ⟩
        refine Finset.mem_filter.mpr ⟨hZℒ, ?_⟩
        by_contra hXZ
        have hZY : ¬ Crosses Z Y := (isCrossFree_iff_no_crossing ℒ).mp hℒ_cf Z hZℒ Y hYℒ
        exact not_crosses_union_of_not_crosses hXY hZY (fun hc => hXZ (crosses_symm hc))
          (crosses_symm hUZ)
      · intro heq
        have hY_in : Y ∈ ℒ.filter (fun Z => Crosses (X ∪ Y) Z) := heq.symm ▸ hY_flt
        exact not_crosses_union_right X Y (Finset.mem_filter.mp hY_in).2
    rcases hor_bad with hI_bad | hU_bad
    · exact absurd (hX_min (X ∩ Y) (Finset.mem_filter.mpr ⟨hI𝒯, hI_bad⟩)) (not_le.mpr hcount_inter)
    · exact absurd (hX_min (X ∪ Y) (Finset.mem_filter.mpr ⟨hU𝒯, hU_bad⟩)) (not_le.mpr hcount_union)

/-- Signed cut incidence entry `1[tail a ∈ U] - 1[head a ∈ U]`. -/
def signedCut (arc : A → V × V) (U : Finset V) (a : A) : ℤ :=
  (if (arc a).1 ∈ U then 1 else 0) - (if (arc a).2 ∈ U then 1 else 0)

/-- Signed cut incidence matrix for a family `ℱ` of vertex subsets. -/
noncomputable def signedCutMatrix (ℱ : Finset (Finset V)) (arc : A → V × V) :
    Matrix {U : Finset V // U ∈ ℱ} A ℤ :=
  fun U a => signedCut arc U.1 a

omit [Fintype V] [Fintype A] [DecidableEq A] in
lemma signedCut_modularity (arc : A → V × V) (U W : Finset V) (a : A) :
    signedCut arc (U ∩ W) a + signedCut arc (U ∪ W) a =
      signedCut arc U a + signedCut arc W a := by
  dsimp only [signedCut]
  by_cases h1 : (arc a).1 ∈ U <;> by_cases h2 : (arc a).1 ∈ W <;>
    by_cases h3 : (arc a).2 ∈ U <;> by_cases h4 : (arc a).2 ∈ W <;>
    simp [h1, h2, h3, h4]

omit [Fintype A] [DecidableEq A] in
lemma signedCut_compl (arc : A → V × V) (U : Finset V) (a : A) :
    signedCut arc (Finset.univ \ U) a = -signedCut arc U a := by
  dsimp only [signedCut]
  by_cases h1 : (arc a).1 ∈ U <;> by_cases h2 : (arc a).2 ∈ U <;> simp [h1, h2]

omit [Fintype V] in
lemma signedCut_eq_dicut_of_isClosedShore {D : MultiDigraph V A} {U : Finset V}
    (hU : IsClosedShore D U) (a : A) :
    signedCut (fun b => (D.src b, D.tgt b)) U a = if a ∈ dicut D U then 1 else 0 := by
  dsimp only [signedCut]
  by_cases hs : D.src a ∈ U <;> by_cases ht : D.tgt a ∈ U
  · simp [hs, ht]
  · simp [hs, ht]
  · exfalso; exact hs (src_mem_of_tgt_mem hU ht)
  · simp [hs, ht]

omit [Fintype V] in
lemma sum_signedCut_eq_sum_div (D : MultiDigraph V A) (U : Finset V) (x : A → ℝ) :
    ∑ a : A, (signedCut (fun b => (D.src b, D.tgt b)) U a : ℝ) * x a =
      ∑ v ∈ U, CutFlow.div D x v := by
  rw [CutFlow.sum_div_eq_sub]
  have hrew : ∀ a : A, (signedCut (fun b => (D.src b, D.tgt b)) U a : ℝ) * x a =
      (if a ∈ outArcs D U then x a else 0) - (if a ∈ inArcs D U then x a else 0) := by
    intro a
    dsimp only [signedCut]
    by_cases hs : D.src a ∈ U <;> by_cases ht : D.tgt a ∈ U <;> simp [hs, ht]
  simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_filter]
  congr 1 <;> (congr 1; ext a; simp)

omit [Fintype A] [DecidableEq A] in
/-- **Cross-Free Signed-Cut Matrix Equitable Row Signing:**
For ANY cross-free family `ℱ` on `V` and ANY arc map `arc : A → V × V` (no dicut restriction!),
the signed cut matrix `signedCutMatrix ℱ arc` satisfies Ghouila-Houri's `HasEquitableRowSigning`. -/
theorem crossFree_signedCut_equitableRowSigning (ℱ : Finset (Finset V))
    (hcf : IsCrossFree ℱ) (arc : A → V × V) :
    HasEquitableRowSigning (signedCutMatrix ℱ arc) := by
  intro S _
  by_cases hV : Nonempty V
  · rcases hV with ⟨r₀⟩
    let norm : Finset V → Finset V := fun U => if r₀ ∈ U then Finset.univ \ U else U
    let sgn : Finset V → ℤ := fun U => if r₀ ∈ U then -1 else 1
    have hnorm_lam : ∀ U ∈ ℱ, ∀ W ∈ ℱ,
        norm U ⊆ norm W ∨ norm W ⊆ norm U ∨ Disjoint (norm U) (norm W) := by
      intro U hU W hW
      rcases hcf U hU W hW with hUW | hWU | hdisj | huniv
      · dsimp only [norm]
        by_cases h1 : r₀ ∈ U <;> by_cases h2 : r₀ ∈ W
        · simp only [h1, h2, ite_true]
          exact Or.inr (Or.inl (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hUW))
        · exact False.elim (h2 (hUW h1))
        · simp only [h1, h2, ite_false, ite_true]
          exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hxU hxW =>
            (Finset.mem_sdiff.mp hxW).2 (hUW hxU)))
        · simp only [h1, h2, ite_false]; exact Or.inl hUW
      · dsimp only [norm]
        by_cases h1 : r₀ ∈ U <;> by_cases h2 : r₀ ∈ W
        · simp only [h1, h2, ite_true]
          exact Or.inl (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hWU)
        · simp only [h1, h2, ite_true, ite_false]
          exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hxU hxW =>
            (Finset.mem_sdiff.mp hxU).2 (hWU hxW)))
        · exact False.elim (h1 (hWU h2))
        · simp only [h1, h2, ite_false]; exact Or.inr (Or.inl hWU)
      · dsimp only [norm]
        by_cases h1 : r₀ ∈ U <;> by_cases h2 : r₀ ∈ W
        · exact False.elim (Finset.disjoint_left.mp hdisj h1 h2)
        · simp only [h1, h2, ite_true, ite_false]
          exact Or.inr (Or.inl (fun x hxW => Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ x, fun hxU => Finset.disjoint_left.mp hdisj hxU hxW⟩))
        · simp only [h1, h2, ite_false, ite_true]
          exact Or.inl (fun x hxU => Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ x, fun hxW => Finset.disjoint_left.mp hdisj hxU hxW⟩)
        · simp only [h1, h2, ite_false]; exact Or.inr (Or.inr hdisj)
      · dsimp only [norm]
        have hmem_or : ∀ x : V, x ∈ U ∨ x ∈ W := fun x => by
          simpa [Finset.mem_union] using (Finset.ext_iff.mp huniv x).mpr (Finset.mem_univ x)
        by_cases h1 : r₀ ∈ U <;> by_cases h2 : r₀ ∈ W
        · simp only [h1, h2, ite_true]
          refine Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hx1 hx2 => ?_))
          rcases hmem_or x with hU' | hW'
          · exact (Finset.mem_sdiff.mp hx1).2 hU'
          · exact (Finset.mem_sdiff.mp hx2).2 hW'
        · simp only [h1, h2, ite_true, ite_false]
          refine Or.inl fun x hx1 => ?_
          rcases hmem_or x with hU' | hW'
          · exact False.elim ((Finset.mem_sdiff.mp hx1).2 hU')
          · exact hW'
        · simp only [h1, h2, ite_false, ite_true]
          refine Or.inr (Or.inl fun x hx2 => ?_)
          rcases hmem_or x with hU' | hW'
          · exact hU'
          · exact False.elim ((Finset.mem_sdiff.mp hx2).2 hW')
        · exfalso
          rcases hmem_or r₀ with h | h <;> tauto
    have hsgn_cut : ∀ (U : Finset V) (a : A),
        signedCut arc U a = sgn U * signedCut arc (norm U) a := by
      intro U a
      dsimp only [sgn, norm]
      split_ifs
      · rw [signedCut_compl]; ring
      · ring
    let Spaired := S.filter fun U => ∃ U' ∈ S, U' ≠ U ∧ norm U'.1 = norm U.1
    let Ssingle := S.filter fun U => ¬ ∃ U' ∈ S, U' ≠ U ∧ norm U'.1 = norm U.1
    let ℒ : Finset (Finset V) := Ssingle.image (fun U => norm U.1)
    have hℒ_lam : IsLaminar ℒ := fun X hX Y hY => by
      rcases Finset.mem_image.mp hX with ⟨U, _, rfl⟩
      rcases Finset.mem_image.mp hY with ⟨W, _, rfl⟩
      exact hnorm_lam U.1 U.2 W.1 W.2
    have hcomp_of_norm_eq : ∀ {U U' : {U : Finset V // U ∈ ℱ}},
        U' ≠ U → norm U'.1 = norm U.1 → U'.1 = Finset.univ \ U.1 := by
      intro U U' hne hnorm_eq
      dsimp only [norm] at hnorm_eq
      by_cases h1 : r₀ ∈ U'.1 <;> by_cases h2 : r₀ ∈ U.1
      · simp only [h1, h2, ite_true] at hnorm_eq
        exfalso; apply hne; apply Subtype.ext; ext x
        have hx := Finset.ext_iff.mp hnorm_eq x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
        tauto
      · simp only [h1, h2, ite_true, ite_false] at hnorm_eq
        ext x
        have hx := Finset.ext_iff.mp hnorm_eq x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        tauto
      · simp only [h1, h2, ite_false, ite_true] at hnorm_eq
        exact hnorm_eq
      · simp only [h1, h2, ite_false] at hnorm_eq
        exact False.elim (hne (Subtype.ext hnorm_eq))
    let ε : {U : Finset V // U ∈ ℱ} → ℤ := fun U =>
      if U ∈ Spaired then 1 else sgn U.1 * (-1 : ℤ) ^ (laminarDepth ℒ (norm U.1))
    refine ⟨ε, fun U _ => ?_, fun a => ?_⟩
    · dsimp only [ε]
      split_ifs
      · exact Or.inl rfl
      · have hp := (mem_pm_one_zero_iff ((-1 : ℤ) ^ laminarDepth ℒ (norm U.1))).mp
          (neg_one_pow_mem_pm_one_zero _)
        have hne : (-1 : ℤ) ^ laminarDepth ℒ (norm U.1) ≠ 0 := by positivity
        dsimp only [sgn]
        split_ifs <;> rcases hp with h | h | h <;> simp [h] at hne ⊢
    · rw [← Finset.sum_filter_add_sum_filter_not S
        (fun U => ∃ U' ∈ S, U' ≠ U ∧ norm U'.1 = norm U.1)]
      -- Paired complementary shores cancel identically under `ε = 1` via `Finset.sum_involution`.
      have hzero_p : ∑ U ∈ Spaired, ε U * signedCutMatrix ℱ arc U a = 0 := by
        let g : {U : Finset V // U ∈ ℱ} → {U : Finset V // U ∈ ℱ} :=
          fun U => if h : Finset.univ \ U.1 ∈ ℱ then ⟨Finset.univ \ U.1, h⟩ else U
        have hg_pair : ∀ U ∈ Spaired,
            Finset.univ \ U.1 ∈ ℱ ∧ g U ∈ Spaired ∧ g U ≠ U ∧ (g U).1 = Finset.univ \ U.1 := by
          intro U hU
          rcases Finset.mem_filter.mp hU with ⟨hUS, ⟨U', hU'S, hne, hnorm⟩⟩
          have hcomp : U'.1 = Finset.univ \ U.1 := hcomp_of_norm_eq hne hnorm
          have hmemℱ : Finset.univ \ U.1 ∈ ℱ := hcomp ▸ U'.2
          have hg_eq : g U = U' := Subtype.ext (by simp [g, hmemℱ, hcomp])
          refine ⟨hmemℱ, ?_, hg_eq ▸ hne, by simp [g, hmemℱ]⟩
          rw [hg_eq]
          exact Finset.mem_filter.mpr ⟨hU'S, ⟨U, hUS, hne.symm, hnorm.symm⟩⟩
        refine Finset.sum_involution (fun U _ => g U) ?_ ?_ ?_ ?_
        · intro U hU
          obtain ⟨_, hgS, _, hgval⟩ := hg_pair U hU
          simp only [ε, hU, hgS, ite_true, one_mul, signedCutMatrix, hgval, signedCut_compl]
          ring
        · intro U hU _
          exact (hg_pair U hU).2.2.1
        · intro U hU
          exact (hg_pair U hU).2.1
        · intro U hU
          obtain ⟨_, hgS, _, hgval⟩ := hg_pair U hU
          obtain ⟨_, _, _, hggval⟩ := hg_pair (g U) hgS
          apply Subtype.ext
          rw [hggval, hgval]
          ext x
          simp
      change (∑ U ∈ Spaired, ε U * signedCutMatrix ℱ arc U a) +
          (∑ U ∈ Ssingle, ε U * signedCutMatrix ℱ arc U a) ∈ ({-1, 0, 1} : Set ℤ)
      rw [hzero_p, zero_add]
      have hinj : ∀ U₁ ∈ Ssingle, ∀ U₂ ∈ Ssingle, norm U₁.1 = norm U₂.1 → U₁ = U₂ := by
        intro U₁ hU₁ U₂ hU₂ heq
        by_contra hne
        exact (Finset.mem_filter.mp hU₁).2 ⟨U₂, (Finset.mem_filter.mp hU₂).1, Ne.symm hne, heq.symm⟩
      have hsingle_rew : ∑ U ∈ Ssingle, ε U * signedCutMatrix ℱ arc U a =
          (∑ L ∈ ℒ, (-1 : ℤ) ^ (laminarDepth ℒ L) * (if (arc a).1 ∈ L then 1 else 0)) -
          (∑ L ∈ ℒ, (-1 : ℤ) ^ (laminarDepth ℒ L) * (if (arc a).2 ∈ L then 1 else 0)) := by
        dsimp only [ℒ]
        rw [Finset.sum_image hinj, Finset.sum_image hinj, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hnotp : U ∉ Spaired := fun hp => (Finset.mem_filter.mp hU).2 (Finset.mem_filter.mp hp).2
        simp only [ε, hnotp, ite_false, signedCutMatrix]
        rw [hsgn_cut U.1 a]
        have hsgn_sq : sgn U.1 * sgn U.1 = 1 := by dsimp only [sgn]; split_ifs <;> decide
        dsimp only [signedCut]
        calc sgn U.1 * (-1 : ℤ) ^ laminarDepth ℒ (norm U.1) *
              (sgn U.1 * ((if (arc a).1 ∈ norm U.1 then 1 else 0) -
                          (if (arc a).2 ∈ norm U.1 then 1 else 0)))
            = (sgn U.1 * sgn U.1) * ((-1 : ℤ) ^ laminarDepth ℒ (norm U.1) *
                ((if (arc a).1 ∈ norm U.1 then 1 else 0) -
                 (if (arc a).2 ∈ norm U.1 then 1 else 0))) := by ring
          _ = (-1 : ℤ) ^ laminarDepth ℒ (norm U.1) * (if (arc a).1 ∈ norm U.1 then 1 else 0) -
              (-1 : ℤ) ^ laminarDepth ℒ (norm U.1) * (if (arc a).2 ∈ norm U.1 then 1 else 0) := by
                rw [hsgn_sq, one_mul]; ring
      have hsum1 : ∑ L ∈ ℒ, (-1 : ℤ) ^ (laminarDepth ℒ L) * (if (arc a).1 ∈ L then 1 else 0) =
          if (ℒ.filter (fun U => (arc a).1 ∈ U)).card % 2 = 1 then 1 else 0 := by
        have h := laminar_alternating_vertex_sum ℒ hℒ_lam (arc a).1
        convert h using 1
        · refine Finset.sum_congr rfl fun L _ => by split_ifs <;> rfl
        · congr 1; congr 1; congr 1; congr 1; ext U; simp
      have hsum2 : ∑ L ∈ ℒ, (-1 : ℤ) ^ (laminarDepth ℒ L) * (if (arc a).2 ∈ L then 1 else 0) =
          if (ℒ.filter (fun U => (arc a).2 ∈ U)).card % 2 = 1 then 1 else 0 := by
        have h := laminar_alternating_vertex_sum ℒ hℒ_lam (arc a).2
        convert h using 1
        · refine Finset.sum_congr rfl fun L _ => by split_ifs <;> rfl
        · congr 1; congr 1; congr 1; congr 1; ext U; simp
      rw [hsingle_rew, hsum1, hsum2]
      split_ifs <;> decide
  · refine ⟨fun _ => 1, fun _ _ => Or.inl rfl, fun a => False.elim (hV ⟨(arc a).1⟩)⟩

omit [Fintype A] [DecidableEq A] in
/-- **Cross-Free Signed-Cut Matrix Total Unimodularity:**
For ANY cross-free family `ℱ` on `V` and ANY arc map `arc : A → V × V`, the signed cut matrix
`signedCutMatrix ℱ arc` is totally unimodular. -/
theorem crossFree_signedCut_isTotallyUnimodular (ℱ : Finset (Finset V))
    (hcf : IsCrossFree ℱ) (arc : A → V × V) :
    IsTotallyUnimodular (signedCutMatrix ℱ arc) :=
  isTotallyUnimodular_of_equitableRowSigning (crossFree_signedCut_equitableRowSigning ℱ hcf arc)

/-- **Extreme-Point Trivial-Kernel Lemma for General Box Polyhedra:**
Delegated to `DATG.Core.CutFlow.boxPoly_exists_min_trivial_tight_kernel`. -/
theorem boxPoly_exists_min_trivial_tight_kernel {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C]
    (M : Matrix R C ℤ) (l u : C → ℤ) (L U : R → ℤ) (w : C → ℝ)
    (hne : (BoxPoly M l u L U).Nonempty) :
    ∃ xStar ∈ BoxPoly M l u L U,
      (∀ x ∈ BoxPoly M l u L U, ∑ c : C, w c * xStar c ≤ ∑ c : C, w c * x c) ∧
      ∀ d : C → ℝ,
        (∀ c : C, (xStar c = (l c : ℝ) ∨ xStar c = (u c : ℝ)) → d c = 0) →
        (∀ r : R, ((∑ c : C, (M r c : ℝ) * xStar c = (L r : ℝ)) ∨
                   (∑ c : C, (M r c : ℝ) * xStar c = (U r : ℝ))) →
          ∑ c : C, (M r c : ℝ) * d c = 0) →
        d = 0 :=
  CutFlow.boxPoly_exists_min_trivial_tight_kernel M l u L U w hne

/-- **Master Crossing-Tight Box-Polyhedron Integrality Theorem:**
For any `arc : A → V × V`, any family `ℱ`, integer bounds `l, u, L, U`, and real cost `w`, if the
tight rows at every point `x` of `BoxPoly (signedCutMatrix ℱ arc) l u L U` form a crossing family,
then `w · x` attains its minimum at an **integer** vector `z : A → ℤ`! -/
theorem crossing_tight_boxPoly_exists_int_min (ℱ : Finset (Finset V)) (arc : A → V × V)
    (l u : A → ℤ) (L U : {X : Finset V // X ∈ ℱ} → ℤ) (w : A → ℝ)
    (hne : (BoxPoly (signedCutMatrix ℱ arc) l u L U).Nonempty)
    (htight_cross : ∀ x ∈ BoxPoly (signedCutMatrix ℱ arc) l u L U,
      IsCrossingFamily (ℱ.filter fun X =>
        ∃ hX : X ∈ ℱ,
          (∑ a : A, (signedCut arc X a : ℝ) * x a = (L ⟨X, hX⟩ : ℝ)) ∨
          (∑ a : A, (signedCut arc X a : ℝ) * x a = (U ⟨X, hX⟩ : ℝ)))) :
    ∃ z : A → ℤ,
      (fun a => (z a : ℝ)) ∈ BoxPoly (signedCutMatrix ℱ arc) l u L U ∧
      ∀ x ∈ BoxPoly (signedCutMatrix ℱ arc) l u L U,
        ∑ a : A, w a * (z a : ℝ) ≤ ∑ a : A, w a * x a := by
  obtain ⟨xStar, hxStarP, hxStar_min, hker⟩ :=
    CutFlow.boxPoly_exists_min_trivial_tight_kernel (signedCutMatrix ℱ arc) l u L U w hne
  let 𝒯 : Finset (Finset V) := ℱ.filter fun X =>
    ∃ hX : X ∈ ℱ,
      (∑ a : A, (signedCut arc X a : ℝ) * xStar a = (L ⟨X, hX⟩ : ℝ)) ∨
      (∑ a : A, (signedCut arc X a : ℝ) * xStar a = (U ⟨X, hX⟩ : ℝ))
  have h𝒯_cross : IsCrossingFamily 𝒯 := htight_cross xStar hxStarP
  let row : Finset V → A → ℝ := fun X a => (signedCut arc X a : ℝ)
  have hmod : ∀ X ∈ 𝒯, ∀ Y ∈ 𝒯, Crosses X Y →
      ∀ a : A, row (X ∩ Y) a + row (X ∪ Y) a = row X a + row Y a := fun X _ Y _ _ a => by
    dsimp only [row]
    exact_mod_cast signedCut_modularity arc X Y a
  obtain ⟨ℒ, hℒ_sub, hℒ_cf, hℒ_span⟩ := exists_crossFree_span_basis 𝒯 h𝒯_cross row hmod
  have hℒ_ℱ : ∀ X : {X : Finset V // X ∈ ℒ}, X.1 ∈ ℱ := fun X =>
    (Finset.mem_filter.mp (hℒ_sub X.2)).1
  let l' : A → ℤ := fun a => if xStar a = (u a : ℝ) then u a else l a
  let u' : A → ℤ := fun a => if xStar a = (l a : ℝ) then l a else u a
  let rhsL : {X : Finset V // X ∈ ℒ} → ℤ := fun X =>
    if ∑ a : A, (signedCut arc X.1 a : ℝ) * xStar a = (L ⟨X.1, hℒ_ℱ X⟩ : ℝ)
    then L ⟨X.1, hℒ_ℱ X⟩ else U ⟨X.1, hℒ_ℱ X⟩
  have hxStar_in_sub : xStar ∈ BoxPoly (signedCutMatrix ℒ arc) l' u' rhsL rhsL := by
    refine ⟨fun a => ?_, fun X => ?_⟩
    · have ⟨hlo, hhi⟩ := hxStarP.1 a
      dsimp only [l', u']
      constructor <;> (split_ifs <;> linarith)
    · have hX𝒯 := Finset.mem_filter.mp (hℒ_sub X.2)
      rcases hX𝒯.2 with ⟨hXℱ, heqL | heqU⟩
      · simp only [signedCutMatrix, rhsL, heqL, ite_true, le_rfl, and_self]
      · dsimp only [rhsL, signedCutMatrix]
        split_ifs with hL
        · simp [hL]
        · simp [heqU]
  have hTU : IsTotallyUnimodular (signedCutMatrix ℒ arc) :=
    crossFree_signedCut_isTotallyUnimodular ℒ hℒ_cf arc
  obtain ⟨z, hz_box, _⟩ := tu_box_polytope_exists_int_min hTU l' u' rhsL rhsL
    (fun _ => 0) ⟨xStar, hxStar_in_sub⟩
  have hz_eq : (fun a => (z a : ℝ)) = xStar := by
    let d : A → ℝ := fun a => (z a : ℝ) - xStar a
    have hd_zero : d = 0 := by
      apply hker d
      · intro a ha
        have ⟨hlo, hhi⟩ := hz_box.1 a
        dsimp only [l', u'] at hlo hhi
        have hzeq : (z a : ℝ) = xStar a := by
          rcases ha with h1 | h2
          · split_ifs at hlo hhi <;> linarith
          · split_ifs at hlo hhi <;> linarith
        simp [d, hzeq]
      · intro r hr
        have hr𝒯 : r.1 ∈ 𝒯 := Finset.mem_filter.mpr ⟨r.2, ⟨r.2, hr⟩⟩
        have hmem_span : row r.1 ∈ Submodule.span ℝ (row '' (ℒ : Set (Finset V))) := by
          rw [hℒ_span]
          exact Submodule.subset_span ⟨r.1, hr𝒯, rfl⟩
        -- Linear functional `φ v = ∑ a, v a * d a` vanishes on `row '' ℒ`, hence on `row r.1`!
        let φ : (A → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun v => ∑ a : A, v a * d a
            map_add' := fun v₁ v₂ => by
              simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c v => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring }
        have hφ_ker : Submodule.span ℝ (row '' (ℒ : Set (Finset V))) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]
          rintro _ ⟨X, hXℒ, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          have hzX := hz_box.2 ⟨X, hXℒ⟩
          have hxX := hxStar_in_sub.2 ⟨X, hXℒ⟩
          have hz_eqX : ∑ a : A, (signedCut arc X a : ℝ) * (z a : ℝ) = (rhsL ⟨X, hXℒ⟩ : ℝ) :=
            le_antisymm hzX.2 hzX.1
          have hx_eqX : ∑ a : A, (signedCut arc X a : ℝ) * xStar a = (rhsL ⟨X, hXℒ⟩ : ℝ) :=
            le_antisymm hxX.2 hxX.1
          change ∑ a : A, (signedCut arc X a : ℝ) * ((z a : ℝ) - xStar a) = 0
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          linarith
        exact hφ_ker hmem_span
    funext a
    have ha := congrFun hd_zero a
    simp only [d, Pi.zero_apply] at ha
    linarith
  exact ⟨z, hz_eq.symm ▸ hxStarP, fun x hx => by
    have hpt : ∀ a, (z a : ℝ) = xStar a := congrFun hz_eq
    simp_rw [hpt]
    exact hxStar_min x hx⟩

/-- **Edmonds–Giles Submodular Flow Polyhedron:**
`{x : A → ℝ | l ≤ x ≤ u ∧ ∀ U ∈ ℱ, (∂_D x)(U) ≤ f(U)}`. -/
def SubmodularFlowPoly (D : MultiDigraph V A) (ℱ : Finset (Finset V))
    (f : Finset V → ℤ) (l u : A → ℤ) : Set (A → ℝ) :=
  {x | (∀ a : A, (l a : ℝ) ≤ x a ∧ x a ≤ (u a : ℝ)) ∧
       (∀ U ∈ ℱ, (∑ v ∈ U, CutFlow.div D x v) ≤ (f U : ℝ))}

/-- **Edmonds–Giles Supermodular Flow Polyhedron:**
`{x : A → ℝ | l ≤ x ≤ u ∧ ∀ U ∈ ℱ, p(U) ≤ (∂_D x)(U)}`. -/
def SupermodularFlowPoly (D : MultiDigraph V A) (ℱ : Finset (Finset V))
    (p : Finset V → ℤ) (l u : A → ℤ) : Set (A → ℝ) :=
  {x | (∀ a : A, (l a : ℝ) ≤ x a ∧ x a ≤ (u a : ℝ)) ∧
       (∀ U ∈ ℱ, (p U : ℝ) ≤ ∑ v ∈ U, CutFlow.div D x v)}

/-- **Edmonds–Giles Submodular Flow Integrality Theorem (1977):**
For any finite directed multigraph `D`, any crossing family `ℱ`, any crossing-submodular
`f : Finset V → ℤ`, integer box bounds `l, u`, and arbitrary real linear objective `c : A → ℝ`,
whenever `SubmodularFlowPoly D ℱ f l u` is nonempty, the minimum of `∑ a, c a * x a` is attained
at an **integer** flow `z : A → ℤ`. -/
theorem edmonds_giles_submodular_flow_int_min (D : MultiDigraph V A)
    (ℱ : Finset (Finset V)) (hℱ : IsCrossingFamily ℱ)
    (f : Finset V → ℤ) (hf : IsCrossingSubmodular ℱ f)
    (l u : A → ℤ) (c : A → ℝ)
    (hne : (SubmodularFlowPoly D ℱ f l u).Nonempty) :
    ∃ z : A → ℤ,
      (fun a => (z a : ℝ)) ∈ SubmodularFlowPoly D ℱ f l u ∧
      ∀ x ∈ SubmodularFlowPoly D ℱ f l u,
        ∑ a : A, c a * (z a : ℝ) ≤ ∑ a : A, c a * x a := by
  let arc : A → V × V := fun a => (D.src a, D.tgt a)
  let M_bnd : ℤ := (∑ a : A, (|l a| + |u a|)) + 1
  have hstrict_lo : ∀ (x : A → ℝ), (∀ a, (l a : ℝ) ≤ x a ∧ x a ≤ (u a : ℝ)) →
      ∀ X : Finset V, ((-M_bnd : ℤ) : ℝ) < ∑ a : A, (signedCut arc X a : ℝ) * x a := by
    intro x hx X
    have hterm : ∀ a : A, -((|l a| + |u a| : ℤ) : ℝ) ≤ (signedCut arc X a : ℝ) * x a := by
      intro a
      have ⟨hlo, hhi⟩ := hx a
      have habs_l : -(|l a| : ℝ) ≤ (l a : ℝ) := neg_abs_le _
      have habs_u : (u a : ℝ) ≤ (|u a| : ℝ) := le_abs_self _
      have hl_nn : (0 : ℝ) ≤ (|l a| : ℝ) := abs_nonneg _
      have hu_nn : (0 : ℝ) ≤ (|u a| : ℝ) := abs_nonneg _
      have hsc : signedCut arc X a = -1 ∨ signedCut arc X a = 0 ∨ signedCut arc X a = 1 := by
        dsimp only [signedCut]; split_ifs <;> omega
      push_cast
      rcases hsc with h | h | h <;> rw [h] <;> simp <;> linarith
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
    simp only [Finset.sum_neg_distrib] at hsum
    have hM_cast : ((-M_bnd : ℤ) : ℝ) = -(∑ a : A, ((|l a| + |u a| : ℤ) : ℝ)) - 1 := by
      dsimp only [M_bnd]; push_cast; ring
    linarith
  have hpoly_eq : BoxPoly (signedCutMatrix ℱ arc) l u (fun _ => -M_bnd) (fun X => f X.1) =
      SubmodularFlowPoly D ℱ f l u := by
    ext x
    constructor
    · intro ⟨hbox, hrow⟩
      refine ⟨hbox, fun U hU => ?_⟩
      rw [← sum_signedCut_eq_sum_div]
      exact (hrow ⟨U, hU⟩).2
    · intro ⟨hbox, hsub⟩
      refine ⟨hbox, fun X => ⟨le_of_lt (hstrict_lo x hbox X.1), ?_⟩⟩
      change ∑ a : A, (signedCut arc X.1 a : ℝ) * x a ≤ (f X.1 : ℝ)
      rw [sum_signedCut_eq_sum_div]
      exact hsub X.1 X.2
  rw [← hpoly_eq] at hne ⊢
  refine crossing_tight_boxPoly_exists_int_min ℱ arc l u (fun _ => -M_bnd) (fun X => f X.1) c hne ?_
  intro x hxP U hU W hW hcross
  rcases Finset.mem_filter.mp hU with ⟨hUℱ, ⟨hUℱ', hUeq⟩⟩
  rcases Finset.mem_filter.mp hW with ⟨hWℱ, ⟨hWℱ', hWeq⟩⟩
  have hU_hi : ∑ a : A, (signedCut arc U a : ℝ) * x a = (f U : ℝ) :=
    hUeq.resolve_left (ne_of_gt (hstrict_lo x hxP.1 U))
  have hW_hi : ∑ a : A, (signedCut arc W a : ℝ) * x a = (f W : ℝ) :=
    hWeq.resolve_left (ne_of_gt (hstrict_lo x hxP.1 W))
  obtain ⟨hIℱ, hUcupℱ⟩ := hℱ U hUℱ W hWℱ hcross
  have hI_le : ∑ a : A, (signedCut arc (U ∩ W) a : ℝ) * x a ≤ (f (U ∩ W) : ℝ) :=
    (hxP.2 ⟨U ∩ W, hIℱ⟩).2
  have hUcup_le : ∑ a : A, (signedCut arc (U ∪ W) a : ℝ) * x a ≤ (f (U ∪ W) : ℝ) :=
    (hxP.2 ⟨U ∪ W, hUcupℱ⟩).2
  have hmod_sum : (∑ a : A, (signedCut arc (U ∩ W) a : ℝ) * x a) +
      (∑ a : A, (signedCut arc (U ∪ W) a : ℝ) * x a) =
      (∑ a : A, (signedCut arc U a : ℝ) * x a) +
      (∑ a : A, (signedCut arc W a : ℝ) * x a) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← add_mul, ← add_mul]
    congr 1
    exact_mod_cast signedCut_modularity arc U W a
  have hf_R : (f (U ∩ W) : ℝ) + (f (U ∪ W) : ℝ) ≤ (f U : ℝ) + (f W : ℝ) := by
    exact_mod_cast hf U hUℱ W hWℱ hcross
  refine ⟨Finset.mem_filter.mpr ⟨hIℱ, ⟨hIℱ, Or.inr (by linarith)⟩⟩,
          Finset.mem_filter.mpr ⟨hUcupℱ, ⟨hUcupℱ, Or.inr (by linarith)⟩⟩⟩

/-- **Edmonds–Giles Supermodular Flow Integrality Theorem (1977):**
Dual lower-bound form for any crossing-supermodular `p : Finset V → ℤ`. -/
theorem edmonds_giles_supermodular_flow_int_min (D : MultiDigraph V A)
    (ℱ : Finset (Finset V)) (hℱ : IsCrossingFamily ℱ)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular ℱ p)
    (l u : A → ℤ) (c : A → ℝ)
    (hne : (SupermodularFlowPoly D ℱ p l u).Nonempty) :
    ∃ z : A → ℤ,
      (fun a => (z a : ℝ)) ∈ SupermodularFlowPoly D ℱ p l u ∧
      ∀ x ∈ SupermodularFlowPoly D ℱ p l u,
        ∑ a : A, c a * (z a : ℝ) ≤ ∑ a : A, c a * x a := by
  let Drev : MultiDigraph V A := ⟨D.tgt, D.src, fun a h => D.loopless a h.symm⟩
  have hdiv_rev : ∀ (x : A → ℝ) (v : V), CutFlow.div Drev x v = -CutFlow.div D x v := by
    intro x v
    have ho : outArcs Drev {v} = inArcs D {v} := by ext a; simp [Drev, and_comm]
    have hi : inArcs Drev {v} = outArcs D {v} := by ext a; simp [Drev, and_comm]
    simp only [CutFlow.div, ho, hi]
    ring
  have hf : IsCrossingSubmodular ℱ (fun U => -p U) := fun U hU W hW hc => by
    have := hp U hU W hW hc; dsimp only; omega
  have hpoly_eq : SubmodularFlowPoly Drev ℱ (fun U => -p U) l u =
      SupermodularFlowPoly D ℱ p l u := by
    ext x
    simp only [SubmodularFlowPoly, SupermodularFlowPoly, Set.mem_ofPred_eq, hdiv_rev,
      Finset.sum_neg_distrib, Int.cast_neg, neg_le_neg_iff]
  rw [← hpoly_eq] at hne ⊢
  exact edmonds_giles_submodular_flow_int_min Drev ℱ hℱ (fun U => -p U) hf l u c hne

/-- **Frank's Crossing-Supermodular Cross-Free Dual Integrality / Rounding Theorem:**
For any `arc : A → V × V`, any crossing family `ℱ`, any crossing-supermodular `p : Finset V → ℤ`,
integer two-sided arc-load bounds `L, U_hi : A → ℤ`, and any nonnegative real dual vector
`y : Finset V → ℝ` supported on `ℱ` with `L a ≤ ∑ U ∈ ℱ, signedCut arc U a * y U ≤ U_hi a`,
there exists a **cross-free integer** dual vector `z : Finset V → ℕ` supported on `ℱ` satisfying
the same arc-load bounds and `∑ U ∈ ℱ, p U * y U ≤ ∑ U ∈ ℱ, p U * z U`. -/
theorem frank_crossing_supermodular_dual_rounding (arc : A → V × V)
    (ℱ : Finset (Finset V)) (hℱ : IsCrossingFamily ℱ)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular ℱ p)
    (L U_hi : A → ℤ) (y : Finset V → ℝ)
    (hy_nn : ∀ U, 0 ≤ y U) (hy_supp : ∀ U, 0 < y U → U ∈ ℱ)
    (hload : ∀ a : A, (L a : ℝ) ≤ (∑ U ∈ ℱ, (signedCut arc U a : ℝ) * y U) ∧
                      (∑ U ∈ ℱ, (signedCut arc U a : ℝ) * y U) ≤ (U_hi a : ℝ)) :
    ∃ z : Finset V → ℕ,
      (∀ U, 0 < z U → U ∈ ℱ) ∧
      IsCrossFree (Finset.univ.filter fun U => 0 < z U) ∧
      (∀ a : A, L a ≤ (∑ U ∈ ℱ, signedCut arc U a * (z U : ℤ)) ∧
                (∑ U ∈ ℱ, signedCut arc U a * (z U : ℤ)) ≤ U_hi a) ∧
      (∑ U ∈ ℱ, (p U : ℝ) * y U ≤ ∑ U ∈ ℱ, (p U : ℝ) * (z U : ℝ)) := by
  obtain ⟨y', hy'_nn, hy'_supp, hy'_cf, hy'_sum, hy'_marg, hy'_obj⟩ :=
    exists_crossFree_uncross_real_supermodular ℱ hℱ p hp y hy_nn hy_supp
  let ℒ : Finset (Finset V) := Finset.univ.filter fun U => 0 < y' U
  have hℒ_sub : ℒ ⊆ ℱ := fun U hU => hy'_supp U (Finset.mem_filter.mp hU).2
  have hy'_zero_of_not_mem : ∀ U, U ∉ ℒ → y' U = 0 := fun U hU => by
    have hle : y' U ≤ 0 := not_lt.mp fun hpos => hU (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hpos⟩)
    exact le_antisymm hle (hy'_nn U)
  have hload_eq : ∀ a : A,
      ∑ U : {U : Finset V // U ∈ ℒ}, ((signedCutMatrix ℒ arc)ᵀ a U : ℝ) * y' U.1 =
      ∑ U ∈ ℱ, (signedCut arc U a : ℝ) * y U := by
    intro a
    have h1 : ∑ U : {U : Finset V // U ∈ ℒ}, ((signedCutMatrix ℒ arc)ᵀ a U : ℝ) * y' U.1 =
        ∑ U ∈ ℱ, (signedCut arc U a : ℝ) * y' U := by
      trans ∑ U ∈ ℒ, (signedCut arc U a : ℝ) * y' U
      · rw [← Finset.sum_attach ℒ]
        rfl
      · refine Finset.sum_subset hℒ_sub fun U _ hUnot => ?_
        rw [hy'_zero_of_not_mem U hUnot, mul_zero]
    rw [h1]
    have hsplit : ∀ w : Finset V → ℝ, ∑ U ∈ ℱ, (signedCut arc U a : ℝ) * w U =
        (∑ U ∈ ℱ, (if (arc a).1 ∈ U then (1 : ℝ) else 0) * w U) -
        (∑ U ∈ ℱ, (if (arc a).2 ∈ U then (1 : ℝ) else 0) * w U) := by
      intro w
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun U _ => ?_
      dsimp only [signedCut]; push_cast; ring
    rw [hsplit y', hsplit y, hy'_marg (arc a).1, hy'_marg (arc a).2]
  let B : ℤ := (Nat.ceil (∑ U ∈ ℱ, y' U) : ℤ) + 1
  have hy'_box : (fun U : {U : Finset V // U ∈ ℒ} => y' U.1) ∈
      BoxPoly (signedCutMatrix ℒ arc)ᵀ (fun _ => 0) (fun _ => B) L U_hi := by
    refine ⟨fun U => ⟨by simpa using hy'_nn U.1, ?_⟩, fun a => ?_⟩
    · have h1 : y' U.1 ≤ ∑ W ∈ ℱ, y' W := Finset.single_le_sum (fun W _ => hy'_nn W) (hℒ_sub U.2)
      have h2 : ∑ W ∈ ℱ, y' W ≤ (Nat.ceil (∑ W ∈ ℱ, y' W) : ℝ) := Nat.le_ceil _
      have hB : (B : ℝ) = (Nat.ceil (∑ W ∈ ℱ, y' W) : ℝ) + 1 := by simp [B]
      linarith
    · rw [hload_eq a]; exact hload a
  have hTU : IsTotallyUnimodular (signedCutMatrix ℒ arc)ᵀ :=
    (crossFree_signedCut_isTotallyUnimodular ℒ hy'_cf arc).transpose
  obtain ⟨zSub, hzSub_box, hzSub_min⟩ := tu_box_polytope_exists_int_min hTU
    (fun _ => 0) (fun _ => B) L U_hi (fun U => -(p U.1 : ℝ)) ⟨_, hy'_box⟩
  have hzSub_nn : ∀ U : {U : Finset V // U ∈ ℒ}, 0 ≤ zSub U := fun U => by
    have : (0 : ℝ) ≤ (zSub U : ℝ) := by simpa using (hzSub_box.1 U).1
    exact_mod_cast this
  let z : Finset V → ℕ := fun U => if h : U ∈ ℒ then (zSub ⟨U, h⟩).toNat else 0
  have hz_cast : ∀ U : {U : Finset V // U ∈ ℒ}, (z U.1 : ℤ) = zSub U := fun U => by
    simp only [z, U.2, dite_true]
    exact Int.toNat_of_nonneg (hzSub_nn U)
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro U hpos
    by_cases hU : U ∈ ℒ
    · exact hℒ_sub hU
    · simp [z, hU] at hpos
  · intro U hU W hW
    have hUℒ : U ∈ ℒ := by
      by_contra hnot
      have hpos := (Finset.mem_filter.mp hU).2
      simp [z, hnot] at hpos
    have hWℒ : W ∈ ℒ := by
      by_contra hnot
      have hpos := (Finset.mem_filter.mp hW).2
      simp [z, hnot] at hpos
    exact hy'_cf U hUℒ W hWℒ
  · intro a
    have hrow := hzSub_box.2 a
    have hsum_eq : ∑ U ∈ ℱ, signedCut arc U a * (z U : ℤ) =
        ∑ U : {U : Finset V // U ∈ ℒ}, (signedCutMatrix ℒ arc)ᵀ a U * zSub U := by
      trans ∑ U ∈ ℒ, signedCut arc U a * (z U : ℤ)
      · symm
        refine Finset.sum_subset hℒ_sub fun U _ hUnot => ?_
        simp [z, hUnot]
      · rw [← Finset.sum_attach ℒ]
        refine Finset.sum_congr rfl fun U _ => ?_
        simp [signedCutMatrix, hz_cast U]
    have hR_eq : ((∑ U ∈ ℱ, signedCut arc U a * (z U : ℤ) : ℤ) : ℝ) =
        ∑ U : {U : Finset V // U ∈ ℒ}, ((signedCutMatrix ℒ arc)ᵀ a U : ℝ) * (zSub U : ℝ) := by
      rw [hsum_eq]; simp
    rw [← hR_eq] at hrow
    exact ⟨by exact_mod_cast hrow.1, by exact_mod_cast hrow.2⟩
  · have hmin := hzSub_min (fun U => y' U.1) hy'_box
    have hL_eq : ∑ U : {U : Finset V // U ∈ ℒ}, (-(p U.1 : ℝ)) * (zSub U : ℝ) =
        -(∑ U ∈ ℱ, (p U : ℝ) * (z U : ℝ)) := by
      have h1 : ∑ U : {U : Finset V // U ∈ ℒ}, (-(p U.1 : ℝ)) * (zSub U : ℝ) =
          -(∑ U ∈ ℒ, (p U : ℝ) * (z U : ℝ)) := by
        rw [← Finset.sum_attach ℒ, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun U _ => ?_
        have hc : (z U.1 : ℝ) = (zSub U : ℝ) := by exact_mod_cast hz_cast U
        rw [hc]; ring
      rw [h1]
      congr 1
      refine Finset.sum_subset hℒ_sub fun U _ hUnot => by simp [z, hUnot]
    have hR_eq : ∑ U : {U : Finset V // U ∈ ℒ}, (-(p U.1 : ℝ)) * y' U.1 =
        -(∑ U ∈ ℱ, (p U : ℝ) * y' U) := by
      have h1 : ∑ U : {U : Finset V // U ∈ ℒ}, (-(p U.1 : ℝ)) * y' U.1 =
          -(∑ U ∈ ℒ, (p U : ℝ) * y' U) := by
        rw [← Finset.sum_attach ℒ, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun U _ => by ring
      rw [h1]
      congr 1
      refine Finset.sum_subset hℒ_sub fun U _ hUnot => by
        rw [hy'_zero_of_not_mem U hUnot, mul_zero]
    rw [hL_eq, hR_eq] at hmin
    linarith

end SubmodularFlows

/-! ## Section 3: Lucchesi–Younger Min-Max Theorem (1978), Fractional Dijoin Packing & Non-Tight Peeling -/

section LucchesiYounger

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- Integer `w`-capacitated dicut packing `y : Finset V → ℕ`. -/
def IsDicutPacking (D : MultiDigraph V A) (w : A → ℕ) (y : Finset V → ℕ) : Prop :=
  (∀ U : Finset V, 0 < y U → IsDicutShore D U) ∧
  ∀ a : A, (∑ U ∈ dicutShores D, if a ∈ dicut D U then y U else 0) ≤ w a

/-- Fractional `w`-capacitated dicut packing `y : Finset V → ℝ`. -/
def IsFracDicutPacking (D : MultiDigraph V A) (w : A → ℕ) (y : Finset V → ℝ) : Prop :=
  (∀ U : Finset V, 0 ≤ y U) ∧
  (∀ U : Finset V, 0 < y U → IsDicutShore D U) ∧
  ∀ a : A, (∑ U ∈ dicutShores D, if a ∈ dicut D U then y U else 0) ≤ (w a : ℝ)

/-- Minimum `w`-weight of a dijoin (`τ_dj(D, w)`). -/
noncomputable def tauDJ (D : MultiDigraph V A) (w : A → ℕ) : ℕ :=
  sInf {v : ℕ | ∃ J : Finset A, IsDijoin D J ∧ ∑ a ∈ J, w a = v}

/-- Maximum size of an integer `w`-capacitated dicut packing (`ν_dc(D, w)`). -/
noncomputable def nuDC (D : MultiDigraph V A) (w : A → ℕ) : ℕ :=
  sSup {v : ℕ | ∃ y : Finset V → ℕ, IsDicutPacking D w y ∧ ∑ U ∈ dicutShores D, y U = v}

/-- Full dicut–arc incidence matrix of `D`. -/
noncomputable def fullDicutMatrix (D : MultiDigraph V A) :
    Matrix {U : Finset V // U ∈ dicutShores D} A ℤ :=
  dicutMatrix (dicutShores D) (fun a => (D.src a, D.tgt a))

/-- Fractional minimum `w`-weight of a dijoin (`τ*_dj(D, w)`). -/
noncomputable def tauStarDJ (D : MultiDigraph V A) (w : A → ℕ) : ℝ :=
  tauStar (fullDicutMatrix D) w (fun _ => 1)

/-- Fractional maximum `w`-capacitated dicut packing (`ν*_dc(D, w)`). -/
noncomputable def nuStarDC (D : MultiDigraph V A) (w : A → ℕ) : ℝ :=
  nuStar (fullDicutMatrix D) w (fun _ => 1)

lemma fullDicutMatrix_apply (D : MultiDigraph V A)
    (U : {U : Finset V // U ∈ dicutShores D}) (a : A) :
    fullDicutMatrix D U a = if a ∈ dicut D U.1 then 1 else 0 := by
  simp [fullDicutMatrix, dicutMatrix]

lemma fullDicutMatrix_eq_signedCutMatrix (D : MultiDigraph V A) :
    fullDicutMatrix D = signedCutMatrix (dicutShores D) (fun a => (D.src a, D.tgt a)) := by
  ext U a
  rw [fullDicutMatrix_apply, signedCutMatrix,
    signedCut_eq_dicut_of_isClosedShore (isClosedShore_of_isDicutShore (mem_dicutShores.mp U.2))]

/-- **Integer Dicut-Packing Uncrossing Theorem:**
Every integer `w`-capacitated dicut packing `y : Finset V → ℕ` uncrosses to a cross-free integer
`w`-capacitated dicut packing `y'` with identical total value and identical arc load on every arc. -/
theorem exists_crossFree_dicut_packing_nat (D : MultiDigraph V A) (w : A → ℕ)
    (y : Finset V → ℕ) (hy : IsDicutPacking D w y) :
    ∃ y' : Finset V → ℕ,
      IsDicutPacking D w y' ∧
      IsCrossFree (Finset.univ.filter fun U => 0 < y' U) ∧
      (∑ U ∈ dicutShores D, y' U = ∑ U ∈ dicutShores D, y U) ∧
      ∀ a : A, (∑ U ∈ dicutShores D, if a ∈ dicut D U then y' U else 0) =
               (∑ U ∈ dicutShores D, if a ∈ dicut D U then y U else 0) := by
  have hy_supp : ∀ U, 0 < y U → U ∈ dicutShores D := fun U h => mem_dicutShores.mpr (hy.1 U h)
  obtain ⟨y', hy'_supp, hy'_cf, hy'_sum, hy'_marg, _⟩ :=
    exists_crossFree_uncross_nat (dicutShores D) (isCrossingFamily_dicutShores D)
      (fun _ => 0) (fun _ _ _ _ _ => le_rfl) y hy_supp
  have hload_eq : ∀ a : A,
      (∑ U ∈ dicutShores D, if a ∈ dicut D U then y' U else 0) =
      (∑ U ∈ dicutShores D, if a ∈ dicut D U then y U else 0) := by
    intro a
    have hrew : ∀ z : Finset V → ℕ,
        ((∑ U ∈ dicutShores D, if a ∈ dicut D U then z U else 0 : ℕ) : ℤ) =
        ((∑ U ∈ dicutShores D, if D.src a ∈ U then z U else 0 : ℕ) : ℤ) -
        ((∑ U ∈ dicutShores D, if D.tgt a ∈ U then z U else 0 : ℕ) : ℤ) := by
      intro z
      simp only [Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hcl := isClosedShore_of_isDicutShore (mem_dicutShores.mp hU)
      have hsc := signedCut_eq_dicut_of_isClosedShore hcl a
      dsimp only [signedCut] at hsc
      by_cases hs : D.src a ∈ U <;> by_cases ht : D.tgt a ∈ U
      · simp [hs, ht]
      · simp [hs, ht]
      · exfalso; exact hs (src_mem_of_tgt_mem hcl ht)
      · simp [hs, ht]
    have hZ : ((∑ U ∈ dicutShores D, if a ∈ dicut D U then y' U else 0 : ℕ) : ℤ) =
        ((∑ U ∈ dicutShores D, if a ∈ dicut D U then y U else 0 : ℕ) : ℤ) := by
      rw [hrew y', hrew y, hy'_marg (D.src a), hy'_marg (D.tgt a)]
    exact_mod_cast hZ
  refine ⟨y', ⟨fun U h => mem_dicutShores.mp (hy'_supp U h), fun a => (hload_eq a) ▸ hy.2 a⟩,
    hy'_cf, hy'_sum, hload_eq⟩

/-- **Real/Fractional Dicut-Packing Uncrossing Theorem:**
Every fractional `w`-capacitated dicut packing `y : Finset V → ℝ` uncrosses to a cross-free
fractional packing `y'` with identical total value and identical arc load on every arc. -/
theorem exists_crossFree_dicut_packing_real (D : MultiDigraph V A) (w : A → ℕ)
    (y : Finset V → ℝ) (hy : IsFracDicutPacking D w y) :
    ∃ y' : Finset V → ℝ,
      IsFracDicutPacking D w y' ∧
      IsCrossFree (Finset.univ.filter fun U => 0 < y' U) ∧
      (∑ U ∈ dicutShores D, y' U = ∑ U ∈ dicutShores D, y U) ∧
      ∀ a : A, (∑ U ∈ dicutShores D, if a ∈ dicut D U then y' U else 0) =
               (∑ U ∈ dicutShores D, if a ∈ dicut D U then y U else 0) := by
  have hy_supp : ∀ U, 0 < y U → U ∈ dicutShores D := fun U h => mem_dicutShores.mpr (hy.2.1 U h)
  obtain ⟨y', hy'_nn, hy'_supp, hy'_cf, hy'_sum, hy'_marg, _⟩ :=
    exists_crossFree_uncross_real (dicutShores D) (isCrossingFamily_dicutShores D)
      (fun _ => 0) (fun _ _ _ _ _ => le_rfl) y hy.1 hy_supp
  have hload_eq : ∀ a : A,
      (∑ U ∈ dicutShores D, if a ∈ dicut D U then y' U else 0) =
      (∑ U ∈ dicutShores D, if a ∈ dicut D U then y U else 0) := by
    intro a
    have hrew : ∀ z : Finset V → ℝ,
        (∑ U ∈ dicutShores D, if a ∈ dicut D U then z U else 0) =
        (∑ U ∈ dicutShores D, (if D.src a ∈ U then (1 : ℝ) else 0) * z U) -
        (∑ U ∈ dicutShores D, (if D.tgt a ∈ U then (1 : ℝ) else 0) * z U) := by
      intro z
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hcl := isClosedShore_of_isDicutShore (mem_dicutShores.mp hU)
      by_cases hs : D.src a ∈ U <;> by_cases ht : D.tgt a ∈ U
      · simp [hs, ht]
      · simp [hs, ht]
      · exfalso; exact hs (src_mem_of_tgt_mem hcl ht)
      · simp [hs, ht]
    rw [hrew y', hrew y, hy'_marg (D.src a), hy'_marg (D.tgt a)]
  refine ⟨y', ⟨hy'_nn, fun U h => mem_dicutShores.mp (hy'_supp U h), fun a => (hload_eq a) ▸ hy.2.2 a⟩,
    hy'_cf, hy'_sum, hload_eq⟩

/-- **Weak Duality (Dicut Packing ≤ Dijoin Covering):** -/
theorem weak_duality_dijoin_dicut (D : MultiDigraph V A) (w : A → ℕ)
    {J : Finset A} (hJ : IsDijoin D J) {y : Finset V → ℕ} (hy : IsDicutPacking D w y) :
    ∑ U ∈ dicutShores D, y U ≤ ∑ a ∈ J, w a := by
  calc ∑ U ∈ dicutShores D, y U
      ≤ ∑ U ∈ dicutShores D, ∑ a ∈ J, if a ∈ dicut D U then y U else 0 := by
        refine Finset.sum_le_sum fun U hU => ?_
        obtain ⟨a, ha⟩ := hJ U (mem_dicutShores.mp hU)
        rw [Finset.mem_inter] at ha
        calc y U = if a ∈ dicut D U then y U else 0 := by simp [ha.2]
          _ ≤ ∑ b ∈ J, if b ∈ dicut D U then y U else 0 :=
              Finset.single_le_sum (f := fun b => if b ∈ dicut D U then y U else 0)
                (fun _ _ => Nat.zero_le _) ha.1
    _ = ∑ a ∈ J, ∑ U ∈ dicutShores D, if a ∈ dicut D U then y U else 0 := Finset.sum_comm
    _ ≤ ∑ a ∈ J, w a := Finset.sum_le_sum fun a _ => hy.2 a

/-- **Dijoin Polytope Exact `{0, 1}`-Integrality (Arbitrary Real Arc Weights):**
For any finite `MultiDigraph` with nonempty dicuts and ANY real cost vector `w : A → ℝ`, the
fractional dijoin polytope `{x ∈ [0, 1]^A : x(δ⁺(U)) ≥ 1 ∀ U ∈ 𝒰(D)}` attains its minimum at the
indicator vector of an integral dijoin `J : Finset A`. -/
theorem dijoin_polytope_exists_int_min (D : MultiDigraph V A)
    (hnonempty : ∀ U : Finset V, IsDicutShore D U → (dicut D U).Nonempty) (w : A → ℝ) :
    ∃ J : Finset A,
      IsDijoin D J ∧
      ∀ x : A → ℝ, (∀ a, 0 ≤ x a ∧ x a ≤ 1) →
        (∀ U : Finset V, IsDicutShore D U → (1 : ℝ) ≤ ∑ a ∈ dicut D U, x a) →
        ∑ a ∈ J, w a ≤ ∑ a : A, w a * x a := by
  have hne : (SupermodularFlowPoly D (dicutShores D) (fun _ => 1)
      (fun _ => 0) (fun _ => 1)).Nonempty := by
    refine ⟨fun _ => 1, fun _ => ⟨by simp, by simp⟩, fun U hU => ?_⟩
    rw [CutFlow.sum_div_dicutShore D _ (isClosedShore_of_isDicutShore (mem_dicutShores.mp hU))]
    have hcard : 1 ≤ (dicut D U).card :=
      Finset.card_pos.mpr (hnonempty U (mem_dicutShores.mp hU))
    simpa using (show (1 : ℝ) ≤ ((dicut D U).card : ℝ) from by exact_mod_cast hcard)
  obtain ⟨z, hzP, hz_min⟩ := edmonds_giles_supermodular_flow_int_min D
    (dicutShores D) (isCrossingFamily_dicutShores D)
    (fun _ => 1) (fun _ _ _ _ _ => le_rfl) (fun _ => 0) (fun _ => 1) w hne
  have hz01 : ∀ a : A, z a = 0 ∨ z a = 1 := fun a => by
    have ⟨hlo, hhi⟩ := hzP.1 a
    have hlo' : (0 : ℝ) ≤ (z a : ℝ) := by simpa using hlo
    have hhi' : (z a : ℝ) ≤ 1 := by simpa using hhi
    have h0 : (0 : ℤ) ≤ z a := by exact_mod_cast hlo'
    have h1 : z a ≤ 1 := by exact_mod_cast hhi'
    omega
  let J : Finset A := Finset.univ.filter fun a => z a = 1
  have hz_ind : ∀ a : A, (z a : ℝ) = if a ∈ J then 1 else 0 := fun a => by
    rcases hz01 a with h | h <;> simp [J, h]
  refine ⟨J, ?_, ?_⟩
  · intro U hU
    have hge := hzP.2 U (mem_dicutShores.mpr hU)
    rw [CutFlow.sum_div_dicutShore D _ (isClosedShore_of_isDicutShore hU)] at hge
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∑ a ∈ dicut D U, (z a : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hnotJ : a ∉ J := fun hJ =>
        Finset.notMem_empty a (hemp ▸ Finset.mem_inter.mpr ⟨hJ, ha⟩)
      simp [hz_ind a, hnotJ]
    norm_num [hzero] at hge
  · intro x hbox hcov
    have hx_mem : x ∈ SupermodularFlowPoly D (dicutShores D) (fun _ => 1) (fun _ => 0) (fun _ => 1) := by
      refine ⟨fun a => by simpa using hbox a, fun U hU => ?_⟩
      rw [CutFlow.sum_div_dicutShore D _ (isClosedShore_of_isDicutShore (mem_dicutShores.mp hU))]
      simpa using hcov U (mem_dicutShores.mp hU)
    have hle := hz_min x hx_mem
    have hJ_sum : ∑ a : A, w a * (z a : ℝ) = ∑ a ∈ J, w a := by
      calc ∑ a : A, w a * (z a : ℝ)
          = ∑ a : A, if a ∈ J then w a else 0 :=
            Finset.sum_congr rfl fun a _ => by rw [hz_ind a]; split_ifs <;> simp
        _ = ∑ a ∈ J, w a := by simp
    linarith

/-- **Quadruple Box-TDI / Fractional-to-Integral Dicut-Packing Minimax Theorem (`dicut_packing_integrality`):**
For EVERY finite `MultiDigraph` with nonempty dicuts and EVERY arc weight `w : A → ℕ`,
`tauDJ D w = tauStarDJ D w = nuStarDC D w = nuDC D w`, attained simultaneously by an integral
dijoin `J` and a cross-free integral dicut packing `y`. -/
theorem dicut_packing_integrality (D : MultiDigraph V A) (w : A → ℕ)
    (hnonempty : ∀ U : Finset V, IsDicutShore D U → (dicut D U).Nonempty) :
    (∃ (J : Finset A) (y : Finset V → ℕ),
      IsDijoin D J ∧
      IsDicutPacking D w y ∧
      IsCrossFree (Finset.univ.filter fun U => 0 < y U) ∧
      ∑ a ∈ J, w a = ∑ U ∈ dicutShores D, y U) ∧
    (tauDJ D w : ℝ) = tauStarDJ D w ∧
    tauStarDJ D w = nuStarDC D w ∧
    nuStarDC D w = (nuDC D w : ℝ) := by
  let M := fullDicutMatrix D
  have hM_nn : ∀ U a, 0 ≤ M U a := fun U a => by
    dsimp only [M]; rw [fullDicutMatrix_apply]; split_ifs <;> norm_num
  have hfeas : ∀ U : {U : Finset V // U ∈ dicutShores D}, 0 < (1 : ℕ) → ∃ a : A, 1 ≤ M U a := by
    intro U _
    obtain ⟨a, ha⟩ := hnonempty U.1 (mem_dicutShores.mp U.2)
    exact ⟨a, by simp [M, fullDicutMatrix_apply, ha]⟩
  have hLP : tauStarDJ D w = nuStarDC D w := lp_packing_covering_duality hM_nn w (fun _ => 1) hfeas
  -- Step 1: Primal integer dijoin `J` achieving `∑ a ∈ J, w a ≤ tauStarDJ D w`.
  obtain ⟨J, hJ, hJ_min⟩ := dijoin_polytope_exists_int_min D hnonempty (fun a => (w a : ℝ))
  have hJ_cov : IsFracCover M (fun _ => 1) (fun a => if a ∈ J then (1 : ℝ) else 0) := by
    refine ⟨fun a => by dsimp only; split_ifs <;> norm_num, fun U => ?_⟩
    obtain ⟨a, ha⟩ := hJ U.1 (mem_dicutShores.mp U.2)
    rw [Finset.mem_inter] at ha
    have h1 : (M U a : ℝ) * (if a ∈ J then (1 : ℝ) else 0) = 1 := by
      simp [M, fullDicutMatrix_apply, ha.1, ha.2]
    dsimp only
    rw [Nat.cast_one]
    calc (1 : ℝ) = (M U a : ℝ) * (if a ∈ J then (1 : ℝ) else 0) := h1.symm
      _ ≤ ∑ b : A, (M U b : ℝ) * (if b ∈ J then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun b : A => (M U b : ℝ) * (if b ∈ J then (1 : ℝ) else 0))
            (fun b _ => mul_nonneg (by exact_mod_cast hM_nn U b) (by split_ifs <;> norm_num))
            (Finset.mem_univ a)
  have hJ_le_tauStar : ((∑ a ∈ J, w a : ℕ) : ℝ) ≤ tauStarDJ D w := by
    have hne_cov : {v : ℝ | ∃ x : A → ℝ, IsFracCover M (fun _ => 1) x ∧
        ∑ a : A, (w a : ℝ) * x a = v}.Nonempty :=
      ⟨_, _, hJ_cov, rfl⟩
    refine le_csInf hne_cov ?_
    rintro _ ⟨x, hx, rfl⟩
    let x' : A → ℝ := fun a => min (x a) 1
    have hx'_box : ∀ a, 0 ≤ x' a ∧ x' a ≤ 1 := fun a =>
      ⟨le_min (hx.1 a) zero_le_one, min_le_right _ _⟩
    have hx'_cov : ∀ U : Finset V, IsDicutShore D U → (1 : ℝ) ≤ ∑ a ∈ dicut D U, x' a := by
      intro U hU
      by_cases hex : ∃ a ∈ dicut D U, (1 : ℝ) ≤ x a
      · obtain ⟨a₀, ha₀, hge1⟩ := hex
        calc (1 : ℝ) = x' a₀ := (min_eq_right hge1).symm
          _ ≤ ∑ a ∈ dicut D U, x' a :=
              Finset.single_le_sum (fun a _ => (hx'_box a).1) ha₀
      · push Not at hex
        have hEq : ∑ a ∈ dicut D U, x' a = ∑ a : A, (M ⟨U, mem_dicutShores.mpr hU⟩ a : ℝ) * x a := by
          calc ∑ a ∈ dicut D U, x' a
              = ∑ a ∈ dicut D U, x a :=
                Finset.sum_congr rfl fun a ha => min_eq_left (le_of_lt (hex a ha))
            _ = ∑ a : A, if a ∈ dicut D U then x a else 0 := by
                rw [← Finset.sum_filter]; congr 1; ext a; simp
            _ = ∑ a : A, (M ⟨U, mem_dicutShores.mpr hU⟩ a : ℝ) * x a :=
                Finset.sum_congr rfl fun a _ => by simp [M, fullDicutMatrix_apply]
        rw [hEq]
        simpa using hx.2 ⟨U, mem_dicutShores.mpr hU⟩
    calc ((∑ a ∈ J, w a : ℕ) : ℝ)
        = ∑ a ∈ J, (w a : ℝ) := by simp
      _ ≤ ∑ a : A, (w a : ℝ) * x' a := hJ_min x' hx'_box hx'_cov
      _ ≤ ∑ a : A, (w a : ℝ) * x a :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
  -- Step 2: Dual cross-free integer dicut packing `yOpt` achieving `nuStarDC D w ≤ ∑ yOpt`.
  have hdual_le_J : ∀ y : {U : Finset V // U ∈ dicutShores D} → ℝ,
      IsFracPacking M w y → ∑ U, ((1 : ℕ) : ℝ) * y U ≤ ((∑ a ∈ J, w a : ℕ) : ℝ) := by
    intro y hy
    have hw := weak_packing_covering_le hJ_cov hy
    have hcost : ∑ a : A, (w a : ℝ) * (if a ∈ J then (1 : ℝ) else 0) = ((∑ a ∈ J, w a : ℕ) : ℝ) := by
      simp [mul_ite]
    linarith
  -- Compact dual feasible set attains `nuStarDC D w`.
  let Pdual : Set ({U : Finset V // U ∈ dicutShores D} → ℝ) := {y | IsFracPacking M w y}
  let Wsum : ℝ := ∑ a : A, (w a : ℝ)
  have hPdual_sub : Pdual ⊆ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) Wsum) := by
    intro y hy U _
    refine ⟨hy.1 U, ?_⟩
    obtain ⟨a, ha⟩ := hnonempty U.1 (mem_dicutShores.mp U.2)
    have h1 : y U = (M U a : ℝ) * y U := by simp [M, fullDicutMatrix_apply, ha]
    have h2 : (M U a : ℝ) * y U ≤ ∑ U', (M U' a : ℝ) * y U' :=
      Finset.single_le_sum (f := fun U' => (M U' a : ℝ) * y U')
        (fun U' _ => mul_nonneg (show (0 : ℝ) ≤ (M U' a : ℝ) from by exact_mod_cast hM_nn U' a) (hy.1 U'))
        (Finset.mem_univ U)
    have h3 : (w a : ℝ) ≤ Wsum :=
      Finset.single_le_sum (fun b _ => Nat.cast_nonneg (w b)) (Finset.mem_univ a)
    linarith [hy.2 a]
  have hPdual_closed : IsClosed Pdual := by
    have h1 : IsClosed {y : {U : Finset V // U ∈ dicutShores D} → ℝ | ∀ U, 0 ≤ y U} := by
      have : {y : {U : Finset V // U ∈ dicutShores D} → ℝ | ∀ U, 0 ≤ y U} =
          ⋂ U, {y | 0 ≤ y U} := by ext; simp
      rw [this]; exact isClosed_iInter fun U => isClosed_le continuous_const (continuous_apply U)
    have h2 : IsClosed {y : {U : Finset V // U ∈ dicutShores D} → ℝ |
        ∀ a : A, ∑ U, (M U a : ℝ) * y U ≤ (w a : ℝ)} := by
      have : {y : {U : Finset V // U ∈ dicutShores D} → ℝ |
          ∀ a : A, ∑ U, (M U a : ℝ) * y U ≤ (w a : ℝ)} =
          ⋂ a, {y | ∑ U, (M U a : ℝ) * y U ≤ (w a : ℝ)} := by ext; simp
      rw [this]
      exact isClosed_iInter fun a => isClosed_le
        (continuous_finsetSum _ fun U _ => continuous_const.mul (continuous_apply U))
        continuous_const
    exact h1.inter h2
  have hPdual_comp : IsCompact Pdual :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hPdual_closed hPdual_sub
  have h0_mem : (fun _ => (0 : ℝ)) ∈ Pdual := ⟨fun _ => le_rfl, fun a => by simp⟩
  have hcont_sum : Continuous (fun y : {U : Finset V // U ∈ dicutShores D} → ℝ => ∑ U, ((1 : ℕ) : ℝ) * y U) :=
    continuous_finsetSum _ fun U _ => continuous_const.mul (continuous_apply U)
  obtain ⟨yStar, hyStar_mem, hyStar_max⟩ :=
    hPdual_comp.exists_isMaxOn ⟨_, h0_mem⟩ hcont_sum.continuousOn
  have hnuStar_le_yStar : nuStarDC D w ≤ ∑ U, ((1 : ℕ) : ℝ) * yStar U := by
    refine csSup_le ⟨_, _, h0_mem, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hyStar_max hy
  -- Apply Frank's crossing-supermodular dual rounding to `yStar`!
  let yExt : Finset V → ℝ := fun U => if h : U ∈ dicutShores D then yStar ⟨U, h⟩ else 0
  have hyExt_nn : ∀ U, 0 ≤ yExt U := fun U => by
    dsimp only [yExt]; split_ifs with h; exact hyStar_mem.1 ⟨U, h⟩; exact le_rfl
  have hyExt_supp : ∀ U, 0 < yExt U → U ∈ dicutShores D := fun U hpos => by
    by_contra hnot; simp [yExt, hnot] at hpos
  have hyExt_load : ∀ a : A,
      ((0 : ℤ) : ℝ) ≤ (∑ U ∈ dicutShores D, (signedCut (fun b => (D.src b, D.tgt b)) U a : ℝ) * yExt U) ∧
      (∑ U ∈ dicutShores D, (signedCut (fun b => (D.src b, D.tgt b)) U a : ℝ) * yExt U) ≤ ((w a : ℤ) : ℝ) := by
    intro a
    have hsum : ∑ U ∈ dicutShores D, (signedCut (fun b => (D.src b, D.tgt b)) U a : ℝ) * yExt U =
        ∑ U : {U : Finset V // U ∈ dicutShores D}, (M U a : ℝ) * yStar U := by
      rw [← Finset.sum_attach (dicutShores D)]
      refine Finset.sum_congr rfl fun U _ => ?_
      have hsc := signedCut_eq_dicut_of_isClosedShore (isClosedShore_of_isDicutShore (mem_dicutShores.mp U.2)) a
      simp [M, fullDicutMatrix_apply, hsc, yExt, U.2]
    rw [hsum]
    refine ⟨?_, by simpa using hyStar_mem.2 a⟩
    simp only [Int.cast_zero]
    exact Finset.sum_nonneg fun U _ => mul_nonneg (by exact_mod_cast hM_nn U a) (hyStar_mem.1 U)
  obtain ⟨yOpt, hyOpt_supp, hyOpt_cf, hyOpt_load, hyOpt_ge⟩ :=
    frank_crossing_supermodular_dual_rounding (fun b => (D.src b, D.tgt b))
      (dicutShores D) (isCrossingFamily_dicutShores D) (fun _ => 1) (fun _ _ _ _ _ => le_rfl)
      (fun _ => 0) (fun a => (w a : ℤ)) yExt hyExt_nn hyExt_supp hyExt_load
  have hyOpt_pack : IsDicutPacking D w yOpt := by
    refine ⟨fun U hpos => mem_dicutShores.mp (hyOpt_supp U hpos), fun a => ?_⟩
    have hle := (hyOpt_load a).2
    have hrew : ∑ U ∈ dicutShores D, signedCut (fun b => (D.src b, D.tgt b)) U a * (yOpt U : ℤ) =
        ((∑ U ∈ dicutShores D, if a ∈ dicut D U then yOpt U else 0 : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [signedCut_eq_dicut_of_isClosedShore (isClosedShore_of_isDicutShore (mem_dicutShores.mp hU)) a]
      split_ifs <;> simp
    rw [hrew] at hle
    exact_mod_cast hle
  have hyStar_eq_ext : ∑ U, ((1 : ℕ) : ℝ) * yStar U = ∑ U ∈ dicutShores D, ((1 : ℤ) : ℝ) * yExt U := by
    rw [← Finset.sum_attach (dicutShores D)]
    refine Finset.sum_congr rfl fun U _ => by simp [yExt, U.2]
  have hyOpt_sum_eq : ∑ U ∈ dicutShores D, ((1 : ℤ) : ℝ) * (yOpt U : ℝ) =
      ((∑ U ∈ dicutShores D, yOpt U : ℕ) : ℝ) := by simp
  have hnuStar_le_yOpt : nuStarDC D w ≤ ((∑ U ∈ dicutShores D, yOpt U : ℕ) : ℝ) := by
    linarith [hnuStar_le_yStar, hyStar_eq_ext, hyOpt_ge, hyOpt_sum_eq]
  have hweak_N : ∑ U ∈ dicutShores D, yOpt U ≤ ∑ a ∈ J, w a :=
    weak_duality_dijoin_dicut D w hJ hyOpt_pack
  have hweak_R : ((∑ U ∈ dicutShores D, yOpt U : ℕ) : ℝ) ≤ ((∑ a ∈ J, w a : ℕ) : ℝ) := by
    exact_mod_cast hweak_N
  have heq_R : ((∑ a ∈ J, w a : ℕ) : ℝ) = ((∑ U ∈ dicutShores D, yOpt U : ℕ) : ℝ) := by
    linarith [hJ_le_tauStar, hLP, hnuStar_le_yOpt, hweak_R]
  have heq_N : ∑ a ∈ J, w a = ∑ U ∈ dicutShores D, yOpt U := by exact_mod_cast heq_R
  -- Identify `tauDJ` and `nuDC` with the exact common optimum.
  have htauDJ_eq : tauDJ D w = ∑ a ∈ J, w a := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨J, hJ, rfl⟩
    · refine le_csInf ⟨_, J, hJ, rfl⟩ ?_
      rintro _ ⟨J', hJ', rfl⟩
      rw [heq_N]
      exact weak_duality_dijoin_dicut D w hJ' hyOpt_pack
  have hnuDC_eq : nuDC D w = ∑ U ∈ dicutShores D, yOpt U := by
    have hbdd : BddAbove {v : ℕ | ∃ y : Finset V → ℕ, IsDicutPacking D w y ∧
        ∑ U ∈ dicutShores D, y U = v} := by
      refine ⟨∑ a ∈ J, w a, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact weak_duality_dijoin_dicut D w hJ hy
    apply le_antisymm
    · refine csSup_le ⟨_, yOpt, hyOpt_pack, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [← heq_N]
      exact weak_duality_dijoin_dicut D w hJ hy
    · exact le_csSup hbdd ⟨yOpt, hyOpt_pack, rfl⟩
  refine ⟨⟨J, yOpt, hJ, hyOpt_pack, hyOpt_cf, heq_N⟩, ?_, hLP, ?_⟩
  · rw [htauDJ_eq]; linarith
  · rw [hnuDC_eq]; linarith

/-- **Existence of a Cross-Free Optimal Integer Dicut Packing (`exists_crossFree_optimal_dicut_packing`):** -/
theorem exists_crossFree_optimal_dicut_packing (D : MultiDigraph V A) (w : A → ℕ)
    (hnonempty : ∀ U : Finset V, IsDicutShore D U → (dicut D U).Nonempty) :
    ∃ y : Finset V → ℕ,
      IsDicutPacking D w y ∧
      IsCrossFree (Finset.univ.filter fun U => 0 < y U) ∧
      ∑ U ∈ dicutShores D, y U = nuDC D w := by
  obtain ⟨⟨J, y, hJ, hy, hcf, heq⟩, h1, h2, h3⟩ := dicut_packing_integrality D w hnonempty
  refine ⟨y, hy, hcf, ?_⟩
  have htau : (tauDJ D w : ℝ) = (nuDC D w : ℝ) := by linarith
  have htauN : tauDJ D w = nuDC D w := by exact_mod_cast htau
  have hle1 : tauDJ D w ≤ ∑ a ∈ J, w a := Nat.sInf_le ⟨J, hJ, rfl⟩
  have hle2 : ∑ U ∈ dicutShores D, y U ≤ nuDC D w := by
    have hbdd : BddAbove {v : ℕ | ∃ y' : Finset V → ℕ, IsDicutPacking D w y' ∧
        ∑ U ∈ dicutShores D, y' U = v} :=
      ⟨∑ a ∈ J, w a, by rintro _ ⟨y', hy', rfl⟩; exact weak_duality_dijoin_dicut D w hJ hy'⟩
    exact le_csSup hbdd ⟨y, hy, rfl⟩
  omega

/-- **Lucchesi–Younger Weighted Min-Max Theorem (1978):**
For EVERY finite `MultiDigraph` with nonempty dicuts (in particular every weakly connected
digraph) and EVERY arc weight `w : A → ℕ`, `tauDJ D w = nuDC D w`, witnessed by an optimal dijoin
`J` and a cross-free optimal `w`-capacitated dicut packing `y`. -/
theorem lucchesi_younger_weighted (D : MultiDigraph V A) (w : A → ℕ)
    (hnonempty : ∀ U : Finset V, IsDicutShore D U → (dicut D U).Nonempty) :
    tauDJ D w = nuDC D w ∧
    ∃ (J : Finset A) (y : Finset V → ℕ),
      IsDijoin D J ∧
      IsDicutPacking D w y ∧
      IsCrossFree (Finset.univ.filter fun U => 0 < y U) ∧
      ∑ a ∈ J, w a = ∑ U ∈ dicutShores D, y U := by
  obtain ⟨hwit, h1, h2, h3⟩ := dicut_packing_integrality D w hnonempty
  exact ⟨by exact_mod_cast (show (tauDJ D w : ℝ) = (nuDC D w : ℝ) by linarith), hwit⟩

/-- Weakly-connected specialization of `lucchesi_younger_weighted`. -/
theorem lucchesi_younger_weighted_of_weaklyConnected (D : MultiDigraph V A) (w : A → ℕ)
    (hW : WeaklyConnected D) :
    tauDJ D w = nuDC D w ∧
    ∃ (J : Finset A) (y : Finset V → ℕ),
      IsDijoin D J ∧
      IsDicutPacking D w y ∧
      IsCrossFree (Finset.univ.filter fun U => 0 < y U) ∧
      ∑ a ∈ J, w a = ∑ U ∈ dicutShores D, y U :=
  lucchesi_younger_weighted D w fun _ hU => dicut_nonempty_of_weaklyConnected hW hU

/-- **Lucchesi–Younger Unweighted Min-Max Theorem (1978):**
Minimum cardinality of a dijoin equals the maximum number of pairwise arc-disjoint dicuts,
witnessed by a minimum dijoin `J` and `|J|` pairwise arc-disjoint, cross-free dicuts. -/
theorem lucchesi_younger_unweighted (D : MultiDigraph V A)
    (hnonempty : ∀ U : Finset V, IsDicutShore D U → (dicut D U).Nonempty) :
    tauDJ D (fun _ => 1) = nuDC D (fun _ => 1) ∧
    ∃ (J : Finset A) (U : Fin J.card → Finset V),
      IsDijoin D J ∧
      (∀ i, IsDicutShore D (U i)) ∧
      (∀ i j, i ≠ j → Disjoint (dicut D (U i)) (dicut D (U j))) ∧
      IsCrossFree (Finset.univ.image U) := by
  obtain ⟨heq, J, y, hJ, hy, hcf, hsum⟩ := lucchesi_younger_weighted D (fun _ => 1) hnonempty
  refine ⟨heq, ?_⟩
  have hy_le1 : ∀ X ∈ dicutShores D, y X ≤ 1 := by
    intro X hX
    obtain ⟨a, ha⟩ := hnonempty X (mem_dicutShores.mp hX)
    calc y X = if a ∈ dicut D X then y X else 0 := by simp [ha]
      _ ≤ ∑ W ∈ dicutShores D, if a ∈ dicut D W then y W else 0 :=
          Finset.single_le_sum (f := fun W => if a ∈ dicut D W then y W else 0)
            (fun _ _ => Nat.zero_le _) hX
      _ ≤ 1 := hy.2 a
  let S : Finset (Finset V) := (dicutShores D).filter fun X => 0 < y X
  have hS_eq : S = Finset.univ.filter fun X => 0 < y X := by
    ext X
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_dicutShores]
    exact ⟨fun h => h.2, fun h => ⟨hy.1 X h, h⟩⟩
  have hS_card : S.card = J.card := by
    have hJsum : ∑ a ∈ J, (1 : ℕ) = J.card := by simp
    have hYsum : ∑ X ∈ dicutShores D, y X = S.card := by
      calc ∑ X ∈ dicutShores D, y X
          = ∑ X ∈ dicutShores D, if 0 < y X then 1 else 0 := by
            refine Finset.sum_congr rfl fun X hX => ?_
            have h1 := hy_le1 X hX
            split_ifs with h <;> omega
        _ = S.card := by rw [Finset.card_filter]
    omega
  let e : Fin J.card ≃ {X : Finset V // X ∈ S} :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hS_card)).symm
  let U : Fin J.card → Finset V := fun i => (e i).1
  refine ⟨J, U, hJ, fun i => mem_dicutShores.mp (Finset.mem_filter.mp (e i).2).1, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro a hai haj
    have hUiS : U i ∈ dicutShores D := (Finset.mem_filter.mp (e i).2).1
    have hUjS : U j ∈ dicutShores D := (Finset.mem_filter.mp (e j).2).1
    have hne : U i ≠ U j := fun h => hij (e.injective (Subtype.ext h))
    have hyi : 1 ≤ y (U i) := (Finset.mem_filter.mp (e i).2).2
    have hyj : 1 ≤ y (U j) := (Finset.mem_filter.mp (e j).2).2
    have h2 : y (U i) + y (U j) ≤ ∑ W ∈ dicutShores D, if a ∈ dicut D W then y W else 0 := by
      have hsub : ({U i, U j} : Finset (Finset V)) ⊆ dicutShores D := by
        intro X hX; rcases Finset.mem_insert.mp hX with rfl | h
        · exact hUiS
        · rw [Finset.mem_singleton.mp h]; exact hUjS
      calc y (U i) + y (U j)
          = ∑ W ∈ ({U i, U j} : Finset (Finset V)), if a ∈ dicut D W then y W else 0 := by
            rw [Finset.sum_pair hne]; simp [hai, haj]
        _ ≤ ∑ W ∈ dicutShores D, if a ∈ dicut D W then y W else 0 :=
            Finset.sum_le_sum_of_subset hsub
    have hcap : (∑ W ∈ dicutShores D, if a ∈ dicut D W then y W else 0) ≤ 1 := hy.2 a
    omega
  · have himg : Finset.univ.image U = S := by
      ext X
      simp only [Finset.mem_image, Finset.mem_univ, true_and, U]
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hX; exact ⟨e.symm ⟨X, hX⟩, by simp⟩
    rw [himg, hS_eq]
    exact hcf

/-- The finite family of all dijoins of `D`. -/
noncomputable def dijoins (D : MultiDigraph V A) : Finset (Finset A) :=
  Finset.univ.filter (IsDijoin D)

/-- The full dijoin–arc incidence matrix (blocker of `fullDicutMatrix D`). -/
noncomputable def dijoinMatrix (D : MultiDigraph V A) :
    Matrix {J : Finset A // J ∈ dijoins D} A ℤ :=
  fun J a => if a ∈ J.1 then 1 else 0

/-- Fractional maximum `w`-capacitated dijoin packing (`ν*_dj(D, w)`). -/
noncomputable def nuStarDJ (D : MultiDigraph V A) (w : A → ℕ) : ℝ :=
  nuStar (dijoinMatrix D) w (fun _ => 1)

/-- **Unconditional Fractional Dijoin-Packing Theorem (via Lucchesi–Younger Blocker Idealness):**
For EVERY finite `MultiDigraph` with at least one dicut and nonempty dicuts (in particular every
non-strongly-connected weakly connected digraph) and EVERY arc capacity `w : A → ℕ` (including
arbitrary zero-capacity arcs), `ν*_dj(D, w) = τ_dc(D, w)`. -/
theorem fractional_dijoin_packing_eq_tauDC (D : MultiDigraph V A) (w : A → ℕ)
    (hD : HasDicut D)
    (hnonempty : ∀ U : Finset V, IsDicutShore D U → (dicut D U).Nonempty) :
    nuStarDJ D w = (tauDC D w : ℝ) := by
  let Mdj := dijoinMatrix D
  have hM_nn : ∀ J a, 0 ≤ Mdj J a := fun J a => by
    dsimp only [Mdj, dijoinMatrix]; split_ifs <;> norm_num
  have hfeas : ∀ J : {J : Finset A // J ∈ dijoins D}, 0 < (1 : ℕ) → ∃ a : A, 1 ≤ Mdj J a := by
    intro J _
    obtain ⟨U₀, hU₀⟩ := hD
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp J.2).2 U₀ hU₀
    exact ⟨a, by simp [Mdj, dijoinMatrix, (Finset.mem_inter.mp ha).1]⟩
  have hLP : tauStar Mdj w (fun _ => 1) = nuStarDJ D w :=
    lp_packing_covering_duality hM_nn w (fun _ => 1) hfeas
  rw [← hLP]
  -- Upper bound `tauStar Mdj w 1 ≤ tauDC D w`: any min dicut is a fractional cover of all dijoins.
  obtain ⟨Umin, hUmin, hmin_eq⟩ := exists_min_dicut w hD
  have hcov_Umin : IsFracCover Mdj (fun _ => 1) (fun a => if a ∈ dicut D Umin then (1 : ℝ) else 0) := by
    refine ⟨fun a => by dsimp only; split_ifs <;> norm_num, fun J => ?_⟩
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp J.2).2 Umin hUmin
    rw [Finset.mem_inter] at ha
    have h1 : (Mdj J a : ℝ) * (if a ∈ dicut D Umin then (1 : ℝ) else 0) = 1 := by
      simp [Mdj, dijoinMatrix, ha.1, ha.2]
    dsimp only
    rw [Nat.cast_one]
    calc (1 : ℝ) = (Mdj J a : ℝ) * (if a ∈ dicut D Umin then (1 : ℝ) else 0) := h1.symm
      _ ≤ ∑ b : A, (Mdj J b : ℝ) * (if b ∈ dicut D Umin then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun b : A => (Mdj J b : ℝ) * (if b ∈ dicut D Umin then (1 : ℝ) else 0))
            (fun b _ => mul_nonneg (by exact_mod_cast hM_nn J b) (by split_ifs <;> norm_num))
            (Finset.mem_univ a)
  have hScov_bdd : BddBelow {v : ℝ | ∃ μ : A → ℝ, IsFracCover Mdj (fun _ => 1) μ ∧
      ∑ a : A, (w a : ℝ) * μ a = v} :=
    ⟨0, by rintro _ ⟨μ, hμ, rfl⟩; exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (Nat.cast_nonneg _) (hμ.1 a)⟩
  have hScov_ne : {v : ℝ | ∃ μ : A → ℝ, IsFracCover Mdj (fun _ => 1) μ ∧
      ∑ a : A, (w a : ℝ) * μ a = v}.Nonempty := ⟨_, _, hcov_Umin, rfl⟩
  have hle : tauStar Mdj w (fun _ => 1) ≤ (tauDC D w : ℝ) := by
    have hcost : ∑ a : A, (w a : ℝ) * (if a ∈ dicut D Umin then (1 : ℝ) else 0) = (tauDC D w : ℝ) := by
      rw [← hmin_eq, cutCap, Nat.cast_sum]
      trans ∑ a : A, if a ∈ dicut D Umin then (w a : ℝ) else 0
      · refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      · rw [← Finset.sum_filter]; congr 1; ext a; simp
    exact hcost ▸ csInf_le hScov_bdd ⟨_, hcov_Umin, rfl⟩
  -- Lower bound `tauDC D w ≤ tauStar Mdj w 1` via Lucchesi–Younger scaling `m_N(a) = ⌈N μ(a)⌉`.
  have hge : (tauDC D w : ℝ) ≤ tauStar Mdj w (fun _ => 1) := by
    refine le_csInf hScov_ne ?_
    rintro _ ⟨μ, hμ, rfl⟩
    by_contra hlt
    push Not at hlt
    have hgap : 0 < (tauDC D w : ℝ) - ∑ a : A, (w a : ℝ) * μ a := by linarith
    let Wtot : ℕ := ∑ a : A, w a
    obtain ⟨N, hN⟩ := exists_nat_gt ((Wtot : ℝ) / ((tauDC D w : ℝ) - ∑ a : A, (w a : ℝ) * μ a))
    have hN_pos : 0 < N := by
      have hdiv_nn : 0 ≤ (Wtot : ℝ) / ((tauDC D w : ℝ) - ∑ a : A, (w a : ℝ) * μ a) :=
        div_nonneg (Nat.cast_nonneg _) (le_of_lt hgap)
      have hN_gt0 : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt hdiv_nn hN
      exact_mod_cast hN_gt0
    let m : A → ℕ := fun a => Nat.ceil ((N : ℝ) * μ a)
    have htau_ge : N ≤ tauDJ D m := by
      have hJ_univ : IsDijoin D Finset.univ := fun U hU => by
        simpa using hnonempty U hU
      refine le_csInf ⟨_, Finset.univ, hJ_univ, rfl⟩ ?_
      rintro _ ⟨J, hJ, rfl⟩
      have hJ_mem : J ∈ dijoins D := Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩
      have hcovJ : (1 : ℝ) ≤ ∑ a ∈ J, μ a := by
        have h1 := hμ.2 ⟨J, hJ_mem⟩
        have hrew : ∑ a : A, (Mdj ⟨J, hJ_mem⟩ a : ℝ) * μ a = ∑ a ∈ J, μ a := by
          trans ∑ a : A, if a ∈ J then μ a else 0
          · refine Finset.sum_congr rfl fun a _ => by simp [Mdj, dijoinMatrix]
          · simp
        simpa [hrew] using h1
      have hN_le_R : (N : ℝ) ≤ ((∑ a ∈ J, m a : ℕ) : ℝ) := by
        calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
          _ ≤ (N : ℝ) * ∑ a ∈ J, μ a := mul_le_mul_of_nonneg_left hcovJ (Nat.cast_nonneg N)
          _ = ∑ a ∈ J, (N : ℝ) * μ a := Finset.mul_sum _ _ _
          _ ≤ ∑ a ∈ J, (m a : ℝ) := Finset.sum_le_sum fun a _ => Nat.le_ceil _
          _ = ((∑ a ∈ J, m a : ℕ) : ℝ) := by simp
      exact_mod_cast hN_le_R
    obtain ⟨hLY_eq, _, y, _, hy_pack, _, hsum_eq⟩ := lucchesi_younger_weighted D m hnonempty
    obtain ⟨yOpt, hyOpt_pack, _, hyOpt_sum⟩ := exists_crossFree_optimal_dicut_packing D m hnonempty
    have hN_le_y : N ≤ ∑ U ∈ dicutShores D, yOpt U := by omega
    have hdouble : N * tauDC D w ≤ ∑ a : A, w a * m a := by
      calc N * tauDC D w
          ≤ (∑ U ∈ dicutShores D, yOpt U) * tauDC D w := Nat.mul_le_mul_right _ hN_le_y
        _ = ∑ U ∈ dicutShores D, yOpt U * tauDC D w := Finset.sum_mul _ _ _
        _ ≤ ∑ U ∈ dicutShores D, yOpt U * cutCap D w U :=
            Finset.sum_le_sum fun U hU => Nat.mul_le_mul_left _ (tauDC_le (mem_dicutShores.mp hU))
        _ = ∑ U ∈ dicutShores D, ∑ a ∈ dicut D U, w a * yOpt U := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [cutCap, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Nat.mul_comm _ _
        _ = ∑ U ∈ dicutShores D, ∑ a : A, if a ∈ dicut D U then w a * yOpt U else 0 := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [← Finset.sum_filter]; congr 1; ext a; simp
        _ = ∑ a : A, ∑ U ∈ dicutShores D, if a ∈ dicut D U then w a * yOpt U else 0 :=
            Finset.sum_comm
        _ = ∑ a : A, w a * ∑ U ∈ dicutShores D, if a ∈ dicut D U then yOpt U else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun U _ => by split_ifs <;> simp
        _ ≤ ∑ a : A, w a * m a := Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hyOpt_pack.2 a)
    have hdouble_R : (N : ℝ) * (tauDC D w : ℝ) ≤ ∑ a : A, (w a : ℝ) * (m a : ℝ) := by
      exact_mod_cast hdouble
    have hm_lt : ∀ a : A, (m a : ℝ) ≤ (N : ℝ) * μ a + 1 := fun a =>
      le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg N) (hμ.1 a)))
    have hupper : ∑ a : A, (w a : ℝ) * (m a : ℝ) ≤ (N : ℝ) * (∑ a : A, (w a : ℝ) * μ a) + (Wtot : ℝ) := by
      calc ∑ a : A, (w a : ℝ) * (m a : ℝ)
          ≤ ∑ a : A, (w a : ℝ) * ((N : ℝ) * μ a + 1) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hm_lt a) (Nat.cast_nonneg _)
        _ = (N : ℝ) * (∑ a : A, (w a : ℝ) * μ a) + (Wtot : ℝ) := by
            simp only [Wtot, Nat.cast_sum, mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun a _ => by ring
    have hN_mul : (Wtot : ℝ) < (N : ℝ) * ((tauDC D w : ℝ) - ∑ a : A, (w a : ℝ) * μ a) :=
      (div_lt_iff₀ hgap).mp hN
    linarith
  exact le_antisymm hle hge

/-- **Rational Basic-Solution Bridge to `dijoinClutter`:**
For every finite `MultiDigraph` with at least one dicut and nonempty dicuts, `(tauDC D w : ℚ)` is
the exact rational fractional packing optimum (`CutFlow.IsFracOpt`) of `dijoinClutter D hD` —
yielding both an explicit positive optimal common denominator `Q` and a basic optimal rational
packing of support size `≤ |A|`. -/
theorem dijoinClutter_isFracOpt_tauDC (D : MultiDigraph V A) (w : A → ℕ)
    (hD : HasDicut D)
    (hnonempty : ∀ U : Finset V, IsDicutShore D U → (dicut D U).Nonempty) :
    CutFlow.IsFracOpt (dijoinClutter D hD) w (tauDC D w : ℚ) ∧
    ∃ Q : ℕ, HasOptDenom (dijoinClutter D hD) w (tauDC D w : ℚ) Q := by
  let ℋ := dijoinClutter D hD
  have hreal_eq : nuStarDJ D w = (tauDC D w : ℝ) :=
    fractional_dijoin_packing_eq_tauDC D w hD hnonempty
  obtain ⟨y, hy_pack, hy_opt, _⟩ := exists_basic_opt_fracPacking ℋ w
  -- Compare `(fracPackingVal ℋ y : ℝ)` with `nuStarDJ D w = (tauDC D w : ℝ)`.
  have hle_real : (fracPackingVal ℋ y : ℝ) ≤ nuStarDJ D w := by
    let yR : {J : Finset A // J ∈ dijoins D} → ℝ := fun J =>
      if J.1 ∈ ℋ.edges then (y J.1 : ℝ) else 0
    have hyR_pack : TotalUnimodularity.IsFracPacking (dijoinMatrix D) w yR := by
      refine ⟨fun J => ?_, fun a => ?_⟩
      · dsimp only [yR]; split_ifs
        · exact Rat.cast_nonneg.mpr (hy_pack.1 J.1)
        · exact le_rfl
      · have hsum : ∑ J : {J : Finset A // J ∈ dijoins D}, (dijoinMatrix D J a : ℝ) * yR J =
            ((∑ H ∈ ℋ.edges, if a ∈ H then y H else 0 : ℚ) : ℝ) := by
          have hsub : ℋ.edges ⊆ dijoins D := fun H hH =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ H, (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2⟩
          rw [Rat.cast_sum]
          calc ∑ J : {J : Finset A // J ∈ dijoins D}, (dijoinMatrix D J a : ℝ) * yR J
              = ∑ J ∈ dijoins D, (if a ∈ J then (1 : ℝ) else 0) * (if J ∈ ℋ.edges then (y J : ℝ) else 0) := by
                rw [← Finset.sum_attach (dijoins D)]
                refine Finset.sum_congr rfl fun J _ => by simp [dijoinMatrix, yR]
            _ = ∑ H ∈ ℋ.edges, (if a ∈ H then (1 : ℝ) else 0) * (y H : ℝ) := by
                trans ∑ H ∈ ℋ.edges, (if a ∈ H then (1 : ℝ) else 0) * (if H ∈ ℋ.edges then (y H : ℝ) else 0)
                · exact (Finset.sum_subset hsub (fun J _ hnot => by simp [hnot])).symm
                · exact Finset.sum_congr rfl fun H hH => by simp [hH]
            _ = ∑ H ∈ ℋ.edges, ((if a ∈ H then y H else 0 : ℚ) : ℝ) :=
                Finset.sum_congr rfl fun H _ => by split_ifs <;> simp
        rw [hsum]
        exact_mod_cast hy_pack.2.2 a
    have hval_eq : ∑ J : {J : Finset A // J ∈ dijoins D}, ((1 : ℕ) : ℝ) * yR J =
        (fracPackingVal ℋ y : ℝ) := by
      have hsub : ℋ.edges ⊆ dijoins D := fun H hH =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ H, (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2⟩
      rw [fracPackingVal, Rat.cast_sum]
      calc ∑ J : {J : Finset A // J ∈ dijoins D}, ((1 : ℕ) : ℝ) * yR J
          = ∑ J ∈ dijoins D, if J ∈ ℋ.edges then (y J : ℝ) else 0 := by
            rw [← Finset.sum_attach (dijoins D)]
            refine Finset.sum_congr rfl fun J _ => by simp [yR]
        _ = ∑ H ∈ ℋ.edges, (y H : ℝ) := by
            trans ∑ H ∈ ℋ.edges, if H ∈ ℋ.edges then (y H : ℝ) else 0
            · exact (Finset.sum_subset hsub (fun J _ hnot => by simp [hnot])).symm
            · exact Finset.sum_congr rfl fun H hH => by simp [hH]
    have hbdd : BddAbove {v : ℝ | ∃ y' : {J : Finset A // J ∈ dijoins D} → ℝ,
        TotalUnimodularity.IsFracPacking (dijoinMatrix D) w y' ∧
        ∑ J : {J : Finset A // J ∈ dijoins D}, ((1 : ℕ) : ℝ) * y' J = v} := by
      refine ⟨∑ a : A, (w a : ℝ), ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      have hcov1 : TotalUnimodularity.IsFracCover (dijoinMatrix D) (fun _ => 1) (fun _ => (1 : ℝ)) := by
        refine ⟨fun _ => zero_le_one, fun J => ?_⟩
        obtain ⟨U₀, hU₀⟩ := hD
        obtain ⟨a, ha⟩ := (Finset.mem_filter.mp J.2).2 U₀ hU₀
        have haJ : a ∈ J.1 := (Finset.mem_inter.mp ha).1
        calc ((1 : ℕ) : ℝ) = (dijoinMatrix D J a : ℝ) * 1 := by simp [dijoinMatrix, haJ]
          _ ≤ ∑ b : A, (dijoinMatrix D J b : ℝ) * 1 :=
              Finset.single_le_sum (f := fun b : A => (dijoinMatrix D J b : ℝ) * 1)
                (fun b _ => by dsimp only [dijoinMatrix]; split_ifs <;> norm_num)
                (Finset.mem_univ a)
      simpa using weak_packing_covering_le hcov1 hy'
    exact hval_eq ▸ le_csSup hbdd ⟨yR, hyR_pack, rfl⟩
  -- For the reverse bound `tauDC D w ≤ fracPackingVal ℋ y`: use any real packing of `dijoinMatrix`
  -- projected to minimal dijoins in `ℋ.edges`, approximated arbitrarily closely from below by `ℚ`!
  have hge_real : nuStarDJ D w ≤ (fracPackingVal ℋ y : ℝ) := by
    have hne_set : {v : ℝ | ∃ y' : {J : Finset A // J ∈ dijoins D} → ℝ,
        TotalUnimodularity.IsFracPacking (dijoinMatrix D) w y' ∧
        ∑ J : {J : Finset A // J ∈ dijoins D}, ((1 : ℕ) : ℝ) * y' J = v}.Nonempty :=
      ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ => by simp⟩, by simp⟩
    refine csSup_le hne_set ?_
    rintro _ ⟨yR, hyR, rfl⟩
    -- Shrink every dijoin `J` to a minimal dijoin `minOf J ∈ ℋ.edges`.
    let minOf : {J : Finset A // J ∈ dijoins D} → Finset A := fun J =>
      (exists_min_dijoin_subset D hD J.1.card J.1 rfl (Finset.mem_filter.mp J.2).2).choose
    have hmin_mem : ∀ J, minOf J ∈ ℋ.edges := fun J =>
      (exists_min_dijoin_subset D hD J.1.card J.1 rfl (Finset.mem_filter.mp J.2).2).choose_spec.1
    have hmin_sub : ∀ J, minOf J ⊆ J.1 := fun J =>
      (exists_min_dijoin_subset D hD J.1.card J.1 rfl (Finset.mem_filter.mp J.2).2).choose_spec.2
    let zR : Finset A → ℝ := fun H =>
      ∑ J ∈ Finset.univ.filter (fun J : {J : Finset A // J ∈ dijoins D} => minOf J = H), yR J
    have hzR_nn : ∀ H, 0 ≤ zR H := fun H => Finset.sum_nonneg fun J _ => hyR.1 J
    have hzR_sum : ∑ H ∈ ℋ.edges, zR H = ∑ J : {J : Finset A // J ∈ dijoins D}, ((1 : ℕ) : ℝ) * yR J := by
      simp only [Nat.cast_one, one_mul, zR]
      exact Finset.sum_fiberwise_of_maps_to (fun J _ => hmin_mem J) yR
    have hzR_cap : ∀ a : A, (∑ H ∈ ℋ.edges, if a ∈ H then zR H else 0) ≤ (w a : ℝ) := by
      intro a
      have h1 : (∑ H ∈ ℋ.edges, if a ∈ H then zR H else 0) =
          ∑ J : {J : Finset A // J ∈ dijoins D}, if a ∈ minOf J then yR J else 0 := by
        calc (∑ H ∈ ℋ.edges, if a ∈ H then zR H else 0)
            = ∑ H ∈ ℋ.edges, ∑ J ∈ Finset.univ.filter (fun J : {J : Finset A // J ∈ dijoins D} => minOf J = H),
                if a ∈ minOf J then yR J else 0 := by
              refine Finset.sum_congr rfl fun H _ => ?_
              by_cases ha : a ∈ H
              · simp only [ha, ite_true, zR]
                refine Finset.sum_congr rfl fun J hJ => by simp [(Finset.mem_filter.mp hJ).2, ha]
              · simp only [ha, ite_false]
                exact (Finset.sum_eq_zero fun J hJ => by simp [(Finset.mem_filter.mp hJ).2, ha]).symm
          _ = ∑ J : {J : Finset A // J ∈ dijoins D}, if a ∈ minOf J then yR J else 0 :=
              Finset.sum_fiberwise_of_maps_to (fun J _ => hmin_mem J) _
      rw [h1]
      calc (∑ J : {J : Finset A // J ∈ dijoins D}, if a ∈ minOf J then yR J else 0)
          ≤ ∑ J : {J : Finset A // J ∈ dijoins D}, (dijoinMatrix D J a : ℝ) * yR J := by
            refine Finset.sum_le_sum fun J _ => ?_
            by_cases ha : a ∈ minOf J
            · simp [dijoinMatrix, ha, hmin_sub J ha]
            · simp only [ha, ite_false]
              exact mul_nonneg (by dsimp only [dijoinMatrix]; split_ifs <;> norm_num) (hyR.1 J)
        _ ≤ (w a : ℝ) := hyR.2 a
    -- Approximate `zR` from below by rational packings `zQ` with error `< ε`!
    rw [← hzR_sum]
    by_contra hlt
    push Not at hlt
    have hgap : 0 < (∑ H ∈ ℋ.edges, zR H) - (fracPackingVal ℋ y : ℝ) := by linarith
    have hE_pos : (0 : ℝ) < (ℋ.edges.card : ℝ) + 1 := by positivity
    let δ : ℝ := ((∑ H ∈ ℋ.edges, zR H) - (fracPackingVal ℋ y : ℝ)) / ((ℋ.edges.card : ℝ) + 1)
    have hδ_pos : 0 < δ := div_pos hgap hE_pos
    have hexQ : ∀ H ∈ ℋ.edges, ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ zR H ∧ zR H - δ < (q : ℝ) := by
      intro H _
      by_cases hz0 : zR H = 0
      · exact ⟨0, le_rfl, by simp [hz0], by simp only [Rat.cast_zero]; linarith⟩
      · have hz_pos : 0 < zR H := lt_of_le_of_ne (hzR_nn H) (Ne.symm hz0)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (zR H - δ) < zR H from max_lt hz_pos (by linarith))
        exact ⟨q, by exact_mod_cast le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq1),
          le_of_lt hq2, lt_of_le_of_lt (le_max_right _ _) hq1⟩
    let zQ : Finset A → ℚ := fun H => if hH : H ∈ ℋ.edges then (hexQ H hH).choose else 0
    have hzQ_pack : CutFlow.IsFracPacking ℋ w zQ := by
      refine ⟨fun H => ?_, fun H hH => by simp [zQ, hH], fun a => ?_⟩
      · dsimp only [zQ]; split_ifs with hH; exact (hexQ H hH).choose_spec.1; exact le_rfl
      · have hR : ((∑ H ∈ ℋ.edges, if a ∈ H then zQ H else 0 : ℚ) : ℝ) ≤ (w a : ℝ) := by
          rw [Rat.cast_sum]
          calc ∑ H ∈ ℋ.edges, ((if a ∈ H then zQ H else 0 : ℚ) : ℝ)
              ≤ ∑ H ∈ ℋ.edges, if a ∈ H then zR H else 0 := by
                refine Finset.sum_le_sum fun H hH => ?_
                split_ifs
                · simp only [zQ, hH, dite_true]; exact (hexQ H hH).choose_spec.2.1
                · simp
            _ ≤ (w a : ℝ) := hzR_cap a
        exact_mod_cast hR
    have hzQ_le : (fracPackingVal ℋ zQ : ℝ) ≤ (fracPackingVal ℋ y : ℝ) := by
      exact_mod_cast hy_opt.2 zQ hzQ_pack
    have hzQ_gt : (∑ H ∈ ℋ.edges, zR H) - (ℋ.edges.card : ℝ) * δ ≤ (fracPackingVal ℋ zQ : ℝ) := by
      rw [fracPackingVal, Rat.cast_sum]
      have hsub : ∑ H ∈ ℋ.edges, (zR H - δ) ≤ ∑ H ∈ ℋ.edges, (zQ H : ℝ) :=
        Finset.sum_le_sum fun H hH => by
          simp only [zQ, hH, dite_true]; exact le_of_lt (hexQ H hH).choose_spec.2.2
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsub
      exact hsub
    have hδ_mul : (ℋ.edges.card : ℝ) * δ < (∑ H ∈ ℋ.edges, zR H) - (fracPackingVal ℋ y : ℝ) := by
      have h1 : (ℋ.edges.card : ℝ) < (ℋ.edges.card : ℝ) + 1 := by linarith
      have h2 := mul_lt_mul_of_pos_right h1 hδ_pos
      have h3 : ((ℋ.edges.card : ℝ) + 1) * δ = (∑ H ∈ ℋ.edges, zR H) - (fracPackingVal ℋ y : ℝ) :=
        mul_div_cancel₀ _ (ne_of_gt hE_pos)
      linarith
    linarith
  have hval_eq : fracPackingVal ℋ y = (tauDC D w : ℚ) := by
    have hR : (fracPackingVal ℋ y : ℝ) = ((tauDC D w : ℚ) : ℝ) := by
      have : (fracPackingVal ℋ y : ℝ) = nuStarDJ D w := le_antisymm hle_real hge_real
      simpa [hreal_eq] using this
    exact_mod_cast hR
  have hOpt : CutFlow.IsFracOpt ℋ w (tauDC D w : ℚ) := hval_eq ▸ hy_opt
  exact ⟨hOpt, isFracOpt_exists_hasOptDenom hOpt⟩

/-- **Two-Sided Non-Tight Cross-Free Peeling Theorem (All-`k` Submodular-Flow Dijoin Packing):**
For ANY finite `MultiDigraph` with capacities `w : A → ℕ` and any `k : ℕ`, if every dicut has
capacity `≥ k` and the strictly non-tight dicut shores `{U ∈ dicutShores D | k < cutCap D w U}`
are **cross-free** (while tight dicuts `cutCap D w U = k` may cross arbitrarily!), then `(D, w)`
packs `k` integral dijoins (`HasDijoinPacking D w k`). -/
theorem hasDijoinPacking_of_crossFree_nontight (D : MultiDigraph V A) :
    ∀ (k : ℕ) (w : A → ℕ),
      (∀ U : Finset V, IsDicutShore D U → k ≤ cutCap D w U) →
      IsCrossFree ((dicutShores D).filter fun U => k < cutCap D w U) →
      HasDijoinPacking D w k := by
  intro k
  induction k with
  | zero =>
    intro w _ _
    exact hasDijoinPacking_zero D w
  | succ m ih =>
    intro w hcap hcf
    by_cases hm0 : m = 0
    · subst hm0
      -- `k = 1`: `J = {a | 0 < w a}` is a single dijoin of load `≤ w`.
      let J : Finset A := Finset.univ.filter fun a => 0 < w a
      refine ⟨fun _ => J, fun _ U hU => ?_, fun a => ?_⟩
      · have hpos : 0 < ∑ a ∈ dicut D U, w a := hcap U hU
        obtain ⟨a, ha, hwpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
        exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, Nat.pos_of_ne_zero hwpos⟩, ha⟩⟩
      · change (∑ _ : Fin 1, if a ∈ J then 1 else 0) ≤ w a
        rw [Fin.sum_univ_one]
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h <;> omega
    · -- `m ≥ 1` (`k = m + 1 ≥ 2`): peel one integral dijoin `f₁` via crossing-tight BoxPoly!
      let 𝒰 := dicutShores D
      let arc : A → V × V := fun a => (D.src a, D.tgt a)
      let L : {U : Finset V // U ∈ 𝒰} → ℤ := fun _ => 1
      let Uhi : {U : Finset V // U ∈ 𝒰} → ℤ := fun U => (cutCap D w U.1 : ℤ) - (m : ℤ)
      let M := signedCutMatrix 𝒰 arc
      have hcut_eq : ∀ (U : {U : Finset V // U ∈ 𝒰}) (x : A → ℝ),
          ∑ a : A, (M U a : ℝ) * x a = ∑ a ∈ dicut D U.1, x a := by
        intro U x
        have hcl := isClosedShore_of_isDicutShore (mem_dicutShores.mp U.2)
        calc ∑ a : A, (M U a : ℝ) * x a
            = ∑ a : A, if a ∈ dicut D U.1 then x a else 0 :=
              Finset.sum_congr rfl fun a _ => by
                dsimp only [M, signedCutMatrix, arc]
                rw [signedCut_eq_dicut_of_isClosedShore hcl a]
                split_ifs <;> simp
          _ = ∑ a ∈ dicut D U.1, x a := by rw [← Finset.sum_filter]; congr 1; ext a; simp
      have hne : (BoxPoly M (fun _ => 0) (fun a => (w a : ℤ)) L Uhi).Nonempty := by
        let xStar : A → ℝ := fun a => (w a : ℝ) / ((m + 1 : ℕ) : ℝ)
        have hden : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        refine ⟨xStar, fun a => ⟨by simpa [xStar] using div_nonneg (Nat.cast_nonneg (w a)) (le_of_lt hden), ?_⟩, fun U => ?_⟩
        · have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          simpa [xStar] using div_le_self (Nat.cast_nonneg (w a)) h1
        · rw [hcut_eq U xStar]
          have hsum : ∑ a ∈ dicut D U.1, xStar a = (cutCap D w U.1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            simp [xStar, cutCap, Finset.sum_div]
          rw [hsum]
          have hc_ge : m + 1 ≤ cutCap D w U.1 := hcap U.1 (mem_dicutShores.mp U.2)
          have hc_R : ((m + 1 : ℕ) : ℝ) ≤ (cutCap D w U.1 : ℝ) := by exact_mod_cast hc_ge
          refine ⟨?_, ?_⟩
          · rw [show (L U : ℝ) = 1 from by simp [L], one_le_div hden]; exact hc_R
          · rw [div_le_iff₀ hden]
            have hU_cast : (Uhi U : ℝ) = (cutCap D w U.1 : ℝ) - (m : ℝ) := by simp [Uhi]
            have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            rw [hU_cast, hm_cast]
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            nlinarith
      -- Tight shores at any point of `BoxPoly M 0 w L Uhi` form a crossing family!
      have htight_cross : ∀ x ∈ BoxPoly M (fun _ => 0) (fun a => (w a : ℤ)) L Uhi,
          IsCrossingFamily (𝒰.filter fun X =>
            ∃ hX : X ∈ 𝒰,
              (∑ a : A, (signedCut arc X a : ℝ) * x a = (L ⟨X, hX⟩ : ℝ)) ∨
              (∑ a : A, (signedCut arc X a : ℝ) * x a = (Uhi ⟨X, hX⟩ : ℝ))) := by
        intro x hxP X hX Y hY hcross
        rcases Finset.mem_filter.mp hX with ⟨hX𝒰, ⟨_, hXeq⟩⟩
        rcases Finset.mem_filter.mp hY with ⟨hY𝒰, ⟨_, hYeq⟩⟩
        obtain ⟨hI𝒰, hU𝒰⟩ := isCrossingFamily_dicutShores D X hX𝒰 Y hY𝒰 hcross
        have hmod_x : (∑ a : A, (signedCut arc (X ∩ Y) a : ℝ) * x a) +
            (∑ a : A, (signedCut arc (X ∪ Y) a : ℝ) * x a) =
            (∑ a : A, (signedCut arc X a : ℝ) * x a) +
            (∑ a : A, (signedCut arc Y a : ℝ) * x a) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← add_mul, ← add_mul]; congr 1; exact_mod_cast signedCut_modularity arc X Y a
        have hmod_w : cutCap D w (X ∩ Y) + cutCap D w (X ∪ Y) = cutCap D w X + cutCap D w Y := by
          rw [add_comm (cutCap D w (X ∩ Y)),
            ← cutCap_modularity w (isClosedShore_of_isDicutShore (mem_dicutShores.mp hX𝒰))
              (isClosedShore_of_isDicutShore (mem_dicutShores.mp hY𝒰))]
        have hI_box := hxP.2 ⟨X ∩ Y, hI𝒰⟩
        have hU_box := hxP.2 ⟨X ∪ Y, hU𝒰⟩
        have htight_lo_both : ∑ a : A, (signedCut arc X a : ℝ) * x a = 1 →
            ∑ a : A, (signedCut arc Y a : ℝ) * x a = 1 →
            (X ∩ Y ∈ 𝒰.filter fun Z => ∃ hZ : Z ∈ 𝒰,
              (∑ a : A, (signedCut arc Z a : ℝ) * x a = (L ⟨Z, hZ⟩ : ℝ)) ∨
              (∑ a : A, (signedCut arc Z a : ℝ) * x a = (Uhi ⟨Z, hZ⟩ : ℝ))) ∧
            (X ∪ Y ∈ 𝒰.filter fun Z => ∃ hZ : Z ∈ 𝒰,
              (∑ a : A, (signedCut arc Z a : ℝ) * x a = (L ⟨Z, hZ⟩ : ℝ)) ∨
              (∑ a : A, (signedCut arc Z a : ℝ) * x a = (Uhi ⟨Z, hZ⟩ : ℝ))) := by
          intro hX1 hY1
          have hI1 : (1 : ℝ) ≤ ∑ a : A, (signedCut arc (X ∩ Y) a : ℝ) * x a := by simpa [M, signedCutMatrix, L] using hI_box.1
          have hU1 : (1 : ℝ) ≤ ∑ a : A, (signedCut arc (X ∪ Y) a : ℝ) * x a := by simpa [M, signedCutMatrix, L] using hU_box.1
          exact ⟨Finset.mem_filter.mpr ⟨hI𝒰, ⟨hI𝒰, Or.inl (by simp [L]; linarith)⟩⟩,
                 Finset.mem_filter.mpr ⟨hU𝒰, ⟨hU𝒰, Or.inl (by simp [L]; linarith)⟩⟩⟩
        have htight_hi_both : ∑ a : A, (signedCut arc X a : ℝ) * x a = (Uhi ⟨X, hX𝒰⟩ : ℝ) →
            ∑ a : A, (signedCut arc Y a : ℝ) * x a = (Uhi ⟨Y, hY𝒰⟩ : ℝ) →
            (X ∩ Y ∈ 𝒰.filter fun Z => ∃ hZ : Z ∈ 𝒰,
              (∑ a : A, (signedCut arc Z a : ℝ) * x a = (L ⟨Z, hZ⟩ : ℝ)) ∨
              (∑ a : A, (signedCut arc Z a : ℝ) * x a = (Uhi ⟨Z, hZ⟩ : ℝ))) ∧
            (X ∪ Y ∈ 𝒰.filter fun Z => ∃ hZ : Z ∈ 𝒰,
              (∑ a : A, (signedCut arc Z a : ℝ) * x a = (L ⟨Z, hZ⟩ : ℝ)) ∨
              (∑ a : A, (signedCut arc Z a : ℝ) * x a = (Uhi ⟨Z, hZ⟩ : ℝ))) := by
          intro hXu hYu
          have hI2 : ∑ a : A, (signedCut arc (X ∩ Y) a : ℝ) * x a ≤ (Uhi ⟨X ∩ Y, hI𝒰⟩ : ℝ) := hI_box.2
          have hU2 : ∑ a : A, (signedCut arc (X ∪ Y) a : ℝ) * x a ≤ (Uhi ⟨X ∪ Y, hU𝒰⟩ : ℝ) := hU_box.2
          have hUhi_mod : (Uhi ⟨X ∩ Y, hI𝒰⟩ : ℝ) + (Uhi ⟨X ∪ Y, hU𝒰⟩ : ℝ) =
              (Uhi ⟨X, hX𝒰⟩ : ℝ) + (Uhi ⟨Y, hY𝒰⟩ : ℝ) := by
            have hmod_R : (cutCap D w (X ∩ Y) : ℝ) + (cutCap D w (X ∪ Y) : ℝ) =
                (cutCap D w X : ℝ) + (cutCap D w Y : ℝ) := by exact_mod_cast hmod_w
            simp only [Uhi, Int.cast_sub, Int.cast_natCast]; linarith
          exact ⟨Finset.mem_filter.mpr ⟨hI𝒰, ⟨hI𝒰, Or.inr (by linarith)⟩⟩,
                 Finset.mem_filter.mpr ⟨hU𝒰, ⟨hU𝒰, Or.inr (by linarith)⟩⟩⟩
        rcases hXeq with hX1 | hXu <;> rcases hYeq with hY1 | hYu
        · exact htight_lo_both (by simpa [L] using hX1) (by simpa [L] using hY1)
        · by_cases hXt : cutCap D w X = m + 1
          · have hXu' : ∑ a : A, (signedCut arc X a : ℝ) * x a = (Uhi ⟨X, hX𝒰⟩ : ℝ) := by
              simp only [Uhi, hXt, L, Int.cast_one] at hX1 ⊢; push_cast; linarith
            exact htight_hi_both hXu' hYu
          · by_cases hYt : cutCap D w Y = m + 1
            · have hY1' : ∑ a : A, (signedCut arc Y a : ℝ) * x a = 1 := by
                simp only [Uhi, hYt] at hYu; push_cast at hYu; linarith
              exact htight_lo_both (by simpa [L] using hX1) hY1'
            · exfalso
              have hXgt : m + 1 < cutCap D w X := lt_of_le_of_ne (hcap X (mem_dicutShores.mp hX𝒰)) (Ne.symm hXt)
              have hYgt : m + 1 < cutCap D w Y := lt_of_le_of_ne (hcap Y (mem_dicutShores.mp hY𝒰)) (Ne.symm hYt)
              exact (isCrossFree_iff_no_crossing _).mp hcf
                X (Finset.mem_filter.mpr ⟨hX𝒰, hXgt⟩)
                Y (Finset.mem_filter.mpr ⟨hY𝒰, hYgt⟩) hcross
        · by_cases hYt : cutCap D w Y = m + 1
          · have hYu' : ∑ a : A, (signedCut arc Y a : ℝ) * x a = (Uhi ⟨Y, hY𝒰⟩ : ℝ) := by
              simp only [Uhi, hYt, L, Int.cast_one] at hY1 ⊢; push_cast; linarith
            exact htight_hi_both hXu hYu'
          · by_cases hXt : cutCap D w X = m + 1
            · have hX1' : ∑ a : A, (signedCut arc X a : ℝ) * x a = 1 := by
                simp only [Uhi, hXt] at hXu; push_cast at hXu; linarith
              exact htight_lo_both hX1' (by simpa [L] using hY1)
            · exfalso
              have hXgt : m + 1 < cutCap D w X := lt_of_le_of_ne (hcap X (mem_dicutShores.mp hX𝒰)) (Ne.symm hXt)
              have hYgt : m + 1 < cutCap D w Y := lt_of_le_of_ne (hcap Y (mem_dicutShores.mp hY𝒰)) (Ne.symm hYt)
              exact (isCrossFree_iff_no_crossing _).mp hcf
                X (Finset.mem_filter.mpr ⟨hX𝒰, hXgt⟩)
                Y (Finset.mem_filter.mpr ⟨hY𝒰, hYgt⟩) hcross
        · exact htight_hi_both hXu hYu
      obtain ⟨z, hzP, _⟩ := crossing_tight_boxPoly_exists_int_min 𝒰 arc
        (fun _ => 0) (fun a => (w a : ℤ)) L Uhi (fun _ => 0) hne htight_cross
      have hz_nn : ∀ a, 0 ≤ z a := fun a => by
        have h0 : (0 : ℝ) ≤ (z a : ℝ) := by simpa using (hzP.1 a).1
        exact_mod_cast h0
      have hz_le : ∀ a, z a ≤ (w a : ℤ) := fun a => by
        have h1 : (z a : ℝ) ≤ (w a : ℝ) := by simpa using (hzP.1 a).2
        exact_mod_cast h1
      let f₁ : A → ℕ := fun a => (z a).toNat
      have hf₁_le : ∀ a, f₁ a ≤ w a := fun a => by
        have : (f₁ a : ℤ) = z a := Int.toNat_of_nonneg (hz_nn a)
        have := hz_le a; omega
      let J₁ : Finset A := Finset.univ.filter fun a => 0 < f₁ a
      let w' : A → ℕ := fun a => w a - f₁ a
      have hf₁_cut : ∀ U : Finset V, IsDicutShore D U →
          1 ≤ ∑ a ∈ dicut D U, f₁ a ∧ ∑ a ∈ dicut D U, f₁ a + m ≤ cutCap D w U := by
        intro U hU
        have hrow := hzP.2 ⟨U, mem_dicutShores.mpr hU⟩
        rw [hcut_eq ⟨U, mem_dicutShores.mpr hU⟩] at hrow
        have hcast : ∑ a ∈ dicut D U, (z a : ℝ) = ((∑ a ∈ dicut D U, f₁ a : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun a _ => by
            have : (f₁ a : ℤ) = z a := Int.toNat_of_nonneg (hz_nn a)
            exact_mod_cast this.symm
        rw [hcast] at hrow
        have h1 : (1 : ℝ) ≤ ((∑ a ∈ dicut D U, f₁ a : ℕ) : ℝ) := by simpa [L] using hrow.1
        have h2 : ((∑ a ∈ dicut D U, f₁ a : ℕ) : ℝ) ≤ (cutCap D w U : ℝ) - (m : ℝ) := by
          simpa [Uhi] using hrow.2
        have h1N : 1 ≤ ∑ a ∈ dicut D U, f₁ a := by exact_mod_cast h1
        have h2N : ∑ a ∈ dicut D U, f₁ a + m ≤ cutCap D w U := by
          have hR : ((∑ a ∈ dicut D U, f₁ a + m : ℕ) : ℝ) ≤ (cutCap D w U : ℝ) := by
            rw [Nat.cast_add]; linarith
          exact_mod_cast hR
        exact ⟨h1N, h2N⟩
      have hJ₁ : IsDijoin D J₁ := fun U hU => by
        have hpos : 0 < ∑ a ∈ dicut D U, f₁ a := (hf₁_cut U hU).1
        obtain ⟨a, ha, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
        exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, Nat.pos_of_ne_zero hne0⟩, ha⟩⟩
      have hcut_w' : ∀ U : Finset V, cutCap D w' U + ∑ a ∈ dicut D U, f₁ a = cutCap D w U := by
        intro U
        rw [cutCap, cutCap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (hf₁_le a)
      have hcap' : ∀ U : Finset V, IsDicutShore D U → m ≤ cutCap D w' U := by
        intro U hU
        have h1 := (hf₁_cut U hU).2
        have h2 := hcut_w' U
        omega
      have hcf' : IsCrossFree ((dicutShores D).filter fun U => m < cutCap D w' U) := by
        intro U hU W hW
        have hsub : ∀ X ∈ (dicutShores D).filter (fun Z => m < cutCap D w' Z),
            X ∈ (dicutShores D).filter (fun Z => m + 1 < cutCap D w Z) := by
          intro X hX
          rcases Finset.mem_filter.mp hX with ⟨hX𝒰, hXgt⟩
          refine Finset.mem_filter.mpr ⟨hX𝒰, ?_⟩
          have h1 := (hf₁_cut X (mem_dicutShores.mp hX𝒰)).1
          have h2 := hcut_w' X
          omega
        exact hcf U (hsub U hU) W (hsub W hW)
      obtain ⟨Jrest, hJrest, hcap_rest⟩ := ih w' hcap' hcf'
      refine ⟨Fin.cons J₁ Jrest, ?_, ?_⟩
      · intro i
        refine Fin.cases hJ₁ hJrest i
      · intro a
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hJ₁_le : (if a ∈ J₁ then 1 else 0) ≤ f₁ a := by
          simp only [J₁, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> omega
        have hrest_le : (∑ i : Fin m, if a ∈ Jrest i then 1 else 0) ≤ w' a := hcap_rest a
        have hw_le : f₁ a ≤ w a := hf₁_le a
        dsimp only [w'] at hrest_le
        omega

end LucchesiYounger

end DATG.Core.LucchesiYounger
