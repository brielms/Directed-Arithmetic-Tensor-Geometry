/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DPCG
import DATG.Core.MatroidIntersection
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# DATG.Core.EntropicLLL — Lopsided LLL, Shearer's Exact Criterion, & Finite Information Theory

Maximum-generality probabilistic local-lemma and finite Shannon-entropy engine for Directed
Arithmetic Tensor Geometry (DATG) — purely finite over `Fintype` / `Finset` with zero
`MeasureTheory` dependencies and zero conjecture-specific specializations:

1. **Finite Probability Spaces, Lopsided Dependency Graphs, & Asymmetric LLL (`Section 1`):**
   - `ProbSpace Ω` (reusing `DATG.Core.DPCG.Simplex Ω`), event probability `prob μ E`,
     avoidance events `avoidAll A S`, boolean sign-choices `eventChoice A S σ`, and symmetric
     irreflexive dependency graphs `DepGraph I` with neighbor set `depNbrs G i`.
   - Lopsided dependency condition `IsLopsidedDep μ G A p` (implied by standard Alon–Spencer
     mutual independence `IsMutuallyIndepOfDep μ G A` with `prob μ (A i) ≤ p i`).
   - Division-free Asymmetric Lopsided Lovász Local Lemma (`lopsided_asymmetric_lll`),
     sharp degree-`d` Symmetric LLL (`symmetric_lll`), and classical `e·p·(d+1) ≤ 1`
     Symmetric LLL (`symmetric_lll_exp`, valid for all `d : ℕ`).

2. **Shearer's Exact Sharp Independence-Polynomial Criterion (1985) (`Section 2`):**
   - Multivariate alternating independence polynomial `indepPoly G p S`, deletion–contraction
     recurrence (`indepPoly_erase`, `indepPoly_insert`), and antitonicity.
   - Shearer's Exact Sufficiency Theorem (`shearer_lll_sufficiency`) via strong induction on
     the exact ratio inequality `indepPoly G p S * prob μ (avoidAll A T) ≤ indepPoly G p T * prob μ (avoidAll A S)`.
   - Unification Corollary (`asymmetric_lll_implies_shearer`): every Asymmetric LLL witness `x`
     satisfies `∏ i ∈ S, (1 - x i) ≤ indepPoly G p S` for all `S`.
   - Shearer's Exact Necessity / Sharpness Theorem (`shearer_lll_necessity`) & full iff
     characterization (`shearer_lll_iff`): via critical scaling `t* ∈ (0, 1]` and explicit
     Möbius inversion on the hard-core independent-set support inside `Finset I`, constructing a
     finite probability space with `prob μ (A i) ≤ p i`, full mutual independence
     `IsMutuallyIndepOfDep μ G A`, exact edgewise disjointness `Disjoint (A i) (A j)`, and
     `prob μ (avoidAll A Finset.univ) = 0`.

3. **Finite Shannon Entropy, Submodularity, Mutual Information, & Shearer's Entropy Lemma
   (1986) (`Section 3`):**
   - `shannonEntropy`, `pushforward`, `rvEntropy`, `pairRV`, `condEntropy`, and `mutualInfo`.
   - Core Shannon laws via `Real.concaveOn_negMulLog`: nonnegativity, maximum entropy bound
     (`shannonEntropy_le_log_card`, `shannonEntropy_le_log_support_card`, `shannonEntropy_uniform`),
     data processing (`rvEntropy_comp_le`), injective/bijective invariance, chain rule, exact
     fiberwise conditional entropy, conditioning reduces entropy, strong subadditivity, and
     the `DATG.Core.DPCG.klDiv` mutual-information bridge (`mutualInfo_eq_klDiv`,
     `mutualInfo_eq_zero_iff_indep`).
   - Joint tuple entropy `tupleEntropy`, submodularity (`tupleEntropy_submodular`), real
     polymatroid abstraction (`RealPolymatroid`, `entropyPolymatroid`, and
     `MatroidIntersection.Polymatroid` bridge), Shearer's Entropy Lemma
     (`shearer_entropy_lemma`, `shearer_entropy_lemma_indexed`), Shearer's Projection Counting
     Inequality (`shearer_projection_counting`), and Loomis–Whitney (`loomis_whitney`) over
     arbitrary (not necessarily finite) coordinate types.
-/

namespace DATG.Core.EntropicLLL

open Finset
open scoped BigOperators

/-! ## Section 1: Finite Probability Spaces, Lopsided Dependency Graphs, & Asymmetric LLL -/

section FiniteProbability

/-- A finite probability space on `Ω`, reusing `DATG.Core.DPCG.Simplex Ω`. -/
abbrev ProbSpace (Ω : Type*) [Fintype Ω] := DATG.Core.DPCG.Simplex Ω

variable {Ω I : Type*} [Fintype Ω]

/-- Event probability `P_μ(E) = ∑ ω ∈ E, μ ω`. -/
def prob (μ : ProbSpace Ω) (E : Finset Ω) : ℝ :=
  ∑ ω ∈ E, μ ω

@[simp]
theorem prob_empty (μ : ProbSpace Ω) : prob μ ∅ = 0 := by
  simp [prob]

@[simp]
theorem prob_univ (μ : ProbSpace Ω) : prob μ Finset.univ = 1 :=
  μ.sum_eq_one

theorem prob_nonneg (μ : ProbSpace Ω) (E : Finset Ω) : 0 ≤ prob μ E :=
  Finset.sum_nonneg fun ω _ => μ.nonneg ω

theorem prob_mono (μ : ProbSpace Ω) {E F : Finset Ω} (h : E ⊆ F) :
    prob μ E ≤ prob μ F :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun ω _ _ => μ.nonneg ω

theorem prob_le_one (μ : ProbSpace Ω) (E : Finset Ω) : prob μ E ≤ 1 := by
  calc prob μ E ≤ prob μ Finset.univ := prob_mono μ (Finset.subset_univ E)
    _ = 1 := prob_univ μ

theorem prob_union_add_inter [DecidableEq Ω] (μ : ProbSpace Ω) (E F : Finset Ω) :
    prob μ (E ∪ F) + prob μ (E ∩ F) = prob μ E + prob μ F :=
  Finset.sum_union_inter

theorem prob_union_le [DecidableEq Ω] (μ : ProbSpace Ω) (E F : Finset Ω) :
    prob μ (E ∪ F) ≤ prob μ E + prob μ F := by
  have h1 := prob_union_add_inter μ E F
  have h2 := prob_nonneg μ (E ∩ F)
  linarith

theorem prob_sdiff [DecidableEq Ω] (μ : ProbSpace Ω) {E F : Finset Ω} (h : F ⊆ E) :
    prob μ (E \ F) = prob μ E - prob μ F := by
  have hunion : E \ F ∪ F = E := Finset.sdiff_union_of_subset h
  have hdisj : Disjoint (E \ F) F := Finset.sdiff_disjoint
  have hsum : prob μ (E \ F) + prob μ F = prob μ E := by
    unfold prob
    rw [← Finset.sum_union hdisj, hunion]
  linarith

theorem prob_compl [DecidableEq Ω] (μ : ProbSpace Ω) (E : Finset Ω) :
    prob μ Eᶜ = 1 - prob μ E := by
  rw [Finset.compl_eq_univ_sdiff, prob_sdiff μ (Finset.subset_univ E), prob_univ]

theorem prob_biUnion_le [DecidableEq Ω] (μ : ProbSpace Ω) (S : Finset I) (A : I → Finset Ω) :
    prob μ (S.biUnion A) ≤ ∑ i ∈ S, prob μ (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    linarith [prob_union_le μ (A i) (S.biUnion A), ih]

theorem exists_mem_pos_of_prob_pos {μ : ProbSpace Ω} {E : Finset Ω} (h : 0 < prob μ E) :
    ∃ ω ∈ E, 0 < μ ω := by
  by_contra hnone
  push Not at hnone
  have hzero : prob μ E = 0 :=
    Finset.sum_eq_zero fun ω hω => le_antisymm (hnone ω hω) (μ.nonneg ω)
  linarith

/-- The event that none of the bad events `{A j | j ∈ S}` occur. -/
def avoidAll [DecidableEq Ω] (A : I → Finset Ω) (S : Finset I) : Finset Ω :=
  Finset.univ.filter fun ω => ∀ j ∈ S, ω ∉ A j

/-- Full boolean sign-choice event `⋂_{j ∈ S} A_j^{σ j}`. -/
def eventChoice [DecidableEq Ω] (A : I → Finset Ω) (S : Finset I) (σ : I → Bool) : Finset Ω :=
  Finset.univ.filter fun ω => ∀ j ∈ S, (ω ∈ A j) ↔ σ j = true

@[simp]
theorem mem_avoidAll [DecidableEq Ω] {A : I → Finset Ω} {S : Finset I} {ω : Ω} :
    ω ∈ avoidAll A S ↔ ∀ j ∈ S, ω ∉ A j := by
  simp [avoidAll]

@[simp]
theorem mem_eventChoice [DecidableEq Ω] {A : I → Finset Ω} {S : Finset I} {σ : I → Bool} {ω : Ω} :
    ω ∈ eventChoice A S σ ↔ ∀ j ∈ S, (ω ∈ A j) ↔ σ j = true := by
  simp [eventChoice]

@[simp]
theorem avoidAll_empty [DecidableEq Ω] (A : I → Finset Ω) :
    avoidAll A (∅ : Finset I) = Finset.univ := by
  ext ω; simp [avoidAll]

theorem eventChoice_false_eq_avoidAll [DecidableEq Ω] (A : I → Finset Ω) (S : Finset I) :
    eventChoice A S (fun _ => false) = avoidAll A S := by
  ext ω; simp [eventChoice, avoidAll]

theorem avoidAll_insert [DecidableEq Ω] [DecidableEq I] (A : I → Finset Ω) (i : I) (S : Finset I) :
    avoidAll A (insert i S) = avoidAll A S \ A i := by
  ext ω
  simp only [mem_avoidAll, Finset.mem_insert, Finset.mem_sdiff]
  constructor
  · intro h
    exact ⟨fun j hj => h j (Or.inr hj), h i (Or.inl rfl)⟩
  · rintro ⟨hS, hi⟩ j (rfl | hj)
    · exact hi
    · exact hS j hj

theorem avoidAll_subset_of_subset [DecidableEq Ω] (A : I → Finset Ω) {S T : Finset I}
    (h : S ⊆ T) : avoidAll A T ⊆ avoidAll A S := by
  intro ω hω
  rw [mem_avoidAll] at hω ⊢
  exact fun j hj => hω j (h hj)

theorem avoidAll_union [DecidableEq Ω] [DecidableEq I] (A : I → Finset Ω) (S T : Finset I) :
    avoidAll A (S ∪ T) = avoidAll A S ∩ avoidAll A T := by
  ext ω
  simp only [mem_avoidAll, Finset.mem_union, Finset.mem_inter]
  constructor
  · intro h
    exact ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩
  · rintro ⟨hS, hT⟩ j (hj | hj)
    · exact hS j hj
    · exact hT j hj

@[simp]
theorem prob_avoidAll_empty [DecidableEq Ω] (μ : ProbSpace Ω) (A : I → Finset Ω) :
    prob μ (avoidAll A (∅ : Finset I)) = 1 := by
  rw [avoidAll_empty, prob_univ]

theorem prob_avoidAll_insert [DecidableEq Ω] [DecidableEq I]
    (μ : ProbSpace Ω) (A : I → Finset Ω) (i : I) (S : Finset I) :
    prob μ (avoidAll A (insert i S)) =
      prob μ (avoidAll A S) - prob μ (A i ∩ avoidAll A S) := by
  have heq : avoidAll A (insert i S) = avoidAll A S \ (A i ∩ avoidAll A S) := by
    rw [avoidAll_insert]
    ext ω
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [heq, prob_sdiff μ Finset.inter_subset_right]

/-- Symmetric irreflexive dependency graph on an index type `I`. -/
structure DepGraph (I : Type*) where
  /-- Dependency adjacency relation. -/
  dep : I → I → Prop
  /-- No vertex depends on itself (irreflexivity). -/
  irrefl : ∀ i, ¬ dep i i
  /-- Dependency is symmetric. -/
  symm : ∀ {i j}, dep i j → dep j i

namespace DepGraph

/-- Open dependency neighborhood `Γ(i) = {j | G.dep i j}`. -/
noncomputable def depNbrs [Fintype I] (G : DepGraph I) (i : I) : Finset I :=
  open Classical in
  Finset.univ.filter fun j => G.dep i j

/-- Closed dependency neighborhood `Γ⁺(i) = {i} ∪ Γ(i)`. -/
noncomputable def closedDepNbrs [Fintype I] [DecidableEq I] (G : DepGraph I) (i : I) : Finset I :=
  insert i (G.depNbrs i)

/-- Independent set in the dependency graph `G`. -/
def IsIndep (G : DepGraph I) (T : Finset I) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, ¬ G.dep i j

@[simp]
theorem mem_depNbrs [Fintype I] (G : DepGraph I) {i j : I} :
    j ∈ G.depNbrs i ↔ G.dep i j := by
  classical
  simp [depNbrs]

theorem not_mem_depNbrs_self [Fintype I] (G : DepGraph I) (i : I) :
    i ∉ G.depNbrs i := by
  rw [mem_depNbrs]
  exact G.irrefl i

theorem mem_depNbrs_symm [Fintype I] (G : DepGraph I) {i j : I} :
    j ∈ G.depNbrs i ↔ i ∈ G.depNbrs j := by
  simp only [mem_depNbrs]
  exact ⟨G.symm, G.symm⟩

@[simp]
theorem isIndep_empty (G : DepGraph I) : G.IsIndep ∅ := by
  intro i hi
  simp at hi

theorem isIndep_subset (G : DepGraph I) {T U : Finset I} (h : T ⊆ U) (hU : G.IsIndep U) :
    G.IsIndep T :=
  fun i hi j hj => hU i (h hi) j (h hj)

theorem isIndep_singleton (G : DepGraph I) (i : I) : G.IsIndep {i} := by
  intro x hx y hy
  simp only [Finset.mem_singleton] at hx hy
  subst hx; subst hy
  exact G.irrefl _

theorem isIndep_insert_iff [DecidableEq I] (G : DepGraph I) {i : I} {T : Finset I} :
    G.IsIndep (insert i T) ↔ G.IsIndep T ∧ ∀ j ∈ T, ¬ G.dep i j := by
  constructor
  · intro h
    refine ⟨G.isIndep_subset (Finset.subset_insert i T) h, fun j hj =>
      h i (Finset.mem_insert_self i T) j (Finset.mem_insert_of_mem hj)⟩
  · rintro ⟨hT, hi⟩ x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx' <;>
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact G.irrefl _
    · exact hi y hy'
    · exact fun hdep => hi x hx' (G.symm hdep)
    · exact hT x hx' y hy'

end DepGraph

/-- **Lopsided Dependency Condition (Erdős–Spencer 1991):**
for every `i` and every `S` disjoint from `{i} ∪ Γ(i)`,
`P(A_i ∩ ⋂_{j ∈ S} A_jᶜ) ≤ p_i · P(⋂_{j ∈ S} A_jᶜ)`. -/
def IsLopsidedDep [DecidableEq Ω] [Fintype I] [DecidableEq I]
    (μ : ProbSpace Ω) (G : DepGraph I) (A : I → Finset Ω) (p : I → ℝ) : Prop :=
  ∀ (i : I) (S : Finset I), Disjoint S (insert i (G.depNbrs i)) →
    prob μ (A i ∩ avoidAll A S) ≤ p i * prob μ (avoidAll A S)

/-- **Standard Mutual Independence Condition (Lovász 1975 / Alon–Spencer):**
each `A_i` is mutually independent of the family `{A_j | j ∉ {i} ∪ Γ(i)}`. -/
def IsMutuallyIndepOfDep [DecidableEq Ω] [Fintype I] [DecidableEq I]
    (μ : ProbSpace Ω) (G : DepGraph I) (A : I → Finset Ω) : Prop :=
  ∀ (i : I) (S : Finset I) (σ : I → Bool), Disjoint S (insert i (G.depNbrs i)) →
    prob μ (A i ∩ eventChoice A S σ) = prob μ (A i) * prob μ (eventChoice A S σ)

/-- Standard mutual independence with upper bounds `prob μ (A i) ≤ p i` implies `IsLopsidedDep`. -/
theorem isLopsidedDep_of_mutuallyIndep [DecidableEq Ω] [Fintype I] [DecidableEq I]
    {μ : ProbSpace Ω} {G : DepGraph I} {A : I → Finset Ω} {p : I → ℝ}
    (hind : IsMutuallyIndepOfDep μ G A) (hp : ∀ i, prob μ (A i) ≤ p i) :
    IsLopsidedDep μ G A p := by
  intro i S hdisj
  have heq := hind i S (fun _ => false) hdisj
  rw [eventChoice_false_eq_avoidAll] at heq
  rw [heq]
  exact mul_le_mul_of_nonneg_right (hp i) (prob_nonneg μ (avoidAll A S))

/-- Taking `S = ∅` in `IsLopsidedDep` yields `prob μ (A i) ≤ p i`. -/
theorem prob_le_of_isLopsidedDep [DecidableEq Ω] [Fintype I] [DecidableEq I]
    {μ : ProbSpace Ω} {G : DepGraph I} {A : I → Finset Ω} {p : I → ℝ}
    (hdep : IsLopsidedDep μ G A p) (i : I) :
    prob μ (A i) ≤ p i := by
  have h := hdep i ∅ (Finset.disjoint_empty_left _)
  simpa [avoidAll_empty, prob_univ] using h

/-! ### Asymmetric & Symmetric Lopsided Lovász Local Lemma -/

/-- Elementary product bound: if `S₁ ⊆ S₂` and `0 ≤ a j ≤ 1` on `S₂`, then
`∏ j ∈ S₂, a j ≤ ∏ j ∈ S₁, a j`. -/
private theorem prod_le_prod_of_subset_unit {α : Type*} [DecidableEq α]
    {S₁ S₂ : Finset α} (hsub : S₁ ⊆ S₂) {a : α → ℝ}
    (h0 : ∀ j ∈ S₂, 0 ≤ a j) (h1 : ∀ j ∈ S₂, a j ≤ 1) :
    ∏ j ∈ S₂, a j ≤ ∏ j ∈ S₁, a j := by
  rw [← Finset.prod_sdiff hsub]
  have hle1 : ∀ T : Finset α, T ⊆ S₂ → ∏ j ∈ T, a j ≤ 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert x T hx ih =>
      intro hT
      rw [Finset.prod_insert hx]
      have hx0 : 0 ≤ a x := h0 x (hT (Finset.mem_insert_self x T))
      have hx1 : a x ≤ 1 := h1 x (hT (Finset.mem_insert_self x T))
      have hTnn : 0 ≤ ∏ j ∈ T, a j :=
        Finset.prod_nonneg fun j hj => h0 j (hT (Finset.mem_insert_of_mem hj))
      have hTle : ∏ j ∈ T, a j ≤ 1 := ih (Finset.Subset.trans (Finset.subset_insert x T) hT)
      nlinarith
  have hnn : 0 ≤ ∏ j ∈ S₁, a j :=
    Finset.prod_nonneg fun j hj => h0 j (hsub hj)
  nlinarith [hle1 (S₂ \ S₁) Finset.sdiff_subset]

/-- Division-free telescoping step: if conditional avoidance bounds hold for every proper subset
`U ⊂ S` and `j ∈ S \ U`, then `(∏ j ∈ S \ T, (1 - x j)) * P(avoidAll A T) ≤ P(avoidAll A S)`
for every `T ⊆ S`. -/
private theorem prod_one_sub_mul_prob_avoidAll_le [DecidableEq Ω] [DecidableEq I]
    {μ : ProbSpace Ω} {A : I → Finset Ω} {x : I → ℝ}
    (hx1 : ∀ i, x i < 1) {S : Finset I}
    (hstep : ∀ U : Finset I, U ⊂ S → ∀ j ∈ S \ U,
      prob μ (A j ∩ avoidAll A U) ≤ x j * prob μ (avoidAll A U)) :
    ∀ T : Finset I, T ⊆ S →
      (∏ j ∈ S \ T, (1 - x j)) * prob μ (avoidAll A T) ≤ prob μ (avoidAll A S) := by
  suffices h : ∀ k : ℕ, ∀ T : Finset I, T ⊆ S → (S \ T).card = k →
      (∏ j ∈ S \ T, (1 - x j)) * prob μ (avoidAll A T) ≤ prob μ (avoidAll A S) by
    intro T hTS
    exact h (S \ T).card T hTS rfl
  intro k
  induction k with
  | zero =>
    intro T hTS hcard
    have hempty : S \ T = ∅ := Finset.card_eq_zero.mp hcard
    have hEq : T = S := Finset.Subset.antisymm hTS (Finset.sdiff_eq_empty_iff_subset.mp hempty)
    subst hEq
    simp
  | succ k ih =>
    intro T hTS hcard
    have hne : (S \ T).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
    have hjT : j ∉ T := (Finset.mem_sdiff.mp hj).2
    let T' : Finset I := insert j T
    have hT'S : T' ⊆ S := Finset.insert_subset hjS hTS
    have hsdiff_eq : S \ T = insert j (S \ T') := by
      ext u
      simp only [T', Finset.mem_sdiff, Finset.mem_insert]
      by_cases huj : u = j
      · subst huj; simp [hjS, hjT]
      · simp [huj]
    have hj_not_sdiff : j ∉ S \ T' := by
      simp [T']
    have hcard' : (S \ T').card = k := by
      rw [hsdiff_eq, Finset.card_insert_of_notMem hj_not_sdiff] at hcard
      omega
    have hTss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨hTS, fun hEq => hjT (hEq ▸ hjS)⟩
    have hcond_j : prob μ (A j ∩ avoidAll A T) ≤ x j * prob μ (avoidAll A T) :=
      hstep T hTss j hj
    have hprob_T' : (1 - x j) * prob μ (avoidAll A T) ≤ prob μ (avoidAll A T') := by
      dsimp only [T']
      rw [prob_avoidAll_insert]
      linarith
    have hprod_nn : 0 ≤ ∏ u ∈ S \ T', (1 - x u) :=
      Finset.prod_nonneg fun u _ => sub_nonneg.mpr (le_of_lt (hx1 u))
    calc (∏ u ∈ S \ T, (1 - x u)) * prob μ (avoidAll A T)
        = (∏ u ∈ S \ T', (1 - x u)) * ((1 - x j) * prob μ (avoidAll A T)) := by
            rw [hsdiff_eq, Finset.prod_insert hj_not_sdiff]; ring
      _ ≤ (∏ u ∈ S \ T', (1 - x u)) * prob μ (avoidAll A T') :=
            mul_le_mul_of_nonneg_left hprob_T' hprod_nn
      _ ≤ prob μ (avoidAll A S) := ih T' hT'S hcard'

/-- **Inductive Conditional Bound for the Asymmetric Lopsided Lovász Local Lemma:**
under the LLL threshold conditions, for every `S : Finset I` and `i ∉ S`,
`P(A_i ∩ avoidAll A S) ≤ x_i · P(avoidAll A S)`, `∏_{j ∈ S} (1 - x_j) ≤ P(avoidAll A S)`,
and `0 < P(avoidAll A S)`. -/
theorem lopsided_asymmetric_lll_cond [DecidableEq Ω] [Fintype I] [DecidableEq I]
    {μ : ProbSpace Ω} {G : DepGraph I} {A : I → Finset Ω} {p x : I → ℝ}
    (hdep : IsLopsidedDep μ G A p)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hcond : ∀ i, p i ≤ x i * ∏ j ∈ G.depNbrs i, (1 - x j)) :
    (∀ (S : Finset I) (i : I), i ∉ S →
      prob μ (A i ∩ avoidAll A S) ≤ x i * prob μ (avoidAll A S)) ∧
    (∀ S : Finset I, ∏ j ∈ S, (1 - x j) ≤ prob μ (avoidAll A S)) ∧
    (∀ S : Finset I, 0 < prob μ (avoidAll A S)) := by
  have hmain : ∀ n : ℕ, ∀ S : Finset I, S.card = n → ∀ i : I, i ∉ S →
      prob μ (A i ∩ avoidAll A S) ≤ x i * prob μ (avoidAll A S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hScard i hiS
      let S₁ : Finset I := S ∩ G.depNbrs i
      let S₂ : Finset I := S \ G.depNbrs i
      have hS₂_sub : S₂ ⊆ S := Finset.sdiff_subset
      have hS_sdiff_S₂ : S \ S₂ = S₁ := by
        ext j
        simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hS₁_sub : S₁ ⊆ G.depNbrs i := Finset.inter_subset_right
      have hS₂_disj : Disjoint S₂ (insert i (G.depNbrs i)) := by
        rw [Finset.disjoint_left]
        intro j hj
        have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
        have hjN : j ∉ G.depNbrs i := (Finset.mem_sdiff.mp hj).2
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun hji => hiS (hji ▸ hjS), hjN⟩
      have htel : (∏ j ∈ S₁, (1 - x j)) * prob μ (avoidAll A S₂) ≤
          prob μ (avoidAll A S) := by
        rw [← hS_sdiff_S₂]
        refine prod_one_sub_mul_prob_avoidAll_le hx1 ?_ S₂ hS₂_sub
        intro U hUss j hj
        have hUcard : U.card < n := by
          rw [← hScard]
          exact Finset.card_lt_card hUss
        exact ih U.card hUcard U rfl j (Finset.mem_sdiff.mp hj).2
      have hprod_le : ∏ j ∈ G.depNbrs i, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) :=
        prod_le_prod_of_subset_unit hS₁_sub
          (fun j _ => sub_nonneg.mpr (le_of_lt (hx1 j)))
          (fun j _ => by linarith [hx0 j])
      have hmono : prob μ (A i ∩ avoidAll A S) ≤ prob μ (A i ∩ avoidAll A S₂) :=
        prob_mono μ (Finset.inter_subset_inter_left (avoidAll_subset_of_subset A hS₂_sub))
      have hlop : prob μ (A i ∩ avoidAll A S₂) ≤ p i * prob μ (avoidAll A S₂) :=
        hdep i S₂ hS₂_disj
      have hprob_nn : 0 ≤ prob μ (avoidAll A S₂) := prob_nonneg μ _
      calc prob μ (A i ∩ avoidAll A S)
          ≤ prob μ (A i ∩ avoidAll A S₂) := hmono
        _ ≤ p i * prob μ (avoidAll A S₂) := hlop
        _ ≤ (x i * ∏ j ∈ G.depNbrs i, (1 - x j)) * prob μ (avoidAll A S₂) :=
              mul_le_mul_of_nonneg_right (hcond i) hprob_nn
        _ ≤ (x i * ∏ j ∈ S₁, (1 - x j)) * prob μ (avoidAll A S₂) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hprod_le (hx0 i)) hprob_nn
        _ = x i * ((∏ j ∈ S₁, (1 - x j)) * prob μ (avoidAll A S₂)) := by ring
        _ ≤ x i * prob μ (avoidAll A S) := mul_le_mul_of_nonneg_left htel (hx0 i)
  have hcond_all : ∀ (S : Finset I) (i : I), i ∉ S →
      prob μ (A i ∩ avoidAll A S) ≤ x i * prob μ (avoidAll A S) :=
    fun S i hi => hmain S.card S rfl i hi
  have hprod_bound : ∀ S : Finset I, ∏ j ∈ S, (1 - x j) ≤ prob μ (avoidAll A S) := by
    intro S
    have h := prod_one_sub_mul_prob_avoidAll_le hx1
      (fun U _ j hj => hcond_all U j (Finset.mem_sdiff.mp hj).2) (∅ : Finset I) (Finset.empty_subset S)
    simpa [prob_avoidAll_empty] using h
  refine ⟨hcond_all, hprod_bound, fun S => ?_⟩
  have hpos : 0 < ∏ j ∈ S, (1 - x j) :=
    Finset.prod_pos fun j _ => sub_pos.mpr (hx1 j)
  exact lt_of_lt_of_le hpos (hprod_bound S)

/-- **Asymmetric Lopsided Lovász Local Lemma (Lovász 1975 / Erdős–Spencer 1991):**
if `x : I → [0, 1)` satisfies `p_i ≤ x_i ∏_{j ∈ Γ(i)} (1 - x_j)` for all `i`, then
`0 < ∏_i (1 - x_i) ≤ P(⋂_i A_iᶜ)`, and in particular there exists an outcome `ω` with `μ ω > 0`
avoiding every bad event `A_i`. -/
theorem lopsided_asymmetric_lll [DecidableEq Ω] [Fintype I] [DecidableEq I]
    {μ : ProbSpace Ω} {G : DepGraph I} {A : I → Finset Ω} {p x : I → ℝ}
    (hdep : IsLopsidedDep μ G A p)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hcond : ∀ i, p i ≤ x i * ∏ j ∈ G.depNbrs i, (1 - x j)) :
    0 < ∏ i : I, (1 - x i) ∧
    ∏ i : I, (1 - x i) ≤ prob μ (avoidAll A Finset.univ) ∧
    ∃ ω : Ω, 0 < μ ω ∧ ∀ i : I, ω ∉ A i := by
  have h := lopsided_asymmetric_lll_cond hdep hx0 hx1 hcond
  have hpos : 0 < ∏ i : I, (1 - x i) :=
    Finset.prod_pos fun i _ => sub_pos.mpr (hx1 i)
  have hle : ∏ i : I, (1 - x i) ≤ prob μ (avoidAll A Finset.univ) := h.2.1 Finset.univ
  have hprob_pos : 0 < prob μ (avoidAll A Finset.univ) := lt_of_lt_of_le hpos hle
  obtain ⟨ω, hω_mem, hω_pos⟩ := exists_mem_pos_of_prob_pos hprob_pos
  refine ⟨hpos, hle, ⟨ω, hω_pos, fun i => (mem_avoidAll.mp hω_mem) i (Finset.mem_univ i)⟩⟩

/-- **Sharp Symmetric Lopsided Lovász Local Lemma:**
if `d ≥ 1`, every event has at most `d` dependency neighbors, `p_i ≤ p₀`, and
`p₀ ≤ (1 - 1 / (d + 1))^d / (d + 1)`, then `0 < P(⋂_i A_iᶜ)`. -/
theorem symmetric_lll [DecidableEq Ω] [Fintype I] [DecidableEq I]
    {μ : ProbSpace Ω} {G : DepGraph I} {A : I → Finset Ω} {p : I → ℝ}
    {d : ℕ} {p₀ : ℝ} (hd : 1 ≤ d)
    (hdep : IsLopsidedDep μ G A p)
    (hp : ∀ i, p i ≤ p₀)
    (hdeg : ∀ i, (G.depNbrs i).card ≤ d)
    (hbound : p₀ ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d / ((d : ℝ) + 1)) :
    0 < prob μ (avoidAll A Finset.univ) ∧ ∃ ω : Ω, 0 < μ ω ∧ ∀ i : I, ω ∉ A i := by
  let x : I → ℝ := fun _ => 1 / ((d : ℝ) + 1)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hx0 : ∀ i : I, 0 ≤ x i := fun _ => div_nonneg zero_le_one (le_of_lt hd1_pos)
  have hx1 : ∀ i : I, x i < 1 := fun _ => by
    dsimp only [x]
    rw [div_lt_one hd1_pos]
    linarith
  have h1x_nn : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by
    have : 1 / ((d : ℝ) + 1) ≤ 1 := by rw [div_le_one hd1_pos]; linarith
    linarith
  have h1x_le1 : 1 - 1 / ((d : ℝ) + 1) ≤ 1 := by
    have : 0 ≤ 1 / ((d : ℝ) + 1) := div_nonneg zero_le_one (le_of_lt hd1_pos)
    linarith
  have hcond : ∀ i : I, p i ≤ x i * ∏ j ∈ G.depNbrs i, (1 - x j) := by
    intro i
    have hprod : ∏ _j ∈ G.depNbrs i, (1 - 1 / ((d : ℝ) + 1)) =
        (1 - 1 / ((d : ℝ) + 1)) ^ (G.depNbrs i).card := by
      simp [Finset.prod_const]
    have hpow : (1 - 1 / ((d : ℝ) + 1)) ^ d ≤ (1 - 1 / ((d : ℝ) + 1)) ^ (G.depNbrs i).card :=
      pow_le_pow_of_le_one h1x_nn h1x_le1 (hdeg i)
    calc p i ≤ p₀ := hp i
      _ ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d / ((d : ℝ) + 1) := hbound
      _ = (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ^ d := by ring
      _ ≤ (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ^ (G.depNbrs i).card :=
            mul_le_mul_of_nonneg_left hpow (hx0 i)
      _ = x i * ∏ j ∈ G.depNbrs i, (1 - x j) := by dsimp only [x]; rw [hprod]
  have hlll := lopsided_asymmetric_lll hdep hx0 hx1 hcond
  exact ⟨lt_of_lt_of_le hlll.1 hlll.2.1, hlll.2.2⟩

/-- **Classical Exponential Symmetric Lopsided Lovász Local Lemma (all `d : ℕ`):**
if every event has at most `d` dependency neighbors, `p_i ≤ p₀`, and
`e · p₀ · (d + 1) ≤ 1`, then `0 < P(⋂_i A_iᶜ)` and an avoiding outcome exists. -/
theorem symmetric_lll_exp [DecidableEq Ω] [Fintype I] [DecidableEq I]
    {μ : ProbSpace Ω} {G : DepGraph I} {A : I → Finset Ω} {p : I → ℝ}
    {d : ℕ} {p₀ : ℝ}
    (hdep : IsLopsidedDep μ G A p)
    (hp : ∀ i, p i ≤ p₀)
    (hdeg : ∀ i, (G.depNbrs i).card ≤ d)
    (hbound : Real.exp 1 * p₀ * ((d : ℝ) + 1) ≤ 1) :
    0 < prob μ (avoidAll A Finset.univ) ∧ ∃ ω : Ω, 0 < μ ω ∧ ∀ i : I, ω ∉ A i := by
  by_cases hd0 : d = 0
  · subst hd0
    have hexp_gt1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hp0_lt1 : p₀ < 1 := by
      have h1 : Real.exp 1 * p₀ ≤ 1 := by simpa using hbound
      nlinarith [Real.exp_pos (1 : ℝ)]
    let x : I → ℝ := fun _ => max 0 p₀
    have hx0 : ∀ i : I, 0 ≤ x i := fun _ => le_max_left 0 p₀
    have hx1 : ∀ i : I, x i < 1 := fun _ => max_lt zero_lt_one hp0_lt1
    have hcond : ∀ i : I, p i ≤ x i * ∏ j ∈ G.depNbrs i, (1 - x j) := by
      intro i
      have hempty : G.depNbrs i = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hdeg i))
      rw [hempty, Finset.prod_empty, mul_one]
      exact le_trans (hp i) (le_max_right 0 p₀)
    have hlll := lopsided_asymmetric_lll hdep hx0 hx1 hcond
    exact ⟨lt_of_lt_of_le hlll.1 hlll.2.1, hlll.2.2⟩
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    -- Show `(1 + 1 / d)^d ≤ exp 1`, hence `1 / exp 1 ≤ (1 - 1 / (d + 1))^d`.
    have hstep : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
      have := Real.add_one_le_exp (1 / (d : ℝ))
      linarith
    have hpow_le : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := by
      calc (1 + 1 / (d : ℝ)) ^ d
          ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
            pow_le_pow_left₀ (by positivity) hstep d
        _ = Real.exp ((d : ℝ) * (1 / (d : ℝ))) := (Real.exp_nat_mul _ d).symm
        _ = Real.exp 1 := by
            congr 1
            field_simp [ne_of_gt hd_pos]
    have hinv_eq : 1 - 1 / ((d : ℝ) + 1) = (1 + 1 / (d : ℝ))⁻¹ := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]
      ring
    have h1_plus_pos : (0 : ℝ) < (1 + 1 / (d : ℝ)) ^ d := by positivity
    have hinv_le : (Real.exp 1)⁻¹ ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
      rw [hinv_eq, inv_pow]
      exact inv_anti₀ h1_plus_pos hpow_le
    have hsharp : p₀ ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d / ((d : ℝ) + 1) := by
      have hp0_le : p₀ ≤ (Real.exp 1)⁻¹ / ((d : ℝ) + 1) := by
        rw [le_div_iff₀ hd1_pos, inv_eq_one_div, le_div_iff₀ hexp_pos]
        linarith
      exact le_trans hp0_le (div_le_div_of_nonneg_right hinv_le (le_of_lt hd1_pos))
    exact symmetric_lll hd hdep hp hdeg hsharp

end FiniteProbability

/-! ## Section 2: Shearer's Exact Sharp Independence-Polynomial Criterion (1985) -/

section ShearerLLL

variable {Ω I : Type*} [Fintype Ω]

/-- Multivariate alternating independence polynomial of a dependency graph `G` at weights `p`
restricted to `S ⊆ I`:
`I(G, p; S) = ∑_{T ⊆ S, T indep} (-1)^{|T|} ∏_{i ∈ T} p_i`. -/
noncomputable def indepPoly (G : DepGraph I) (p : I → ℝ) (S : Finset I) : ℝ :=
  open Classical in
  ∑ T ∈ S.powerset.filter (fun T => G.IsIndep T), (-1 : ℝ) ^ T.card * ∏ i ∈ T, p i

@[simp]
theorem indepPoly_empty (G : DepGraph I) (p : I → ℝ) :
    indepPoly G p ∅ = 1 := by
  classical
  unfold indepPoly
  have hEq : (∅ : Finset I).powerset.filter (fun T => G.IsIndep T) = {∅} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, G.isIndep_empty⟩
  rw [hEq]
  simp

theorem indepPoly_singleton (G : DepGraph I) (p : I → ℝ) (i : I) :
    indepPoly G p {i} = 1 - p i := by
  classical
  unfold indepPoly
  have hEq : ({i} : Finset I).powerset.filter (fun T => G.IsIndep T) = {∅, {i}} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, G.isIndep_empty⟩
      · exact ⟨Or.inr rfl, G.isIndep_singleton i⟩
  rw [hEq, Finset.sum_pair (Finset.empty_ne_singleton i)]
  simp [sub_eq_add_neg]

theorem indepPoly_zero (G : DepGraph I) (S : Finset I) :
    indepPoly G (fun _ => 0) S = 1 := by
  classical
  unfold indepPoly
  have hmem : (∅ : Finset I) ∈ S.powerset.filter (fun T => G.IsIndep T) := by
    simp [G.isIndep_empty]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T _ hTne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
    rw [Finset.prod_eq_zero hi rfl, mul_zero]
  · intro hnot; exact absurd hmem hnot

/-- **Fundamental Deletion–Contraction Identity for `indepPoly`:**
for every `i ∈ S`,
`I(G, p; S) = I(G, p; S \ {i}) - p_i · I(G, p; (S \ {i}) \ Γ(i))`. -/
theorem indepPoly_erase [Fintype I] [DecidableEq I]
    (G : DepGraph I) (p : I → ℝ) {S : Finset I} {i : I} (hi : i ∈ S) :
    indepPoly G p S =
      indepPoly G p (S.erase i) - p i * indepPoly G p (S.erase i \ G.depNbrs i) := by
  classical
  unfold indepPoly
  let F := S.powerset.filter (fun T => G.IsIndep T)
  have hpart := (Finset.sum_filter_add_sum_filter_not F (fun T => i ∈ T)
    (fun T => (-1 : ℝ) ^ T.card * ∏ j ∈ T, p j)).symm
  have hno : F.filter (fun T => i ∉ T) = (S.erase i).powerset.filter (fun T => G.IsIndep T) := by
    ext T
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hTS, hInd⟩, hiT⟩
      exact ⟨Finset.subset_erase.mpr ⟨hTS, hiT⟩, hInd⟩
    · rintro ⟨hTer, hInd⟩
      obtain ⟨hTS, hiT⟩ := Finset.subset_erase.mp hTer
      exact ⟨⟨hTS, hInd⟩, hiT⟩
  have hyes :
      ∑ T ∈ F.filter (fun T => i ∈ T), (-1 : ℝ) ^ T.card * ∏ j ∈ T, p j =
        -(p i * ∑ U ∈ (S.erase i \ G.depNbrs i).powerset.filter (fun U => G.IsIndep U),
          (-1 : ℝ) ^ U.card * ∏ j ∈ U, p j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun T => T.erase i) (fun U => insert i U) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [F, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      rcases hT with ⟨⟨hTS, hInd⟩, hiT⟩
      refine ⟨?_, G.isIndep_subset (Finset.erase_subset i T) hInd⟩
      intro j hj
      rw [Finset.mem_sdiff, Finset.mem_erase, G.mem_depNbrs]
      have hjT : j ∈ T := Finset.mem_of_mem_erase hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      exact ⟨⟨hji, hTS hjT⟩, hInd i hiT j hjT⟩
    · intro U hU
      simp only [F, Finset.mem_filter, Finset.mem_powerset] at hU ⊢
      rcases hU with ⟨hUsub, hInd⟩
      have hU_sub_er : U ⊆ S.erase i := fun j hj => (Finset.mem_sdiff.mp (hUsub hj)).1
      have hU_no_dep : ∀ j ∈ U, ¬ G.dep i j := fun j hj => by
        have hnot := (Finset.mem_sdiff.mp (hUsub hj)).2
        rwa [G.mem_depNbrs] at hnot
      refine ⟨⟨Finset.insert_subset hi (hU_sub_er.trans (Finset.erase_subset i S)),
        (G.isIndep_insert_iff).mpr ⟨hInd, hU_no_dep⟩⟩, Finset.mem_insert_self i U⟩
    · intro T hT
      simp only [F, Finset.mem_filter] at hT
      exact Finset.insert_erase hT.2
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powerset] at hU
      have hiU : i ∉ U := fun hiU => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hU.1 hiU)).1).1 rfl
      exact Finset.erase_insert hiU
    · intro T hT
      simp only [F, Finset.mem_filter] at hT
      have hiT : i ∈ T := hT.2
      have hcard : T.card = (T.erase i).card + 1 := (Finset.card_erase_add_one hiT).symm
      have hprod : ∏ j ∈ T, p j = p i * ∏ j ∈ T.erase i, p j :=
        (Finset.mul_prod_erase T p hiT).symm
      rw [hcard, pow_succ, hprod]
      ring
  change ∑ T ∈ F, (-1 : ℝ) ^ T.card * ∏ j ∈ T, p j = _
  rw [hpart, hno, hyes]
  ring

/-- Insertion form of deletion–contraction for `i ∉ S`. -/
theorem indepPoly_insert [Fintype I] [DecidableEq I]
    (G : DepGraph I) (p : I → ℝ) {S : Finset I} {i : I} (hi : i ∉ S) :
    indepPoly G p (insert i S) = indepPoly G p S - p i * indepPoly G p (S \ G.depNbrs i) := by
  have h := indepPoly_erase G p (Finset.mem_insert_self i S)
  rwa [Finset.erase_insert hi] at h

/-- Antitonicity of `indepPoly` in the Shearer nonnegativity regime. -/
theorem indepPoly_anti [Fintype I] [DecidableEq I] (G : DepGraph I) {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hnn : ∀ S : Finset I, 0 ≤ indepPoly G p S)
    {T S : Finset I} (hTS : T ⊆ S) :
    indepPoly G p S ≤ indepPoly G p T := by
  suffices h : ∀ k : ℕ, ∀ T S : Finset I, T ⊆ S → (S \ T).card = k →
      indepPoly G p S ≤ indepPoly G p T from h (S \ T).card T S hTS rfl
  intro k
  induction k with
  | zero =>
    intro T S hTS hcard
    have hEq : T = S := Finset.Subset.antisymm hTS
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
    subst hEq; exact le_rfl
  | succ k ih =>
    intro T S hTS hcard
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (S \ T).card)
    have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
    have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
    have hTsub : T ⊆ S.erase i := Finset.subset_erase.mpr ⟨hTS, hiT⟩
    have hsdiff : S.erase i \ T = (S \ T).erase i := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hcard' : (S.erase i \ T).card = k := by
      rw [hsdiff, Finset.card_erase_of_mem hi]; omega
    have hstep : indepPoly G p S ≤ indepPoly G p (S.erase i) := by
      rw [indepPoly_erase G p hiS]
      have hterm : 0 ≤ p i * indepPoly G p (S.erase i \ G.depNbrs i) :=
        mul_nonneg (hp i) (hnn _)
      linarith
    exact le_trans hstep (ih T (S.erase i) hTsub hcard')

/-- **Shearer's Exact Ratio Inequality:**
under `0 ≤ p`, `IsLopsidedDep μ G A p`, and `∀ S, 0 < indepPoly G p S`,
`I(G, p; S) · P(avoidAll A T) ≤ I(G, p; T) · P(avoidAll A S)` for all `T ⊆ S`. -/
theorem shearer_ratio_ineq [DecidableEq Ω] [Fintype I] [DecidableEq I]
    {μ : ProbSpace Ω} {G : DepGraph I} {A : I → Finset Ω} {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hdep : IsLopsidedDep μ G A p)
    (hpos : ∀ S : Finset I, 0 < indepPoly G p S) :
    ∀ {S T : Finset I}, T ⊆ S →
      indepPoly G p S * prob μ (avoidAll A T) ≤ indepPoly G p T * prob μ (avoidAll A S) := by
  suffices h : ∀ n : ℕ, ∀ S T : Finset I, S.card = n → T ⊆ S →
      indepPoly G p S * prob μ (avoidAll A T) ≤ indepPoly G p T * prob μ (avoidAll A S) by
    intro S T hTS
    exact h S.card S T rfl hTS
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S T hScard hTS
    by_cases hEq : T = S
    · subst hEq; exact le_rfl
    · have hne : (S \ T).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        exact hEq (Finset.Subset.antisymm hTS (Finset.sdiff_eq_empty_iff_subset.mp hempty))
      obtain ⟨i, hi⟩ := hne
      have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
      have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
      let M : Finset I := S.erase i
      have hMcard : M.card < n := by
        rw [← hScard]
        exact Finset.card_erase_lt_of_mem hiS
      have hiM : i ∉ M := Finset.notMem_erase i S
      have hS_eq : insert i M = S := Finset.insert_erase hiS
      have hTM : T ⊆ M := Finset.subset_erase.mpr ⟨hTS, hiT⟩
      let M₂ : Finset I := M \ G.depNbrs i
      have hM₂_sub : M₂ ⊆ M := Finset.sdiff_subset
      have hM₂_disj : Disjoint M₂ (insert i (G.depNbrs i)) := by
        rw [Finset.disjoint_left]
        intro j hj
        have hjM : j ∈ M := (Finset.mem_sdiff.mp hj).1
        have hjN : j ∉ G.depNbrs i := (Finset.mem_sdiff.mp hj).2
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun hji => hiM (hji ▸ hjM), hjN⟩
      -- Single-step ratio bound for `(S = insert i M, M)`:
      have hIH_M₂ : indepPoly G p M * prob μ (avoidAll A M₂) ≤
          indepPoly G p M₂ * prob μ (avoidAll A M) :=
        ih M.card hMcard M M₂ rfl hM₂_sub
      have hprob_Ai : prob μ (A i ∩ avoidAll A M) ≤ p i * prob μ (avoidAll A M₂) :=
        le_trans
          (prob_mono μ (Finset.inter_subset_inter_left (avoidAll_subset_of_subset A hM₂_sub)))
          (hdep i M₂ hM₂_disj)
      have hstep_SM : indepPoly G p S * prob μ (avoidAll A M) ≤
          indepPoly G p M * prob μ (avoidAll A S) := by
        rw [← hS_eq, indepPoly_insert G p hiM, prob_avoidAll_insert]
        have h1 : indepPoly G p M * prob μ (A i ∩ avoidAll A M) ≤
            p i * indepPoly G p M₂ * prob μ (avoidAll A M) := by
          calc indepPoly G p M * prob μ (A i ∩ avoidAll A M)
              ≤ indepPoly G p M * (p i * prob μ (avoidAll A M₂)) :=
                mul_le_mul_of_nonneg_left hprob_Ai (le_of_lt (hpos M))
            _ = p i * (indepPoly G p M * prob μ (avoidAll A M₂)) := by ring
            _ ≤ p i * (indepPoly G p M₂ * prob μ (avoidAll A M)) :=
                mul_le_mul_of_nonneg_left hIH_M₂ (hp i)
            _ = p i * indepPoly G p M₂ * prob μ (avoidAll A M) := by ring
        change (indepPoly G p M - p i * indepPoly G p M₂) * prob μ (avoidAll A M) ≤
          indepPoly G p M * (prob μ (avoidAll A M) - prob μ (A i ∩ avoidAll A M))
        linarith
      -- Combine `(S, M)` with `(M, T)` via IH:
      have hIH_MT : indepPoly G p M * prob μ (avoidAll A T) ≤
          indepPoly G p T * prob μ (avoidAll A M) :=
        ih M.card hMcard M T rfl hTM
      have hchain : indepPoly G p M * (indepPoly G p S * prob μ (avoidAll A T)) ≤
          indepPoly G p M * (indepPoly G p T * prob μ (avoidAll A S)) := by
        calc indepPoly G p M * (indepPoly G p S * prob μ (avoidAll A T))
            = indepPoly G p S * (indepPoly G p M * prob μ (avoidAll A T)) := by ring
          _ ≤ indepPoly G p S * (indepPoly G p T * prob μ (avoidAll A M)) :=
              mul_le_mul_of_nonneg_left hIH_MT (le_of_lt (hpos S))
          _ = indepPoly G p T * (indepPoly G p S * prob μ (avoidAll A M)) := by ring
          _ ≤ indepPoly G p T * (indepPoly G p M * prob μ (avoidAll A S)) :=
              mul_le_mul_of_nonneg_left hstep_SM (le_of_lt (hpos T))
          _ = indepPoly G p M * (indepPoly G p T * prob μ (avoidAll A S)) := by ring
      exact le_of_mul_le_mul_left hchain (hpos M)

/-- **Shearer's Exact Sufficiency Theorem (1985):**
if `0 ≤ p`, `IsLopsidedDep μ G A p`, and `∀ S, 0 < indepPoly G p S`, then
`indepPoly G p S ≤ P(avoidAll A S)` for every `S : Finset I`, and in particular
`0 < P(avoidAll A Finset.univ)` and an avoiding outcome `ω` with `μ ω > 0` exists. -/
theorem shearer_lll_sufficiency [DecidableEq Ω] [Fintype I] [DecidableEq I]
    {μ : ProbSpace Ω} {G : DepGraph I} {A : I → Finset Ω} {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hdep : IsLopsidedDep μ G A p)
    (hpos : ∀ S : Finset I, 0 < indepPoly G p S) :
    (∀ S : Finset I, indepPoly G p S ≤ prob μ (avoidAll A S)) ∧
    0 < prob μ (avoidAll A Finset.univ) ∧
    ∃ ω : Ω, 0 < μ ω ∧ ∀ i : I, ω ∉ A i := by
  have hle : ∀ S : Finset I, indepPoly G p S ≤ prob μ (avoidAll A S) := by
    intro S
    have h := shearer_ratio_ineq hp hdep hpos (Finset.empty_subset S)
    simpa [indepPoly_empty, prob_avoidAll_empty] using h
  have hprob_pos : 0 < prob μ (avoidAll A Finset.univ) :=
    lt_of_lt_of_le (hpos Finset.univ) (hle Finset.univ)
  obtain ⟨ω, hω_mem, hω_pos⟩ := exists_mem_pos_of_prob_pos hprob_pos
  exact ⟨hle, hprob_pos, ⟨ω, hω_pos, fun i => (mem_avoidAll.mp hω_mem) i (Finset.mem_univ i)⟩⟩

/-- **Unification Corollary (`Asymmetric LLL ⇒ Shearer`):**
every Asymmetric LLL witness `x : I → [0, 1)` satisfies `∏_{i ∈ S} (1 - x_i) ≤ indepPoly G p S`
(and hence `0 < indepPoly G p S`) for every `S : Finset I`. -/
theorem asymmetric_lll_implies_shearer [Fintype I] [DecidableEq I]
    {G : DepGraph I} {p x : I → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hcond : ∀ i, p i ≤ x i * ∏ j ∈ G.depNbrs i, (1 - x j)) :
    (∀ S : Finset I, ∏ i ∈ S, (1 - x i) ≤ indepPoly G p S) ∧
    (∀ S : Finset I, 0 < indepPoly G p S) := by
  have hmain : ∀ n : ℕ, ∀ S T : Finset I, S.card = n → T ⊆ S →
      (∏ j ∈ S \ T, (1 - x j)) * indepPoly G p T ≤ indepPoly G p S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S T hScard hTS
      by_cases hEq : T = S
      · subst hEq; simp
      · have hne : (S \ T).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          exact hEq (Finset.Subset.antisymm hTS (Finset.sdiff_eq_empty_iff_subset.mp hempty))
        obtain ⟨i, hi⟩ := hne
        have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
        have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
        let M : Finset I := S.erase i
        have hMcard : M.card < n := by
          rw [← hScard]
          exact Finset.card_erase_lt_of_mem hiS
        have hiM : i ∉ M := Finset.notMem_erase i S
        have hS_eq : insert i M = S := Finset.insert_erase hiS
        have hTM : T ⊆ M := Finset.subset_erase.mpr ⟨hTS, hiT⟩
        let M₂ : Finset I := M \ G.depNbrs i
        have hM₂_sub : M₂ ⊆ M := Finset.sdiff_subset
        have hM₂_card : M₂.card < n := lt_of_le_of_lt (Finset.card_le_card hM₂_sub) hMcard
        have hI_M₂_nn : 0 ≤ indepPoly G p M₂ := by
          have h0 := ih M₂.card hM₂_card M₂ ∅ rfl (Finset.empty_subset M₂)
          have hprod_nn : 0 ≤ ∏ j ∈ M₂, (1 - x j) :=
            Finset.prod_nonneg fun j _ => sub_nonneg.mpr (le_of_lt (hx1 j))
          simpa [indepPoly_empty] using le_trans hprod_nn (by simpa [indepPoly_empty] using h0)
        have hM_sdiff_M₂ : M \ M₂ ⊆ G.depNbrs i := by
          intro j hj
          simp only [M₂, Finset.mem_sdiff] at hj
          by_contra hnot
          exact hj.2 ⟨hj.1, hnot⟩
        have hprod_le : ∏ j ∈ G.depNbrs i, (1 - x j) ≤ ∏ j ∈ M \ M₂, (1 - x j) :=
          prod_le_prod_of_subset_unit hM_sdiff_M₂
            (fun j _ => sub_nonneg.mpr (le_of_lt (hx1 j)))
            (fun j _ => by linarith [hx0 j])
        have hIH_M₂ : (∏ j ∈ M \ M₂, (1 - x j)) * indepPoly G p M₂ ≤ indepPoly G p M :=
          ih M.card hMcard M M₂ rfl hM₂_sub
        have hstep_SM : (1 - x i) * indepPoly G p M ≤ indepPoly G p S := by
          rw [← hS_eq, indepPoly_insert G p hiM]
          have hle : p i * indepPoly G p M₂ ≤ x i * indepPoly G p M :=
            calc p i * indepPoly G p M₂
                ≤ (x i * ∏ j ∈ G.depNbrs i, (1 - x j)) * indepPoly G p M₂ :=
                  mul_le_mul_of_nonneg_right (hcond i) hI_M₂_nn
              _ ≤ (x i * ∏ j ∈ M \ M₂, (1 - x j)) * indepPoly G p M₂ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hprod_le (hx0 i)) hI_M₂_nn
              _ = x i * ((∏ j ∈ M \ M₂, (1 - x j)) * indepPoly G p M₂) := by ring
              _ ≤ x i * indepPoly G p M := mul_le_mul_of_nonneg_left hIH_M₂ (hx0 i)
          change (1 - x i) * indepPoly G p M ≤ indepPoly G p M - p i * indepPoly G p M₂
          linarith
        have hIH_MT : (∏ j ∈ M \ T, (1 - x j)) * indepPoly G p T ≤ indepPoly G p M :=
          ih M.card hMcard M T rfl hTM
        have hsdiff_eq : S \ T = insert i (M \ T) := by
          ext j
          simp only [M, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          by_cases hji : j = i
          · subst hji; simp [hiS, hiT]
          · simp [hji]
        have hi_not_MT : i ∉ M \ T := fun h => hiM (Finset.mem_sdiff.mp h).1
        calc (∏ j ∈ S \ T, (1 - x j)) * indepPoly G p T
            = (1 - x i) * ((∏ j ∈ M \ T, (1 - x j)) * indepPoly G p T) := by
              rw [hsdiff_eq, Finset.prod_insert hi_not_MT]; ring
          _ ≤ (1 - x i) * indepPoly G p M :=
              mul_le_mul_of_nonneg_left hIH_MT (sub_nonneg.mpr (le_of_lt (hx1 i)))
          _ ≤ indepPoly G p S := hstep_SM
  have hle : ∀ S : Finset I, ∏ i ∈ S, (1 - x i) ≤ indepPoly G p S := fun S => by
    have h := hmain S.card S ∅ rfl (Finset.empty_subset S)
    simpa [indepPoly_empty] using h
  refine ⟨hle, fun S => ?_⟩
  have hpos : 0 < ∏ i ∈ S, (1 - x i) :=
    Finset.prod_pos fun i _ => sub_pos.mpr (hx1 i)
  exact lt_of_lt_of_le hpos (hle S)

/-! #### Shearer's Exact Necessity / Sharpness Construction -/

private theorem continuous_indepPoly_smul (G : DepGraph I) (p : I → ℝ) (S : Finset I) :
    Continuous (fun t : ℝ => indepPoly G (fun i => t * p i) S) := by
  classical
  unfold indepPoly
  refine continuous_finsetSum _ fun T _ => ?_
  refine continuous_const.mul ?_
  exact continuous_finsetProd _ fun i _ => continuous_id.mul continuous_const

/-- Critical scaling lemma: if `indepPoly G p S₀ ≤ 0` for some `S₀`, then there exist
`t* ∈ (0, 1]` and `S* : Finset I` such that `indepPoly G (t* • p) S ≥ 0` for every `S` and
`indepPoly G (t* • p) S* = 0`. -/
private theorem exists_shearer_critical_scale [Fintype I] (G : DepGraph I) {p : I → ℝ}
    (hfail : ∃ S : Finset I, indepPoly G p S ≤ 0) :
    ∃ (tstar : ℝ) (Sstar : Finset I),
      0 < tstar ∧ tstar ≤ 1 ∧
      (∀ S : Finset I, 0 ≤ indepPoly G (fun i => tstar * p i) S) ∧
      indepPoly G (fun i => tstar * p i) Sstar = 0 := by
  classical
  let g : ℝ → ℝ := fun t =>
    Finset.univ.inf' Finset.univ_nonempty (fun S : Finset I => indepPoly G (fun i => t * p i) S)
  have hg_eq : g = Finset.univ.inf' Finset.univ_nonempty
      (fun S : Finset I => fun t : ℝ => indepPoly G (fun i => t * p i) S) := by
    ext t; simp [g]
  have hg_cont : Continuous g := by
    rw [hg_eq]
    exact Continuous.finset_inf' Finset.univ_nonempty fun S _ => continuous_indepPoly_smul G p S
  have hg_zero : g 0 = 1 := by
    dsimp only [g]
    have hfun : (fun S : Finset I => indepPoly G (fun i => (0 : ℝ) * p i) S) = fun _ => 1 := by
      funext S
      simpa using indepPoly_zero G S
    rw [hfun]
    exact Finset.inf'_const Finset.univ_nonempty (1 : ℝ)
  have hg_one : g 1 ≤ 0 := by
    obtain ⟨S₀, hS₀⟩ := hfail
    calc g 1 ≤ indepPoly G (fun i => (1 : ℝ) * p i) S₀ :=
          Finset.inf'_le (fun S => indepPoly G (fun i => (1 : ℝ) * p i) S) (Finset.mem_univ S₀)
      _ = indepPoly G p S₀ := by simp
      _ ≤ 0 := hS₀
  let K : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | g t ≤ 0}
  have hK_ne : K.Nonempty := ⟨1, ⟨by norm_num, by norm_num⟩, hg_one⟩
  have hK_compact : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le hg_cont continuous_const)
  obtain ⟨tstar, htstar_mem, htstar_min⟩ :=
    hK_compact.exists_isMinOn hK_ne continuousOn_id
  have ht0 : 0 ≤ tstar := htstar_mem.1.1
  have ht1 : tstar ≤ 1 := htstar_mem.1.2
  have hg_le : g tstar ≤ 0 := htstar_mem.2
  have ht_pos : 0 < tstar := by
    rcases lt_or_eq_of_le ht0 with hpos | h0
    · exact hpos
    · exfalso
      rw [← h0, hg_zero] at hg_le
      linarith
  have hg_ge : 0 ≤ g tstar := by
    by_contra hneg
    have hlt : g tstar < 0 := lt_of_not_ge hneg
    have hcontAt := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := tstar)) (-g tstar) (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := hcontAt
    let t : ℝ := max 0 (tstar - δ / 2)
    have ht_lt : t < tstar := max_lt ht_pos (by linarith)
    have ht_ge0 : 0 ≤ t := le_max_left 0 _
    have ht_le1 : t ≤ 1 := le_trans (le_of_lt ht_lt) ht1
    have hdist : dist t tstar < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
      have : tstar - δ / 2 ≤ t := le_max_right 0 _
      linarith
    have hgt_dist : dist (g t) (g tstar) < -g tstar := hδ hdist
    rw [Real.dist_eq] at hgt_dist
    have hgt_neg : g t < 0 := by linarith [(abs_lt.mp hgt_dist).2]
    have ht_mem : t ∈ K := ⟨⟨ht_ge0, ht_le1⟩, le_of_lt hgt_neg⟩
    have hmin_le : tstar ≤ t := htstar_min ht_mem
    linarith
  have hg_eq : g tstar = 0 := le_antisymm hg_le hg_ge
  obtain ⟨Sstar, _, hSstar⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun S : Finset I => indepPoly G (fun i => tstar * p i) S)
  refine ⟨tstar, Sstar, ht_pos, ht1, fun S => ?_, ?_⟩
  · have hle := Finset.inf'_le (fun S' : Finset I => indepPoly G (fun i => tstar * p i) S')
      (Finset.mem_univ S)
    linarith
  · linarith

/-- Explicit Möbius-inverted weight of a subset `U : Finset I` in Shearer's extremal hard-core
distribution on `Sstar` (supported strictly on independent subsets of `Sstar`). -/
private noncomputable def shearerWeight [Fintype I] [DecidableEq I]
    (G : DepGraph I) (q : I → ℝ) (Sstar : Finset I) (U : Finset I) : ℝ :=
  open Classical in
  if U ⊆ Sstar ∧ G.IsIndep U then
    (∏ i ∈ U, q i) * indepPoly G q (Sstar \ (U ∪ U.biUnion G.depNbrs))
  else 0

/-- Alternating powerset sum identity: `∑_{W ⊆ D} (-1)^{|D \ W|} = if D = ∅ then 1 else 0`. -/
private theorem sum_powerset_neg_one_pow_sdiff {α : Type*} [DecidableEq α] (D : Finset α) :
    ∑ W ∈ D.powerset, (-1 : ℝ) ^ (D \ W).card = if D = ∅ then 1 else 0 := by
  by_cases hD : D = ∅
  · subst hD; simp
  · simp only [hD, ↓reduceIte]
    have hinv : ∑ W ∈ D.powerset, (-1 : ℝ) ^ (D \ W).card =
        ∑ W ∈ D.powerset, (-1 : ℝ) ^ W.card := by
      refine Finset.sum_nbij' (fun W => D \ W) (fun W => D \ W) ?_ ?_ ?_ ?_ ?_
      · intro W _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro W _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro W hW; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hW)
      · intro W hW; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hW)
      · intro W _; rfl
    rw [hinv]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hD
    let D' := D.erase a
    have hD_eq : insert a D' = D := Finset.insert_erase ha
    have haD' : a ∉ D' := Finset.notMem_erase a D
    rw [← hD_eq, Finset.powerset_insert]
    have hdisj : Disjoint D'.powerset (D'.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro W hW hW'
      obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hW'
      exact haD' (Finset.mem_powerset.mp hW (Finset.mem_insert_self a V))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · have hterm : ∀ V ∈ D'.powerset, (-1 : ℝ) ^ (insert a V).card = -((-1 : ℝ) ^ V.card) := by
        intro V hV
        have haV : a ∉ V := fun h => haD' (Finset.mem_powerset.mp hV h)
        rw [Finset.card_insert_of_notMem haV, pow_succ]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, add_neg_cancel]
    · intro V₁ hV₁ V₂ hV₂ heq
      have ha₁ : a ∉ V₁ := fun h => haD' (Finset.mem_powerset.mp hV₁ h)
      have ha₂ : a ∉ V₂ := fun h => haD' (Finset.mem_powerset.mp hV₂ h)
      have h1 := congrArg (fun X => X.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h1

/-- Möbius expansion of `shearerWeight` as an alternating sum over independent supersets `V ⊇ U`
inside `Sstar`. -/
private theorem shearerWeight_eq_mobius [Fintype I] [DecidableEq I]
    (G : DepGraph I) (q : I → ℝ) (Sstar U : Finset I)
    (hUS : U ⊆ Sstar) (hUind : G.IsIndep U) :
    open Classical in
    shearerWeight G q Sstar U =
      ∑ V ∈ Sstar.powerset.filter (fun V => U ⊆ V ∧ G.IsIndep V),
        (-1 : ℝ) ^ (V \ U).card * ∏ i ∈ V, q i := by
  classical
  simp only [shearerWeight, hUS, hUind, and_self, ↓reduceIte, indepPoly, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun V => V \ U) (fun W => U ∪ W) ?_ ?_ ?_ ?_ ?_
  · intro V hV
    simp only [Finset.mem_filter, Finset.mem_powerset] at hV ⊢
    rcases hV with ⟨hVS, hUV, hVind⟩
    refine ⟨?_, G.isIndep_subset Finset.sdiff_subset hVind⟩
    intro j hj
    rw [Finset.mem_sdiff] at hj ⊢
    refine ⟨hVS hj.1, ?_⟩
    rw [Finset.mem_union, Finset.mem_biUnion]
    rintro (hjU | ⟨u, huU, hju⟩)
    · exact hj.2 hjU
    · rw [G.mem_depNbrs] at hju
      exact hVind u (hUV huU) j hj.1 hju
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_powerset] at hW ⊢
    rcases hW with ⟨hWsub, hWind⟩
    have hWS : W ⊆ Sstar := fun j hj => (Finset.mem_sdiff.mp (hWsub hj)).1
    have hnoDep : ∀ u ∈ U, ∀ w ∈ W, ¬ G.dep u w := fun u hu w hw hdep => by
      have hnot := (Finset.mem_sdiff.mp (hWsub hw)).2
      exact hnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, (G.mem_depNbrs).mpr hdep⟩))
    refine ⟨Finset.union_subset hUS hWS, Finset.subset_union_left, ?_⟩
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hxU | hxW <;>
    rcases Finset.mem_union.mp hy with hyU | hyW
    · exact hUind x hxU y hyU
    · exact hnoDep x hxU y hyW
    · exact fun hdep => hnoDep y hyU x hxW (G.symm hdep)
    · exact hWind x hxW y hyW
  · intro V hV
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hV).2.1
  · intro W hW
    have hWsub : W ⊆ Sstar \ (U ∪ U.biUnion G.depNbrs) :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
    have hdisj : Disjoint U W := by
      rw [Finset.disjoint_right]
      intro w hw hu
      exact (Finset.mem_sdiff.mp (hWsub hw)).2 (Finset.mem_union_left _ hu)
    exact Finset.union_sdiff_cancel_left hdisj
  · intro V hV
    have hUV : U ⊆ V := (Finset.mem_filter.mp hV).2.1
    have hprod : ∏ i ∈ V, q i = (∏ i ∈ U, q i) * ∏ i ∈ V \ U, q i := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hUV]
    rw [hprod]
    ring

/-- **Master Möbius-Inversion Cylinder Formula for Shearer's Extremal Distribution:**
for any disjoint `T, R : Finset I`, the total weight of independent sets `U ⊆ Sstar` containing
`T` and disjoint from `R` equals `(∏_{i ∈ T} q_i) · I(G, q; (S* ∩ R) \ (T ∪ Γ(T)))` when `T ⊆ S*`
is independent, and `0` otherwise. -/
private theorem sum_shearerWeight_cylinder [Fintype I] [DecidableEq I]
    (G : DepGraph I) (q : I → ℝ) (Sstar T R : Finset I)
    (hTR : Disjoint T R) :
    open Classical in
    ∑ U ∈ Sstar.powerset.filter (fun U => G.IsIndep U ∧ T ⊆ U ∧ Disjoint U R),
        shearerWeight G q Sstar U =
      if T ⊆ Sstar ∧ G.IsIndep T then
        (∏ i ∈ T, q i) * indepPoly G q ((Sstar ∩ R) \ (T ∪ T.biUnion G.depNbrs))
      else 0 := by
  classical
  let Uset := Sstar.powerset.filter (fun U => G.IsIndep U ∧ T ⊆ U ∧ Disjoint U R)
  change ∑ U ∈ Uset, shearerWeight G q Sstar U = _
  by_cases hT : T ⊆ Sstar ∧ G.IsIndep T
  · simp only [hT, and_self, ↓reduceIte]
    -- Expand each `shearerWeight` via `shearerWeight_eq_mobius` and swap sums with `V`.
    have hexp : ∑ U ∈ Uset, shearerWeight G q Sstar U =
        ∑ U ∈ Uset, ∑ V ∈ Sstar.powerset.filter (fun V => T ⊆ V ∧ G.IsIndep V),
          if U ⊆ V then (-1 : ℝ) ^ (V \ U).card * ∏ i ∈ V, q i else 0 := by
      refine Finset.sum_congr rfl fun U hU => ?_
      simp only [Uset, Finset.mem_filter, Finset.mem_powerset] at hU
      rw [shearerWeight_eq_mobius G q Sstar U hU.1 hU.2.1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext V
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hVS, hUV, hVind⟩
        exact ⟨⟨hVS, hU.2.2.1.trans hUV, hVind⟩, hUV⟩
      · rintro ⟨⟨hVS, _, hVind⟩, hUV⟩
        exact ⟨hVS, hUV, hVind⟩
    rw [hexp, Finset.sum_comm]
    -- Evaluate the inner sum over `U ∈ Uset` with `U ⊆ V` for each fixed independent `V ⊆ Sstar` with `T ⊆ V`.
    have hinner : ∀ V ∈ Sstar.powerset.filter (fun V => T ⊆ V ∧ G.IsIndep V),
        (∑ U ∈ Uset, if U ⊆ V then (-1 : ℝ) ^ (V \ U).card * ∏ i ∈ V, q i else 0) =
          if V \ T ⊆ R then (-1 : ℝ) ^ (V \ T).card * ∏ i ∈ V, q i else 0 := by
      intro V hV
      simp only [Finset.mem_filter, Finset.mem_powerset] at hV
      rcases hV with ⟨hVS, hTV, hVind⟩
      let D : Finset I := (V \ R) \ T
      have hTVR : T ⊆ V \ R := fun x hx =>
        Finset.mem_sdiff.mpr ⟨hTV hx, Finset.disjoint_left.mp hTR hx⟩
      have hfilt_eq : Uset.filter (fun U => U ⊆ V) =
          D.powerset.image (fun W => T ∪ W) := by
        ext U
        simp only [Uset, D, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        constructor
        · rintro ⟨⟨_, _, hTU, hUR⟩, hUV⟩
          refine ⟨U \ T, ?_, Finset.union_sdiff_of_subset hTU⟩
          intro x hx
          rw [Finset.mem_sdiff] at hx
          rw [Finset.mem_sdiff, Finset.mem_sdiff]
          exact ⟨⟨hUV hx.1, Finset.disjoint_left.mp hUR hx.1⟩, hx.2⟩
        · rintro ⟨W, hWD, rfl⟩
          have hW_VR : W ⊆ V \ R := fun x hx => (Finset.mem_sdiff.mp (hWD hx)).1
          have hTW_VR : T ∪ W ⊆ V \ R := Finset.union_subset hTVR hW_VR
          have hTW_V : T ∪ W ⊆ V := hTW_VR.trans Finset.sdiff_subset
          refine ⟨⟨hTW_V.trans hVS, G.isIndep_subset hTW_V hVind, Finset.subset_union_left, ?_⟩,
            hTW_V⟩
          rw [Finset.disjoint_left]
          intro x hx
          exact (Finset.mem_sdiff.mp (hTW_VR hx)).2
      rw [← Finset.sum_filter, hfilt_eq, Finset.sum_image]
      · have hcard_split : ∀ W ∈ D.powerset,
            (V \ (T ∪ W)).card = (V ∩ R).card + (D \ W).card := by
          intro W hW
          have hW_D : W ⊆ D := Finset.mem_powerset.mp hW
          have heq : V \ (T ∪ W) = (V ∩ R) ∪ (D \ W) := by
            ext x
            simp only [D, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
            by_cases hxV : x ∈ V <;> by_cases hxR : x ∈ R <;>
            by_cases hxT : x ∈ T <;> by_cases hxW : x ∈ W
            all_goals simp [hxV, hxR, hxT, hxW]
            · exact absurd hxR (Finset.disjoint_left.mp hTR hxT)
            · exact absurd hxR (Finset.disjoint_left.mp hTR hxT)
            · have h1 := hW_D hxW
              simp only [D, Finset.mem_sdiff] at h1
              exact h1.1.2 hxR
          have hdisj : Disjoint (V ∩ R) (D \ W) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have hxR : x ∈ R := (Finset.mem_inter.mp hx1).2
            have hxD : x ∈ D := (Finset.mem_sdiff.mp hx2).1
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxD).1).2 hxR
          rw [heq, Finset.card_union_of_disjoint hdisj]
        have hsum_eq : ∑ W ∈ D.powerset, (-1 : ℝ) ^ (V \ (T ∪ W)).card * ∏ i ∈ V, q i =
            ((-1 : ℝ) ^ (V ∩ R).card * ∏ i ∈ V, q i) *
              ∑ W ∈ D.powerset, (-1 : ℝ) ^ (D \ W).card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun W hW => ?_
          rw [hcard_split W hW, pow_add]
          ring
        rw [hsum_eq, sum_powerset_neg_one_pow_sdiff]
        have hD_empty_iff : D = ∅ ↔ V \ T ⊆ R := by
          simp only [D, Finset.sdiff_eq_empty_iff_subset]
          constructor
          · intro h x hx
            rw [Finset.mem_sdiff] at hx
            by_contra hxR
            exact hx.2 (h (Finset.mem_sdiff.mpr ⟨hx.1, hxR⟩))
          · intro h x hx
            rw [Finset.mem_sdiff] at hx
            by_contra hxT
            exact hx.2 (h (Finset.mem_sdiff.mpr ⟨hx.1, hxT⟩))
        by_cases hVTR : V \ T ⊆ R
        · have hD0 : D = ∅ := hD_empty_iff.mpr hVTR
          simp only [hD0, hVTR, ↓reduceIte, mul_one]
          have hVR_eq : V ∩ R = V \ T := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro ⟨hxV, hxR⟩
              exact ⟨hxV, fun hxT => Finset.disjoint_left.mp hTR hxT hxR⟩
            · rintro ⟨hxV, hxT⟩
              exact ⟨hxV, hVTR (Finset.mem_sdiff.mpr ⟨hxV, hxT⟩)⟩
          rw [hVR_eq]
        · have hDne : D ≠ ∅ := mt hD_empty_iff.mp hVTR
          simp only [hDne, hVTR, ↓reduceIte, mul_zero]
      · intro W₁ hW₁ W₂ hW₂ heq
        have hdisj₁ : Disjoint T W₁ := by
          rw [Finset.disjoint_right]
          intro x hx
          exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hW₁ hx)).2
        have hdisj₂ : Disjoint T W₂ := by
          rw [Finset.disjoint_right]
          intro x hx
          exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hW₂ hx)).2
        have h1 := congrArg (fun X => X \ T) heq
        simpa [Finset.union_sdiff_cancel_left hdisj₁, Finset.union_sdiff_cancel_left hdisj₂] using h1
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    -- Now reindex the surviving `V` (with `V \ T ⊆ R`) via `W = V \ T`.
    unfold indepPoly
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun V => V \ T) (fun W => T ∪ W) ?_ ?_ ?_ ?_ ?_
    · intro V hV
      simp only [Finset.mem_filter, Finset.mem_powerset] at hV ⊢
      rcases hV with ⟨⟨hVS, hTV, hVind⟩, hVTR⟩
      refine ⟨?_, G.isIndep_subset Finset.sdiff_subset hVind⟩
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_inter]
      have hxV : x ∈ V := (Finset.mem_sdiff.mp hx).1
      have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
      refine ⟨⟨hVS hxV, hVTR hx⟩, ?_⟩
      rw [Finset.mem_union, Finset.mem_biUnion]
      rintro (hxT' | ⟨t, htT, hxt⟩)
      · exact hxT hxT'
      · rw [G.mem_depNbrs] at hxt
        exact hVind t (hTV htT) x hxV hxt
    · intro W hW
      simp only [Finset.mem_filter, Finset.mem_powerset] at hW ⊢
      rcases hW with ⟨hWsub, hWind⟩
      have hWS : W ⊆ Sstar := fun x hx => (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hWsub hx)).1).1
      have hWR : W ⊆ R := fun x hx => (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hWsub hx)).1).2
      have hnoDep : ∀ t ∈ T, ∀ w ∈ W, ¬ G.dep t w := fun t ht w hw hdep => by
        have hnot := (Finset.mem_sdiff.mp (hWsub hw)).2
        exact hnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, ht, (G.mem_depNbrs).mpr hdep⟩))
      have hdisj : Disjoint T W := Finset.disjoint_of_subset_right hWR hTR
      refine ⟨⟨Finset.union_subset hT.1 hWS, Finset.subset_union_left, ?_⟩, ?_⟩
      · intro x hx y hy
        rcases Finset.mem_union.mp hx with hxT | hxW <;>
        rcases Finset.mem_union.mp hy with hyT | hyW
        · exact hT.2 x hxT y hyT
        · exact hnoDep x hxT y hyW
        · exact fun hdep => hnoDep y hyT x hxW (G.symm hdep)
        · exact hWind x hxW y hyW
      · rw [Finset.union_sdiff_cancel_left hdisj]
        exact hWR
    · intro V hV
      exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp (Finset.mem_filter.mp hV).1).2.1
    · intro W hW
      have hWsub : W ⊆ (Sstar ∩ R) \ (T ∪ T.biUnion G.depNbrs) :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
      have hWR : W ⊆ R := fun x hx => (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hWsub hx)).1).2
      exact Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right hWR hTR)
    · intro V hV
      have hTV : T ⊆ V := (Finset.mem_filter.mp (Finset.mem_filter.mp hV).1).2.1
      have hprod : ∏ i ∈ V, q i = (∏ i ∈ T, q i) * ∏ i ∈ V \ T, q i := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTV]
      rw [hprod]
      ring
  · simp only [hT, ite_false]
    refine Finset.sum_eq_zero fun U hU => ?_
    simp only [Uset, Finset.mem_filter, Finset.mem_powerset] at hU
    exfalso
    exact hT ⟨hU.2.2.1.trans hU.1, G.isIndep_subset hU.2.2.1 hU.2.1⟩

/-- **Shearer's Exact Necessity / Sharpness Theorem (1985):**
if `0 ≤ p` and `indepPoly G p S ≤ 0` for some `S : Finset I`, then on the finite space `Finset I`
(supported on independent sets of `G`) there exist a probability measure `μ` and events
`A_i = {U | G.IsIndep U ∧ i ∈ U}` satisfying:
1. `prob μ (A i) ≤ p i` for every `i`,
2. full Alon–Spencer mutual independence `IsMutuallyIndepOfDep μ G A`,
3. lopsided dependency `IsLopsidedDep μ G A p`,
4. exact edgewise disjointness `G.dep i j → Disjoint (A i) (A j)`, and
5. `prob μ (avoidAll A Finset.univ) = 0`. -/
theorem shearer_lll_necessity [Fintype I] [DecidableEq I]
    {G : DepGraph I} {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hfail : ∃ S : Finset I, indepPoly G p S ≤ 0) :
    ∃ (μ : ProbSpace (Finset I)) (A : I → Finset (Finset I)),
      (∀ i : I, prob μ (A i) ≤ p i) ∧
      IsMutuallyIndepOfDep μ G A ∧
      IsLopsidedDep μ G A p ∧
      (∀ i j : I, G.dep i j → Disjoint (A i) (A j)) ∧
      prob μ (avoidAll A Finset.univ) = 0 := by
  classical
  obtain ⟨tstar, Sstar, ht_pos, ht_le1, hI_nn, hI_zero⟩ := exists_shearer_critical_scale G hfail
  let q : I → ℝ := fun i => tstar * p i
  have hq_nn : ∀ i, 0 ≤ q i := fun i => mul_nonneg (le_of_lt ht_pos) (hp i)
  have hq_le : ∀ i, q i ≤ p i := fun i => by
    dsimp only [q]
    nlinarith [hp i]
  have hweight_nn : ∀ U : Finset I, 0 ≤ shearerWeight G q Sstar U := by
    intro U
    simp only [shearerWeight]
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun i _ => hq_nn i) (hI_nn _)
    · exact le_rfl
  have hsum_restrict : ∀ E : Finset (Finset I),
      ∑ U ∈ E, shearerWeight G q Sstar U =
        ∑ U ∈ Sstar.powerset.filter (fun U => G.IsIndep U ∧ U ∈ E),
          shearerWeight G q Sstar U := by
    intro E
    symm
    rw [Finset.sum_subset]
    · intro U hU
      exact (Finset.mem_filter.mp hU).2.2
    · intro U hUE hnot
      simp only [Finset.mem_filter, Finset.mem_powerset, hUE, and_true, not_and] at hnot
      simp only [shearerWeight]
      split_ifs with hcond
      · exact absurd hcond.2 (hnot hcond.1)
      · rfl
  have hweight_sum : ∑ U : Finset I, shearerWeight G q Sstar U = 1 := by
    rw [hsum_restrict Finset.univ]
    have hcyl := sum_shearerWeight_cylinder G q Sstar ∅ ∅ (Finset.disjoint_empty_left _)
    have hfilt : Sstar.powerset.filter (fun U => G.IsIndep U ∧ U ∈ (Finset.univ : Finset (Finset I))) =
        Sstar.powerset.filter (fun U => G.IsIndep U ∧ (∅ : Finset I) ⊆ U ∧ Disjoint U ∅) := by
      ext U; simp
    rw [hfilt]
    simpa [G.isIndep_empty, indepPoly_empty] using hcyl
  let μ : ProbSpace (Finset I) :=
    { toFun := shearerWeight G q Sstar
      nonneg := hweight_nn
      sum_eq_one := hweight_sum }
  let A : I → Finset (Finset I) := fun i => Finset.univ.filter (fun U => G.IsIndep U ∧ i ∈ U)
  have hprob_eventChoice : ∀ (S : Finset I) (σ : I → Bool),
      let T := S.filter (fun j => σ j = true)
      let R := S \ T
      prob μ (eventChoice A S σ) =
        if T ⊆ Sstar ∧ G.IsIndep T then
          (∏ j ∈ T, q j) * indepPoly G q ((Sstar ∩ R) \ (T ∪ T.biUnion G.depNbrs))
        else 0 := by
    intro S σ
    dsimp only
    let T := S.filter (fun j => σ j = true)
    let R := S \ T
    have hTR : Disjoint T R := Finset.disjoint_sdiff
    change ∑ U ∈ eventChoice A S σ, shearerWeight G q Sstar U = _
    rw [hsum_restrict]
    have hfilt : Sstar.powerset.filter (fun U => G.IsIndep U ∧ U ∈ eventChoice A S σ) =
        Sstar.powerset.filter (fun U => G.IsIndep U ∧ T ⊆ U ∧ Disjoint U R) := by
      ext U
      simp only [eventChoice, A, T, R, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ,
        true_and, Finset.subset_iff, Finset.disjoint_left, Finset.mem_sdiff]
      constructor
      · rintro ⟨hUS, hUind, h⟩
        refine ⟨hUS, hUind, fun j hj => ((h j hj.1).mpr hj.2).2, fun j hjU ⟨hjS, hjnot⟩ => ?_⟩
        exact hjnot ⟨hjS, (h j hjS).mp ⟨hUind, hjU⟩⟩
      · rintro ⟨hUS, hUind, hTU, hUR⟩
        refine ⟨hUS, hUind, fun j hjS => ⟨fun ⟨_, hjU⟩ => ?_, fun htrue => ⟨hUind, hTU ⟨hjS, htrue⟩⟩⟩⟩
        by_contra hfalse
        exact hUR hjU ⟨hjS, fun h => hfalse h.2⟩
    rw [hfilt]
    exact sum_shearerWeight_cylinder G q Sstar T R hTR
  have hprob_Ai : ∀ i : I, prob μ (A i) = if i ∈ Sstar then q i else 0 := by
    intro i
    change ∑ U ∈ A i, shearerWeight G q Sstar U = _
    rw [hsum_restrict]
    have hfilt : Sstar.powerset.filter (fun U => G.IsIndep U ∧ U ∈ A i) =
        Sstar.powerset.filter (fun U => G.IsIndep U ∧ ({i} : Finset I) ⊆ U ∧ Disjoint U ∅) := by
      ext U
      simp only [A, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and,
        Finset.singleton_subset_iff, Finset.disjoint_empty_right, and_true]
      tauto
    rw [hfilt]
    have hcyl := sum_shearerWeight_cylinder G q Sstar {i} ∅ (Finset.disjoint_empty_right _)
    simpa [G.isIndep_singleton i, indepPoly_empty] using hcyl
  have hp_le : ∀ i : I, prob μ (A i) ≤ p i := by
    intro i
    rw [hprob_Ai i]
    split_ifs
    · exact hq_le i
    · exact hp i
  have hind : IsMutuallyIndepOfDep μ G A := by
    intro i S σ hdisj
    have hiS : i ∉ S := fun hi =>
      Finset.disjoint_left.mp hdisj hi (Finset.mem_insert_self i _)
    let T := S.filter (fun j => σ j = true)
    let R := S \ T
    have hTR : Disjoint T R := Finset.disjoint_sdiff
    have hiT : i ∉ T := fun hi => hiS (Finset.mem_filter.mp hi).1
    have hiR : i ∉ R := fun hi => hiS (Finset.mem_sdiff.mp hi).1
    have hiTR : Disjoint (insert i T) R := Finset.disjoint_insert_left.mpr ⟨hiR, hTR⟩
    change ∑ U ∈ A i ∩ eventChoice A S σ, shearerWeight G q Sstar U =
      prob μ (A i) * prob μ (eventChoice A S σ)
    rw [hsum_restrict]
    have hfilt : Sstar.powerset.filter (fun U => G.IsIndep U ∧ U ∈ A i ∩ eventChoice A S σ) =
        Sstar.powerset.filter (fun U => G.IsIndep U ∧ insert i T ⊆ U ∧ Disjoint U R) := by
      ext U
      simp only [A, eventChoice, T, R, Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_univ, true_and, Finset.insert_subset_iff, Finset.disjoint_left, Finset.mem_sdiff]
      constructor
      · rintro ⟨hUS, hUind, ⟨_, hiU⟩, h⟩
        refine ⟨hUS, hUind, ⟨hiU, fun j hj => ?_⟩, fun j hjU ⟨hjS, hjnot⟩ => ?_⟩
        · exact ((h j (Finset.mem_filter.mp hj).1).mpr (Finset.mem_filter.mp hj).2).2
        · exact hjnot ⟨hjS, (h j hjS).mp ⟨hUind, hjU⟩⟩
      · rintro ⟨hUS, hUind, ⟨hiU, hTU⟩, hUR⟩
        refine ⟨hUS, hUind, ⟨hUind, hiU⟩, fun j hjS =>
          ⟨fun ⟨_, hjU⟩ => ?_, fun htrue => ⟨hUind, hTU (Finset.mem_filter.mpr ⟨hjS, htrue⟩)⟩⟩⟩
        by_contra hfalse
        exact hUR hjU ⟨hjS, fun h => hfalse h.2⟩
    rw [hfilt, sum_shearerWeight_cylinder G q Sstar (insert i T) R hiTR, hprob_Ai i,
      hprob_eventChoice S σ]
    change (if insert i T ⊆ Sstar ∧ G.IsIndep (insert i T) then
        (∏ j ∈ insert i T, q j) *
          indepPoly G q ((Sstar ∩ R) \ (insert i T ∪ (insert i T).biUnion G.depNbrs))
      else 0) =
      (if i ∈ Sstar then q i else 0) *
      (if T ⊆ Sstar ∧ G.IsIndep T then
        (∏ j ∈ T, q j) * indepPoly G q ((Sstar ∩ R) \ (T ∪ T.biUnion G.depNbrs))
      else 0)
    have hnoDep_T : ∀ j ∈ T, ¬ G.dep i j := fun j hj hdep =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hj).1
        (Finset.mem_insert_of_mem ((G.mem_depNbrs).mpr hdep))
    have hnoDep_R : ∀ j ∈ R, ¬ G.dep i j := fun j hj hdep =>
      Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hj).1
        (Finset.mem_insert_of_mem ((G.mem_depNbrs).mpr hdep))
    have hiff : (insert i T ⊆ Sstar ∧ G.IsIndep (insert i T)) ↔
        (i ∈ Sstar ∧ (T ⊆ Sstar ∧ G.IsIndep T)) := by
      rw [Finset.insert_subset_iff, G.isIndep_insert_iff]
      constructor
      · rintro ⟨⟨hiSt, hTSt⟩, hTind, _⟩
        exact ⟨hiSt, hTSt, hTind⟩
      · rintro ⟨hiSt, hTSt, hTind⟩
        exact ⟨⟨hiSt, hTSt⟩, hTind, hnoDep_T⟩
    by_cases hiSt : i ∈ Sstar
    · by_cases hTcond : T ⊆ Sstar ∧ G.IsIndep T
      · have hL : insert i T ⊆ Sstar ∧ G.IsIndep (insert i T) := hiff.mpr ⟨hiSt, hTcond⟩
        simp only [hL, hiSt, hTcond, and_self, ↓reduceIte, Finset.prod_insert hiT]
        have hrem : (Sstar ∩ R) \ (insert i T ∪ (insert i T).biUnion G.depNbrs) =
            (Sstar ∩ R) \ (T ∪ T.biUnion G.depNbrs) := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
            Finset.mem_biUnion, G.mem_depNbrs]
          constructor
          · rintro ⟨⟨hjS, hjR⟩, hnot⟩
            refine ⟨⟨hjS, hjR⟩, ?_⟩
            rintro (hjT | ⟨t, htT, hdep⟩)
            · exact hnot (Or.inl (Or.inr hjT))
            · exact hnot (Or.inr ⟨t, Or.inr htT, hdep⟩)
          · rintro ⟨⟨hjS, hjR⟩, hnot⟩
            refine ⟨⟨hjS, hjR⟩, ?_⟩
            rintro ((rfl | hjT) | ⟨t, rfl | htT, hdep⟩)
            · exact hiR hjR
            · exact hnot (Or.inl hjT)
            · exact hnoDep_R j hjR hdep
            · exact hnot (Or.inr ⟨t, htT, hdep⟩)
        rw [hrem]
        ring
      · have hL : ¬ (insert i T ⊆ Sstar ∧ G.IsIndep (insert i T)) := fun h =>
          hTcond (hiff.mp h).2
        simp only [hL, hiSt, hTcond, ↓reduceIte, mul_zero]
    · have hL : ¬ (insert i T ⊆ Sstar ∧ G.IsIndep (insert i T)) := fun h =>
        hiSt (hiff.mp h).1
      simp only [hL, hiSt, ↓reduceIte, zero_mul]
  have hlop : IsLopsidedDep μ G A p := isLopsidedDep_of_mutuallyIndep hind hp_le
  have hdisj_edges : ∀ i j : I, G.dep i j → Disjoint (A i) (A j) := by
    intro i j hdep
    rw [Finset.disjoint_left]
    intro U hUi hUj
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hUi hUj
    exact hUi.1 i hUi.2 j hUj.2 hdep
  have havoid_zero : prob μ (avoidAll A Finset.univ) = 0 := by
    rw [← eventChoice_false_eq_avoidAll, hprob_eventChoice Finset.univ (fun _ => false)]
    have hT0 : (Finset.univ : Finset I).filter (fun _ => false = true) = ∅ := by simp
    simp only [hT0, Finset.sdiff_empty, Finset.inter_univ, Finset.biUnion_empty,
      Finset.union_empty, Finset.empty_subset, G.isIndep_empty, and_self, ↓reduceIte,
      Finset.prod_empty, one_mul]
    exact hI_zero
  exact ⟨μ, A, hp_le, hind, hlop, hdisj_edges, havoid_zero⟩

/-- **Shearer's Exact Iff Criterion (1985):**
for nonnegative event bounds `p : I → ℝ` on a dependency graph `G`, `indepPoly G p S > 0` for
every `S : Finset I` if and only if every finite lopsided probability space `(Ω, μ, A)` obeying
`IsLopsidedDep μ G A p` satisfies `prob μ (avoidAll A Finset.univ) > 0`. -/
theorem shearer_lll_iff {I : Type u} [Fintype I] [DecidableEq I]
    (G : DepGraph I) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∀ S : Finset I, 0 < indepPoly G p S) ↔
      ∀ (Ω : Type u) [Fintype Ω] [DecidableEq Ω] (μ : ProbSpace Ω) (A : I → Finset Ω),
        IsLopsidedDep μ G A p → 0 < prob μ (avoidAll A Finset.univ) := by
  constructor
  · intro hpos Ω _ _ μ A hdep
    exact (shearer_lll_sufficiency hp hdep hpos).2.1
  · intro hall S
    by_contra hle
    have hfail : ∃ S' : Finset I, indepPoly G p S' ≤ 0 := ⟨S, le_of_not_gt hle⟩
    obtain ⟨μ, A, _, _, hlop, _, hzero⟩ := shearer_lll_necessity hp hfail
    have hpos := hall (Finset I) μ A hlop
    linarith

end ShearerLLL

/-! ## Section 3: Finite Shannon Entropy, Submodularity, Mutual Information, & Shearer's Lemma -/

section FiniteShannonEntropy

/-- Finite Shannon entropy `H(μ) = ∑ a, - μ(a) log(μ(a))` (in nats). -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ a : α, Real.negMulLog (μ a)

/-- Pushforward (marginal) mass function along a map `f : Ω → α`. -/
noncomputable def pushforward {Ω α : Type*} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → α) : α → ℝ :=
  open Classical in
  fun a => ∑ ω ∈ Finset.univ.filter (fun ω => f ω = a), μ ω

/-- Pushforward of a `ProbSpace Ω` as a `ProbSpace α`. -/
noncomputable def pushforwardProb {Ω α : Type*} [Fintype Ω] [Fintype α]
    (μ : ProbSpace Ω) (f : Ω → α) : ProbSpace α where
  toFun := pushforward μ f
  nonneg a := by
    classical
    unfold pushforward
    exact Finset.sum_nonneg fun ω _ => μ.nonneg ω
  sum_eq_one := by
    classical
    unfold pushforward
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) μ.toFun).trans μ.sum_eq_one

@[simp]
theorem pushforwardProb_apply {Ω α : Type*} [Fintype Ω] [Fintype α]
    (μ : ProbSpace Ω) (f : Ω → α) (a : α) :
    pushforwardProb μ f a = pushforward μ f a :=
  rfl

/-- Shannon entropy of a finite random variable `X : Ω → α` under distribution `μ`. -/
noncomputable def rvEntropy {Ω α : Type*} [Fintype Ω] [Fintype α]
    (μ : Ω → ℝ) (X : Ω → α) : ℝ :=
  shannonEntropy (pushforward μ X)

/-- Joint pair random variable `(X, Y) : Ω → α × β`. -/
def pairRV {Ω α β : Type*} (X : Ω → α) (Y : Ω → β) : Ω → α × β :=
  fun ω => (X ω, Y ω)

/-- Conditional Shannon entropy `H(X | Y) = H(X, Y) - H(Y)`. -/
noncomputable def condEntropy {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  rvEntropy μ (pairRV X Y) - rvEntropy μ Y

/-- Mutual information `I(X; Y) = H(X) + H(Y) - H(X, Y)`. -/
noncomputable def mutualInfo {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  rvEntropy μ X + rvEntropy μ Y - rvEntropy μ (pairRV X Y)

/-! ### Basic Pushforward & Entropy Properties -/

theorem pushforward_nonneg {Ω α : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hnn : ∀ ω, 0 ≤ μ ω) (f : Ω → α) (a : α) :
    0 ≤ pushforward μ f a := by
  classical
  unfold pushforward
  exact Finset.sum_nonneg fun ω _ => hnn ω

theorem sum_pushforward {Ω α : Type*} [Fintype Ω] [Fintype α]
    (μ : Ω → ℝ) (f : Ω → α) :
    ∑ a : α, pushforward μ f a = ∑ ω : Ω, μ ω := by
  classical
  unfold pushforward
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) μ

theorem pushforward_id {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) :
    pushforward μ id = μ := by
  classical
  funext ω
  unfold pushforward
  rw [Finset.sum_filter]
  simp

theorem pushforward_comp {Ω α β : Type*} [Fintype Ω] [Fintype α]
    (μ : Ω → ℝ) (f : Ω → α) (g : α → β) :
    pushforward (pushforward μ f) g = pushforward μ (g ∘ f) := by
  classical
  funext b
  unfold pushforward
  have h1 : ∀ a ∈ Finset.univ.filter (fun a : α => g a = b),
      (∑ ω ∈ Finset.univ.filter (fun ω : Ω => f ω = a), μ ω) =
        ∑ ω ∈ (Finset.univ.filter (fun ω : Ω => g (f ω) = b)).filter (fun ω => f ω = a), μ ω := by
    intro a ha
    have hga : g a = b := (Finset.mem_filter.mp ha).2
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hfa; exact ⟨by rw [hfa, hga], hfa⟩
    · exact fun h => h.2
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_fiberwise_of_maps_to (g := f)
    (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩) μ

theorem pushforward_pairRV_fst {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (a : α) :
    ∑ b : β, pushforward μ (pairRV X Y) (a, b) = pushforward μ X a := by
  classical
  have hcomp := congrFun (pushforward_comp μ (pairRV X Y) Prod.fst) a
  have hX : Prod.fst ∘ pairRV X Y = X := rfl
  rw [hX] at hcomp
  rw [← hcomp]
  unfold pushforward
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [ha']
  · intro hnot; exact absurd (Finset.mem_univ a) hnot

theorem pushforward_pairRV_snd {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (b : β) :
    ∑ a : α, pushforward μ (pairRV X Y) (a, b) = pushforward μ Y b := by
  classical
  have hcomp := congrFun (pushforward_comp μ (pairRV X Y) Prod.snd) b
  have hY : Prod.snd ∘ pairRV X Y = Y := rfl
  rw [hY] at hcomp
  rw [← hcomp]
  unfold pushforward
  rw [Finset.sum_filter, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [hb']
  · intro hnot; exact absurd (Finset.mem_univ b) hnot

/-- Nonnegativity of Shannon entropy on any finite probability distribution. -/
theorem shannonEntropy_nonneg {α : Type*} [Fintype α] (μ : ProbSpace α) :
    0 ≤ shannonEntropy μ :=
  Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (μ.nonneg a) (μ.le_one a)

/-- Maximum entropy supported on a nonempty subset `S`:
if `μ a = 0` outside `S`, then `H(μ) ≤ log |S|`. -/
theorem shannonEntropy_le_log_support_card {α : Type*} [Fintype α]
    (μ : ProbSpace α) {S : Finset α} (hS : S.Nonempty)
    (hsupp : ∀ a : α, a ∉ S → μ a = 0) :
    shannonEntropy μ ≤ Real.log (S.card : ℝ) := by
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum_S : ∑ a ∈ S, μ a = 1 :=
    (Finset.sum_subset (Finset.subset_univ S) fun a _ ha => hsupp a ha).trans μ.sum_eq_one
  have hH_S : shannonEntropy μ = ∑ a ∈ S, Real.negMulLog (μ a) := by
    unfold shannonEntropy
    exact (Finset.sum_subset (Finset.subset_univ S) fun a _ ha => by
      rw [hsupp a ha, Real.negMulLog_zero]).symm
  have hjensen := Real.concaveOn_negMulLog.le_map_sum
    (t := S) (w := fun _ => (S.card : ℝ)⁻¹) (p := fun a => μ a)
    (fun _ _ => inv_nonneg.mpr (le_of_lt hScard_pos))
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hScard_pos)])
    (fun a _ => Set.mem_Ici.mpr (μ.nonneg a))
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum_S, mul_one] at hjensen
  rw [hH_S]
  have hrhs : Real.negMulLog (S.card : ℝ)⁻¹ = (S.card : ℝ)⁻¹ * Real.log (S.card : ℝ) := by
    rw [Real.negMulLog, Real.log_inv]
    ring
  rw [hrhs] at hjensen
  exact le_of_mul_le_mul_left hjensen (inv_pos.mpr hScard_pos)

/-- **Maximum Entropy Bound:** `H(μ) ≤ log |α|` for every probability distribution `μ` on a
nonempty finite type `α`. -/
theorem shannonEntropy_le_log_card {α : Type*} [Fintype α] [Nonempty α] (μ : ProbSpace α) :
    shannonEntropy μ ≤ Real.log (Fintype.card α : ℝ) := by
  have h := shannonEntropy_le_log_support_card μ (Finset.univ_nonempty (α := α))
    (fun a ha => absurd (Finset.mem_univ a) ha)
  simpa [Finset.card_univ] using h

/-- **Exact Uniform Entropy:** `H(uniform_α) = log |α|`. -/
theorem shannonEntropy_uniform {α : Type*} [Fintype α] [Nonempty α] :
    shannonEntropy (DATG.Core.DPCG.Simplex.uniform (α := α)) = Real.log (Fintype.card α : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold shannonEntropy
  simp only [DATG.Core.DPCG.Simplex.uniform_apply, Real.negMulLog, Real.log_inv,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [ne_of_gt hpos]

/-- **Dirac Entropy:** `H(dirac a) = 0`. -/
theorem shannonEntropy_dirac {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    shannonEntropy (DATG.Core.DPCG.Simplex.dirac a) = 0 := by
  unfold shannonEntropy
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h : b = a
  · subst h; simp
  · simp [h]

theorem rvEntropy_id {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) :
    rvEntropy μ id = shannonEntropy μ := by
  rw [rvEntropy, pushforward_id]

theorem rvEntropy_nonneg {Ω α : Type*} [Fintype Ω] [Fintype α]
    (μ : ProbSpace Ω) (X : Ω → α) :
    0 ≤ rvEntropy μ X :=
  shannonEntropy_nonneg (pushforwardProb μ X)

theorem rvEntropy_le_log_card {Ω α : Type*} [Fintype Ω] [Fintype α] [Nonempty α]
    (μ : ProbSpace Ω) (X : Ω → α) :
    rvEntropy μ X ≤ Real.log (Fintype.card α : ℝ) :=
  shannonEntropy_le_log_card (pushforwardProb μ X)

/-- Injective relabeling invariance: if `f : α → β` is injective, then `H(f(X)) = H(X)`. -/
theorem rvEntropy_comp_injective {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : Ω → ℝ) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    rvEntropy μ (f ∘ X) = rvEntropy μ X := by
  classical
  unfold rvEntropy shannonEntropy
  have hpf : ∀ a : α, pushforward μ (f ∘ X) (f a) = pushforward μ X a := by
    intro a
    unfold pushforward
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    exact hf.eq_iff
  have hzero : ∀ b : β, b ∉ Finset.univ.image f → pushforward μ (f ∘ X) b = 0 := by
    intro b hb
    unfold pushforward
    refine Finset.sum_eq_zero fun ω hω => ?_
    exfalso
    have hfb : f (X ω) = b := (Finset.mem_filter.mp hω).2
    exact hb (Finset.mem_image.mpr ⟨X ω, Finset.mem_univ _, hfb⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
    (fun b _ hb => by rw [hzero b hb, Real.negMulLog_zero])]
  rw [Finset.sum_image (fun a₁ _ a₂ _ h => hf h)]
  exact Finset.sum_congr rfl fun a _ => by rw [hpf a]

/-- Bijection invariance: for any equivalence `e : α ≃ β`, `H(e(X)) = H(X)`. -/
theorem rvEntropy_equiv_eq {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : Ω → ℝ) (X : Ω → α) (e : α ≃ β) :
    rvEntropy μ (e ∘ X) = rvEntropy μ X :=
  rvEntropy_comp_injective μ X e.injective

/-- Elementary subadditivity of `Real.negMulLog` on nonnegative finite sums:
`negMulLog (∑ a ∈ s, f a) ≤ ∑ a ∈ s, negMulLog (f a)`. -/
private theorem negMulLog_sum_le {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    Real.negMulLog (∑ a ∈ s, f a) ≤ ∑ a ∈ s, Real.negMulLog (f a) := by
  set S : ℝ := ∑ a ∈ s, f a
  by_cases hS0 : S = 0
  · have hzero : ∀ a ∈ s, f a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0
    rw [hS0, Real.negMulLog_zero]
    exact le_of_eq (Finset.sum_eq_zero fun a ha => by rw [hzero a ha, Real.negMulLog_zero]).symm
  · have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg hf) (Ne.symm hS0)
    have hrew : Real.negMulLog S = ∑ a ∈ s, -(f a * Real.log S) := by
      rw [Real.negMulLog, neg_mul, show S = ∑ a ∈ s, f a from rfl, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
    rw [hrew]
    refine Finset.sum_le_sum fun a ha => ?_
    by_cases hfa : f a = 0
    · simp [hfa]
    · have hfa_pos : 0 < f a := lt_of_le_of_ne (hf a ha) (Ne.symm hfa)
      have hle_S : f a ≤ S := Finset.single_le_sum hf ha
      have hlog : Real.log (f a) ≤ Real.log S := Real.log_le_log hfa_pos hle_S
      rw [Real.negMulLog]
      nlinarith

/-- **Data-Processing Inequality (Grouping Reduces Entropy):**
for any deterministic function `g : α → β`, `H(g(X)) ≤ H(X)`. -/
theorem rvEntropy_comp_le {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : ProbSpace Ω) (X : Ω → α) (g : α → β) :
    rvEntropy μ (g ∘ X) ≤ rvEntropy μ X := by
  classical
  unfold rvEntropy shannonEntropy
  rw [← pushforward_comp μ X g]
  calc ∑ b : β, Real.negMulLog (pushforward (pushforward μ X) g b)
      ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a : α => g a = b),
          Real.negMulLog (pushforward μ X a) :=
        Finset.sum_le_sum fun b _ =>
          negMulLog_sum_le fun a _ => pushforward_nonneg μ.nonneg X a
    _ = ∑ a : α, Real.negMulLog (pushforward μ X a) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-! ### Chain Rule, Conditional Entropy, Mutual Information, & Strong Subadditivity -/

/-- **Chain Rule:** `H(X, Y) = H(Y) + H(X | Y)`. -/
theorem entropy_chain_rule {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    rvEntropy μ (pairRV X Y) = rvEntropy μ Y + condEntropy μ X Y := by
  unfold condEntropy
  ring

/-- Nonnegativity of conditional entropy: `0 ≤ H(X | Y)`. -/
theorem condEntropy_nonneg {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : ProbSpace Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ condEntropy μ X Y := by
  unfold condEntropy
  have h : rvEntropy μ Y ≤ rvEntropy μ (pairRV X Y) :=
    rvEntropy_comp_le μ (pairRV X Y) Prod.snd
  linarith

/-- Symmetry of joint entropy: `H(X, Y) = H(Y, X)`. -/
theorem rvEntropy_pair_comm {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    rvEntropy μ (pairRV X Y) = rvEntropy μ (pairRV Y X) := by
  have h : pairRV Y X = Equiv.prodComm α β ∘ pairRV X Y := rfl
  rw [h, rvEntropy_equiv_eq]

/-- Symmetry of mutual information: `I(X; Y) = I(Y; X)`. -/
theorem mutualInfo_symm {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    mutualInfo μ X Y = mutualInfo μ Y X := by
  unfold mutualInfo
  rw [rvEntropy_pair_comm]
  ring

theorem mutualInfo_eq_sub_condEntropy {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : Ω → ℝ) (X : Ω → α) (Y : Ω → β) :
    mutualInfo μ X Y = rvEntropy μ X - condEntropy μ X Y := by
  unfold mutualInfo condEntropy
  ring

/-- **Exact Fiberwise Formula for Conditional Entropy:**
`H(X | Y) = ∑ b : β, P(Y = b) · H(P(X = · | Y = b))`. -/
theorem condEntropy_eq_sum {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : ProbSpace Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropy μ X Y =
      ∑ b : β, pushforward μ Y b *
        shannonEntropy (fun a : α => pushforward μ (pairRV X Y) (a, b) / pushforward μ Y b) := by
  unfold condEntropy rvEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  set pY : ℝ := pushforward μ Y b
  have hpY_nn : 0 ≤ pY := pushforward_nonneg μ.nonneg Y b
  have hmarg : ∑ a : α, pushforward μ (pairRV X Y) (a, b) = pY :=
    pushforward_pairRV_snd μ X Y b
  by_cases hpY0 : pY = 0
  · have hzero : ∀ a : α, pushforward μ (pairRV X Y) (a, b) = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
        pushforward_nonneg μ.nonneg (pairRV X Y) (a', b)).mp (hmarg.trans hpY0) a (Finset.mem_univ a)
    simp [hpY0, hzero]
  · have hterm : ∀ a : α, Real.negMulLog (pushforward μ (pairRV X Y) (a, b)) =
        (pushforward μ (pairRV X Y) (a, b) / pY) * Real.negMulLog pY +
          pY * Real.negMulLog (pushforward μ (pairRV X Y) (a, b) / pY) := by
      intro a
      have heq : pushforward μ (pairRV X Y) (a, b) =
          pY * (pushforward μ (pairRV X Y) (a, b) / pY) := by
        field_simp [hpY0]
      conv_lhs => rw [heq]
      exact Real.negMulLog_mul pY (pushforward μ (pairRV X Y) (a, b) / pY)
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hmarg,
      div_self hpY0, one_mul, ← Finset.mul_sum]
    ring

/-- **Conditioning Reduces Entropy (`H(X | Y) ≤ H(X)`):**
proved via concave Jensen's inequality on `Real.concaveOn_negMulLog`. -/
theorem condEntropy_le_rvEntropy {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : ProbSpace Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropy μ X Y ≤ rvEntropy μ X := by
  rw [condEntropy_eq_sum μ X Y]
  unfold shannonEntropy rvEntropy
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have hjensen := Real.concaveOn_negMulLog.le_map_sum
    (t := (Finset.univ : Finset β))
    (w := fun b => pushforward μ Y b)
    (p := fun b => pushforward μ (pairRV X Y) (a, b) / pushforward μ Y b)
    (fun b _ => pushforward_nonneg μ.nonneg Y b)
    (by rw [sum_pushforward, μ.sum_eq_one])
    (fun b _ => Set.mem_Ici.mpr (div_nonneg
      (pushforward_nonneg μ.nonneg (pairRV X Y) (a, b))
      (pushforward_nonneg μ.nonneg Y b)))
  have havg : ∑ b : β, pushforward μ Y b *
      (pushforward μ (pairRV X Y) (a, b) / pushforward μ Y b) =
      pushforward μ X a := by
    have hterm : ∀ b : β, pushforward μ Y b *
        (pushforward μ (pairRV X Y) (a, b) / pushforward μ Y b) =
        pushforward μ (pairRV X Y) (a, b) := by
      intro b
      by_cases hb : pushforward μ Y b = 0
      · have hzero : pushforward μ (pairRV X Y) (a, b) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
            pushforward_nonneg μ.nonneg (pairRV X Y) (a', b)).mp
            ((pushforward_pairRV_snd μ X Y b).trans hb) a (Finset.mem_univ a)
        simp [hb, hzero]
      · exact mul_div_cancel₀ _ hb
    simp_rw [hterm]
    exact pushforward_pairRV_fst μ X Y a
  simpa only [smul_eq_mul, havg] using hjensen

/-- **Nonnegativity of Mutual Information:** `0 ≤ I(X; Y)`. -/
theorem mutualInfo_nonneg {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : ProbSpace Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ mutualInfo μ X Y := by
  rw [mutualInfo_eq_sub_condEntropy]
  linarith [condEntropy_le_rvEntropy μ X Y]

/-- **Subadditivity of Shannon Entropy:** `H(X, Y) ≤ H(X) + H(Y)`. -/
theorem entropy_subadditive {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : ProbSpace Ω) (X : Ω → α) (Y : Ω → β) :
    rvEntropy μ (pairRV X Y) ≤ rvEntropy μ X + rvEntropy μ Y := by
  have h := mutualInfo_nonneg μ X Y
  unfold mutualInfo at h
  linarith

/-- **Strong Subadditivity / Conditioning on Extra Information (`H(X | Y, Z) ≤ H(X | Y)`):**
proved fiberwise over `Y = b` via concave Jensen's inequality on `Real.concaveOn_negMulLog`. -/
theorem condEntropy_pair_le {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (μ : ProbSpace Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropy μ X (pairRV Y Z) ≤ condEntropy μ X Y := by
  rw [condEntropy_eq_sum μ X (pairRV Y Z), condEntropy_eq_sum μ X Y, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun b _ => ?_
  set pY : ℝ := pushforward μ Y b
  have hpY_nn : 0 ≤ pY := pushforward_nonneg μ.nonneg Y b
  have hmarg_YZ : ∑ c : γ, pushforward μ (pairRV Y Z) (b, c) = pY :=
    pushforward_pairRV_fst μ Y Z b
  -- Relate `pushforward μ (pairRV X (pairRV Y Z)) (a, (b, c))` to `pushforward μ (pairRV X Y) (a, b)`:
  have hmarg_XYZ : ∀ a : α,
      ∑ c : γ, pushforward μ (pairRV X (pairRV Y Z)) (a, (b, c)) =
        pushforward μ (pairRV X Y) (a, b) := by
    intro a
    let e : (α × β) × γ ≃ α × (β × γ) := Equiv.prodAssoc α β γ
    have hcomp : pushforward μ (pairRV (pairRV X Y) Z) =
        fun x => pushforward μ (pairRV X (pairRV Y Z)) (e x) := by
      classical
      funext ⟨⟨a', b'⟩, c'⟩
      unfold pushforward pairRV e
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodAssoc_apply, Prod.mk.injEq]
      tauto
    have hfst := pushforward_pairRV_fst μ (pairRV X Y) Z (a, b)
    rw [← hfst]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (congrFun hcomp ((a, b), c)).symm
  by_cases hpY0 : pY = 0
  · have hpYZ0 : ∀ c : γ, pushforward μ (pairRV Y Z) (b, c) = 0 := fun c =>
      (Finset.sum_eq_zero_iff_of_nonneg fun c' _ =>
        pushforward_nonneg μ.nonneg (pairRV Y Z) (b, c')).mp
        (hmarg_YZ.trans hpY0) c (Finset.mem_univ c)
    simp [hpY0, hpYZ0]
  · have hpY_pos : 0 < pY := lt_of_le_of_ne hpY_nn (Ne.symm hpY0)
    unfold shannonEntropy
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    have hjensen := Real.concaveOn_negMulLog.le_map_sum
      (t := (Finset.univ : Finset γ))
      (w := fun c => pushforward μ (pairRV Y Z) (b, c) / pY)
      (p := fun c => pushforward μ (pairRV X (pairRV Y Z)) (a, (b, c)) /
        pushforward μ (pairRV Y Z) (b, c))
      (fun c _ => div_nonneg (pushforward_nonneg μ.nonneg (pairRV Y Z) (b, c)) hpY_nn)
      (by rw [← Finset.sum_div, hmarg_YZ, div_self hpY0])
      (fun c _ => Set.mem_Ici.mpr (div_nonneg
        (pushforward_nonneg μ.nonneg (pairRV X (pairRV Y Z)) (a, (b, c)))
        (pushforward_nonneg μ.nonneg (pairRV Y Z) (b, c))))
    have havg : ∑ c : γ, (pushforward μ (pairRV Y Z) (b, c) / pY) *
        (pushforward μ (pairRV X (pairRV Y Z)) (a, (b, c)) /
          pushforward μ (pairRV Y Z) (b, c)) =
        pushforward μ (pairRV X Y) (a, b) / pY := by
      have hterm : ∀ c : γ, (pushforward μ (pairRV Y Z) (b, c) / pY) *
          (pushforward μ (pairRV X (pairRV Y Z)) (a, (b, c)) /
            pushforward μ (pairRV Y Z) (b, c)) =
          pushforward μ (pairRV X (pairRV Y Z)) (a, (b, c)) / pY := by
        intro c
        by_cases hbc : pushforward μ (pairRV Y Z) (b, c) = 0
        · have hzero : pushforward μ (pairRV X (pairRV Y Z)) (a, (b, c)) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
              pushforward_nonneg μ.nonneg (pairRV X (pairRV Y Z)) (a', (b, c))).mp
              ((pushforward_pairRV_snd μ X (pairRV Y Z) (b, c)).trans hbc) a (Finset.mem_univ a)
          simp [hbc, hzero]
        · field_simp [hbc, hpY0]
      simp_rw [hterm, ← Finset.sum_div, hmarg_XYZ a]
    simp only [smul_eq_mul, havg] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen (le_of_lt hpY_pos)
    rw [Finset.mul_sum] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl fun c _ => ?_
    field_simp [hpY0]

/-- **Strong Subadditivity of Shannon Entropy:**
`H(X, Y, Z) + H(Y) ≤ H(X, Y) + H(Y, Z)`. -/
theorem entropy_strong_subadditivity {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] (μ : ProbSpace Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    rvEntropy μ (pairRV X (pairRV Y Z)) + rvEntropy μ Y ≤
      rvEntropy μ (pairRV X Y) + rvEntropy μ (pairRV Y Z) := by
  have h := condEntropy_pair_le μ X Y Z
  unfold condEntropy at h
  linarith

/-- **Refining Conditioning Reduces Conditional Entropy:**
for any function `g : β → γ`, `H(X | Y) ≤ H(X | g(Y))`. -/
theorem condEntropy_le_of_comp {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (μ : ProbSpace Ω) (X : Ω → α) (Y : Ω → β) (g : β → γ) :
    condEntropy μ X Y ≤ condEntropy μ X (g ∘ Y) := by
  have h1 : rvEntropy μ (pairRV (g ∘ Y) Y) = rvEntropy μ Y :=
    rvEntropy_comp_injective μ Y (f := fun b => (g b, b))
      (fun _ _ h => (Prod.mk.inj h).2)
  have h2 : rvEntropy μ (pairRV X (pairRV (g ∘ Y) Y)) = rvEntropy μ (pairRV X Y) :=
    rvEntropy_comp_injective μ (pairRV X Y) (f := fun ab => (ab.1, (g ab.2, ab.2)))
      (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.2)
  have h := condEntropy_pair_le μ X (g ∘ Y) Y
  unfold condEntropy at h ⊢
  rw [h1, h2] at h
  exact h

/-! ### KL-Divergence / Mutual-Information Bridge to `DATG.Core.DPCG` -/

/-- Product probability space `p ⊗ q` on `α × β`. -/
def prodProb {α β : Type*} [Fintype α] [Fintype β]
    (p : ProbSpace α) (q : ProbSpace β) : ProbSpace (α × β) where
  toFun ab := p ab.1 * q ab.2
  nonneg ab := mul_nonneg (p.nonneg ab.1) (q.nonneg ab.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, q.sum_eq_one, mul_one, p.sum_eq_one]

@[simp]
theorem prodProb_apply {α β : Type*} [Fintype α] [Fintype β]
    (p : ProbSpace α) (q : ProbSpace β) (a : α) (b : β) :
    prodProb p q (a, b) = p a * q b :=
  rfl

/-- **`DATG.Core.DPCG` Relative-Entropy Bridge:**
for any positive joint distribution `p_{XY} = pushforwardProb μ (pairRV X Y)`,
`I(X; Y) = D_KL(p_{XY} ‖ p_X ⊗ p_Y)`. -/
theorem mutualInfo_eq_klDiv {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : ProbSpace Ω) (X : Ω → α) (Y : Ω → β)
    (hpos : (pushforwardProb μ (pairRV X Y)).IsPos) :
    mutualInfo μ X Y =
      DATG.Core.DPCG.klDiv
        (pushforwardProb μ (pairRV X Y))
        (prodProb (pushforwardProb μ X) (pushforwardProb μ Y)) := by
  have hpX_pos : ∀ a : α, 0 < pushforward μ X a := by
    intro a
    by_contra hle
    have h0 : pushforward μ X a = 0 := le_antisymm (le_of_not_gt hle) (pushforward_nonneg μ.nonneg X a)
    have hsum : ∑ b : β, pushforward μ (pairRV X Y) (a, b) = 0 :=
      (pushforward_pairRV_fst μ X Y a).trans h0
    have hpos_b : ∀ b : β, 0 < pushforward μ (pairRV X Y) (a, b) := fun b => hpos (a, b)
    have hne : (Finset.univ : Finset β).Nonempty := by
      have h1 : ∑ ω : Ω, μ ω = 1 := μ.sum_eq_one
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hβ : IsEmpty β := ⟨fun b => by
        have := Finset.mem_univ b
        rw [hempty] at this
        exact Finset.notMem_empty b this⟩
      have hΩ : IsEmpty Ω := ⟨fun ω => hβ.false (Y ω)⟩
      have : ∑ ω : Ω, μ ω = 0 := Finset.sum_eq_zero fun ω _ => hΩ.elim ω
      linarith
    have hpos_sum : 0 < ∑ b : β, pushforward μ (pairRV X Y) (a, b) :=
      Finset.sum_pos (fun b _ => hpos_b b) hne
    linarith
  have hpY_pos : ∀ b : β, 0 < pushforward μ Y b := by
    intro b
    by_contra hle
    have h0 : pushforward μ Y b = 0 := le_antisymm (le_of_not_gt hle) (pushforward_nonneg μ.nonneg Y b)
    have hsum : ∑ a : α, pushforward μ (pairRV X Y) (a, b) = 0 :=
      (pushforward_pairRV_snd μ X Y b).trans h0
    have hne : (Finset.univ : Finset α).Nonempty := by
      have h1 : ∑ ω : Ω, μ ω = 1 := μ.sum_eq_one
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hα : IsEmpty α := ⟨fun a => by
        have := Finset.mem_univ a
        rw [hempty] at this
        exact Finset.notMem_empty a this⟩
      have hΩ : IsEmpty Ω := ⟨fun ω => hα.false (X ω)⟩
      have : ∑ ω : Ω, μ ω = 0 := Finset.sum_eq_zero fun ω _ => hΩ.elim ω
      linarith
    have hpos_sum : 0 < ∑ a : α, pushforward μ (pairRV X Y) (a, b) :=
      Finset.sum_pos (fun a _ => hpos (a, b)) hne
    linarith
  unfold DATG.Core.DPCG.klDiv mutualInfo rvEntropy shannonEntropy
  symm
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a : α, ∀ b : β,
      pushforwardProb μ (pairRV X Y) (a, b) *
        Real.log (pushforwardProb μ (pairRV X Y) (a, b) /
          prodProb (pushforwardProb μ X) (pushforwardProb μ Y) (a, b)) =
        -Real.negMulLog (pushforward μ (pairRV X Y) (a, b)) -
          pushforward μ (pairRV X Y) (a, b) * Real.log (pushforward μ X a) -
          pushforward μ (pairRV X Y) (a, b) * Real.log (pushforward μ Y b) := by
    intro a b
    simp only [pushforwardProb_apply, prodProb_apply, Real.negMulLog]
    have h1 : pushforward μ (pairRV X Y) (a, b) ≠ 0 := ne_of_gt (hpos (a, b))
    have h2 : pushforward μ X a ≠ 0 := ne_of_gt (hpX_pos a)
    have h3 : pushforward μ Y b ≠ 0 := ne_of_gt (hpY_pos b)
    rw [Real.log_div h1 (mul_ne_zero h2 h3), Real.log_mul h2 h3]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hXsum : ∑ a : α, ∑ b : β,
      pushforward μ (pairRV X Y) (a, b) * Real.log (pushforward μ X a) =
      -∑ a : α, Real.negMulLog (pushforward μ X a) := by
    simp_rw [← Finset.sum_mul, pushforward_pairRV_fst, Real.negMulLog, neg_mul,
      Finset.sum_neg_distrib]
    ring
  have hYsum : ∑ a : α, ∑ b : β,
      pushforward μ (pairRV X Y) (a, b) * Real.log (pushforward μ Y b) =
      -∑ b : β, Real.negMulLog (pushforward μ Y b) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, pushforward_pairRV_snd, Real.negMulLog, neg_mul,
      Finset.sum_neg_distrib]
    ring
  have hXYsum : ∑ a : α, ∑ b : β, -Real.negMulLog (pushforward μ (pairRV X Y) (a, b)) =
      -∑ ab : α × β, Real.negMulLog (pushforward μ (pairRV X Y) ab) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_neg_distrib]
  rw [hXYsum, hXsum, hYsum]
  ring

/-- **Zero Mutual Information ↔ Independence (for positive joint distributions):**
derived directly from `DATG.Core.DPCG.klDiv_eq_zero_iff`. -/
theorem mutualInfo_eq_zero_iff_indep {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    (μ : ProbSpace Ω) (X : Ω → α) (Y : Ω → β)
    (hpos : (pushforwardProb μ (pairRV X Y)).IsPos) :
    mutualInfo μ X Y = 0 ↔
      pushforwardProb μ (pairRV X Y) =
        prodProb (pushforwardProb μ X) (pushforwardProb μ Y) := by
  have hpprod : (prodProb (pushforwardProb μ X) (pushforwardProb μ Y)).IsPos := by
    intro ⟨a, b⟩
    simp only [prodProb_apply, pushforwardProb_apply]
    have hpa : 0 < pushforward μ X a := by
      rw [← pushforward_pairRV_fst μ X Y a]
      exact Finset.sum_pos' (fun b' _ => pushforward_nonneg μ.nonneg _ _)
        ⟨b, Finset.mem_univ b, hpos (a, b)⟩
    have hpb : 0 < pushforward μ Y b := by
      rw [← pushforward_pairRV_snd μ X Y b]
      exact Finset.sum_pos' (fun a' _ => pushforward_nonneg μ.nonneg _ _)
        ⟨a, Finset.mem_univ a, hpos (a, b)⟩
    exact mul_pos hpa hpb
  rw [mutualInfo_eq_klDiv μ X Y hpos]
  exact DATG.Core.DPCG.klDiv_eq_zero_iff hpos hpprod

/-! ### Joint Tuple Entropy, Real Polymatroids, & Shearer's Entropy Lemma (1986) -/

/-- Joint tuple random variable `X_S(ω) = (X_i(ω))_{i ∈ S}`. -/
def tupleRV {Ω ι : Type*} {α : ι → Type*}
    (X : (i : ι) → Ω → α i) (S : Finset ι) (ω : Ω) : (i : S) → α i :=
  fun i => X i.1 ω

/-- Joint Shannon entropy `H(X_S)` of the coordinate sub-tuple indexed by `S`. -/
noncomputable def tupleEntropy {Ω ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [Fintype Ω] [∀ i, Fintype (α i)]
    (μ : Ω → ℝ) (X : (i : ι) → Ω → α i) (S : Finset ι) : ℝ :=
  rvEntropy μ (tupleRV X S)

theorem tupleEntropy_empty {Ω ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [Fintype Ω] [∀ i, Fintype (α i)]
    (μ : ProbSpace Ω) (X : (i : ι) → Ω → α i) :
    tupleEntropy μ X (∅ : Finset ι) = 0 := by
  unfold tupleEntropy
  have hle := rvEntropy_le_log_card μ (tupleRV X (∅ : Finset ι))
  have hge := rvEntropy_nonneg μ (tupleRV X (∅ : Finset ι))
  have hcard : Fintype.card ((i : (∅ : Finset ι)) → α i) = 1 := by
    simp
  rw [hcard, Nat.cast_one, Real.log_one] at hle
  exact le_antisymm hle hge

theorem tupleEntropy_mono {Ω ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [Fintype Ω] [∀ i, Fintype (α i)]
    (μ : ProbSpace Ω) (X : (i : ι) → Ω → α i) {S T : Finset ι} (hST : S ⊆ T) :
    tupleEntropy μ X S ≤ tupleEntropy μ X T := by
  let rest : ((i : T) → α i) → ((i : S) → α i) := fun f i => f ⟨i.1, hST i.2⟩
  have hcomp : tupleRV X S = rest ∘ tupleRV X T := rfl
  unfold tupleEntropy
  rw [hcomp]
  exact rvEntropy_comp_le μ (tupleRV X T) rest

private def finsetCongrEquiv {ι : Type*} {S T : Finset ι} (h : S = T) : ↥S ≃ ↥T :=
  Equiv.subtypeEquivRight fun x => by rw [h]

/-- Partition equivalence: for disjoint sets `A, B : Finset ι`, tuples on `A ∪ B` correspond
bijectively to pairs of tuples on `A` and `B`. -/
private def tupleUnionEquiv {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {A B : Finset ι} (hdisj : Disjoint A B) :
    ((i : (A ∪ B : Finset ι)) → α i) ≃ ((i : A) → α i) × ((i : B) → α i) where
  toFun f := (fun i => f ⟨i.1, Finset.mem_union_left B i.2⟩,
              fun j => f ⟨j.1, Finset.mem_union_right A j.2⟩)
  invFun fg i :=
    if hA : i.1 ∈ A then fg.1 ⟨i.1, hA⟩
    else fg.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hA⟩
  left_inv f := by
    funext ⟨i, hi⟩
    dsimp only
    split_ifs with hA
    · rfl
    · rfl
  right_inv := fun ⟨f, g⟩ => by
    ext i
    · simp [i.2]
    · have hiA : i.1 ∉ A := Finset.disjoint_right.mp hdisj i.2
      simp [hiA]

/-- **Submodularity of Joint Shannon Entropy:**
`H(X_{S ∩ T}) + H(X_{S ∪ T}) ≤ H(X_S) + H(X_T)`. -/
theorem tupleEntropy_submodular {Ω ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [Fintype Ω] [∀ i, Fintype (α i)]
    (μ : ProbSpace Ω) (X : (i : ι) → Ω → α i) (S T : Finset ι) :
    tupleEntropy μ X (S ∩ T) + tupleEntropy μ X (S ∪ T) ≤
      tupleEntropy μ X S + tupleEntropy μ X T := by
  have hST_eq : (S \ T) ∪ T = S ∪ T := Finset.sdiff_union_self_eq_union
  have hS_eq : (S \ T) ∪ (S ∩ T) = S := Finset.sdiff_union_inter S T
  have hdisj₁ : Disjoint (S \ T) T := Finset.sdiff_disjoint
  have hdisj₂ : Disjoint (S \ T) (S ∩ T) :=
    Finset.disjoint_of_subset_right Finset.inter_subset_right Finset.sdiff_disjoint
  let e₁ : ((i : (S ∪ T : Finset ι)) → α i) ≃ ((i : (S \ T : Finset ι)) → α i) × ((i : T) → α i) :=
    (Equiv.piCongrLeft' (fun i : ↥((S \ T) ∪ T : Finset ι) => α i.1) (finsetCongrEquiv hST_eq)).symm.trans
      (tupleUnionEquiv hdisj₁)
  let e₂ : ((i : S) → α i) ≃ ((i : (S \ T : Finset ι)) → α i) × ((i : (S ∩ T : Finset ι)) → α i) :=
    (Equiv.piCongrLeft' (fun i : ↥((S \ T) ∪ (S ∩ T) : Finset ι) => α i.1) (finsetCongrEquiv hS_eq)).symm.trans
      (tupleUnionEquiv hdisj₂)
  have hEq₁ : e₁ ∘ tupleRV X (S ∪ T) = pairRV (tupleRV X (S \ T)) (tupleRV X T) := by
    funext ω
    apply Prod.ext <;> funext ⟨i, hi⟩ <;> rfl
  have hEq₂ : e₂ ∘ tupleRV X S = pairRV (tupleRV X (S \ T)) (tupleRV X (S ∩ T)) := by
    funext ω
    apply Prod.ext <;> funext ⟨i, hi⟩ <;> rfl
  have hH_union : tupleEntropy μ X (S ∪ T) =
      rvEntropy μ (pairRV (tupleRV X (S \ T)) (tupleRV X T)) := by
    unfold tupleEntropy
    rw [← rvEntropy_equiv_eq μ (tupleRV X (S ∪ T)) e₁, hEq₁]
  have hH_S : tupleEntropy μ X S =
      rvEntropy μ (pairRV (tupleRV X (S \ T)) (tupleRV X (S ∩ T))) := by
    unfold tupleEntropy
    rw [← rvEntropy_equiv_eq μ (tupleRV X S) e₂, hEq₂]
  let rest : ((i : T) → α i) → ((i : (S ∩ T : Finset ι)) → α i) :=
    fun f i => f ⟨i.1, (Finset.mem_inter.mp i.2).2⟩
  have hrest : tupleRV X (S ∩ T) = rest ∘ tupleRV X T := rfl
  have hcond := condEntropy_le_of_comp μ (tupleRV X (S \ T)) (tupleRV X T) rest
  unfold condEntropy at hcond
  rw [← hrest, ← hH_union, ← hH_S] at hcond
  unfold tupleEntropy at hcond ⊢
  linarith

/-- A real-valued polymatroid (normalized, monotone, submodular set function on `Finset ι`),
unifying Shannon entropy and integer polymatroids from `DATG.Core.MatroidIntersection`. -/
structure RealPolymatroid (ι : Type*) [DecidableEq ι] where
  /-- Rank / entropy set function. -/
  rank : Finset ι → ℝ
  /-- Normalization: `rank ∅ = 0`. -/
  rank_empty : rank ∅ = 0
  /-- Monotonicity: `A ⊆ B → rank A ≤ rank B`. -/
  rank_mono : ∀ {A B : Finset ι}, A ⊆ B → rank A ≤ rank B
  /-- Submodularity: `rank (A ∩ B) + rank (A ∪ B) ≤ rank A + rank B`. -/
  rank_submodular : ∀ A B : Finset ι, rank (A ∩ B) + rank (A ∪ B) ≤ rank A + rank B

/-- Every finite random variable tuple induces a `RealPolymatroid` via `tupleEntropy`. -/
noncomputable def entropyPolymatroid {Ω ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [Fintype Ω] [∀ i, Fintype (α i)]
    (μ : ProbSpace Ω) (X : (i : ι) → Ω → α i) : RealPolymatroid ι where
  rank := tupleEntropy μ X
  rank_empty := tupleEntropy_empty μ X
  rank_mono h := tupleEntropy_mono μ X h
  rank_submodular := tupleEntropy_submodular μ X

/-- **`MatroidIntersection` Bridge:** every integer `Polymatroid ι` casts to a
`RealPolymatroid ι`. -/
def ofIntPolymatroid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : DATG.Core.MatroidIntersection.Polymatroid ι) : RealPolymatroid ι where
  rank S := (f.rank S : ℝ)
  rank_empty := by simp [f.rank_empty]
  rank_mono h := Nat.cast_le.mpr (f.rank_mono h)
  rank_submodular A B := by
    exact_mod_cast f.rank_submodular A B

/-- Prefix telescoping identity along any enumeration `e : Fin n ≃ ι` of a finite ground set. -/
private theorem realPolymatroid_eq_sum_prefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : RealPolymatroid ι) (e : Fin (Fintype.card ι) ≃ ι) (S : Finset ι) :
    f.rank S = ∑ m : Fin (Fintype.card ι),
      if e m ∈ S then
        f.rank (insert (e m) (S ∩ Finset.univ.filter (fun i => (e.symm i).1 < m.1))) -
          f.rank (S ∩ Finset.univ.filter (fun i => (e.symm i).1 < m.1))
      else 0 := by
  let n := Fintype.card ι
  let P : ℕ → Finset ι := fun r => S ∩ Finset.univ.filter (fun i => (e.symm i).1 < r)
  have hP0 : P 0 = ∅ := by ext i; simp [P]
  have hPn : P n = S := by
    ext i
    simp only [P, n, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, (e.symm i).2⟩⟩
  have hstep : ∀ r : ℕ, (hr : r < n) →
      f.rank (P (r + 1)) - f.rank (P r) =
        if e ⟨r, hr⟩ ∈ S then
          f.rank (insert (e ⟨r, hr⟩) (P r)) - f.rank (P r)
        else 0 := by
    intro r hr
    by_cases hmem : e ⟨r, hr⟩ ∈ S
    · simp only [hmem, ↓reduceIte]
      have hPsucc : P (r + 1) = insert (e ⟨r, hr⟩) (P r) := by
        ext i
        simp only [P, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · rintro ⟨hiS, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inr ⟨hiS, hlt'⟩
          · left
            have : e.symm i = ⟨r, hr⟩ := Fin.ext heq
            simpa [this] using (e.apply_symm_apply i).symm
        · rintro (rfl | ⟨hiS, hlt⟩)
          · exact ⟨hmem, by simp⟩
          · exact ⟨hiS, Nat.lt_succ_of_lt hlt⟩
      rw [hPsucc]
    · simp only [hmem, ↓reduceIte]
      have hPsucc : P (r + 1) = P r := by
        ext i
        simp only [P, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hiS, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact ⟨hiS, hlt'⟩
          · exfalso
            have : e.symm i = ⟨r, hr⟩ := Fin.ext heq
            have hi_eq : i = e ⟨r, hr⟩ := by simpa [this] using (e.apply_symm_apply i).symm
            exact hmem (hi_eq ▸ hiS)
        · rintro ⟨hiS, hlt⟩
          exact ⟨hiS, Nat.lt_succ_of_lt hlt⟩
      rw [hPsucc, sub_self]
  have htel : ∀ k : ℕ, k ≤ n →
      f.rank (P k) = ∑ r ∈ Finset.range k, (f.rank (P (r + 1)) - f.rank (P r)) := by
    intro k
    induction k with
    | zero => intro _; simp [hP0, f.rank_empty]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
      ring
  have hfull := htel n le_rfl
  rw [hPn] at hfull
  rw [hfull, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => hstep m.1 m.2

/-- **Indexed Weighted Shearer Inequality for Arbitrary Real Polymatroids:**
for any `f : RealPolymatroid ι`, indexed family `F : J → Finset ι` with nonnegative weights
`w : J → ℝ`, and `k : ℝ` satisfying `∀ i : ι, k ≤ ∑ j : J, if i ∈ F j then w j else 0`:
`k * f.rank Finset.univ ≤ ∑ j : J, w j * f.rank (F j)`. -/
theorem shearer_polymatroid_ineq_indexed {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (f : RealPolymatroid ι) (F : J → Finset ι) (w : J → ℝ) (k : ℝ)
    (hw : ∀ j : J, 0 ≤ w j)
    (hcov : ∀ i : ι, k ≤ ∑ j : J, if i ∈ F j then w j else 0) :
    k * f.rank Finset.univ ≤ ∑ j : J, w j * f.rank (F j) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let pref : Fin (Fintype.card ι) → Finset ι :=
    fun m => Finset.univ.filter (fun i => (e.symm i).1 < m.1)
  let Δ : Fin (Fintype.card ι) → ℝ :=
    fun m => f.rank (insert (e m) (pref m)) - f.rank (pref m)
  have hΔ_nn : ∀ m, 0 ≤ Δ m := fun m =>
    sub_nonneg.mpr (f.rank_mono (Finset.subset_insert (e m) (pref m)))
  have hΔ_le : ∀ (S : Finset ι) (m : Fin (Fintype.card ι)),
      Δ m ≤ f.rank (insert (e m) (S ∩ pref m)) - f.rank (S ∩ pref m) := by
    intro S m
    have hnot : e m ∉ pref m := by simp [pref]
    have hsub := f.rank_submodular (insert (e m) (S ∩ pref m)) (pref m)
    have hinter : insert (e m) (S ∩ pref m) ∩ pref m = S ∩ pref m := by
      ext i
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hi, hp⟩
        · exact absurd hp hnot
        · exact hi
      · rintro ⟨hiS, hp⟩
        exact ⟨Or.inr ⟨hiS, hp⟩, hp⟩
    have hunion : insert (e m) (S ∩ pref m) ∪ pref m = insert (e m) (pref m) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]
      tauto
    rw [hinter, hunion] at hsub
    dsimp only [Δ]
    linarith
  have huniv_eq : f.rank Finset.univ = ∑ m : Fin (Fintype.card ι), Δ m := by
    have h := realPolymatroid_eq_sum_prefix f e Finset.univ
    simpa [pref, Δ] using h
  have hS_ge : ∀ S : Finset ι,
      (∑ m : Fin (Fintype.card ι), if e m ∈ S then Δ m else 0) ≤ f.rank S := by
    intro S
    rw [realPolymatroid_eq_sum_prefix f e S]
    refine Finset.sum_le_sum fun m _ => ?_
    split_ifs
    · exact hΔ_le S m
    · exact le_rfl
  calc k * f.rank Finset.univ
      = ∑ m : Fin (Fintype.card ι), k * Δ m := by
          rw [huniv_eq, Finset.mul_sum]
    _ ≤ ∑ m : Fin (Fintype.card ι), (∑ j : J, if e m ∈ F j then w j else 0) * Δ m :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hcov (e m)) (hΔ_nn m)
    _ = ∑ m : Fin (Fintype.card ι), ∑ j : J, w j * (if e m ∈ F j then Δ m else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
    _ = ∑ j : J, w j * (∑ m : Fin (Fintype.card ι), if e m ∈ F j then Δ m else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j : J, w j * f.rank (F j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hS_ge (F j)) (hw j)

/-- **Weighted `Finset`-Family Shearer Inequality for Real Polymatroids.** -/
theorem shearer_polymatroid_ineq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : RealPolymatroid ι) (ℱ : Finset (Finset ι)) (w : Finset ι → ℝ) (k : ℝ)
    (hw : ∀ S ∈ ℱ, 0 ≤ w S)
    (hcov : ∀ i : ι, k ≤ ∑ S ∈ ℱ, if i ∈ S then w S else 0) :
    k * f.rank Finset.univ ≤ ∑ S ∈ ℱ, w S * f.rank S := by
  have h := shearer_polymatroid_ineq_indexed (J := {S : Finset ι // S ∈ ℱ})
    f (fun S => S.1) (fun S => w S.1) k (fun S => hw S.1 S.2) (fun i => by
      have hi := hcov i
      rwa [← Finset.sum_coe_sort ℱ (fun S => if i ∈ S then w S else 0)] at hi)
  rwa [Finset.sum_coe_sort ℱ (fun S => w S * f.rank S)] at h

/-- **`MatroidIntersection` Bridge:** Shearer's covering inequality for integer polymatroids. -/
theorem shearer_intPolymatroid_ineq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : DATG.Core.MatroidIntersection.Polymatroid ι)
    (ℱ : Finset (Finset ι)) (w : Finset ι → ℝ) (k : ℝ)
    (hw : ∀ S ∈ ℱ, 0 ≤ w S)
    (hcov : ∀ i : ι, k ≤ ∑ S ∈ ℱ, if i ∈ S then w S else 0) :
    k * (f.rank Finset.univ : ℝ) ≤ ∑ S ∈ ℱ, w S * (f.rank S : ℝ) :=
  shearer_polymatroid_ineq (ofIntPolymatroid f) ℱ w k hw hcov

/-- **Shearer's Entropy Lemma (Chung–Graham–Frankl–Shearer 1986 — Weighted Form):**
if `(ℱ, w)` is a nonnegative fractional `k`-cover of `ι`, then
`k * H(X_univ) ≤ ∑ S ∈ ℱ, w S * H(X_S)`. -/
theorem shearer_entropy_lemma {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (μ : ProbSpace Ω) (X : (i : ι) → Ω → α i)
    (ℱ : Finset (Finset ι)) (w : Finset ι → ℝ) (k : ℝ)
    (hw : ∀ S ∈ ℱ, 0 ≤ w S)
    (hcov : ∀ i : ι, k ≤ ∑ S ∈ ℱ, if i ∈ S then w S else 0) :
    k * tupleEntropy μ X Finset.univ ≤ ∑ S ∈ ℱ, w S * tupleEntropy μ X S :=
  shearer_polymatroid_ineq (entropyPolymatroid μ X) ℱ w k hw hcov

/-- **Shearer's Entropy Lemma (Indexed Unweighted Form):**
if every coordinate `i : ι` lies in at least `k` sets among `{F j | j : J}`, then
`k * H(X_univ) ≤ ∑ j : J, H(X_{F j})`. -/
theorem shearer_entropy_lemma_indexed {Ω ι J : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    [Fintype J] {α : ι → Type*} [∀ i, Fintype (α i)]
    (μ : ProbSpace Ω) (X : (i : ι) → Ω → α i)
    (F : J → Finset ι) (k : ℝ)
    (hcov : ∀ i : ι, k ≤ ∑ j : J, if i ∈ F j then (1 : ℝ) else 0) :
    k * tupleEntropy μ X Finset.univ ≤ ∑ j : J, tupleEntropy μ X (F j) := by
  have h := shearer_polymatroid_ineq_indexed (entropyPolymatroid μ X) F (fun _ => 1) k
    (fun _ => zero_le_one) hcov
  simpa [entropyPolymatroid] using h

/-! ### Shearer's Projection Counting Inequality & Loomis–Whitney (Arbitrary Coordinate Types) -/

/-- **Indexed Weighted Shearer Projection Counting Inequality:**
holds over arbitrary (not necessarily finite!) coordinate types `α : ι → Type*`. -/
theorem shearer_projection_counting_indexed {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {α : ι → Type*} [∀ i, DecidableEq (α i)]
    (𝒜 : Finset ((i : ι) → α i)) (h𝒜 : 𝒜.Nonempty)
    (F : J → Finset ι) (w : J → ℝ) (k : ℝ)
    (hw : ∀ j : J, 0 ≤ w j)
    (hcov : ∀ i : ι, k ≤ ∑ j : J, if i ∈ F j then w j else 0) :
    ((𝒜.card : ℝ) ^ k) ≤
      ∏ j : J, ((𝒜.image (fun x (i : F j) => x i.1)).card : ℝ) ^ (w j) := by
  classical
  -- Restrict each coordinate `i` to the finite set of values actually attained on `𝒜`.
  let Ω := {x : (i : ι) → α i // x ∈ 𝒜}
  have : Nonempty Ω := ⟨⟨h𝒜.choose, h𝒜.choose_spec⟩⟩
  let β : ι → Type _ := fun i => {a : α i // a ∈ 𝒜.image (fun x => x i)}
  let : ∀ i : ι, Fintype (β i) := fun i => Finset.fintypeCoeSort (𝒜.image (fun x => x i))
  let μ : ProbSpace Ω := DATG.Core.DPCG.Simplex.uniform
  let X : (i : ι) → Ω → β i :=
    fun i x => ⟨x.1 i, Finset.mem_image_of_mem (fun y => y i) x.2⟩
  -- Step 1: `tupleEntropy μ X Finset.univ = log |𝒜|`.
  have hinj_univ : Function.Injective (tupleRV X Finset.univ) := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hi := congrFun hxy ⟨i, Finset.mem_univ i⟩
    exact congrArg Subtype.val hi
  have hH_univ : tupleEntropy μ X Finset.univ = Real.log (𝒜.card : ℝ) := by
    unfold tupleEntropy
    have hcomp : tupleRV X Finset.univ = (tupleRV X Finset.univ) ∘ id := rfl
    rw [hcomp, rvEntropy_comp_injective μ id hinj_univ, rvEntropy_id, shannonEntropy_uniform,
      Fintype.card_coe]
  -- Step 2: for every `S : Finset ι`, `tupleEntropy μ X S ≤ log |π_S(𝒜)|`.
  have hH_proj : ∀ S : Finset ι,
      tupleEntropy μ X S ≤ Real.log ((𝒜.image (fun x (i : S) => x i.1)).card : ℝ) := by
    intro S
    let B : Finset ((i : S) → β i) := Finset.univ.image (tupleRV X S)
    have hB_ne : B.Nonempty := Finset.univ_nonempty.image _
    have hsupp : ∀ y : (i : S) → β i, y ∉ B → pushforward μ (tupleRV X S) y = 0 := by
      intro y hy
      unfold pushforward
      refine Finset.sum_eq_zero fun ω hω => ?_
      exfalso
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      exact hy (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, hω⟩)
    have hle := shannonEntropy_le_log_support_card (pushforwardProb μ (tupleRV X S)) hB_ne hsupp
    have hcard_eq : B.card = (𝒜.image (fun x (i : S) => x i.1)).card := by
      let forget : ((i : S) → β i) → ((i : S) → α i) := fun f i => (f i).1
      have hforget_inj : Function.Injective forget := by
        intro f g hfg
        funext i
        exact Subtype.ext (congrFun hfg i)
      have himg : B.image forget = 𝒜.image (fun x (i : S) => x i.1) := by
        ext y
        simp only [B, forget, X, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨fun i => ⟨x i.1, Finset.mem_image_of_mem _ hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective B hforget_inj]
    rw [hcard_eq] at hle
    exact hle
  -- Step 3: apply Shearer's polymatroid/entropy inequality and exponentiate.
  have hshearer := shearer_polymatroid_ineq_indexed (entropyPolymatroid μ X) F w k hw hcov
  change k * tupleEntropy μ X Finset.univ ≤ ∑ j : J, w j * tupleEntropy μ X (F j) at hshearer
  rw [hH_univ] at hshearer
  have hlog_le : k * Real.log (𝒜.card : ℝ) ≤
      ∑ j : J, w j * Real.log ((𝒜.image (fun x (i : F j) => x i.1)).card : ℝ) :=
    le_trans hshearer (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hH_proj (F j)) (hw j))
  have h𝒜_pos : (0 : ℝ) < (𝒜.card : ℝ) := Nat.cast_pos.mpr h𝒜.card_pos
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_sum] at hexp
  have hlhs : Real.exp (k * Real.log (𝒜.card : ℝ)) = (𝒜.card : ℝ) ^ k := by
    rw [Real.rpow_def_of_pos h𝒜_pos, mul_comm]
  have hrhs : ∏ j : J, Real.exp (w j * Real.log ((𝒜.image (fun x (i : F j) => x i.1)).card : ℝ)) =
      ∏ j : J, ((𝒜.image (fun x (i : F j) => x i.1)).card : ℝ) ^ (w j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj_pos : (0 : ℝ) < ((𝒜.image (fun x (i : F j) => x i.1)).card : ℝ) :=
      Nat.cast_pos.mpr (h𝒜.image _).card_pos
    rw [Real.rpow_def_of_pos hj_pos, mul_comm]
  rw [← hlhs, ← hrhs]
  exact hexp

/-- **Shearer's Projection Counting Inequality (1986):**
for any nonempty finite family `𝒜` of tuples in `∏ i : ι, α i` and any nonnegative fractional
`k`-cover `(ℱ, w)` of `ι`,
`|𝒜|^k ≤ ∏_{S ∈ ℱ} |π_S(𝒜)|^{w_S}`. -/
theorem shearer_projection_counting {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, DecidableEq (α i)]
    (𝒜 : Finset ((i : ι) → α i)) (h𝒜 : 𝒜.Nonempty)
    (ℱ : Finset (Finset ι)) (w : Finset ι → ℝ) (k : ℝ)
    (hw : ∀ S ∈ ℱ, 0 ≤ w S)
    (hcov : ∀ i : ι, k ≤ ∑ S ∈ ℱ, if i ∈ S then w S else 0) :
    ((𝒜.card : ℝ) ^ k) ≤
      ∏ S ∈ ℱ, ((𝒜.image (fun x (i : S) => x i.1)).card : ℝ) ^ (w S) := by
  have h := shearer_projection_counting_indexed (J := {S : Finset ι // S ∈ ℱ})
    𝒜 h𝒜 (fun S => S.1) (fun S => w S.1) k (fun S => hw S.1 S.2) (fun i => by
      have hi := hcov i
      rwa [← Finset.sum_coe_sort ℱ (fun S => if i ∈ S then w S else 0)] at hi)
  rwa [Finset.prod_coe_sort ℱ
    (fun S => ((𝒜.image (fun x (i : S) => x i.1)).card : ℝ) ^ (w S))] at h

/-- **Loomis–Whitney Inequality (1949):**
for `2 ≤ |ι|` and any finite family `𝒜` of tuples in `∏ i : ι, α i` (over arbitrary coordinate
types `α i`),
`|𝒜|^{|ι| - 1} ≤ ∏_{i : ι} |π_{ι \ {i}}(𝒜)|`. -/
theorem loomis_whitney {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, DecidableEq (α i)]
    (hcard : 2 ≤ Fintype.card ι)
    (𝒜 : Finset ((i : ι) → α i)) :
    ((𝒜.card : ℝ) ^ (Fintype.card ι - 1)) ≤
      ∏ i : ι, ((𝒜.image (fun x (j : {j : ι // j ≠ i}) => x j.1)).card : ℝ) := by
  by_cases h𝒜 : 𝒜.Nonempty
  · have hcov : ∀ j : ι, ((Fintype.card ι - 1 : ℕ) : ℝ) ≤
        ∑ i : ι, if j ∈ Finset.univ.erase i then (1 : ℝ) else 0 := by
      intro j
      have hsum : (∑ i : ι, if j ∈ Finset.univ.erase i then (1 : ℝ) else 0) =
          ((Finset.univ.erase j).card : ℝ) := by
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun i : ι => j ∈ Finset.univ.erase i) =
            Finset.univ.erase j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          exact ne_comm
        rw [hfilt]
        simp
      rw [hsum, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    have hcount := shearer_projection_counting_indexed 𝒜 h𝒜
      (fun i : ι => Finset.univ.erase i) (fun _ => (1 : ℝ)) ((Fintype.card ι - 1 : ℕ) : ℝ)
      (fun _ => zero_le_one) hcov
    rw [Real.rpow_natCast] at hcount
    refine le_trans hcount (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
    rw [Real.rpow_one]
    congr 1
    -- Bijection between projections onto `Finset.univ.erase i` and `{j : ι // j ≠ i}`.
    let φ : ((j : (Finset.univ.erase i : Finset ι)) → α j.1) →
        ((j : {j : ι // j ≠ i}) → α j.1) :=
      fun f j => f ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro f g hfg
      funext ⟨j, hj⟩
      have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
      exact congrFun hfg ⟨j, hjne⟩
    have himg : (𝒜.image (fun x (j : (Finset.univ.erase i : Finset ι)) => x j.1)).image φ =
        𝒜.image (fun x (j : {j : ι // j ≠ i}) => x j.1) := by
      ext y
      simp only [Finset.mem_image, φ]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨fun j => x j.1, ⟨x, hx, rfl⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hφ_inj]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h𝒜, Finset.card_empty, Nat.cast_zero,
      zero_pow (by omega : Fintype.card ι - 1 ≠ 0)]
    exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

end FiniteShannonEntropy

/-! ## Section 4: Shearer & Symmetric LLL Acyclic `k`-Coloring, Fractional Dichromatic Bound, & Coverage Floor -/

section AcyclicColoringLLL

open scoped Classical
open DATG.Core.Coverage
open DATG.Core.GaloisResidual

/-- Uniform probability space on all `k`-colorings `χ : V → Fin k` (`1 ≤ k`). -/
noncomputable def uniformColorProb (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) [NeZero k] :
    ProbSpace (V → Fin k) :=
  DATG.Core.DPCG.Simplex.uniform

/-- Event that a coloring `χ : V → Fin k` is monochromatic on a vertex subset `C`. -/
noncomputable def monoEvent {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (C : Finset V) :
    Finset (V → Fin k) :=
  Finset.univ.filter fun χ => ∃ c : Fin k, ∀ v ∈ C, χ v = c

lemma mem_monoEvent {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {C : Finset V}
    {χ : V → Fin k} :
    χ ∈ monoEvent k C ↔ ∃ c : Fin k, ∀ v ∈ C, χ v = c := by
  simp [monoEvent]

/-- Exact monochromatic probability under uniform random `k`-coloring:
for every nonempty `C ⊆ V`, `P(monoEvent k C) = 1 / k^{|C| - 1}`. -/
theorem prob_monoEvent {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]
    {C : Finset V} (hC : C.Nonempty) :
    prob (uniformColorProb V k) (monoEvent k C) = 1 / (k : ℝ) ^ (C.card - 1) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hC
  let e : {χ : V → Fin k // χ ∈ monoEvent k C} ≃ Fin k × ({v : V // v ∉ C} → Fin k) :=
    { toFun := fun χ => (χ.1 v₀, fun v => χ.1 v.1)
      invFun := fun p =>
        ⟨fun v => if hv : v ∈ C then p.1 else p.2 ⟨v, hv⟩,
          mem_monoEvent.mpr ⟨p.1, fun v hv => by simp [hv]⟩⟩
      left_inv := fun ⟨χ, hχ⟩ => by
        apply Subtype.ext
        funext v
        obtain ⟨c, hc⟩ := mem_monoEvent.mp hχ
        have hc0 : χ v₀ = c := hc v₀ hv₀
        by_cases hv : v ∈ C
        · simp [hv, hc v hv, hc0]
        · simp [hv]
      right_inv := fun ⟨c, g⟩ => by
        apply Prod.ext
        · simp [hv₀]
        · funext ⟨v, hv⟩
          simp [hv] }
  have hcard_mono : (monoEvent k C).card = k * k ^ (Fintype.card V - C.card) := by
    have h1 : (monoEvent k C).card = Fintype.card {χ : V → Fin k // χ ∈ monoEvent k C} :=
      (Fintype.card_coe (monoEvent k C)).symm
    rw [h1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin]
    congr 2
    have hfilt : (Finset.univ.filter fun v : V => v ∉ C) = Finset.univ \ C := by
      ext v; simp
    calc Fintype.card {v : V // v ∉ C}
        = (Finset.univ.filter fun v : V => v ∉ C).card := Fintype.card_subtype _
      _ = (Finset.univ \ C).card := by rw [hfilt]
      _ = Fintype.card V - C.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
  have hcard_univ : Fintype.card (V → Fin k) = k ^ Fintype.card V := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hC_le : C.card ≤ Fintype.card V := Finset.card_le_univ C
  have hpow_split : (k : ℝ) ^ Fintype.card V =
      (k : ℝ) ^ (C.card - 1) * ((k : ℝ) * (k : ℝ) ^ (Fintype.card V - C.card)) := by
    have hexp : Fintype.card V = (C.card - 1) + (1 + (Fintype.card V - C.card)) := by omega
    conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have hprob_eq : prob (uniformColorProb V k) (monoEvent k C) =
      ((monoEvent k C).card : ℝ) / (Fintype.card (V → Fin k) : ℝ) := by
    unfold prob uniformColorProb
    simp only [DATG.Core.DPCG.Simplex.uniform_apply, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hprob_eq, hcard_mono, hcard_univ]
  push_cast
  rw [hpow_split]
  have hne1 : (k : ℝ) ^ (C.card - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hk_pos)
  have hne2 : (k : ℝ) * (k : ℝ) ^ (Fintype.card V - C.card) ≠ 0 :=
    mul_ne_zero (ne_of_gt hk_pos) (pow_ne_zero _ (ne_of_gt hk_pos))
  field_simp [hne1, hne2]

/-- Overlap dependency graph of a family of vertex subsets `supp : I → Finset V`:
two distinct indices are adjacent iff their supports intersect. -/
def overlapDepGraph {V I : Type*} [DecidableEq V] (supp : I → Finset V) : DepGraph I where
  dep i j := i ≠ j ∧ ¬ Disjoint (supp i) (supp j)
  irrefl _ h := h.1 rfl
  symm h := ⟨h.1.symm, fun hd => h.2 hd.symm⟩

/-- Monochromatic events on coordinate-disjoint subsets are mutually independent under the
uniform product coloring measure `uniformColorProb V k`. -/
theorem monoEvent_mutuallyIndep {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] {k : ℕ} [NeZero k] (supp : I → Finset V) :
    IsMutuallyIndepOfDep (uniformColorProb V k) (overlapDepGraph supp)
      (fun i => monoEvent k (supp i)) := by
  classical
  intro i T σ hdisj
  let U : Finset V := supp i
  let A : I → Finset (V → Fin k) := fun j => monoEvent k (supp j)
  -- Coordinate split `V = U ⊔ Uᶜ`.
  let e : (V → Fin k) ≃ ({v : V // v ∈ U} → Fin k) × ({v : V // v ∉ U} → Fin k) :=
    { toFun := fun χ => (fun v => χ v.1, fun v => χ v.1)
      invFun := fun p v => if hv : v ∈ U then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
      left_inv := fun χ => by
        funext v; by_cases hv : v ∈ U <;> simp [hv]
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext <;> funext ⟨v, hv⟩ <;> simp [hv] }
  let E₁ : Finset ({v : V // v ∈ U} → Fin k) :=
    Finset.univ.filter fun f => ∃ c : Fin k, ∀ v : {v : V // v ∈ U}, f v = c
  let E₂ : Finset ({v : V // v ∉ U} → Fin k) :=
    Finset.univ.filter fun g =>
      ∀ j, (hj : j ∈ T) →
        let onJ : Prop := ∃ c : Fin k, ∀ v : V, (hv : v ∈ supp j) →
          g ⟨v, by
            have hj_not : j ∉ insert i ((overlapDepGraph supp).depNbrs i) :=
              Finset.disjoint_left.mp hdisj hj
            have hji : j ≠ i := fun h => hj_not (Finset.mem_insert.mpr (Or.inl h))
            have hnotN : j ∉ (overlapDepGraph supp).depNbrs i :=
              fun h => hj_not (Finset.mem_insert.mpr (Or.inr h))
            rw [DepGraph.mem_depNbrs] at hnotN
            have hdj : Disjoint U (supp j) := by
              by_contra hnd
              exact hnotN ⟨hji.symm, hnd⟩
            exact Finset.disjoint_right.mp hdj hv⟩ = c
        if σ j then onJ else ¬ onJ
  have hmem_Ai : ∀ χ : V → Fin k, χ ∈ A i ↔ (e χ).1 ∈ E₁ := by
    intro χ
    simp only [A, U, E₁, e, mem_monoEvent, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_fn_mk]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, fun v => hc v.1 v.2⟩
    · rintro ⟨c, hc⟩; exact ⟨c, fun v hv => hc ⟨v, hv⟩⟩
  have hmem_ET : ∀ χ : V → Fin k, χ ∈ eventChoice A T σ ↔ (e χ).2 ∈ E₂ := by
    intro χ
    simp only [mem_eventChoice, E₂, e, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_fn_mk]
    refine forall₂_congr fun j hj => ?_
    have hiff : χ ∈ A j ↔ ∃ c : Fin k, ∀ v : V, v ∈ supp j → χ v = c := by
      simp [A, mem_monoEvent]
    cases σ j <;> simp [hiff]
  have hcard_eq : ∀ (S : Finset (V → Fin k)) (P : Finset (({v : V // v ∈ U} → Fin k) ×
      ({v : V // v ∉ U} → Fin k))),
      (∀ χ : V → Fin k, χ ∈ S ↔ e χ ∈ P) → S.card = P.card := by
    intro S P hSP
    refine Finset.card_bij (fun χ _ => e χ) (fun χ hχ => (hSP χ).mp hχ)
      (fun _ _ _ _ h => e.injective h) (fun p hp => ⟨e.symm p, (hSP (e.symm p)).mpr (by simpa using hp),
        e.apply_symm_apply p⟩)
  have hcard_Ai : (A i).card = E₁.card * Fintype.card ({v : V // v ∉ U} → Fin k) := by
    rw [hcard_eq (A i) (E₁ ×ˢ Finset.univ) (fun χ => by simp [hmem_Ai]),
      Finset.card_product, Finset.card_univ]
  have hcard_ET : (eventChoice A T σ).card =
      Fintype.card ({v : V // v ∈ U} → Fin k) * E₂.card := by
    rw [hcard_eq (eventChoice A T σ) (Finset.univ ×ˢ E₂) (fun χ => by simp [hmem_ET]),
      Finset.card_product, Finset.card_univ]
  have hcard_inter : (A i ∩ eventChoice A T σ).card = E₁.card * E₂.card := by
    rw [hcard_eq (A i ∩ eventChoice A T σ) (E₁ ×ˢ E₂) (fun χ => by
      simp [Finset.mem_inter, hmem_Ai, hmem_ET]), Finset.card_product]
  have hcard_tot : Fintype.card (V → Fin k) =
      Fintype.card ({v : V // v ∈ U} → Fin k) * Fintype.card ({v : V // v ∉ U} → Fin k) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hprob_card : ∀ S : Finset (V → Fin k),
      prob (uniformColorProb V k) S = (S.card : ℝ) / (Fintype.card (V → Fin k) : ℝ) := by
    intro S
    unfold prob uniformColorProb
    simp only [DATG.Core.DPCG.Simplex.uniform_apply, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hprob_card, hprob_card, hprob_card, hcard_inter, hcard_Ai, hcard_ET, hcard_tot]
  have hpos1 : (0 : ℝ) < (Fintype.card ({v : V // v ∈ U} → Fin k) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hpos2 : (0 : ℝ) < (Fintype.card ({v : V // v ∉ U} → Fin k) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  push_cast
  field_simp [ne_of_gt hpos1, ne_of_gt hpos2]

/-- Lopsided dependency certificate for monochromatic hyperedge events under uniform `k`-coloring. -/
theorem monoEvent_lopsidedDep {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] {k : ℕ} [NeZero k]
    (supp : I → Finset V) (hne : ∀ i : I, (supp i).Nonempty)
    {p : I → ℝ} (hp : ∀ i : I, 1 / (k : ℝ) ^ ((supp i).card - 1) ≤ p i) :
    IsLopsidedDep (uniformColorProb V k) (overlapDepGraph supp)
      (fun i => monoEvent k (supp i)) p := by
  refine isLopsidedDep_of_mutuallyIndep (monoEvent_mutuallyIndep supp) fun i => ?_
  rw [prob_monoEvent (hne i)]
  exact hp i

/-- **Shearer Hypergraph Coloring Theorem:**
If a finite hypergraph `(V, supp)` and weight vector `p : I → ℝ` satisfy
`1 / k^{|supp i| - 1} ≤ p i` and `0 < indepPoly (overlapDepGraph supp) p S` for all `S`,
then there exists a proper `k`-coloring `χ : V → Fin k` with no monochromatic hyperedge. -/
theorem shearer_hypergraph_coloring {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] {k : ℕ} (hk : 1 ≤ k)
    (supp : I → Finset V) (hne : ∀ i : I, (supp i).Nonempty)
    {p : I → ℝ} (hp_nn : ∀ i : I, 0 ≤ p i)
    (hp : ∀ i : I, 1 / (k : ℝ) ^ ((supp i).card - 1) ≤ p i)
    (hpos : ∀ S : Finset I, 0 < indepPoly (overlapDepGraph supp) p S) :
    ∃ χ : V → Fin k, ∀ i : I, ¬ ∃ c : Fin k, ∀ v ∈ supp i, χ v = c := by
  have : NeZero k := ⟨by omega⟩
  have hdep := monoEvent_lopsidedDep (k := k) supp hne hp
  obtain ⟨_, _, χ, _, hχ⟩ := shearer_lll_sufficiency hp_nn hdep hpos
  exact ⟨χ, fun i hmono => hχ i (mem_monoEvent.mpr hmono)⟩

/-- **Sharp Symmetric LLL Hypergraph Coloring Theorem (`d ≥ 1`):**
If every hyperedge has size `≥ m` and intersects at most `d` other hyperedges, and
`1 / k^{m - 1} ≤ (1 - 1 / (d + 1))^d / (d + 1)`, then a proper `k`-coloring exists. -/
theorem symmetric_lll_hypergraph_coloring {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] {k m d : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (supp : I → Finset V) (hsize : ∀ i : I, m ≤ (supp i).card)
    (hdeg : ∀ i : I, ((overlapDepGraph supp).depNbrs i).card ≤ d)
    (hbound : 1 / (k : ℝ) ^ (m - 1) ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d / ((d : ℝ) + 1)) :
    ∃ χ : V → Fin k, ∀ i : I, ¬ ∃ c : Fin k, ∀ v ∈ supp i, χ v = c := by
  have : NeZero k := ⟨by omega⟩
  have hne : ∀ i : I, (supp i).Nonempty := fun i => Finset.card_pos.mp (lt_of_lt_of_le hm (hsize i))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  let p₀ : ℝ := 1 / (k : ℝ) ^ (m - 1)
  have hle : ∀ i : I, 1 / (k : ℝ) ^ ((supp i).card - 1) ≤ p₀ := fun i => by
    have hpow : (k : ℝ) ^ (m - 1) ≤ (k : ℝ) ^ ((supp i).card - 1) :=
      pow_le_pow_right₀ hk1 (Nat.sub_le_sub_right (hsize i) 1)
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hdep := monoEvent_lopsidedDep (k := k) supp hne hle
  obtain ⟨_, χ, _, hχ⟩ := symmetric_lll hd hdep (fun _ => le_rfl) hdeg hbound
  exact ⟨χ, fun i hmono => hχ i (mem_monoEvent.mpr hmono)⟩

/-- **Exponential Symmetric LLL Hypergraph Coloring Theorem (all `d : ℕ`):**
If every hyperedge has size `≥ m` and intersects at most `d` other hyperedges, and
`e · (1 / k^{m - 1}) · (d + 1) ≤ 1`, then a proper `k`-coloring exists. -/
theorem symmetric_lll_exp_hypergraph_coloring {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] {k m d : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (supp : I → Finset V) (hsize : ∀ i : I, m ≤ (supp i).card)
    (hdeg : ∀ i : I, ((overlapDepGraph supp).depNbrs i).card ≤ d)
    (hbound : Real.exp 1 * (1 / (k : ℝ) ^ (m - 1)) * ((d : ℝ) + 1) ≤ 1) :
    ∃ χ : V → Fin k, ∀ i : I, ¬ ∃ c : Fin k, ∀ v ∈ supp i, χ v = c := by
  have : NeZero k := ⟨by omega⟩
  have hne : ∀ i : I, (supp i).Nonempty := fun i => Finset.card_pos.mp (lt_of_lt_of_le hm (hsize i))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  let p₀ : ℝ := 1 / (k : ℝ) ^ (m - 1)
  have hle : ∀ i : I, 1 / (k : ℝ) ^ ((supp i).card - 1) ≤ p₀ := fun i => by
    have hpow : (k : ℝ) ^ (m - 1) ≤ (k : ℝ) ^ ((supp i).card - 1) :=
      pow_le_pow_right₀ hk1 (Nat.sub_le_sub_right (hsize i) 1)
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hdep := monoEvent_lopsidedDep (k := k) supp hne hle
  obtain ⟨_, χ, _, hχ⟩ := symmetric_lll_exp hdep (fun _ => le_rfl) hdeg hbound
  exact ⟨χ, fun i hmono => hχ i (mem_monoEvent.mpr hmono)⟩

/-! ### Minimal Directed Cycle Supports & Acyclic `k`-Colorings -/

/-- A proper acyclic `k`-coloring of a finite digraph `D`: every color class induces an acyclic
subdigraph (`IsAcyclicOn D`). -/
def IsAcyclicColoring {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {k : ℕ} (χ : V → Fin k) : Prop :=
  ∀ c : Fin k, IsAcyclicOn D (Finset.univ.filter fun v => χ v = c)

/-- Inclusion-minimal cyclic vertex subset (vertex set of an induced directed cycle). -/
def IsCycleSupport {V : Type*} [DecidableEq V] (D : Digraph V) (C : Finset V) : Prop :=
  C.Nonempty ∧ ¬ IsAcyclicOn D C ∧ ∀ C' : Finset V, C' ⊂ C → IsAcyclicOn D C'

/-- Finset of all minimal directed cycle supports of `D`. -/
noncomputable def cycleSupports {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) : Finset (Finset V) :=
  Finset.univ.filter (IsCycleSupport D)

/-- Subtype of minimal directed cycle supports of `D`. -/
abbrev CycleSupport {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :=
  {C : Finset V // C ∈ cycleSupports D}

/-- Cycle-overlap dependency graph on `CycleSupport D`: two distinct minimal directed cycles
are dependent iff they share at least one vertex. -/
noncomputable def cycleDepGraph {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) : DepGraph (CycleSupport D) :=
  overlapDepGraph Subtype.val

/-- If a `k`-coloring makes no minimal directed cycle support monochromatic, then every color
class is acyclic (`IsAcyclicColoring D χ`). -/
theorem isAcyclicColoring_of_no_mono_cycleSupports {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {k : ℕ} {χ : V → Fin k}
    (hno : ∀ C : CycleSupport D, ¬ ∃ c : Fin k, ∀ v ∈ C.1, χ v = c) :
    IsAcyclicColoring D χ := by
  classical
  intro c
  let S : Finset V := Finset.univ.filter fun v => χ v = c
  by_contra hnot
  let bad : Finset (Finset V) := S.powerset.filter fun C => ¬ IsAcyclicOn D C
  have hbad_ne : bad.Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hnot⟩⟩
  obtain ⟨C, hCmem, hCmin⟩ := Finset.exists_min_image bad Finset.card hbad_ne
  have hCS : C ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hCmem).1
  have hCnot : ¬ IsAcyclicOn D C := (Finset.mem_filter.mp hCmem).2
  have hCne : C.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    apply hCnot
    intro v hv
    exact (Finset.notMem_empty v hv).elim
  have hCsupp : IsCycleSupport D C := by
    refine ⟨hCne, hCnot, fun C' hC' => ?_⟩
    by_contra hC'not
    have hC'mem : C' ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hC'.subset.trans hCS), hC'not⟩
    have hle := hCmin C' hC'mem
    exact (not_lt_of_ge hle) (Finset.card_lt_card hC')
  have hC_in : C ∈ cycleSupports D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCsupp⟩
  exact hno ⟨C, hC_in⟩ ⟨c, fun v hv => (Finset.mem_filter.mp (hCS hv)).2⟩

/-- In a `QFree(q)` digraph, every minimal directed cycle support has at least `q + 1` vertices
(and in any loopless digraph, at least `2` vertices). -/
theorem min_card_cycleSupport_of_qFree {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : QFree D q) {C : Finset V} (hC : IsCycleSupport D C) :
    q + 1 ≤ C.card := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧ ∃ v ∈ C, ReachInOn D C m v v := by
    have hnot := hC.2.1
    unfold IsAcyclicOn at hnot
    push Not at hnot
    obtain ⟨v, hv, m, hm, hr⟩ := hnot
    exact ⟨m, hm, v, hv, hr⟩
  let m0 := Nat.find hex
  have hm0_spec : 1 ≤ m0 ∧ ∃ v ∈ C, ReachInOn D C m0 v v := Nat.find_spec hex
  have hm0_min : ∀ m : ℕ, m < m0 → ¬ (1 ≤ m ∧ ∃ v ∈ C, ReachInOn D C m v v) :=
    fun m hm => Nat.find_min hex hm
  have hrec_to_reach : ∀ m : ℕ, ∀ a b : V, ReachInOn D C m a b → ReachIn D m a b := by
    intro m
    induction m with
    | zero => intro a b h; exact h.2
    | succ m ih =>
      intro a b ⟨_, w, haw, hwb⟩
      exact ⟨w, haw, ih w b hwb⟩
  have hm0_ge : q + 1 ≤ m0 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨v, _, hr⟩ := hm0_spec.2
    exact hq m0 hm0_spec.1 (by omega) ⟨v, hrec_to_reach m0 v v hr⟩
  obtain ⟨v₀, hv₀C, hcyc0⟩ := hm0_spec.2
  have hwalk_fn : ∀ m : ℕ, ∀ a b : V, ReachInOn D C m a b →
      ∃ f : ℕ → V, f 0 = a ∧ f m = b ∧ (∀ i ≤ m, f i ∈ C) ∧
        ∀ i < m, D.adj (f i) (f (i + 1)) := by
    intro m
    induction m with
    | zero =>
      intro a b ⟨ha, hab⟩
      exact ⟨fun _ => a, rfl, hab, fun _ _ => ha, fun _ hi => by omega⟩
    | succ m ih =>
      intro a b ⟨ha, w, haw, hwb⟩
      obtain ⟨g, hg0, hgm, hgC, hgst⟩ := ih w b hwb
      refine ⟨fun i => if i = 0 then a else g (i - 1), by simp, by simp [hgm], ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa using ha
        | succ i' => simpa using hgC i' (by omega)
      · intro i hi
        cases i with
        | zero => simpa [hg0] using haw
        | succ i' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          exact hgst i' (by omega)
  obtain ⟨f, hf0, hfm0, hfC, hfst⟩ := hwalk_fn m0 v₀ v₀ hcyc0
  have hreach_seg : ∀ i j : ℕ, i ≤ j → j ≤ m0 → ReachInOn D C (j - i) (f i) (f j) := by
    intro i j hij hjm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => exact ⟨hfC i (by omega), rfl⟩
    | succ d ih =>
      have hsub := ih (by omega) (by omega)
      have hstep : ∀ k : ℕ, ∀ a b c : V,
          ReachInOn D C k a b → b ∈ C → c ∈ C → D.adj b c → ReachInOn D C (k + 1) a c := by
        intro k
        induction k with
        | zero =>
          intro a b c ⟨ha, rfl⟩ _ hc hbc
          exact ⟨ha, c, hbc, hc, rfl⟩
        | succ k ihk =>
          intro a b c ⟨ha, w, haw, hwb⟩ hb hc hbc
          exact ⟨ha, w, haw, ihk w b c hwb hb hc hbc⟩
      exact hstep d (f i) (f (i + d)) (f (i + d + 1)) hsub
        (hfC (i + d) (by omega)) (hfC (i + d + 1) (by omega)) (hfst (i + d) (by omega))
  have hfinj : Function.Injective (fun i : Fin m0 => (⟨f i.val, hfC i.val (le_of_lt i.isLt)⟩ : {v : V // v ∈ C})) := by
    intro i j hij
    have hval : f i.val = f j.val := congrArg Subtype.val hij
    by_contra hne
    have hlt_or := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    obtain ⟨a, b, hab, hfab⟩ : ∃ a b : Fin m0, a.val < b.val ∧ f a.val = f b.val :=
      hlt_or.elim (fun h => ⟨i, j, h, hval⟩) (fun h => ⟨j, i, h, hval.symm⟩)
    have hshort := hreach_seg a.val b.val (le_of_lt hab) (le_of_lt b.isLt)
    rw [hfab] at hshort
    exact hm0_min (b.val - a.val) (by omega) ⟨by omega, f b.val, hfC b.val (le_of_lt b.isLt), hshort⟩
  have hm0_le : m0 ≤ C.card := by
    simpa using Fintype.card_le_of_injective _ hfinj
  omega

/-- **Shearer Acyclic `k`-Coloring Theorem:**
If the cycle-overlap dependency graph `cycleDepGraph D` and weight vector `p` satisfy
`1 / k^{|C| - 1} ≤ p C` and `0 < indepPoly (cycleDepGraph D) p S` for all `S`, then `D` admits
an acyclic `k`-coloring. -/
theorem shearer_acyclic_kColoring {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {k : ℕ} (hk : 1 ≤ k)
    {p : CycleSupport D → ℝ} (hp_nn : ∀ C, 0 ≤ p C)
    (hp : ∀ C : CycleSupport D, 1 / (k : ℝ) ^ (C.1.card - 1) ≤ p C)
    (hpos : ∀ S : Finset (CycleSupport D), 0 < indepPoly (cycleDepGraph D) p S) :
    ∃ χ : V → Fin k, IsAcyclicColoring D χ := by
  have hne : ∀ C : CycleSupport D, C.1.Nonempty := fun C => (Finset.mem_filter.mp C.2).2.1
  obtain ⟨χ, hχ⟩ := shearer_hypergraph_coloring hk (Subtype.val : CycleSupport D → Finset V)
    hne hp_nn hp hpos
  exact ⟨χ, isAcyclicColoring_of_no_mono_cycleSupports hχ⟩

/-- **Sharp Symmetric LLL Acyclic `k`-Coloring Theorem (`d ≥ 1`):**
If every minimal directed cycle of `D` has length `≥ m ≥ 1`, shares vertices with at most `d ≥ 1`
other minimal directed cycles, and `1 / k^{m - 1} ≤ (1 - 1 / (d + 1))^d / (d + 1)`, then `D`
admits an acyclic `k`-coloring. -/
theorem symmetric_lll_acyclic_kColoring {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {k m d : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hsize : ∀ C : CycleSupport D, m ≤ C.1.card)
    (hdeg : ∀ C : CycleSupport D, ((cycleDepGraph D).depNbrs C).card ≤ d)
    (hbound : 1 / (k : ℝ) ^ (m - 1) ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d / ((d : ℝ) + 1)) :
    ∃ χ : V → Fin k, IsAcyclicColoring D χ := by
  obtain ⟨χ, hχ⟩ := symmetric_lll_hypergraph_coloring hk hm hd
    (Subtype.val : CycleSupport D → Finset V) hsize hdeg hbound
  exact ⟨χ, isAcyclicColoring_of_no_mono_cycleSupports hχ⟩

/-- **Exponential Symmetric LLL Acyclic `k`-Coloring Theorem (all `d : ℕ`):**
If every minimal directed cycle of `D` has length `≥ m ≥ 1`, shares vertices with at most `d`
other minimal directed cycles, and `e · (1 / k^{m - 1}) · (d + 1) ≤ 1`, then `D` admits an
acyclic `k`-coloring. -/
theorem symmetric_lll_exp_acyclic_kColoring {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {k m d : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hsize : ∀ C : CycleSupport D, m ≤ C.1.card)
    (hdeg : ∀ C : CycleSupport D, ((cycleDepGraph D).depNbrs C).card ≤ d)
    (hbound : Real.exp 1 * (1 / (k : ℝ) ^ (m - 1)) * ((d : ℝ) + 1) ≤ 1) :
    ∃ χ : V → Fin k, IsAcyclicColoring D χ := by
  obtain ⟨χ, hχ⟩ := symmetric_lll_exp_hypergraph_coloring hk hm
    (Subtype.val : CycleSupport D → Finset V) hsize hdeg hbound
  exact ⟨χ, isAcyclicColoring_of_no_mono_cycleSupports hχ⟩

/-- **Girth-Specialized Symmetric LLL Acyclic `k`-Coloring (`QFree D q`):**
If `D` is `QFree(q)` (every directed cycle has length `≥ q + 1`), every minimal directed cycle
overlaps at most `d` others, and `e · (d + 1) ≤ k^q`, then `D` admits an acyclic `k`-coloring. -/
theorem symmetric_lll_exp_acyclic_kColoring_of_qFree {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {k q d : ℕ} (hk : 1 ≤ k) (hq : QFree D q)
    (hdeg : ∀ C : CycleSupport D, ((cycleDepGraph D).depNbrs C).card ≤ d)
    (hbound : Real.exp 1 * ((d : ℝ) + 1) ≤ (k : ℝ) ^ q) :
    ∃ χ : V → Fin k, IsAcyclicColoring D χ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ q := pow_pos (Nat.cast_pos.mpr hk) q
  have hbound' : Real.exp 1 * (1 / (k : ℝ) ^ ((q + 1) - 1)) * ((d : ℝ) + 1) ≤ 1 := by
    rw [Nat.add_sub_cancel]
    have hrew : Real.exp 1 * (1 / (k : ℝ) ^ q) * ((d : ℝ) + 1) =
        (Real.exp 1 * ((d : ℝ) + 1)) / (k : ℝ) ^ q := by ring
    rw [hrew, div_le_one hk_pos]
    exact hbound
  exact symmetric_lll_exp_acyclic_kColoring D hk (by omega)
    (fun C => min_card_cycleSupport_of_qFree hq (Finset.mem_filter.mp C.2).2) hdeg hbound'

/-! ### Acyclic `k`-Coloring → Fractional Dichromatic Number `vecChiF ≤ k` (`DPCG`) -/

/-- Canonical conversion from `DATG.Core.DPCG.SimpleDigraph V` to `DATG.Core.Coverage.Digraph V`. -/
def simpleToCovDigraph {V : Type*} (D : DATG.Core.DPCG.SimpleDigraph V) : Digraph V where
  adj := D.adj
  loopless := D.loopless

lemma isAcyclicOn_iff_dpcg_induce_isAcyclic {V : Type*} [DecidableEq V]
    (D : DATG.Core.DPCG.SimpleDigraph V) (S : Finset V) :
    IsAcyclicOn (simpleToCovDigraph D) S ↔ (D.induce S).IsAcyclic := by
  have hreach : ∀ m : ℕ, ∀ u v : {x : V // x ∈ S},
      (D.induce S).ReachIn m u v ↔ ReachInOn (simpleToCovDigraph D) S m u.1 v.1 := by
    intro m
    induction m with
    | zero =>
      intro u v
      simp only [DATG.Core.DPCG.SimpleDigraph.ReachIn, ReachInOn, u.2, true_and]
      exact ⟨congrArg Subtype.val, Subtype.ext⟩
    | succ m ih =>
      intro u v
      simp only [DATG.Core.DPCG.SimpleDigraph.ReachIn, ReachInOn, u.2, true_and]
      constructor
      · rintro ⟨w, huw, hwv⟩
        exact ⟨w.1, huw, (ih w v).mp hwv⟩
      · rintro ⟨w, huw, hwv⟩
        have hwS : w ∈ S := by
          cases m with
          | zero => exact hwv.1
          | succ _ => exact hwv.1
        exact ⟨⟨w, hwS⟩, huw, (ih ⟨w, hwS⟩ v).mpr hwv⟩
  constructor
  · intro hacyc k hk ⟨u, hwalk⟩
    exact hacyc u.1 u.2 k hk ((hreach k u u).mp hwalk)
  · intro hacyc v hv k hk hwalk
    exact hacyc k hk ⟨⟨v, hv⟩, (hreach k ⟨v, hv⟩ ⟨v, hv⟩).mpr hwalk⟩

/-- **Acyclic `k`-Coloring Bounds Fractional Dichromatic Number:**
Every acyclic `k`-coloring of `D : DPCG.SimpleDigraph V` certifies `vecChiF D ≤ k`. -/
theorem vecChiF_le_of_acyclic_kColoring {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : DATG.Core.DPCG.SimpleDigraph V) [Fintype (DATG.Core.DPCG.AcyclicSet D)]
    {k : ℕ} {χ : V → Fin k}
    (hχ : IsAcyclicColoring (simpleToCovDigraph D) χ) :
    DATG.Core.DPCG.vecChiF D ≤ (k : ℝ) := by
  classical
  let colorClass : Fin k → Finset V := fun c => Finset.univ.filter fun v => χ v = c
  let x : DATG.Core.DPCG.AcyclicSet D → ℝ :=
    fun U => ((Finset.univ.filter fun c : Fin k => colorClass c = U.1).card : ℝ)
  have hx_nn : ∀ U : DATG.Core.DPCG.AcyclicSet D, 0 ≤ x U := fun _ => Nat.cast_nonneg _
  have hx_cov : DATG.Core.DPCG.IsCover (DATG.Core.DPCG.acyclicCoverMatrix D) x := by
    refine ⟨hx_nn, fun v => ?_⟩
    let c₀ : Fin k := χ v
    have hne : (colorClass c₀).Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hacyc : (D.induce (colorClass c₀)).IsAcyclic :=
      (isAcyclicOn_iff_dpcg_induce_isAcyclic D (colorClass c₀)).mp (hχ c₀)
    let U₀ : DATG.Core.DPCG.AcyclicSet D := ⟨colorClass c₀, hne, hacyc⟩
    have hvU₀ : v ∈ U₀.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hcard_pos : 1 ≤ (Finset.univ.filter fun c : Fin k => colorClass c = U₀.1).card :=
      Finset.card_pos.mpr ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hterm : (1 : ℝ) ≤ DATG.Core.DPCG.acyclicCoverMatrix D v U₀ * x U₀ := by
      simp only [DATG.Core.DPCG.acyclicCoverMatrix, hvU₀, ↓reduceIte, one_mul, x]
      exact_mod_cast hcard_pos
    exact le_trans hterm (Finset.single_le_sum
      (fun U _ => mul_nonneg (DATG.Core.DPCG.acyclicCoverMatrix_nonneg D v U) (hx_nn U))
      (Finset.mem_univ U₀))
  have hx_sum_le : ∑ U : DATG.Core.DPCG.AcyclicSet D, x U ≤ (k : ℝ) := by
    have hswap : ∑ U : DATG.Core.DPCG.AcyclicSet D, x U =
        ∑ c : Fin k, ∑ U : DATG.Core.DPCG.AcyclicSet D,
          (if colorClass c = U.1 then (1 : ℝ) else 0) := by
      calc ∑ U : DATG.Core.DPCG.AcyclicSet D, x U
          = ∑ U : DATG.Core.DPCG.AcyclicSet D,
              ∑ c : Fin k, (if colorClass c = U.1 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun U _ => ?_
            simp [x]
        _ = ∑ c : Fin k, ∑ U : DATG.Core.DPCG.AcyclicSet D,
              (if colorClass c = U.1 then (1 : ℝ) else 0) := Finset.sum_comm
    rw [hswap]
    calc ∑ c : Fin k, ∑ U : DATG.Core.DPCG.AcyclicSet D,
            (if colorClass c = U.1 then (1 : ℝ) else 0)
        ≤ ∑ _c : Fin k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard_le : (Finset.univ.filter fun U : DATG.Core.DPCG.AcyclicSet D =>
              colorClass c = U.1).card ≤ 1 := Finset.card_le_one.mpr fun U₁ h₁ U₂ h₂ =>
            Subtype.ext ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
          exact_mod_cast hcard_le
      _ = (k : ℝ) := by simp
  have htau_le : DATG.Core.DPCG.vecChiF D ≤ ∑ U : DATG.Core.DPCG.AcyclicSet D, x U := by
    unfold DATG.Core.DPCG.vecChiF DATG.Core.DPCG.tauStar
    refine csInf_le ⟨0, ?_⟩ ⟨x, hx_cov, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg fun U _ => hy.1 U
  exact le_trans htau_le hx_sum_le

/-- **Shearer LLL Fractional Dichromatic Bound:**
If the cycle-overlap dependency graph of `D` satisfies Shearer's criterion for `k` colors,
then `vecChiF D ≤ k`. -/
theorem shearer_vecChiF_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : DATG.Core.DPCG.SimpleDigraph V) [Fintype (DATG.Core.DPCG.AcyclicSet D)]
    {k : ℕ} (hk : 1 ≤ k)
    {p : CycleSupport (simpleToCovDigraph D) → ℝ} (hp_nn : ∀ C, 0 ≤ p C)
    (hp : ∀ C : CycleSupport (simpleToCovDigraph D), 1 / (k : ℝ) ^ (C.1.card - 1) ≤ p C)
    (hpos : ∀ S : Finset (CycleSupport (simpleToCovDigraph D)),
      0 < indepPoly (cycleDepGraph (simpleToCovDigraph D)) p S) :
    DATG.Core.DPCG.vecChiF D ≤ (k : ℝ) := by
  obtain ⟨χ, hχ⟩ := shearer_acyclic_kColoring (simpleToCovDigraph D) hk hp_nn hp hpos
  exact vecChiF_le_of_acyclic_kColoring D hχ

/-- **Symmetric LLL Fractional Dichromatic Bound (`e · (1 / k^{m - 1}) · (d + 1) ≤ 1`):**
If every minimal directed cycle of `D` has length `≥ m ≥ 1` and intersects at most `d` other
minimal directed cycles, and `e · (1 / k^{m - 1}) · (d + 1) ≤ 1`, then `vecChiF D ≤ k`. -/
theorem symmetric_lll_exp_vecChiF_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : DATG.Core.DPCG.SimpleDigraph V) [Fintype (DATG.Core.DPCG.AcyclicSet D)]
    {k m d : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hsize : ∀ C : CycleSupport (simpleToCovDigraph D), m ≤ C.1.card)
    (hdeg : ∀ C : CycleSupport (simpleToCovDigraph D),
      ((cycleDepGraph (simpleToCovDigraph D)).depNbrs C).card ≤ d)
    (hbound : Real.exp 1 * (1 / (k : ℝ) ^ (m - 1)) * ((d : ℝ) + 1) ≤ 1) :
    DATG.Core.DPCG.vecChiF D ≤ (k : ℝ) := by
  obtain ⟨χ, hχ⟩ := symmetric_lll_exp_acyclic_kColoring (simpleToCovDigraph D) hk hm hsize hdeg hbound
  exact vecChiF_le_of_acyclic_kColoring D hχ

/-! ### Acyclic `k`-Coloring of the Asymmetric Part → Coverage Floor `γ_cov ≥ 1 / k` & Half-Bound -/

/-- Asymmetric subdigraph of `D`: keeps only arcs `(u, v)` without their reverse `(v, u)`. -/
def asymDigraph {V : Type*} (D : Digraph V) : Digraph V where
  adj u v := D.adj u v ∧ ¬ D.adj v u
  loopless v h := D.loopless v h.1

/-- **Asymmetric-Acyclic Kernel-Perfection Lemma:**
If the asymmetric subdigraph `asymDigraph D` is acyclic on a vertex subset `T ⊆ V`, then `T` is
hereditarily kernel-perfect in `D` (`D.IsKP T`), even in the presence of arbitrary symmetric
digons in `D`. -/
theorem isKP_of_isAcyclicOn_asym {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {T : Finset V} (hacyc : IsAcyclicOn (asymDigraph D) T) :
    D.IsKP T := by
  have hind : ∀ n : ℕ, ∀ W : Finset V, W.card = n → W ⊆ T → ∃ K : Finset V, D.IsKernelOn W K := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W hWcard hWT
      by_cases hW0 : W = ∅
      · subst hW0
        exact ⟨∅, Subset.rfl, by simp [Digraph.IsIndep], by simp⟩
      · have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW0
        have hWacyc : IsAcyclicOn (asymDigraph D) W := isAcyclicOn_subset hWT hacyc
        obtain ⟨s, hsW, hs_sink⟩ := exists_sink_of_acyclicOn hWne hWacyc
        let W' : Finset V := W \ D.closedIn {s}
        have hW'_sub : W' ⊆ W := Finset.sdiff_subset
        have hs_notW' : s ∉ W' := fun h =>
          (Finset.mem_sdiff.mp h).2 (D.mem_closedIn.mpr (Or.inl (Finset.mem_singleton_self s)))
        have hW'_lt : W'.card < n := by
          rw [← hWcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hW'_sub, fun heq =>
            hs_notW' (heq ▸ hsW)⟩)
        obtain ⟨K', hK'sub, hK'ind, hK'cov⟩ := ih W'.card hW'_lt W' rfl (hW'_sub.trans hWT)
        refine ⟨insert s K', ?_, ?_, ?_⟩
        · exact Finset.insert_subset hsW (hK'sub.trans hW'_sub)
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with hu_eq | huK'
          · rcases Finset.mem_insert.mp hv with hv_eq | hvK'
            · rw [hu_eq, hv_eq] at huv
              exact D.loopless s huv
            · rw [hu_eq] at huv
              have hvW' : v ∈ W' := hK'sub hvK'
              have hnv : ¬ D.adj v s := fun hvu =>
                (Finset.mem_sdiff.mp hvW').2 (D.mem_closedIn.mpr
                  (Or.inr ⟨s, Finset.mem_singleton_self s, hvu⟩))
              exact hs_sink v (hW'_sub hvW') ⟨huv, hnv⟩
          · rcases Finset.mem_insert.mp hv with hv_eq | hvK'
            · rw [hv_eq] at huv
              have huW' : u ∈ W' := hK'sub huK'
              exact (Finset.mem_sdiff.mp huW').2 (D.mem_closedIn.mpr
                (Or.inr ⟨s, Finset.mem_singleton_self s, huv⟩))
            · exact hK'ind u huK' v hvK' huv
        · intro v hvW
          by_cases hvcl : v ∈ D.closedIn {s}
          · exact D.closedIn_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self s K')) hvcl
          · have hvW' : v ∈ W' := Finset.mem_sdiff.mpr ⟨hvW, hvcl⟩
            exact D.closedIn_mono (Finset.subset_insert s K') (hK'cov hvW')
  intro T' hT'
  exact hind T'.card T' rfl hT'

/-- **Acyclic `k`-Coloring → Weighted Coverage Floor `HasCovGe (1 / k)`:**
If `asymDigraph D` admits an acyclic `k`-coloring (`1 ≤ k`), then `D.HasCovGe (1 / k)`. -/
theorem hasCovGe_inv_of_acyclic_kColoring_asym {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {k : ℕ} (hk : 1 ≤ k) {χ : V → Fin k}
    (hχ : IsAcyclicColoring (asymDigraph D) χ) :
    D.HasCovGe (1 / (k : ℝ)) := by
  intro f hf
  let T : Fin k → Finset V := fun c => Finset.univ.filter fun v => χ v = c
  have hexQ : ∀ c : Fin k, ∃ Q : Finset V, D.IsQuasiKernel Q ∧ T c ⊆ D.closedIn Q := fun c => by
    obtain ⟨Q, hQ, hcov, _⟩ := D.target_lemma (isKP_of_isAcyclicOn_asym (hχ c))
    exact ⟨Q, hQ, hcov⟩
  choose Q hQ_qk hQ_cov using hexQ
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨cstar, _, hcstar_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin k))
      (fun c => ∑ v ∈ D.closedIn (Q c), f v) Finset.univ_nonempty
  have hpart : ∑ v : V, f v = ∑ c : Fin k, ∑ v ∈ T c, f v := by
    symm
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) T := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_filter.mpr fun v _ h1 h2 => hne (h1.symm.trans h2)
    have hunion : (Finset.univ : Finset (Fin k)).biUnion T = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, T, Finset.mem_filter, iff_true]
      exact ⟨χ v, rfl⟩
    rw [← Finset.sum_biUnion hdisj, hunion]
  have hsum_le : ∑ v : V, f v ≤ (k : ℝ) * ∑ v ∈ D.closedIn (Q cstar), f v := by
    calc ∑ v : V, f v
        = ∑ c : Fin k, ∑ v ∈ T c, f v := hpart
      _ ≤ ∑ c : Fin k, ∑ v ∈ D.closedIn (Q c), f v :=
          Finset.sum_le_sum fun c _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (hQ_cov c) fun v _ _ => hf v
      _ ≤ ∑ _c : Fin k, ∑ v ∈ D.closedIn (Q cstar), f v :=
          Finset.sum_le_sum fun c _ => hcstar_max c (Finset.mem_univ c)
      _ = (k : ℝ) * ∑ v ∈ D.closedIn (Q cstar), f v := by simp
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨Q cstar, hQ_qk cstar, ?_⟩
  rw [one_div_mul_eq_div, div_le_iff₀ hk_pos]
  linarith

/-- **Acyclic `k`-Coloring → `1 / k ≤ γ_cov(D)`** (nonempty finite digraphs). -/
theorem inv_le_gammaCov_of_acyclic_kColoring_asym {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {D : Digraph V} {k : ℕ} (hk : 1 ≤ k) {χ : V → Fin k}
    (hχ : IsAcyclicColoring (asymDigraph D) χ) :
    1 / (k : ℝ) ≤ D.gammaCov :=
  (D.hasCovGe_iff_le_gammaCov (1 / (k : ℝ))).mp (hasCovGe_inv_of_acyclic_kColoring_asym hk hχ)

/-- **Shearer LLL Coverage Theorem (`γ_cov ≥ 1 / k`):**
If `asymDigraph D` satisfies Shearer's criterion for `k`-coloring (`1 ≤ k`), then
`D.HasCovGe (1 / k)` and `1 / k ≤ D.gammaCov`. -/
theorem shearer_gammaCov_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {k : ℕ} (hk : 1 ≤ k)
    {p : CycleSupport (asymDigraph D) → ℝ} (hp_nn : ∀ C, 0 ≤ p C)
    (hp : ∀ C : CycleSupport (asymDigraph D), 1 / (k : ℝ) ^ (C.1.card - 1) ≤ p C)
    (hpos : ∀ S : Finset (CycleSupport (asymDigraph D)),
      0 < indepPoly (cycleDepGraph (asymDigraph D)) p S) :
    D.HasCovGe (1 / (k : ℝ)) ∧ 1 / (k : ℝ) ≤ D.gammaCov := by
  obtain ⟨χ, hχ⟩ := shearer_acyclic_kColoring (asymDigraph D) hk hp_nn hp hpos
  exact ⟨hasCovGe_inv_of_acyclic_kColoring_asym hk hχ,
    inv_le_gammaCov_of_acyclic_kColoring_asym hk hχ⟩

/-- **Sharp Symmetric LLL Coverage Theorem (`γ_cov ≥ 1 / k`, `d ≥ 1`):**
If every minimal asymmetric directed cycle of `D` has length `≥ m ≥ 1`, shares vertices with at
most `d ≥ 1` others, and `1 / k^{m - 1} ≤ (1 - 1 / (d + 1))^d / (d + 1)`, then
`D.HasCovGe (1 / k)` and `1 / k ≤ D.gammaCov`. -/
theorem symmetric_lll_gammaCov_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {k m d : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hsize : ∀ C : CycleSupport (asymDigraph D), m ≤ C.1.card)
    (hdeg : ∀ C : CycleSupport (asymDigraph D),
      ((cycleDepGraph (asymDigraph D)).depNbrs C).card ≤ d)
    (hbound : 1 / (k : ℝ) ^ (m - 1) ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d / ((d : ℝ) + 1)) :
    D.HasCovGe (1 / (k : ℝ)) ∧ 1 / (k : ℝ) ≤ D.gammaCov := by
  obtain ⟨χ, hχ⟩ := symmetric_lll_acyclic_kColoring (asymDigraph D) hk hm hd hsize hdeg hbound
  exact ⟨hasCovGe_inv_of_acyclic_kColoring_asym hk hχ,
    inv_le_gammaCov_of_acyclic_kColoring_asym hk hχ⟩

/-- **Exponential Symmetric LLL Coverage Theorem (`γ_cov ≥ 1 / k`, all `d : ℕ`):**
If every minimal asymmetric directed cycle of `D` has length `≥ m ≥ 1`, shares vertices with at
most `d` others, and `e · (1 / k^{m - 1}) · (d + 1) ≤ 1`, then `D.HasCovGe (1 / k)` and
`1 / k ≤ D.gammaCov`. -/
theorem symmetric_lll_exp_gammaCov_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {k m d : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hsize : ∀ C : CycleSupport (asymDigraph D), m ≤ C.1.card)
    (hdeg : ∀ C : CycleSupport (asymDigraph D),
      ((cycleDepGraph (asymDigraph D)).depNbrs C).card ≤ d)
    (hbound : Real.exp 1 * (1 / (k : ℝ) ^ (m - 1)) * ((d : ℝ) + 1) ≤ 1) :
    D.HasCovGe (1 / (k : ℝ)) ∧ 1 / (k : ℝ) ≤ D.gammaCov := by
  obtain ⟨χ, hχ⟩ := symmetric_lll_exp_acyclic_kColoring (asymDigraph D) hk hm hsize hdeg hbound
  exact ⟨hasCovGe_inv_of_acyclic_kColoring_asym hk hχ,
    inv_le_gammaCov_of_acyclic_kColoring_asym hk hχ⟩

/-- **Shearer LLL Half-Coverage & Sink-Free Cardinality Theorem (`k = 2`):**
Under Shearer's `2`-coloring criterion on `asymDigraph D`, `D.HasCovGe (1 / 2)` and
`1 / 2 ≤ D.gammaCov`; moreover if `D.SinkFree`, then `2 * D.q2 ≤ Fintype.card V`. -/
theorem shearer_gammaCov_ge_half {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V)
    {p : CycleSupport (asymDigraph D) → ℝ} (hp_nn : ∀ C, 0 ≤ p C)
    (hp : ∀ C : CycleSupport (asymDigraph D), 1 / (2 : ℝ) ^ (C.1.card - 1) ≤ p C)
    (hpos : ∀ S : Finset (CycleSupport (asymDigraph D)),
      0 < indepPoly (cycleDepGraph (asymDigraph D)) p S) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ D.gammaCov ∧
      (D.SinkFree → 2 * D.q2 ≤ Fintype.card V) := by
  have ⟨hcov, hgam⟩ := shearer_gammaCov_ge D (k := 2) (by omega) hp_nn
    (by simpa using hp) hpos
  have hcov' : D.HasCovGe (1 / 2 : ℝ) := by simpa using hcov
  have hgam' : (1 / 2 : ℝ) ≤ D.gammaCov := by simpa using hgam
  exact ⟨hcov', hgam', fun hSF => D.sinkFree_q2_le_half_of_hasCovGe_half hSF hcov'⟩

/-- **Symmetric LLL Half-Coverage & Sink-Free Cardinality Theorem (`k = 2`):**
If every minimal asymmetric directed cycle of `D` has length `≥ m ≥ 1`, overlaps at most `d`
others, and `e · (d + 1) ≤ 2^{m - 1}`, then `D.HasCovGe (1 / 2)`, `1 / 2 ≤ D.gammaCov`, and
(when `D.SinkFree`) `2 * D.q2 ≤ Fintype.card V`. -/
theorem symmetric_lll_exp_gammaCov_ge_half {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {m d : ℕ} (hm : 1 ≤ m)
    (hsize : ∀ C : CycleSupport (asymDigraph D), m ≤ C.1.card)
    (hdeg : ∀ C : CycleSupport (asymDigraph D),
      ((cycleDepGraph (asymDigraph D)).depNbrs C).card ≤ d)
    (hbound : Real.exp 1 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ (m - 1)) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ D.gammaCov ∧
      (D.SinkFree → 2 * D.q2 ≤ Fintype.card V) := by
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  have hbound' : Real.exp 1 * (1 / ((2 : ℕ) : ℝ) ^ (m - 1)) * ((d : ℝ) + 1) ≤ 1 := by
    have hrew : Real.exp 1 * (1 / ((2 : ℕ) : ℝ) ^ (m - 1)) * ((d : ℝ) + 1) =
        (Real.exp 1 * ((d : ℝ) + 1)) / (2 : ℝ) ^ (m - 1) := by push_cast; ring
    rw [hrew, div_le_one hpos2]
    exact hbound
  have ⟨hcov, hgam⟩ := symmetric_lll_exp_gammaCov_ge D (k := 2) (by omega) hm hsize hdeg hbound'
  have hcov' : D.HasCovGe (1 / 2 : ℝ) := by simpa using hcov
  have hgam' : (1 / 2 : ℝ) ≤ D.gammaCov := by simpa using hgam
  exact ⟨hcov', hgam', fun hSF => D.sinkFree_q2_le_half_of_hasCovGe_half hSF hcov'⟩

end AcyclicColoringLLL

end DATG.Core.EntropicLLL
