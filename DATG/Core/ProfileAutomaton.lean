/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DirectedTreewidth
import DATG.Core.HoleRotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.WithBot
import Mathlib.Tactic

/-!
# DATG.Core.ProfileAutomaton — Unified Qualitative & Quantitative Bounded-Treewidth Profile Engine

Pure, maximum-generality bounded-treewidth profile-amalgamation engine for Directed Arithmetic
Tensor Geometry (DATG) — zero conjecture-specific specializations:

1. **Witness-Symmetry Quotient Gluing (`orbitGluing_iff`) & `BooleanProfileAutomaton`:**
   - Exact quotienting across vertex separators by an internal witness-label symmetry group.
   - Unified qualitative profile automaton supporting both multi-mask bottom-up antichain closures
     (`BoolStepTree`, `boolStepTree_realizes_guarantee`, `boolStepTree_twoHemisphere_root`) and
     singleton top-down extension invariants (`IsTopDownInvariant`,
     `singleton_isStepClosed_iff_isTopDownInvariant`), proving that every boundary-automorphism
     invariant singleton family is automatically closed under arbitrary binary `Join`
     (`singleton_isJoinClosed_of_autInv`, `boolJoinTree_realizes_topDownInvariant`).
2. **Quantitative `TropicalProfileAutomaton`, Two-Sided Clamping & No-Scalar-Potential Obstruction:**
   - Pointwise upper-bound cost tables over `WithTop ℤ` with baseline potentials, monotone
     relaxation closure (`relaxClose`), local amalgamation lifting (`liftTrans`), boundary-twisted
     binary `Join` lifting (`liftJoin`), and 1-facet root evaluation (`evalRoot`).
   - **Unconditional Two-Sided Clamping Soundness** (`le_clampVal`, `le_clampTable`,
     `isClosedTropicalFamily_of_clamped`): both lower clamping `max lo z` and upper clamping to
     `⊤` strictly preserve upper-bound soundness.
   - **1-Facet Root Evaluation & Root-Bag Reduction** (`tropical_invariant_soundness`,
     `tropical_oneFacet_root_soundness`, `tropical_rootBag_oneFacet_reduction`).
   - **No-Scalar-Potential Obstruction Theorem** (`no_scalar_potential_of_joinIdempotent`,
     `no_real_scalar_potential_of_selfJoin`): any `Join`-idempotent profile with positive required
     cost cannot be certified by a single `Join`-closed scalar boundary potential.
3. **Simplicial Clique-Extension Acyclic Colorings for Partial `3`-Trees & Partial `2`-Trees:**
   - Pigeonhole `(2, 1)`-dicoloring (`partialThreeTree_two_one_dicoloring`), integral acyclic
     `2`-coloring (`partialThreeTree_isAcyclicColoring_two`), and fractional acyclic cover of
     weight `2` (`partialThreeTree_hasFracAcyclicCover_two`) for every oriented partial `3`-tree.
   - Simplicial `2`-clique `(3, 2)`-dicoloring (`partialTwoTree_three_two_dicoloring`) and
     fractional acyclic cover of weight `3 / 2` (`partialTwoTree_hasFracAcyclicCover_three_halves`)
     for every oriented partial `2`-tree.
-/

namespace DATG.Core.ProfileAutomaton

open DATG.Core.HoleRotation
open DATG.Core.DirectedTreewidth
open scoped BigOperators Classical

/-! ## Section 1: Orbit Gluing & Unified `BooleanProfileAutomaton` Framework -/

section OrbitGluingAndBoolean

/-- **Witness-Symmetry Orbit Gluing Across a Separator:**
Given witness spaces `W₁, W₂` restricting via `r₁, r₂` into a separator boundary space `W_F`,
with a witness-label symmetry group `Γ` acting on `W₂` and `W_F` equivariantly
(`r₂ (γ • w₂) = γ • r₂ w₂`), a boundary `Γ`-orbit `q` is simultaneously realized by a glued pair
`(w₁, w₂)` with `r₁ w₁ = r₂ w₂` if and only if `q` is realized independently on both sides. -/
theorem orbitGluing_iff {Γ W₁ W₂ W_F : Type*} [Group Γ]
    [MulAction Γ W₂] [MulAction Γ W_F]
    (r₁ : W₁ → W_F) (r₂ : W₂ → W_F)
    (hequiv : ∀ (γ : Γ) (w₂ : W₂), r₂ (γ • w₂) = γ • r₂ w₂)
    (q : W_F) :
    (∃ (w₁ : W₁) (w₂ : W₂), r₁ w₁ = r₂ w₂ ∧ ∃ γ : Γ, γ • r₁ w₁ = q) ↔
    (∃ (w₁ : W₁) (γ₁ : Γ), γ₁ • r₁ w₁ = q) ∧
    (∃ (w₂ : W₂) (γ₂ : Γ), γ₂ • r₂ w₂ = q) := by
  constructor
  · rintro ⟨w₁, w₂, hglue, γ, hγ⟩
    exact ⟨⟨w₁, γ, hγ⟩, ⟨w₂, γ, by rw [← hglue]; exact hγ⟩⟩
  · rintro ⟨⟨w₁, γ₁, h₁⟩, ⟨w₂, γ₂, h₂⟩⟩
    refine ⟨w₁, (γ₁⁻¹ * γ₂) • w₂, ?_, γ₁, h₁⟩
    rw [hequiv, mul_smul, h₂, ← h₁, inv_smul_smul]

/-- Qualitative bounded-treewidth `BooleanProfileAutomaton` over finite boundary sorts `SortId`. -/
structure BooleanProfileAutomaton (SortId : Type) where
  /-- Boundary profile space `P_s` for each canonical boundary sort `s`. -/
  Prof : SortId → Type
  /-- Boundary symmetry group `Aut(s) ⊆ Sym(P_s)` acting during binary `Join`. -/
  autAct : ∀ s, Set (Equiv.Perm (Prof s))
  /-- Local amalgamation transitions `τ : (s₁, ..., s_b) → s₀`. -/
  Trans : Type
  /-- Parent boundary sort of transition `τ`. -/
  parentSort : Trans → SortId
  /-- Number of child boundary sorts of transition `τ`. -/
  arity : Trans → ℕ
  /-- Child boundary sort of slot `i` of transition `τ`. -/
  childSort : ∀ τ : Trans, Fin (arity τ) → SortId
  /-- Local compatibility relation between parent profile `p₀` and child profiles `ps`. -/
  compat : ∀ τ : Trans, Prof (parentSort τ) → (∀ i : Fin (arity τ), Prof (childSort τ i)) → Prop

namespace BooleanProfileAutomaton

variable {SortId : Type} (A : BooleanProfileAutomaton SortId)

/-- Existential profile lifting across a local amalgamation transition `τ`. -/
def liftTrans (τ : A.Trans) (C : ∀ i : Fin (A.arity τ), Set (A.Prof (A.childSort τ i))) :
    Set (A.Prof (A.parentSort τ)) :=
  {p₀ | ∃ ps : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i),
    (∀ i, ps i ∈ C i) ∧ A.compat τ p₀ ps}

lemma liftTrans_mono {τ : A.Trans}
    {C₁ C₂ : ∀ i : Fin (A.arity τ), Set (A.Prof (A.childSort τ i))}
    (h : ∀ i, C₁ i ⊆ C₂ i) :
    A.liftTrans τ C₁ ⊆ A.liftTrans τ C₂ := by
  rintro p₀ ⟨ps, hps, hc⟩
  exact ⟨ps, fun i => h i (hps i), hc⟩

/-- Binary `Join` profile intersection with relative boundary twist `α : Equiv.Perm (A.Prof s)`. -/
def liftJoin (s : SortId) (α : Equiv.Perm (A.Prof s)) (S₁ S₂ : Set (A.Prof s)) :
    Set (A.Prof s) :=
  {p | p ∈ S₁ ∧ α p ∈ S₂}

lemma liftJoin_mono {s : SortId} (α : Equiv.Perm (A.Prof s))
    {S₁ S₁' S₂ S₂' : Set (A.Prof s)} (h₁ : S₁ ⊆ S₁') (h₂ : S₂ ⊆ S₂') :
    A.liftJoin s α S₁ S₂ ⊆ A.liftJoin s α S₁' S₂' := by
  rintro p ⟨hp₁, hp₂⟩
  exact ⟨h₁ hp₁, h₂ hp₂⟩

/-- Step-only derivation tree (no internal arbitrary branching `Join`, e.g. 2-hemisphere decompositions). -/
inductive BoolStepTree (A : BooleanProfileAutomaton SortId) : SortId → Type where
  | step (τ : A.Trans)
      (kids : ∀ i : Fin (A.arity τ), BoolStepTree A (A.childSort τ i)) :
      BoolStepTree A (A.parentSort τ)

/-- Exact set of boundary profiles realized by a `BoolStepTree`. -/
def BoolStepTree.realized {s : SortId} : BoolStepTree A s → Set (A.Prof s)
  | .step τ kids => A.liftTrans τ (fun i => (kids i).realized)

/-- General derivation tree permitting arbitrary `Aut(s)`-twisted binary `Join`s. -/
inductive BoolJoinTree (A : BooleanProfileAutomaton SortId) : SortId → Type where
  | step (τ : A.Trans)
      (kids : ∀ i : Fin (A.arity τ), BoolJoinTree A (A.childSort τ i)) :
      BoolJoinTree A (A.parentSort τ)
  | join (s : SortId) (α : Equiv.Perm (A.Prof s)) (hα : α ∈ A.autAct s)
      (t₁ t₂ : BoolJoinTree A s) : BoolJoinTree A s

/-- Exact set of boundary profiles realized by a `BoolJoinTree`. -/
def BoolJoinTree.realized {s : SortId} : BoolJoinTree A s → Set (A.Prof s)
  | .step τ kids => A.liftTrans τ (fun i => (kids i).realized)
  | .join s α _ t₁ t₂ => A.liftJoin s α t₁.realized t₂.realized

/-- Bottom-up step-closure for a multi-mask guarantee family `𝒢`. -/
def IsStepClosed (𝒢 : ∀ s : SortId, Set (Set (A.Prof s))) : Prop :=
  ∀ (τ : A.Trans) (C : ∀ i : Fin (A.arity τ), Set (A.Prof (A.childSort τ i))),
    (∀ i, C i ∈ 𝒢 (A.childSort τ i)) →
    ∃ G₀ ∈ 𝒢 (A.parentSort τ), G₀ ⊆ A.liftTrans τ C

/-- Binary `Join`-closure for a multi-mask guarantee family `𝒢`. -/
def IsJoinClosed (𝒢 : ∀ s : SortId, Set (Set (A.Prof s))) : Prop :=
  ∀ (s : SortId) (α : Equiv.Perm (A.Prof s)), α ∈ A.autAct s →
    ∀ G₁ ∈ 𝒢 s, ∀ G₂ ∈ 𝒢 s, ∃ G₀ ∈ 𝒢 s, G₀ ⊆ A.liftJoin s α G₁ G₂

/-- **Multi-Mask Bottom-Up Soundness (Step-Only Trees):**
Every `BoolStepTree` realizes at least one guarantee mask `G ∈ 𝒢 s`. -/
theorem boolStepTree_realizes_guarantee {𝒢 : ∀ s : SortId, Set (Set (A.Prof s))}
    (hstep : A.IsStepClosed 𝒢) :
    ∀ {s : SortId} (t : BoolStepTree A s), ∃ G ∈ 𝒢 s, G ⊆ t.realized
  | _, .step τ kids => by
    have hkids : ∀ i, ∃ G ∈ 𝒢 (A.childSort τ i), G ⊆ (kids i).realized :=
      fun i => boolStepTree_realizes_guarantee hstep (kids i)
    choose C hC_mem hC_sub using hkids
    obtain ⟨G₀, hG₀_mem, hG₀_sub⟩ := hstep τ C hC_mem
    exact ⟨G₀, hG₀_mem, hG₀_sub.trans (A.liftTrans_mono hC_sub)⟩

/-- **Two-Hemisphere Root Gluing Soundness:**
If every pair of guarantee masks in `𝒢 s` intersects nonemptily, then any two step-only
hemisphere trees of boundary sort `s` share a common realized boundary profile. -/
theorem boolStepTree_twoHemisphere_root {𝒢 : ∀ s : SortId, Set (Set (A.Prof s))}
    (hstep : A.IsStepClosed 𝒢) {s : SortId}
    (hpair : ∀ G₁ ∈ 𝒢 s, ∀ G₂ ∈ 𝒢 s, (G₁ ∩ G₂).Nonempty)
    (t₁ t₂ : BoolStepTree A s) :
    (t₁.realized ∩ t₂.realized).Nonempty := by
  obtain ⟨G₁, hG₁, hsub₁⟩ := A.boolStepTree_realizes_guarantee hstep t₁
  obtain ⟨G₂, hG₂, hsub₂⟩ := A.boolStepTree_realizes_guarantee hstep t₂
  obtain ⟨p, hp₁, hp₂⟩ := hpair G₁ hG₁ G₂ hG₂
  exact ⟨p, hsub₁ hp₁, hsub₂ hp₂⟩

/-- **Full Join-Closed Multi-Mask Soundness:**
If `𝒢` is closed under both local transitions and `Aut(s)`-twisted binary `Join`s, then every
general derivation tree `BoolJoinTree` realizes some guarantee mask `G ∈ 𝒢 s`. -/
theorem boolJoinTree_realizes_guarantee {𝒢 : ∀ s : SortId, Set (Set (A.Prof s))}
    (hstep : A.IsStepClosed 𝒢) (hjoin : A.IsJoinClosed 𝒢) :
    ∀ {s : SortId} (t : BoolJoinTree A s), ∃ G ∈ 𝒢 s, G ⊆ t.realized
  | _, .step τ kids => by
    have hkids : ∀ i, ∃ G ∈ 𝒢 (A.childSort τ i), G ⊆ (kids i).realized :=
      fun i => boolJoinTree_realizes_guarantee hstep hjoin (kids i)
    choose C hC_mem hC_sub using hkids
    obtain ⟨G₀, hG₀_mem, hG₀_sub⟩ := hstep τ C hC_mem
    exact ⟨G₀, hG₀_mem, hG₀_sub.trans (A.liftTrans_mono hC_sub)⟩
  | _, .join s α hα t₁ t₂ => by
    obtain ⟨G₁, hG₁, hsub₁⟩ := boolJoinTree_realizes_guarantee hstep hjoin t₁
    obtain ⟨G₂, hG₂, hsub₂⟩ := boolJoinTree_realizes_guarantee hstep hjoin t₂
    obtain ⟨G₀, hG₀, hsub₀⟩ := hjoin s α hα G₁ hG₁ G₂ hG₂
    exact ⟨G₀, hG₀, hsub₀.trans (A.liftJoin_mono α hsub₁ hsub₂)⟩

/-- **1-Facet Root Nonemptiness for Join-Closed Families:**
If every guarantee mask `G ∈ 𝒢 s` is nonempty, then every derivation tree `t : BoolJoinTree A s`
has a nonempty realized profile set. -/
theorem boolJoinTree_oneFacet_root {𝒢 : ∀ s : SortId, Set (Set (A.Prof s))}
    (hstep : A.IsStepClosed 𝒢) (hjoin : A.IsJoinClosed 𝒢)
    {s : SortId} (hne : ∀ G ∈ 𝒢 s, G.Nonempty) (t : BoolJoinTree A s) :
    t.realized.Nonempty := by
  obtain ⟨G, hG, hsub⟩ := A.boolJoinTree_realizes_guarantee hstep hjoin t
  exact (hne G hG).mono hsub

/-- Top-down clique-extension invariant predicate for a single profile subset `I s ⊆ P_s` per sort. -/
def IsTopDownInvariant (I : ∀ s : SortId, Set (A.Prof s)) : Prop :=
  ∀ (τ : A.Trans) (p₀ : A.Prof (A.parentSort τ)), p₀ ∈ I (A.parentSort τ) →
    ∃ ps : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i),
      (∀ i, ps i ∈ I (A.childSort τ i)) ∧ A.compat τ p₀ ps

/-- **Exact Duality (Singleton Bottom-Up Closure ↔ Top-Down Invariant):**
A singleton guarantee family `s ↦ {I s}` is bottom-up step-closed if and only if `I` is a
top-down extension invariant. -/
theorem singleton_isStepClosed_iff_isTopDownInvariant (I : ∀ s : SortId, Set (A.Prof s)) :
    A.IsStepClosed (fun s => {I s}) ↔ A.IsTopDownInvariant I := by
  constructor
  · intro hstep τ p₀ hp₀
    obtain ⟨G₀, hG₀, hsub⟩ := hstep τ (fun i => I (A.childSort τ i)) (fun _ => Set.mem_singleton _)
    rw [Set.mem_singleton_iff] at hG₀
    subst hG₀
    exact hsub hp₀
  · intro htd τ C hC
    have hCeq : ∀ i, C i = I (A.childSort τ i) := fun i => Set.mem_singleton_iff.mp (hC i)
    refine ⟨I (A.parentSort τ), Set.mem_singleton _, fun p₀ hp₀ => ?_⟩
    obtain ⟨ps, hps, hcomp⟩ := htd τ p₀ hp₀
    exact ⟨ps, fun i => (hCeq i).symm ▸ hps i, hcomp⟩

/-- **Automatic `Join`-Closure of `Aut(s)`-Invariant Singleton Families:**
Any singleton guarantee family `s ↦ {I s}` whose subsets `I s` are preserved by `Aut(s)` is
automatically closed under arbitrary twisted binary `Join`s (`I_s ⊆ I_s ∩ α⁻¹(I_s)`). -/
theorem singleton_isJoinClosed_of_autInv (I : ∀ s : SortId, Set (A.Prof s))
    (haut : ∀ (s : SortId) (α : Equiv.Perm (A.Prof s)), α ∈ A.autAct s →
      ∀ p, p ∈ I s → α p ∈ I s) :
    A.IsJoinClosed (fun s => {I s}) := by
  intro s α hα G₁ hG₁ G₂ hG₂
  rw [Set.mem_singleton_iff] at hG₁ hG₂
  subst hG₁; subst hG₂
  exact ⟨I s, Set.mem_singleton _, fun p hp => ⟨hp, haut s α hα p hp⟩⟩

/-- **Unified Singleton Top-Down Certification on Arbitrary Branching Trees:**
Any `Aut`-invariant top-down extension invariant `I` guarantees `I s ⊆ t.realized` on every
`BoolJoinTree A s` (including arbitrary unbounded branching `Join`s). -/
theorem boolJoinTree_realizes_topDownInvariant (I : ∀ s : SortId, Set (A.Prof s))
    (htd : A.IsTopDownInvariant I)
    (haut : ∀ (s : SortId) (α : Equiv.Perm (A.Prof s)), α ∈ A.autAct s →
      ∀ p, p ∈ I s → α p ∈ I s)
    {s : SortId} (t : BoolJoinTree A s) :
    I s ⊆ t.realized := by
  have hstep := (A.singleton_isStepClosed_iff_isTopDownInvariant I).mpr htd
  have hjoin := A.singleton_isJoinClosed_of_autInv I haut
  obtain ⟨G, hG, hsub⟩ := A.boolJoinTree_realizes_guarantee hstep hjoin t
  rw [Set.mem_singleton_iff] at hG
  exact hG ▸ hsub

end BooleanProfileAutomaton

end OrbitGluingAndBoolean

/-! ## Section 2: Quantitative `TropicalProfileAutomaton`, Two-Sided Clamping & Obstruction -/

section TropicalAutomaton

/-- Pointwise dominance order `g₁ ≤ g₂` on upper-bound profile cost tables (`WithTop ℤ`). -/
def TableLe {P : Type*} (g₁ g₂ : P → WithTop ℤ) : Prop :=
  ∀ p : P, g₁ p ≤ g₂ p

lemma tableLe_refl {P : Type*} (g : P → WithTop ℤ) : TableLe g g :=
  fun _ => le_rfl

lemma tableLe_trans {P : Type*} {g₁ g₂ g₃ : P → WithTop ℤ}
    (h₁₂ : TableLe g₁ g₂) (h₂₃ : TableLe g₂ g₃) : TableLe g₁ g₃ :=
  fun p => (h₁₂ p).trans (h₂₃ p)

/-- Two-sided tropical scalar clamping to `[lo, hi] ∪ {⊤}`:
values strictly above `hi` are pushed to `⊤`, and finite values `≤ hi` are raised to `max lo z`. -/
def clampVal (lo hi : ℤ) : WithTop ℤ → WithTop ℤ
  | ⊤ => ⊤
  | (z : ℤ) => if hi < z then ⊤ else ((max lo z : ℤ) : WithTop ℤ)

/-- **Unconditional Two-Sided Clamping Soundness (Scalar):**
Both the lower branch `z ↦ max lo z` and the upper branch `z > hi ↦ ⊤` only increase the value,
so `x ≤ clampVal lo hi x` holds unconditionally for all `lo, hi : ℤ` and `x : WithTop ℤ`. -/
theorem le_clampVal (lo hi : ℤ) (x : WithTop ℤ) : x ≤ clampVal lo hi x := by
  cases x with
  | top => exact le_rfl
  | coe z =>
    dsimp only [clampVal]
    split_ifs
    · exact le_top
    · exact WithTop.coe_le_coe.mpr (le_max_right lo z)

/-- Two-sided scalar clamping is order-preserving on `WithTop ℤ`. -/
theorem clampVal_mono (lo hi : ℤ) {x y : WithTop ℤ} (h : x ≤ y) :
    clampVal lo hi x ≤ clampVal lo hi y := by
  cases x with
  | top =>
    have hy : y = ⊤ := top_le_iff.mp h
    subst hy; exact le_rfl
  | coe a =>
    cases y with
    | top => exact le_top
    | coe b =>
      have hab : a ≤ b := WithTop.coe_le_coe.mp h
      dsimp only [clampVal]
      split_ifs with ha hb hb
      · exact le_rfl
      · exfalso; omega
      · exact le_top
      · exact WithTop.coe_le_coe.mpr (max_le_max_left lo hab)

/-- Quantitative min-plus `TropicalProfileAutomaton` over finite boundary sorts `SortId`. -/
structure TropicalProfileAutomaton (SortId : Type) where
  /-- Boundary profile space `P_s` for each canonical boundary sort `s`. -/
  Prof : SortId → Type
  /-- Finiteness of each boundary profile space. -/
  [profFintype : ∀ s, Fintype (Prof s)]
  /-- Decidable equality on each boundary profile space. -/
  [profDecEq : ∀ s, DecidableEq (Prof s)]
  /-- Baseline potential `B_s : P_s → ℤ` offsetting upper clamping. -/
  base : ∀ s, Prof s → ℤ
  /-- Relaxation preorder cost `Δ_s(p, p')` (`⊤` if `p` cannot relax to `p'`). -/
  relaxCost : ∀ s, Prof s → Prof s → WithTop ℤ
  /-- Reflexivity of relaxation at zero or nonpositive cost. -/
  relaxCost_refl : ∀ s p, relaxCost s p p ≤ (0 : ℤ)
  /-- Boundary symmetry group `Aut(s) ⊆ Sym(P_s)`. -/
  autAct : ∀ s, Set (Equiv.Perm (Prof s))
  /-- Local amalgamation transitions `τ : (s₁, ..., s_b) → s₀`. -/
  Trans : Type
  /-- Parent boundary sort of transition `τ`. -/
  parentSort : Trans → SortId
  /-- Number of child boundary sorts of transition `τ`. -/
  arity : Trans → ℕ
  /-- Child boundary sort of slot `i` of transition `τ`. -/
  childSort : ∀ τ : Trans, Fin (arity τ) → SortId
  /-- Local min-plus cost kernel `L_τ : P_{s₀} × ∏ P_{s_i} → WithTop ℤ`. -/
  transCost : ∀ τ : Trans,
    Prof (parentSort τ) → (∀ i : Fin (arity τ), Prof (childSort τ i)) → WithTop ℤ
  /-- Binary `Join` cost kernel `L_Join : P_s × P_s × P_s → WithTop ℤ`. -/
  joinCost : ∀ s, Prof s → Prof s → Prof s → WithTop ℤ
  /-- 1-facet root completion cost `R_s : P_s → WithTop ℤ`. -/
  rootCost : ∀ s, Prof s → WithTop ℤ

attribute [instance] TropicalProfileAutomaton.profFintype TropicalProfileAutomaton.profDecEq

namespace TropicalProfileAutomaton

variable {SortId : Type} (A : TropicalProfileAutomaton SortId)

/-- Pointwise two-sided clamping of a boundary cost table relative to `A.base s`. -/
def clampTable (lo hi : ℤ) (s : SortId) (g : A.Prof s → WithTop ℤ) : A.Prof s → WithTop ℤ :=
  fun p => clampVal lo (A.base s p + hi) (g p)

/-- **Unconditional Two-Sided Clamping Soundness (Table):**
Every cost table `g` is pointwise bounded above by its two-sided clamp `clampTable A lo hi s g`. -/
theorem le_clampTable (lo hi : ℤ) (s : SortId) (g : A.Prof s → WithTop ℤ) :
    TableLe g (A.clampTable lo hi s g) :=
  fun p => le_clampVal lo (A.base s p + hi) (g p)

/-- Pointwise table clamping is order-preserving. -/
theorem clampTable_mono (lo hi : ℤ) (s : SortId) {g₁ g₂ : A.Prof s → WithTop ℤ}
    (h : TableLe g₁ g₂) :
    TableLe (A.clampTable lo hi s g₁) (A.clampTable lo hi s g₂) :=
  fun p => clampVal_mono lo (A.base s p + hi) (h p)

/-- Monotone relaxation closure `g'(p') = inf_p (g(p) + Δ_s(p, p'))`. -/
def relaxClose (s : SortId) (g : A.Prof s → WithTop ℤ) : A.Prof s → WithTop ℤ :=
  fun p' => Finset.univ.inf (fun p : A.Prof s => g p + A.relaxCost s p p')

lemma relaxClose_le (s : SortId) (g : A.Prof s → WithTop ℤ) :
    TableLe (A.relaxClose s g) g := by
  intro p'
  calc A.relaxClose s g p'
      ≤ g p' + A.relaxCost s p' p' := Finset.inf_le (Finset.mem_univ p')
    _ ≤ g p' + (0 : ℤ) := add_le_add le_rfl (A.relaxCost_refl s p')
    _ = g p' := add_zero (g p')

lemma relaxClose_mono (s : SortId) {g₁ g₂ : A.Prof s → WithTop ℤ} (h : TableLe g₁ g₂) :
    TableLe (A.relaxClose s g₁) (A.relaxClose s g₂) := by
  intro p'
  refine Finset.le_inf fun p _ => ?_
  exact (Finset.inf_le (Finset.mem_univ p)).trans (add_le_add (h p) le_rfl)

/-- If a true DP table `c` is already relaxation-closed (`∀ p p', c p' ≤ c p + Δ(p, p')`),
then upper-bounding `c ≤ g` transfers to `c ≤ relaxClose A s g`. -/
theorem le_relaxClose_of_closed {s : SortId} {c g : A.Prof s → WithTop ℤ}
    (hclosed : ∀ p p' : A.Prof s, c p' ≤ c p + A.relaxCost s p p')
    (hle : TableLe c g) :
    TableLe c (A.relaxClose s g) := by
  intro p'
  refine Finset.le_inf fun p _ => ?_
  exact (hclosed p p').trans (add_le_add (hle p) le_rfl)

/-- Min-plus local transition lifting `Lift_τ(cs)(p₀) = inf_{ps} (L_τ(p₀, ps) + ∑_i cs_i(ps_i))`. -/
def liftTrans (τ : A.Trans)
    (cs : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i) → WithTop ℤ) :
    A.Prof (A.parentSort τ) → WithTop ℤ :=
  fun p₀ => Finset.univ.inf (fun ps : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i) =>
    A.transCost τ p₀ ps + ∑ i : Fin (A.arity τ), cs i (ps i))

lemma liftTrans_mono {τ : A.Trans}
    {c₁ c₂ : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i) → WithTop ℤ}
    (h : ∀ i, TableLe (c₁ i) (c₂ i)) :
    TableLe (A.liftTrans τ c₁) (A.liftTrans τ c₂) := by
  intro p₀
  refine Finset.le_inf fun ps _ => ?_
  refine (Finset.inf_le (Finset.mem_univ ps)).trans ?_
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => h i (ps i))

/-- Min-plus boundary-twisted binary `Join` lifting on sort `s`. -/
def liftJoin (s : SortId) (α : Equiv.Perm (A.Prof s))
    (g₁ g₂ : A.Prof s → WithTop ℤ) : A.Prof s → WithTop ℤ :=
  fun p₀ => Finset.univ.inf (fun q : A.Prof s × A.Prof s =>
    A.joinCost s p₀ q.1 q.2 + g₁ q.1 + g₂ (α q.2))

lemma liftJoin_mono {s : SortId} (α : Equiv.Perm (A.Prof s))
    {g₁ g₁' g₂ g₂' : A.Prof s → WithTop ℤ}
    (h₁ : TableLe g₁ g₁') (h₂ : TableLe g₂ g₂') :
    TableLe (A.liftJoin s α g₁ g₂) (A.liftJoin s α g₁' g₂') := by
  intro p₀
  refine Finset.le_inf fun q _ => ?_
  refine (Finset.inf_le (Finset.mem_univ q)).trans ?_
  exact add_le_add (add_le_add le_rfl (h₁ q.1)) (h₂ (α q.2))

/-- 1-facet root completion objective `EvalRoot_s(g) = inf_p (g(p) + R_s(p))`. -/
def evalRoot (s : SortId) (g : A.Prof s → WithTop ℤ) : WithTop ℤ :=
  Finset.univ.inf (fun p : A.Prof s => g p + A.rootCost s p)

lemma evalRoot_mono {s : SortId} {g₁ g₂ : A.Prof s → WithTop ℤ} (h : TableLe g₁ g₂) :
    A.evalRoot s g₁ ≤ A.evalRoot s g₂ := by
  refine Finset.le_inf fun p _ => ?_
  exact (Finset.inf_le (Finset.mem_univ p)).trans (add_le_add (h p) le_rfl)

/-- Quantitative derivation tree over `A` with local transitions and `Aut(s)`-twisted `Join`s. -/
inductive TropTree (A : TropicalProfileAutomaton SortId) : SortId → Type where
  | step (τ : A.Trans)
      (kids : ∀ i : Fin (A.arity τ), TropTree A (A.childSort τ i)) :
      TropTree A (A.parentSort τ)
  | join (s : SortId) (α : Equiv.Perm (A.Prof s)) (hα : α ∈ A.autAct s)
      (t₁ t₂ : TropTree A s) : TropTree A s

/-- Exact minimum subtree cost table computed bottom-up on a `TropTree`. -/
def evalTree {s : SortId} : TropTree A s → A.Prof s → WithTop ℤ
  | .step τ kids => A.liftTrans τ (fun i => evalTree (kids i))
  | .join s α _ t₁ t₂ => A.liftJoin s α (evalTree t₁) (evalTree t₂)

/-- Closure condition for an upper-bound guarantee family `𝒢` of cost tables. -/
structure IsClosedTropicalFamily (𝒢 : ∀ s : SortId, Set (A.Prof s → WithTop ℤ)) : Prop where
  step_closed : ∀ (τ : A.Trans)
      (gs : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i) → WithTop ℤ),
      (∀ i, gs i ∈ 𝒢 (A.childSort τ i)) →
      ∃ g₀ ∈ 𝒢 (A.parentSort τ), TableLe (A.liftTrans τ gs) g₀
  join_closed : ∀ (s : SortId) (α : Equiv.Perm (A.Prof s)), α ∈ A.autAct s →
      ∀ g₁ ∈ 𝒢 s, ∀ g₂ ∈ 𝒢 s, ∃ g₀ ∈ 𝒢 s, TableLe (A.liftJoin s α g₁ g₂) g₀

/-- **Unconditional Two-Sided Clamping Closure Theorem:**
If a family `𝒢` dominates the two-sided clamped outputs of every transition and `Join`,
then `𝒢` is unconditionally closed for exact unclamped tropical transitions and `Join`s. -/
theorem isClosedTropicalFamily_of_clamped (lo hi : ℤ)
    (𝒢 : ∀ s : SortId, Set (A.Prof s → WithTop ℤ))
    (hstep : ∀ (τ : A.Trans)
      (gs : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i) → WithTop ℤ),
      (∀ i, gs i ∈ 𝒢 (A.childSort τ i)) →
      ∃ g₀ ∈ 𝒢 (A.parentSort τ),
        TableLe (A.clampTable lo hi (A.parentSort τ) (A.liftTrans τ gs)) g₀)
    (hjoin : ∀ (s : SortId) (α : Equiv.Perm (A.Prof s)), α ∈ A.autAct s →
      ∀ g₁ ∈ 𝒢 s, ∀ g₂ ∈ 𝒢 s,
      ∃ g₀ ∈ 𝒢 s, TableLe (A.clampTable lo hi s (A.liftJoin s α g₁ g₂)) g₀) :
    A.IsClosedTropicalFamily 𝒢 where
  step_closed τ gs hgs := by
    obtain ⟨g₀, hg₀, hdom⟩ := hstep τ gs hgs
    exact ⟨g₀, hg₀, tableLe_trans (A.le_clampTable lo hi _ _) hdom⟩
  join_closed s α hα g₁ hg₁ g₂ hg₂ := by
    obtain ⟨g₀, hg₀, hdom⟩ := hjoin s α hα g₁ hg₁ g₂ hg₂
    exact ⟨g₀, hg₀, tableLe_trans (A.le_clampTable lo hi _ _) hdom⟩

/-- **Tropical Profile Automaton Invariant Soundness:**
For every closed upper-bound guarantee family `𝒢`, every derivation tree `t : TropTree A s`
has its exact cost table pointwise bounded above by some `g ∈ 𝒢 s`. -/
theorem tropical_invariant_soundness {𝒢 : ∀ s : SortId, Set (A.Prof s → WithTop ℤ)}
    (hclosed : A.IsClosedTropicalFamily 𝒢) :
    ∀ {s : SortId} (t : TropTree A s), ∃ g ∈ 𝒢 s, TableLe (A.evalTree t) g
  | _, .step τ kids => by
    have hkids : ∀ i, ∃ g ∈ 𝒢 (A.childSort τ i), TableLe (A.evalTree (kids i)) g :=
      fun i => tropical_invariant_soundness hclosed (kids i)
    choose gs hgs_mem hgs_le using hkids
    obtain ⟨g₀, hg₀, hdom⟩ := hclosed.step_closed τ gs hgs_mem
    exact ⟨g₀, hg₀, tableLe_trans (A.liftTrans_mono hgs_le) hdom⟩
  | _, .join s α hα t₁ t₂ => by
    obtain ⟨g₁, hg₁, hle₁⟩ := tropical_invariant_soundness hclosed t₁
    obtain ⟨g₂, hg₂, hle₂⟩ := tropical_invariant_soundness hclosed t₂
    obtain ⟨g₀, hg₀, hdom⟩ := hclosed.join_closed s α hα g₁ hg₁ g₂ hg₂
    exact ⟨g₀, hg₀, tableLe_trans (A.liftJoin_mono α hle₁ hle₂) hdom⟩

/-- **1-Facet Root Evaluation Soundness:**
Checking `evalRoot A s g ≤ B` on every single guarantee state `g ∈ 𝒢 s` bounds the exact root
objective of every derivation tree `t : TropTree A s` by `B`. -/
theorem tropical_oneFacet_root_soundness {𝒢 : ∀ s : SortId, Set (A.Prof s → WithTop ℤ)}
    (hclosed : A.IsClosedTropicalFamily 𝒢) {B : ℤ}
    (hroot : ∀ s : SortId, ∀ g ∈ 𝒢 s, A.evalRoot s g ≤ (B : ℤ))
    {s : SortId} (t : TropTree A s) :
    A.evalRoot s (A.evalTree t) ≤ (B : ℤ) := by
  obtain ⟨g, hg, hle⟩ := A.tropical_invariant_soundness hclosed t
  exact (A.evalRoot_mono hle).trans (hroot s g hg)

/-- **1-Facet Root-Bag Reduction Theorem:**
Evaluating a root bag that folds a transition `τ` together with an additional boundary subtree
`t_extra` joined on `A.parentSort τ` via `α ∈ A.autAct (A.parentSort τ)` reduces strictly to the
1-facet check `∀ g ∈ 𝒢 (A.parentSort τ), evalRoot g ≤ B`. -/
theorem tropical_rootBag_oneFacet_reduction {𝒢 : ∀ s : SortId, Set (A.Prof s → WithTop ℤ)}
    (hclosed : A.IsClosedTropicalFamily 𝒢) {B : ℤ}
    (hroot : ∀ s : SortId, ∀ g ∈ 𝒢 s, A.evalRoot s g ≤ (B : ℤ))
    (τ : A.Trans) (kids : ∀ i : Fin (A.arity τ), TropTree A (A.childSort τ i))
    (α : Equiv.Perm (A.Prof (A.parentSort τ))) (hα : α ∈ A.autAct (A.parentSort τ))
    (t_extra : TropTree A (A.parentSort τ)) :
    A.evalRoot (A.parentSort τ)
      (A.liftJoin (A.parentSort τ) α (A.evalTree (.step τ kids)) (A.evalTree t_extra)) ≤
      (B : ℤ) :=
  A.tropical_oneFacet_root_soundness hclosed hroot (.join (A.parentSort τ) α hα (.step τ kids) t_extra)

/-! ### No-Scalar-Potential Obstruction Theorem -/

/-- Table concentrated at a single boundary profile `p₀` with finite value `v` (and `⊤` elsewhere). -/
def singletonTable {P : Type*} [DecidableEq P] (p₀ : P) (v : ℤ) : P → WithTop ℤ :=
  fun p => if p = p₀ then (v : ℤ) else ⊤

/-- Exact evaluation of `liftJoin` on two singleton tables at a `Join`-idempotent profile `p₀`. -/
lemma liftJoin_singletonTable_self {s : SortId} {p₀ : A.Prof s}
    (hidem : A.joinCost s p₀ p₀ p₀ = (0 : ℤ)) (v : ℤ) :
    A.liftJoin s (Equiv.refl (A.Prof s)) (singletonTable p₀ v) (singletonTable p₀ v) p₀ =
      ((v + v : ℤ) : WithTop ℤ) := by
  apply le_antisymm
  · calc A.liftJoin s (Equiv.refl (A.Prof s)) (singletonTable p₀ v) (singletonTable p₀ v) p₀
        ≤ A.joinCost s p₀ p₀ p₀ + singletonTable p₀ v p₀ + singletonTable p₀ v p₀ :=
          Finset.inf_le (Finset.mem_univ (p₀, p₀))
      _ = ((v + v : ℤ) : WithTop ℤ) := by
          simp [hidem, singletonTable, WithTop.coe_add]
  · refine Finset.le_inf fun q _ => ?_
    by_cases hq₁ : q.1 = p₀
    · by_cases hq₂ : q.2 = p₀
      · simp [hq₁, hq₂, hidem, singletonTable, WithTop.coe_add]
      · simp [singletonTable, hq₂]
    · simp [singletonTable, hq₁]

/-- **No-Scalar-Potential Obstruction Theorem (Integral):**
If `p₀` is a `Join`-idempotent boundary profile (`joinCost s p₀ p₀ p₀ = 0`), then any scalar
boundary potential `Φ : A.Prof s → ℤ` whose threshold level `Φ p₀` is closed under self-`Join`
at `p₀` must satisfy `Φ p₀ ≤ 0`. Consequently, no such scalar potential can certify any subtree
`t` whose exact cost at `p₀` is strictly positive (`(0 : ℤ) < evalTree t p₀`). -/
theorem no_scalar_potential_of_joinIdempotent {s : SortId} {p₀ : A.Prof s}
    (hidem : A.joinCost s p₀ p₀ p₀ = (0 : ℤ))
    (Φ : A.Prof s → ℤ)
    (hclosed : A.liftJoin s (Equiv.refl (A.Prof s))
      (singletonTable p₀ (Φ p₀)) (singletonTable p₀ (Φ p₀)) p₀ ≤ (Φ p₀ : ℤ)) :
    Φ p₀ ≤ 0 ∧
    ∀ t : TropTree A s, ((0 : ℤ) : WithTop ℤ) < A.evalTree t p₀ →
      ¬ (A.evalTree t p₀ ≤ (Φ p₀ : ℤ)) := by
  rw [A.liftJoin_singletonTable_self hidem (Φ p₀)] at hclosed
  have hle0 : Φ p₀ ≤ 0 := by
    have h2 : Φ p₀ + Φ p₀ ≤ Φ p₀ := WithTop.coe_le_coe.mp hclosed
    omega
  refine ⟨hle0, fun t hpos hle => ?_⟩
  have hle_zero : A.evalTree t p₀ ≤ ((0 : ℤ) : WithTop ℤ) :=
    hle.trans (WithTop.coe_le_coe.mpr hle0)
  exact not_lt_of_ge hle_zero hpos

/-- **No-Scalar-Potential Obstruction Theorem (Real Scalar Version):**
Any real scalar potential `Φ : P → ℝ` satisfying additive self-`Join` closure at `p₀`
(`∀ x y, x ≤ Φ p₀ → y ≤ Φ p₀ → x + y ≤ Φ p₀`) satisfies `Φ p₀ ≤ 0`, so no strictly positive
realizable cost `c > 0` can be bounded by `Φ p₀`. -/
theorem no_real_scalar_potential_of_selfJoin {P : Type*} (p₀ : P) (Φ : P → ℝ)
    (hclosed : ∀ x y : ℝ, x ≤ Φ p₀ → y ≤ Φ p₀ → x + y ≤ Φ p₀) :
    Φ p₀ ≤ 0 ∧ ∀ c : ℝ, 0 < c → ¬ (c ≤ Φ p₀) := by
  have hle0 : Φ p₀ ≤ 0 := by
    have h2 := hclosed (Φ p₀) (Φ p₀) le_rfl le_rfl
    linarith
  exact ⟨hle0, fun c hc hle => by linarith⟩

end TropicalProfileAutomaton

end TropicalAutomaton

/-! ## Section 3: Simplicial Clique-Extension Acyclic Colorings for Partial `3`-Trees & `2`-Trees -/

section SimplicialDicolorings

variable {V : Type*}

/-- **Simplicial `3`-Clique Pigeonhole `(2, 1)`-Dicoloring Theorem:**
Every finite oriented partial `3`-tree has a `(2, 1)`-dicoloring (`HasPBDicoloring D 2 1`),
instantiating `DirectedTreewidth.kTree_cliqueExtension_dicoloring` at `k = 3, p = 2, b = 1` via
the pigeonhole principle (`⌊3 / 2⌋ = 1`). -/
theorem partialThreeTree_two_one_dicoloring [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented) (h3 : IsPartialKTree (digraphUnderlying D) 3) :
    HasPBDicoloring D 2 1 := by
  let Inv : (Fin 3 → Fin 3 → Prop) → (Fin 3 → Finset (Fin 2)) → Prop :=
    fun T col =>
      (∀ i : Fin 3, (col i).card = 1) ∧
      (∀ x y z : Fin 3, T x y → T y z → T z x →
        ∀ c : Fin 2, ¬ (c ∈ col x ∧ c ∈ col y ∧ c ∈ col z))
  refine kTree_cliqueExtension_dicoloring (k := 3) (p := 2) (b := 1) (by omega) Inv ?_ ?_ ?_ hOr h3
  · -- Inhabited on every `3`-tournament: assign `{0}, {0}, {1}`.
    intro T hT
    let col : Fin 3 → Finset (Fin 2) := fun i => if i = 2 then {1} else {0}
    refine ⟨col, fun i => by fin_cases i <;> simp [col], fun x y z hxy hyz hzx c ⟨hx, hy, hz⟩ => ?_⟩
    have hne_xy : x ≠ y := fun h => hT.1 x (h ▸ hxy)
    have hne_yz : y ≠ z := fun h => hT.1 y (h ▸ hyz)
    have hne_zx : z ≠ x := fun h => hT.1 z (h ▸ hzx)
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases c <;>
      simp_all [col]
  · -- Validity is built directly into `Inv`.
    intro _ _ _ hInv
    exact hInv
  · -- Extension closure: by pigeonhole on `Fin 3 → Fin 2`, some color `c*` hits at most `1` vertex!
    intro T col hT hInv dir
    let s0 : Finset (Fin 3) := Finset.univ.filter (fun i : Fin 3 => (0 : Fin 2) ∈ col i)
    let s1 : Finset (Fin 3) := Finset.univ.filter (fun i : Fin 3 => (1 : Fin 2) ∈ col i)
    have hdisj : Disjoint s0 s1 := by
      rw [Finset.disjoint_left]
      intro i h0 h1
      have hm0 : (0 : Fin 2) ∈ col i := (Finset.mem_filter.mp h0).2
      have hm1 : (1 : Fin 2) ∈ col i := (Finset.mem_filter.mp h1).2
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hInv.1 i)
      rw [ha, Finset.mem_singleton] at hm0 hm1
      exact absurd (hm0.trans hm1.symm) (by decide)
    have hunion : s0 ∪ s1 = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, s0, s1]
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hInv.1 i)
      fin_cases a
      · left; rw [ha]; simp
      · right; rw [ha]; simp
    have hsum : s0.card + s1.card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hex_c : ∃ cStar : Fin 2, (Finset.univ.filter (fun i : Fin 3 => cStar ∈ col i)).card ≤ 1 := by
      by_cases h0 : s0.card ≤ 1
      · exact ⟨0, h0⟩
      · exact ⟨1, by change s1.card ≤ 1; omega⟩
    obtain ⟨cStar, hcStar⟩ := hex_c
    have huniq_cStar : ∀ a b : Fin 3, a ≠ b → ¬ (cStar ∈ col a ∧ cStar ∈ col b) := by
      intro a b hab ⟨ha, hb⟩
      have hsub : ({a, b} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun i : Fin 3 => cStar ∈ col i) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hab] at hcard
      omega
    refine ⟨{cStar}, Finset.card_singleton cStar, ?_, ?_⟩
    · intro x y hxy _ _ c ⟨hx, hy, hc⟩
      have hceq : c = cStar := Finset.mem_singleton.mp hc
      subst hceq
      have hne : x ≠ y := fun h => hT.1 x (h ▸ hxy)
      exact huniq_cStar x y hne ⟨hx, hy⟩
    · intro j
      refine ⟨fun x => by by_cases hxj : x = j <;> simp [hxj, hInv.1], ?_⟩
      intro x y z hxy hyz hzx c ⟨hx, hy, hz⟩
      have hne_xy : x ≠ y := fun h => by
        subst h; exact (extTour_facet_isTournamentOn hT dir j).1 x hxy
      have hne_yz : y ≠ z := fun h => by
        subst h; exact (extTour_facet_isTournamentOn hT dir j).1 y hyz
      have hne_zx : z ≠ x := fun h => by
        subst h; exact (extTour_facet_isTournamentOn hT dir j).1 z hzx
      by_cases hxj : x = j
      · subst hxj
        have hyj : y ≠ x := hne_xy.symm
        have hzj : z ≠ x := hne_zx
        simp only [↓reduceIte, Finset.mem_singleton, hyj, hzj] at hx hy hz
        subst hx
        exact huniq_cStar y z hne_yz ⟨hy, hz⟩
      · by_cases hyj : y = j
        · subst hyj
          have hzj : z ≠ y := hne_yz.symm
          simp only [hxj, ↓reduceIte, Finset.mem_singleton, hzj] at hx hy hz
          subst hy
          exact huniq_cStar z x hne_zx ⟨hz, hx⟩
        · by_cases hzj : z = j
          · subst hzj
            simp only [hxj, hyj, ↓reduceIte, Finset.mem_singleton] at hx hy hz
            subst hz
            exact huniq_cStar x y hne_xy ⟨hx, hy⟩
          · simp only [hxj, hyj, hzj, ↓reduceIte] at hx hy hz
            simp only [facetMap, hxj, hyj, hzj, ↓reduceIte, extTour, Fin.val_castSucc,
              x.isLt, y.isLt, z.isLt, ↓reduceDIte, Fin.eta] at hxy hyz hzx
            exact hInv.2 x y z hxy hyz hzx c ⟨hx, hy, hz⟩

/-- **Integral Acyclic `2`-Coloring of Oriented Partial `3`-Trees:**
Every finite oriented partial `3`-tree has an integral acyclic `2`-coloring
(`∃ col : V → Fin 2, D.IsAcyclicColoring 2 col`). -/
theorem partialThreeTree_isAcyclicColoring_two [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented) (h3 : IsPartialKTree (digraphUnderlying D) 3) :
    ∃ col : V → Fin 2, D.IsAcyclicColoring 2 col := by
  obtain ⟨C, hcard, hacyc⟩ := partialThreeTree_two_one_dicoloring hOr h3
  have hex : ∀ v : V, ∃ c : Fin 2, C v = {c} := fun v => Finset.card_eq_one.mp (hcard v)
  choose col hcol using hex
  refine ⟨col, fun i => ?_⟩
  have hfilt : Finset.univ.filter (fun v : V => col v = i) =
      Finset.univ.filter (fun v : V => i ∈ C v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcol v, Finset.mem_singleton]
    exact eq_comm
  rw [hfilt]
  exact hacyc i

/-- **Fractional Acyclic Cover of Weight `2` for Oriented Partial `3`-Trees:**
Every finite oriented partial `3`-tree satisfies `D.HasFracAcyclicCover 2`. -/
theorem partialThreeTree_hasFracAcyclicCover_two [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented) (h3 : IsPartialKTree (digraphUnderlying D) 3) :
    D.HasFracAcyclicCover 2 := by
  have h := hasFracAcyclicCover_of_hasPBDicoloring (by omega) (by omega)
    (partialThreeTree_two_one_dicoloring hOr h3)
  simpa using h

/-- **Simplicial `2`-Clique `(3, 2)`-Dicoloring Theorem:**
Every finite oriented partial `2`-tree has a `(3, 2)`-dicoloring (`HasPBDicoloring D 3 2`),
instantiating `DirectedTreewidth.kTree_cliqueExtension_dicoloring` at `k = 2, p = 3, b = 2` via
the single-state distinct-2-subset invariant on `Fin 3`. -/
theorem partialTwoTree_three_two_dicoloring [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented) (h2 : IsPartialKTree (digraphUnderlying D) 2) :
    HasPBDicoloring D 3 2 := by
  let Inv : (Fin 2 → Fin 2 → Prop) → (Fin 2 → Finset (Fin 3)) → Prop :=
    fun _ col => (∀ i : Fin 2, (col i).card = 2) ∧ col 0 ≠ col 1
  refine kTree_cliqueExtension_dicoloring (k := 2) (p := 3) (b := 2) (by omega) Inv ?_ ?_ ?_ hOr h2
  · -- Inhabited on every `2`-tournament: assign `{0, 1}` and `{0, 2}`.
    intro _ _
    refine ⟨fun i => if i = 0 then {0, 1} else {0, 2}, fun i => by fin_cases i <;> decide, by decide⟩
  · -- Validity: `Fin 2` has no directed triangles (three pairwise distinct vertices cannot fit).
    intro T col hT hInv
    refine ⟨hInv.1, fun x y z hxy hyz hzx _ _ => ?_⟩
    have h1 : x ≠ y := fun h => hT.1 x (h ▸ hxy)
    have h2' : y ≠ z := fun h => hT.1 y (h ▸ hyz)
    have h3' : z ≠ x := fun h => hT.1 z (h ▸ hzx)
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all
  · -- Extension closure: each `col i` omits a unique color `m i : Fin 3` (`m 0 ≠ m 1`);
    -- pick `cw = {m 0, m 1}`, which avoids the third color `m₂` and differs from both `col 0, col 1`.
    intro T col hT hInv dir
    have hmiss : ∀ i : Fin 2, ∃ m : Fin 3, col i = Finset.univ.erase m := by
      intro i
      have hcard : (Finset.univ \ col i).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hInv.1 i]
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
      refine ⟨m, ?_⟩
      ext c
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      have hcm : c ∈ Finset.univ \ col i ↔ c = m := by rw [hm, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hcm
      tauto
    obtain ⟨m0, hm0⟩ := hmiss 0
    obtain ⟨m1, hm1⟩ := hmiss 1
    have hm_ne : m0 ≠ m1 := fun h => hInv.2 (by rw [hm0, hm1, h])
    let cw : Finset (Fin 3) := {m0, m1}
    have hcw_card : cw.card = 2 := Finset.card_pair hm_ne
    have hcw_ne0 : cw ≠ col 0 := by
      intro heq
      have hmem : m0 ∈ col 0 := heq ▸ Finset.mem_insert_self m0 {m1}
      rw [hm0] at hmem
      exact (Finset.mem_erase.mp hmem).1 rfl
    have hcw_ne1 : cw ≠ col 1 := by
      intro heq
      have hmem : m1 ∈ col 1 := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m1)
      rw [hm1] at hmem
      exact (Finset.mem_erase.mp hmem).1 rfl
    refine ⟨cw, hcw_card, ?_, ?_⟩
    · intro x y hxy _ _ c ⟨hx, hy, hcw⟩
      have hxy_ne : x ≠ y := fun h => hT.1 x (h ▸ hxy)
      have hc01 : c ∈ col 0 ∧ c ∈ col 1 := by
        fin_cases x <;> fin_cases y
        · exact absurd rfl hxy_ne
        · exact ⟨hx, hy⟩
        · exact ⟨hy, hx⟩
        · exact absurd rfl hxy_ne
      simp only [cw, Finset.mem_insert, Finset.mem_singleton] at hcw
      rcases hcw with rfl | rfl
      · rw [hm0] at hc01; exact (Finset.mem_erase.mp hc01.1).1 rfl
      · rw [hm1] at hc01; exact (Finset.mem_erase.mp hc01.2).1 rfl
    · intro j
      refine ⟨fun i => by by_cases hij : i = j <;> simp [hij, hcw_card, hInv.1], ?_⟩
      fin_cases j
      · simpa using hcw_ne1
      · simpa using hcw_ne0.symm

/-- **Fractional Acyclic Cover of Weight `3 / 2` for Oriented Partial `2`-Trees:**
Every finite oriented partial `2`-tree satisfies `D.HasFracAcyclicCover (3 / 2)`. -/
theorem partialTwoTree_hasFracAcyclicCover_three_halves [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented) (h2 : IsPartialKTree (digraphUnderlying D) 2) :
    D.HasFracAcyclicCover (3 / 2 : ℝ) := by
  have h := hasFracAcyclicCover_of_hasPBDicoloring (by omega) (by omega)
    (partialTwoTree_three_two_dicoloring hOr h2)
  simpa using h

end SimplicialDicolorings

end DATG.Core.ProfileAutomaton
