/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DPCG
import DATG.Core.GaloisResidual
import DATG.Core.LucchesiYounger
import DATG.Core.CyclePacking
import DATG.Core.MatroidIntersection
import DATG.Core.EntropicLLL
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# DATG.Core.DiscreteConvexity — Submodular Analysis, Lovász Extension, `L♮`/`M♮`-Convexity, Frank Separation, & Discrete Fenchel Duality

Maximum-generality Discrete Convex Analysis engine (Murota) for Directed Arithmetic Tensor
Geometry (DATG) — zero conjecture-specific specializations:

1. **Submodular Set Functions, Base Polyhedra, & Lovász Extension (`Section 1`, Lovász 1983):**
   - `SubmodularFn V` with canonical bridges `ofPolymatroid` (`MatroidIntersection.Polymatroid`),
     `ofFinMatroid` (`MatroidIntersection.FinMatroid`), `ofRealPolymatroid`
     (`EntropicLLL.RealPolymatroid`), and `ofWeightedExpansion`
     (`GaloisResidual.weightedExpansion_submodular`).
   - Submodular polyhedron `InSubmodPoly`, base polyhedron `InBasePoly`, greedy base vectors
     `greedyBaseVec`, and permutation-independent Lovász extension `lovaszExtFn` / `lovaszExt`.
   - Indicator evaluation (`lovaszExt_indicator`), positive homogeneity (`lovaszExt_posHomog`),
     constant translation (`lovaszExt_add_const`), superlevel layer-cake representation on `ℤ`
     (`lovaszExtFn_int_eq_sum_superlevel`), and Edmonds's Base-Polyhedron Support-Function /
     Greedy Optimality Theorem (`lovaszExt_eq_sup_basePoly`).
   - Lovász's Theorem (`lovaszExt_convex_iff_submodular`): a normalized set function `f` is
     submodular if and only if its Lovász extension is convex on `V → ℝ`.
   - Exact Submodular Function Minimization Duality (`lovasz_submodular_min_duality`):
     `min_{S} f(S) = min_{x ∈ [0,1]^V} lovaszExt f x = max_{y ∈ B(f)} ∑ i, min 0 (y i)`,
     proved via finite von Neumann minimax (`DATG.Core.DPCG.vonNeumann_minimax`).

2. **`L♮`-Convex Functions (`Section 2`, Murota–Fujishige 2000):**
   - Discrete ceiling/floor midpoints `ceilMid`, `floorMid` on `V → ℤ` and discrete midpoint
     convexity `IsLNatConvex`.
   - Exact Murota–Fujishige Equivalence (`isLNatConvex_iff_translation_submodular`):
     discrete midpoint convexity ↔ translation submodularity, plus lattice submodularity
     (`IsLNatConvex.lattice_submodular`).
   - `L♮`-Convex Local-to-Global Optimality Theorem (`lNatConvex_local_min_is_global`).
   - Canonical constructions: separable discrete-convex sums (`separable_isLNatConvex`),
     potential-difference / tropical energy functions (`potentialDiff_isLNatConvex`,
     `tropicalViolation_isLNatConvex` bridging `CyclePacking.HasTropicalPotential`), and
     integer restrictions of Lovász extensions (`lovaszExt_int_isLNatConvex`).

3. **`M♮`-Convex Functions (`Section 3`, Murota–Shioura 1999):**
   - Exchange-axiom predicate `IsMNatConvexOn` on arbitrary nonempty domains `dom ⊆ (V → ℤ)`.
   - `M♮`-Convex Local-to-Global Optimality Theorem (`mNatConvex_local_min_is_global`).
   - Closure under separable discrete-convex cost perturbations (`IsMNatConvexOn.add_separable`).
   - Matroid & polymatroid bridges (`polymatroid_intPolytope_isMNatConvex`,
     `finMatroid_indep_isMNatConvex`) via submodular tight-set uncrossing.

4. **Frank's Discrete Separation Theorem (1982) & Discrete Fenchel Duality (`Section 4`, Murota 1998):**
   - Integer submodular / supermodular predicates (`IsIntSubmodular`, `IsIntSupermodular`) and
     `LucchesiYounger` crossing-submodularity / supermodularity bridges.
   - Frank's Discrete Separation Theorem (`frank_discrete_separation`) proved directly from
     Edmonds's Polymatroid Intersection Theorem
     (`DATG.Core.MatroidIntersection.edmonds_polymatroid_intersection`).
   - Exact Discrete Fenchel Duality for Submodular–Supermodular Pairs
     (`discrete_fenchel_submod_supermod`):
     `min_{S} (f(S) - p(S)) = max_{m : V → ℤ} (p°(m) - f*(m))` with exact integer dual attainment.
   - Exact `BasePoly` ↔ `Lovász Extension` Fenchel Conjugate Duality
     (`basePoly_fenchel_conjugate_eq_lovaszExt`).
-/

namespace DATG.Core.DiscreteConvexity

open Finset
open scoped BigOperators Classical Matrix

/-! ## Section 1: Submodular Set Functions, Base Polyhedra, & Lovász Extension -/

section SubmodularLovasz

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A real-valued normalized submodular set function on a finite ground type `V`. -/
structure SubmodularFn (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Set function value `f(S) ∈ ℝ`. -/
  val : Finset V → ℝ
  /-- Normalization: `f(∅) = 0`. -/
  val_empty : val ∅ = 0
  /-- Submodularity: `f(A ∩ B) + f(A ∪ B) ≤ f(A) + f(B)`. -/
  submodular : ∀ A B : Finset V, val (A ∩ B) + val (A ∪ B) ≤ val A + val B

@[ext]
theorem SubmodularFn.ext {f g : SubmodularFn V} (h : ∀ S : Finset V, f.val S = g.val S) :
    f = g := by
  cases f
  cases g
  congr
  funext S
  exact h S

/-- Canonical bridge: every integer `Polymatroid V` casts to a `SubmodularFn V`. -/
def SubmodularFn.ofPolymatroid (f : DATG.Core.MatroidIntersection.Polymatroid V) :
    SubmodularFn V where
  val S := (f.rank S : ℝ)
  val_empty := by simp [f.rank_empty]
  submodular A B := by exact_mod_cast f.rank_submodular A B

/-- Canonical bridge: every `FinMatroid V` induces a `SubmodularFn V` via its rank function. -/
noncomputable def SubmodularFn.ofFinMatroid (M : DATG.Core.MatroidIntersection.FinMatroid V) :
    SubmodularFn V :=
  SubmodularFn.ofPolymatroid M.toPolymatroid

/-- Canonical bridge: every `RealPolymatroid V` casts to a `SubmodularFn V`. -/
def SubmodularFn.ofRealPolymatroid (f : DATG.Core.EntropicLLL.RealPolymatroid V) :
    SubmodularFn V where
  val := f.rank
  val_empty := f.rank_empty
  submodular := f.rank_submodular

/-- Canonical bridge: for any digraph `G` and vertex weight `w : V → ℕ`, the weighted
out-expansion `S ↦ b_w(S)` is a `SubmodularFn V` directly via
`GaloisResidual.weightedExpansion_submodular`. -/
noncomputable def SubmodularFn.ofWeightedExpansion
    (G : DATG.Core.Coverage.Digraph V) (w : V → ℕ) : SubmodularFn V where
  val S := (DATG.Core.GaloisResidual.weightedExpansion G w S : ℝ)
  val_empty := by
    have h0 : DATG.Core.GaloisResidual.outBoundary G ∅ = ∅ := by
      ext y
      simp [DATG.Core.GaloisResidual.mem_outBoundary]
    simp [DATG.Core.GaloisResidual.weightedExpansion, h0]
  submodular A B := by
    exact_mod_cast DATG.Core.GaloisResidual.weightedExpansion_submodular G w A B

/-- Modular submodular function `S ↦ ∑ i ∈ S, c i`. -/
def SubmodularFn.ofModular (c : V → ℝ) : SubmodularFn V where
  val S := ∑ i ∈ S, c i
  val_empty := by simp
  submodular A B := by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := c)
    linarith

/-- Sum of two submodular functions. -/
def SubmodularFn.add (f g : SubmodularFn V) : SubmodularFn V where
  val S := f.val S + g.val S
  val_empty := by simp [f.val_empty, g.val_empty]
  submodular A B := by
    linarith [f.submodular A B, g.submodular A B]

/-- Nonnegative scalar multiple of a submodular function. -/
def SubmodularFn.smul (c : ℝ) (hc : 0 ≤ c) (f : SubmodularFn V) : SubmodularFn V where
  val S := c * f.val S
  val_empty := by simp [f.val_empty]
  submodular A B := by
    have h := mul_le_mul_of_nonneg_left (f.submodular A B) hc
    linarith

/-- Submodular polyhedron `P(f) = {y : V → ℝ | ∀ S, ∑ i ∈ S, y i ≤ f(S)}`. -/
def InSubmodPoly (f : SubmodularFn V) (y : V → ℝ) : Prop :=
  ∀ S : Finset V, ∑ i ∈ S, y i ≤ f.val S

/-- Base polyhedron `B(f) = {y ∈ P(f) | ∑ i : V, y i = f(univ)}`. -/
def InBasePoly (f : SubmodularFn V) (y : V → ℝ) : Prop :=
  InSubmodPoly f y ∧ ∑ i : V, y i = f.val Finset.univ

/-- `{0, 1}`-indicator vector `1_S : V → ℝ`. -/
def indR (S : Finset V) (i : V) : ℝ :=
  if i ∈ S then 1 else 0

omit [Fintype V] in
@[simp]
lemma indR_apply (S : Finset V) (i : V) : indR S i = if i ∈ S then 1 else 0 := rfl

lemma dotProduct_indR (y : V → ℝ) (S : Finset V) :
    y ⬝ᵥ indR S = ∑ i ∈ S, y i := by
  simp only [dotProduct, indR, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- Any real vector on a finite type admits a non-increasing enumeration `Fin |V| ≃ V`. -/
private lemma exists_decreasing_equiv (x : V → ℝ) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), i ≤ j → x (σ j) ≤ x (σ i) := by
  have hlist : ∀ S : Finset V, ∃ l : List V,
      l.Nodup ∧ (∀ v, v ∈ l ↔ v ∈ S) ∧ l.Pairwise (fun a b => x b ≤ x a) := by
    intro S
    induction hcard : S.card generalizing S with
    | zero =>
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
    | succ n ih =>
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S x hne
      have hcard' : (S.erase m).card = n := by
        have := Finset.card_erase_add_one hmS
        omega
      obtain ⟨l, hnodup, hmem, hpair⟩ := ih (S.erase m) hcard'
      refine ⟨m :: l, ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨fun hm => (Finset.mem_erase.mp ((hmem m).mp hm)).1 rfl, hnodup⟩
      · intro v
        simp only [List.mem_cons, hmem, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hvS⟩)
          · exact hmS
          · exact hvS
        · intro hvS
          by_cases hvm : v = m
          · exact Or.inl hvm
          · exact Or.inr ⟨hvm, hvS⟩
      · rw [List.pairwise_cons]
        exact ⟨fun b hb => hmax b (Finset.mem_of_mem_erase ((hmem b).mp hb)), hpair⟩
  obtain ⟨l, hnodup, hmem, hpair⟩ := hlist Finset.univ
  have hlen : l.length = Fintype.card V := by
    have h1 : l.toFinset = Finset.univ := by ext v; simp [hmem]
    have h2 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnodup
    rw [← h2, h1, Finset.card_univ]
  let toV : Fin (Fintype.card V) → V := fun i => l.get (i.cast hlen.symm)
  have hto_inj : Function.Injective toV := by
    intro i j hij
    have := List.nodup_iff_injective_get.mp hnodup hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hto_bij : Function.Bijective toV :=
    (Fintype.bijective_iff_injective_and_card toV).mpr ⟨hto_inj, by simp⟩
  let σ : Fin (Fintype.card V) ≃ V := Equiv.ofBijective toV hto_bij
  refine ⟨σ, fun i j hij => ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_get.mp hpair (i.cast hlen.symm) (j.cast hlen.symm) hlt

/-- Prefix subset `P_σ(k) = {σ 0, ..., σ (k-1)}` associated with an enumeration `σ : Fin |V| ≃ V`. -/
def enumPrefix (σ : Fin (Fintype.card V) ≃ V) (k : ℕ) : Finset V :=
  Finset.univ.filter fun v => (σ.symm v).1 < k

omit [DecidableEq V] in
lemma enumPrefix_zero (σ : Fin (Fintype.card V) ≃ V) : enumPrefix σ 0 = ∅ := by
  ext v; simp [enumPrefix]

omit [DecidableEq V] in
lemma enumPrefix_univ (σ : Fin (Fintype.card V) ≃ V) :
    enumPrefix σ (Fintype.card V) = Finset.univ := by
  ext v; simp [enumPrefix]

lemma enumPrefix_succ (σ : Fin (Fintype.card V) ≃ V) {k : ℕ} (hk : k < Fintype.card V) :
    enumPrefix σ (k + 1) = insert (σ ⟨k, hk⟩) (enumPrefix σ k) := by
  ext v
  simp only [enumPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hlt
    by_cases heq : (σ.symm v).1 = k
    · left
      have : σ.symm v = ⟨k, hk⟩ := Fin.ext heq
      rw [← this, Equiv.apply_symm_apply]
    · right; omega
  · rintro (rfl | hlt)
    · simp
    · omega

omit [DecidableEq V] in
lemma notMem_enumPrefix (σ : Fin (Fintype.card V) ≃ V) {k : ℕ} (hk : k < Fintype.card V) :
    σ ⟨k, hk⟩ ∉ enumPrefix σ k := by
  simp [enumPrefix]

lemma card_enumPrefix (σ : Fin (Fintype.card V) ≃ V) {k : ℕ} (hk : k ≤ Fintype.card V) :
    (enumPrefix σ k).card = k := by
  induction k with
  | zero => simp [enumPrefix_zero]
  | succ k ih =>
    have hlt : k < Fintype.card V := by omega
    rw [enumPrefix_succ σ hlt, Finset.card_insert_of_notMem (notMem_enumPrefix σ hlt),
      ih (by omega)]

/-- Any two non-increasing enumerations of `x : V → ℝ` produce identical sorted values. -/
private lemma decreasing_equiv_apply_eq (x : V → ℝ)
    {σ τ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ i j, i ≤ j → x (σ j) ≤ x (σ i))
    (hτ : ∀ i j, i ≤ j → x (τ j) ≤ x (τ i))
    (k : Fin (Fintype.card V)) :
    x (σ k) = x (τ k) := by
  have hle : ∀ (α β : Fin (Fintype.card V) ≃ V),
      (∀ i j, i ≤ j → x (α j) ≤ x (α i)) →
      (∀ i j, i ≤ j → x (β j) ≤ x (β i)) →
      x (α k) ≤ x (β k) := by
    intro α β hα hβ
    by_contra hlt
    push Not at hlt
    have hsub : enumPrefix α (k.1 + 1) ⊆ enumPrefix β k.1 := by
      intro v hv
      simp only [enumPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hv_ge : x (α k) ≤ x v := by
        have h1 : α.symm v ≤ k := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hv)
        simpa [Equiv.apply_symm_apply] using hα (α.symm v) k h1
      by_contra hge
      push Not at hge
      have h2 : k ≤ β.symm v := Fin.mk_le_mk.mpr hge
      have hv_le : x v ≤ x (β k) := by
        simpa [Equiv.apply_symm_apply] using hβ k (β.symm v) h2
      linarith
    have hcard := Finset.card_le_card hsub
    rw [card_enumPrefix α (by omega), card_enumPrefix β (by omega)] at hcard
    omega
  exact le_antisymm (hle σ τ hσ hτ) (hle τ σ hτ hσ)

/-- Telescoping Lovász extension evaluated along a given enumeration `σ : Fin |V| ≃ V`. -/
noncomputable def lovaszExtWith (f : Finset V → ℝ) (σ : Fin (Fintype.card V) ≃ V)
    (x : V → ℝ) : ℝ :=
  ∑ k : Fin (Fintype.card V),
    (x (σ k) - if h : k.1 + 1 < Fintype.card V then x (σ ⟨k.1 + 1, h⟩) else 0) *
      f (enumPrefix σ (k.1 + 1))

/-- Permutation independence of `lovaszExtWith` across ALL non-increasing enumerations of `x`
(valid for any set function `f : Finset V → ℝ`, without requiring submodularity). -/
lemma lovaszExtWith_eq_of_decreasing (f : Finset V → ℝ) (x : V → ℝ)
    {σ τ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ i j, i ≤ j → x (σ j) ≤ x (σ i))
    (hτ : ∀ i j, i ≤ j → x (τ j) ≤ x (τ i)) :
    lovaszExtWith f σ x = lovaszExtWith f τ x := by
  unfold lovaszExtWith
  refine Finset.sum_congr rfl fun k _ => ?_
  have hval := decreasing_equiv_apply_eq x hσ hτ
  by_cases hlt : k.1 + 1 < Fintype.card V
  · simp only [hlt, ↓reduceDIte, hval k, hval ⟨k.1 + 1, hlt⟩]
    by_cases heq : x (τ k) = x (τ ⟨k.1 + 1, hlt⟩)
    · rw [heq, sub_self, zero_mul, zero_mul]
    · have hle_k : x (τ ⟨k.1 + 1, hlt⟩) ≤ x (τ k) :=
        hτ k ⟨k.1 + 1, hlt⟩ (Nat.le_succ k.1)
      have hstrict : x (τ ⟨k.1 + 1, hlt⟩) < x (τ k) := lt_of_le_of_ne hle_k (Ne.symm heq)
      have hpref_eq : enumPrefix σ (k.1 + 1) = enumPrefix τ (k.1 + 1) := by
        have hchar : ∀ (α : Fin (Fintype.card V) ≃ V),
            (∀ i j, i ≤ j → x (α j) ≤ x (α i)) →
            (∀ i, x (α i) = x (τ i)) →
            enumPrefix α (k.1 + 1) = Finset.univ.filter (fun v => x (τ k) ≤ x v) := by
          intro α hα hαeq
          ext v
          simp only [enumPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hv
            have h1 : α.symm v ≤ k := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hv)
            have h2 := hα (α.symm v) k h1
            simpa [Equiv.apply_symm_apply, hαeq k] using h2
          · intro hv
            by_contra hge
            push Not at hge
            have h1 : ⟨k.1 + 1, hlt⟩ ≤ α.symm v := Fin.mk_le_mk.mpr hge
            have h2 := hα ⟨k.1 + 1, hlt⟩ (α.symm v) h1
            simp only [Equiv.apply_symm_apply, hαeq ⟨k.1 + 1, hlt⟩] at h2
            linarith
        rw [hchar σ hσ hval, hchar τ hτ (fun _ => rfl)]
      rw [hpref_eq]
  · have hEqN : k.1 + 1 = Fintype.card V := by omega
    simp only [hlt, ↓reduceDIte, hval k]
    rw [hEqN, enumPrefix_univ, enumPrefix_univ]

/-- **Lovász Extension** of an arbitrary set function `f : Finset V → ℝ` at `x : V → ℝ`. -/
noncomputable def lovaszExtFn (f : Finset V → ℝ) (x : V → ℝ) : ℝ :=
  lovaszExtWith f (Classical.choose (exists_decreasing_equiv x)) x

/-- Exact formula for `lovaszExtFn` using any non-increasing enumeration `σ` of `x`. -/
theorem lovaszExtFn_eq_of_decreasing (f : Finset V → ℝ) (x : V → ℝ)
    (σ : Fin (Fintype.card V) ≃ V)
    (hσ : ∀ i j : Fin (Fintype.card V), i ≤ j → x (σ j) ≤ x (σ i)) :
    lovaszExtFn f x = lovaszExtWith f σ x :=
  lovaszExtWith_eq_of_decreasing f x (Classical.choose_spec (exists_decreasing_equiv x)) hσ

/-- **Lovász Extension** of a `SubmodularFn V`. -/
noncomputable def lovaszExt (f : SubmodularFn V) (x : V → ℝ) : ℝ :=
  lovaszExtFn f.val x

/-- Greedy base vector `y_σ(v) = f(P_σ(σ⁻¹(v)+1)) - f(P_σ(σ⁻¹(v)))` along enumeration `σ`. -/
noncomputable def greedyBaseVec (f : Finset V → ℝ) (σ : Fin (Fintype.card V) ≃ V) : V → ℝ :=
  fun v => f (enumPrefix σ ((σ.symm v).1 + 1)) - f (enumPrefix σ (σ.symm v).1)

lemma sum_enumPrefix_greedyBaseVec {f : Finset V → ℝ} (hf0 : f ∅ = 0)
    (σ : Fin (Fintype.card V) ≃ V) {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∑ v ∈ enumPrefix σ k, greedyBaseVec f σ v = f (enumPrefix σ k) := by
  induction k with
  | zero => simp [enumPrefix_zero, hf0]
  | succ k ih =>
    have hlt : k < Fintype.card V := by omega
    rw [enumPrefix_succ σ hlt, Finset.sum_insert (notMem_enumPrefix σ hlt), ih (by omega)]
    simp only [greedyBaseVec, Equiv.symm_apply_apply, ← enumPrefix_succ σ hlt]
    ring

lemma sum_univ_greedyBaseVec {f : Finset V → ℝ} (hf0 : f ∅ = 0)
    (σ : Fin (Fintype.card V) ≃ V) :
    ∑ v : V, greedyBaseVec f σ v = f Finset.univ := by
  have h := sum_enumPrefix_greedyBaseVec hf0 σ le_rfl
  simpa [enumPrefix_univ] using h

/-- For a submodular function `f`, EVERY greedy base vector `y_σ` lies in the base polyhedron
`B(f)`. -/
theorem greedyBaseVec_inBasePoly (f : SubmodularFn V) (σ : Fin (Fintype.card V) ≃ V) :
    InBasePoly f (greedyBaseVec f.val σ) := by
  refine ⟨fun S => ?_, sum_univ_greedyBaseVec f.val_empty σ⟩
  have hind : ∀ k : ℕ, k ≤ Fintype.card V →
      ∑ v ∈ S ∩ enumPrefix σ k, greedyBaseVec f.val σ v ≤ f.val (S ∩ enumPrefix σ k) := by
    intro k
    induction k with
    | zero =>
      intro _; simp [enumPrefix_zero, f.val_empty]
    | succ k ih =>
      intro hk
      have hlt : k < Fintype.card V := by omega
      have hih := ih (by omega)
      let ek : V := σ ⟨k, hlt⟩
      have hPs : enumPrefix σ (k + 1) = insert ek (enumPrefix σ k) := enumPrefix_succ σ hlt
      have hek_not : ek ∉ enumPrefix σ k := notMem_enumPrefix σ hlt
      by_cases hekS : ek ∈ S
      · have hEq : S ∩ enumPrefix σ (k + 1) = insert ek (S ∩ enumPrefix σ k) := by
          rw [hPs]; ext v; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hvS, rfl | hvP⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hvS, hvP⟩
          · rintro (rfl | ⟨hvS, hvP⟩)
            · exact ⟨hekS, Or.inl rfl⟩
            · exact ⟨hvS, Or.inr hvP⟩
        have hnot_inter : ek ∉ S ∩ enumPrefix σ k := fun h => hek_not (Finset.mem_inter.mp h).2
        rw [hEq, Finset.sum_insert hnot_inter]
        have hgk : greedyBaseVec f.val σ ek =
            f.val (enumPrefix σ (k + 1)) - f.val (enumPrefix σ k) := by
          simp [greedyBaseVec, ek]
        have hsub := f.submodular (S ∩ enumPrefix σ (k + 1)) (enumPrefix σ k)
        have hinter : (S ∩ enumPrefix σ (k + 1)) ∩ enumPrefix σ k = S ∩ enumPrefix σ k := by
          rw [hEq]; ext v; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | ⟨hvS, hvP⟩, hvP'⟩
            · exact (hek_not hvP').elim
            · exact ⟨hvS, hvP⟩
          · rintro ⟨hvS, hvP⟩
            exact ⟨Or.inr ⟨hvS, hvP⟩, hvP⟩
        have hunion : (S ∩ enumPrefix σ (k + 1)) ∪ enumPrefix σ k = enumPrefix σ (k + 1) := by
          rw [hEq, hPs]; ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]
          constructor
          · rintro ((rfl | ⟨_, hvP⟩) | hvP)
            · exact Or.inl rfl
            · exact Or.inr hvP
            · exact Or.inr hvP
          · rintro (rfl | hvP)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr hvP
        rw [hinter, hunion] at hsub
        rw [hgk, ← hEq]
        linarith
      · have hEq : S ∩ enumPrefix σ (k + 1) = S ∩ enumPrefix σ k := by
          rw [hPs]; ext v; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hvS, rfl | hvP⟩
            · exact (hekS hvS).elim
            · exact ⟨hvS, hvP⟩
          · rintro ⟨hvS, hvP⟩
            exact ⟨hvS, Or.inr hvP⟩
        rw [hEq]
        exact hih
  have hfull := hind (Fintype.card V) le_rfl
  rw [enumPrefix_univ, Finset.inter_univ] at hfull
  exact hfull

/-- Abel summation by parts on `Fin m`. -/
private lemma abel_summation_fin {m : ℕ} (a z : Fin m → ℝ) :
    ∑ i : Fin m, z i * a i =
      ∑ j : Fin m,
        (a j - if h : j.1 + 1 < m then a ⟨j.1 + 1, h⟩ else 0) *
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 ≤ j.1), z i) := by
  let δ : Fin m → ℝ := fun j => a j - if h : j.1 + 1 < m then a ⟨j.1 + 1, h⟩ else 0
  have htel : ∀ d : ℕ, ∀ i : Fin m, m - 1 - i.1 = d →
      a i = ∑ j ∈ Finset.univ.filter (fun j : Fin m => i.1 ≤ j.1), δ j := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hlast : ¬ (i.1 + 1 < m) := by omega
      have hfilt : Finset.univ.filter (fun j : Fin m => i.1 ≤ j.1) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hle; apply Fin.ext; omega
        · rintro rfl; exact le_rfl
      rw [hfilt, Finset.sum_singleton]
      simp [δ, hlast]
    | succ d ih =>
      intro i hi
      have hlt : i.1 + 1 < m := by omega
      let i' : Fin m := ⟨i.1 + 1, hlt⟩
      have hfilt : Finset.univ.filter (fun j : Fin m => i.1 ≤ j.1) =
          insert i (Finset.univ.filter (fun j : Fin m => i'.1 ≤ j.1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i']
        constructor
        · intro hle
          by_cases heq : j.1 = i.1
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (by omega)
        · rintro (rfl | hle)
          · exact le_rfl
          · omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin m => i'.1 ≤ j.1) := by
        simp [i']
      rw [hfilt, Finset.sum_insert hnot, ← ih i' (by simp [i']; omega)]
      simp only [δ, hlt, ↓reduceDIte, i']
      ring
  calc ∑ i : Fin m, z i * a i
      = ∑ i : Fin m, z i * (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.1 ≤ j.1), δ j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [htel (m - 1 - i.1) i rfl]
    _ = ∑ i : Fin m, ∑ j : Fin m, if i.1 ≤ j.1 then δ j * z i else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
    _ = ∑ j : Fin m, ∑ i : Fin m, if i.1 ≤ j.1 then δ j * z i else 0 := Finset.sum_comm
    _ = ∑ j : Fin m, δ j * (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 ≤ j.1), z i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]

omit [DecidableEq V] in
/-- Abel summation identity expressing `y ⬝ᵥ x` along any enumeration `σ : Fin |V| ≃ V`. -/
lemma dotProduct_eq_abel_enumPrefix (σ : Fin (Fintype.card V) ≃ V) (y x : V → ℝ) :
    y ⬝ᵥ x =
      ∑ k : Fin (Fintype.card V),
        (x (σ k) - if h : k.1 + 1 < Fintype.card V then x (σ ⟨k.1 + 1, h⟩) else 0) *
          (∑ v ∈ enumPrefix σ (k.1 + 1), y v) := by
  have hcomp : y ⬝ᵥ x = ∑ i : Fin (Fintype.card V), y (σ i) * x (σ i) := by
    unfold dotProduct
    exact (Equiv.sum_comp σ (fun v => y v * x v)).symm
  rw [hcomp, abel_summation_fin (fun i => x (σ i)) (fun i => y (σ i))]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_bij (fun (i : Fin (Fintype.card V)) _ => σ i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [enumPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    omega
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro v hv
    simp only [enumPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨σ.symm v, ?_, Equiv.apply_symm_apply σ v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro _ _; rfl

lemma greedyBaseVec_dotProduct_eq_lovaszExtWith {f : Finset V → ℝ} (hf0 : f ∅ = 0)
    (σ : Fin (Fintype.card V) ≃ V) (x : V → ℝ) :
    greedyBaseVec f σ ⬝ᵥ x = lovaszExtWith f σ x := by
  rw [dotProduct_eq_abel_enumPrefix σ (greedyBaseVec f σ) x]
  unfold lovaszExtWith
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_enumPrefix_greedyBaseVec hf0 σ (by omega)]

/-- **Edmonds Base-Polyhedron Greedy / Support-Function Formula:**
For every `f : SubmodularFn V` and every `x : V → ℝ`, there exists a greedy base vector
`y_x ∈ B(f)` attaining `y_x ⬝ᵥ x = lovaszExt f x` and dominating `y ⬝ᵥ x` over all `y ∈ B(f)`. -/
theorem lovaszExt_eq_sup_basePoly (f : SubmodularFn V) (x : V → ℝ) :
    ∃ y_x : V → ℝ,
      InBasePoly f y_x ∧
      y_x ⬝ᵥ x = lovaszExt f x ∧
      ∀ y : V → ℝ, InBasePoly f y → y ⬝ᵥ x ≤ lovaszExt f x := by
  obtain ⟨σ, hσ⟩ := exists_decreasing_equiv x
  refine ⟨greedyBaseVec f.val σ, greedyBaseVec_inBasePoly f σ, ?_, ?_⟩
  · rw [greedyBaseVec_dotProduct_eq_lovaszExtWith f.val_empty σ x,
      ← lovaszExtFn_eq_of_decreasing f.val x σ hσ]
    rfl
  · intro y hy
    rw [lovaszExt, lovaszExtFn_eq_of_decreasing f.val x σ hσ, dotProduct_eq_abel_enumPrefix σ y x]
    unfold lovaszExtWith
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hlt : k.1 + 1 < Fintype.card V
    · simp only [hlt, ↓reduceDIte]
      have hdiff_nn : 0 ≤ x (σ k) - x (σ ⟨k.1 + 1, hlt⟩) :=
        sub_nonneg.mpr (hσ k ⟨k.1 + 1, hlt⟩ (Nat.le_succ k.1))
      exact mul_le_mul_of_nonneg_left (hy.1 (enumPrefix σ (k.1 + 1))) hdiff_nn
    · have hEqN : k.1 + 1 = Fintype.card V := by omega
      simp only [hlt, ↓reduceDIte]
      rw [hEqN, enumPrefix_univ, hy.2]

/-- Basic properties of the Lovász extension: zero, positive homogeneity, constant shift,
and superlevel layer-cake representation on `ℤ`. -/
@[simp]
theorem lovaszExtFn_zero (f : Finset V → ℝ) : lovaszExtFn f 0 = 0 := by
  obtain ⟨σ, hσ⟩ := exists_decreasing_equiv (0 : V → ℝ)
  rw [lovaszExtFn_eq_of_decreasing f 0 σ hσ]
  unfold lovaszExtWith
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs <;> simp

@[simp]
theorem lovaszExt_zero (f : SubmodularFn V) : lovaszExt f 0 = 0 :=
  lovaszExtFn_zero f.val

/-- Positive homogeneity: `lovaszExtFn f (c • x) = c * lovaszExtFn f x` for all `0 ≤ c`. -/
theorem lovaszExtFn_posHomog (f : Finset V → ℝ) {c : ℝ} (hc : 0 ≤ c) (x : V → ℝ) :
    lovaszExtFn f (c • x) = c * lovaszExtFn f x := by
  obtain ⟨σ, hσ⟩ := exists_decreasing_equiv x
  have hσc : ∀ i j, i ≤ j → (c • x) (σ j) ≤ (c • x) (σ i) := fun i j hij =>
    mul_le_mul_of_nonneg_left (hσ i j hij) hc
  rw [lovaszExtFn_eq_of_decreasing f (c • x) σ hσc,
    lovaszExtFn_eq_of_decreasing f x σ hσ]
  unfold lovaszExtWith
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem lovaszExt_posHomog (f : SubmodularFn V) {c : ℝ} (hc : 0 ≤ c) (x : V → ℝ) :
    lovaszExt f (c • x) = c * lovaszExt f x :=
  lovaszExtFn_posHomog f.val hc x

/-- Constant-shift equivariance: adding a constant `c` to every coordinate shifts `lovaszExtFn f`
by `c * f univ`. -/
theorem lovaszExtFn_add_const {f : Finset V → ℝ} (hf0 : f ∅ = 0) (x : V → ℝ) (c : ℝ) :
    lovaszExtFn f (fun i => x i + c) = lovaszExtFn f x + c * f Finset.univ := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    have huniv : (Finset.univ : Finset V) = ∅ := Finset.univ_eq_empty
    obtain ⟨σ, hσ⟩ := exists_decreasing_equiv x
    have hσ' : ∀ i j, i ≤ j → x (σ j) + c ≤ x (σ i) + c := fun i j hij => by
      linarith [hσ i j hij]
    rw [lovaszExtFn_eq_of_decreasing f _ σ hσ', lovaszExtFn_eq_of_decreasing f x σ hσ]
    unfold lovaszExtWith
    simp [hf0]
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV
    obtain ⟨σ, hσ⟩ := exists_decreasing_equiv x
    have hσ' : ∀ i j, i ≤ j → x (σ j) + c ≤ x (σ i) + c := fun i j hij => by
      linarith [hσ i j hij]
    rw [lovaszExtFn_eq_of_decreasing f _ σ hσ', lovaszExtFn_eq_of_decreasing f x σ hσ]
    unfold lovaszExtWith
    let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    have hterm : ∀ k : Fin (Fintype.card V),
        ((x (σ k) + c) - if h : k.1 + 1 < Fintype.card V then x (σ ⟨k.1 + 1, h⟩) + c else 0) *
            f (enumPrefix σ (k.1 + 1)) =
        (x (σ k) - if h : k.1 + 1 < Fintype.card V then x (σ ⟨k.1 + 1, h⟩) else 0) *
            f (enumPrefix σ (k.1 + 1)) +
        if k = last then c * f Finset.univ else 0 := by
      intro k
      by_cases hlt : k.1 + 1 < Fintype.card V
      · have hne : k ≠ last := by
          intro h; subst h; simp only [last] at hlt; omega
        simp only [hlt, ↓reduceDIte, hne, ↓reduceIte]
        ring
      · have hEq : k = last := Fin.ext (by simp [last]; omega)
        have hEqN : k.1 + 1 = Fintype.card V := by omega
        simp only [hlt, ↓reduceDIte]
        rw [hEqN, enumPrefix_univ]
        simp only [hEq, ↓reduceIte]
        ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

theorem lovaszExt_add_const (f : SubmodularFn V) (x : V → ℝ) (c : ℝ) :
    lovaszExt f (fun i => x i + c) = lovaszExt f x + c * f.val Finset.univ :=
  lovaszExtFn_add_const f.val_empty x c

/-- Helper: splitting a sum over `Finset.Ioc a c` at an intermediate point `a ≤ b ≤ c`. -/
private lemma sum_Ioc_int_add_sum_Ioc_int {α : Type*} [AddCommMonoid α] (g : ℤ → α)
    {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ t ∈ Finset.Ioc a b, g t) + (∑ t ∈ Finset.Ioc b c, g t) =
      ∑ t ∈ Finset.Ioc a c, g t := by
  have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
    refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
    have h1 := (Finset.mem_Ioc.mp ht1).2
    have h2 := (Finset.mem_Ioc.mp ht2).1
    omega
  have hunion : Finset.Ioc a b ∪ Finset.Ioc b c = Finset.Ioc a c := by
    ext t
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

/-- **Superlevel Layer-Cake Formula for Integer Vectors:**
For any normalized set function `f : Finset V → ℝ` (`f ∅ = 0`), any integer vector `x : V → ℤ`,
and any bounds `L ≤ U` with `∀ v, L ≤ x v ∧ x v ≤ U`:
`lovaszExtFn f (fun v => (x v : ℝ)) = L * f univ + ∑ t ∈ Ioc L U, f {v | t ≤ x v}`. -/
theorem lovaszExtFn_int_eq_sum_superlevel {f : Finset V → ℝ} (hf0 : f ∅ = 0)
    (x : V → ℤ) {L U : ℤ} (hbound : ∀ v : V, L ≤ x v ∧ x v ≤ U) :
    lovaszExtFn f (fun v => (x v : ℝ)) =
      (L : ℝ) * f Finset.univ +
        ∑ t ∈ Finset.Ioc L U, f (Finset.univ.filter fun v => t ≤ x v) := by
  let n := Fintype.card V
  by_cases hn : n = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    have huniv : (Finset.univ : Finset V) = ∅ := Finset.univ_eq_empty
    have hfilt : ∀ t : ℤ, Finset.univ.filter (fun v : V => t ≤ x v) = ∅ := fun t => by
      ext v; exact IsEmpty.elim ‹IsEmpty V› v
    obtain ⟨σ, hσ⟩ := exists_decreasing_equiv (fun v => (x v : ℝ))
    rw [lovaszExtFn_eq_of_decreasing f _ σ hσ]
    unfold lovaszExtWith
    simp [hf0]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨σ, hσ⟩ := exists_decreasing_equiv (fun v => (x v : ℝ))
    have hσZ : ∀ i j : Fin n, i ≤ j → x (σ j) ≤ x (σ i) := fun i j hij => by
      exact_mod_cast hσ i j hij
    rw [lovaszExtFn_eq_of_decreasing f _ σ hσ]
    unfold lovaszExtWith
    let b : ℕ → ℤ := fun k => if h : k < n then x (σ ⟨k, h⟩) else L
    have hb_anti : ∀ k : ℕ, k < n → b (k + 1) ≤ b k := by
      intro k hk
      by_cases hk1 : k + 1 < n
      · simp only [b, hk, hk1, ↓reduceDIte]
        exact hσZ ⟨k, hk⟩ ⟨k + 1, hk1⟩ (Nat.le_succ k)
      · simp only [b, hk, hk1, ↓reduceDIte]
        exact (hbound (σ ⟨k, hk⟩)).1
    have hb_ge_L : ∀ k : ℕ, k ≤ n → L ≤ b k := by
      intro k hk
      by_cases hlt : k < n
      · simp only [b, hlt, ↓reduceDIte]
        exact (hbound (σ ⟨k, hlt⟩)).1
      · simp only [b, hlt, ↓reduceDIte, le_rfl]
    -- Sum over `Ioc (b k) U` for `k = 0 .. n`
    have htel : ∀ k : ℕ, k ≤ n →
        ∑ t ∈ Finset.Ioc (b k) U, f (Finset.univ.filter fun v => t ≤ x v) =
          ∑ j : Fin n,
            if j.1 < k then
              ((b j.1 : ℝ) - (b (j.1 + 1) : ℝ)) * f (enumPrefix σ (j.1 + 1))
            else 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        have hzero : ∑ t ∈ Finset.Ioc (b 0) U, f (Finset.univ.filter fun v => t ≤ x v) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have htgt : b 0 < t := (Finset.mem_Ioc.mp ht).1
          simp only [b, hn_pos, ↓reduceDIte] at htgt
          have hempty : Finset.univ.filter (fun v => t ≤ x v) = ∅ := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_le]
            have hle := hσZ ⟨0, hn_pos⟩ (σ.symm v) (Nat.zero_le _)
            simp only [Equiv.apply_symm_apply] at hle
            omega
          rw [hempty, hf0]
        rw [hzero]
        simp
      | succ k ih =>
        intro hk
        have hklt : k < n := by omega
        have hbU : b k ≤ U := by
          simp only [b, hklt, ↓reduceDIte]
          exact (hbound (σ ⟨k, hklt⟩)).2
        rw [← sum_Ioc_int_add_sum_Ioc_int _ (hb_anti k hklt) hbU, ih (by omega)]
        -- Evaluate `Ioc (b (k+1)) (b k)`
        have hslice : ∑ t ∈ Finset.Ioc (b (k + 1)) (b k),
            f (Finset.univ.filter fun v => t ≤ x v) =
            ((b k : ℝ) - (b (k + 1) : ℝ)) * f (enumPrefix σ (k + 1)) := by
          have hconst : ∀ t ∈ Finset.Ioc (b (k + 1)) (b k),
              Finset.univ.filter (fun v => t ≤ x v) = enumPrefix σ (k + 1) := by
            intro t ht
            have ht1 := (Finset.mem_Ioc.mp ht).1
            have ht2 := (Finset.mem_Ioc.mp ht).2
            simp only [b, hklt, ↓reduceDIte] at ht2
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, enumPrefix]
            constructor
            · intro htx
              by_contra hge
              push Not at hge
              have hk1lt : k + 1 < n := by
                have := (σ.symm v).2
                omega
              simp only [b, hk1lt, ↓reduceDIte] at ht1
              have hle := hσZ ⟨k + 1, hk1lt⟩ (σ.symm v) (Fin.mk_le_mk.mpr hge)
              simp only [Equiv.apply_symm_apply] at hle
              omega
            · intro hltv
              have hle := hσZ (σ.symm v) ⟨k, hklt⟩ (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hltv))
              simp only [Equiv.apply_symm_apply] at hle
              omega
          rw [Finset.sum_congr rfl fun t ht => by rw [hconst t ht],
            Finset.sum_const, nsmul_eq_mul, Int.card_Ioc]
          have hle_b := hb_anti k hklt
          have hcast : (((b k - b (k + 1)).toNat : ℕ) : ℝ) = (b k : ℝ) - (b (k + 1) : ℝ) := by
            have h1 : ((b k - b (k + 1)).toNat : ℤ) = b k - b (k + 1) :=
              Int.toNat_of_nonneg (by omega)
            exact_mod_cast h1
          rw [hcast]
        rw [hslice]
        -- Combine into the `Fin n` indicator sum
        let kf : Fin n := ⟨k, hklt⟩
        have hstep : (∑ j : Fin n, if j.1 < k + 1 then
              ((b j.1 : ℝ) - (b (j.1 + 1) : ℝ)) * f (enumPrefix σ (j.1 + 1)) else 0) =
            (∑ j : Fin n, if j.1 < k then
              ((b j.1 : ℝ) - (b (j.1 + 1) : ℝ)) * f (enumPrefix σ (j.1 + 1)) else 0) +
            ((b k : ℝ) - (b (k + 1) : ℝ)) * f (enumPrefix σ (k + 1)) := by
          have hpt : ∀ j : Fin n,
              (if j.1 < k + 1 then
                ((b j.1 : ℝ) - (b (j.1 + 1) : ℝ)) * f (enumPrefix σ (j.1 + 1)) else 0) =
              (if j.1 < k then
                ((b j.1 : ℝ) - (b (j.1 + 1) : ℝ)) * f (enumPrefix σ (j.1 + 1)) else 0) +
              (if j = kf then
                ((b k : ℝ) - (b (k + 1) : ℝ)) * f (enumPrefix σ (k + 1)) else 0) := by
            intro j
            by_cases hlt1 : j.1 < k
            · have hlt2 : j.1 < k + 1 := by omega
              have hne : j ≠ kf := fun h => by subst h; simp only [kf] at hlt1; omega
              simp [hlt1, hlt2, hne]
            · by_cases heq : j = kf
              · subst heq
                simp [kf]
              · have hne_val : j.1 ≠ k := fun h => heq (Fin.ext h)
                have hnot2 : ¬ (j.1 < k + 1) := by omega
                simp [hlt1, hnot2, heq]
          simp_rw [hpt]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        linarith
    have hfull := htel n le_rfl
    have hbn : b n = L := by simp [b]
    rw [hbn] at hfull
    rw [hfull]
    -- Compare the `n`-sum plus `L * f univ` against `lovaszExtWith`
    let last : Fin n := ⟨n - 1, by omega⟩
    have hlast_eq : (∑ j : Fin n,
          (if j.1 < n then ((b j.1 : ℝ) - (b (j.1 + 1) : ℝ)) * f (enumPrefix σ (j.1 + 1)) else 0)) +
        (L : ℝ) * f Finset.univ =
      ∑ j : Fin n,
        ((x (σ j) : ℝ) - if h : j.1 + 1 < n then (x (σ ⟨j.1 + 1, h⟩) : ℝ) else 0) *
          f (enumPrefix σ (j.1 + 1)) := by
      have hterm : ∀ j : Fin n,
          ((x (σ j) : ℝ) - if h : j.1 + 1 < n then (x (σ ⟨j.1 + 1, h⟩) : ℝ) else 0) *
            f (enumPrefix σ (j.1 + 1)) =
          (if j.1 < n then ((b j.1 : ℝ) - (b (j.1 + 1) : ℝ)) * f (enumPrefix σ (j.1 + 1)) else 0) +
          (if j = last then (L : ℝ) * f Finset.univ else 0) := by
        intro j
        have hjlt : j.1 < n := j.2
        simp only [hjlt, ↓reduceIte, b, ↓reduceDIte]
        by_cases hj1 : j.1 + 1 < n
        · have hne : j ≠ last := fun h => by subst h; simp only [last] at hj1; omega
          simp only [hj1, ↓reduceDIte, hne, ↓reduceIte]
          ring
        · have hEq : j = last := Fin.ext (by simp [last]; omega)
          have hEqN : j.1 + 1 = n := by omega
          simp only [hj1, ↓reduceDIte]
          rw [hEqN, enumPrefix_univ]
          simp only [hEq, ↓reduceIte]
          ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    linarith

/-- Indicator evaluation: `lovaszExtFn f (indR S) = f S` whenever `f ∅ = 0`. -/
theorem lovaszExtFn_indicator {f : Finset V → ℝ} (hf0 : f ∅ = 0) (S : Finset V) :
    lovaszExtFn f (indR S) = f S := by
  let xZ : V → ℤ := fun v => if v ∈ S then 1 else 0
  have hcast : (fun v => (xZ v : ℝ)) = indR S := by
    funext v; simp [xZ, indR]
  rw [← hcast, lovaszExtFn_int_eq_sum_superlevel hf0 xZ (L := 0) (U := 1)
    (fun v => by simp only [xZ]; split_ifs <;> omega)]
  have hIoc : Finset.Ioc (0 : ℤ) 1 = {1} := by
    ext t; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
  rw [hIoc, Finset.sum_singleton]
  have hfilt : Finset.univ.filter (fun v : V => (1 : ℤ) ≤ xZ v) = S := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, xZ]
    split_ifs with h <;> simp [h]
  simp [hfilt]

theorem lovaszExt_indicator (f : SubmodularFn V) (S : Finset V) :
    lovaszExt f (indR S) = f.val S :=
  lovaszExtFn_indicator f.val_empty S

/-- Exact sum of two indicators under the Lovász extension:
`lovaszExtFn f (indR A + indR B) = f (A ∩ B) + f (A ∪ B)` whenever `f ∅ = 0`. -/
lemma lovaszExtFn_add_indicators {f : Finset V → ℝ} (hf0 : f ∅ = 0) (A B : Finset V) :
    lovaszExtFn f (indR A + indR B) = f (A ∩ B) + f (A ∪ B) := by
  let xZ : V → ℤ := fun v => (if v ∈ A then 1 else 0) + (if v ∈ B then 1 else 0)
  have hcast : (fun v => (xZ v : ℝ)) = indR A + indR B := by
    funext v; simp [xZ, indR]
  rw [← hcast, lovaszExtFn_int_eq_sum_superlevel hf0 xZ (L := 0) (U := 2)
    (fun v => by simp only [xZ]; split_ifs <;> omega)]
  have hIoc : Finset.Ioc (0 : ℤ) 2 = {1, 2} := by
    ext t; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIoc, Finset.sum_pair (by decide : (1 : ℤ) ≠ 2)]
  have hfilt1 : Finset.univ.filter (fun v : V => (1 : ℤ) ≤ xZ v) = A ∪ B := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, xZ]
    by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [hA, hB]
  have hfilt2 : Finset.univ.filter (fun v : V => (2 : ℤ) ≤ xZ v) = A ∩ B := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, xZ]
    by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [hA, hB]
  rw [hfilt1, hfilt2]
  ring

/-- **Lovász's Theorem (1983):**
A normalized set function `f : Finset V → ℝ` (`f ∅ = 0`) is submodular if and only if its
Lovász extension `lovaszExtFn f` is convex on `V → ℝ`. -/
theorem lovaszExt_convex_iff_submodular {f : Finset V → ℝ} (hf0 : f ∅ = 0) :
    (∀ A B : Finset V, f (A ∩ B) + f (A ∪ B) ≤ f A + f B) ↔
      ConvexOn ℝ Set.univ (lovaszExtFn f) := by
  constructor
  · intro hsub
    let F : SubmodularFn V := ⟨f, hf0, hsub⟩
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    obtain ⟨w, hwB, hw_eq, hw_dom⟩ := lovaszExt_eq_sup_basePoly F (a • x + b • y)
    have hx_le : w ⬝ᵥ x ≤ lovaszExt F x := by
      obtain ⟨_, _, _, hdom⟩ := lovaszExt_eq_sup_basePoly F x
      exact hdom w hwB
    have hy_le : w ⬝ᵥ y ≤ lovaszExt F y := by
      obtain ⟨_, _, _, hdom⟩ := lovaszExt_eq_sup_basePoly F y
      exact hdom w hwB
    have hlin : w ⬝ᵥ (a • x + b • y) = a * (w ⬝ᵥ x) + b * (w ⬝ᵥ y) := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
    change lovaszExt F (a • x + b • y) ≤ a * lovaszExt F x + b * lovaszExt F y
    rw [← hw_eq, hlin]
    nlinarith
  · intro hconv A B
    have hmid := hconv.2 (Set.mem_univ (indR A)) (Set.mem_univ (indR B))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hcomb : (1 / 2 : ℝ) • indR A + (1 / 2 : ℝ) • indR B =
        (1 / 2 : ℝ) • (indR A + indR B) := by
      funext v; simp [Pi.add_apply, Pi.smul_apply, indR]; split_ifs <;> ring
    rw [hcomb, lovaszExtFn_posHomog f (by norm_num), lovaszExtFn_add_indicators hf0 A B,
      lovaszExtFn_indicator hf0 A, lovaszExtFn_indicator hf0 B] at hmid
    simp only [smul_eq_mul] at hmid
    linarith

/-- Minimum value of a submodular function over all finite subsets `S : Finset V`. -/
noncomputable def minSetVal (f : SubmodularFn V) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f.val

lemma minSetVal_le (f : SubmodularFn V) (S : Finset V) : minSetVal f ≤ f.val S :=
  Finset.inf'_le f.val (Finset.mem_univ S)

lemma exists_minSetVal (f : SubmodularFn V) : ∃ S : Finset V, f.val S = minSetVal f := by
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f.val
  exact ⟨S, hS.symm⟩

/-- Every fractional vector `x ∈ [0, 1]^V` satisfies `minSetVal f ≤ lovaszExt f x`. -/
lemma minSetVal_le_lovaszExt_unitCube (f : SubmodularFn V) {x : V → ℝ}
    (hx : ∀ i : V, 0 ≤ x i ∧ x i ≤ 1) :
    minSetVal f ≤ lovaszExt f x := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    have h0 : minSetVal f ≤ 0 := by
      simpa [f.val_empty] using minSetVal_le f ∅
    obtain ⟨σ, hσ⟩ := exists_decreasing_equiv x
    rw [lovaszExt, lovaszExtFn_eq_of_decreasing f.val x σ hσ]
    unfold lovaszExtWith
    simpa using h0
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hV
    obtain ⟨σ, hσ⟩ := exists_decreasing_equiv x
    rw [lovaszExt, lovaszExtFn_eq_of_decreasing f.val x σ hσ]
    unfold lovaszExtWith
    have hcoeff_nn : ∀ k : Fin (Fintype.card V),
        0 ≤ x (σ k) - if h : k.1 + 1 < Fintype.card V then x (σ ⟨k.1 + 1, h⟩) else 0 := by
      intro k
      split_ifs with hlt
      · exact sub_nonneg.mpr (hσ k ⟨k.1 + 1, hlt⟩ (Nat.le_succ k.1))
      · linarith [(hx (σ k)).1]
    have hsum_coeff :
        ∑ k : Fin (Fintype.card V),
          (x (σ k) - if h : k.1 + 1 < Fintype.card V then x (σ ⟨k.1 + 1, h⟩) else 0) =
        x (σ ⟨0, hpos⟩) := by
      have htel : ∀ d : ℕ, ∀ i : Fin (Fintype.card V), Fintype.card V - 1 - i.1 = d →
          ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) => i.1 ≤ k.1),
            (x (σ k) - if h : k.1 + 1 < Fintype.card V then x (σ ⟨k.1 + 1, h⟩) else 0) =
          x (σ i) := by
        intro d
        induction d with
        | zero =>
          intro i hi
          have hlast : ¬ (i.1 + 1 < Fintype.card V) := by omega
          have hfilt : Finset.univ.filter (fun k : Fin (Fintype.card V) => i.1 ≤ k.1) = {i} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro h; exact Fin.ext (by omega)
            · rintro rfl; exact le_rfl
          rw [hfilt, Finset.sum_singleton]
          simp [hlast]
        | succ d ih =>
          intro i hi
          have hlt : i.1 + 1 < Fintype.card V := by omega
          let i' : Fin (Fintype.card V) := ⟨i.1 + 1, hlt⟩
          have hfilt : Finset.univ.filter (fun k : Fin (Fintype.card V) => i.1 ≤ k.1) =
              insert i (Finset.univ.filter (fun k : Fin (Fintype.card V) => i'.1 ≤ k.1)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i']
            constructor
            · intro hle
              by_cases heq : k.1 = i.1
              · exact Or.inl (Fin.ext heq)
              · exact Or.inr (by omega)
            · rintro (rfl | hle)
              · exact le_rfl
              · omega
          have hnot : i ∉ Finset.univ.filter (fun k : Fin (Fintype.card V) => i'.1 ≤ k.1) := by
            simp [i']
          rw [hfilt, Finset.sum_insert hnot, ih i' (by simp [i']; omega)]
          simp only [hlt, ↓reduceDIte, i']
          ring
      have h0 := htel (Fintype.card V - 1) ⟨0, hpos⟩ (by simp)
      have hall : Finset.univ.filter (fun k : Fin (Fintype.card V) => (0 : ℕ) ≤ k.1) =
          Finset.univ := by
        ext k; simp
      simpa [hall] using h0
    have h0_ge : minSetVal f ≤ 0 := by
      simpa [f.val_empty] using minSetVal_le f ∅
    have h1 : (1 - x (σ ⟨0, hpos⟩)) * minSetVal f ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx (σ ⟨0, hpos⟩)).2) h0_ge
    have h2 : x (σ ⟨0, hpos⟩) * minSetVal f ≤
        ∑ k : Fin (Fintype.card V),
          (x (σ k) - if h : k.1 + 1 < Fintype.card V then x (σ ⟨k.1 + 1, h⟩) else 0) *
            f.val (enumPrefix σ (k.1 + 1)) := by
      rw [← hsum_coeff, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (minSetVal_le f (enumPrefix σ (k.1 + 1))) (hcoeff_nn k)
    linarith

/-- Weak duality for submodular function minimization over `B(f)`. -/
lemma sum_min_zero_le_of_inSubmodPoly (f : SubmodularFn V) {y : V → ℝ} (hy : InSubmodPoly f y)
    (S : Finset V) :
    ∑ i : V, min 0 (y i) ≤ f.val S := by
  calc ∑ i : V, min 0 (y i)
      ≤ ∑ i ∈ S, min 0 (y i) := by
          have hsplit := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i : V => min 0 (y i))
          have hnonpos : ∑ i ∈ Finset.univ \ S, min 0 (y i) ≤ 0 :=
            Finset.sum_nonpos fun i _ => min_le_left 0 (y i)
          linarith
    _ ≤ ∑ i ∈ S, y i := Finset.sum_le_sum fun i _ => min_le_right 0 (y i)
    _ ≤ f.val S := hy S

/-- **Edmonds–Lovász Submodular Function Minimization Duality (1970 / 1983):**
For every submodular function `f : SubmodularFn V`:
`min_{S : Finset V} f(S) = min_{x ∈ [0, 1]^V} lovaszExt f x = max_{y ∈ B(f)} ∑ i, min 0 (y i)`,
with exact attainment of both the discrete minimizer `S*` and the base-polyhedron dual maximizer
`y* ∈ B(f)` (proved directly via finite von Neumann minimax `DATG.Core.DPCG.vonNeumann_minimax`). -/
theorem lovasz_submodular_min_duality (f : SubmodularFn V) :
    (∃ S : Finset V, f.val S = minSetVal f) ∧
    (∀ S : Finset V, minSetVal f ≤ f.val S) ∧
    (∀ x : V → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → minSetVal f ≤ lovaszExt f x) ∧
    sInf {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ r = lovaszExt f x} = minSetVal f ∧
    (∃ y : V → ℝ, InBasePoly f y ∧ ∑ i : V, min 0 (y i) = minSetVal f) ∧
    (∀ y : V → ℝ, InBasePoly f y → ∑ i : V, min 0 (y i) ≤ minSetVal f) ∧
    sSup {r : ℝ | ∃ y : V → ℝ, InBasePoly f y ∧ r = ∑ i : V, min 0 (y i)} = minSetVal f := by
  -- Set up the finite game between subsets `R = Finset V` and permutations `A = Fin |V| ≃ V`.
  let R := Finset V
  let A := Fin (Fintype.card V) ≃ V
  have : Nonempty R := ⟨∅⟩
  have : Nonempty A := ⟨(Fintype.equivFin V).symm⟩
  let M : R → A → ℝ := fun S σ => ∑ i ∈ S, greedyBaseVec f.val σ i
  obtain ⟨α, hα⟩ := DATG.Core.DPCG.exists_rowMin_eq_vPrimal M
  obtain ⟨μ, hμ⟩ := DATG.Core.DPCG.exists_colMax_eq_vDual M
  have hminimax : DATG.Core.DPCG.vPrimal M = DATG.Core.DPCG.vDual M :=
    DATG.Core.DPCG.vonNeumann_minimax M
  -- Construct primal-optimal convex combination `y* ∈ B(f)` from `α : Simplex A`.
  let yStar : V → ℝ := fun i => ∑ σ : A, α σ * greedyBaseVec f.val σ i
  have hyStar_base : InBasePoly f yStar := by
    refine ⟨fun S => ?_, ?_⟩
    · calc ∑ i ∈ S, yStar i
          = ∑ σ : A, α σ * (∑ i ∈ S, greedyBaseVec f.val σ i) := by
              simp only [yStar, Finset.mul_sum]
              exact Finset.sum_comm
        _ ≤ ∑ σ : A, α σ * f.val S :=
              Finset.sum_le_sum fun σ _ =>
                mul_le_mul_of_nonneg_left ((greedyBaseVec_inBasePoly f σ).1 S) (α.nonneg σ)
        _ = f.val S := by rw [← Finset.sum_mul, α.sum_eq_one, one_mul]
    · calc ∑ i : V, yStar i
          = ∑ σ : A, α σ * (∑ i : V, greedyBaseVec f.val σ i) := by
              simp only [yStar, Finset.mul_sum]
              exact Finset.sum_comm
        _ = ∑ σ : A, α σ * f.val Finset.univ := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [(greedyBaseVec_inBasePoly f σ).2]
        _ = f.val Finset.univ := by rw [← Finset.sum_mul, α.sum_eq_one, one_mul]
  -- Lower bound `vPrimal M ≤ ∑ i, min 0 (yStar i)` via `S_neg = {i | yStar i < 0}`.
  let Sneg : Finset V := Finset.univ.filter fun i => yStar i < 0
  have hSneg_eq : ∑ i ∈ Sneg, yStar i = ∑ i : V, min 0 (yStar i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hlt : yStar i < 0
    · simp [hlt, min_eq_right (le_of_lt hlt)]
    · push Not at hlt
      simp [not_lt.mpr hlt, min_eq_left hlt]
  have hvP_le : DATG.Core.DPCG.vPrimal M ≤ ∑ i : V, min 0 (yStar i) := by
    rw [← hα, ← hSneg_eq]
    have hrow := DATG.Core.DPCG.rowMin_le M α Sneg
    have hmat : DATG.Core.DPCG.matVec M α Sneg = ∑ i ∈ Sneg, yStar i := by
      simp only [DATG.Core.DPCG.matVec, M, yStar, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
    linarith
  -- Construct fractional marginal `z ∈ [0, 1]^V` from `μ : Simplex R`.
  let z : V → ℝ := fun i => ∑ S : R, if i ∈ S then μ S else 0
  have hz_cube : ∀ i : V, 0 ≤ z i ∧ z i ≤ 1 := by
    intro i
    refine ⟨Finset.sum_nonneg fun S _ => by split_ifs; exact μ.nonneg S; exact le_rfl, ?_⟩
    calc z i ≤ ∑ S : R, μ S := Finset.sum_le_sum fun S _ => by
            split_ifs
            · exact le_rfl
            · exact μ.nonneg S
      _ = 1 := μ.sum_eq_one
  obtain ⟨σz, hσz⟩ := exists_decreasing_equiv z
  have hlov_le_vD : lovaszExt f z ≤ DATG.Core.DPCG.vDual M := by
    rw [← hμ]
    have hcol := DATG.Core.DPCG.le_colMax M μ σz
    have hmat : DATG.Core.DPCG.matTVec M μ σz = lovaszExt f z := by
      have hdot : greedyBaseVec f.val σz ⬝ᵥ z = lovaszExt f z := by
        rw [greedyBaseVec_dotProduct_eq_lovaszExtWith f.val_empty σz z,
          ← lovaszExtFn_eq_of_decreasing f.val z σz hσz]
        rfl
      rw [← hdot]
      simp only [DATG.Core.DPCG.matTVec, M, dotProduct, z, Finset.mul_sum, Finset.sum_mul]
      have hrewrite : ∀ S : R,
          ∑ i ∈ S, greedyBaseVec f.val σz i * μ S =
          ∑ i : V, if i ∈ S then greedyBaseVec f.val σz i * μ S else 0 := fun S => by
        rw [← Finset.sum_filter]
        congr 1; ext i; simp
      simp_rw [hrewrite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    linarith
  -- Weak duality bound on `yStar`.
  obtain ⟨Smin, hSmin⟩ := exists_minSetVal f
  have hweak_all : ∀ y : V → ℝ, InBasePoly f y → ∑ i : V, min 0 (y i) ≤ minSetVal f :=
    fun y hy => by
      rw [← hSmin]
      exact sum_min_zero_le_of_inSubmodPoly f hy.1 Smin
  have hyStar_eq : ∑ i : V, min 0 (yStar i) = minSetVal f := by
    have h1 := minSetVal_le_lovaszExt_unitCube f hz_cube
    have h2 := hweak_all yStar hyStar_base
    linarith
  -- Assemble all seven conclusions including `sInf` and `sSup`.
  have hInf : sInf {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ r = lovaszExt f x} =
      minSetVal f := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨minSetVal f, ?_⟩ ?_
      · rintro r ⟨x, hx, rfl⟩
        exact minSetVal_le_lovaszExt_unitCube f hx
      · refine ⟨indR Smin, fun i => by simp only [indR]; split_ifs <;> norm_num, ?_⟩
        rw [lovaszExt_indicator, hSmin]
    · refine le_csInf ⟨f.val Smin, indR Smin,
        fun i => by simp only [indR]; split_ifs <;> norm_num, (lovaszExt_indicator f Smin).symm⟩ ?_
      rintro r ⟨x, hx, rfl⟩
      exact minSetVal_le_lovaszExt_unitCube f hx
  have hSup : sSup {r : ℝ | ∃ y : V → ℝ, InBasePoly f y ∧ r = ∑ i : V, min 0 (y i)} =
      minSetVal f := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨minSetVal f, yStar, hyStar_base, hyStar_eq.symm⟩ ?_
      rintro r ⟨y, hy, rfl⟩
      exact hweak_all y hy
    · refine le_csSup ⟨minSetVal f, ?_⟩ ⟨yStar, hyStar_base, hyStar_eq.symm⟩
      rintro r ⟨y, hy, rfl⟩
      exact hweak_all y hy
  exact ⟨⟨Smin, hSmin⟩, minSetVal_le f, fun _ hx => minSetVal_le_lovaszExt_unitCube f hx,
    hInf, ⟨yStar, hyStar_base, hyStar_eq⟩, hweak_all, hSup⟩

end SubmodularLovasz

/-! ## Section 2: `L♮`-Convex Functions (Discrete Midpoint Convexity, Translation Submodularity, & Optimality) -/

section LNatConvexity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Discrete floor midpoint `⌊(p + q) / 2⌋` on `V → ℤ` (using Euclidean `Int.ediv`). -/
def floorMid (p q : V → ℤ) (i : V) : ℤ := (p i + q i) / 2

/-- Discrete ceiling midpoint `⌈(p + q) / 2⌉` on `V → ℤ` (using Euclidean `Int.ediv`). -/
def ceilMid (p q : V → ℤ) (i : V) : ℤ := (p i + q i + 1) / 2

/-- `{0, 1}`-indicator vector `1_S : V → ℤ`. -/
def indZ (S : Finset V) (i : V) : ℤ := if i ∈ S then 1 else 0

/-- Standard unit basis vector `e_u : V → ℤ`. -/
def unitZ (u : V) (i : V) : ℤ := if i = u then 1 else 0

omit [Fintype V] [DecidableEq V] in
@[simp] lemma floorMid_apply (p q : V → ℤ) (i : V) : floorMid p q i = (p i + q i) / 2 := rfl
omit [Fintype V] [DecidableEq V] in
@[simp] lemma ceilMid_apply (p q : V → ℤ) (i : V) : ceilMid p q i = (p i + q i + 1) / 2 := rfl
omit [Fintype V] in
@[simp] lemma indZ_apply (S : Finset V) (i : V) : indZ S i = if i ∈ S then 1 else 0 := rfl
omit [Fintype V] in
@[simp] lemma unitZ_apply (u i : V) : unitZ u i = if i = u then 1 else 0 := rfl

omit [Fintype V] [DecidableEq V] in
lemma floorMid_add_ceilMid (p q : V → ℤ) (i : V) :
    floorMid p q i + ceilMid p q i = p i + q i := by
  simp only [floorMid, ceilMid]; omega

omit [Fintype V] [DecidableEq V] in
lemma ceilMid_sub_floorMid (p q : V → ℤ) (i : V) :
    ceilMid p q i - floorMid p q i = 0 ∨ ceilMid p q i - floorMid p q i = 1 := by
  simp only [floorMid, ceilMid]; omega

omit [Fintype V] [DecidableEq V] in
lemma floorMid_comm (p q : V → ℤ) : floorMid p q = floorMid q p := by
  funext i; simp only [floorMid]; omega

omit [Fintype V] [DecidableEq V] in
lemma ceilMid_comm (p q : V → ℤ) : ceilMid p q = ceilMid q p := by
  funext i; simp only [ceilMid]; omega

/-- **`L♮`-Convexity (Discrete Midpoint Convexity):**
`g(⌈(p + q) / 2⌉) + g(⌊(p + q) / 2⌋) ≤ g(p) + g(q)` for all `p, q : V → ℤ`. -/
def IsLNatConvex (g : (V → ℤ) → ℝ) : Prop :=
  ∀ p q : V → ℤ, g (ceilMid p q) + g (floorMid p q) ≤ g p + g q

/-- Domain-restricted `L♮`-convexity on `dom ⊆ (V → ℤ)`. -/
def IsLNatConvexOn (dom : Set (V → ℤ)) (g : (V → ℤ) → ℝ) : Prop :=
  ∀ p ∈ dom, ∀ q ∈ dom,
    ceilMid p q ∈ dom ∧ floorMid p q ∈ dom ∧ g (ceilMid p q) + g (floorMid p q) ≤ g p + g q

omit [Fintype V] [DecidableEq V] in
lemma isLNatConvex_iff_isLNatConvexOn_univ (g : (V → ℤ) → ℝ) :
    IsLNatConvex g ↔ IsLNatConvexOn Set.univ g := by
  simp [IsLNatConvex, IsLNatConvexOn]

/-- **Murota–Fujishige Equivalence (2000):**
Discrete midpoint convexity (`IsLNatConvex`) is equivalent to translation submodularity:
`∀ p q (α : ℕ), g (min p (q + α)) + g (max (p - α) q) ≤ g p + g q`. -/
theorem isLNatConvex_iff_translation_submodular (g : (V → ℤ) → ℝ) :
    IsLNatConvex g ↔
      ∀ (p q : V → ℤ) (α : ℕ),
        g (fun i => min (p i) (q i + (α : ℤ))) +
        g (fun i => max (p i - (α : ℤ)) (q i)) ≤ g p + g q := by
  constructor
  · -- Direction (→): discrete midpoint convexity implies translation submodularity.
    intro hL
    -- Atom 1: off-diagonal submodularity `g(a + e_i + e_j) + g(a) ≤ g(a + e_i) + g(a + e_j)`.
    have hatom1 : ∀ (a : V → ℤ) (i j : V), i ≠ j →
        g (a + unitZ i + unitZ j) + g a ≤ g (a + unitZ i) + g (a + unitZ j) := by
      intro a i j hij
      have h := hL (a + unitZ i) (a + unitZ j)
      have hceil : ceilMid (a + unitZ i) (a + unitZ j) = a + unitZ i + unitZ j := by
        funext k
        simp only [ceilMid, Pi.add_apply, unitZ]
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exact (hij (hki.symm.trans hkj)).elim
        · subst hki; simp only [↓reduceIte, hij]; omega
        · subst hkj; simp only [↓reduceIte, hij.symm]; omega
        · simp only [hki, hkj, ↓reduceIte]; omega
      have hfloor : floorMid (a + unitZ i) (a + unitZ j) = a := by
        funext k
        simp only [floorMid, Pi.add_apply, unitZ]
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exact (hij (hki.symm.trans hkj)).elim
        · subst hki; simp only [↓reduceIte, hij]; omega
        · subst hkj; simp only [↓reduceIte, hij.symm]; omega
        · simp only [hki, hkj, ↓reduceIte]; omega
      rw [hceil, hfloor] at h
      exact h
    -- Atom 2: shift submodularity `g(a) + g(a + e_i - 1) ≤ g(a + e_i) + g(a - 1)`.
    let ones : V → ℤ := fun _ => 1
    have hatom2 : ∀ (a : V → ℤ) (i : V),
        g a + g (a + unitZ i - ones) ≤ g (a + unitZ i) + g (a - ones) := by
      intro a i
      have h := hL (a + unitZ i) (a - ones)
      have hceil : ceilMid (a + unitZ i) (a - ones) = a := by
        funext k
        simp only [ceilMid, Pi.add_apply, Pi.sub_apply, unitZ, ones]
        by_cases hki : k = i <;> simp [hki] <;> omega
      have hfloor : floorMid (a + unitZ i) (a - ones) = a + unitZ i - ones := by
        funext k
        simp only [floorMid, Pi.add_apply, Pi.sub_apply, unitZ, ones]
        by_cases hki : k = i <;> simp [hki] <;> omega
      rw [hceil, hfloor] at h
      exact h
    -- Step 1: peel off `α` copies of `ones` via Atom 2.
    have hshift : ∀ (α : ℕ) (a : V → ℤ) (i : V),
        g (fun k => a k + unitZ i k - (α : ℤ)) - g (fun k => a k - (α : ℤ)) ≤
          g (a + unitZ i) - g a := by
      intro α
      induction α with
      | zero =>
        intro a i
        have h1 : (fun k => a k + unitZ i k - ((0 : ℕ) : ℤ)) = a + unitZ i := by
          funext k; simp
        have h2 : (fun k => a k - ((0 : ℕ) : ℤ)) = a := by funext k; simp
        rw [h1, h2]
      | succ α ih =>
        intro a i
        have h1 := hatom2 (fun k => a k - (α : ℤ)) i
        have heq1 : (fun k => a k - (α : ℤ)) + unitZ i - ones =
            (fun k => a k + unitZ i k - ((α + 1 : ℕ) : ℤ)) := by
          funext k; simp only [Pi.add_apply, Pi.sub_apply, ones]; push_cast; ring
        have heq2 : (fun k => a k - (α : ℤ)) - ones =
            (fun k => a k - ((α + 1 : ℕ) : ℤ)) := by
          funext k; simp only [Pi.sub_apply, ones]; push_cast; ring
        have heq3 : (fun k => a k - (α : ℤ)) + unitZ i =
            (fun k => a k + unitZ i k - (α : ℤ)) := by
          funext k; simp only [Pi.add_apply]; ring
        rw [heq1, heq2, heq3] at h1
        linarith [ih a i]
    -- Step 2: peel off any nonnegative vector `v : V → ℕ` with `v i = 0` via Atom 1.
    have hpeel_v : ∀ (s : ℕ) (a : V → ℤ) (i : V) (v : V → ℕ),
        ∑ k : V, v k = s → v i = 0 →
        g (fun k => a k + unitZ i k + (v k : ℤ)) - g (fun k => a k + (v k : ℤ)) ≤
          g (a + unitZ i) - g a := by
      intro s
      induction s with
      | zero =>
        intro a i v hs _
        have hv0 : ∀ k : V, v k = 0 := fun k =>
          Nat.eq_zero_of_le_zero (hs ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
        have h1 : (fun k => a k + unitZ i k + (v k : ℤ)) = a + unitZ i := by
          funext k; simp [hv0 k]
        have h2 : (fun k => a k + (v k : ℤ)) = a := by funext k; simp [hv0 k]
        rw [h1, h2]
      | succ s ih =>
        intro a i v hs hvi
        have hpos : ∃ j : V, 0 < v j := by
          by_contra hnone
          push Not at hnone
          have hzero : ∑ k : V, v k = 0 := Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (hnone k)
          omega
        obtain ⟨j, hj⟩ := hpos
        have hij : i ≠ j := fun h => by subst h; omega
        let v' : V → ℕ := fun k => if k = j then v j - 1 else v k
        have hv'i : v' i = 0 := by simp [v', hij, hvi]
        have hsum' : ∑ k : V, v' k = s := by
          have hsplit : ∑ k : V, v k = v j + ∑ k ∈ Finset.univ.erase j, v k :=
            (Finset.add_sum_erase Finset.univ v (Finset.mem_univ j)).symm
          have hsplit' : ∑ k : V, v' k = v' j + ∑ k ∈ Finset.univ.erase j, v' k :=
            (Finset.add_sum_erase Finset.univ v' (Finset.mem_univ j)).symm
          have hcong : ∑ k ∈ Finset.univ.erase j, v' k = ∑ k ∈ Finset.univ.erase j, v k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            simp [v', (Finset.mem_erase.mp hk).1]
          have hv'j : v' j = v j - 1 := by simp [v']
          rw [hcong, hv'j] at hsplit'
          omega
        have h1 := hatom1 (fun k => a k + (v' k : ℤ)) i j hij
        have heq1 : (fun k => a k + (v' k : ℤ)) + unitZ i + unitZ j =
            (fun k => a k + unitZ i k + (v k : ℤ)) := by
          funext k
          simp only [Pi.add_apply, unitZ, v']
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte]; omega
          · simp only [hkj, ↓reduceIte]; ring
        have heq2 : (fun k => a k + (v' k : ℤ)) + unitZ j = (fun k => a k + (v k : ℤ)) := by
          funext k
          simp only [Pi.add_apply, unitZ, v']
          by_cases hkj : k = j
          · subst hkj; simp only [↓reduceIte]; omega
          · simp [hkj]
        have heq3 : (fun k => a k + (v' k : ℤ)) + unitZ i =
            (fun k => a k + unitZ i k + (v' k : ℤ)) := by
          funext k; simp only [Pi.add_apply]; ring
        rw [heq1, heq2, heq3] at h1
        linarith [ih a i v' hsum' hv'i]
    -- Step 3: combine Step 1 and Step 2 for unit `e_i`, disjoint `v`, and shift `α`.
    have hunit : ∀ (a : V → ℤ) (i : V) (v : V → ℕ) (α : ℕ), v i = 0 →
        g (fun k => a k + unitZ i k + (v k : ℤ) - (α : ℤ)) -
          g (fun k => a k + (v k : ℤ) - (α : ℤ)) ≤
        g (a + unitZ i) - g a := by
      intro a i v α hvi
      have h1 := hshift α (fun k => a k + (v k : ℤ)) i
      have h2 := hpeel_v (∑ k : V, v k) a i v rfl hvi
      have heq1 : (fun k => (a k + (v k : ℤ)) + unitZ i k - (α : ℤ)) =
          (fun k => a k + unitZ i k + (v k : ℤ) - (α : ℤ)) := by
        funext k; ring
      have heq2 : (fun k => a k + (v k : ℤ)) + unitZ i =
          (fun k => a k + unitZ i k + (v k : ℤ)) := by
        funext k; simp only [Pi.add_apply]; ring
      rw [heq1, heq2] at h1
      linarith
    -- Step 4: peel off `u : V → ℕ` disjoint from `v : V → ℕ`.
    have hdisj_uv : ∀ (s : ℕ) (a : V → ℤ) (u v : V → ℕ) (α : ℕ),
        ∑ k : V, u k = s → (∀ k : V, u k = 0 ∨ v k = 0) →
        g a + g (fun k => a k + (u k : ℤ) + (v k : ℤ) - (α : ℤ)) ≤
          g (fun k => a k + (u k : ℤ)) + g (fun k => a k + (v k : ℤ) - (α : ℤ)) := by
      intro s
      induction s with
      | zero =>
        intro a u v α hs _
        have hu0 : ∀ k : V, u k = 0 := fun k =>
          Nat.eq_zero_of_le_zero (hs ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
        have h1 : (fun k => a k + (u k : ℤ) + (v k : ℤ) - (α : ℤ)) =
            (fun k => a k + (v k : ℤ) - (α : ℤ)) := by funext k; simp [hu0 k]
        have h2 : (fun k => a k + (u k : ℤ)) = a := by funext k; simp [hu0 k]
        rw [h1, h2]
      | succ s ih =>
        intro a u v α hs hdisj
        have hpos : ∃ i : V, 0 < u i := by
          by_contra hnone
          push Not at hnone
          have hzero : ∑ k : V, u k = 0 := Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (hnone k)
          omega
        obtain ⟨i, hi⟩ := hpos
        have hvi : v i = 0 := (hdisj i).resolve_left (by omega)
        let u' : V → ℕ := fun k => if k = i then u i - 1 else u k
        have hdisj' : ∀ k : V, u' k = 0 ∨ v k = 0 := by
          intro k
          rcases hdisj k with h | h
          · by_cases hki : k = i
            · right; subst hki; exact hvi
            · left; simp [u', hki, h]
          · exact Or.inr h
        have hsum' : ∑ k : V, u' k = s := by
          have hsplit : ∑ k : V, u k = u i + ∑ k ∈ Finset.univ.erase i, u k :=
            (Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)).symm
          have hsplit' : ∑ k : V, u' k = u' i + ∑ k ∈ Finset.univ.erase i, u' k :=
            (Finset.add_sum_erase Finset.univ u' (Finset.mem_univ i)).symm
          have hcong : ∑ k ∈ Finset.univ.erase i, u' k = ∑ k ∈ Finset.univ.erase i, u k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            simp [u', (Finset.mem_erase.mp hk).1]
          have hu'i : u' i = u i - 1 := by simp [u']
          rw [hcong, hu'i] at hsplit'
          omega
        have hih := ih a u' v α hsum' hdisj'
        have hstep := hunit (fun k => a k + (u' k : ℤ)) i v α hvi
        have heq1 : (fun k => (a k + (u' k : ℤ)) + unitZ i k + (v k : ℤ) - (α : ℤ)) =
            (fun k => a k + (u k : ℤ) + (v k : ℤ) - (α : ℤ)) := by
          funext k
          simp only [unitZ, u']
          by_cases hki : k = i
          · subst hki; simp only [↓reduceIte]; omega
          · simp [hki]
        have heq2 : (fun k => a k + (u' k : ℤ)) + unitZ i = (fun k => a k + (u k : ℤ)) := by
          funext k
          simp only [Pi.add_apply, unitZ, u']
          by_cases hki : k = i
          · subst hki; simp only [↓reduceIte]; omega
          · simp [hki]
        rw [heq1, heq2] at hstep
        linarith
    -- Step 5: instantiate `a, u, v` for arbitrary `p, q, α`.
    intro p q α
    let a : V → ℤ := fun i => min (p i) (q i + (α : ℤ))
    let u : V → ℕ := fun i => (p i - a i).toNat
    let v : V → ℕ := fun i => (q i + (α : ℤ) - a i).toNat
    have hdisj : ∀ i : V, u i = 0 ∨ v i = 0 := by
      intro i
      simp only [u, v, a]
      rcases le_total (p i) (q i + (α : ℤ)) with h | h
      · left; rw [min_eq_left h]; omega
      · right; rw [min_eq_right h]; omega
    have hmain := hdisj_uv (∑ i : V, u i) a u v α rfl hdisj
    have h1 : (fun i => a i + (u i : ℤ)) = p := by
      funext i; simp only [u, a]
      have hle : min (p i) (q i + (α : ℤ)) ≤ p i := min_le_left _ _
      omega
    have h2 : (fun i => a i + (v i : ℤ) - (α : ℤ)) = q := by
      funext i; simp only [v, a]
      have hle : min (p i) (q i + (α : ℤ)) ≤ q i + (α : ℤ) := min_le_right _ _
      omega
    have h3 : (fun i => a i + (u i : ℤ) + (v i : ℤ) - (α : ℤ)) =
        (fun i => max (p i - (α : ℤ)) (q i)) := by
      funext i; simp only [u, v, a]
      rcases le_total (p i) (q i + (α : ℤ)) with h | h
      · rw [min_eq_left h, max_eq_right (by omega)]; omega
      · rw [min_eq_right h, max_eq_left (by omega)]; omega
    rw [h1, h2, h3] at hmain
    exact hmain
  · -- Direction (←): translation submodularity implies discrete midpoint convexity.
    intro hT p q
    have hind : ∀ d : ℕ, ∀ p q : V → ℤ, (∀ i : V, (p i - q i).natAbs ≤ d) →
        g (ceilMid p q) + g (floorMid p q) ≤ g p + g q := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro p q hbound
        by_cases hd : d ≤ 1
        · have h0 := hT p q 0
          have hmin : (fun i => min (p i) (q i + ((0 : ℕ) : ℤ))) = floorMid p q := by
            funext i
            have hi := hbound i
            simp only [floorMid, Nat.cast_zero, add_zero]
            omega
          have hmax : (fun i => max (p i - ((0 : ℕ) : ℤ)) (q i)) = ceilMid p q := by
            funext i
            have hi := hbound i
            simp only [ceilMid, Nat.cast_zero, sub_zero]
            omega
          rw [hmin, hmax] at h0
          linarith
        · let α : ℕ := (d + 1) / 2
          have hαlt : α < d := by omega
          let p₁ : V → ℤ := fun i => min (p i) (q i + (α : ℤ))
          let q₁ : V → ℤ := fun i => max (p i - (α : ℤ)) (q i)
          have h1 : g p₁ + g q₁ ≤ g p + g q := hT p q α
          let q₂ : V → ℤ := fun i => min (q₁ i) (p₁ i + (α : ℤ))
          let p₂ : V → ℤ := fun i => max (q₁ i - (α : ℤ)) (p₁ i)
          have h2 : g q₂ + g p₂ ≤ g q₁ + g p₁ := hT q₁ p₁ α
          have hsum_eq : ∀ i : V, p₂ i + q₂ i = p i + q i := by
            intro i
            simp only [p₂, q₂, p₁, q₁]
            omega
          have hbound2 : ∀ i : V, (p₂ i - q₂ i).natAbs ≤ α := by
            intro i
            have hi := hbound i
            simp only [p₂, q₂, p₁, q₁, α] at *
            omega
          have h3 := ih α hαlt p₂ q₂ hbound2
          have hceil : ceilMid p₂ q₂ = ceilMid p q := by
            funext i; simp only [ceilMid, hsum_eq i]
          have hfloor : floorMid p₂ q₂ = floorMid p q := by
            funext i; simp only [floorMid, hsum_eq i]
          rw [hceil, hfloor] at h3
          linarith
    let D : ℕ := Finset.univ.sup fun i : V => (p i - q i).natAbs
    exact hind D p q fun i => Finset.le_sup (f := fun j : V => (p j - q j).natAbs) (Finset.mem_univ i)

/-- Every `L♮`-convex function is lattice-submodular: `g(p ⊓ q) + g(p ⊔ q) ≤ g(p) + g(q)`. -/
theorem IsLNatConvex.lattice_submodular {g : (V → ℤ) → ℝ} (hg : IsLNatConvex g) (p q : V → ℤ) :
    g (p ⊓ q) + g (p ⊔ q) ≤ g p + g q := by
  have h := (isLNatConvex_iff_translation_submodular g).mp hg p q 0
  have h1 : (fun i => min (p i) (q i + ((0 : ℕ) : ℤ))) = p ⊓ q := by
    funext i; simp
  have h2 : (fun i => max (p i - ((0 : ℕ) : ℤ)) (q i)) = p ⊔ q := by
    funext i; simp
  rwa [h1, h2] at h

/-- **`L♮`-Convex Local-to-Global Optimality Theorem (Murota):**
If `g` is `L♮`-convex and `p` is a local minimizer over unit `{0, 1}`-neighborhood shifts
`p ± 1_S`, then `p` is a global minimizer of `g` on all of `V → ℤ`. -/
theorem lNatConvex_local_min_is_global {g : (V → ℤ) → ℝ} (hg : IsLNatConvex g)
    (p : V → ℤ)
    (hloc : ∀ S : Finset V, g p ≤ g (p + indZ S) ∧ g p ≤ g (p - indZ S)) :
    ∀ q : V → ℤ, g p ≤ g q := by
  have hT := (isLNatConvex_iff_translation_submodular g).mp hg
  have hind : ∀ s : ℕ, ∀ a b : ℕ, a + b = s → ∀ q : V → ℤ,
      (∀ i : V, q i - p i ≤ (a : ℤ)) →
      (∀ i : V, p i - q i ≤ (b : ℤ)) →
      g p ≤ g q := by
    intro s
    induction s with
    | zero =>
      intro a b hab q ha hb
      have hqp : q = p := by
        funext i
        have h1 := ha i
        have h2 := hb i
        omega
      rw [hqp]
    | succ s ih =>
      intro a b hab q ha hb
      by_cases ha0 : 0 < a
      · let α : ℕ := a - 1
        let q₁ : V → ℤ := fun i => min (q i) (p i + (α : ℤ))
        let S : Finset V := Finset.univ.filter fun i => q i - p i = (a : ℤ)
        have hmax : (fun i => max (q i - (α : ℤ)) (p i)) = p + indZ S := by
          funext i
          have h1 := ha i
          simp only [Pi.add_apply, indZ, S, Finset.mem_filter, Finset.mem_univ, true_and, α]
          split_ifs with h <;> omega
        have hstep := hT q p α
        rw [hmax] at hstep
        have hih := ih (a - 1) b (by omega) q₁
          (fun i => by simp only [q₁, α]; omega)
          (fun i => by have h2 := hb i; simp only [q₁, α]; omega)
        linarith [(hloc S).1]
      · have hb0 : 0 < b := by omega
        let β : ℕ := b - 1
        let q₁ : V → ℤ := fun i => max (p i - (β : ℤ)) (q i)
        let T : Finset V := Finset.univ.filter fun i => p i - q i = (b : ℤ)
        have hmin : (fun i => min (p i) (q i + (β : ℤ))) = p - indZ T := by
          funext i
          have h2 := hb i
          simp only [Pi.sub_apply, indZ, T, Finset.mem_filter, Finset.mem_univ, true_and, β]
          split_ifs with h <;> omega
        have hstep := hT p q β
        rw [hmin] at hstep
        have hih := ih a (b - 1) (by omega) q₁
          (fun i => by have h1 := ha i; simp only [q₁, β]; omega)
          (fun i => by simp only [q₁, β]; omega)
        linarith [(hloc T).2]
  intro q
  let a : ℕ := Finset.univ.sup fun i : V => (q i - p i).toNat
  let b : ℕ := Finset.univ.sup fun i : V => (p i - q i).toNat
  exact hind (a + b) a b rfl q
    (fun i => by
      have h : (q i - p i).toNat ≤ a :=
        Finset.le_sup (f := fun j : V => (q j - p j).toNat) (Finset.mem_univ i)
      omega)
    (fun i => by
      have h : (p i - q i).toNat ≤ b :=
        Finset.le_sup (f := fun j : V => (p j - q j).toNat) (Finset.mem_univ i)
      omega)

/-! ### Univariate Discrete Convexity & Canonical `L♮`-Convex Constructions -/

/-- Univariate discrete convexity on `ℤ`: `2 * φ(k) ≤ φ(k - 1) + φ(k + 1)` for all `k : ℤ`. -/
def IsDiscreteConvex1D (φ : ℤ → ℝ) : Prop :=
  ∀ k : ℤ, 2 * φ k ≤ φ (k - 1) + φ (k + 1)

lemma IsDiscreteConvex1D.forward_diff_mono {φ : ℤ → ℝ} (hφ : IsDiscreteConvex1D φ)
    {a b : ℤ} (hab : a ≤ b) :
    φ (a + 1) - φ a ≤ φ (b + 1) - φ b := by
  have hnat : ∀ n : ℕ, φ (a + 1) - φ a ≤ φ (a + (n : ℤ) + 1) - φ (a + (n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hφ (a + (n : ℤ) + 1)
      have h1 : a + (n : ℤ) + 1 - 1 = a + (n : ℤ) := by ring
      have h2 : a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 := by push_cast; ring
      rw [h1] at hstep
      rw [h2]
      linarith
  have hb : b = a + ((b - a).toNat : ℤ) := by omega
  rw [hb]
  exact hnat (b - a).toNat

lemma IsDiscreteConvex1D.midpoint {φ : ℤ → ℝ} (hφ : IsDiscreteConvex1D φ) (a b : ℤ) :
    φ ((a + b + 1) / 2) + φ ((a + b) / 2) ≤ φ a + φ b := by
  have hord : ∀ d : ℕ, ∀ x y : ℤ, y - x = (d : ℤ) →
      φ ((x + y + 1) / 2) + φ ((x + y) / 2) ≤ φ x + φ y := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro x y hd
      by_cases hd0 : d = 0
      · have hxy : y = x := by omega
        rw [hxy]
        have h1 : (x + x + 1) / 2 = x := by omega
        have h2 : (x + x) / 2 = x := by omega
        rw [h1, h2]
      · by_cases hd1 : d = 1
        · have hxy : y = x + 1 := by omega
          rw [hxy]
          have h1 : (x + (x + 1) + 1) / 2 = x + 1 := by omega
          have h2 : (x + (x + 1)) / 2 = x := by omega
          rw [h1, h2]; linarith
        · have hdiff := hφ.forward_diff_mono (a := x) (b := y - 1) (by omega)
          have hstep : φ (x + 1) + φ (y - 1) ≤ φ x + φ y := by
            have hy1 : y - 1 + 1 = y := by ring
            rw [hy1] at hdiff
            linarith
          have hih := ih (d - 2) (by omega) (x + 1) (y - 1) (by omega)
          have hsum : (x + 1) + (y - 1) = x + y := by ring
          rw [hsum] at hih
          linarith
  rcases le_total a b with hab | hba
  · exact hord (b - a).toNat a b (by omega)
  · have h := hord (a - b).toNat b a (by omega)
    have hcomm : b + a = a + b := add_comm b a
    rw [hcomm] at h
    linarith

lemma IsDiscreteConvex1D.step_inward {φ : ℤ → ℝ} (hφ : IsDiscreteConvex1D φ)
    {a b : ℤ} (hab : a < b) :
    φ (a + 1) + φ (b - 1) ≤ φ a + φ b := by
  have h := hφ.forward_diff_mono (a := a) (b := b - 1) (by omega)
  have hb : b - 1 + 1 = b := by ring
  rw [hb] at h
  linarith

lemma isDiscreteConvex1D_linear (c : ℝ) : IsDiscreteConvex1D (fun k : ℤ => c * (k : ℝ)) := by
  intro k; push_cast; linarith

lemma isDiscreteConvex1D_relu (b : ℤ) :
    IsDiscreteConvex1D (fun k : ℤ => max (0 : ℝ) ((k + b : ℤ) : ℝ)) := by
  intro k
  push_cast
  rcases le_total (0 : ℝ) ((k : ℝ) + (b : ℝ)) with h | h
  · rw [max_eq_right h]
    have h1 : (k : ℝ) - 1 + (b : ℝ) ≤ max (0 : ℝ) ((k : ℝ) - 1 + (b : ℝ)) := le_max_right _ _
    have h2 : (k : ℝ) + 1 + (b : ℝ) ≤ max (0 : ℝ) ((k : ℝ) + 1 + (b : ℝ)) := le_max_right _ _
    linarith
  · rw [max_eq_left h]
    have h1 : (0 : ℝ) ≤ max (0 : ℝ) ((k : ℝ) - 1 + (b : ℝ)) := le_max_left _ _
    have h2 : (0 : ℝ) ≤ max (0 : ℝ) ((k : ℝ) + 1 + (b : ℝ)) := le_max_left _ _
    linarith

lemma isDiscreteConvex1D_zero : IsDiscreteConvex1D (fun _ : ℤ => (0 : ℝ)) := by
  intro k; norm_num

omit [Fintype V] [DecidableEq V] in
/-- Algebra of `L♮`-convex functions: closure under addition and nonnegative scaling. -/
theorem IsLNatConvex.add {g₁ g₂ : (V → ℤ) → ℝ}
    (h₁ : IsLNatConvex g₁) (h₂ : IsLNatConvex g₂) :
    IsLNatConvex (fun p => g₁ p + g₂ p) := fun p q => by
  linarith [h₁ p q, h₂ p q]

omit [Fintype V] [DecidableEq V] in
theorem IsLNatConvex.smul {g : (V → ℤ) → ℝ} (hg : IsLNatConvex g) {c : ℝ} (hc : 0 ≤ c) :
    IsLNatConvex (fun p => c * g p) := fun p q => by
  have h := mul_le_mul_of_nonneg_left (hg p q) hc
  linarith

omit [DecidableEq V] in
/-- **Separable Discrete-Convex Sums:** `p ↦ ∑ i, φ i (p i)` is `L♮`-convex whenever each `φ i`
is univariate discrete-convex. -/
theorem separable_isLNatConvex (φ : V → ℤ → ℝ) (hφ : ∀ i : V, IsDiscreteConvex1D (φ i)) :
    IsLNatConvex (fun p : V → ℤ => ∑ i : V, φ i (p i)) := by
  intro p q
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => (hφ i).midpoint (p i) (q i)

omit [DecidableEq V] in
/-- **Potential-Difference / Tropical Energy Functions (`CyclePacking` Bridge):**
For any family of univariate discrete-convex edge potentials `c u v : ℤ → ℝ`, the pairwise
difference energy `p ↦ ∑ u, ∑ v, c u v (p u - p v)` is `L♮`-convex on `V → ℤ`. -/
theorem potentialDiff_isLNatConvex (c : V → V → ℤ → ℝ)
    (hc : ∀ u v : V, IsDiscreteConvex1D (c u v)) :
    IsLNatConvex (fun p : V → ℤ => ∑ u : V, ∑ v : V, c u v (p u - p v)) := by
  intro p q
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  let a : ℤ := p u - p v
  let b : ℤ := q u - q v
  let x : ℤ := ceilMid p q u - ceilMid p q v
  let y : ℤ := floorMid p q u - floorMid p q v
  have hsum : x + y = a + b := by
    have h1 := floorMid_add_ceilMid p q u
    have h2 := floorMid_add_ceilMid p q v
    omega
  have hdiff : x - y = 0 ∨ x - y = 1 ∨ x - y = -1 := by
    have h1 := ceilMid_sub_floorMid p q u
    have h2 := ceilMid_sub_floorMid p q v
    omega
  have hmid := (hc u v).midpoint a b
  rcases hdiff with h | h | h
  · have hx : x = (a + b + 1) / 2 := by omega
    have hy : y = (a + b) / 2 := by omega
    change c u v x + c u v y ≤ c u v a + c u v b
    rwa [hx, hy]
  · have hx : x = (a + b + 1) / 2 := by omega
    have hy : y = (a + b) / 2 := by omega
    change c u v x + c u v y ≤ c u v a + c u v b
    rwa [hx, hy]
  · have hx : x = (a + b) / 2 := by omega
    have hy : y = (a + b + 1) / 2 := by omega
    change c u v x + c u v y ≤ c u v a + c u v b
    rw [hx, hy]
    linarith

/-- **`CyclePacking` Tropical-Potential Violation Energy Bridge:**
For any digraph `D`, integer arc weights `w : V → V → ℤ`, and integer threshold `μ : ℤ`,
the ReLU tropical potential violation energy is `L♮`-convex and vanishes precisely at integer
tropical potentials `π(v) + μ ≤ π(u) + w(u, v)` (witnessing `CyclePacking.HasTropicalPotential`). -/
noncomputable def tropicalViolationEnergy (D : DATG.Core.Coverage.Digraph V)
    (w : V → V → ℤ) (μ : ℤ) (p : V → ℤ) : ℝ :=
  ∑ u : V, ∑ v : V, if D.adj u v then max (0 : ℝ) (((p v - p u) + (μ - w u v) : ℤ) : ℝ) else 0

omit [DecidableEq V] in
theorem tropicalViolation_isLNatConvex (D : DATG.Core.Coverage.Digraph V)
    (w : V → V → ℤ) (μ : ℤ) :
    IsLNatConvex (tropicalViolationEnergy D w μ) := by
  let c : V → V → ℤ → ℝ :=
    fun v u k => if D.adj u v then max (0 : ℝ) ((k + (μ - w u v) : ℤ) : ℝ) else 0
  have hc : ∀ v u : V, IsDiscreteConvex1D (c v u) := by
    intro v u
    by_cases hadj : D.adj u v
    · simpa [c, hadj] using isDiscreteConvex1D_relu (μ - w u v)
    · simpa [c, hadj] using isDiscreteConvex1D_zero
  have hEq : tropicalViolationEnergy D w μ = fun p => ∑ v : V, ∑ u : V, c v u (p v - p u) := by
    funext p
    unfold tropicalViolationEnergy
    exact Finset.sum_comm
  rw [hEq]
  exact potentialDiff_isLNatConvex c hc

omit [DecidableEq V] in
theorem tropicalViolationEnergy_eq_zero_imp_hasTropicalPotential
    (D : DATG.Core.Coverage.Digraph V) (w : V → V → ℤ) (μ : ℤ) (p : V → ℤ)
    (h0 : tropicalViolationEnergy D w μ p = 0) :
    DATG.Core.CyclePacking.HasTropicalPotential D (fun u v => (w u v : ℝ)) (μ : ℝ) := by
  refine ⟨fun u => (p u : ℝ), fun u v huv => ?_⟩
  have hnonneg : ∀ a b : V,
      0 ≤ (if D.adj a b then max (0 : ℝ) (((p b - p a) + (μ - w a b) : ℤ) : ℝ) else 0) := by
    intro a b; split_ifs; exact le_max_left _ _; exact le_rfl
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => hnonneg a b).mp h0 u (Finset.mem_univ u)
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnonneg u b).mp houter v
    (Finset.mem_univ v)
  simp only [huv, ↓reduceIte] at hinner
  have hle : (((p v - p u) + (μ - w u v) : ℤ) : ℝ) ≤ 0 := by
    have := le_max_right (0 : ℝ) (((p v - p u) + (μ - w u v) : ℤ) : ℝ)
    linarith
  push_cast at hle
  dsimp only
  linarith

/-- **Lovász Extension Integer Restriction:**
For every submodular set function `f : SubmodularFn V`, the integer restriction
`p ↦ lovaszExt f (fun i => (p i : ℝ))` is `L♮`-convex on `V → ℤ`. -/
theorem lovaszExt_int_isLNatConvex (f : SubmodularFn V) :
    IsLNatConvex (fun p : V → ℤ => lovaszExt f (fun i => (p i : ℝ))) := by
  rw [isLNatConvex_iff_translation_submodular]
  intro p q α
  let p' : V → ℤ := fun i => min (p i) (q i + (α : ℤ))
  let q' : V → ℤ := fun i => max (p i - (α : ℤ)) (q i)
  let M : ℕ := 1 + (Finset.univ.sup fun i : V => (p i).natAbs) +
    (Finset.univ.sup fun i : V => (q i).natAbs) + α
  let L : ℤ := -(M : ℤ)
  let U : ℤ := (M : ℤ) + (α : ℤ)
  have hLU : L ≤ U := by simp only [L, U]; omega
  have hp_bd : ∀ i : V, L ≤ p i ∧ p i ≤ U := by
    intro i
    have h1 : (p i).natAbs ≤ Finset.univ.sup (fun j : V => (p j).natAbs) :=
      Finset.le_sup (f := fun j : V => (p j).natAbs) (Finset.mem_univ i)
    simp only [L, U, M]; omega
  have hq_bd : ∀ i : V, L - (α : ℤ) ≤ q i ∧ q i ≤ U - (α : ℤ) := by
    intro i
    have h1 : (q i).natAbs ≤ Finset.univ.sup (fun j : V => (q j).natAbs) :=
      Finset.le_sup (f := fun j : V => (q j).natAbs) (Finset.mem_univ i)
    simp only [L, U, M]; omega
  have hp'_bd : ∀ i : V, L ≤ p' i ∧ p' i ≤ U := by
    intro i; have h1 := hp_bd i; have h2 := hq_bd i; simp only [p']; omega
  have hq'_bd : ∀ i : V, L - (α : ℤ) ≤ q' i ∧ q' i ≤ U - (α : ℤ) := by
    intro i; have h1 := hp_bd i; have h2 := hq_bd i; simp only [q']; omega
  have hL_p := lovaszExtFn_int_eq_sum_superlevel f.val_empty p hp_bd
  have hL_p' := lovaszExtFn_int_eq_sum_superlevel f.val_empty p' hp'_bd
  have hL_q := lovaszExtFn_int_eq_sum_superlevel f.val_empty q hq_bd
  have hL_q' := lovaszExtFn_int_eq_sum_superlevel f.val_empty q' hq'_bd
  -- Reindex `Ioc (L - α) (U - α)` via `t ↦ t - α` from `Ioc L U`.
  have hshift_sum : ∀ r : V → ℤ,
      ∑ s ∈ Finset.Ioc (L - (α : ℤ)) (U - (α : ℤ)), f.val (Finset.univ.filter fun v => s ≤ r v) =
      ∑ t ∈ Finset.Ioc L U, f.val (Finset.univ.filter fun v => t - (α : ℤ) ≤ r v) := by
    intro r
    refine Finset.sum_bij (fun s _ => s + (α : ℤ)) ?_ ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_Ioc] at hs ⊢; omega
    · intro s₁ _ s₂ _ h; omega
    · intro t ht
      refine ⟨t - (α : ℤ), ?_, by ring⟩
      simp only [Finset.mem_Ioc] at ht ⊢; omega
    · intro s _
      congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : s + (α : ℤ) - (α : ℤ) = s := by ring
      rw [this]
  rw [hshift_sum q] at hL_q
  rw [hshift_sum q'] at hL_q'
  change lovaszExtFn f.val (fun i => (p' i : ℝ)) + lovaszExtFn f.val (fun i => (q' i : ℝ)) ≤
    lovaszExtFn f.val (fun i => (p i : ℝ)) + lovaszExtFn f.val (fun i => (q i : ℝ))
  rw [hL_p, hL_p', hL_q, hL_q']
  have hsum_le :
      (∑ t ∈ Finset.Ioc L U, f.val (Finset.univ.filter fun v => t ≤ p' v)) +
      (∑ t ∈ Finset.Ioc L U, f.val (Finset.univ.filter fun v => t - (α : ℤ) ≤ q' v)) ≤
      (∑ t ∈ Finset.Ioc L U, f.val (Finset.univ.filter fun v => t ≤ p v)) +
      (∑ t ∈ Finset.Ioc L U, f.val (Finset.univ.filter fun v => t - (α : ℤ) ≤ q v)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    let A : Finset V := Finset.univ.filter fun v => t ≤ p v
    let B : Finset V := Finset.univ.filter fun v => t - (α : ℤ) ≤ q v
    have hinter : Finset.univ.filter (fun v => t ≤ p' v) = A ∩ B := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, A, B, p']
      omega
    have hunion : Finset.univ.filter (fun v => t - (α : ℤ) ≤ q' v) = A ∪ B := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B, q']
      omega
    rw [hinter, hunion]
    exact f.submodular A B
  linarith

end LNatConvexity

/-! ## Section 3: `M♮`-Convex Functions (Exchange Axiom, Optimality, & Matroid/Polymatroid Bridge) -/

section MNatConvexity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`M♮`-Convexity (Murota–Shioura 1999):**
A function `f : (V → ℤ) → ℝ` on a nonempty domain `dom ⊆ (V → ℤ)` satisfies the symmetric
exchange axiom: for all `x, y ∈ dom` and `u : V` with `y u < x u`, either a unit transfer
`(x - e_u, y + e_u)` stays in `dom` with non-increasing sum, or there exists `v : V` with
`x v < y v` such that the pair swap `(x - e_u + e_v, y + e_u - e_v)` stays in `dom` with
non-increasing sum. -/
def IsMNatConvexOn (dom : Set (V → ℤ)) (f : (V → ℤ) → ℝ) : Prop :=
  dom.Nonempty ∧
  ∀ x ∈ dom, ∀ y ∈ dom, ∀ u : V, y u < x u →
    ((x - unitZ u ∈ dom ∧ y + unitZ u ∈ dom ∧
        f (x - unitZ u) + f (y + unitZ u) ≤ f x + f y) ∨
     (∃ v : V, x v < y v ∧
        x - unitZ u + unitZ v ∈ dom ∧ y + unitZ u - unitZ v ∈ dom ∧
        f (x - unitZ u + unitZ v) + f (y + unitZ u - unitZ v) ≤ f x + f y))

/-- An `M♮`-convex set (integer points of a generalized polymatroid): `M♮`-convexity with
zero cost. -/
def IsMNatConvexSet (dom : Set (V → ℤ)) : Prop :=
  IsMNatConvexOn dom (fun _ => 0)

/-- **`M♮`-Convex Local-to-Global Optimality Theorem (Murota–Shioura 1999):**
Any local minimizer `x ∈ dom` with respect to unit additions `x + e_u`, unit removals `x - e_u`,
and single-element swaps `x - e_u + e_v` is a global minimizer over the entire domain `dom`. -/
theorem mNatConvex_local_min_is_global {dom : Set (V → ℤ)} {f : (V → ℤ) → ℝ}
    (hf : IsMNatConvexOn dom f) {x : V → ℤ} (hx : x ∈ dom)
    (hadd : ∀ u : V, x + unitZ u ∈ dom → f x ≤ f (x + unitZ u))
    (hsub : ∀ u : V, x - unitZ u ∈ dom → f x ≤ f (x - unitZ u))
    (hswap : ∀ u v : V, x - unitZ u + unitZ v ∈ dom → f x ≤ f (x - unitZ u + unitZ v)) :
    ∀ y ∈ dom, f x ≤ f y := by
  have hind : ∀ d : ℕ, ∀ y : V → ℤ, y ∈ dom → ∑ i : V, (x i - y i).natAbs = d → f x ≤ f y := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro y hy hd
      by_cases hd0 : d = 0
      · have heq : x = y := by
          funext i
          have h0 : (x i - y i).natAbs = 0 :=
            Nat.eq_zero_of_le_zero (hd0 ▸ hd ▸
              Finset.single_le_sum (f := fun j : V => (x j - y j).natAbs)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          omega
        rw [heq]
      · by_cases hlt : ∃ u : V, y u < x u
        · obtain ⟨u, hu⟩ := hlt
          rcases hf.2 x hx y hy u hu with ⟨hx', hy', hle⟩ | ⟨v, hv, hx', hy', hle⟩
          · -- Unit transfer branch
            have hfx' : f x ≤ f (x - unitZ u) := hsub u hx'
            have hd' : ∑ i : V, (x i - (y + unitZ u) i).natAbs < d := by
              rw [← hd]
              refine Finset.sum_lt_sum ?_ ⟨u, Finset.mem_univ u, ?_⟩
              · intro i _
                by_cases hiu : i = u
                · subst hiu; simp only [Pi.add_apply, unitZ, ↓reduceIte]; omega
                · simp [Pi.add_apply, unitZ, hiu]
              · simp only [Pi.add_apply, unitZ, ↓reduceIte]; omega
            have hfy' : f x ≤ f (y + unitZ u) := ih _ hd' (y + unitZ u) hy' rfl
            linarith
          · -- Pair swap branch
            have huv : u ≠ v := fun h => by subst h; omega
            have hfx' : f x ≤ f (x - unitZ u + unitZ v) := hswap u v hx'
            have hd' : ∑ i : V, (x i - (y + unitZ u - unitZ v) i).natAbs < d := by
              rw [← hd]
              refine Finset.sum_lt_sum ?_ ⟨u, Finset.mem_univ u, ?_⟩
              · intro i _
                by_cases hiu : i = u
                · subst hiu
                  simp only [Pi.sub_apply, Pi.add_apply, unitZ, ↓reduceIte, huv]
                  omega
                · by_cases hiv : i = v
                  · subst hiv
                    simp only [Pi.sub_apply, Pi.add_apply, unitZ, hiu, ↓reduceIte]
                    omega
                  · simp [Pi.sub_apply, Pi.add_apply, unitZ, hiu, hiv]
              · simp only [Pi.sub_apply, Pi.add_apply, unitZ, ↓reduceIte, huv]
                omega
            have hfy' : f x ≤ f (y + unitZ u - unitZ v) := ih _ hd' (y + unitZ u - unitZ v) hy' rfl
            linarith
        · -- No coordinate has `y u < x u`, so `∀ i, x i ≤ y i` and some `u` has `x u < y u`.
          push Not at hlt
          have hgt : ∃ u : V, x u < y u := by
            by_contra hnone
            push Not at hnone
            have hzero : ∑ i : V, (x i - y i).natAbs = 0 :=
              Finset.sum_eq_zero fun i _ => by have := hlt i; have := hnone i; omega
            omega
          obtain ⟨u, hu⟩ := hgt
          rcases hf.2 y hy x hx u hu with ⟨hy', hx', hle⟩ | ⟨v, hv, _, _, _⟩
          · have hfx' : f x ≤ f (x + unitZ u) := hadd u hx'
            have hd' : ∑ i : V, (x i - (y - unitZ u) i).natAbs < d := by
              rw [← hd]
              refine Finset.sum_lt_sum ?_ ⟨u, Finset.mem_univ u, ?_⟩
              · intro i _
                by_cases hiu : i = u
                · subst hiu; simp only [Pi.sub_apply, unitZ, ↓reduceIte]; omega
                · simp [Pi.sub_apply, unitZ, hiu]
              · simp only [Pi.sub_apply, unitZ, ↓reduceIte]; omega
            have hfy' : f x ≤ f (y - unitZ u) := ih _ hd' (y - unitZ u) hy' rfl
            linarith
          · exact (not_lt_of_ge (hlt v) hv).elim
  intro y hy
  exact hind (∑ i : V, (x i - y i).natAbs) y hy rfl

/-- Adding ANY separable discrete-convex cost preserves `M♮`-convexity on `dom`. -/
theorem IsMNatConvexOn.add_separable {dom : Set (V → ℤ)} {f : (V → ℤ) → ℝ}
    (hf : IsMNatConvexOn dom f) (φ : V → ℤ → ℝ) (hφ : ∀ i : V, IsDiscreteConvex1D (φ i)) :
    IsMNatConvexOn dom (fun x => f x + ∑ i : V, φ i (x i)) := by
  refine ⟨hf.1, fun x hx y hy u hu => ?_⟩
  rcases hf.2 x hx y hy u hu with ⟨hx', hy', hle⟩ | ⟨v, hv, hx', hy', hle⟩
  · left
    refine ⟨hx', hy', ?_⟩
    have hsep : (∑ i : V, φ i ((x - unitZ u) i)) + (∑ i : V, φ i ((y + unitZ u) i)) ≤
        (∑ i : V, φ i (x i)) + (∑ i : V, φ i (y i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hiu : i = u
      · subst hiu
        simp only [Pi.sub_apply, Pi.add_apply, unitZ, ↓reduceIte]
        linarith [(hφ i).step_inward hu]
      · simp [Pi.sub_apply, Pi.add_apply, unitZ, hiu]
    linarith
  · right
    have huv : u ≠ v := fun h => by subst h; omega
    refine ⟨v, hv, hx', hy', ?_⟩
    have hsep : (∑ i : V, φ i ((x - unitZ u + unitZ v) i)) +
        (∑ i : V, φ i ((y + unitZ u - unitZ v) i)) ≤
        (∑ i : V, φ i (x i)) + (∑ i : V, φ i (y i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hiu : i = u
      · subst hiu
        simp only [Pi.sub_apply, Pi.add_apply, unitZ, ↓reduceIte, huv, add_zero, sub_zero]
        linarith [(hφ i).step_inward hu]
      · by_cases hiv : i = v
        · subst hiv
          simp only [Pi.sub_apply, Pi.add_apply, unitZ, hiu, ↓reduceIte, sub_zero, add_zero]
          linarith [(hφ i).step_inward hv]
        · simp [Pi.sub_apply, Pi.add_apply, unitZ, hiu, hiv]
    linarith

/-! ### Matroid & Polymatroid `M♮`-Convexity Bridges (`MatroidIntersection`) -/

/-- Integer polymatroid polytope embedded in `V → ℤ`:
`{x : V → ℤ | (∀ i, 0 ≤ x i) ∧ ∀ S, ∑ i ∈ S, x i ≤ P.rank S}`. -/
def polymatroidIntDom (P : DATG.Core.MatroidIntersection.Polymatroid V) : Set (V → ℤ) :=
  {x : V → ℤ | (∀ i : V, 0 ≤ x i) ∧ ∀ S : Finset V, ∑ i ∈ S, x i ≤ (P.rank S : ℤ)}

/-- Exact bridge between `polymatroidIntDom P` and `MatroidIntersection.InIntPolytope P`. -/
lemma mem_polymatroidIntDom_iff (P : DATG.Core.MatroidIntersection.Polymatroid V) (x : V → ℤ) :
    x ∈ polymatroidIntDom P ↔
      ∃ z : V → ℕ, DATG.Core.MatroidIntersection.InIntPolytope P z ∧
        x = fun i => (z i : ℤ) := by
  constructor
  · rintro ⟨hnn, hle⟩
    refine ⟨fun i => (x i).toNat, fun S => ?_, ?_⟩
    · have h1 := hle S
      have h2 : ((∑ i ∈ S, (x i).toNat : ℕ) : ℤ) = ∑ i ∈ S, x i := by
        push_cast
        exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hnn i)
      change ∑ i ∈ S, (x i).toNat ≤ P.rank S
      omega
    · funext i
      exact (Int.toNat_of_nonneg (hnn i)).symm
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun i => Int.natCast_nonneg (z i), fun S => ?_⟩
    dsimp only
    exact_mod_cast hz S

/-- Tight-set uncrossing lemma for an integer vector `x ∈ polymatroidIntDom P`:
both the intersection and union of any two `x`-tight sets are `x`-tight. -/
private lemma polymatroid_tight_inter_union (P : DATG.Core.MatroidIntersection.Polymatroid V)
    {x : V → ℤ} (hx : x ∈ polymatroidIntDom P) {A B : Finset V}
    (hA : ∑ i ∈ A, x i = (P.rank A : ℤ)) (hB : ∑ i ∈ B, x i = (P.rank B : ℤ)) :
    (∑ i ∈ A ∩ B, x i = (P.rank (A ∩ B) : ℤ)) ∧
    (∑ i ∈ A ∪ B, x i = (P.rank (A ∪ B) : ℤ)) := by
  have hsub : (P.rank (A ∩ B) : ℤ) + (P.rank (A ∪ B) : ℤ) ≤ (P.rank A : ℤ) + (P.rank B : ℤ) := by
    exact_mod_cast P.rank_submodular A B
  have hmod : (∑ i ∈ A ∪ B, x i) + (∑ i ∈ A ∩ B, x i) = (∑ i ∈ A, x i) + (∑ i ∈ B, x i) :=
    Finset.sum_union_inter
  have h1 := hx.2 (A ∩ B)
  have h2 := hx.2 (A ∪ B)
  omega

/-- **`Polymatroid` Integer-Polytope `M♮`-Convexity Theorem:**
For EVERY integer polymatroid `P : MatroidIntersection.Polymatroid V` and EVERY separable
discrete-convex cost `φ`, the integer polytope `polymatroidIntDom P` with cost `∑ i, φ i (x i)`
is `M♮`-convex! Proved directly via submodular tight-set uncrossing. -/
theorem polymatroid_intPolytope_isMNatConvex (P : DATG.Core.MatroidIntersection.Polymatroid V)
    (φ : V → ℤ → ℝ) (hφ : ∀ i : V, IsDiscreteConvex1D (φ i)) :
    IsMNatConvexOn (polymatroidIntDom P) (fun x => ∑ i : V, φ i (x i)) := by
  -- First prove `IsMNatConvexSet (polymatroidIntDom P)` (zero cost), then apply `add_separable`.
  have hzero : IsMNatConvexOn (polymatroidIntDom P) (fun _ => 0) := by
    refine ⟨⟨0, fun _ => le_rfl, fun S => by simp⟩, fun x hx y hy u hu => ?_⟩
    -- Check whether `y + unitZ u ∈ polymatroidIntDom P`.
    by_cases hy_add : y + unitZ u ∈ polymatroidIntDom P
    · left
      refine ⟨?_, hy_add, by norm_num⟩
      refine ⟨fun i => ?_, fun S => ?_⟩
      · by_cases hiu : i = u
        · subst hiu; have := hy.1 i; simp only [Pi.sub_apply, unitZ, ↓reduceIte]; omega
        · simp only [Pi.sub_apply, unitZ, hiu, ↓reduceIte, sub_zero]; exact hx.1 i
      · calc ∑ i ∈ S, (x - unitZ u) i
            ≤ ∑ i ∈ S, x i := Finset.sum_le_sum fun i _ => by
                by_cases hiu : i = u <;> simp [Pi.sub_apply, unitZ, hiu]
          _ ≤ (P.rank S : ℤ) := hx.2 S
    · -- Otherwise there exists a `y`-tight set containing `u`.
      right
      have hex_ytight : ∃ T : Finset V, u ∈ T ∧ ∑ i ∈ T, y i = (P.rank T : ℤ) := by
        by_contra hnone
        push Not at hnone
        apply hy_add
        refine ⟨fun i => ?_, fun S => ?_⟩
        · by_cases hiu : i = u
          · subst hiu; have := hy.1 i; simp only [Pi.add_apply, unitZ, ↓reduceIte]; omega
          · simp only [Pi.add_apply, unitZ, hiu, ↓reduceIte, add_zero]; exact hy.1 i
        · by_cases huS : u ∈ S
          · have hlt : ∑ i ∈ S, y i < (P.rank S : ℤ) :=
              lt_of_le_of_ne (hy.2 S) (hnone S huS)
            have hsum : ∑ i ∈ S, (y + unitZ u) i = (∑ i ∈ S, y i) + 1 := by
              rw [← Finset.add_sum_erase S (y + unitZ u) huS,
                ← Finset.add_sum_erase S y huS]
              have hcong : ∑ i ∈ S.erase u, (y + unitZ u) i = ∑ i ∈ S.erase u, y i :=
                Finset.sum_congr rfl fun i hi => by
                  simp [Pi.add_apply, unitZ, (Finset.mem_erase.mp hi).1]
              rw [hcong]
              simp only [Pi.add_apply, unitZ, ↓reduceIte]
              omega
            omega
          · have hsum : ∑ i ∈ S, (y + unitZ u) i = ∑ i ∈ S, y i :=
              Finset.sum_congr rfl fun i hi => by
                have hiu : i ≠ u := fun h => huS (h ▸ hi)
                simp [Pi.add_apply, unitZ, hiu]
            rw [hsum]; exact hy.2 S
      -- Pick a cardinality-minimal `y`-tight set `T₀` containing `u`.
      let ℱy : Finset (Finset V) :=
        Finset.univ.filter fun T => u ∈ T ∧ ∑ i ∈ T, y i = (P.rank T : ℤ)
      have hℱy_ne : ℱy.Nonempty := by
        obtain ⟨T, huT, hT⟩ := hex_ytight
        exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, huT, hT⟩⟩
      obtain ⟨T₀, hT₀mem, hT₀min⟩ := Finset.exists_min_image ℱy Finset.card hℱy_ne
      obtain ⟨_, huT₀, hT₀tight⟩ := Finset.mem_filter.mp hT₀mem
      have hT₀_sub : ∀ T : Finset V, u ∈ T → ∑ i ∈ T, y i = (P.rank T : ℤ) → T₀ ⊆ T := by
        intro T huT hT
        have hinter_tight : ∑ i ∈ T₀ ∩ T, y i = (P.rank (T₀ ∩ T) : ℤ) :=
          (polymatroid_tight_inter_union P hy hT₀tight hT).1
        have hinter_mem : T₀ ∩ T ∈ ℱy :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨huT₀, huT⟩, hinter_tight⟩
        have hcard_le : T₀.card ≤ (T₀ ∩ T).card := hT₀min (T₀ ∩ T) hinter_mem
        have heq : T₀ ∩ T = T₀ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard_le
        exact Finset.inter_eq_left.mp heq
      -- Pick a cardinality-maximal `x`-tight set `U₀` NOT containing `u`.
      let ℱx : Finset (Finset V) :=
        Finset.univ.filter fun U => u ∉ U ∧ ∑ i ∈ U, x i = (P.rank U : ℤ)
      have hℱx_ne : ℱx.Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_empty u, by simp [P.rank_empty]⟩⟩
      obtain ⟨U₀, hU₀mem, hU₀max⟩ := Finset.exists_max_image ℱx Finset.card hℱx_ne
      obtain ⟨_, huU₀, hU₀tight⟩ := Finset.mem_filter.mp hU₀mem
      have hU₀_sup : ∀ U : Finset V, u ∉ U → ∑ i ∈ U, x i = (P.rank U : ℤ) → U ⊆ U₀ := by
        intro U huU hU
        have hunion_tight : ∑ i ∈ U₀ ∪ U, x i = (P.rank (U₀ ∪ U) : ℤ) :=
          (polymatroid_tight_inter_union P hx hU₀tight hU).2
        have hunion_mem : U₀ ∪ U ∈ ℱx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun hu => (Finset.mem_union.mp hu).elim huU₀ huU, hunion_tight⟩
        have hcard_le : (U₀ ∪ U).card ≤ U₀.card := hU₀max (U₀ ∪ U) hunion_mem
        have heq : U₀ ∪ U = U₀ :=
          (Finset.eq_of_subset_of_card_le Finset.subset_union_left hcard_le).symm
        exact Finset.union_eq_left.mp heq
      -- Submodularity forces `∑_{i ∈ T₀ \ U₀} x i ≤ ∑_{i ∈ T₀ \ U₀} y i`.
      have hsum_diff_le : ∑ i ∈ T₀ \ U₀, x i ≤ ∑ i ∈ T₀ \ U₀, y i := by
        have hx_union : ∑ i ∈ T₀ ∪ U₀, x i = (∑ i ∈ T₀ \ U₀, x i) + (∑ i ∈ U₀, x i) := by
          rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
        have hy_T₀ : ∑ i ∈ T₀, y i = (∑ i ∈ T₀ \ U₀, y i) + (∑ i ∈ T₀ ∩ U₀, y i) := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun a h1 h2 =>
            (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)]
          congr 1; ext a; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hsub : (P.rank (T₀ ∩ U₀) : ℤ) + (P.rank (T₀ ∪ U₀) : ℤ) ≤
            (P.rank T₀ : ℤ) + (P.rank U₀ : ℤ) := by
          exact_mod_cast P.rank_submodular T₀ U₀
        have hx_le := hx.2 (T₀ ∪ U₀)
        have hy_le := hy.2 (T₀ ∩ U₀)
        omega
      -- Peel off `u ∈ T₀ \ U₀` where `y u < x u` to find `v ∈ (T₀ \ U₀).erase u` with `x v < y v`.
      have hu_mem : u ∈ T₀ \ U₀ := Finset.mem_sdiff.mpr ⟨huT₀, huU₀⟩
      have hstrict : ∑ i ∈ (T₀ \ U₀).erase u, x i < ∑ i ∈ (T₀ \ U₀).erase u, y i := by
        have h1 := Finset.add_sum_erase (T₀ \ U₀) x hu_mem
        have h2 := Finset.add_sum_erase (T₀ \ U₀) y hu_mem
        omega
      have hex_v : ∃ v ∈ (T₀ \ U₀).erase u, x v < y v := by
        by_contra hnone
        push Not at hnone
        have hge : ∑ i ∈ (T₀ \ U₀).erase u, y i ≤ ∑ i ∈ (T₀ \ U₀).erase u, x i :=
          Finset.sum_le_sum fun i hi => hnone i hi
        omega
      obtain ⟨v, hv_mem, hv_lt⟩ := hex_v
      have hvu : v ≠ u := (Finset.mem_erase.mp hv_mem).1
      have hvT₀ : v ∈ T₀ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv_mem).2).1
      have hvU₀ : v ∉ U₀ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv_mem).2).2
      refine ⟨v, hv_lt, ?_, ?_, by norm_num⟩
      · -- Show `x - unitZ u + unitZ v ∈ polymatroidIntDom P`.
        refine ⟨fun i => ?_, fun S => ?_⟩
        · by_cases hiu : i = u
          · subst hiu; have := hy.1 i
            simp only [Pi.add_apply, Pi.sub_apply, unitZ, ↓reduceIte, hvu.symm]
            omega
          · by_cases hiv : i = v
            · subst hiv; have := hx.1 i
              simp only [Pi.add_apply, Pi.sub_apply, unitZ, hiu, ↓reduceIte]
              omega
            · simp only [Pi.add_apply, Pi.sub_apply, unitZ, hiu, hiv, ↓reduceIte, sub_zero,
                add_zero]
              exact hx.1 i
        · have hsum_eval : ∑ i ∈ S, (x - unitZ u + unitZ v) i =
              (∑ i ∈ S, x i) - (if u ∈ S then 1 else 0) + (if v ∈ S then 1 else 0) := by
            simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              unitZ]
            congr 1
            · congr 1
              simp [Finset.sum_ite_eq']
            · simp [Finset.sum_ite_eq']
          rw [hsum_eval]
          by_cases hcase : v ∈ S ∧ u ∉ S
          · have hnot_tight : ∑ i ∈ S, x i ≠ (P.rank S : ℤ) := fun ht =>
              hvU₀ (hU₀_sup S hcase.2 ht hcase.1)
            have hltS : ∑ i ∈ S, x i < (P.rank S : ℤ) := lt_of_le_of_ne (hx.2 S) hnot_tight
            simp only [hcase.1, hcase.2, ↓reduceIte]; omega
          · have hleS := hx.2 S
            by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
            · simp only [huS, hvS, ↓reduceIte]; omega
            · simp only [huS, hvS, ↓reduceIte]; omega
            · exact (hcase ⟨hvS, huS⟩).elim
            · simp only [huS, hvS, ↓reduceIte]; omega
      · -- Show `y + unitZ u - unitZ v ∈ polymatroidIntDom P`.
        refine ⟨fun i => ?_, fun S => ?_⟩
        · by_cases hiu : i = u
          · subst hiu; have := hy.1 i
            simp only [Pi.sub_apply, Pi.add_apply, unitZ, ↓reduceIte, hvu.symm]
            omega
          · by_cases hiv : i = v
            · subst hiv; have := hx.1 i
              simp only [Pi.sub_apply, Pi.add_apply, unitZ, hiu, ↓reduceIte]
              omega
            · simp only [Pi.sub_apply, Pi.add_apply, unitZ, hiu, hiv, ↓reduceIte, add_zero,
                sub_zero]
              exact hy.1 i
        · have hsum_eval : ∑ i ∈ S, (y + unitZ u - unitZ v) i =
              (∑ i ∈ S, y i) + (if u ∈ S then 1 else 0) - (if v ∈ S then 1 else 0) := by
            simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              unitZ]
            congr 1
            · congr 1
              simp [Finset.sum_ite_eq']
            · simp [Finset.sum_ite_eq']
          rw [hsum_eval]
          by_cases hcase : u ∈ S ∧ v ∉ S
          · have hnot_tight : ∑ i ∈ S, y i ≠ (P.rank S : ℤ) := fun ht =>
              hcase.2 (hT₀_sub S hcase.1 ht hvT₀)
            have hltS : ∑ i ∈ S, y i < (P.rank S : ℤ) := lt_of_le_of_ne (hy.2 S) hnot_tight
            simp only [hcase.1, hcase.2, ↓reduceIte]; omega
          · have hleS := hy.2 S
            by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
            · simp only [huS, hvS, ↓reduceIte]; omega
            · exact (hcase ⟨huS, hvS⟩).elim
            · simp only [huS, hvS, ↓reduceIte]; omega
            · simp only [huS, hvS, ↓reduceIte]; omega
  simpa using hzero.add_separable φ hφ

/-- `{0, 1}`-indicator domain of independent sets of a `FinMatroid V`. -/
def matroidIndepDom (M : DATG.Core.MatroidIntersection.FinMatroid V) : Set (V → ℤ) :=
  {x : V → ℤ | ∃ I : Finset V, M.Indep I ∧ x = indZ I}

/-- Exact identity: the independent-set indicator domain of `M` coincides with the integer
polytope of `M.toPolymatroid`. -/
theorem matroidIndepDom_eq_polymatroidIntDom (M : DATG.Core.MatroidIntersection.FinMatroid V) :
    matroidIndepDom M = polymatroidIntDom M.toPolymatroid := by
  ext x
  constructor
  · rintro ⟨I, hI, rfl⟩
    refine ⟨fun i => by simp only [indZ]; split_ifs <;> omega, fun S => ?_⟩
    have hsum : ∑ i ∈ S, indZ I i = ((S ∩ I).card : ℤ) := by
      simp only [indZ, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
    rw [hsum]
    have hsub : S ∩ I ⊆ S := Finset.inter_subset_left
    have hind : M.Indep (S ∩ I) := M.indep_subset Finset.inter_subset_right hI
    exact_mod_cast M.card_le_rank hsub hind
  · rintro ⟨hnn, hle⟩
    have h01 : ∀ i : V, x i = 0 ∨ x i = 1 := by
      intro i
      have h1 := hnn i
      have h2 := hle {i}
      simp only [Finset.sum_singleton] at h2
      have h3 : M.rank {i} ≤ 1 := by
        simpa using M.rank_le_card {i}
      change x i ≤ (M.rank {i} : ℤ) at h2
      omega
    let I : Finset V := Finset.univ.filter fun i => x i = 1
    have hxI : x = indZ I := by
      funext i
      simp only [indZ, I, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h01 i with h | h <;> simp [h]
    refine ⟨I, ?_, hxI⟩
    have hsum : ∑ i ∈ I, x i = (I.card : ℤ) := by
      calc ∑ i ∈ I, x i = ∑ i ∈ I, (1 : ℤ) :=
            Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = (I.card : ℤ) := by simp
    have hI_le : I.card ≤ M.rank I := by
      have h := hle I
      rw [hsum] at h
      exact_mod_cast h
    exact M.rank_eq_card_iff_indep.mp (le_antisymm (M.rank_le_card I) hI_le)

/-- **`FinMatroid` Independent-Set `M♮`-Convexity Theorem:**
For EVERY finite matroid `M : MatroidIntersection.FinMatroid V` and EVERY separable
discrete-convex cost `φ`, the independent-set indicator domain `matroidIndepDom M` with cost
`∑ i, φ i (x i)` is `M♮`-convex! -/
theorem finMatroid_indep_isMNatConvex (M : DATG.Core.MatroidIntersection.FinMatroid V)
    (φ : V → ℤ → ℝ) (hφ : ∀ i : V, IsDiscreteConvex1D (φ i)) :
    IsMNatConvexOn (matroidIndepDom M) (fun x => ∑ i : V, φ i (x i)) := by
  rw [matroidIndepDom_eq_polymatroidIntDom M]
  exact polymatroid_intPolytope_isMNatConvex M.toPolymatroid φ hφ

end MNatConvexity

/-! ## Section 4: Frank's Discrete Separation Theorem (1982) & Discrete Fenchel Duality (Murota 1998) -/

section FrankSeparationFenchel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Integer submodular set function: `f(A ∩ B) + f(A ∪ B) ≤ f(A) + f(B)`. -/
def IsIntSubmodular (f : Finset V → ℤ) : Prop :=
  ∀ A B : Finset V, f (A ∩ B) + f (A ∪ B) ≤ f A + f B

/-- Integer supermodular set function: `p(A) + p(B) ≤ p(A ∩ B) + p(A ∪ B)`. -/
def IsIntSupermodular (p : Finset V → ℤ) : Prop :=
  ∀ A B : Finset V, p A + p B ≤ p (A ∩ B) + p (A ∪ B)

/-- **`LucchesiYounger` Crossing Bridge:** every integer submodular / supermodular set function
is crossing-submodular / crossing-supermodular on every family `ℱ`. -/
lemma IsIntSubmodular.isCrossingSubmodular {f : Finset V → ℤ} (hf : IsIntSubmodular f)
    (ℱ : Finset (Finset V)) :
    DATG.Core.LucchesiYounger.IsCrossingSubmodular ℱ f :=
  fun U _ W _ _ => hf U W

lemma IsIntSupermodular.isCrossingSupermodular {p : Finset V → ℤ} (hp : IsIntSupermodular p)
    (ℱ : Finset (Finset V)) :
    DATG.Core.LucchesiYounger.IsCrossingSupermodular ℱ p :=
  fun U _ W _ _ => hp U W

/-- Cast an integer submodular function with `f ∅ = 0` to a real `SubmodularFn V`. -/
def submodularFnOfInt {f : Finset V → ℤ} (hf0 : f ∅ = 0) (hf : IsIntSubmodular f) :
    SubmodularFn V where
  val S := (f S : ℝ)
  val_empty := by simp [hf0]
  submodular A B := by exact_mod_cast hf A B

/-- **Frank's Discrete Separation Theorem (1982):**
For EVERY integer supermodular `p : Finset V → ℤ` and integer submodular `f : Finset V → ℤ`
with `p ∅ = 0`, `f ∅ = 0`, and `∀ S, p S ≤ f S`, there exists an **integer vector**
`m : V → ℤ` separating `p` and `f`:
`∀ S : Finset V, p S ≤ ∑ i ∈ S, m i ∧ ∑ i ∈ S, m i ≤ f S`.
Proved directly from Edmonds's Polymatroid Intersection Theorem
(`DATG.Core.MatroidIntersection.edmonds_polymatroid_intersection`). -/
theorem frank_discrete_separation (p f : Finset V → ℤ)
    (hp0 : p ∅ = 0) (hf0 : f ∅ = 0)
    (hp : IsIntSupermodular p) (hf : IsIntSubmodular f)
    (hle : ∀ S : Finset V, p S ≤ f S) :
    ∃ m : V → ℤ, ∀ S : Finset V, p S ≤ ∑ i ∈ S, m i ∧ ∑ i ∈ S, m i ≤ f S := by
  -- Dual submodular function `pDual S := p univ - p (univ \ S)`.
  let pDual : Finset V → ℤ := fun S => p Finset.univ - p (Finset.univ \ S)
  have hpDual0 : pDual ∅ = 0 := by simp [pDual]
  have hpDual_univ : pDual Finset.univ = p Finset.univ := by simp [pDual, hp0]
  have hpDual_sub : IsIntSubmodular pDual := by
    intro A B
    have h1 : Finset.univ \ (A ∩ B) = (Finset.univ \ A) ∪ (Finset.univ \ B) := by
      ext v; simp; tauto
    have h2 : Finset.univ \ (A ∪ B) = (Finset.univ \ A) ∩ (Finset.univ \ B) := by
      ext v; simp
    have hsup := hp (Finset.univ \ A) (Finset.univ \ B)
    simp only [pDual, h1, h2]
    omega
  -- Choose modular shift `M : ℕ` large enough to make both shifted functions monotone & nonnegative.
  let Bf : ℕ := Finset.univ.sup fun S : Finset V => (f S).natAbs
  let Bp : ℕ := Finset.univ.sup fun S : Finset V => (pDual S).natAbs
  let M : ℕ := 2 * (Bf + Bp)
  have hf_bound : ∀ S : Finset V, -(Bf : ℤ) ≤ f S ∧ f S ≤ (Bf : ℤ) := fun S => by
    have h := Finset.le_sup (f := fun T : Finset V => (f T).natAbs) (Finset.mem_univ S)
    omega
  have hpD_bound : ∀ S : Finset V, -(Bp : ℤ) ≤ pDual S ∧ pDual S ≤ (Bp : ℤ) := fun S => by
    have h := Finset.le_sup (f := fun T : Finset V => (pDual T).natAbs) (Finset.mem_univ S)
    omega
  have hf_mono_Z : ∀ {A B : Finset V}, A ⊆ B →
      f A + (M : ℤ) * (A.card : ℤ) ≤ f B + (M : ℤ) * (B.card : ℤ) := by
    intro A B hAB
    by_cases heq : A = B
    · subst heq; exact le_rfl
    · have hlt : A.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAB, heq⟩)
      have hA := hf_bound A
      have hB := hf_bound B
      have hcard_ge : (1 : ℤ) ≤ (B.card : ℤ) - (A.card : ℤ) := by omega
      have hM_mul : (M : ℤ) ≤ (M : ℤ) * ((B.card : ℤ) - (A.card : ℤ)) := by nlinarith
      simp only [M] at hM_mul ⊢
      push_cast at hM_mul ⊢
      nlinarith
  have hpD_mono_Z : ∀ {A B : Finset V}, A ⊆ B →
      pDual A + (M : ℤ) * (A.card : ℤ) ≤ pDual B + (M : ℤ) * (B.card : ℤ) := by
    intro A B hAB
    by_cases heq : A = B
    · subst heq; exact le_rfl
    · have hlt : A.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAB, heq⟩)
      have hA := hpD_bound A
      have hB := hpD_bound B
      have hcard_ge : (1 : ℤ) ≤ (B.card : ℤ) - (A.card : ℤ) := by omega
      have hM_mul : (M : ℤ) ≤ (M : ℤ) * ((B.card : ℤ) - (A.card : ℤ)) := by nlinarith
      simp only [M] at hM_mul ⊢
      push_cast at hM_mul ⊢
      nlinarith
  have hf_nn : ∀ S : Finset V, 0 ≤ f S + (M : ℤ) * (S.card : ℤ) := fun S => by
    have h := hf_mono_Z (Finset.empty_subset S)
    simpa [hf0] using h
  have hpD_nn : ∀ S : Finset V, 0 ≤ pDual S + (M : ℤ) * (S.card : ℤ) := fun S => by
    have h := hpD_mono_Z (Finset.empty_subset S)
    simpa [hpDual0] using h
  -- Package `f₁` and `f₂` as integer `Polymatroid V` instances.
  let P₁ : DATG.Core.MatroidIntersection.Polymatroid V :=
    { rank := fun S => (f S + (M : ℤ) * (S.card : ℤ)).toNat
      rank_empty := by simp [hf0]
      rank_mono := fun {A B} hAB => by
        have h1 := hf_mono_Z hAB
        have hA := hf_nn A
        have hB := hf_nn B
        omega
      rank_submodular := fun A B => by
        have hsub := hf A B
        have hcard := Finset.card_union_add_card_inter A B
        have h1 := hf_nn (A ∩ B)
        have h2 := hf_nn (A ∪ B)
        have h3 := hf_nn A
        have h4 := hf_nn B
        have hmod : (M : ℤ) * ((A ∩ B).card : ℤ) + (M : ℤ) * ((A ∪ B).card : ℤ) =
            (M : ℤ) * (A.card : ℤ) + (M : ℤ) * (B.card : ℤ) := by
          have hc : ((A ∩ B).card : ℤ) + ((A ∪ B).card : ℤ) = (A.card : ℤ) + (B.card : ℤ) := by
            omega
          rw [← mul_add, ← mul_add, hc]
        omega }
  let P₂ : DATG.Core.MatroidIntersection.Polymatroid V :=
    { rank := fun S => (pDual S + (M : ℤ) * (S.card : ℤ)).toNat
      rank_empty := by simp [hpDual0]
      rank_mono := fun {A B} hAB => by
        have h1 := hpD_mono_Z hAB
        have hA := hpD_nn A
        have hB := hpD_nn B
        omega
      rank_submodular := fun A B => by
        have hsub := hpDual_sub A B
        have hcard := Finset.card_union_add_card_inter A B
        have h1 := hpD_nn (A ∩ B)
        have h2 := hpD_nn (A ∪ B)
        have h3 := hpD_nn A
        have h4 := hpD_nn B
        have hmod : (M : ℤ) * ((A ∩ B).card : ℤ) + (M : ℤ) * ((A ∪ B).card : ℤ) =
            (M : ℤ) * (A.card : ℤ) + (M : ℤ) * (B.card : ℤ) := by
          have hc : ((A ∩ B).card : ℤ) + ((A ∪ B).card : ℤ) = (A.card : ℤ) + (B.card : ℤ) := by
            omega
          rw [← mul_add, ← mul_add, hc]
        omega }
  have hP₁_cast : ∀ S : Finset V, (P₁.rank S : ℤ) = f S + (M : ℤ) * (S.card : ℤ) := fun S =>
    Int.toNat_of_nonneg (hf_nn S)
  have hP₂_cast : ∀ S : Finset V, (P₂.rank S : ℤ) = pDual S + (M : ℤ) * (S.card : ℤ) := fun S =>
    Int.toNat_of_nonneg (hpD_nn S)
  -- Apply Edmonds's Polymatroid Intersection Theorem!
  obtain ⟨x, hx₁, hx₂, A, hEq⟩ := DATG.Core.MatroidIntersection.edmonds_polymatroid_intersection P₁ P₂
  have hsum_eq_Z : (∑ i : V, (x i : ℤ)) = (P₁.rank A : ℤ) + (P₂.rank (Finset.univ \ A) : ℤ) := by
    exact_mod_cast hEq
  have hsdiff_sdiff : Finset.univ \ (Finset.univ \ A) = A := by
    ext v; simp
  have hcard_compl : (A.card : ℤ) + ((Finset.univ \ A).card : ℤ) = (Fintype.card V : ℤ) := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    have h2 : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
    omega
  rw [hP₁_cast A, hP₂_cast (Finset.univ \ A)] at hsum_eq_Z
  simp only [pDual, hsdiff_sdiff] at hsum_eq_Z
  have hsum_le_univ : (∑ i : V, (x i : ℤ)) ≤ p Finset.univ + (M : ℤ) * (Fintype.card V : ℤ) := by
    have h1 : (∑ i : V, (x i : ℤ)) ≤ (P₂.rank Finset.univ : ℤ) := by
      exact_mod_cast hx₂ Finset.univ
    rw [hP₂_cast Finset.univ, hpDual_univ, Finset.card_univ] at h1
    exact h1
  have hsum_ge_univ : p Finset.univ + (M : ℤ) * (Fintype.card V : ℤ) ≤ ∑ i : V, (x i : ℤ) := by
    have hA := hle A
    nlinarith
  have hsum_total : (∑ i : V, (x i : ℤ)) = p Finset.univ + (M : ℤ) * (Fintype.card V : ℤ) :=
    le_antisymm hsum_le_univ hsum_ge_univ
  -- Define separating integer vector `m i := (x i : ℤ) - M`.
  let m : V → ℤ := fun i => (x i : ℤ) - (M : ℤ)
  have hm_sum : ∀ S : Finset V, ∑ i ∈ S, m i = (∑ i ∈ S, (x i : ℤ)) - (M : ℤ) * (S.card : ℤ) := by
    intro S
    simp only [m, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  refine ⟨m, fun S => ⟨?_, ?_⟩⟩
  · -- Lower bound `p S ≤ ∑ i ∈ S, m i`.
    have hcompl_le : ∑ i ∈ Finset.univ \ S, (x i : ℤ) ≤
        (p Finset.univ - p S) + (M : ℤ) * ((Finset.univ \ S).card : ℤ) := by
      have h1 : (∑ i ∈ Finset.univ \ S, (x i : ℤ)) ≤ (P₂.rank (Finset.univ \ S) : ℤ) := by
        exact_mod_cast hx₂ (Finset.univ \ S)
      rw [hP₂_cast (Finset.univ \ S)] at h1
      have hsdiff_S : Finset.univ \ (Finset.univ \ S) = S := by ext v; simp
      simpa only [pDual, hsdiff_S] using h1
    have hsplit : (∑ i ∈ S, (x i : ℤ)) + (∑ i ∈ Finset.univ \ S, (x i : ℤ)) =
        ∑ i : V, (x i : ℤ) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hcard_S : (S.card : ℤ) + ((Finset.univ \ S).card : ℤ) = (Fintype.card V : ℤ) := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      have h2 : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
      omega
    rw [hm_sum S]
    nlinarith
  · -- Upper bound `∑ i ∈ S, m i ≤ f S`.
    have h1 : (∑ i ∈ S, (x i : ℤ)) ≤ (P₁.rank S : ℤ) := by
      exact_mod_cast hx₁ S
    rw [hP₁_cast S] at h1
    rw [hm_sum S]
    omega

/-- Discrete convex (Fenchel) conjugate of an integer set function `f : Finset V → ℤ`:
`f*(m) = max_{S : Finset V} (∑ i ∈ S, m i - f S)`. -/
noncomputable def fenchelConjInt (f : Finset V → ℤ) (m : V → ℤ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty fun S => (∑ i ∈ S, m i) - f S

/-- Discrete concave conjugate of an integer set function `p : Finset V → ℤ`:
`p°(m) = min_{S : Finset V} (∑ i ∈ S, m i - p S)`. -/
noncomputable def concaveConjInt (p : Finset V → ℤ) (m : V → ℤ) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty fun S => (∑ i ∈ S, m i) - p S

omit [DecidableEq V] in
lemma le_fenchelConjInt (f : Finset V → ℤ) (m : V → ℤ) (S : Finset V) :
    (∑ i ∈ S, m i) - f S ≤ fenchelConjInt f m :=
  Finset.le_sup' (fun T => (∑ i ∈ T, m i) - f T) (Finset.mem_univ S)

omit [DecidableEq V] in
lemma concaveConjInt_le (p : Finset V → ℤ) (m : V → ℤ) (S : Finset V) :
    concaveConjInt p m ≤ (∑ i ∈ S, m i) - p S :=
  Finset.inf'_le (fun T => (∑ i ∈ T, m i) - p T) (Finset.mem_univ S)

omit [DecidableEq V] in
/-- Weak discrete Fenchel duality for ANY pair of set functions `f, p : Finset V → ℤ`. -/
theorem discrete_fenchel_weak_duality (f p : Finset V → ℤ) (S : Finset V) (m : V → ℤ) :
    concaveConjInt p m - fenchelConjInt f m ≤ f S - p S := by
  have h1 := concaveConjInt_le p m S
  have h2 := le_fenchelConjInt f m S
  omega

/-- **Exact Discrete Fenchel Duality for Submodular–Supermodular Pairs (Murota 1998):**
For EVERY integer submodular `f : Finset V → ℤ` and integer supermodular `p : Finset V → ℤ`
with `f ∅ = 0` and `p ∅ = 0`:
`min_{S : Finset V} (f S - p S) = max_{m : V → ℤ} (p°(m) - f*(m))`,
with exact attainment by an **integer** dual vector `m : V → ℤ`! -/
theorem discrete_fenchel_submod_supermod (f p : Finset V → ℤ)
    (hf0 : f ∅ = 0) (hp0 : p ∅ = 0)
    (hf : IsIntSubmodular f) (hp : IsIntSupermodular p) :
    (∀ (S : Finset V) (m : V → ℤ), concaveConjInt p m - fenchelConjInt f m ≤ f S - p S) ∧
    ∃ (S : Finset V) (m : V → ℤ),
      (∀ T : Finset V, f S - p S ≤ f T - p T) ∧
      (∀ m' : V → ℤ, concaveConjInt p m' - fenchelConjInt f m' ≤
        concaveConjInt p m - fenchelConjInt f m) ∧
      concaveConjInt p m - fenchelConjInt f m = f S - p S := by
  let k : ℤ := Finset.univ.inf' Finset.univ_nonempty fun S => f S - p S
  obtain ⟨Sstar, _, hSstar⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun S : Finset V => f S - p S)
  have hSstar_eq : f Sstar - p Sstar = k := hSstar.symm
  have hk_le : ∀ T : Finset V, k ≤ f T - p T := fun T =>
    Finset.inf'_le (fun U : Finset V => f U - p U) (Finset.mem_univ T)
  have hk_nonpos : k ≤ 0 := by
    have h0 := hk_le ∅
    rw [hf0, hp0] at h0
    omega
  -- Shift `f` upward by `-k ≥ 0` on nonempty sets while preserving `f' ∅ = 0` and submodularity.
  let f' : Finset V → ℤ := fun S => if S = ∅ then 0 else f S - k
  have hf'0 : f' ∅ = 0 := by simp [f']
  have hf'_sub : IsIntSubmodular f' := by
    intro A B
    by_cases hA : A = ∅
    · subst hA; simp [f']
    · by_cases hB : B = ∅
      · subst hB; simp [f']
      · have hAB_u : A ∪ B ≠ ∅ := fun h => hA (Finset.union_eq_empty.mp h).1
        by_cases hAB_i : A ∩ B = ∅
        · have hsub := hf A B
          rw [hAB_i, hf0] at hsub
          simp only [f', hA, hB, hAB_u, hAB_i, ↓reduceIte]
          omega
        · have hsub := hf A B
          simp only [f', hA, hB, hAB_u, hAB_i, ↓reduceIte]
          omega
  have hle' : ∀ S : Finset V, p S ≤ f' S := by
    intro S
    by_cases hS : S = ∅
    · subst hS; simp [f', hp0]
    · have h := hk_le S
      simp only [f', hS, ↓reduceIte]
      omega
  obtain ⟨m, hm⟩ := frank_discrete_separation p f' hp0 hf'0 hp hf'_sub hle'
  -- Compute `p°(m) = 0` and `f*(m) ≤ -k`.
  have hp_conj_ge : 0 ≤ concaveConjInt p m := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun S _ => ?_
    have := (hm S).1
    omega
  have hf_conj_le : fenchelConjInt f m ≤ -k := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; simp [hf0]; omega
    · have h := (hm S).2
      simp only [f', hS, ↓reduceIte] at h
      omega
  have hweak := discrete_fenchel_weak_duality f p Sstar m
  have hEq : concaveConjInt p m - fenchelConjInt f m = f Sstar - p Sstar := by omega
  refine ⟨discrete_fenchel_weak_duality f p, Sstar, m, ?_, ?_, hEq⟩
  · intro T
    rw [hSstar_eq]
    exact hk_le T
  · intro m'
    rw [hEq]
    exact discrete_fenchel_weak_duality f p Sstar m'

/-- **Exact `BasePoly` ↔ `Lovász Extension` Fenchel Conjugate Duality:**
For every submodular function `f : SubmodularFn V`:
1. The support function of `B(f)` (Fenchel conjugate of `δ_{B(f)}`) equals `lovaszExt f`:
   `∀ x, sSup {y ⬝ᵥ x | y ∈ B(f)} = lovaszExt f x` (attained in `B(f)`).
2. The Fenchel conjugate `(lovaszExt f)^*(y) = sup_x (y ⬝ᵥ x - lovaszExt f x)` is bounded above
   if and only if `y ∈ B(f)`, in which case it equals `0`. -/
theorem basePoly_fenchel_conjugate_eq_lovaszExt (f : SubmodularFn V) :
    (∀ x : V → ℝ,
      sSup {r : ℝ | ∃ y : V → ℝ, InBasePoly f y ∧ r = y ⬝ᵥ x} = lovaszExt f x) ∧
    (∀ y : V → ℝ,
      InBasePoly f y ↔ BddAbove (Set.range fun x : V → ℝ => y ⬝ᵥ x - lovaszExt f x)) ∧
    (∀ y : V → ℝ,
      InBasePoly f y → sSup (Set.range fun x : V → ℝ => y ⬝ᵥ x - lovaszExt f x) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨y_x, hy_base, hy_eq, hy_dom⟩ := lovaszExt_eq_sup_basePoly f x
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨lovaszExt f x, y_x, hy_base, hy_eq.symm⟩ ?_
      rintro r ⟨y, hy, rfl⟩
      exact hy_dom y hy
    · refine le_csSup ⟨lovaszExt f x, ?_⟩ ⟨y_x, hy_base, hy_eq.symm⟩
      rintro r ⟨y, hy, rfl⟩
      exact hy_dom y hy
  · intro y
    constructor
    · intro hy
      refine ⟨0, ?_⟩
      rintro _ ⟨x, rfl⟩
      obtain ⟨_, _, _, hy_dom⟩ := lovaszExt_eq_sup_basePoly f x
      linarith [hy_dom y hy]
    · rintro ⟨B, hB⟩
      have hsubmod : InSubmodPoly f y := by
        intro S
        by_contra hlt
        push Not at hlt
        let δ : ℝ := (∑ i ∈ S, y i) - f.val S
        have hδ : 0 < δ := sub_pos.mpr hlt
        let t : ℝ := max 1 ((B + 1) / δ)
        have ht_nn : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
        have ht_ge : (B + 1) / δ ≤ t := le_max_right _ _
        have hval := hB ⟨t • indR S, rfl⟩
        dsimp only at hval
        have hdot : y ⬝ᵥ (t • indR S) = t * ∑ i ∈ S, y i := by
          rw [← dotProduct_indR y S]
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hdot, lovaszExt_posHomog f ht_nn (indR S), lovaszExt_indicator f S] at hval
        have hmul : B + 1 ≤ t * δ := (div_le_iff₀ hδ).mp ht_ge
        have : t * (∑ i ∈ S, y i) - t * f.val S = t * δ := by simp only [δ]; ring
        linarith
      refine ⟨hsubmod, le_antisymm (hsubmod Finset.univ) ?_⟩
      by_contra hlt
      push Not at hlt
      let δ : ℝ := f.val Finset.univ - ∑ i : V, y i
      have hδ : 0 < δ := sub_pos.mpr hlt
      let t : ℝ := max 1 ((B + 1) / δ)
      have ht_ge : (B + 1) / δ ≤ t := le_max_right _ _
      let x : V → ℝ := fun _ => -t
      have hval := hB ⟨x, rfl⟩
      dsimp only at hval
      have hlov : lovaszExt f x = (-t) * f.val Finset.univ := by
        have hx0 : x = fun i => (0 : V → ℝ) i + (-t) := by funext i; simp [x]
        rw [hx0, lovaszExt_add_const f 0 (-t), lovaszExt_zero]
        ring
      have hdot : y ⬝ᵥ x = (-t) * ∑ i : V, y i := by
        simp only [dotProduct, x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hdot, hlov] at hval
      have hmul : B + 1 ≤ t * δ := (div_le_iff₀ hδ).mp ht_ge
      have : (-t) * (∑ i : V, y i) - (-t) * f.val Finset.univ = t * δ := by simp only [δ]; ring
      linarith
  · intro y hy
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, 0, by simp [dotProduct, lovaszExt_zero]⟩ ?_
      rintro _ ⟨x, rfl⟩
      obtain ⟨_, _, _, hy_dom⟩ := lovaszExt_eq_sup_basePoly f x
      linarith [hy_dom y hy]
    · refine le_csSup ⟨0, ?_⟩ ⟨0, by simp [dotProduct, lovaszExt_zero]⟩
      rintro _ ⟨x, rfl⟩
      obtain ⟨_, _, _, hy_dom⟩ := lovaszExt_eq_sup_basePoly f x
      linarith [hy_dom y hy]

end FrankSeparationFenchel

/-! ## Section 5: Explicit Lovász Extension of Weighted `k`-Step Neighborhood Boundary -/

section WeightedReachBoundaryLovasz

variable {V : Type*} [Fintype V] [DecidableEq V]

open DATG.Core.Coverage
open DATG.Core.GaloisResidual

/-- Reflexive `≤ k`-step in-neighborhood `ReachLe_k^{in}(y) = {x ∈ V | ReachLe D k x y}`. -/
noncomputable def reachLeIn (D : Digraph V) (k : ℕ) (y : V) : Finset V :=
  Finset.univ.filter fun x => ReachLe D k x y

omit [DecidableEq V] in
@[simp]
lemma mem_reachLeIn {D : Digraph V} {k : ℕ} {x y : V} :
    x ∈ reachLeIn D k y ↔ ReachLe D k x y := by
  simp [reachLeIn]

omit [DecidableEq V] in
lemma self_mem_reachLeIn (D : Digraph V) (k : ℕ) (y : V) : y ∈ reachLeIn D k y :=
  mem_reachLeIn.mpr (reachLe_refl D k y)

omit [DecidableEq V] in
lemma reachLeIn_nonempty (D : Digraph V) (k : ℕ) (y : V) : (reachLeIn D k y).Nonempty :=
  ⟨y, self_mem_reachLeIn D k y⟩

omit [DecidableEq V] in
lemma reachLeIn_zero (D : Digraph V) (y : V) : reachLeIn D 0 y = {y} := by
  ext x
  simp only [mem_reachLeIn, ReachLe, Nat.le_zero, exists_eq_left, ReachIn, Finset.mem_singleton]

lemma reachLeIn_one (D : Digraph V) (y : V) : reachLeIn D 1 y = D.closedIn {y} := by
  ext x
  simp only [mem_reachLeIn, reachLe_one_iff, Digraph.mem_closedIn, Finset.mem_singleton,
    exists_eq_left]

/-- **Real-Weighted `k`-Step Neighborhood Boundary `SubmodularFn`:**
`F_k(S) = ∑ y ∈ reachBall D k S \ S, w y` for any finite digraph `D`, step horizon `k : ℕ`, and
nonnegative real vertex weight `w : V → ℝ`. -/
noncomputable def SubmodularFn.ofRealWeightedReachBoundary
    (D : Digraph V) (k : ℕ) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) : SubmodularFn V where
  val S := ∑ y ∈ reachBall D k S \ S, w y
  val_empty := by
    have h0 : reachBall D k (∅ : Finset V) = ∅ := by
      ext y; simp [mem_reachBall]
    simp [h0]
  submodular A B := realWeightedReachBoundary_submodular D k hw A B

/-- Explicit closed-form max-minus formula for the Lovász extension of the weighted `k`-step
neighborhood boundary:
`Φ̂_k(z) = ∑ y : V, w y * (max_{x ∈ ReachLe_k^{in}(y)} z x - z y)`. -/
noncomputable def reachBoundaryLovaszFormula
    (D : Digraph V) (k : ℕ) (w : V → ℝ) (z : V → ℝ) : ℝ :=
  ∑ y : V, w y * ((reachLeIn D k y).sup' (reachLeIn_nonempty D k y) z - z y)

/-- **MAIN THEOREM (Closed-Form Lovász Extension of Weighted `k`-Step Neighborhood Boundary):**
For EVERY finite digraph `D`, EVERY horizon `k : ℕ`, EVERY nonnegative real vertex weight
`w : V → ℝ`, and EVERY (arbitrary signed) real vector `z : V → ℝ`:
`lovaszExt (ofRealWeightedReachBoundary D k w hw) z = ∑ y, w y * (max_{x ∈ ReachLe_k^{in}(y)} z x - z y)`. -/
theorem lovaszExt_reachBoundary_eq_sum_max_sub
    (D : Digraph V) (k : ℕ) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) (z : V → ℝ) :
    lovaszExt (SubmodularFn.ofRealWeightedReachBoundary D k w hw) z =
      reachBoundaryLovaszFormula D k w z := by
  let n := Fintype.card V
  let σ : Fin n ≃ V := Classical.choose (exists_decreasing_equiv z)
  have hσ : ∀ i j : Fin n, i ≤ j → z (σ j) ≤ z (σ i) :=
    Classical.choose_spec (exists_decreasing_equiv z)
  let δ : Fin n → ℝ := fun j =>
    z (σ j) - if h : j.1 + 1 < n then z (σ ⟨j.1 + 1, h⟩) else 0
  -- Suffix telescoping identity: `∑_{j : Fin n, a ≤ j} δ j = z (σ a)`.
  have htel : ∀ (m : ℕ) (a : Fin n), n - a.1 = m →
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j), δ j) = z (σ a) := by
    intro m
    induction m with
    | zero => intro a ha; omega
    | succ m ih =>
      intro a ha
      by_cases hlt : a.1 + 1 < n
      · let a' : Fin n := ⟨a.1 + 1, hlt⟩
        have hfilt : Finset.univ.filter (fun j : Fin n => a ≤ j) =
            insert a (Finset.univ.filter (fun j : Fin n => a' ≤ j)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
            Fin.ext_iff, a']
          omega
        have ha_not : a ∉ Finset.univ.filter (fun j : Fin n => a' ≤ j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, a']
          omega
        rw [hfilt, Finset.sum_insert ha_not, ih a' (by simp [a']; omega)]
        simp only [δ, hlt, ↓reduceDIte, a']
        ring
      · have hfilt : Finset.univ.filter (fun j : Fin n => a ≤ j) = {a} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton]
        simp [δ, hlt]
  -- Expand `lovaszExt` along `σ` and interchange summation over `j : Fin n` and `y : V`.
  change lovaszExtWith (fun S => ∑ y ∈ reachBall D k S \ S, w y) σ z =
    reachBoundaryLovaszFormula D k w z
  unfold lovaszExtWith reachBoundaryLovaszFormula
  have hswap :
      (∑ j : Fin n, δ j * ∑ y ∈ reachBall D k (enumPrefix σ (j.1 + 1)) \ enumPrefix σ (j.1 + 1), w y) =
      ∑ y : V, w y * ∑ j ∈ Finset.univ.filter (fun j : Fin n =>
        y ∈ reachBall D k (enumPrefix σ (j.1 + 1)) \ enumPrefix σ (j.1 + 1)), δ j := by
    calc ∑ j : Fin n, δ j * ∑ y ∈ reachBall D k (enumPrefix σ (j.1 + 1)) \ enumPrefix σ (j.1 + 1), w y
        = ∑ j : Fin n, ∑ y : V,
            if y ∈ reachBall D k (enumPrefix σ (j.1 + 1)) \ enumPrefix σ (j.1 + 1)
            then δ j * w y else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          congr 1; ext y; simp
      _ = ∑ y : V, ∑ j : Fin n,
            if y ∈ reachBall D k (enumPrefix σ (j.1 + 1)) \ enumPrefix σ (j.1 + 1)
            then δ j * w y else 0 := Finset.sum_comm
      _ = ∑ y : V, w y * ∑ j ∈ Finset.univ.filter (fun j : Fin n =>
            y ∈ reachBall D k (enumPrefix σ (j.1 + 1)) \ enumPrefix σ (j.1 + 1)), δ j := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  change (∑ j : Fin n, δ j * ∑ y ∈ reachBall D k (enumPrefix σ (j.1 + 1)) \ enumPrefix σ (j.1 + 1), w y) = _
  rw [hswap]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  -- For each `y`, let `a_y := min_{x ∈ ReachLe_k^{in}(y)} σ⁻¹(x)`.
  let a : Fin n := (reachLeIn D k y).inf' (reachLeIn_nonempty D k y) σ.symm
  have ha_le : ∀ x ∈ reachLeIn D k y, a ≤ σ.symm x := fun x hx =>
    Finset.inf'_le σ.symm hx
  have ha_le_y : a ≤ σ.symm y := ha_le y (self_mem_reachLeIn D k y)
  -- `z (σ a) = max_{x ∈ ReachLe_k^{in}(y)} z x` because `σ` is non-increasing.
  have hza_eq : z (σ a) = (reachLeIn D k y).sup' (reachLeIn_nonempty D k y) z := by
    obtain ⟨x₀, hx₀, hax₀⟩ := Finset.exists_mem_eq_inf' (reachLeIn_nonempty D k y) σ.symm
    apply le_antisymm
    · have hx₀_eq : σ a = x₀ := by
        change σ ((reachLeIn D k y).inf' (reachLeIn_nonempty D k y) σ.symm) = x₀
        rw [hax₀, Equiv.apply_symm_apply]
      rw [hx₀_eq]
      exact Finset.le_sup' z hx₀
    · refine Finset.sup'_le (reachLeIn_nonempty D k y) z fun x hx => ?_
      have h1 := hσ a (σ.symm x) (ha_le x hx)
      simpa using h1
  -- Characterize the active index set `{j | y ∈ reachBall D k (P_σ(j+1)) \ P_σ(j+1)} = [a, σ⁻¹(y))`.
  have hfilt_eq :
      Finset.univ.filter (fun j : Fin n =>
        y ∈ reachBall D k (enumPrefix σ (j.1 + 1)) \ enumPrefix σ (j.1 + 1)) =
      Finset.univ.filter (fun j : Fin n => a ≤ j ∧ j < σ.symm y) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, mem_reachBall,
      enumPrefix]
    constructor
    · rintro ⟨⟨x, hx, hxy⟩, hnot⟩
      refine ⟨le_trans (ha_le x (mem_reachLeIn.mpr hxy)) (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hx)), ?_⟩
      exact not_le.mp fun hle => hnot (Nat.lt_succ_of_le hle)
    · rintro ⟨haj, hjy⟩
      obtain ⟨x₀, hx₀, hax₀⟩ := Finset.exists_mem_eq_inf' (reachLeIn_nonempty D k y) σ.symm
      refine ⟨⟨x₀, ?_, mem_reachLeIn.mp hx₀⟩, ?_⟩
      · have hle : (σ.symm x₀).1 ≤ j.1 := by rw [← hax₀]; exact haj
        omega
      · have hlt : j.1 < (σ.symm y).1 := hjy
        omega
  rw [hfilt_eq]
  -- Split `[a, n) = [a, σ⁻¹(y)) ⊔ [σ⁻¹(y), n)` and telescope!
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin n => a ≤ j ∧ j < σ.symm y)
      (Finset.univ.filter fun j : Fin n => σ.symm y ≤ j) :=
    Finset.disjoint_filter.mpr fun j _ h1 h2 => not_lt_of_ge h2 h1.2
  have hunion :
      (Finset.univ.filter fun j : Fin n => a ≤ j ∧ j < σ.symm y) ∪
        (Finset.univ.filter fun j : Fin n => σ.symm y ≤ j) =
      Finset.univ.filter fun j : Fin n => a ≤ j := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact le_trans ha_le_y h2
    · intro h1
      by_cases hj : j < σ.symm y
      · exact Or.inl ⟨h1, hj⟩
      · exact Or.inr (le_of_not_gt hj)
  have hsum_add :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j ∧ j < σ.symm y), δ j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => σ.symm y ≤ j), δ j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j), δ j := by
    rw [← Finset.sum_union hdisj, hunion]
  have ht1 := htel (n - a.1) a rfl
  have ht2 := htel (n - (σ.symm y).1) (σ.symm y) rfl
  simp only [Equiv.apply_symm_apply] at ht2
  rw [ht1, ht2, hza_eq] at hsum_add
  linarith

/-- Exact agreement of `reachBoundaryLovaszFormula` with the set function `F_k(S)` on indicator
vectors `1_S`. -/
theorem reachBoundaryLovaszFormula_indicator
    (D : Digraph V) (k : ℕ) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) (S : Finset V) :
    reachBoundaryLovaszFormula D k w (indR S) = ∑ y ∈ reachBall D k S \ S, w y := by
  rw [← lovaszExt_reachBoundary_eq_sum_max_sub D k hw (indR S), lovaszExt_indicator]
  rfl

omit [DecidableEq V] in
/-- At `k = 0`, the boundary Lovász extension vanishes identically. -/
theorem reachBoundaryLovaszFormula_zero_step (D : Digraph V) (w z : V → ℝ) :
    reachBoundaryLovaszFormula D 0 w z = 0 := by
  unfold reachBoundaryLovaszFormula
  refine Finset.sum_eq_zero fun y _ => ?_
  have hsup : (reachLeIn D 0 y).sup' (reachLeIn_nonempty D 0 y) z = z y := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x hx => ?_
      rw [reachLeIn_zero, Finset.mem_singleton] at hx
      subst hx; exact le_rfl
    · exact Finset.le_sup' z (self_mem_reachLeIn D 0 y)
  rw [hsup, sub_self, mul_zero]

omit [DecidableEq V] in
/-- Nonnegativity of `reachBoundaryLovaszFormula` on all signed vectors `z : V → ℝ`. -/
theorem reachBoundaryLovaszFormula_nonneg
    (D : Digraph V) (k : ℕ) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) (z : V → ℝ) :
    0 ≤ reachBoundaryLovaszFormula D k w z := by
  refine Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (sub_nonneg.mpr ?_)
  exact Finset.le_sup' z (self_mem_reachLeIn D k y)

/-- Positive homogeneity of `reachBoundaryLovaszFormula`: `Φ̂_k(c • z) = c * Φ̂_k(z)` for `c ≥ 0`. -/
theorem reachBoundaryLovaszFormula_posHomog
    (D : Digraph V) (k : ℕ) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    {c : ℝ} (hc : 0 ≤ c) (z : V → ℝ) :
    reachBoundaryLovaszFormula D k w (c • z) = c * reachBoundaryLovaszFormula D k w z := by
  rw [← lovaszExt_reachBoundary_eq_sum_max_sub D k hw (c • z),
    ← lovaszExt_reachBoundary_eq_sum_max_sub D k hw z,
    lovaszExt_posHomog _ hc z]

/-- Constant-shift invariance of `reachBoundaryLovaszFormula`: `Φ̂_k(z + c·1) = Φ̂_k(z)`. -/
theorem reachBoundaryLovaszFormula_add_const
    (D : Digraph V) (k : ℕ) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) (z : V → ℝ) (c : ℝ) :
    reachBoundaryLovaszFormula D k w (fun v => z v + c) = reachBoundaryLovaszFormula D k w z := by
  rw [← lovaszExt_reachBoundary_eq_sum_max_sub D k hw (fun v => z v + c),
    ← lovaszExt_reachBoundary_eq_sum_max_sub D k hw z,
    lovaszExt_add_const]
  have huniv : (SubmodularFn.ofRealWeightedReachBoundary D k w hw).val Finset.univ = 0 := by
    have h0 : reachBall D k (Finset.univ : Finset V) \ Finset.univ = ∅ := by ext y; simp
    simp [SubmodularFn.ofRealWeightedReachBoundary, h0]
  rw [huniv, mul_zero, add_zero]

/-- Convexity of `reachBoundaryLovaszFormula` on `V → ℝ` (direct from Lovász's theorem). -/
theorem reachBoundaryLovaszFormula_convexOn
    (D : Digraph V) (k : ℕ) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    ConvexOn ℝ Set.univ (reachBoundaryLovaszFormula D k w) := by
  have heq : reachBoundaryLovaszFormula D k w =
      lovaszExt (SubmodularFn.ofRealWeightedReachBoundary D k w hw) := by
    funext z; exact (lovaszExt_reachBoundary_eq_sum_max_sub D k hw z).symm
  rw [heq]
  exact (lovaszExt_convex_iff_submodular
    (SubmodularFn.ofRealWeightedReachBoundary D k w hw).val_empty).mp
    (SubmodularFn.ofRealWeightedReachBoundary D k w hw).submodular

/-- Subadditivity (and hence sublinearity) of `reachBoundaryLovaszFormula` on `V → ℝ`. -/
theorem reachBoundaryLovaszFormula_subadditive
    (D : Digraph V) (k : ℕ) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) (z₁ z₂ : V → ℝ) :
    reachBoundaryLovaszFormula D k w (z₁ + z₂) ≤
      reachBoundaryLovaszFormula D k w z₁ + reachBoundaryLovaszFormula D k w z₂ := by
  have hconv := (reachBoundaryLovaszFormula_convexOn D k hw).2
    (Set.mem_univ z₁) (Set.mem_univ z₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ = (1 / 2 : ℝ) • (z₁ + z₂) := by
    funext v; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hmid, reachBoundaryLovaszFormula_posHomog D k hw (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hconv
  simp only [smul_eq_mul] at hconv
  linarith

/-! ### Explicit Base-Polyhedron Subgradient & Support-Function Realization -/

/-- Explicit base-polyhedron maximizing subgradient `g ∈ B(F_k)` for a vector `z : V → ℝ`:
for each `y : V`, sends mass `w y` to a maximizer `x*(y) ∈ ReachLe_k^{in}(y)` of `z` and `-w y`
to `y` itself. -/
noncomputable def reachBoundarySubgrad
    (D : Digraph V) (k : ℕ) (w : V → ℝ) (z : V → ℝ) : V → ℝ :=
  let xstar : V → V := fun y =>
    (Finset.exists_max_image (reachLeIn D k y) z (reachLeIn_nonempty D k y)).choose
  fun v => (∑ y ∈ Finset.univ.filter (fun y : V => xstar y = v), w y) - w v

/-- **Base-Polyhedron Membership & Exact Support Attainment of `reachBoundarySubgrad`:**
For every `z : V → ℝ`, `reachBoundarySubgrad D k w z` lies in the base polyhedron
`B(ofRealWeightedReachBoundary D k w hw)`, achieves `g ⬝ᵥ z = reachBoundaryLovaszFormula D k w z`,
and dominates `y ⬝ᵥ z` for every `y ∈ B(F_k)`. -/
theorem reachBoundarySubgrad_mem_basePoly_and_attains
    (D : Digraph V) (k : ℕ) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) (z : V → ℝ) :
    let F := SubmodularFn.ofRealWeightedReachBoundary D k w hw
    let g := reachBoundarySubgrad D k w z
    InBasePoly F g ∧
      g ⬝ᵥ z = reachBoundaryLovaszFormula D k w z ∧
      (∀ y : V → ℝ, InBasePoly F y → y ⬝ᵥ z ≤ reachBoundaryLovaszFormula D k w z) := by
  let F := SubmodularFn.ofRealWeightedReachBoundary D k w hw
  let xstar : V → V := fun y =>
    (Finset.exists_max_image (reachLeIn D k y) z (reachLeIn_nonempty D k y)).choose
  have hxstar_mem : ∀ y : V, xstar y ∈ reachLeIn D k y := fun y =>
    (Finset.exists_max_image (reachLeIn D k y) z (reachLeIn_nonempty D k y)).choose_spec.1
  have hxstar_max : ∀ y : V, z (xstar y) = (reachLeIn D k y).sup' (reachLeIn_nonempty D k y) z :=
    fun y => by
      have hmax := (Finset.exists_max_image (reachLeIn D k y) z (reachLeIn_nonempty D k y)).choose_spec.2
      exact le_antisymm (Finset.le_sup' z (hxstar_mem y))
        (Finset.sup'_le (reachLeIn_nonempty D k y) z hmax)
  let g := reachBoundarySubgrad D k w z
  have hg_submod : InSubmodPoly F g := by
    intro S
    have hsum_g : ∑ v ∈ S, g v =
        (∑ y ∈ Finset.univ.filter (fun y : V => xstar y ∈ S), w y) - ∑ y ∈ S, w y := by
      simp only [g, reachBoundarySubgrad, Finset.sum_sub_distrib]
      congr 1
      have hbiu : (S.biUnion fun v => Finset.univ.filter fun y : V => xstar y = v) =
          Finset.univ.filter fun y : V => xstar y ∈ S := by
        ext y; simp
      rw [← hbiu, Finset.sum_biUnion]
      intro v₁ _ v₂ _ hne
      exact Finset.disjoint_filter.mpr fun y _ h1 h2 => hne (h1.symm.trans h2)
    rw [hsum_g]
    let A : Finset V := Finset.univ.filter fun y : V => xstar y ∈ S
    have hA_sub : A \ S ⊆ reachBall D k S \ S := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyA, hyNotS⟩
      have hxS : xstar y ∈ S := (Finset.mem_filter.mp hyA).2
      exact Finset.mem_sdiff.mpr ⟨mem_reachBall.mpr ⟨xstar y, hxS, mem_reachLeIn.mp (hxstar_mem y)⟩, hyNotS⟩
    have hsplitA : ∑ y ∈ A, w y = (∑ y ∈ A \ S, w y) + ∑ y ∈ A ∩ S, w y := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun y h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]
    have hsplitS : ∑ y ∈ A ∩ S, w y ≤ ∑ y ∈ S, w y :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun y _ _ => hw y
    have hle_bnd : ∑ y ∈ A \ S, w y ≤ ∑ y ∈ reachBall D k S \ S, w y :=
      Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun y _ _ => hw y
    change (∑ y ∈ A, w y) - ∑ y ∈ S, w y ≤ ∑ y ∈ reachBall D k S \ S, w y
    linarith
  have hg_sum : ∑ v : V, g v = F.val Finset.univ := by
    have huniv : F.val Finset.univ = 0 := by
      have h0 : reachBall D k (Finset.univ : Finset V) \ Finset.univ = ∅ := by ext y; simp
      simp [F, SubmodularFn.ofRealWeightedReachBoundary, h0]
    rw [huniv]
    simp only [g, reachBoundarySubgrad, Finset.sum_sub_distrib]
    have hbiu : (Finset.univ.biUnion fun v : V => Finset.univ.filter fun y : V => xstar y = v) =
        Finset.univ := by
      ext y; simp
    have htot : (∑ v : V, ∑ y ∈ Finset.univ.filter (fun y : V => xstar y = v), w y) = ∑ y : V, w y := by
      rw [← Finset.sum_biUnion, hbiu]
      intro v₁ _ v₂ _ hne
      exact Finset.disjoint_filter.mpr fun y _ h1 h2 => hne (h1.symm.trans h2)
    rw [htot, sub_self]
  have hg_dot : g ⬝ᵥ z = reachBoundaryLovaszFormula D k w z := by
    have hpart : (∑ v : V, (∑ y ∈ Finset.univ.filter (fun y : V => xstar y = v), w y) * z v) =
        ∑ y : V, w y * z (xstar y) := by
      have h1 : ∀ v : V, (∑ y ∈ Finset.univ.filter (fun y : V => xstar y = v), w y) * z v =
          ∑ y ∈ Finset.univ.filter (fun y : V => xstar y = v), w y * z (xstar y) := fun v => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl fun v _ => h1 v, ← Finset.sum_biUnion]
      · congr 1; ext y; simp
      · intro v₁ _ v₂ _ hne
        exact Finset.disjoint_filter.mpr fun y _ h1 h2 => hne (h1.symm.trans h2)
    have hsplit : g ⬝ᵥ z =
        (∑ v : V, (∑ y ∈ Finset.univ.filter (fun y : V => xstar y = v), w y) * z v) -
        ∑ v : V, w v * z v := by
      simp only [dotProduct, g, reachBoundarySubgrad, xstar, sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hpart]
    unfold reachBoundaryLovaszFormula
    simp only [mul_sub, Finset.sum_sub_distrib]
    refine congrArg (· - ∑ y : V, w y * z y) ?_
    exact Finset.sum_congr rfl fun y _ => by rw [hxstar_max y]
  refine ⟨⟨hg_submod, hg_sum⟩, hg_dot, fun y hy => ?_⟩
  rw [← lovaszExt_reachBoundary_eq_sum_max_sub D k hw z]
  exact (lovaszExt_eq_sup_basePoly F z).choose_spec.2.2 y hy

/-- **`k = 1` Specialization (Weighted Out-Boundary Lovász Extension):**
For `k = 1`, `ReachLe_1^{in}(y) = D.closedIn {y}` and
`lovaszExt (ofRealWeightedReachBoundary D 1 w hw) z = ∑ y, w y * (max_{x ∈ D.closedIn {y}} z x - z y)`. -/
theorem lovaszExt_outBoundary_eq_sum_max_sub
    (D : Digraph V) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) (z : V → ℝ) :
    lovaszExt (SubmodularFn.ofRealWeightedReachBoundary D 1 w hw) z =
      ∑ y : V, w y * ((D.closedIn {y}).sup' ⟨y, D.mem_closedIn.mpr (Or.inl (Finset.mem_singleton_self y))⟩ z - z y) := by
  rw [lovaszExt_reachBoundary_eq_sum_max_sub D 1 hw z]
  unfold reachBoundaryLovaszFormula
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 2
  have hEq : reachLeIn D 1 y = D.closedIn {y} := reachLeIn_one D y
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun x hx => Finset.le_sup' z (hEq ▸ hx)
  · refine Finset.sup'_le _ _ fun x hx => Finset.le_sup' z (hEq.symm ▸ hx)

end WeightedReachBoundaryLovasz

end DATG.Core.DiscreteConvexity
