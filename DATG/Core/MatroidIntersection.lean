/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.CutFlow
import DATG.Core.LucchesiYounger
import DATG.Core.GaloisResidual
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# DATG.Core.MatroidIntersection — Matroid Intersection, Union, Packing, & Polymatroid Optimization

Maximum-generality matroid and polymatroid combinatorial optimization engine for Directed
Arithmetic Tensor Geometry (DATG) — zero conjecture-specific specializations:

1. **Finite Matroids, Rank Submodularity, Circuits, & Standard Constructions (`Section 1`):**
   - `FinMatroid E` via independent-set axioms (`indep_empty`, `indep_subset`, `indep_aug`),
     rank function `rank`, basis characterization (`isBasis_iff_card_eq_rank`,
     `exists_basis_superset`), monotonicity, unit-increase, submodularity (`rank_submodular`),
     and Mac Lane–Steinitz closure/span theory.
   - Circuits (`IsCircuit`), circuit elimination (`circuit_elim`), fundamental circuits
     (`fundCircuit`), and the Unique-Exchange Lemma (`indep_insert_erase_iff_mem_fundCircuit`).
   - Matroids induced by submodular unit-increase rank functions (`ofRank`), plus canonical
     constructions: partition matroid (`partitionMatroid`), direct sum (`directSum`),
     dual matroid (`dual` with `dual_rank` and `dual_dual`), and graphic/forest matroid
     (`graphicMatroid` on `DATG.Core.CutFlow.MultiDigraph`).
2. **Edmonds's Matroid Intersection Theorem (1970) (`Section 2`):**
   - Weak duality, bipartite exchange digraph (`ExArc`), reachability-certificate duality
     (`card_eq_rank_add_rank_of_no_augPath`), triangular unique-matching swap lemma
     (`indep_swap_of_triangular`), and shortest-augmenting-path augmentation
     (`exists_augment_of_hasAltPath`).
   - `edmonds_matroid_intersection` and exact min-max equality
     `maxCommonIndep M₁ M₂ = minRankCover M₁ M₂`.
   - Classical corollaries: König bipartite matching (`konig_bipartite_matching_of_matroid_intersection`),
     spanning out-arborescence existence (`spanning_arborescence_iff_of_matroid_intersection`),
     and Rado's transversal theorem (`rado_transversal_iff_of_matroid_intersection`).
3. **Edmonds's Matroid Union, Covering, & Base-Packing Theorems (1965) (`Section 3`):**
   - Union independence (`UnionIndep`), exact union rank min-max formula derived directly from
     `edmonds_matroid_intersection` on `ι × E`, `matroidUnion : FinMatroid E`,
     `edmonds_matroid_union_rank`, `edmonds_matroid_covering_iff`,
     `edmonds_matroid_base_packing_iff`, and Tutte–Nash-Williams spanning-tree packing
     (`tutte_nash_williams_tree_packing_iff`).
4. **Polymatroids, Greedy Optimality, Polymatroid Intersection, & Cross-Engine Bridges (`Section 4`):**
   - `Polymatroid E`, `FinMatroid.toPolymatroid`, `Polymatroid.toMatroid` (Lovász–Edmonds
     matroid induction), `GaloisResidual` closed-out-neighborhood polymatroid
     (`closedOutPolymatroid`), and `LucchesiYounger` crossing-submodularity bridge
     (`Polymatroid.isCrossingSubmodular_int`).
   - Edmonds's Polymatroid Greedy Theorem (`edmonds_polymatroid_greedy`) via Abel summation.
   - Edmonds's Polymatroid Intersection Theorem (`edmonds_polymatroid_intersection` and
     simultaneous integer/real minimax `edmonds_polymatroid_intersection_real`).
-/

namespace DATG.Core.MatroidIntersection

open Finset
open scoped BigOperators Classical

/-! ## Section 1: Finite Matroids, Rank Submodularity, Circuits, & Standard Constructions -/

/-- A finite matroid on a finite ground type `E` specified by independent sets. -/
structure FinMatroid (E : Type*) [Fintype E] [DecidableEq E] where
  /-- Independence predicate on finite subsets of `E`. -/
  Indep : Finset E → Prop
  /-- The empty set is independent. -/
  indep_empty : Indep ∅
  /-- Hereditary property: subsets of independent sets are independent. -/
  indep_subset : ∀ {I J : Finset E}, I ⊆ J → Indep J → Indep I
  /-- Augmentation property: smaller independent sets can be augmented from larger ones. -/
  indep_aug : ∀ {I J : Finset E}, Indep I → Indep J → I.card < J.card →
    ∃ e ∈ J \ I, Indep (insert e I)

section BasicMatroid

variable {E : Type*} [Fintype E] [DecidableEq E]

@[ext]
theorem FinMatroid.ext {M₁ M₂ : FinMatroid E} (h : ∀ I : Finset E, M₁.Indep I ↔ M₂.Indep I) :
    M₁ = M₂ := by
  cases M₁
  cases M₂
  congr
  funext I
  exact propext (h I)

/-- Rank of a subset `S ⊆ E`: maximum cardinality of an independent subset of `S`. -/
noncomputable def FinMatroid.rank (M : FinMatroid E) (S : Finset E) : ℕ :=
  (S.powerset.filter M.Indep).sup Finset.card

/-- `B` is a basis of `S` in `M` if `B ⊆ S` is inclusion-maximal independent in `S`. -/
def FinMatroid.IsBasis (M : FinMatroid E) (B S : Finset E) : Prop :=
  B ⊆ S ∧ M.Indep B ∧ ∀ I : Finset E, B ⊆ I → I ⊆ S → M.Indep I → I = B

lemma FinMatroid.empty_mem_indepPowerset (M : FinMatroid E) (S : Finset E) :
    ∅ ∈ S.powerset.filter M.Indep := by
  simp [M.indep_empty]

lemma FinMatroid.card_le_rank (M : FinMatroid E) {I S : Finset E}
    (hIS : I ⊆ S) (hI : M.Indep I) : I.card ≤ M.rank S := by
  refine Finset.le_sup (f := Finset.card) ?_
  simp [hIS, hI]

lemma FinMatroid.rank_le_of_forall (M : FinMatroid E) {S : Finset E} {k : ℕ}
    (h : ∀ I : Finset E, I ⊆ S → M.Indep I → I.card ≤ k) : M.rank S ≤ k := by
  refine Finset.sup_le ?_
  intro I hI
  simp only [Finset.mem_filter, Finset.mem_powerset] at hI
  exact h I hI.1 hI.2

lemma FinMatroid.exists_indep_card_eq_rank (M : FinMatroid E) (S : Finset E) :
    ∃ B : Finset E, B ⊆ S ∧ M.Indep B ∧ B.card = M.rank S := by
  have hne : (S.powerset.filter M.Indep).Nonempty := ⟨∅, M.empty_mem_indepPowerset S⟩
  obtain ⟨B, hB, hcard⟩ := Finset.exists_mem_eq_sup (S.powerset.filter M.Indep) hne Finset.card
  simp only [Finset.mem_filter, Finset.mem_powerset] at hB
  exact ⟨B, hB.1, hB.2, hcard.symm⟩

lemma FinMatroid.isBasis_iff_card_eq_rank (M : FinMatroid E) {B S : Finset E}
    (hBS : B ⊆ S) (hB : M.Indep B) :
    M.IsBasis B S ↔ B.card = M.rank S := by
  constructor
  · intro hBas
    obtain ⟨J, hJS, hJ, hJcard⟩ := M.exists_indep_card_eq_rank S
    have hle : B.card ≤ M.rank S := M.card_le_rank hBS hB
    by_contra hne
    have hlt : B.card < J.card := by omega
    obtain ⟨e, he, heInd⟩ := M.indep_aug hB hJ hlt
    rw [Finset.mem_sdiff] at he
    have hsub : insert e B ⊆ S := Finset.insert_subset_iff.mpr ⟨hJS he.1, hBS⟩
    have heq := hBas.2.2 (insert e B) (Finset.subset_insert e B) hsub heInd
    exact he.2 (heq ▸ Finset.mem_insert_self e B)
  · intro hcard
    refine ⟨hBS, hB, fun I hBI hIS hI => ?_⟩
    have hIle : I.card ≤ B.card := hcard ▸ M.card_le_rank hIS hI
    exact (Finset.eq_of_subset_of_card_le hBI hIle).symm

lemma FinMatroid.exists_basis (M : FinMatroid E) (S : Finset E) :
    ∃ B : Finset E, M.IsBasis B S := by
  obtain ⟨B, hBS, hB, hcard⟩ := M.exists_indep_card_eq_rank S
  exact ⟨B, (M.isBasis_iff_card_eq_rank hBS hB).mpr hcard⟩

/-- Every independent subset `I ⊆ S` extends to a basis `B` of `S`. -/
lemma FinMatroid.exists_basis_superset (M : FinMatroid E) {I S : Finset E}
    (hIS : I ⊆ S) (hI : M.Indep I) :
    ∃ B : Finset E, I ⊆ B ∧ M.IsBasis B S := by
  let ℱ := S.powerset.filter (fun J => I ⊆ J ∧ M.Indep J)
  have hne : ℱ.Nonempty := ⟨I, by simp [ℱ, hIS, hI]⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image ℱ Finset.card hne
  simp only [ℱ, Finset.mem_filter, Finset.mem_powerset] at hB
  refine ⟨B, hB.2.1, hB.1, hB.2.2, fun J hBJ hJS hJ => ?_⟩
  have hJmem : J ∈ ℱ := by
    simp [ℱ, hJS, hB.2.1.trans hBJ, hJ]
  have hcard : J.card ≤ B.card := hmax J hJmem
  exact (Finset.eq_of_subset_of_card_le hBJ hcard).symm

@[simp]
lemma FinMatroid.rank_empty (M : FinMatroid E) : M.rank ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine M.rank_le_of_forall fun I hI _ => ?_
  rw [Finset.subset_empty.mp hI]
  simp

lemma FinMatroid.rank_le_card (M : FinMatroid E) (S : Finset E) : M.rank S ≤ S.card :=
  M.rank_le_of_forall fun _ hIS _ => Finset.card_le_card hIS

lemma FinMatroid.rank_mono (M : FinMatroid E) {S T : Finset E} (hST : S ⊆ T) :
    M.rank S ≤ M.rank T :=
  M.rank_le_of_forall fun _ hIS hI => M.card_le_rank (hIS.trans hST) hI

lemma FinMatroid.rank_eq_card_iff_indep (M : FinMatroid E) {I : Finset E} :
    M.rank I = I.card ↔ M.Indep I := by
  constructor
  · intro h
    obtain ⟨B, hBI, hB, hcard⟩ := M.exists_indep_card_eq_rank I
    have hBeq : B = I := Finset.eq_of_subset_of_card_le hBI (by omega)
    exact hBeq ▸ hB
  · intro hI
    exact le_antisymm (M.rank_le_card I) (M.card_le_rank Subset.rfl hI)

lemma FinMatroid.rank_insert_le (M : FinMatroid E) (S : Finset E) (e : E) :
    M.rank (insert e S) ≤ M.rank S + 1 := by
  obtain ⟨B, hBS, hB, hcard⟩ := M.exists_indep_card_eq_rank (insert e S)
  have herase_sub : B.erase e ⊆ S := by
    intro x hx
    have h1 := Finset.mem_erase.mp hx
    have h2 := Finset.mem_insert.mp (hBS h1.2)
    exact h2.resolve_left h1.1
  have herase_ind : M.Indep (B.erase e) := M.indep_subset (Finset.erase_subset e B) hB
  have hle : (B.erase e).card ≤ M.rank S := M.card_le_rank herase_sub herase_ind
  by_cases he : e ∈ B
  · have hBe : (B.erase e).card + 1 = B.card := Finset.card_erase_add_one he
    omega
  · have hBe : B.erase e = B := Finset.erase_eq_of_notMem he
    rw [hBe] at hle
    omega

/-- **Rank Submodularity:** `r(A ∩ B) + r(A ∪ B) ≤ r(A) + r(B)` for every finite matroid. -/
theorem FinMatroid.rank_submodular (M : FinMatroid E) (A B : Finset E) :
    M.rank (A ∩ B) + M.rank (A ∪ B) ≤ M.rank A + M.rank B := by
  obtain ⟨I, hIbas⟩ := M.exists_basis (A ∩ B)
  have hIcard : I.card = M.rank (A ∩ B) := (M.isBasis_iff_card_eq_rank hIbas.1 hIbas.2.1).mp hIbas
  have hIsub_union : I ⊆ A ∪ B := hIbas.1.trans (Finset.inter_subset_left.trans Finset.subset_union_left)
  obtain ⟨J, hIJ, hJbas⟩ := M.exists_basis_superset hIsub_union hIbas.2.1
  have hJcard : J.card = M.rank (A ∪ B) := (M.isBasis_iff_card_eq_rank hJbas.1 hJbas.2.1).mp hJbas
  have hJA_ind : M.Indep (J ∩ A) := M.indep_subset Finset.inter_subset_left hJbas.2.1
  have hJB_ind : M.Indep (J ∩ B) := M.indep_subset Finset.inter_subset_left hJbas.2.1
  have hJA_le : (J ∩ A).card ≤ M.rank A := M.card_le_rank Finset.inter_subset_right hJA_ind
  have hJB_le : (J ∩ B).card ≤ M.rank B := M.card_le_rank Finset.inter_subset_right hJB_ind
  have hunion : (J ∩ A) ∪ (J ∩ B) = J := by
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr hJbas.1
  have hinter : (J ∩ A) ∩ (J ∩ B) = I := by
    have hsub1 : (J ∩ A) ∩ (J ∩ B) ⊆ A ∩ B := by
      intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨hx.1.2, hx.2.2⟩
    have hsub2 : I ⊆ (J ∩ A) ∩ (J ∩ B) := by
      intro x hx
      have hxAB := Finset.mem_inter.mp (hIbas.1 hx)
      simp only [Finset.mem_inter]
      exact ⟨⟨hIJ hx, hxAB.1⟩, ⟨hIJ hx, hxAB.2⟩⟩
    have hind : M.Indep ((J ∩ A) ∩ (J ∩ B)) :=
      M.indep_subset (Finset.inter_subset_left.trans Finset.inter_subset_left) hJbas.2.1
    exact hIbas.2.2 _ hsub2 hsub1 hind
  have hcard_eq : ((J ∩ A) ∪ (J ∩ B)).card + ((J ∩ A) ∩ (J ∩ B)).card =
      (J ∩ A).card + (J ∩ B).card := Finset.card_union_add_card_inter (J ∩ A) (J ∩ B)
  rw [hunion, hinter] at hcard_eq
  omega

/-- Closure (span) of `S` in `M`: `{e ∈ E | r(S ∪ {e}) = r(S)}`. -/
noncomputable def FinMatroid.closure (M : FinMatroid E) (S : Finset E) : Finset E :=
  Finset.univ.filter fun e => M.rank (insert e S) = M.rank S

@[simp]
lemma FinMatroid.mem_closure (M : FinMatroid E) {S : Finset E} {e : E} :
    e ∈ M.closure S ↔ M.rank (insert e S) = M.rank S := by
  simp [FinMatroid.closure]

lemma FinMatroid.subset_closure (M : FinMatroid E) (S : Finset E) : S ⊆ M.closure S := by
  intro e he
  rw [M.mem_closure, Finset.insert_eq_of_mem he]

lemma FinMatroid.rank_union_eq_of_forall_insert (M : FinMatroid E) {S T : Finset E}
    (h : ∀ e ∈ T, M.rank (insert e S) = M.rank S) :
    M.rank (S ∪ T) = M.rank S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T _ ih =>
    have hT : M.rank (S ∪ T) = M.rank S := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have he : M.rank (insert e S) = M.rank S := h e (Finset.mem_insert_self e T)
    have hsubmod := M.rank_submodular (insert e S) (S ∪ T)
    have hunion : insert e S ∪ (S ∪ T) = S ∪ insert e T := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    have hinter : S ⊆ insert e S ∩ (S ∪ T) :=
      Finset.subset_inter (Finset.subset_insert e S) Finset.subset_union_left
    have hr_inter : M.rank S ≤ M.rank (insert e S ∩ (S ∪ T)) := M.rank_mono hinter
    have hr_mono : M.rank S ≤ M.rank (S ∪ insert e T) := M.rank_mono Finset.subset_union_left
    rw [hunion] at hsubmod
    omega

@[simp]
lemma FinMatroid.rank_closure (M : FinMatroid E) (S : Finset E) :
    M.rank (M.closure S) = M.rank S := by
  have hEq : S ∪ M.closure S = M.closure S := Finset.union_eq_right.mpr (M.subset_closure S)
  rw [← hEq]
  exact M.rank_union_eq_of_forall_insert fun e he => (M.mem_closure).mp he

lemma FinMatroid.closure_mono (M : FinMatroid E) {S T : Finset E} (hST : S ⊆ T) :
    M.closure S ⊆ M.closure T := by
  intro e he
  rw [M.mem_closure] at he ⊢
  have hsubmod := M.rank_submodular (insert e S) T
  have hunion : insert e S ∪ T = insert e T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((rfl | hxS) | hxT)
      · exact Or.inl rfl
      · exact Or.inr (hST hxS)
      · exact Or.inr hxT
    · rintro (rfl | hxT)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hxT
  have hinter : S ⊆ insert e S ∩ T := Finset.subset_inter (Finset.subset_insert e S) hST
  have hr_inter : M.rank S ≤ M.rank (insert e S ∩ T) := M.rank_mono hinter
  have hr_mono : M.rank T ≤ M.rank (insert e T) := M.rank_mono (Finset.subset_insert e T)
  rw [hunion] at hsubmod
  omega

@[simp]
lemma FinMatroid.closure_idem (M : FinMatroid E) (S : Finset E) :
    M.closure (M.closure S) = M.closure S := by
  apply Finset.Subset.antisymm
  · intro e he
    rw [M.mem_closure, M.rank_closure] at he
    rw [M.mem_closure]
    have h1 : M.rank S ≤ M.rank (insert e S) := M.rank_mono (Finset.subset_insert e S)
    have h2 : M.rank (insert e S) ≤ M.rank (insert e (M.closure S)) :=
      M.rank_mono (Finset.insert_subset_insert e (M.subset_closure S))
    omega
  · exact M.subset_closure (M.closure S)

lemma FinMatroid.mem_closure_iff_of_indep (M : FinMatroid E) {I : Finset E} (hI : M.Indep I)
    {e : E} (he : e ∉ I) :
    e ∈ M.closure I ↔ ¬ M.Indep (insert e I) := by
  rw [M.mem_closure, ← M.rank_eq_card_iff_indep, Finset.card_insert_of_notMem he]
  have hrI : M.rank I = I.card := M.rank_eq_card_iff_indep.mpr hI
  have h1 : M.rank I ≤ M.rank (insert e I) := M.rank_mono (Finset.subset_insert e I)
  have h2 : M.rank (insert e I) ≤ M.rank I + 1 := M.rank_insert_le I e
  omega

lemma FinMatroid.closure_eq_of_indep_subset_closure (M : FinMatroid E) {I J : Finset E}
    (hJ : M.Indep J) (hsub : J ⊆ M.closure I) (hcard : J.card = M.rank I) :
    M.closure J = M.closure I := by
  apply Finset.Subset.antisymm
  · exact (M.closure_mono hsub).trans (by rw [M.closure_idem])
  · intro e he
    rw [M.mem_closure]
    have hrJ : M.rank J = J.card := M.rank_eq_card_iff_indep.mpr hJ
    have h1 : M.rank J ≤ M.rank (insert e J) := M.rank_mono (Finset.subset_insert e J)
    have h2 : M.rank (insert e J) ≤ M.rank (M.closure I) :=
      M.rank_mono (Finset.insert_subset_iff.mpr ⟨he, hsub⟩)
    rw [M.rank_closure] at h2
    omega

/-- Mac Lane–Steinitz exchange property for matroid closure. -/
theorem FinMatroid.closure_exchange (M : FinMatroid E) {S : Finset E} {x y : E}
    (hy_in : y ∈ M.closure (insert x S)) (hy_not : y ∉ M.closure S) :
    x ∈ M.closure (insert y S) := by
  rw [M.mem_closure] at hy_in hy_not ⊢
  have h1 : M.rank S ≤ M.rank (insert y S) := M.rank_mono (Finset.subset_insert y S)
  have h2 : M.rank (insert y S) ≤ M.rank S + 1 := M.rank_insert_le S y
  have hy_eq : M.rank (insert y S) = M.rank S + 1 := by omega
  have h3 : M.rank (insert x S) ≤ M.rank S + 1 := M.rank_insert_le S x
  have h4 : M.rank (insert y S) ≤ M.rank (insert x (insert y S)) :=
    M.rank_mono (Finset.subset_insert x (insert y S))
  rw [Finset.insert_comm x y S] at h4 ⊢
  omega

/-! ### Circuits, Circuit Elimination, Fundamental Circuit, & Unique-Exchange Lemma -/

/-- A circuit of `M` is an inclusion-minimal dependent subset of `E`. -/
def FinMatroid.IsCircuit (M : FinMatroid E) (C : Finset E) : Prop :=
  ¬ M.Indep C ∧ ∀ e ∈ C, M.Indep (C.erase e)

lemma FinMatroid.isCircuit_nonempty (M : FinMatroid E) {C : Finset E} (hC : M.IsCircuit C) :
    C.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  exact hC.1 (h ▸ M.indep_empty)

lemma FinMatroid.isCircuit_eq_of_subset (M : FinMatroid E) {C₁ C₂ : Finset E}
    (h₁ : M.IsCircuit C₁) (h₂ : M.IsCircuit C₂) (hsub : C₁ ⊆ C₂) : C₁ = C₂ := by
  by_contra hne
  have hssub : C₁ ⊂ C₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  obtain ⟨e, he₂, he₁⟩ := Finset.exists_of_ssubset hssub
  have hC₁_sub : C₁ ⊆ C₂.erase e := Finset.subset_erase.mpr ⟨hsub, he₁⟩
  exact h₁.1 (M.indep_subset hC₁_sub (h₂.2 e he₂))

lemma FinMatroid.isCircuit_rank (M : FinMatroid E) {C : Finset E} (hC : M.IsCircuit C) :
    M.rank C + 1 = C.card := by
  obtain ⟨e, he⟩ := M.isCircuit_nonempty hC
  have h1 : (C.erase e).card ≤ M.rank C := M.card_le_rank (Finset.erase_subset e C) (hC.2 e he)
  have h2 : M.rank C ≤ C.card := M.rank_le_card C
  have h3 : M.rank C ≠ C.card := fun heq => hC.1 (M.rank_eq_card_iff_indep.mp heq)
  have h4 : (C.erase e).card + 1 = C.card := Finset.card_erase_add_one he
  omega

/-- Every dependent finite set contains a circuit. -/
lemma FinMatroid.exists_circuit_subset (M : FinMatroid E) {D : Finset E} (hD : ¬ M.Indep D) :
    ∃ C : Finset E, C ⊆ D ∧ M.IsCircuit C := by
  let ℱ := D.powerset.filter (fun X => ¬ M.Indep X)
  have hne : ℱ.Nonempty := ⟨D, by simp [ℱ, hD]⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image ℱ Finset.card hne
  simp only [ℱ, Finset.mem_filter, Finset.mem_powerset] at hC
  refine ⟨C, hC.1, hC.2, fun e he => ?_⟩
  by_contra hdep
  have hmem : C.erase e ∈ ℱ := by
    simp [ℱ, (Finset.erase_subset e C).trans hC.1, hdep]
  have hle := hmin (C.erase e) hmem
  have hlt : (C.erase e).card < C.card := Finset.card_erase_lt_of_mem he
  omega

/-- **Circuit Elimination Axiom:** Distinct overlapping circuits yield a circuit avoiding any
common element. -/
theorem FinMatroid.circuit_elim (M : FinMatroid E) {C₁ C₂ : Finset E} {e : E}
    (h₁ : M.IsCircuit C₁) (h₂ : M.IsCircuit C₂) (hne : C₁ ≠ C₂) (he₁ : e ∈ C₁) (_he₂ : e ∈ C₂) :
    ∃ C₃ : Finset E, C₃ ⊆ (C₁ ∪ C₂).erase e ∧ M.IsCircuit C₃ := by
  apply M.exists_circuit_subset
  intro hind
  have hinter_ssub : C₁ ∩ C₂ ⊂ C₁ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq => hne ?_⟩
    exact M.isCircuit_eq_of_subset h₁ h₂ (Finset.inter_eq_left.mp heq)
  obtain ⟨x, hx₁, hx_not⟩ := Finset.exists_of_ssubset hinter_ssub
  have hinter_ind : M.Indep (C₁ ∩ C₂) :=
    M.indep_subset (Finset.subset_erase.mpr ⟨Finset.inter_subset_left, hx_not⟩) (h₁.2 x hx₁)
  have hr_inter : M.rank (C₁ ∩ C₂) = (C₁ ∩ C₂).card := M.rank_eq_card_iff_indep.mpr hinter_ind
  have hr1 : M.rank C₁ + 1 = C₁.card := M.isCircuit_rank h₁
  have hr2 : M.rank C₂ + 1 = C₂.card := M.isCircuit_rank h₂
  have hsubmod := M.rank_submodular C₁ C₂
  have hcard_ui := Finset.card_union_add_card_inter C₁ C₂
  have he_mem : e ∈ C₁ ∪ C₂ := Finset.mem_union_left C₂ he₁
  have herase_card : ((C₁ ∪ C₂).erase e).card + 1 = (C₁ ∪ C₂).card :=
    Finset.card_erase_add_one he_mem
  have hr_union : ((C₁ ∪ C₂).erase e).card ≤ M.rank (C₁ ∪ C₂) :=
    M.card_le_rank (Finset.erase_subset e (C₁ ∪ C₂)) hind
  omega

/-- Uniqueness of the circuit inside `insert e I` when `M.Indep I`. -/
lemma FinMatroid.circuit_unique_of_subset_insert_indep (M : FinMatroid E) {I C₁ C₂ : Finset E}
    {e : E} (hI : M.Indep I) (h₁ : M.IsCircuit C₁) (h₂ : M.IsCircuit C₂)
    (hsub₁ : C₁ ⊆ insert e I) (hsub₂ : C₂ ⊆ insert e I) : C₁ = C₂ := by
  by_contra hne
  have he₁ : e ∈ C₁ := by
    by_contra h
    exact h₁.1 (M.indep_subset (fun x hx => (Finset.mem_insert.mp (hsub₁ hx)).resolve_left
      (fun hxe => h (hxe ▸ hx))) hI)
  have he₂ : e ∈ C₂ := by
    by_contra h
    exact h₂.1 (M.indep_subset (fun x hx => (Finset.mem_insert.mp (hsub₂ hx)).resolve_left
      (fun hxe => h (hxe ▸ hx))) hI)
  obtain ⟨C₃, hsub₃, h₃⟩ := M.circuit_elim h₁ h₂ hne he₁ he₂
  have hC₃_I : C₃ ⊆ I := by
    intro x hx
    have hx' := Finset.mem_erase.mp (hsub₃ hx)
    rcases Finset.mem_union.mp hx'.2 with h | h
    · exact (Finset.mem_insert.mp (hsub₁ h)).resolve_left hx'.1
    · exact (Finset.mem_insert.mp (hsub₂ h)).resolve_left hx'.1
  exact h₃.1 (M.indep_subset hC₃_I hI)

/-- Explicit fundamental circuit `C(I, e) = {f ∈ insert e I | f = e ∨ M.Indep (insert e (I.erase f))}`. -/
noncomputable def FinMatroid.fundCircuit (M : FinMatroid E) (I : Finset E) (e : E) : Finset E :=
  (insert e I).filter fun f => f = e ∨ M.Indep (insert e (I.erase f))

/-- **Fundamental Circuit & Unique-Exchange Lemma:**
If `M.Indep I`, `e ∉ I`, and `¬ M.Indep (insert e I)`, then `M.fundCircuit I e` is the unique
circuit contained in `insert e I`, contains `e`, and satisfies
`M.Indep (insert e (I.erase f)) ↔ f ∈ M.fundCircuit I e` for every `f ∈ I`. -/
theorem FinMatroid.fundCircuit_spec (M : FinMatroid E) {I : Finset E} {e : E}
    (hI : M.Indep I) (he : e ∉ I) (hdep : ¬ M.Indep (insert e I)) :
    M.IsCircuit (M.fundCircuit I e) ∧
    M.fundCircuit I e ⊆ insert e I ∧
    e ∈ M.fundCircuit I e ∧
    (∀ C : Finset E, C ⊆ insert e I → M.IsCircuit C → C = M.fundCircuit I e) := by
  obtain ⟨C, hCsub, hC⟩ := M.exists_circuit_subset hdep
  have heC : e ∈ C := by
    by_contra h
    have hCI : C ⊆ I := fun x hx =>
      (Finset.mem_insert.mp (hCsub hx)).resolve_left (fun hxe => h (hxe ▸ hx))
    exact hC.1 (M.indep_subset hCI hI)
  have hEq : M.fundCircuit I e = C := by
    ext f
    simp only [FinMatroid.fundCircuit, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hfe1 | hfI, hfe2 | hswap⟩
      · exact hfe1 ▸ heC
      · exact hfe1 ▸ heC
      · exact (he (hfe2 ▸ hfI)).elim
      · by_contra hfC
        have hC_sub_swap : C ⊆ insert e (I.erase f) := by
          intro x hx
          rcases Finset.mem_insert.mp (hCsub hx) with rfl | hxI
          · exact Finset.mem_insert_self x _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hxf => hfC (hxf ▸ hx), hxI⟩)
        exact hC.1 (M.indep_subset hC_sub_swap hswap)
    · intro hfC
      refine ⟨Finset.mem_insert.mp (hCsub hfC), ?_⟩
      by_cases hfe : f = e
      · exact Or.inl hfe
      · refine Or.inr ?_
        by_contra hswap_dep
        obtain ⟨C', hC'sub, hC'⟩ := M.exists_circuit_subset hswap_dep
        have hC'_in : C' ⊆ insert e I :=
          hC'sub.trans (Finset.insert_subset_insert e (Finset.erase_subset f I))
        have hC'_eq := M.circuit_unique_of_subset_insert_indep hI hC' hC hC'_in hCsub
        have hfC' : f ∈ C' := hC'_eq.symm ▸ hfC
        rcases Finset.mem_insert.mp (hC'sub hfC') with hfe' | hf_er
        · exact hfe hfe'
        · exact (Finset.mem_erase.mp hf_er).1 rfl
  refine ⟨hEq ▸ hC, hEq ▸ hCsub, hEq ▸ heC, fun C' hC'sub hC' => ?_⟩
  rw [hEq]
  exact M.circuit_unique_of_subset_insert_indep hI hC' hC hC'sub hCsub

theorem FinMatroid.indep_insert_erase_iff_mem_fundCircuit (M : FinMatroid E)
    {I : Finset E} {e f : E} (hfI : f ∈ I) (he : e ∉ I) :
    M.Indep (insert e (I.erase f)) ↔ f ∈ M.fundCircuit I e := by
  have hne : f ≠ e := fun h => he (h ▸ hfI)
  simp [FinMatroid.fundCircuit, hfI, hne]

/-! ### Matroids from Rank Functions & Standard Constructions -/

/-- Construct a `FinMatroid E` from any normalized, monotone, unit-increase, submodular rank
function `r : Finset E → ℕ`, with exact rank equality `(ofRank r ...).rank = r`. -/
def FinMatroid.ofRank (r : Finset E → ℕ)
    (hr_empty : r ∅ = 0)
    (hr_mono : ∀ A B : Finset E, A ⊆ B → r A ≤ r B)
    (hr_unit : ∀ (S : Finset E) (e : E), r (insert e S) ≤ r S + 1)
    (hr_submod : ∀ A B : Finset E, r (A ∩ B) + r (A ∪ B) ≤ r A + r B) :
    FinMatroid E where
  Indep I := r I = I.card
  indep_empty := by simp [hr_empty]
  indep_subset := by
    have hr_le_card : ∀ S : Finset E, r S ≤ S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [hr_empty]
      | @insert e S he ih =>
        have h1 := hr_unit S e
        rw [Finset.card_insert_of_notMem he]
        omega
    have hr_union_le : ∀ S T : Finset E, r (S ∪ T) ≤ r S + T.card := by
      intro S T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert e T he ih =>
        have h1 : S ∪ insert e T = insert e (S ∪ T) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        rw [h1, Finset.card_insert_of_notMem he]
        have h2 := hr_unit (S ∪ T) e
        omega
    intro I J hIJ hJ
    have h1 := hr_union_le I (J \ I)
    rw [Finset.union_sdiff_of_subset hIJ] at h1
    have h2 : (J \ I).card + I.card = J.card := Finset.card_sdiff_add_card_eq_card hIJ
    have h3 := hr_le_card I
    omega
  indep_aug := by
    have hr_closure_union : ∀ S T : Finset E,
        (∀ e ∈ T, r (insert e S) = r S) → r (S ∪ T) = r S := by
      intro S T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert e T _ ih =>
        intro h
        have hT := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
        have he := h e (Finset.mem_insert_self e T)
        have hsub := hr_submod (insert e S) (S ∪ T)
        have hunion : insert e S ∪ (S ∪ T) = S ∪ insert e T := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        have hinter : r S ≤ r (insert e S ∩ (S ∪ T)) :=
          hr_mono _ _ (Finset.subset_inter (Finset.subset_insert e S) Finset.subset_union_left)
        have hmo : r S ≤ r (S ∪ insert e T) := hr_mono _ _ Finset.subset_union_left
        rw [hunion] at hsub
        omega
    intro I J hI hJ hlt
    by_contra hall
    push Not at hall
    have hstay : ∀ e ∈ J \ I, r (insert e I) = r I := by
      intro e he
      have hne := hall e he
      have heI : e ∉ I := (Finset.mem_sdiff.mp he).2
      rw [Finset.card_insert_of_notMem heI] at hne
      have h1 : r I ≤ r (insert e I) := hr_mono _ _ (Finset.subset_insert e I)
      have h2 : r (insert e I) ≤ r I + 1 := hr_unit I e
      omega
    have hEq := hr_closure_union I (J \ I) hstay
    have hJsub : J ⊆ I ∪ (J \ I) := by
      intro x hx
      by_cases hxI : x ∈ I
      · exact Finset.mem_union_left _ hxI
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxI⟩)
    have hJle : r J ≤ r (I ∪ (J \ I)) := hr_mono _ _ hJsub
    omega

theorem FinMatroid.ofRank_rank (r : Finset E → ℕ)
    {hr_empty : r ∅ = 0}
    {hr_mono : ∀ A B : Finset E, A ⊆ B → r A ≤ r B}
    {hr_unit : ∀ (S : Finset E) (e : E), r (insert e S) ≤ r S + 1}
    {hr_submod : ∀ A B : Finset E, r (A ∩ B) + r (A ∪ B) ≤ r A + r B}
    (S : Finset E) :
    (FinMatroid.ofRank r hr_empty hr_mono hr_unit hr_submod).rank S = r S := by
  let M := FinMatroid.ofRank r hr_empty hr_mono hr_unit hr_submod
  apply le_antisymm
  · refine M.rank_le_of_forall fun I hIS hI => ?_
    change r I = I.card at hI
    rw [← hI]
    exact hr_mono _ _ hIS
  · obtain ⟨B, hB⟩ := M.exists_basis S
    have hrB : r B = B.card := hB.2.1
    have hstay : ∀ e ∈ S \ B, r (insert e B) = r B := by
      intro e he
      have heS : e ∈ S := (Finset.mem_sdiff.mp he).1
      have heB : e ∉ B := (Finset.mem_sdiff.mp he).2
      have hdep : ¬ M.Indep (insert e B) := by
        intro hind
        have heq := hB.2.2 (insert e B) (Finset.subset_insert e B)
          (Finset.insert_subset_iff.mpr ⟨heS, hB.1⟩) hind
        exact heB (heq ▸ Finset.mem_insert_self e B)
      change r (insert e B) ≠ (insert e B).card at hdep
      rw [Finset.card_insert_of_notMem heB] at hdep
      have h1 : r B ≤ r (insert e B) := hr_mono _ _ (Finset.subset_insert e B)
      have h2 : r (insert e B) ≤ r B + 1 := hr_unit B e
      omega
    have hcl : ∀ T : Finset E, (∀ e ∈ T, r (insert e B) = r B) → r (B ∪ T) = r B := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert e T _ ih =>
        intro h
        have hT := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
        have he := h e (Finset.mem_insert_self e T)
        have hsub := hr_submod (insert e B) (B ∪ T)
        have hunion : insert e B ∪ (B ∪ T) = B ∪ insert e T := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        have hinter : r B ≤ r (insert e B ∩ (B ∪ T)) :=
          hr_mono _ _ (Finset.subset_inter (Finset.subset_insert e B) Finset.subset_union_left)
        have hmo : r B ≤ r (B ∪ insert e T) := hr_mono _ _ Finset.subset_union_left
        rw [hunion] at hsub
        omega
    have hEq := hcl (S \ B) hstay
    rw [Finset.union_sdiff_of_subset hB.1] at hEq
    rw [hEq, hrB]
    exact M.card_le_rank hB.1 hB.2.1

private lemma FinMatroid.rank_univ_le_rank_sdiff_add_card (M : FinMatroid E) (S : Finset E) :
    M.rank Finset.univ ≤ M.rank (Finset.univ \ S) + S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    have hEq : Finset.univ \ S = insert e (Finset.univ \ insert e S) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hxe : x = e
      · subst hxe; simp [he]
      · simp [hxe]
    have hstep := M.rank_insert_le (Finset.univ \ insert e S) e
    rw [← hEq] at hstep
    rw [Finset.card_insert_of_notMem he]
    omega

/-- **Dual Matroid** `M*`, defined via the dual rank formula `r*(S) = |S| + r(E \ S) - r(E)`. -/
noncomputable def FinMatroid.dual (M : FinMatroid E) : FinMatroid E :=
  FinMatroid.ofRank
    (fun S => S.card + M.rank (Finset.univ \ S) - M.rank Finset.univ)
    (by simp)
    (by
      intro A B hAB
      have hA := M.rank_univ_le_rank_sdiff_add_card A
      have hB := M.rank_univ_le_rank_sdiff_add_card B
      have hdiff : ∀ T : Finset E, M.rank (Finset.univ \ A) ≤
          M.rank (Finset.univ \ (A ∪ T)) + (T \ A).card := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert e T he ih =>
          by_cases heA : e ∈ A
          · have h1 : A ∪ insert e T = A ∪ T := by
              ext x; simp only [Finset.mem_union, Finset.mem_insert]; constructor
              · rintro (h | rfl | h); exact Or.inl h; exact Or.inl heA; exact Or.inr h
              · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
            have h2 : insert e T \ A = T \ A := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
              · rintro ⟨rfl | hx, hxA⟩; exact (hxA heA).elim; exact ⟨hx, hxA⟩
              · rintro ⟨hx, hxA⟩; exact ⟨Or.inr hx, hxA⟩
            rw [h1, h2]; exact ih
          · have h1 : Finset.univ \ (A ∪ T) = insert e (Finset.univ \ (A ∪ insert e T)) := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_insert, not_or]
              by_cases hxe : x = e
              · subst hxe; simp [heA, he]
              · simp [hxe]
            have h2 : insert e T \ A = insert e (T \ A) := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
              · rintro ⟨rfl | hx, hxA⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hxA⟩
              · rintro (rfl | ⟨hx, hxA⟩); exact ⟨Or.inl rfl, heA⟩; exact ⟨Or.inr hx, hxA⟩
            have hstep := M.rank_insert_le (Finset.univ \ (A ∪ insert e T)) e
            rw [← h1] at hstep
            have henot : e ∉ T \ A := fun h => he (Finset.mem_sdiff.mp h).1
            rw [h2, Finset.card_insert_of_notMem henot]
            omega
      have hd := hdiff B
      rw [Finset.union_eq_right.mpr hAB] at hd
      have hcard : (B \ A).card + A.card = B.card := Finset.card_sdiff_add_card_eq_card hAB
      omega)
    (by
      intro S e
      have h1 := M.rank_univ_le_rank_sdiff_add_card S
      have h2 := M.rank_univ_le_rank_sdiff_add_card (insert e S)
      have hmono : M.rank (Finset.univ \ insert e S) ≤ M.rank (Finset.univ \ S) :=
        M.rank_mono (Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert e S))
      have hcard : (insert e S).card ≤ S.card + 1 := Finset.card_insert_le e S
      omega)
    (by
      intro A B
      have h1 := M.rank_univ_le_rank_sdiff_add_card (A ∩ B)
      have h2 := M.rank_univ_le_rank_sdiff_add_card (A ∪ B)
      have h3 := M.rank_univ_le_rank_sdiff_add_card A
      have h4 := M.rank_univ_le_rank_sdiff_add_card B
      have hcard := Finset.card_union_add_card_inter A B
      have hcomp1 : Finset.univ \ (A ∩ B) = (Finset.univ \ A) ∪ (Finset.univ \ B) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_union]; tauto
      have hcomp2 : Finset.univ \ (A ∪ B) = (Finset.univ \ A) ∩ (Finset.univ \ B) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_inter]; tauto
      have hsub := M.rank_submodular (Finset.univ \ A) (Finset.univ \ B)
      rw [hcomp1] at h1 ⊢
      rw [hcomp2] at h2 ⊢
      omega)

theorem FinMatroid.dual_rank (M : FinMatroid E) (S : Finset E) :
    M.dual.rank S = S.card + M.rank (Finset.univ \ S) - M.rank Finset.univ := by
  unfold FinMatroid.dual
  apply FinMatroid.ofRank_rank

theorem FinMatroid.dual_indep_iff (M : FinMatroid E) {I : Finset E} :
    M.dual.Indep I ↔ ∃ B : Finset E, M.IsBasis B Finset.univ ∧ Disjoint I B := by
  rw [← M.dual.rank_eq_card_iff_indep, M.dual_rank]
  have hle : M.rank (Finset.univ \ I) ≤ M.rank Finset.univ := M.rank_mono (Finset.subset_univ _)
  have hge : M.rank Finset.univ ≤ M.rank (Finset.univ \ I) + I.card := by
    have := M.rank_submodular (Finset.univ \ I) I
    have hu : (Finset.univ \ I) ∪ I = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have hrI : M.rank I ≤ I.card := M.rank_le_card I
    rw [hu] at this
    omega
  constructor
  · intro h
    have hr : M.rank (Finset.univ \ I) = M.rank Finset.univ := by omega
    obtain ⟨B, hBsub, hBind, hBcard⟩ := M.exists_indep_card_eq_rank (Finset.univ \ I)
    refine ⟨B, (M.isBasis_iff_card_eq_rank (Finset.subset_univ B) hBind).mpr (hBcard.trans hr), ?_⟩
    exact Finset.disjoint_left.mpr fun x hxI hxB => (Finset.mem_sdiff.mp (hBsub hxB)).2 hxI
  · rintro ⟨B, hBbas, hdisj⟩
    have hBsub : B ⊆ Finset.univ \ I := by
      intro x hxB
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxI => Finset.disjoint_left.mp hdisj hxI hxB⟩
    have hBcard : B.card = M.rank Finset.univ :=
      (M.isBasis_iff_card_eq_rank (Finset.subset_univ B) hBbas.2.1).mp hBbas
    have hge' : M.rank Finset.univ ≤ M.rank (Finset.univ \ I) :=
      hBcard ▸ M.card_le_rank hBsub hBbas.2.1
    omega

theorem FinMatroid.dual_dual (M : FinMatroid E) : M.dual.dual = M := by
  ext I
  rw [← M.dual.dual.rank_eq_card_iff_indep, ← M.rank_eq_card_iff_indep, M.dual.dual_rank,
    M.dual_rank, M.dual_rank]
  have h1 : Finset.univ \ (Finset.univ \ I) = I := by ext x; simp
  have h2 : Finset.univ \ (Finset.univ : Finset E) = ∅ := Finset.sdiff_self _
  have h3 : (Finset.univ \ I).card + I.card = (Finset.univ : Finset E).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
  have h4 : M.rank I ≤ I.card := M.rank_le_card I
  have h5 : M.rank Finset.univ ≤ (Finset.univ : Finset E).card := M.rank_le_card _
  have h6 : M.rank Finset.univ ≤ M.rank I + (Finset.univ \ I).card := by
    have := M.rank_submodular I (Finset.univ \ I)
    have hu : I ∪ (Finset.univ \ I) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hr := M.rank_le_card (Finset.univ \ I)
    rw [hu] at this
    omega
  rw [h1, h2, M.rank_empty]
  omega

/-- **Partition Matroid:** elements are grouped by `f : E → ι` with per-class capacities
`cap : ι → ℕ`. -/
def partitionMatroid {ι : Type*} [DecidableEq ι] (f : E → ι) (cap : ι → ℕ) : FinMatroid E where
  Indep I := ∀ c : ι, (I.filter fun e => f e = c).card ≤ cap c
  indep_empty c := by simp
  indep_subset hIJ hJ c :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hIJ)).trans (hJ c)
  indep_aug := by
    intro I J hI hJ hlt
    let C := (I ∪ J).image f
    have hsumI : I.card = ∑ c ∈ C, (I.filter fun e => f e = c).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, C, Finset.mem_image,
          Finset.mem_union]
        exact ⟨fun he => ⟨f e, ⟨e, Or.inl he, rfl⟩, he, rfl⟩, fun ⟨_, _, he, _⟩ => he⟩
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hsumJ : J.card = ∑ c ∈ C, (J.filter fun e => f e = c).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, C, Finset.mem_image,
          Finset.mem_union]
        exact ⟨fun he => ⟨f e, ⟨e, Or.inr he, rfl⟩, he, rfl⟩, fun ⟨_, _, he, _⟩ => he⟩
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hex : ∃ c ∈ C, (I.filter fun e => f e = c).card < (J.filter fun e => f e = c).card := by
      by_contra h
      push Not at h
      have := Finset.sum_le_sum h
      omega
    obtain ⟨c, _, hc⟩ := hex
    have hsdiff_ne : ((J.filter fun e => f e = c) \ (I.filter fun e => f e = c)).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      have := Finset.card_le_card hsub
      omega
    obtain ⟨e, he⟩ := hsdiff_ne
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at he
    have heI : e ∉ I := fun h => he.2 ⟨h, he.1.2⟩
    refine ⟨e, Finset.mem_sdiff.mpr ⟨he.1.1, heI⟩, fun d => ?_⟩
    by_cases hdc : d = c
    · subst hdc
      have hfilt : (insert e I).filter (fun x => f x = d) =
          insert e (I.filter fun x => f x = d) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hx, hfx⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hfx⟩
        · rintro (rfl | ⟨hx, hfx⟩); exact ⟨Or.inl rfl, he.1.2⟩; exact ⟨Or.inr hx, hfx⟩
      rw [hfilt, Finset.card_insert_of_notMem (fun h => heI (Finset.mem_filter.mp h).1)]
      have hJc := hJ d
      omega
    · have hfilt : (insert e I).filter (fun x => f x = d) = I.filter (fun x => f x = d) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hx, hfx⟩; exact (hdc (hfx.symm.trans he.1.2)).elim; exact ⟨hx, hfx⟩
        · rintro ⟨hx, hfx⟩; exact ⟨Or.inr hx, hfx⟩
      rw [hfilt]
      exact hI d

theorem partitionMatroid_rank {ι : Type*} [DecidableEq ι] (f : E → ι) (cap : ι → ℕ)
    (S : Finset E) :
    (partitionMatroid f cap).rank S =
      ∑ c ∈ S.image f, min (cap c) (S.filter fun e => f e = c).card := by
  apply le_antisymm
  · refine (partitionMatroid f cap).rank_le_of_forall fun I hIS hI => ?_
    have hsumI : I.card = ∑ c ∈ S.image f, (I.filter fun e => f e = c).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        exact ⟨fun he => ⟨f e, ⟨e, hIS he, rfl⟩, he, rfl⟩, fun ⟨_, _, he, _⟩ => he⟩
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    rw [hsumI]
    refine Finset.sum_le_sum fun c _ => ?_
    exact le_min (hI c) (Finset.card_le_card (Finset.filter_subset_filter _ hIS))
  · have hex : ∀ c : ι, ∃ T : Finset E, T ⊆ S.filter (fun e => f e = c) ∧
        T.card = min (cap c) (S.filter fun e => f e = c).card := fun c =>
      Finset.exists_subset_card_eq (Nat.min_le_right _ _)
    choose T hTsub hTcard using hex
    let I := (S.image f).biUnion T
    have hdisj : Set.PairwiseDisjoint (S.image f : Set ι) T := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun e he₁ he₂ =>
        hne ((Finset.mem_filter.mp (hTsub c₁ he₁)).2.symm.trans
          (Finset.mem_filter.mp (hTsub c₂ he₂)).2)
    have hIS : I ⊆ S := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨c, _, heT⟩
      exact (Finset.mem_filter.mp (hTsub c heT)).1
    have hInd : (partitionMatroid f cap).Indep I := by
      intro c
      by_cases hc : c ∈ S.image f
      · have hfilt : I.filter (fun e => f e = c) = T c := by
          ext e
          simp only [I, Finset.mem_filter, Finset.mem_biUnion]
          constructor
          · rintro ⟨⟨d, _, heT⟩, hfe⟩
            have hd : d = c := (Finset.mem_filter.mp (hTsub d heT)).2.symm.trans hfe
            exact hd ▸ heT
          · intro heT
            exact ⟨⟨c, hc, heT⟩, (Finset.mem_filter.mp (hTsub c heT)).2⟩
        rw [hfilt, hTcard c]
        exact Nat.min_le_left _ _
      · have hfilt : I.filter (fun e => f e = c) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rw [Finset.mem_filter] at he
          exact hc (Finset.mem_image.mpr ⟨e, hIS he.1, he.2⟩)
        rw [hfilt]
        simp
    have hIcard : I.card = ∑ c ∈ S.image f, min (cap c) (S.filter fun e => f e = c).card := by
      rw [Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun c _ => hTcard c
    rw [← hIcard]
    exact (partitionMatroid f cap).card_le_rank hIS hInd

/-- The `i`-th fiber slice of a subset `S ⊆ ι × E`. -/
def prodSlice {ι : Type*} [DecidableEq ι] (i : ι) (S : Finset (ι × E)) : Finset E :=
  Finset.univ.filter fun e => (i, e) ∈ S

@[simp]
lemma mem_prodSlice {ι : Type*} [DecidableEq ι] {i : ι} {S : Finset (ι × E)} {e : E} :
    e ∈ prodSlice i S ↔ (i, e) ∈ S := by
  simp [prodSlice]

lemma card_eq_sum_card_prodSlice {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset (ι × E)) :
    S.card = ∑ i : ι, (prodSlice i S).card := by
  have hEq : S = Finset.univ.biUnion (fun i : ι => (prodSlice i S).image (fun e => (i, e))) := by
    ext ⟨i, e⟩
    simp [prodSlice]
  conv_lhs => rw [hEq]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  · intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-- **Direct Sum Matroid** on `ι × E` of a finite family `M : ι → FinMatroid E`. -/
def directSum {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → FinMatroid E) :
    FinMatroid (ι × E) where
  Indep I := ∀ i : ι, (M i).Indep (prodSlice i I)
  indep_empty i := by
    have : prodSlice i (∅ : Finset (ι × E)) = ∅ := by ext e; simp
    rw [this]
    exact (M i).indep_empty
  indep_subset hIJ hJ i :=
    (M i).indep_subset (fun e he => mem_prodSlice.mpr (hIJ (mem_prodSlice.mp he))) (hJ i)
  indep_aug := by
    intro I J hI hJ hlt
    rw [card_eq_sum_card_prodSlice I, card_eq_sum_card_prodSlice J] at hlt
    have hex : ∃ i : ι, (prodSlice i I).card < (prodSlice i J).card := by
      by_contra h
      push Not at h
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
      omega
    obtain ⟨i, hi⟩ := hex
    obtain ⟨e, he, hind⟩ := (M i).indep_aug (hI i) (hJ i) hi
    rw [Finset.mem_sdiff, mem_prodSlice, mem_prodSlice] at he
    refine ⟨(i, e), Finset.mem_sdiff.mpr ⟨he.1, he.2⟩, fun j => ?_⟩
    by_cases hji : j = i
    · subst hji
      have hEq : prodSlice j (insert (j, e) I) = insert e (prodSlice j I) := by
        ext x; simp [prodSlice, eq_comm]
      rw [hEq]
      exact hind
    · have hEq : prodSlice j (insert (i, e) I) = prodSlice j I := by
        ext x; simp [prodSlice, hji]
      rw [hEq]
      exact hI j

theorem directSum_rank {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → FinMatroid E)
    (S : Finset (ι × E)) :
    (directSum M).rank S = ∑ i : ι, (M i).rank (prodSlice i S) := by
  apply le_antisymm
  · refine (directSum M).rank_le_of_forall fun I hIS hI => ?_
    rw [card_eq_sum_card_prodSlice I]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (M i).card_le_rank (fun e he => mem_prodSlice.mpr (hIS (mem_prodSlice.mp he))) (hI i)
  · have hex : ∀ i : ι, ∃ B : Finset E, B ⊆ prodSlice i S ∧ (M i).Indep B ∧
        B.card = (M i).rank (prodSlice i S) :=
      fun i => (M i).exists_indep_card_eq_rank (prodSlice i S)
    choose B hBsub hBind hBcard using hex
    let I : Finset (ι × E) := Finset.univ.biUnion fun i => (B i).image fun e => (i, e)
    have hslice : ∀ i : ι, prodSlice i I = B i := by
      intro i; ext e; simp [I, prodSlice]
    have hIS : I ⊆ S := by
      intro ⟨i, e⟩ hp
      have he : e ∈ prodSlice i I := mem_prodSlice.mpr hp
      rw [hslice i] at he
      exact mem_prodSlice.mp (hBsub i he)
    have hIind : (directSum M).Indep I := fun i => (hslice i).symm ▸ hBind i
    have hIcard : I.card = ∑ i : ι, (M i).rank (prodSlice i S) := by
      rw [card_eq_sum_card_prodSlice I]
      exact Finset.sum_congr rfl fun i _ => by rw [hslice i, hBcard i]
    rw [← hIcard]
    exact (directSum M).card_le_rank hIS hIind

end BasicMatroid

/-! ### Graphic / Forest Matroid on `DATG.Core.CutFlow.MultiDigraph` -/

section GraphicMatroid

open DATG.Core.CutFlow

section UndirBasic

variable {V B : Type*}

/-- Undirected adjacency in `H` using arcs from `S`. -/
def UndirAdj (H : MultiDigraph V B) (S : Finset B) (u v : V) : Prop :=
  ∃ b ∈ S, (H.src b = u ∧ H.tgt b = v) ∨ (H.src b = v ∧ H.tgt b = u)

/-- Undirected reachability in `H` using arcs from `S`. -/
def UndirReach (H : MultiDigraph V B) (S : Finset B) : V → V → Prop :=
  Relation.ReflTransGen (UndirAdj H S)

lemma undirAdj_symm {H : MultiDigraph V B} {S : Finset B} {u v : V}
    (h : UndirAdj H S u v) : UndirAdj H S v u := by
  rcases h with ⟨b, hb, h1 | h2⟩
  · exact ⟨b, hb, Or.inr h1⟩
  · exact ⟨b, hb, Or.inl h2⟩

lemma undirReach_refl (H : MultiDigraph V B) (S : Finset B) (v : V) :
    UndirReach H S v v := Relation.ReflTransGen.refl

lemma undirReach_trans {H : MultiDigraph V B} {S : Finset B} {u v w : V}
    (h1 : UndirReach H S u v) (h2 : UndirReach H S v w) : UndirReach H S u w :=
  h1.trans h2

lemma undirReach_symm {H : MultiDigraph V B} {S : Finset B} {u v : V}
    (h : UndirReach H S u v) : UndirReach H S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (undirAdj_symm hstep)).trans ih

lemma undirReach_mono {H : MultiDigraph V B} {S T : Finset B} (hST : S ⊆ T) {u v : V}
    (h : UndirReach H S u v) : UndirReach H T u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨b, hb, hdir⟩
    exact ih.tail ⟨b, hST hb, hdir⟩

end UndirBasic

section UndirComps

variable {V B : Type*} [Fintype V] [DecidableEq V]

/-- Undirected connected component of vertex `v` in `(V, S)`. -/
noncomputable def undirComp (H : MultiDigraph V B) (S : Finset B) (v : V) : Finset V :=
  Finset.univ.filter (UndirReach H S v)

/-- Finite set of all undirected connected components of `(V, S)`. -/
noncomputable def undirComps (H : MultiDigraph V B) (S : Finset B) : Finset (Finset V) :=
  Finset.univ.image (undirComp H S)

/-- Number of undirected connected components of `(V, S)`. -/
noncomputable def numComps (H : MultiDigraph V B) (S : Finset B) : ℕ :=
  (undirComps H S).card

omit [DecidableEq V] in
@[simp]
lemma mem_undirComp {H : MultiDigraph V B} {S : Finset B} {u v : V} :
    v ∈ undirComp H S u ↔ UndirReach H S u v := by
  simp [undirComp]

omit [DecidableEq V] in
lemma self_mem_undirComp (H : MultiDigraph V B) (S : Finset B) (v : V) :
    v ∈ undirComp H S v := mem_undirComp.mpr (undirReach_refl H S v)

omit [DecidableEq V] in
lemma undirComp_eq_of_reach {H : MultiDigraph V B} {S : Finset B} {u v : V}
    (h : UndirReach H S u v) : undirComp H S u = undirComp H S v := by
  ext x
  simp only [mem_undirComp]
  exact ⟨fun hux => (undirReach_symm h).trans hux, fun hvx => h.trans hvx⟩

omit [DecidableEq V] in
lemma undirComp_eq_iff_reach {H : MultiDigraph V B} {S : Finset B} {u v : V} :
    undirComp H S u = undirComp H S v ↔ UndirReach H S u v :=
  ⟨fun h => mem_undirComp.mp (h ▸ self_mem_undirComp H S v), undirComp_eq_of_reach⟩

omit [DecidableEq V] in
lemma undirComp_empty (H : MultiDigraph V B) (v : V) : undirComp H ∅ v = {v} := by
  ext x
  simp only [mem_undirComp, Finset.mem_singleton]
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ =>
      rcases hstep with ⟨b, hb, _⟩
      exact (Finset.notMem_empty b hb).elim
  · rintro rfl; exact undirReach_refl H ∅ x

lemma numComps_empty (H : MultiDigraph V B) : numComps H ∅ = Fintype.card V := by
  unfold numComps undirComps
  have hEq : Finset.univ.image (undirComp H ∅) = Finset.univ.image (fun v : V => ({v} : Finset V)) := by
    ext C; simp [undirComp_empty]
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
    Finset.card_univ]

lemma numComps_le_card_V (H : MultiDigraph V B) (S : Finset B) :
    numComps H S ≤ Fintype.card V := by
  unfold numComps undirComps
  exact (Finset.card_image_le).trans (by simp)

lemma numComps_le_of_reach_imp {H : MultiDigraph V B} {S T : Finset B}
    (himp : ∀ u v : V, UndirReach H T u v → UndirReach H S u v) :
    numComps H S ≤ numComps H T := by
  have hsurj : ∀ D ∈ undirComps H S, ∃ C ∈ undirComps H T,
      (∃ v ∈ C, undirComp H S v = D) := by
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨v, _, rfl⟩
    exact ⟨undirComp H T v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩,
      v, self_mem_undirComp H T v, rfl⟩
  let f : Finset V → Finset V := fun C =>
    if h : C.Nonempty then undirComp H S (Classical.choose h) else ∅
  have hsub : undirComps H S ⊆ (undirComps H T).image f := by
    intro D hD
    rcases hsurj D hD with ⟨C, hCT, v, hvC, hvD⟩
    refine Finset.mem_image.mpr ⟨C, hCT, ?_⟩
    have hne : C.Nonempty := ⟨v, hvC⟩
    simp only [f, hne, ↓reduceDIte]
    rcases Finset.mem_image.mp hCT with ⟨w, _, rfl⟩
    have hvw : UndirReach H T w v := mem_undirComp.mp hvC
    have hcw : UndirReach H T w (Classical.choose hne) := mem_undirComp.mp (Classical.choose_spec hne)
    have hvc : UndirReach H T (Classical.choose hne) v := (undirReach_symm hcw).trans hvw
    rw [undirComp_eq_of_reach (himp _ _ hvc), hvD]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end UndirComps

variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

omit [Fintype B] in
lemma numComps_insert_same (H : MultiDigraph V B) (S : Finset B) (b : B)
    (hreach : UndirReach H S (H.src b) (H.tgt b)) :
    numComps H (insert b S) = numComps H S := by
  have hiff : ∀ u v, UndirReach H (insert b S) u v ↔ UndirReach H S u v := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact undirReach_refl H S u
      | tail _ hstep ih =>
        rcases hstep with ⟨e, he, hdir⟩
        rcases Finset.mem_insert.mp he with rfl | heS
        · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ih.trans hreach
          · exact ih.trans (undirReach_symm hreach)
        · exact ih.tail ⟨e, heS, hdir⟩
    · exact undirReach_mono (Finset.subset_insert b S)
  unfold numComps undirComps
  congr 1
  ext C
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hcomp : ∀ v, undirComp H (insert b S) v = undirComp H S v := fun v => by
    ext x; simp [mem_undirComp, hiff]
  simp [hcomp]

omit [Fintype B] in
lemma numComps_insert_diff (H : MultiDigraph V B) (S : Finset B) (b : B)
    (hnot : ¬ UndirReach H S (H.src b) (H.tgt b)) :
    numComps H (insert b S) + 1 = numComps H S := by
  let u := H.src b
  let v := H.tgt b
  let Cu := undirComp H S u
  let Cv := undirComp H S v
  have hreach_uv : UndirReach H (insert b S) u v :=
    Relation.ReflTransGen.single ⟨b, Finset.mem_insert_self b S, Or.inl ⟨rfl, rfl⟩⟩
  have hnew_iff : ∀ x y : V, UndirReach H (insert b S) x y ↔
      UndirReach H S x y ∨
      (UndirReach H S x u ∧ UndirReach H S v y) ∨
      (UndirReach H S x v ∧ UndirReach H S u y) := by
    intro x y
    constructor
    · intro h
      induction h with
      | refl => exact Or.inl (undirReach_refl H S x)
      | tail _ hstep ih =>
        rcases hstep with ⟨e, he, hdir⟩
        rcases Finset.mem_insert.mp he with rfl | heS
        · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inl ⟨h1, undirReach_refl H S v⟩)
            · exact Or.inr (Or.inl ⟨h1, undirReach_refl H S v⟩)
            · exact Or.inl h1
          · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (Or.inr ⟨h1, undirReach_refl H S u⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inr ⟨h1, undirReach_refl H S u⟩)
        · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (h1.tail ⟨e, heS, hdir⟩)
          · exact Or.inr (Or.inl ⟨h1, h2.tail ⟨e, heS, hdir⟩⟩)
          · exact Or.inr (Or.inr ⟨h1, h2.tail ⟨e, heS, hdir⟩⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact undirReach_mono (Finset.subset_insert b S) h
      · exact ((undirReach_mono (Finset.subset_insert b S) h1).trans hreach_uv).trans
          (undirReach_mono (Finset.subset_insert b S) h2)
      · exact ((undirReach_mono (Finset.subset_insert b S) h1).trans
          (undirReach_symm hreach_uv)).trans (undirReach_mono (Finset.subset_insert b S) h2)
  have hcomp_eq : ∀ x : V, undirComp H (insert b S) x =
      if x ∈ Cu ∪ Cv then Cu ∪ Cv else undirComp H S x := by
    intro x
    split_ifs with hx
    · ext y
      simp only [mem_undirComp, Finset.mem_union, hnew_iff, Cu, Cv]
      rcases Finset.mem_union.mp hx with hxu | hxv
      · rw [mem_undirComp] at hxu
        constructor
        · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
          · exact Or.inl (hxu.trans h)
          · exact Or.inr h2
          · exact (hnot (hxu.trans h1)).elim
        · rintro (hyu | hyv)
          · exact Or.inl ((undirReach_symm hxu).trans hyu)
          · exact Or.inr (Or.inl ⟨undirReach_symm hxu, hyv⟩)
      · rw [mem_undirComp] at hxv
        constructor
        · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
          · exact Or.inr (hxv.trans h)
          · exact (hnot (undirReach_symm (hxv.trans h1))).elim
          · exact Or.inl h2
        · rintro (hyu | hyv)
          · exact Or.inr (Or.inr ⟨undirReach_symm hxv, hyu⟩)
          · exact Or.inl ((undirReach_symm hxv).trans hyv)
    · ext y
      simp only [mem_undirComp, hnew_iff]
      simp only [Finset.mem_union, mem_undirComp, Cu, Cv, not_or] at hx
      constructor
      · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact h
        · exact (hx.1 (undirReach_symm h1)).elim
        · exact (hx.2 (undirReach_symm h1)).elim
      · exact Or.inl
  have hCu_mem : Cu ∈ undirComps H S := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  have hCv_mem : Cv ∈ undirComps H S := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  have hne : Cu ≠ Cv := fun h => hnot (undirComp_eq_iff_reach.mp h)
  have hnot_mem : Cu ∪ Cv ∉ undirComps H S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
    have huw : UndirReach H S w u := mem_undirComp.mp (hw.symm ▸ Finset.mem_union_left Cv (self_mem_undirComp H S u))
    have hvw : UndirReach H S w v := mem_undirComp.mp (hw.symm ▸ Finset.mem_union_right Cu (self_mem_undirComp H S v))
    exact hnot ((undirReach_symm huw).trans hvw)
  have hset_eq : undirComps H (insert b S) =
      insert (Cu ∪ Cv) (((undirComps H S).erase Cu).erase Cv) := by
    ext C
    simp only [undirComps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hcomp_eq x]
      split_ifs with hx
      · exact Or.inl rfl
      · refine Or.inr ⟨?_, ?_, x, rfl⟩
        · intro heq; exact hx (Finset.mem_union_right Cu (heq ▸ self_mem_undirComp H S x))
        · intro heq; exact hx (Finset.mem_union_left Cv (heq ▸ self_mem_undirComp H S x))
    · rintro (rfl | ⟨hneCv, hneCu, x, rfl⟩)
      · refine ⟨u, ?_⟩
        have hu_mem : u ∈ Cu ∪ Cv := Finset.mem_union_left Cv (self_mem_undirComp H S u)
        simp [hcomp_eq u, hu_mem]
      · refine ⟨x, ?_⟩
        have hxnot : x ∉ Cu ∪ Cv := by
          intro hx
          rcases Finset.mem_union.mp hx with hxu | hxv
          · exact hneCu (undirComp_eq_of_reach (undirReach_symm (mem_undirComp.mp hxu)))
          · exact hneCv (undirComp_eq_of_reach (undirReach_symm (mem_undirComp.mp hxv)))
        simp [hcomp_eq x, hxnot]
  have hnot_mem_er : Cu ∪ Cv ∉ ((undirComps H S).erase Cu).erase Cv := fun h =>
    hnot_mem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hCv_in_er : Cv ∈ (undirComps H S).erase Cu := Finset.mem_erase.mpr ⟨hne.symm, hCv_mem⟩
  unfold numComps
  rw [hset_eq, Finset.card_insert_of_notMem hnot_mem_er]
  have hc1 := Finset.card_erase_add_one hCv_in_er
  have hc2 := Finset.card_erase_add_one hCu_mem
  omega

omit [Fintype B] in
lemma card_V_le_card_add_numComps (H : MultiDigraph V B) (S : Finset B) :
    Fintype.card V ≤ S.card + numComps H S := by
  induction S using Finset.induction_on with
  | empty => simp [numComps_empty]
  | @insert b S hb ih =>
    rw [Finset.card_insert_of_notMem hb]
    by_cases h : UndirReach H S (H.src b) (H.tgt b)
    · rw [numComps_insert_same H S b h]; omega
    · have := numComps_insert_diff H S b h; omega

/-- An edge set `F` is a forest in `H` if no edge connects vertices already connected by the rest
of `F`. -/
def IsForest (H : MultiDigraph V B) (F : Finset B) : Prop :=
  ∀ b ∈ F, ¬ UndirReach H (F.erase b) (H.src b) (H.tgt b)

omit [Fintype B] in
lemma isForest_iff_card_add_numComps (H : MultiDigraph V B) (F : Finset B) :
    IsForest H F ↔ F.card + numComps H F = Fintype.card V := by
  constructor
  · intro hF
    induction F using Finset.induction_on with
    | empty => simp [numComps_empty]
    | @insert b F hb ih =>
      have hFb : ¬ UndirReach H F (H.src b) (H.tgt b) := by
        have h1 := hF b (Finset.mem_insert_self b F)
        rwa [Finset.erase_insert hb] at h1
      have hF' : IsForest H F := by
        intro e he hreach
        have h1 := hF e (Finset.mem_insert_of_mem he)
        exact h1 (undirReach_mono (fun x hx => by
          have := Finset.mem_erase.mp hx
          exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_insert_of_mem this.2⟩) hreach)
      have hih := ih hF'
      have hdiff := numComps_insert_diff H F b hFb
      rw [Finset.card_insert_of_notMem hb]
      omega
  · intro hcard b hb hreach
    have hle := card_V_le_card_add_numComps H (F.erase b)
    have hEq : insert b (F.erase b) = F := Finset.insert_erase hb
    have hsame := numComps_insert_same H (F.erase b) b hreach
    rw [hEq] at hsame
    have hcer := Finset.card_erase_add_one hb
    omega

/-- **Graphic (Cycle/Forest) Matroid** of any finite directed multigraph `H : MultiDigraph V B`. -/
def graphicMatroid (H : MultiDigraph V B) : FinMatroid B where
  Indep := IsForest H
  indep_empty b hb := (Finset.notMem_empty b hb).elim
  indep_subset hIJ hJ b hb hreach :=
    hJ b (hIJ hb) (undirReach_mono (Finset.erase_subset_erase b hIJ) hreach)
  indep_aug := by
    intro I J hI hJ hlt
    rw [isForest_iff_card_add_numComps] at hI hJ
    have hclt : numComps H J < numComps H I := by omega
    have hex : ∃ b ∈ J, ¬ UndirReach H I (H.src b) (H.tgt b) := by
      by_contra hall
      push Not at hall
      have himp : ∀ u v : V, UndirReach H J u v → UndirReach H I u v := by
        intro u v h
        induction h with
        | refl => exact undirReach_refl H I u
        | tail _ hstep ih =>
          rcases hstep with ⟨b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ih.trans (hall b hb)
          · exact ih.trans (undirReach_symm (hall b hb))
      have := numComps_le_of_reach_imp himp
      omega
    obtain ⟨b, hbJ, hnot⟩ := hex
    have hbI : b ∉ I := fun h => hnot (Relation.ReflTransGen.single ⟨b, h, Or.inl ⟨rfl, rfl⟩⟩)
    refine ⟨b, Finset.mem_sdiff.mpr ⟨hbJ, hbI⟩, ?_⟩
    rw [isForest_iff_card_add_numComps, Finset.card_insert_of_notMem hbI]
    have hdiff := numComps_insert_diff H I b hnot
    omega

theorem graphicMatroid_rank (H : MultiDigraph V B) (S : Finset B) :
    (graphicMatroid H).rank S = Fintype.card V - numComps H S := by
  obtain ⟨F, hFbas⟩ := (graphicMatroid H).exists_basis S
  have hFcard : F.card = (graphicMatroid H).rank S :=
    ((graphicMatroid H).isBasis_iff_card_eq_rank hFbas.1 hFbas.2.1).mp hFbas
  have hFeq := (isForest_iff_card_add_numComps H F).mp hFbas.2.1
  have himp1 : ∀ u v : V, UndirReach H F u v → UndirReach H S u v :=
    fun _ _ => undirReach_mono hFbas.1
  have himp2 : ∀ u v : V, UndirReach H S u v → UndirReach H F u v := by
    intro u v h
    induction h with
    | refl => exact undirReach_refl H F u
    | tail _ hstep ih =>
      rcases hstep with ⟨b, hbS, hdir⟩
      have hreach_b : UndirReach H F (H.src b) (H.tgt b) := by
        by_contra hnot
        have hbF : b ∉ F := fun h => hnot (Relation.ReflTransGen.single ⟨b, h, Or.inl ⟨rfl, rfl⟩⟩)
        have hFins : IsForest H (insert b F) := by
          rw [isForest_iff_card_add_numComps, Finset.card_insert_of_notMem hbF]
          have hdiff := numComps_insert_diff H F b hnot
          omega
        have heq := hFbas.2.2 (insert b F) (Finset.subset_insert b F)
          (Finset.insert_subset_iff.mpr ⟨hbS, hFbas.1⟩) hFins
        exact hbF (heq ▸ Finset.mem_insert_self b F)
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.trans hreach_b
      · exact ih.trans (undirReach_symm hreach_b)
  have hc1 := numComps_le_of_reach_imp himp1
  have hc2 := numComps_le_of_reach_imp himp2
  omega

end GraphicMatroid

/-! ## Section 2: Edmonds's Matroid Intersection Theorem (1970) -/

section MatroidIntersection

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Weak duality for two finite matroids: any common independent set `I` has size at most
`r₁(A) + r₂(E \ A)` for every bipartition `(A, E \ A)`. -/
theorem matroid_intersection_weak_duality (M₁ M₂ : FinMatroid E)
    {I : Finset E} (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I) (A : Finset E) :
    I.card ≤ M₁.rank A + M₂.rank (Finset.univ \ A) := by
  have h1 : (I ∩ A).card ≤ M₁.rank A :=
    M₁.card_le_rank Finset.inter_subset_right (M₁.indep_subset Finset.inter_subset_left hI₁)
  have h2 : (I ∩ (Finset.univ \ A)).card ≤ M₂.rank (Finset.univ \ A) :=
    M₂.card_le_rank Finset.inter_subset_right (M₂.indep_subset Finset.inter_subset_left hI₂)
  have hpart : (I ∩ A) ∪ (I ∩ (Finset.univ \ A)) = I := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    by_cases hx : x ∈ A <;> simp [hx]
  have hdisj : Disjoint (I ∩ A) (I ∩ (Finset.univ \ A)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  have hcard : I.card = (I ∩ A).card + (I ∩ (Finset.univ \ A)).card := by
    conv_lhs => rw [← hpart]
    exact Finset.card_union_of_disjoint hdisj
  omega

/-- Source set `X₁(I) = {x ∉ I | M₁.Indep (insert x I)}` of Edmonds's exchange digraph. -/
noncomputable def augSources (M₁ : FinMatroid E) (I : Finset E) : Finset E :=
  Finset.univ.filter fun x => x ∉ I ∧ M₁.Indep (insert x I)

/-- Sink set `X₂(I) = {x ∉ I | M₂.Indep (insert x I)}` of Edmonds's exchange digraph. -/
noncomputable def augSinks (M₂ : FinMatroid E) (I : Finset E) : Finset E :=
  Finset.univ.filter fun x => x ∉ I ∧ M₂.Indep (insert x I)

/-- Directed arc in Edmonds's bipartite exchange digraph `D(M₁, M₂; I)`. -/
def ExArc (M₁ M₂ : FinMatroid E) (I : Finset E) (u v : E) : Prop :=
  (u ∈ I ∧ v ∉ I ∧ M₁.Indep (insert v (I.erase u))) ∨
  (u ∉ I ∧ v ∈ I ∧ M₂.Indep (insert u (I.erase v)))

/-- Reachability in Edmonds's exchange digraph `D(M₁, M₂; I)`. -/
def ExReach (M₁ M₂ : FinMatroid E) (I : Finset E) : E → E → Prop :=
  Relation.ReflTransGen (ExArc M₁ M₂ I)

/-- Alternating `X₁`-to-`X₂` path of `2k` edges:
`x 0 →(M₂) y 0 →(M₁) x 1 →(M₂) ... →(M₂) y (k-1) →(M₁) x k`. -/
def IsAltPath (M₁ M₂ : FinMatroid E) (I : Finset E) (k : ℕ)
    (x : Fin (k + 1) → E) (y : Fin k → E) : Prop :=
  (∀ i, x i ∉ I) ∧
  (∀ i, y i ∈ I) ∧
  M₁.Indep (insert (x 0) I) ∧
  M₂.Indep (insert (x (Fin.last k)) I) ∧
  (∀ i : Fin k, M₂.Indep (insert (x i.castSucc) (I.erase (y i)))) ∧
  (∀ i : Fin k, M₁.Indep (insert (x i.succ) (I.erase (y i))))

/-- Existence of an augmenting alternating path of half-length `k`. -/
def HasAltPath (M₁ M₂ : FinMatroid E) (I : Finset E) (k : ℕ) : Prop :=
  ∃ (x : Fin (k + 1) → E) (y : Fin k → E), IsAltPath M₁ M₂ I k x y

/-- Every directed walk in `ExArc` from `X₁` to `X₂` yields an alternating path `IsAltPath`. -/
private lemma hasAltPath_of_exReach (M₁ M₂ : FinMatroid E) {I : Finset E} {s t : E}
    (hs : s ∈ augSources M₁ I) (ht : t ∈ augSinks M₂ I) (hr : ExReach M₁ M₂ I s t) :
    ∃ k : ℕ, HasAltPath M₁ M₂ I k := by
  have hwalk : ∀ u v : E, ExReach M₁ M₂ I u v →
      (u ∉ I → v ∉ I → ∃ (k : ℕ) (x : Fin (k + 1) → E) (y : Fin k → E),
        x 0 = u ∧ x (Fin.last k) = v ∧ (∀ i, x i ∉ I) ∧ (∀ i, y i ∈ I) ∧
        (∀ i : Fin k, M₂.Indep (insert (x i.castSucc) (I.erase (y i)))) ∧
        (∀ i : Fin k, M₁.Indep (insert (x i.succ) (I.erase (y i))))) ∧
      (u ∉ I → v ∈ I → ∃ (k : ℕ) (x : Fin (k + 1) → E) (y : Fin (k + 1) → E),
        x 0 = u ∧ y (Fin.last k) = v ∧ (∀ i, x i ∉ I) ∧ (∀ i, y i ∈ I) ∧
        (∀ i : Fin (k + 1), M₂.Indep (insert (x i) (I.erase (y i)))) ∧
        (∀ i : Fin k, M₁.Indep (insert (x i.succ) (I.erase (y i.castSucc))))) := by
    intro u v h
    induction h with
    | refl =>
      refine ⟨fun hu _ => ⟨0, fun _ => u, Fin.elim0, rfl, rfl, fun _ => hu,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        fun hu hv => (hu hv).elim⟩
    | @tail w z _ hstep ih =>
      rcases hstep with ⟨hwI, hznot, hM₁⟩ | ⟨hwnot, hzI, hM₂⟩
      · refine ⟨fun hu _ => ?_, fun _ hzI => (hznot hzI).elim⟩
        obtain ⟨k, x, y, hx0, hyL, hxnot, hyin, h2, h1⟩ := ih.2 hu hwI
        refine ⟨k + 1, Fin.snoc x z, y, ?_, ?_, ?_, hyin, ?_, ?_⟩
        · simp [Fin.snoc, hx0]
        · simp [Fin.snoc]
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last]; exact hznot
          · rw [Fin.snoc_castSucc]; exact hxnot j
        · intro i
          rw [Fin.snoc_castSucc]; exact h2 i
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
            rw [hlast, Fin.snoc_last, hyL]
            exact hM₁
          · have hcs : j.castSucc.succ = j.succ.castSucc := rfl
            rw [hcs, Fin.snoc_castSucc]
            exact h1 j
      · refine ⟨fun _ hznot => (hznot hzI).elim, fun hu _ => ?_⟩
        obtain ⟨k, x, y, hx0, hxL, hxnot, hyin, h2, h1⟩ := ih.1 hu hwnot
        refine ⟨k, x, Fin.snoc y z, hx0, ?_, hxnot, ?_, ?_, ?_⟩
        · simp [Fin.snoc]
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa [Fin.snoc] using hzI
          · simpa [Fin.snoc] using hyin j
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last, hxL]; exact hM₂
          · rw [Fin.snoc_castSucc]; exact h2 j
        · intro i
          rw [Fin.snoc_castSucc]; exact h1 i
  simp only [augSources, augSinks, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
  obtain ⟨k, x, y, hx0, hxL, hxnot, hyin, h2, h1⟩ := (hwalk s t hr).1 hs.1 ht.1
  exact ⟨k, x, y, hxnot, hyin, hx0 ▸ hs.2, hxL ▸ ht.2, h2, h1⟩

/-- **Duality Certificate when no augmenting path exists:**
Let `R` be the vertices reachable from `X₁` in `D(M₁, M₂; I)` and `A = E \ R`.
If no path reaches `X₂`, then `I.card = M₁.rank A + M₂.rank (E \ A)`. -/
theorem card_eq_rank_add_rank_of_no_augPath (M₁ M₂ : FinMatroid E) {I : Finset E}
    (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I)
    (hno : ∀ k : ℕ, ¬ HasAltPath M₁ M₂ I k) :
    ∃ A : Finset E, I.card = M₁.rank A + M₂.rank (Finset.univ \ A) := by
  let R : Finset E := Finset.univ.filter fun v => ∃ s ∈ augSources M₁ I, ExReach M₁ M₂ I s v
  let A : Finset E := Finset.univ \ R
  have hR_closed : ∀ u v : E, u ∈ R → ExArc M₁ M₂ I u v → v ∈ R := by
    intro u v hu harc
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases hu with ⟨s, hs, hr⟩
    exact ⟨s, hs, hr.tail harc⟩
  have hX1_sub_R : augSources M₁ I ⊆ R := fun s hs => by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s, hs, Relation.ReflTransGen.refl⟩
  have hR_disj_X2 : ∀ v ∈ R, v ∉ augSinks M₂ I := by
    intro v hv hv2
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨s, hs, hr⟩
    obtain ⟨k, hk⟩ := hasAltPath_of_exReach M₁ M₂ hs hv2 hr
    exact hno k hk
  have hA_eq : Finset.univ \ A = R := by ext x; simp [A]
  -- Show `M₁.rank A ≤ (I ∩ A).card` via closure of `I ∩ A`.
  have h1 : M₁.rank A ≤ (I ∩ A).card := by
    have hsub : A ⊆ M₁.closure (I ∩ A) := by
      intro x hxA
      by_cases hxI : x ∈ I
      · exact M₁.subset_closure (I ∩ A) (Finset.mem_inter.mpr ⟨hxI, hxA⟩)
      · have hxR : x ∉ R := (Finset.mem_sdiff.mp hxA).2
        have hxnot1 : ¬ M₁.Indep (insert x I) := by
          intro hind
          exact hxR (hX1_sub_R (by simp [augSources, hxI, hind]))
        have hfc := M₁.fundCircuit_spec hI₁ hxI hxnot1
        have hC_sub : M₁.fundCircuit I x ⊆ insert x (I ∩ A) := by
          intro y hy
          rcases Finset.mem_insert.mp (hfc.2.1 hy) with rfl | hyI
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hyI, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, ?_⟩⟩)
            intro hyR
            have hswap : M₁.Indep (insert x (I.erase y)) :=
              (M₁.indep_insert_erase_iff_mem_fundCircuit hyI hxI).mpr hy
            exact hxR (hR_closed y x hyR (Or.inl ⟨hyI, hxI, hswap⟩))
        have hdep : ¬ M₁.Indep (insert x (I ∩ A)) :=
          fun hind => hfc.1.1 (M₁.indep_subset hC_sub hind)
        have hx_not_IA : x ∉ I ∩ A := fun h => hxI (Finset.mem_inter.mp h).1
        exact (M₁.mem_closure_iff_of_indep (M₁.indep_subset Finset.inter_subset_left hI₁)
          hx_not_IA).mpr hdep
    have hr := M₁.rank_mono hsub
    rw [M₁.rank_closure, M₁.rank_eq_card_iff_indep.mpr (M₁.indep_subset Finset.inter_subset_left hI₁)] at hr
    exact hr
  -- Show `M₂.rank R ≤ (I ∩ R).card` via closure of `I ∩ R`.
  have h2 : M₂.rank R ≤ (I ∩ R).card := by
    have hsub : R ⊆ M₂.closure (I ∩ R) := by
      intro x hxR
      by_cases hxI : x ∈ I
      · exact M₂.subset_closure (I ∩ R) (Finset.mem_inter.mpr ⟨hxI, hxR⟩)
      · have hxnot2 : ¬ M₂.Indep (insert x I) := by
          intro hind
          exact hR_disj_X2 x hxR (by simp [augSinks, hxI, hind])
        have hfc := M₂.fundCircuit_spec hI₂ hxI hxnot2
        have hC_sub : M₂.fundCircuit I x ⊆ insert x (I ∩ R) := by
          intro y hy
          rcases Finset.mem_insert.mp (hfc.2.1 hy) with rfl | hyI
          · exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hyI, ?_⟩)
            have hswap : M₂.Indep (insert x (I.erase y)) :=
              (M₂.indep_insert_erase_iff_mem_fundCircuit hyI hxI).mpr hy
            exact hR_closed x y hxR (Or.inr ⟨hxI, hyI, hswap⟩)
        have hdep : ¬ M₂.Indep (insert x (I ∩ R)) :=
          fun hind => hfc.1.1 (M₂.indep_subset hC_sub hind)
        have hx_not_IR : x ∉ I ∩ R := fun h => hxI (Finset.mem_inter.mp h).1
        exact (M₂.mem_closure_iff_of_indep (M₂.indep_subset Finset.inter_subset_left hI₂)
          hx_not_IR).mpr hdep
    have hr := M₂.rank_mono hsub
    rw [M₂.rank_closure, M₂.rank_eq_card_iff_indep.mpr (M₂.indep_subset Finset.inter_subset_left hI₂)] at hr
    exact hr
  have hpart : (I ∩ A) ∪ (I ∩ R) = I := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, A, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    by_cases hx : x ∈ R <;> simp [hx]
  have hdisj : Disjoint (I ∩ A) (I ∩ R) :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
  have hcard : I.card = (I ∩ A).card + (I ∩ R).card := by
    conv_lhs => rw [← hpart]
    exact Finset.card_union_of_disjoint hdisj
  have hweak := matroid_intersection_weak_duality M₁ M₂ hI₁ hI₂ A
  refine ⟨A, ?_⟩
  rw [hA_eq] at hweak ⊢
  omega

/-- **Triangular Unique-Matching Swap Lemma (Core of Edmonds 1970):**
If `a_0,...,a_{m-1} ∉ I` (all spanned by `I`) and `b_0,...,b_{m-1} ∈ I` have diagonal exchanges
`I - b_i + a_i ∈ ℐ` and no upper-triangular exchanges `I - b_i + a_j ∈ ℐ` (`i < j`), then
`I' = (I \ {b}) ∪ {a}` is independent with the exact same closure `cl(I') = cl(I)`. -/
theorem FinMatroid.indep_swap_of_triangular (M : FinMatroid E) :
    ∀ (m : ℕ) (I : Finset E) (a b : Fin m → E),
      M.Indep I →
      Function.Injective a →
      Function.Injective b →
      (∀ i, a i ∉ I) →
      (∀ i, b i ∈ I) →
      (∀ i, ¬ M.Indep (insert (a i) I)) →
      (∀ i, M.Indep (insert (a i) (I.erase (b i)))) →
      (∀ i j : Fin m, i < j → ¬ M.Indep (insert (a j) (I.erase (b i)))) →
      M.Indep ((I \ Finset.univ.image b) ∪ Finset.univ.image a) ∧
        M.closure ((I \ Finset.univ.image b) ∪ Finset.univ.image a) = M.closure I := by
  intro m
  induction m with
  | zero =>
    intro I a b hI _ _ _ _ _ _ _
    simp [hI]
  | succ m ih =>
    intro I a b hI ha_inj hb_inj ha_not hb_in ha_dep hdiag htri
    let I₁ : Finset E := insert (a 0) (I.erase (b 0))
    have hI₁ : M.Indep I₁ := hdiag 0
    have hcl₁ : M.closure I₁ = M.closure I := by
      apply M.closure_eq_of_indep_subset_closure hI₁
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx_er
        · exact (M.mem_closure_iff_of_indep hI (ha_not 0)).mpr (ha_dep 0)
        · exact M.subset_closure I (Finset.mem_of_mem_erase hx_er)
      · have hnot : a 0 ∉ I.erase (b 0) := fun h => ha_not 0 (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one (hb_in 0),
          M.rank_eq_card_iff_indep.mpr hI]
    let a' : Fin m → E := fun i => a i.succ
    let b' : Fin m → E := fun i => b i.succ
    have ha'_not : ∀ i, a' i ∉ I₁ := by
      intro i hmem
      rcases Finset.mem_insert.mp hmem with heq | her
      · exact Fin.succ_ne_zero i (ha_inj heq)
      · exact ha_not i.succ (Finset.mem_of_mem_erase her)
    have hb'_in : ∀ i, b' i ∈ I₁ := fun i =>
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => Fin.succ_ne_zero i (hb_inj h), hb_in i.succ⟩)
    have ha'_dep : ∀ i, ¬ M.Indep (insert (a' i) I₁) := by
      intro i
      rw [← M.mem_closure_iff_of_indep hI₁ (ha'_not i), hcl₁,
        M.mem_closure_iff_of_indep hI (ha_not i.succ)]
      exact ha_dep i.succ
    have hfc_eq : ∀ j : Fin m, M.fundCircuit I₁ (a' j) = M.fundCircuit I (a' j) := by
      intro j
      have hfc0 := M.fundCircuit_spec hI (ha_not j.succ) (ha_dep j.succ)
      have hfc1 := M.fundCircuit_spec hI₁ (ha'_not j) (ha'_dep j)
      have hb0_not : b 0 ∉ M.fundCircuit I (a' j) := by
        rw [← M.indep_insert_erase_iff_mem_fundCircuit (hb_in 0) (ha_not j.succ)]
        exact htri 0 j.succ (Fin.succ_pos j)
      have hsub : M.fundCircuit I (a' j) ⊆ insert (a' j) I₁ := by
        intro x hx
        rcases Finset.mem_insert.mp (hfc0.2.1 hx) with rfl | hxI
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨fun h => hb0_not (h ▸ hx), hxI⟩))
      exact (hfc1.2.2.2 _ hsub hfc0.1).symm
    have hexch_iff : ∀ i j : Fin m,
        M.Indep (insert (a' j) (I₁.erase (b' i))) ↔ M.Indep (insert (a' j) (I.erase (b' i))) := by
      intro i j
      rw [M.indep_insert_erase_iff_mem_fundCircuit (hb'_in i) (ha'_not j),
        M.indep_insert_erase_iff_mem_fundCircuit (hb_in i.succ) (ha_not j.succ), hfc_eq j]
    obtain ⟨hInd', hcl'⟩ := ih I₁ a' b' hI₁
      (fun _ _ h => Fin.succ_injective _ (ha_inj h))
      (fun _ _ h => Fin.succ_injective _ (hb_inj h))
      ha'_not hb'_in ha'_dep
      (fun i => (hexch_iff i i).mpr (hdiag i.succ))
      (fun i j hij => mt (hexch_iff i j).mp (htri i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)))
    have hset : (I₁ \ Finset.univ.image b') ∪ Finset.univ.image a' =
        (I \ Finset.univ.image b) ∪ Finset.univ.image a := by
      ext x
      simp only [I₁, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_image, Finset.mem_univ, true_and, a', b']
      constructor
      · rintro (⟨rfl | ⟨hne0, hxI⟩, hnb'⟩ | ⟨i, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
        · refine Or.inl ⟨hxI, ?_⟩
          rintro ⟨i, hi⟩
          revert hi
          refine Fin.cases (fun hi => hne0 hi.symm) (fun j hi => hnb' ⟨j, hi⟩) i
        · exact Or.inr ⟨i.succ, rfl⟩
      · rintro (⟨hxI, hnb⟩ | ⟨i, rfl⟩)
        · refine Or.inl ⟨Or.inr ⟨fun h => hnb ⟨0, h.symm⟩, hxI⟩, ?_⟩
          rintro ⟨j, rfl⟩
          exact hnb ⟨j.succ, rfl⟩
        · refine Fin.cases ?_ (fun j => ?_) i
          · refine Or.inl ⟨Or.inl rfl, ?_⟩
            rintro ⟨j, hj⟩
            exact ha_not 0 (hj ▸ hb_in j.succ)
          · exact Or.inr ⟨j, rfl⟩
    rw [hset] at hInd' hcl'
    exact ⟨hInd', hcl'.trans hcl₁⟩

/-- **Shortest-Augmenting-Path Lemma:** If any alternating path from `X₁` to `X₂` exists, then
a minimum-length path `P` produces a common independent set `I' = I ∆ V(P)` with
`I'.card = I.card + 1`. -/
theorem exists_augment_of_hasAltPath (M₁ M₂ : FinMatroid E) {I : Finset E}
    (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I)
    (hpath : ∃ k : ℕ, HasAltPath M₁ M₂ I k) :
    ∃ I' : Finset E, M₁.Indep I' ∧ M₂.Indep I' ∧ I'.card = I.card + 1 := by
  let k := Nat.find hpath
  have hk : HasAltPath M₁ M₂ I k := Nat.find_spec hpath
  have hmin : ∀ m < k, ¬ HasAltPath M₁ M₂ I m := fun m hm => Nat.find_min hpath hm
  rcases hk with ⟨x, y, hxnot, hyin, hx0, hxk, hM₂_arc, hM₁_arc⟩
  -- 1. No early X₁
  have hno_early1 : ∀ i : Fin (k + 1), 0 < i.1 → ¬ M₁.Indep (insert (x i) I) := by
    intro i hi hInd
    let m := k - i.1
    have hmk : m < k := by omega
    refine hmin m hmk ⟨fun j => x ⟨i.1 + j.1, by omega⟩, fun j => y ⟨i.1 + j.1, by omega⟩,
      fun j => hxnot _, fun j => hyin _, ?_, ?_, ?_, ?_⟩
    · simpa using hInd
    · have hEq : (⟨i.1 + (Fin.last m).1, by omega⟩ : Fin (k + 1)) = Fin.last k := by
        apply Fin.ext; simp [m]; omega
      dsimp only
      rw [hEq]; exact hxk
    · intro j; exact hM₂_arc ⟨i.1 + j.1, by omega⟩
    · intro j; exact hM₁_arc ⟨i.1 + j.1, by omega⟩
  -- 2. No early X₂
  have hno_early2 : ∀ i : Fin (k + 1), i.1 < k → ¬ M₂.Indep (insert (x i) I) := by
    intro i hi hInd
    refine hmin i.1 hi ⟨fun j => x ⟨j.1, by omega⟩, fun j => y ⟨j.1, by omega⟩,
      fun j => hxnot _, fun j => hyin _, ?_, ?_, ?_, ?_⟩
    · exact hx0
    · have hEq : (⟨(Fin.last i.1).1, by omega⟩ : Fin (k + 1)) = i := by apply Fin.ext; simp
      dsimp only
      rw [hEq]; exact hInd
    · intro j; exact hM₂_arc ⟨j.1, by omega⟩
    · intro j; exact hM₁_arc ⟨j.1, by omega⟩
  -- 3. No forward M₁-chords: `i.1 + 1 < j.1`
  have hno_chord1 : ∀ (i : Fin k) (j : Fin (k + 1)), i.1 + 1 < j.1 →
      ¬ M₁.Indep (insert (x j) (I.erase (y i))) := by
    intro i j hij hInd
    let m := k + 1 + i.1 - j.1
    have hmk : m < k := by omega
    let x' : Fin (m + 1) → E := fun t =>
      if h : t.1 ≤ i.1 then x ⟨t.1, by omega⟩ else x ⟨j.1 + (t.1 - (i.1 + 1)), by omega⟩
    let y' : Fin m → E := fun t =>
      if h : t.1 ≤ i.1 then y ⟨t.1, by omega⟩ else y ⟨j.1 + (t.1 - (i.1 + 1)), by omega⟩
    refine hmin m hmk ⟨x', y', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t; dsimp [x']; split_ifs <;> exact hxnot _
    · intro t; dsimp [y']; split_ifs <;> exact hyin _
    · exact hx0
    · dsimp [x']
      split_ifs with hle
      · exfalso; simp [m] at hle; omega
      · have hEq : (⟨j.1 + (m - (i.1 + 1)), by omega⟩ : Fin (k + 1)) = Fin.last k := by
          apply Fin.ext; simp [m]; omega
        rw [hEq]; exact hxk
    · intro t
      dsimp [x', y']
      split_ifs with ht1
      · exact hM₂_arc ⟨t.1, by omega⟩
      · exact hM₂_arc ⟨j.1 + (t.1 - (i.1 + 1)), by omega⟩
    · intro t
      dsimp [x', y']
      split_ifs with h1 h2 h3
      · exact hM₁_arc ⟨t.1, by omega⟩
      · exfalso; omega
      · have hteq : t.1 = i.1 := by omega
        have hEq1 : (⟨j.1 + (t.1 + 1 - (i.1 + 1)), by omega⟩ : Fin (k + 1)) = j := by
          apply Fin.ext; simp [hteq]
        have hEq2 : (⟨t.1, by omega⟩ : Fin k) = i := by apply Fin.ext; exact hteq
        rw [hEq1, hEq2]; exact hInd
      · have hEq : (⟨j.1 + (t.1 + 1 - (i.1 + 1)), by omega⟩ : Fin (k + 1)) =
            (⟨j.1 + (t.1 - (i.1 + 1)), by omega⟩ : Fin k).succ := by
          apply Fin.ext; simp; omega
        rw [hEq]; exact hM₁_arc ⟨j.1 + (t.1 - (i.1 + 1)), by omega⟩
  -- 4. No forward M₂-chords: `i.1 < j.1`
  have hno_chord2 : ∀ (i : Fin (k + 1)) (j : Fin k), i.1 < j.1 →
      ¬ M₂.Indep (insert (x i) (I.erase (y j))) := by
    intro i j hij hInd
    let m := k + i.1 - j.1
    have hmk : m < k := by omega
    let x' : Fin (m + 1) → E := fun t =>
      if h : t.1 ≤ i.1 then x ⟨t.1, by omega⟩ else x ⟨j.1 + (t.1 - i.1), by omega⟩
    let y' : Fin m → E := fun t =>
      if h : t.1 < i.1 then y ⟨t.1, by omega⟩ else y ⟨j.1 + (t.1 - i.1), by omega⟩
    refine hmin m hmk ⟨x', y', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t; dsimp [x']; split_ifs <;> exact hxnot _
    · intro t; dsimp [y']; split_ifs <;> exact hyin _
    · exact hx0
    · dsimp [x']
      split_ifs with hle
      · exfalso; simp [m] at hle; omega
      · have hEq : (⟨j.1 + (m - i.1), by omega⟩ : Fin (k + 1)) = Fin.last k := by
          apply Fin.ext; simp [m]; omega
        rw [hEq]; exact hxk
    · intro t
      dsimp [x', y']
      split_ifs with h1 h2 h3
      · exact hM₂_arc ⟨t.1, by omega⟩
      · have hteq : t.1 = i.1 := by omega
        have hEq1 : (⟨t.1, by omega⟩ : Fin (k + 1)) = i := by apply Fin.ext; exact hteq
        have hEq2 : (⟨j.1 + (t.1 - i.1), by omega⟩ : Fin k) = j := by
          apply Fin.ext; simp [hteq]
        rw [hEq1, hEq2]; exact hInd
      · exfalso; omega
      · exact hM₂_arc ⟨j.1 + (t.1 - i.1), by omega⟩
    · intro t
      dsimp [x', y']
      split_ifs with h1 h2 h3
      · exact hM₁_arc ⟨t.1, by omega⟩
      · exfalso; omega
      · exfalso; omega
      · have hEq : (⟨j.1 + (t.1 + 1 - i.1), by omega⟩ : Fin (k + 1)) =
            (⟨j.1 + (t.1 - i.1), by omega⟩ : Fin k).succ := by
          apply Fin.ext; simp; omega
        rw [hEq]; exact hM₁_arc ⟨j.1 + (t.1 - i.1), by omega⟩
  -- 5. Injectivity of `x` and `y`
  have hx_lt_ne : ∀ i j : Fin (k + 1), i.1 < j.1 → x i ≠ x j := by
    intro i j hlt heq
    by_cases hjk : j.1 = k
    · have hjeq : j = Fin.last k := Fin.ext hjk
      exact hno_early2 i (by omega) (heq ▸ hjeq ▸ hxk)
    · have h2 : M₂.Indep (insert (x i) (I.erase (y ⟨j.1, by omega⟩))) := by
        rw [heq]; exact hM₂_arc ⟨j.1, by omega⟩
      exact hno_chord2 i ⟨j.1, by omega⟩ hlt h2
  have hx_inj : Function.Injective x := by
    intro i j heq
    rcases lt_trichotomy i.1 j.1 with hlt | hval | hlt
    · exact (hx_lt_ne i j hlt heq).elim
    · exact Fin.ext hval
    · exact (hx_lt_ne j i hlt heq.symm).elim
  have hy_lt_ne : ∀ i j : Fin k, i.1 < j.1 → y i ≠ y j := by
    intro i j hlt heq
    have h1 : M₁.Indep (insert (x j.succ) (I.erase (y i))) := by
      rw [heq]; exact hM₁_arc j
    exact hno_chord1 i j.succ (by simp; omega) h1
  have hy_inj : Function.Injective y := by
    intro i j heq
    rcases lt_trichotomy i.1 j.1 with hlt | hval | hlt
    · exact (hy_lt_ne i j hlt heq).elim
    · exact Fin.ext hval
    · exact (hy_lt_ne j i hlt heq.symm).elim
  -- 6. Construct `I' = symmDiff I (V(P)) = (I \ Y) ∪ X` and verify independence in both matroids!
  let X : Finset E := Finset.univ.image x
  let Y : Finset E := Finset.univ.image y
  let I' : Finset E := symmDiff I (X ∪ Y)
  have hI'_eq : I' = (I \ Y) ∪ X := by
    ext e
    simp only [I', Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff, X, Y,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨heI, hnot⟩ | ⟨⟨i, rfl⟩ | ⟨i, rfl⟩, henot⟩)
      · exact Or.inl ⟨heI, fun h => hnot (Or.inr h)⟩
      · exact Or.inr ⟨i, rfl⟩
      · exact (henot (hyin i)).elim
    · rintro (⟨heI, hnotY⟩ | ⟨i, rfl⟩)
      · refine Or.inl ⟨heI, ?_⟩
        rintro (⟨i, rfl⟩ | hY)
        · exact hxnot i heI
        · exact hnotY hY
      · exact Or.inr ⟨Or.inl ⟨i, rfl⟩, hxnot i⟩
  -- M₁ independence via `indep_swap_of_triangular` on `(x ∘ Fin.succ, y)` + `x 0`
  have hI'_M₁ : M₁.Indep I' := by
    let a₁ : Fin k → E := fun i => x i.succ
    obtain ⟨hmid, hcl⟩ := M₁.indep_swap_of_triangular k I a₁ y hI₁
      (fun _ _ h => Fin.succ_injective _ (hx_inj h))
      hy_inj
      (fun i => hxnot i.succ)
      hyin
      (fun i => hno_early1 i.succ (Fin.succ_pos i))
      hM₁_arc
      (fun i j hij => hno_chord1 i j.succ (by simp; exact hij))
    let Imid := (I \ Y) ∪ Finset.univ.image a₁
    have hx0_not_mid : x 0 ∉ Imid := by
      simp only [Imid, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
        true_and, a₁, not_or]
      refine ⟨fun h => hxnot 0 h.1, ?_⟩
      rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i (hx_inj hi)
    have hx0_not_cl : x 0 ∉ M₁.closure Imid := by
      rw [hcl, M₁.mem_closure_iff_of_indep hI₁ (hxnot 0)]
      exact not_not.mpr hx0
    have hInd_ins : M₁.Indep (insert (x 0) Imid) := by
      by_contra hdep
      exact hx0_not_cl ((M₁.mem_closure_iff_of_indep hmid hx0_not_mid).mpr hdep)
    have hEq_ins : insert (x 0) Imid = I' := by
      rw [hI'_eq]
      ext e
      simp only [Imid, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
        Finset.mem_univ, true_and, X, a₁]
      constructor
      · rintro (rfl | h | ⟨i, rfl⟩)
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨i.succ, rfl⟩
      · rintro (h | ⟨i, rfl⟩)
        · exact Or.inr (Or.inl h)
        · refine Fin.cases (Or.inl rfl) (fun j => Or.inr (Or.inr ⟨j, rfl⟩)) i
    exact hEq_ins ▸ hInd_ins
  -- M₂ independence via `indep_swap_of_triangular` on reversed `(x ∘ castSucc ∘ rev, y ∘ rev)` + `x (Fin.last k)`
  have hI'_M₂ : M₂.Indep I' := by
    let a₂ : Fin k → E := fun i => x i.rev.castSucc
    let b₂ : Fin k → E := fun i => y i.rev
    have ha₂_inj : Function.Injective a₂ := fun i j h =>
      Fin.rev_injective (Fin.castSucc_injective _ (hx_inj h))
    have hb₂_inj : Function.Injective b₂ := fun i j h => Fin.rev_injective (hy_inj h)
    obtain ⟨hmid, hcl⟩ := M₂.indep_swap_of_triangular k I a₂ b₂ hI₂
      ha₂_inj hb₂_inj
      (fun i => hxnot i.rev.castSucc)
      (fun i => hyin i.rev)
      (fun i => hno_early2 i.rev.castSucc i.rev.2)
      (fun i => hM₂_arc i.rev)
      (fun i j hij => by
        have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
        exact hno_chord2 j.rev.castSucc i.rev hrev)
    let Imid := (I \ Finset.univ.image b₂) ∪ Finset.univ.image a₂
    have hxk_not_mid : x (Fin.last k) ∉ Imid := by
      simp only [Imid, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
        true_and, a₂, not_or]
      refine ⟨fun h => hxnot (Fin.last k) h.1, ?_⟩
      rintro ⟨i, hi⟩
      have hcast := hx_inj hi
      exact (Fin.castSucc_lt_last i.rev).ne hcast
    have hxk_not_cl : x (Fin.last k) ∉ M₂.closure Imid := by
      rw [hcl, M₂.mem_closure_iff_of_indep hI₂ (hxnot (Fin.last k))]
      exact not_not.mpr hxk
    have hInd_ins : M₂.Indep (insert (x (Fin.last k)) Imid) := by
      by_contra hdep
      exact hxk_not_cl ((M₂.mem_closure_iff_of_indep hmid hxk_not_mid).mpr hdep)
    have hEq_ins : insert (x (Fin.last k)) Imid = I' := by
      rw [hI'_eq]
      have hYeq : Finset.univ.image b₂ = Y := by
        ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and, b₂, Y]
        exact ⟨fun ⟨i, hi⟩ => ⟨i.rev, hi⟩, fun ⟨i, hi⟩ => ⟨i.rev, by simpa using hi⟩⟩
      ext e
      simp only [Imid, hYeq, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_image, Finset.mem_univ, true_and, X, a₂]
      constructor
      · rintro (rfl | h | ⟨i, rfl⟩)
        · exact Or.inr ⟨Fin.last k, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨i.rev.castSucc, rfl⟩
      · rintro (h | ⟨i, rfl⟩)
        · exact Or.inr (Or.inl h)
        · refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr (Or.inr ⟨j.rev, by simp⟩)) i
    exact hEq_ins ▸ hInd_ins
  -- Cardinality `I'.card = I.card + 1`
  have hYsub : Y ⊆ I := by
    intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact hyin i
  have hdisj : Disjoint (I \ Y) X := by
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    rcases Finset.mem_image.mp he2 with ⟨i, _, rfl⟩
    exact hxnot i (Finset.mem_sdiff.mp he1).1
  have hcard : I'.card = I.card + 1 := by
    rw [hI'_eq, Finset.card_union_of_disjoint hdisj]
    have hXcard : X.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
    have hYcard : Y.card = k := by
      rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
    have hsdiff : (I \ Y).card + Y.card = I.card := Finset.card_sdiff_add_card_eq_card hYsub
    omega
  exact ⟨I', hI'_M₁, hI'_M₂, hcard⟩

/-- **Edmonds's Matroid Intersection Theorem (1970):**
For any two finite matroids `M₁, M₂` on `E`, there exist a common independent set `I` and a
bipartition `(A, E \ A)` with exact equality `|I| = r₁(A) + r₂(E \ A)`. -/
theorem edmonds_matroid_intersection (M₁ M₂ : FinMatroid E) :
    ∃ I A : Finset E,
      M₁.Indep I ∧ M₂.Indep I ∧ I.card = M₁.rank A + M₂.rank (Finset.univ \ A) := by
  let ℱ : Finset (Finset E) := Finset.univ.filter fun I => M₁.Indep I ∧ M₂.Indep I
  have hne : ℱ.Nonempty := ⟨∅, by simp [ℱ, M₁.indep_empty, M₂.indep_empty]⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image ℱ Finset.card hne
  simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and] at hI
  have hno : ∀ k : ℕ, ¬ HasAltPath M₁ M₂ I k := by
    intro k hk
    obtain ⟨I', hI'₁, hI'₂, hcard⟩ := exists_augment_of_hasAltPath M₁ M₂ hI.1 hI.2 ⟨k, hk⟩
    have hmem : I' ∈ ℱ := by simp [ℱ, hI'₁, hI'₂]
    have hle := hmax I' hmem
    omega
  obtain ⟨A, hA⟩ := card_eq_rank_add_rank_of_no_augPath M₁ M₂ hI.1 hI.2 hno
  exact ⟨I, A, hI.1, hI.2, hA⟩

/-- Maximum cardinality of a common independent set of `M₁` and `M₂`. -/
noncomputable def maxCommonIndep (M₁ M₂ : FinMatroid E) : ℕ :=
  (Finset.univ.filter fun I : Finset E => M₁.Indep I ∧ M₂.Indep I).sup Finset.card

/-- Minimum rank-cover value `min_{A ⊆ E} (r₁(A) + r₂(E \ A))`. -/
noncomputable def minRankCover (M₁ M₂ : FinMatroid E) : ℕ :=
  Finset.univ.inf' (⟨∅, Finset.mem_univ ∅⟩) fun A : Finset E =>
    M₁.rank A + M₂.rank (Finset.univ \ A)

/-- **Exact Min-Max Matroid Intersection Formula:** `maxCommonIndep M₁ M₂ = minRankCover M₁ M₂`. -/
theorem edmonds_matroid_intersection_minmax (M₁ M₂ : FinMatroid E) :
    maxCommonIndep M₁ M₂ = minRankCover M₁ M₂ := by
  obtain ⟨I, A, hI₁, hI₂, hEq⟩ := edmonds_matroid_intersection M₁ M₂
  apply le_antisymm
  · refine Finset.sup_le fun J hJ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    refine Finset.le_inf' _ _ fun B _ => ?_
    exact matroid_intersection_weak_duality M₁ M₂ hJ.1 hJ.2 B
  · have h1 : minRankCover M₁ M₂ ≤ M₁.rank A + M₂.rank (Finset.univ \ A) :=
      Finset.inf'_le (f := fun B : Finset E => M₁.rank B + M₂.rank (Finset.univ \ B)) (Finset.mem_univ A)
    have h2 : I.card ≤ maxCommonIndep M₁ M₂ :=
      Finset.le_sup (f := Finset.card) (by simp [hI₁, hI₂])
    omega

/-! ### Immediate Classical Corollaries of Edmonds's Matroid Intersection Theorem -/

/-- **König's Bipartite Matching Theorem** deduced directly from `edmonds_matroid_intersection`
applied to two unit-capacity partition matroids on an arbitrary finite bipartite multigraph. -/
theorem konig_bipartite_matching_of_matroid_intersection
    {L R B : Type*} [DecidableEq L] [DecidableEq R] [Fintype B] [DecidableEq B]
    (left : B → L) (right : B → R) :
    ∃ (M : Finset B) (CL : Finset L) (CR : Finset R),
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, left e₁ = left e₂ → e₁ = e₂) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, right e₁ = right e₂ → e₁ = e₂) ∧
      (∀ e : B, left e ∈ CL ∨ right e ∈ CR) ∧
      M.card = CL.card + CR.card := by
  let M₁ := partitionMatroid left (fun _ => 1)
  let M₂ := partitionMatroid right (fun _ => 1)
  obtain ⟨M, A, hM₁, hM₂, hEq⟩ := edmonds_matroid_intersection M₁ M₂
  let CL : Finset L := A.image left
  let CR : Finset R := (Finset.univ \ A).image right
  have hrank1 : M₁.rank A = CL.card := by
    rw [partitionMatroid_rank]
    have hterm : ∀ c ∈ A.image left, min 1 (A.filter fun e => left e = c).card = 1 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨e, heA, rfl⟩
      have hpos : 0 < (A.filter fun x => left x = left e).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heA, rfl⟩⟩
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
  have hrank2 : M₂.rank (Finset.univ \ A) = CR.card := by
    rw [partitionMatroid_rank]
    have hterm : ∀ c ∈ (Finset.univ \ A).image right,
        min 1 ((Finset.univ \ A).filter fun e => right e = c).card = 1 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨e, heA, rfl⟩
      have hpos : 0 < ((Finset.univ \ A).filter fun x => right x = right e).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heA, rfl⟩⟩
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
  refine ⟨M, CL, CR, ?_, ?_, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hl
    have hle : (M.filter fun x => left x = left e₁).card ≤ 1 := hM₁ (left e₁)
    by_contra hne
    have h2 : 2 ≤ (M.filter fun x => left x = left e₁).card := by
      have hsub : ({e₁, e₂} : Finset B) ⊆ M.filter (fun x => left x = left e₁) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_filter.mpr ⟨he₁, rfl⟩
        · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_filter.mpr ⟨he₂, hl.symm⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this
      exact this
    omega
  · intro e₁ he₁ e₂ he₂ hr
    have hle : (M.filter fun x => right x = right e₁).card ≤ 1 := hM₂ (right e₁)
    by_contra hne
    have h2 : 2 ≤ (M.filter fun x => right x = right e₁).card := by
      have hsub : ({e₁, e₂} : Finset B) ⊆ M.filter (fun x => right x = right e₁) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_filter.mpr ⟨he₁, rfl⟩
        · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_filter.mpr ⟨he₂, hr.symm⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this
      exact this
    omega
  · intro e
    by_cases he : e ∈ A
    · exact Or.inl (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩, rfl⟩)
  · rw [hEq, hrank1, hrank2]

/-- **Spanning Out-Arborescence Characterization via Matroid Intersection:**
A directed multigraph `H` has a spanning out-arborescence rooted at `r` iff every nonempty vertex
set `W` avoiding `r` has an entering arc. Proved directly by intersecting the graphic matroid
`graphicMatroid H` with the in-degree partition matroid at `r`. -/
theorem spanning_arborescence_iff_of_matroid_intersection
    {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    (H : DATG.Core.CutFlow.MultiDigraph V B) (r : V) :
    (∃ T : Finset B, DATG.Core.CutFlow.IsSpanningOutArb H r T) ↔
      ∀ W : Finset V, W.Nonempty → r ∉ W → (DATG.Core.CutFlow.inArcs H W).Nonempty := by
  constructor
  · rintro ⟨T, hT⟩ W hW hr
    obtain ⟨b, hb⟩ := DATG.Core.CutFlow.isSpanningOutArb_enters_cut hT hW hr
    exact ⟨b, (Finset.mem_inter.mp hb).2⟩
  · intro hcut
    let M₁ := graphicMatroid H
    let M₂ := partitionMatroid H.tgt (fun v => if v = r then 0 else 1)
    obtain ⟨T, A, hT₁, hT₂, hEq⟩ := edmonds_matroid_intersection M₁ M₂
    have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    -- Bound `M₁.rank A + M₂.rank (univ \ A) ≥ |V| - 1`
    have hbound : Fintype.card V - 1 ≤ M₁.rank A + M₂.rank (Finset.univ \ A) := by
      dsimp only [M₁, M₂]
      rw [graphicMatroid_rank, partitionMatroid_rank]
      let Cr := undirComp H A r
      let others := (undirComps H A).erase Cr
      have hCr_mem : Cr ∈ undirComps H A := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
      have hothers_card : others.card + 1 = numComps H A := Finset.card_erase_add_one hCr_mem
      have hcomp_pos : 1 ≤ numComps H A := by omega
      have hcomp_le : numComps H A ≤ Fintype.card V := numComps_le_card_V H A
      -- Each component `C ∈ others` is nonempty and avoids `r`, so has an incoming arc outside `A`.
      have hpick : ∀ C ∈ others, ∃ v ∈ C, v ≠ r ∧ ∃ b ∈ Finset.univ \ A, H.tgt b = v := by
        intro C hC
        have hC_er := Finset.mem_erase.mp hC
        rcases Finset.mem_image.mp hC_er.2 with ⟨w, _, rfl⟩
        have hne : (undirComp H A w).Nonempty := ⟨w, self_mem_undirComp H A w⟩
        have hr_not : r ∉ undirComp H A w := by
          intro hrC
          exact hC_er.1 (undirComp_eq_of_reach (mem_undirComp.mp hrC))
        obtain ⟨b, hb⟩ := hcut (undirComp H A w) hne hr_not
        rw [DATG.Core.CutFlow.mem_inArcs] at hb
        have hbnotA : b ∉ A := by
          intro hbA
          have hreach_st : UndirReach H A (H.tgt b) (H.src b) :=
            Relation.ReflTransGen.single ⟨b, hbA, Or.inr ⟨rfl, rfl⟩⟩
          exact hb.1 (mem_undirComp.mpr ((mem_undirComp.mp hb.2).trans hreach_st))
        exact ⟨H.tgt b, hb.2, fun htr => hr_not (htr ▸ hb.2),
          b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbnotA⟩, rfl⟩
      -- Count distinct targets in `(univ \ A).image H.tgt` with `v ≠ r`
      let S := (Finset.univ \ A).image H.tgt
      let S_ne := S.filter (fun v => v ≠ r)
      have hsum_ge : S_ne.card ≤
          ∑ c ∈ (Finset.univ \ A).image H.tgt,
            min (if c = r then 0 else 1) ((Finset.univ \ A).filter fun e => H.tgt e = c).card := by
        have hle1 : S_ne.card = ∑ c ∈ S_ne, (1 : ℕ) := by simp
        rw [hle1]
        calc ∑ c ∈ S_ne, (1 : ℕ)
            ≤ ∑ c ∈ S_ne, min (if c = r then 0 else 1)
                ((Finset.univ \ A).filter fun e => H.tgt e = c).card := by
              refine Finset.sum_le_sum fun c hc => ?_
              have hcS := (Finset.mem_filter.mp hc).1
              have hcr := (Finset.mem_filter.mp hc).2
              rcases Finset.mem_image.mp hcS with ⟨b, hb, rfl⟩
              have hpos : 1 ≤ ((Finset.univ \ A).filter fun e => H.tgt e = H.tgt b).card :=
                Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
              simp [hcr, hpos]
          _ ≤ ∑ c ∈ S, min (if c = r then 0 else 1)
                ((Finset.univ \ A).filter fun e => H.tgt e = c).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
      have hcard_S_ne : others.card ≤ S_ne.card := by
        -- Map each `C ∈ others` to a chosen witness `v ∈ C ∩ S_ne`; injective since components are disjoint!
        have hex : ∀ C : Finset V, C ∈ others → ∃ v ∈ C, v ∈ S_ne := by
          intro C hC
          obtain ⟨v, hvC, hvr, b, hb, hbv⟩ := hpick C hC
          exact ⟨v, hvC, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, hb, hbv⟩, hvr⟩⟩
        let g : Finset V → V := fun C =>
          if h : C ∈ others then Classical.choose (hex C h) else r
        have hg_mem : ∀ C ∈ others, g C ∈ S_ne := fun C hC => by
          simp only [g, hC, ↓reduceDIte]; exact (Classical.choose_spec (hex C hC)).2
        have hg_inC : ∀ C ∈ others, g C ∈ C := fun C hC => by
          simp only [g, hC, ↓reduceDIte]; exact (Classical.choose_spec (hex C hC)).1
        have hg_inj : Set.InjOn g others := by
          intro C₁ hC₁ C₂ hC₂ heq
          have hv1 : g C₁ ∈ C₁ := hg_inC C₁ hC₁
          have hv2 : g C₁ ∈ C₂ := heq ▸ hg_inC C₂ hC₂
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hC₁) with ⟨w₁, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hC₂) with ⟨w₂, _, rfl⟩
          have hr1 : UndirReach H A w₁ (g (undirComp H A w₁)) := mem_undirComp.mp hv1
          have hr2 : UndirReach H A w₂ (g (undirComp H A w₁)) := mem_undirComp.mp hv2
          exact undirComp_eq_of_reach (hr1.trans (undirReach_symm hr2))
        calc others.card = (others.image g).card := (Finset.card_image_of_injOn hg_inj).symm
          _ ≤ S_ne.card := Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)
      omega
    -- Also `T.card ≤ |V| - 1` since `T` is a forest and `V` is nonempty (`numComps ≥ 1`)
    have hT_le : T.card ≤ Fintype.card V - 1 := by
      have hfeq := (isForest_iff_card_add_numComps H T).mp hT₁
      have hnc : 1 ≤ numComps H T :=
        Finset.card_pos.mpr ⟨undirComp H T r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
      omega
    have hTcard : T.card + 1 = Fintype.card V := by omega
    -- Show every vertex is reachable from `r` via `T`!
    refine ⟨T, ?_, hTcard⟩
    let Reach := Finset.univ.filter (DATG.Core.CutFlow.ArbReach H T r)
    by_contra hnot_all
    push Not at hnot_all
    obtain ⟨v₀, hv₀⟩ := hnot_all
    let W := Finset.univ \ Reach
    have hWne : W.Nonempty := ⟨v₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, by simp [Reach, hv₀]⟩⟩
    have hrW : r ∉ W := by
      simp only [W, Reach, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
        not_not]
      exact Relation.ReflTransGen.refl
    -- Every `v ≠ r` has in-degree EXACTLY `1` in `T`, and `r` has in-degree `0`!
    have hindeg_le : ∀ v : V, (T.filter fun b => H.tgt b = v).card ≤ if v = r then 0 else 1 := hT₂
    have hsum_deg : ∑ v : V, (T.filter fun b => H.tgt b = v).card = T.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext b; simp
      · intro v₁ _ v₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hsum_cap : ∑ v : V, (if v = r then 0 else 1 : ℕ) = Fintype.card V - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hrest : ∑ v ∈ Finset.univ.erase r, (if v = r then 0 else 1 : ℕ) =
          (Finset.univ.erase r).card := by
        trans ∑ _v ∈ Finset.univ.erase r, (1 : ℕ)
        · exact Finset.sum_congr rfl fun v hv => by simp [Finset.ne_of_mem_erase hv]
        · simp
      have her := Finset.card_erase_add_one (Finset.mem_univ r)
      rw [Finset.card_univ] at her
      simp only [↓reduceIte, zero_add, hrest]
      omega
    have hindeg_eq : ∀ v : V, (T.filter fun b => H.tgt b = v).card = if v = r then 0 else 1 := by
      intro v
      by_contra hne
      have hlt : (T.filter fun b => H.tgt b = v).card < if v = r then 0 else 1 :=
        lt_of_le_of_ne (hindeg_le v) hne
      have hsum_lt : ∑ u : V, (T.filter fun b => H.tgt b = u).card <
          ∑ u : V, (if u = r then 0 else 1 : ℕ) :=
        Finset.sum_lt_sum (fun u _ => hindeg_le u) ⟨v, Finset.mem_univ v, hlt⟩
      omega
    -- Every `b ∈ T` with `H.tgt b ∈ W` must also have `H.src b ∈ W`!
    let TW := T.filter fun b => H.tgt b ∈ W
    have hTW_card : TW.card = W.card := by
      have hEq : TW = W.biUnion (fun v => T.filter fun b => H.tgt b = v) := by
        ext b
        simp only [TW, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨h1, h2⟩ => ⟨H.tgt b, h2, h1, rfl⟩, fun ⟨_, hv, h1, h2⟩ => ⟨h1, h2 ▸ hv⟩⟩
      rw [hEq, Finset.card_biUnion]
      · have hterm : ∀ v ∈ W, (T.filter fun b => H.tgt b = v).card = 1 := by
          intro v hv
          have hvr : v ≠ r := fun h => hrW (h ▸ hv)
          rw [hindeg_eq v]
          simp [hvr]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
      · intro v₁ _ v₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hTW_src : ∀ b ∈ TW, H.src b ∈ W := by
      intro b hb
      have hbT := (Finset.mem_filter.mp hb).1
      have hbt := (Finset.mem_filter.mp hb).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hsrcR => ?_⟩
      have hr_src : DATG.Core.CutFlow.ArbReach H T r (H.src b) := (Finset.mem_filter.mp hsrcR).2
      have hr_tgt : DATG.Core.CutFlow.ArbReach H T r (H.tgt b) :=
        hr_src.tail ⟨b, hbT, rfl, rfl⟩
      exact (Finset.mem_sdiff.mp hbt).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_tgt⟩)
    -- Every vertex outside `W` is an isolated singleton component in `TW`, plus ≥ 1 component inside `W`!
    have hTW_forest : IsForest H TW :=
      (graphicMatroid H).indep_subset (Finset.filter_subset _ T) hT₁
    have hTW_eq := (isForest_iff_card_add_numComps H TW).mp hTW_forest
    have hiso : ∀ u ∉ W, undirComp H TW u = {u} := by
      intro u hu
      ext x
      simp only [mem_undirComp, Finset.mem_singleton]
      constructor
      · intro h
        cases h using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ =>
          rcases hstep with ⟨b, hbTW, ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · exact (hu (h1 ▸ hTW_src b hbTW)).elim
          · exact (hu (h2 ▸ (Finset.mem_filter.mp hbTW).2)).elim
      · rintro rfl; exact undirReach_refl H TW x
    -- Count components of `TW`: `{u}` for each `u ∈ Reach` plus `undirComp H TW v₀` (subset of `W`)!
    have hnc_ge : Reach.card + 1 ≤ numComps H TW := by
      let C_reach := Reach.image (fun u => ({u} : Finset V))
      let C₀ := undirComp H TW v₀
      have hv0W : v₀ ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, by simp [Reach, hv₀]⟩
      have hC0_not : C₀ ∉ C_reach := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨u, huR, huEq⟩
        have hv0_in : v₀ ∈ ({u} : Finset V) := huEq ▸ self_mem_undirComp H TW v₀
        rw [Finset.mem_singleton.mp hv0_in] at hv0W
        exact (Finset.mem_sdiff.mp hv0W).2 huR
      have hsub : insert C₀ C_reach ⊆ undirComps H TW := by
        intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hCr
        · exact Finset.mem_image.mpr ⟨v₀, Finset.mem_univ v₀, rfl⟩
        · rcases Finset.mem_image.mp hCr with ⟨u, huR, rfl⟩
          have huW : u ∉ W := fun h => (Finset.mem_sdiff.mp h).2 huR
          exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hiso u huW⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hC0_not,
        Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)] at hcard_le
      exact hcard_le
    have hWR : W.card + Reach.card = Fintype.card V := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Reach)
      simpa [W, Finset.card_univ] using this
    omega

/-- **Rado's Transversal Theorem (1942)** deduced directly from `edmonds_matroid_intersection`:
A finite family `S : ι → Finset E` admits an `M`-independent transversal (injective selector
`f : ι → E` with `f i ∈ S i` and `M.Indep (univ.image f)`) iff `|J| ≤ M.rank (⋃_{i ∈ J} S i)`
for every `J ⊆ ι`. -/
theorem rado_transversal_iff_of_matroid_intersection
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : FinMatroid E) (S : ι → Finset E) :
    (∃ f : ι → E, (∀ i, f i ∈ S i) ∧ Function.Injective f ∧ M.Indep (Finset.univ.image f)) ↔
      ∀ J : Finset ι, J.card ≤ M.rank (J.biUnion S) := by
  constructor
  · rintro ⟨f, hfS, hfinj, hfind⟩ J
    have hsub : J.image f ⊆ J.biUnion S := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, hiJ, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨i, hiJ, hfS i⟩
    have hind : M.Indep (J.image f) :=
      M.indep_subset (Finset.image_subset_image (Finset.subset_univ J)) hfind
    have hcard : (J.image f).card = J.card := Finset.card_image_of_injective J hfinj
    exact hcard ▸ M.card_le_rank hsub hind
  · intro hrado
    let P := {p : ι × E // p.2 ∈ S p.1}
    let π₁ : P → ι := fun p => p.1.1
    let π₂ : P → E := fun p => p.1.2
    let M₁ : FinMatroid P := partitionMatroid π₁ (fun _ => 1)
    let M₂ : FinMatroid P := FinMatroid.ofRank
      (fun T => M.rank (T.image π₂))
      (by simp)
      (fun _ _ hAB => M.rank_mono (Finset.image_subset_image hAB))
      (fun T p => by rw [Finset.image_insert]; exact M.rank_insert_le _ _)
      (fun A B => by
        have h1 : M.rank ((A ∩ B).image π₂) ≤ M.rank (A.image π₂ ∩ B.image π₂) :=
          M.rank_mono (Finset.image_inter_subset π₂ A B)
        have h2 : (A ∪ B).image π₂ = A.image π₂ ∪ B.image π₂ := Finset.image_union _ _
        have hsub := M.rank_submodular (A.image π₂) (B.image π₂)
        rw [h2]; omega)
    have hM₂_rank : ∀ T : Finset P, M₂.rank T = M.rank (T.image π₂) := fun T => by
      dsimp only [M₂]; apply FinMatroid.ofRank_rank
    obtain ⟨I, A, hI₁, hI₂, hEq⟩ := edmonds_matroid_intersection M₁ M₂
    let J₁ : Finset ι := A.image π₁
    let J : Finset ι := Finset.univ \ J₁
    have hrank1 : M₁.rank A = J₁.card := by
      dsimp only [M₁]
      rw [partitionMatroid_rank]
      have hterm : ∀ c ∈ A.image π₁, min 1 (A.filter fun p => π₁ p = c).card = 1 := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨p, hpA, rfl⟩
        have hpos : 0 < (A.filter fun q => π₁ q = π₁ p).card :=
          Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpA, rfl⟩⟩
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
    have hsub_biUnion : J.biUnion S ⊆ (Finset.univ \ A).image π₂ := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, hiJ, heS⟩
      let p : P := ⟨(i, e), heS⟩
      have hp_notA : p ∉ A := by
        intro hpA
        exact (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_image.mpr ⟨p, hpA, rfl⟩)
      exact Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp_notA⟩, rfl⟩
    have hrank2 : J.card ≤ M₂.rank (Finset.univ \ A) := by
      rw [hM₂_rank]
      exact (hrado J).trans (M.rank_mono hsub_biUnion)
    have hJsum : J.card + J₁.card = Fintype.card ι := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J₁)
      simpa [J, Finset.card_univ] using this
    have hI_ge : Fintype.card ι ≤ I.card := by omega
    have hI_fib_le : ∀ i : ι, (I.filter fun p => π₁ p = i).card ≤ 1 := hI₁
    have hI_sum : ∑ i : ι, (I.filter fun p => π₁ p = i).card = I.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hI_le : I.card ≤ Fintype.card ι := by
      calc I.card = ∑ i : ι, (I.filter fun p => π₁ p = i).card := hI_sum.symm
        _ ≤ ∑ _i : ι, (1 : ℕ) := Finset.sum_le_sum fun i _ => hI_fib_le i
        _ = Fintype.card ι := by simp
    have hI_card : I.card = Fintype.card ι := le_antisymm hI_le hI_ge
    have hI_fib_eq : ∀ i : ι, (I.filter fun p => π₁ p = i).card = 1 := by
      intro i
      by_contra hne
      have hlt : (I.filter fun p => π₁ p = i).card < 1 := lt_of_le_of_ne (hI_fib_le i) hne
      have hsum_lt : ∑ j : ι, (I.filter fun p => π₁ p = j).card < ∑ _j : ι, (1 : ℕ) :=
        Finset.sum_lt_sum (fun j _ => hI_fib_le j) ⟨i, Finset.mem_univ i, hlt⟩
      simp at hsum_lt
      omega
    have hex_p : ∀ i : ι, ∃ p ∈ I, π₁ p = i := fun i => by
      have hpos : 0 < (I.filter fun p => π₁ p = i).card := by rw [hI_fib_eq i]; omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    choose g hgI hg1 using hex_p
    let f : ι → E := fun i => π₂ (g i)
    have hfS : ∀ i, f i ∈ S i := fun i => by
      have h := (g i).2
      have h1 : (g i).1.1 = i := hg1 i
      simpa [f, π₂, h1] using h
    have himg_eq : I.image π₂ = Finset.univ.image f := by
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨p, hpI, rfl⟩
        have hpeq : p = g (π₁ p) := by
          have hcard1 := hI_fib_eq (π₁ p)
          have hmem1 : p ∈ I.filter fun q => π₁ q = π₁ p := Finset.mem_filter.mpr ⟨hpI, rfl⟩
          have hmem2 : g (π₁ p) ∈ I.filter fun q => π₁ q = π₁ p :=
            Finset.mem_filter.mpr ⟨hgI (π₁ p), hg1 (π₁ p)⟩
          exact Finset.card_le_one.mp (le_of_eq hcard1) p hmem1 (g (π₁ p)) hmem2
        exact ⟨π₁ p, congrArg π₂ hpeq.symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨g i, hgI i, rfl⟩
    have hM₂_eq : M.rank (Finset.univ.image f) = Fintype.card ι := by
      have hrankI : M.rank (I.image π₂) = I.card := hI₂
      rw [himg_eq, hI_card] at hrankI
      exact hrankI
    have hcard_f : (Finset.univ.image f).card = Fintype.card ι := by
      have h1 : M.rank (Finset.univ.image f) ≤ (Finset.univ.image f).card := M.rank_le_card _
      have h2 : (Finset.univ.image f).card ≤ Fintype.card ι := by
        simpa using Finset.card_image_le (f := f) (s := Finset.univ)
      omega
    have hfinj : Function.Injective f := by
      have hinjOn : Set.InjOn f (Finset.univ : Finset ι) :=
        Finset.injOn_of_card_image_eq (by simpa using hcard_f)
      exact fun i j hij => hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
    have hfind : M.Indep (Finset.univ.image f) :=
      M.rank_eq_card_iff_indep.mp (hM₂_eq.trans hcard_f.symm)
    exact ⟨f, hfS, hfinj, hfind⟩

end MatroidIntersection

/-! ## Section 3: Edmonds's Matroid Union, Covering, & Base-Packing Theorems (1965) -/

section SubmodInduction

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Rank function `r_f(S) = min_{A ⊆ S} (|S \ A| + f(A))` induced by any normalized monotone
submodular set function `f : Finset E → ℕ` (Lovász–Edmonds matroid induction). -/
noncomputable def submodInducedRank (f : Finset E → ℕ) (S : Finset E) : ℕ :=
  S.powerset.inf' ⟨∅, Finset.empty_mem_powerset S⟩ fun A => (S \ A).card + f A

omit [Fintype E] in
lemma submodInducedRank_le (f : Finset E → ℕ) {S A : Finset E} (hAS : A ⊆ S) :
    submodInducedRank f S ≤ (S \ A).card + f A :=
  Finset.inf'_le (f := fun B => (S \ B).card + f B) (Finset.mem_powerset.mpr hAS)

omit [Fintype E] in
lemma exists_eq_submodInducedRank (f : Finset E → ℕ) (S : Finset E) :
    ∃ A ⊆ S, submodInducedRank f S = (S \ A).card + f A := by
  obtain ⟨A, hA, hEq⟩ := Finset.exists_mem_eq_inf'
    (s := S.powerset) ⟨∅, Finset.empty_mem_powerset S⟩ (fun B => (S \ B).card + f B)
  exact ⟨A, Finset.mem_powerset.mp hA, hEq⟩

lemma card_sdiff_inter_add_union_eq {X Y A B : Finset E} (hAX : A ⊆ X) (hBY : B ⊆ Y) :
    ((X ∩ Y) \ (A ∩ B)).card + ((X ∪ Y) \ (A ∪ B)).card = (X \ A).card + (Y \ B).card := by
  have hcard : ∀ S : Finset E, S.card = ∑ e : E, if e ∈ S then (1 : ℕ) else 0 := fun S => by
    rw [← Finset.card_filter]; congr 1; ext e; simp
  rw [hcard, hcard, hcard, hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hx : e ∈ X <;> by_cases hy : e ∈ Y <;> by_cases ha : e ∈ A <;> by_cases hb : e ∈ B
  all_goals
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, hx, hy, ha, hb,
      and_true, and_false, or_true, or_false, not_true_eq_false, not_false_eq_true,
      ↓reduceIte]
  all_goals first | exact (hx (hAX ha)).elim | exact (hy (hBY hb)).elim

/-- **Lovász–Edmonds Induced Matroid** `ofSubmodFn`: any normalized monotone submodular function
`f : Finset E → ℕ` induces a `FinMatroid E` with rank `min_{A ⊆ S} (|S \ A| + f(A))` and
independent sets `{I | ∀ A ⊆ I, |A| ≤ f(A)}`. -/
noncomputable def FinMatroid.ofSubmodFn (f : Finset E → ℕ)
    (hf_empty : f ∅ = 0)
    (hf_mono : ∀ A B : Finset E, A ⊆ B → f A ≤ f B)
    (hf_submod : ∀ A B : Finset E, f (A ∩ B) + f (A ∪ B) ≤ f A + f B) :
    FinMatroid E :=
  FinMatroid.ofRank (submodInducedRank f)
    (by
      apply Nat.eq_zero_of_le_zero
      have := submodInducedRank_le f (S := ∅) (A := ∅) Subset.rfl
      simpa [hf_empty] using this)
    (by
      intro S T hST
      obtain ⟨A, hAT, hEq⟩ := exists_eq_submodInducedRank f T
      have h1 : submodInducedRank f S ≤ (S \ (A ∩ S)).card + f (A ∩ S) :=
        submodInducedRank_le f Finset.inter_subset_right
      have h2 : S \ (A ∩ S) ⊆ T \ A := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_inter] at hx
        exact Finset.mem_sdiff.mpr ⟨hST hx.1, fun hxA => hx.2 ⟨hxA, hx.1⟩⟩
      have h3 : (S \ (A ∩ S)).card ≤ (T \ A).card := Finset.card_le_card h2
      have h4 : f (A ∩ S) ≤ f A := hf_mono _ _ Finset.inter_subset_left
      omega)
    (by
      intro S e
      obtain ⟨A, hAS, hEq⟩ := exists_eq_submodInducedRank f S
      have h1 : submodInducedRank f (insert e S) ≤ ((insert e S) \ A).card + f A :=
        submodInducedRank_le f (hAS.trans (Finset.subset_insert e S))
      have h2 : (insert e S) \ A ⊆ insert e (S \ A) := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_insert] at hx
        rcases hx.1 with rfl | hxS
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxS, hx.2⟩)
      have h3 : ((insert e S) \ A).card ≤ (S \ A).card + 1 :=
        (Finset.card_le_card h2).trans (Finset.card_insert_le e (S \ A))
      omega)
    (by
      intro X Y
      obtain ⟨A, hAX, hEqX⟩ := exists_eq_submodInducedRank f X
      obtain ⟨B, hBY, hEqY⟩ := exists_eq_submodInducedRank f Y
      have h1 : submodInducedRank f (X ∩ Y) ≤ ((X ∩ Y) \ (A ∩ B)).card + f (A ∩ B) :=
        submodInducedRank_le f (Finset.inter_subset_inter hAX hBY)
      have h2 : submodInducedRank f (X ∪ Y) ≤ ((X ∪ Y) \ (A ∪ B)).card + f (A ∪ B) :=
        submodInducedRank_le f (Finset.union_subset_union hAX hBY)
      have hcard := card_sdiff_inter_add_union_eq hAX hBY
      have hsub := hf_submod A B
      omega)

theorem FinMatroid.ofSubmodFn_rank (f : Finset E → ℕ)
    {hf_empty : f ∅ = 0}
    {hf_mono : ∀ A B : Finset E, A ⊆ B → f A ≤ f B}
    {hf_submod : ∀ A B : Finset E, f (A ∩ B) + f (A ∪ B) ≤ f A + f B}
    (S : Finset E) :
    (FinMatroid.ofSubmodFn f hf_empty hf_mono hf_submod).rank S = submodInducedRank f S := by
  unfold FinMatroid.ofSubmodFn
  apply FinMatroid.ofRank_rank

theorem FinMatroid.ofSubmodFn_indep_iff (f : Finset E → ℕ)
    {hf_empty : f ∅ = 0}
    {hf_mono : ∀ A B : Finset E, A ⊆ B → f A ≤ f B}
    {hf_submod : ∀ A B : Finset E, f (A ∩ B) + f (A ∪ B) ≤ f A + f B}
    (I : Finset E) :
    (FinMatroid.ofSubmodFn f hf_empty hf_mono hf_submod).Indep I ↔
      ∀ A ⊆ I, A.card ≤ f A := by
  change submodInducedRank f I = I.card ↔ ∀ A ⊆ I, A.card ≤ f A
  have hle : submodInducedRank f I ≤ I.card := by
    have := submodInducedRank_le f (S := I) (A := ∅) (Finset.empty_subset I)
    simpa [hf_empty] using this
  constructor
  · intro hEq A hAI
    have h1 := submodInducedRank_le f hAI
    have h2 : (I \ A).card + A.card = I.card := Finset.card_sdiff_add_card_eq_card hAI
    omega
  · intro hall
    apply le_antisymm hle
    refine Finset.le_inf' _ _ fun A hA => ?_
    have hAI : A ⊆ I := Finset.mem_powerset.mp hA
    have h1 := hall A hAI
    have h2 : (I \ A).card + A.card = I.card := Finset.card_sdiff_add_card_eq_card hAI
    omega

end SubmodInduction

section MatroidUnion

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- `UnionIndep M I` means `I` is a union of independent sets `f i` from the matroids `M i`. -/
def UnionIndep (M : ι → FinMatroid E) (I : Finset E) : Prop :=
  ∃ f : ι → Finset E, (∀ i, (M i).Indep (f i)) ∧ I = Finset.univ.biUnion f

lemma unionIndep_iff_disjoint (M : ι → FinMatroid E) (I : Finset E) :
    UnionIndep M I ↔
      ∃ f : ι → Finset E, (∀ i, (M i).Indep (f i)) ∧
        Pairwise (fun i j => Disjoint (f i) (f j)) ∧
        I = Finset.univ.biUnion f := by
  constructor
  · rintro ⟨f, hfInd, rfl⟩
    have hex : ∀ e : E, e ∈ Finset.univ.biUnion f → ∃ i : ι, e ∈ f i := fun e he => by
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩; exact ⟨i, hei⟩
    let pick : E → Option ι := fun e =>
      if h : e ∈ Finset.univ.biUnion f then some (Classical.choose (hex e h)) else none
    let g : ι → Finset E := fun i => (f i).filter fun e => pick e = some i
    refine ⟨g, fun i => (M i).indep_subset (Finset.filter_subset _ _) (hfInd i), ?_, ?_⟩
    · intro i j hij
      refine Finset.disjoint_left.mpr fun e hei hej => ?_
      have h1 := (Finset.mem_filter.mp hei).2
      have h2 := (Finset.mem_filter.mp hej).2
      exact hij (Option.some.inj (h1.symm.trans h2))
    · ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, g, Finset.mem_filter]
      constructor
      · intro hmem
        have hU : e ∈ Finset.univ.biUnion f := Finset.mem_biUnion.mpr (by
          rcases hmem with ⟨i, hi⟩; exact ⟨i, Finset.mem_univ i, hi⟩)
        refine ⟨Classical.choose (hex e hU), Classical.choose_spec (hex e hU), ?_⟩
        simp only [pick, hU, ↓reduceDIte]
      · rintro ⟨i, hei, _⟩
        exact ⟨i, hei⟩
  · rintro ⟨f, hfInd, _, hEq⟩
    exact ⟨f, hfInd, hEq⟩

/-- Weak duality for matroid union: any union-independent `I ⊆ S` satisfies
`I.card ≤ |S \ A| + ∑ i, (M i).rank A` for every `A ⊆ S`. -/
lemma unionIndep_card_le (M : ι → FinMatroid E) {I S : Finset E}
    (hIS : I ⊆ S) (hI : UnionIndep M I) (A : Finset E) :
    I.card ≤ (S \ A).card + ∑ i : ι, (M i).rank A := by
  obtain ⟨f, hfInd, hdisj, hEq⟩ := (unionIndep_iff_disjoint M I).mp hI
  have h1 : (I \ A).card ≤ (S \ A).card := Finset.card_le_card (Finset.sdiff_subset_sdiff hIS Subset.rfl)
  have h2 : I ∩ A = Finset.univ.biUnion (fun i => f i ∩ A) := by
    rw [hEq]; ext e; simp
  have h3 : (I ∩ A).card ≤ ∑ i : ι, (M i).rank A := by
    rw [h2, Finset.card_biUnion (fun i _ j _ hne =>
      (hdisj hne).mono Finset.inter_subset_left Finset.inter_subset_left)]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (M i).card_le_rank Finset.inter_subset_right
      ((M i).indep_subset Finset.inter_subset_left (hfInd i))
  have h4 : (I \ A).card + (I ∩ A).card = I.card := Finset.card_sdiff_add_card_inter I A
  omega

/-- **Edmonds's Matroid Union Min-Max Theorem (1965)** deduced directly from
`edmonds_matroid_intersection` on `ι × E` with `directSum M` and the projection partition matroid. -/
theorem edmonds_matroid_union_minmax (M : ι → FinMatroid E) (S : Finset E) :
    ∃ I A : Finset E, I ⊆ S ∧ UnionIndep M I ∧ A ⊆ S ∧
      I.card = (S \ A).card + ∑ i : ι, (M i).rank A := by
  let M₁ : FinMatroid (ι × E) := directSum M
  let M₂ : FinMatroid (ι × E) := partitionMatroid Prod.snd (fun e => if e ∈ S then 1 else 0)
  obtain ⟨J, K, hJ₁, hJ₂, hEq⟩ := edmonds_matroid_intersection M₁ M₂
  let I : Finset E := J.image Prod.snd
  have hIS : I ⊆ S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨i, e'⟩, hpJ, rfl⟩
    have hle : (J.filter fun p => p.2 = e').card ≤ if e' ∈ S then 1 else 0 := hJ₂ e'
    have hpos : 1 ≤ (J.filter fun p => p.2 = e').card :=
      Finset.card_pos.mpr ⟨(i, e'), Finset.mem_filter.mpr ⟨hpJ, rfl⟩⟩
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hle
    omega
  have hJ_inj : Set.InjOn Prod.snd (J : Set (ι × E)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hle : (J.filter fun p => p.2 = p₁.2).card ≤ if p₁.2 ∈ S then 1 else 0 := hJ₂ p₁.2
    have hle1 : (J.filter fun p => p.2 = p₁.2).card ≤ 1 := by split_ifs at hle <;> omega
    have hmem1 : p₁ ∈ J.filter fun p => p.2 = p₁.2 := Finset.mem_filter.mpr ⟨hp₁, rfl⟩
    have hmem2 : p₂ ∈ J.filter fun p => p.2 = p₁.2 := Finset.mem_filter.mpr ⟨hp₂, heq.symm⟩
    exact Finset.card_le_one.mp hle1 p₁ hmem1 p₂ hmem2
  have hIcard : I.card = J.card := Finset.card_image_of_injOn hJ_inj
  have hIunion : UnionIndep M I := by
    refine ⟨fun i => prodSlice i J, hJ₁, ?_⟩
    ext e
    simp only [I, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_prodSlice]
    exact ⟨fun ⟨⟨i, e'⟩, hpJ, heq⟩ => ⟨i, heq ▸ hpJ⟩, fun ⟨i, hi⟩ => ⟨(i, e), hi, rfl⟩⟩
  let A : Finset E := S.filter fun e => ∀ i : ι, (i, e) ∈ K
  have hAS : A ⊆ S := Finset.filter_subset _ S
  have hM₁_ge : ∑ i : ι, (M i).rank A ≤ M₁.rank K := by
    dsimp only [M₁]
    rw [directSum_rank]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (M i).rank_mono fun e he => ?_
    rw [mem_prodSlice]
    exact (Finset.mem_filter.mp he).2 i
  have hM₂_ge : (S \ A).card ≤ M₂.rank (Finset.univ \ K) := by
    dsimp only [M₂]
    rw [partitionMatroid_rank]
    have hsub : S \ A ⊆ (Finset.univ \ K).image Prod.snd := by
      intro e he
      rw [Finset.mem_sdiff] at he
      have hex : ∃ i : ι, (i, e) ∉ K := by
        by_contra hall
        push Not at hall
        exact he.2 (Finset.mem_filter.mpr ⟨he.1, hall⟩)
      obtain ⟨i, hi⟩ := hex
      exact Finset.mem_image.mpr ⟨(i, e), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    calc (S \ A).card = ∑ _e ∈ S \ A, (1 : ℕ) := by simp
      _ ≤ ∑ e ∈ S \ A, min (if e ∈ S then 1 else 0)
            ((Finset.univ \ K).filter fun p => p.2 = e).card := by
          refine Finset.sum_le_sum fun e he => ?_
          have heS : e ∈ S := (Finset.mem_sdiff.mp he).1
          rcases Finset.mem_image.mp (hsub he) with ⟨p, hp, hpe⟩
          have hpos : 1 ≤ ((Finset.univ \ K).filter fun q => q.2 = e).card :=
            Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpe⟩⟩
          simp [heS, hpos]
      _ ≤ ∑ e ∈ (Finset.univ \ K).image Prod.snd, min (if e ∈ S then 1 else 0)
            ((Finset.univ \ K).filter fun p => p.2 = e).card :=
          Finset.sum_le_sum_of_subset hsub
  have hweak := unionIndep_card_le M hIS hIunion A
  refine ⟨I, A, hIS, hIunion, hAS, ?_⟩
  omega

private lemma unionIndep_iff_ofSubmodFn (M : ι → FinMatroid E) (I : Finset E) :
    UnionIndep M I ↔
      (FinMatroid.ofSubmodFn (fun A => ∑ i : ι, (M i).rank A)
        (by simp)
        (fun _ _ hAB => Finset.sum_le_sum fun i _ => (M i).rank_mono hAB)
        (fun A B => by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ => (M i).rank_submodular A B)).Indep I := by
  let f : Finset E → ℕ := fun A => ∑ i : ι, (M i).rank A
  rw [FinMatroid.ofSubmodFn_indep_iff]
  constructor
  · intro hI A hAI
    have h := unionIndep_card_le M Subset.rfl hI A
    have h2 : (I \ A).card + A.card = I.card := Finset.card_sdiff_add_card_eq_card hAI
    omega
  · intro hall
    obtain ⟨J, A, hJI, hJunion, hAI, hEq⟩ := edmonds_matroid_union_minmax M I
    have h1 := hall A hAI
    have h2 : (I \ A).card + A.card = I.card := Finset.card_sdiff_add_card_eq_card hAI
    have hJeq : J = I := Finset.eq_of_subset_of_card_le hJI (by omega)
    exact hJeq ▸ hJunion

/-- **Edmonds's Matroid Union (`matroidUnion M : FinMatroid E`):**
The union of any finite family of matroids `M : ι → FinMatroid E` is again a finite matroid. -/
def matroidUnion (M : ι → FinMatroid E) : FinMatroid E where
  Indep := UnionIndep M
  indep_empty := (unionIndep_iff_ofSubmodFn M ∅).mpr (FinMatroid.indep_empty _)
  indep_subset hIJ hJ :=
    (unionIndep_iff_ofSubmodFn M _).mpr
      ((FinMatroid.indep_subset _) hIJ ((unionIndep_iff_ofSubmodFn M _).mp hJ))
  indep_aug hI hJ hlt := by
    obtain ⟨e, he, hind⟩ :=
      (FinMatroid.indep_aug _)
        ((unionIndep_iff_ofSubmodFn M _).mp hI)
        ((unionIndep_iff_ofSubmodFn M _).mp hJ) hlt
    exact ⟨e, he, (unionIndep_iff_ofSubmodFn M _).mpr hind⟩

/-- **Edmonds's Matroid Union Rank Formula (1965):**
`rank (matroidUnion M) S = min_{A ⊆ S} (|S \ A| + ∑ i, (M i).rank A)`. -/
theorem edmonds_matroid_union_rank (M : ι → FinMatroid E) (S : Finset E) :
    (matroidUnion M).rank S =
      S.powerset.inf' ⟨∅, Finset.empty_mem_powerset S⟩ fun A =>
        (S \ A).card + ∑ i : ι, (M i).rank A := by
  have hEq : matroidUnion M = FinMatroid.ofSubmodFn (fun A => ∑ i : ι, (M i).rank A)
      (by simp)
      (fun _ _ hAB => Finset.sum_le_sum fun i _ => (M i).rank_mono hAB)
      (fun A B => by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => (M i).rank_submodular A B) := by
    ext I
    exact unionIndep_iff_ofSubmodFn M I
  rw [hEq, FinMatroid.ofSubmodFn_rank]
  rfl

/-- **Edmonds's Matroid Covering Theorem (1965):**
The ground set `E` can be covered by `k` independent sets of `M` iff `|A| ≤ k · M.rank A`
for every subset `A ⊆ E`. -/
theorem edmonds_matroid_covering_iff (M : FinMatroid E) (k : ℕ) :
    (∃ f : Fin k → Finset E, (∀ i, M.Indep (f i)) ∧ Finset.univ = Finset.univ.biUnion f) ↔
      ∀ A : Finset E, A.card ≤ k * M.rank A := by
  change UnionIndep (fun _ : Fin k => M) Finset.univ ↔ ∀ A : Finset E, A.card ≤ k * M.rank A
  rw [unionIndep_iff_ofSubmodFn, FinMatroid.ofSubmodFn_indep_iff]
  simp only [Finset.subset_univ, forall_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **Edmonds's Matroid Base-Packing Theorem (1965):**
`M` admits `k` pairwise disjoint bases iff `k · (r(E) - r(A)) ≤ |E \ A|` for every `A ⊆ E`. -/
theorem edmonds_matroid_base_packing_iff (M : FinMatroid E) (k : ℕ) :
    (∃ B : Fin k → Finset E,
        (∀ i, M.IsBasis (B i) Finset.univ) ∧ Pairwise (fun i j => Disjoint (B i) (B j))) ↔
      ∀ A : Finset E, k * (M.rank Finset.univ - M.rank A) ≤ (Finset.univ \ A).card := by
  let Mfam : Fin k → FinMatroid E := fun _ => M
  constructor
  · rintro ⟨B, hBbas, hdisj⟩ A
    let I : Finset E := Finset.univ.biUnion B
    have hIunion : UnionIndep Mfam I := ⟨B, fun i => (hBbas i).2.1, rfl⟩
    have hIcard : I.card = k * M.rank Finset.univ := by
      rw [Finset.card_biUnion (fun i _ j _ hne => hdisj hne)]
      have hterm : ∀ i : Fin k, (B i).card = M.rank Finset.univ := fun i =>
        (M.isBasis_iff_card_eq_rank (hBbas i).1 (hBbas i).2.1).mp (hBbas i)
      simp [hterm]
    have hweak := unionIndep_card_le Mfam (Finset.subset_univ I) hIunion A
    have hrle : M.rank A ≤ M.rank Finset.univ := M.rank_mono (Finset.subset_univ A)
    simp only [Mfam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hweak
    rw [hIcard] at hweak
    rw [Nat.mul_sub_left_distrib]
    omega
  · intro hcond
    have hrank_ge : k * M.rank Finset.univ ≤ (matroidUnion Mfam).rank Finset.univ := by
      rw [edmonds_matroid_union_rank]
      refine Finset.le_inf' _ _ fun A _ => ?_
      have hA := hcond A
      have hrle : M.rank A ≤ M.rank Finset.univ := M.rank_mono (Finset.subset_univ A)
      have hmul : k * (M.rank Finset.univ - M.rank A) = k * M.rank Finset.univ - k * M.rank A :=
        Nat.mul_sub_left_distrib k _ _
      have hmul_le : k * M.rank A ≤ k * M.rank Finset.univ := Nat.mul_le_mul_left k hrle
      simp only [Mfam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    obtain ⟨I, _, hIunion, hIcard⟩ := (matroidUnion Mfam).exists_indep_card_eq_rank Finset.univ
    obtain ⟨B, hBind, hdisj, hIeq⟩ := (unionIndep_iff_disjoint Mfam I).mp hIunion
    have hsum_card : ∑ i : Fin k, (B i).card = I.card := by
      rw [hIeq, Finset.card_biUnion (fun i _ j _ hne => hdisj hne)]
    have hle_each : ∀ i : Fin k, (B i).card ≤ M.rank Finset.univ := fun i =>
      M.card_le_rank (Finset.subset_univ _) (hBind i)
    have heq_each : ∀ i : Fin k, (B i).card = M.rank Finset.univ := by
      intro i
      by_contra hne
      have hlt : (B i).card < M.rank Finset.univ := lt_of_le_of_ne (hle_each i) hne
      have hsum_lt : ∑ j : Fin k, (B j).card < ∑ _j : Fin k, M.rank Finset.univ :=
        Finset.sum_lt_sum (fun j _ => hle_each j) ⟨i, Finset.mem_univ i, hlt⟩
      simp at hsum_lt
      omega
    exact ⟨B, fun i => (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) (hBind i)).mpr (heq_each i),
      hdisj⟩

/-- **Tutte–Nash-Williams Spanning-Tree Packing Theorem (1961)** deduced immediately by
specializing `edmonds_matroid_base_packing_iff` to `graphicMatroid H`. -/
theorem tutte_nash_williams_tree_packing_iff
    {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    (H : DATG.Core.CutFlow.MultiDigraph V B) (hconn : numComps H Finset.univ = 1) (k : ℕ) :
    (∃ T : Fin k → Finset B,
        (∀ i, IsForest H (T i) ∧ numComps H (T i) = 1) ∧
        Pairwise (fun i j => Disjoint (T i) (T j))) ↔
      ∀ A : Finset B, k * (numComps H A - 1) ≤ (Finset.univ \ A).card := by
  have hbasis_iff : ∀ F : Finset B,
      (graphicMatroid H).IsBasis F Finset.univ ↔ IsForest H F ∧ numComps H F = 1 := by
    intro F
    constructor
    · intro hbas
      have hF : IsForest H F := hbas.2.1
      have hcard := ((graphicMatroid H).isBasis_iff_card_eq_rank hbas.1 hF).mp hbas
      rw [graphicMatroid_rank, hconn] at hcard
      have hfeq := (isForest_iff_card_add_numComps H F).mp hF
      have hVpos : 1 ≤ Fintype.card V := hconn ▸ numComps_le_card_V H Finset.univ
      exact ⟨hF, by omega⟩
    · rintro ⟨hF, hnc⟩
      rw [(graphicMatroid H).isBasis_iff_card_eq_rank (Finset.subset_univ F) hF,
        graphicMatroid_rank, hconn]
      have hfeq := (isForest_iff_card_add_numComps H F).mp hF
      omega
  have hrank_diff : ∀ A : Finset B,
      (graphicMatroid H).rank Finset.univ - (graphicMatroid H).rank A = numComps H A - 1 := by
    intro A
    rw [graphicMatroid_rank, graphicMatroid_rank, hconn]
    have hle1 : numComps H A ≤ Fintype.card V := numComps_le_card_V H A
    have hge1 : 1 ≤ numComps H A := by
      have := numComps_le_of_reach_imp (H := H) (S := Finset.univ) (T := A)
        (fun _ _ => undirReach_mono (Finset.subset_univ A))
      omega
    omega
  have hrhs : (∀ A : Finset B,
        k * ((graphicMatroid H).rank Finset.univ - (graphicMatroid H).rank A) ≤
          (Finset.univ \ A).card) ↔
      (∀ A : Finset B, k * (numComps H A - 1) ≤ (Finset.univ \ A).card) := by
    simp only [hrank_diff]
  rw [← hrhs, ← edmonds_matroid_base_packing_iff (graphicMatroid H) k]
  constructor
  · rintro ⟨T, hT, hdisj⟩
    exact ⟨T, fun i => (hbasis_iff (T i)).mpr (hT i), hdisj⟩
  · rintro ⟨T, hT, hdisj⟩
    exact ⟨T, fun i => (hbasis_iff (T i)).mp (hT i), hdisj⟩

end MatroidUnion

/-! ## Section 4: Polymatroids, Greedy Optimality, Polymatroid Intersection, & Cross-Engine Bridges -/

/-- An integer polymatroid on a finite ground type `E`: normalized, monotone, submodular rank
function `rank : Finset E → ℕ`. -/
structure Polymatroid (E : Type*) [Fintype E] [DecidableEq E] where
  /-- Polymatroid rank function on subsets of `E`. -/
  rank : Finset E → ℕ
  /-- Normalization: `f(∅) = 0`. -/
  rank_empty : rank ∅ = 0
  /-- Monotonicity: `A ⊆ B → f(A) ≤ f(B)`. -/
  rank_mono : ∀ {A B : Finset E}, A ⊆ B → rank A ≤ rank B
  /-- Submodularity: `f(A ∩ B) + f(A ∪ B) ≤ f(A) + f(B)`. -/
  rank_submodular : ∀ A B : Finset E, rank (A ∩ B) + rank (A ∪ B) ≤ rank A + rank B

section PolymatroidCore

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Every finite matroid canonically defines a polymatroid. -/
noncomputable def FinMatroid.toPolymatroid (M : FinMatroid E) : Polymatroid E where
  rank := M.rank
  rank_empty := M.rank_empty
  rank_mono h := M.rank_mono h
  rank_submodular := M.rank_submodular

lemma Polymatroid.rank_subadditive (f : Polymatroid E) (A B : Finset E) :
    f.rank (A ∪ B) ≤ f.rank A + f.rank B := by
  have := f.rank_submodular A B
  omega

lemma Polymatroid.rank_union_le_add_sum (f : Polymatroid E) (A B : Finset E) :
    f.rank (A ∪ B) ≤ f.rank A + ∑ e ∈ B, f.rank {e} := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert e B he ih =>
    have hEq : A ∪ insert e B = (A ∪ B) ∪ {e} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hEq, Finset.sum_insert he]
    have hsub := f.rank_subadditive (A ∪ B) {e}
    omega

/-- Pullback of a polymatroid `f` on `E` along any map `π : E' → E`. -/
def Polymatroid.pullback {E' : Type*} [Fintype E'] [DecidableEq E']
    (f : Polymatroid E) (π : E' → E) : Polymatroid E' where
  rank T := f.rank (T.image π)
  rank_empty := by simp [f.rank_empty]
  rank_mono h := f.rank_mono (Finset.image_subset_image h)
  rank_submodular A B := by
    have h1 : f.rank ((A ∩ B).image π) ≤ f.rank (A.image π ∩ B.image π) :=
      f.rank_mono (Finset.image_inter_subset π A B)
    have h2 : (A ∪ B).image π = A.image π ∪ B.image π := Finset.image_union _ _
    have h3 := f.rank_submodular (A.image π) (B.image π)
    rw [h2]; omega

/-- Lovász–Edmonds matroid induced by a polymatroid `f`:
independent sets are `{I | ∀ A ⊆ I, |A| ≤ f(A)}` and rank is `min_{A ⊆ S} (|S \ A| + f(A))`. -/
noncomputable def Polymatroid.toMatroid (f : Polymatroid E) : FinMatroid E :=
  FinMatroid.ofSubmodFn f.rank f.rank_empty (fun _ _ h => f.rank_mono h) f.rank_submodular

theorem Polymatroid.toMatroid_rank (f : Polymatroid E) (S : Finset E) :
    f.toMatroid.rank S = submodInducedRank f.rank S := by
  unfold Polymatroid.toMatroid
  exact FinMatroid.ofSubmodFn_rank f.rank S

theorem Polymatroid.toMatroid_indep_iff (f : Polymatroid E) (I : Finset E) :
    f.toMatroid.Indep I ↔ ∀ A ⊆ I, A.card ≤ f.rank A := by
  unfold Polymatroid.toMatroid
  exact FinMatroid.ofSubmodFn_indep_iff f.rank I

/-! ### Cross-Engine Bridges (`GaloisResidual` & `LucchesiYounger`) -/

/-- **`GaloisResidual` Polymatroid Bridge:** For any finite digraph `G` and vertex weight
`w : V → ℕ`, the weighted closed out-neighborhood `S ↦ ∑ y ∈ closedOut G S, w y` is a
`Polymatroid V`, built directly from `GaloisResidual.weightedExpansion_submodular`. -/
noncomputable def closedOutPolymatroid {V : Type*} [Fintype V] [DecidableEq V]
    (G : DATG.Core.Coverage.Digraph V) (w : V → ℕ) : Polymatroid V where
  rank S := ∑ y ∈ DATG.Core.GaloisResidual.closedOut G S, w y
  rank_empty := by
    have h0 : DATG.Core.GaloisResidual.closedOut G ∅ = ∅ := by
      ext y; simp [DATG.Core.GaloisResidual.mem_closedOut]
    simp [h0]
  rank_mono h :=
    Finset.sum_le_sum_of_subset (DATG.Core.GaloisResidual.closedOut_mono G h)
  rank_submodular A B := by
    rw [DATG.Core.GaloisResidual.sum_closedOut_eq_add_weightedExpansion,
      DATG.Core.GaloisResidual.sum_closedOut_eq_add_weightedExpansion,
      DATG.Core.GaloisResidual.sum_closedOut_eq_add_weightedExpansion,
      DATG.Core.GaloisResidual.sum_closedOut_eq_add_weightedExpansion]
    have hmod : (∑ y ∈ A ∪ B, w y) + (∑ y ∈ A ∩ B, w y) = (∑ y ∈ A, w y) + (∑ y ∈ B, w y) :=
      Finset.sum_union_inter
    have hsub := DATG.Core.GaloisResidual.weightedExpansion_submodular G w A B
    omega

/-- **`GaloisResidual` `k`-Step Reach-Ball Polymatroid Bridge:** `S ↦ ∑ y ∈ reachBall G k S, w y`
is a `Polymatroid V` for every `k : ℕ`, built directly from
`GaloisResidual.weightedReachBoundary_submodular`. -/
noncomputable def reachBallPolymatroid {V : Type*} [Fintype V] [DecidableEq V]
    (G : DATG.Core.Coverage.Digraph V) (k : ℕ) (w : V → ℕ) : Polymatroid V where
  rank S := ∑ y ∈ DATG.Core.GaloisResidual.reachBall G k S, w y
  rank_empty := by
    have h0 : DATG.Core.GaloisResidual.reachBall G k ∅ = ∅ := by
      ext y; simp [DATG.Core.GaloisResidual.mem_reachBall]
    simp [h0]
  rank_mono h :=
    Finset.sum_le_sum_of_subset (DATG.Core.GaloisResidual.reachBall_mono G k h)
  rank_submodular A B := by
    have hdecomp : ∀ X : Finset V,
        ∑ y ∈ DATG.Core.GaloisResidual.reachBall G k X, w y =
          (∑ y ∈ X, w y) + ∑ y ∈ DATG.Core.GaloisResidual.reachBall G k X \ X, w y := by
      intro X
      have hsub : X ⊆ DATG.Core.GaloisResidual.reachBall G k X := fun x hx =>
        DATG.Core.GaloisResidual.mem_reachBall.mpr
          ⟨x, hx, DATG.Core.GaloisResidual.reachLe_refl G k x⟩
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
    rw [hdecomp (A ∩ B), hdecomp (A ∪ B), hdecomp A, hdecomp B]
    have hmod : (∑ y ∈ A ∪ B, w y) + (∑ y ∈ A ∩ B, w y) = (∑ y ∈ A, w y) + (∑ y ∈ B, w y) :=
      Finset.sum_union_inter
    have hsub := DATG.Core.GaloisResidual.weightedReachBoundary_submodular G k w A B
    omega

/-- **`LucchesiYounger` Crossing-Submodularity Bridge:** Every polymatroid rank function cast to
`ℤ` is crossing-submodular on every family `ℱ`. -/
theorem Polymatroid.isCrossingSubmodular_int (f : Polymatroid E) (ℱ : Finset (Finset E)) :
    DATG.Core.LucchesiYounger.IsCrossingSubmodular ℱ (fun S => (f.rank S : ℤ)) := by
  intro U _ W _ _
  dsimp only
  have h := f.rank_submodular U W
  exact_mod_cast h

/-- Every finite matroid rank function cast to `ℤ` is crossing-submodular on every family `ℱ`. -/
theorem FinMatroid.isCrossingSubmodular_int (M : FinMatroid E) (ℱ : Finset (Finset E)) :
    DATG.Core.LucchesiYounger.IsCrossingSubmodular ℱ (fun S => (M.rank S : ℤ)) :=
  M.toPolymatroid.isCrossingSubmodular_int ℱ

/-! ### Polymatroid Polytopes & Edmonds's Polymatroid Greedy Theorem -/

/-- Real polymatroid polytope `P_ℝ(f) = {x ≥ 0 | ∀ S, ∑_{e ∈ S} x_e ≤ f(S)}`. -/
def InPolytope (f : Polymatroid E) (x : E → ℝ) : Prop :=
  (∀ e : E, 0 ≤ x e) ∧ ∀ S : Finset E, ∑ e ∈ S, x e ≤ (f.rank S : ℝ)

/-- Integer polymatroid polytope `P_ℕ(f) = {x : E → ℕ | ∀ S, ∑_{e ∈ S} x_e ≤ f(S)}`. -/
def InIntPolytope (f : Polymatroid E) (x : E → ℕ) : Prop :=
  ∀ S : Finset E, ∑ e ∈ S, x e ≤ f.rank S

lemma inPolytope_of_inIntPolytope {f : Polymatroid E} {x : E → ℕ} (hx : InIntPolytope f x) :
    InPolytope f (fun e => (x e : ℝ)) := by
  refine ⟨fun e => Nat.cast_nonneg (x e), fun S => ?_⟩
  dsimp only
  have h := hx S
  exact_mod_cast h

/-- Any real-valued weight on a finite type admits a decreasing enumeration `Fin |E| ≃ E`. -/
private lemma exists_decreasing_equiv (c : E → ℝ) :
    ∃ σ : Fin (Fintype.card E) ≃ E,
      ∀ i j : Fin (Fintype.card E), i ≤ j → c (σ j) ≤ c (σ i) := by
  have hlist : ∀ S : Finset E, ∃ l : List E,
      l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ l.Pairwise (fun a b => c b ≤ c a) := by
    intro S
    induction hcard : S.card generalizing S with
    | zero =>
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
    | succ n ih =>
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S c hne
      have hcard' : (S.erase m).card = n := by
        have := Finset.card_erase_add_one hmS; omega
      obtain ⟨l, hnodup, hmem, hpair⟩ := ih (S.erase m) hcard'
      refine ⟨m :: l, ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨fun hm => (Finset.mem_erase.mp ((hmem m).mp hm)).1 rfl, hnodup⟩
      · intro x
        simp only [List.mem_cons, hmem, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hxS⟩); exact hmS; exact hxS
        · intro hxS
          by_cases hxm : x = m
          · exact Or.inl hxm
          · exact Or.inr ⟨hxm, hxS⟩
      · rw [List.pairwise_cons]
        exact ⟨fun b hb => hmax b (Finset.mem_of_mem_erase ((hmem b).mp hb)), hpair⟩
  obtain ⟨l, hnodup, hmem, hpair⟩ := hlist Finset.univ
  have hlen : l.length = Fintype.card E := by
    have h1 : l.toFinset = Finset.univ := by ext x; simp [hmem]
    have h2 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnodup
    rw [← h2, h1, Finset.card_univ]
  let toE : Fin (Fintype.card E) → E := fun i => l.get (i.cast hlen.symm)
  have hto_inj : Function.Injective toE := by
    intro i j hij
    have := List.nodup_iff_injective_get.mp hnodup hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hto_bij : Function.Bijective toE :=
    (Fintype.bijective_iff_injective_and_card toE).mpr ⟨hto_inj, by simp⟩
  let σ : Fin (Fintype.card E) ≃ E := Equiv.ofBijective toE hto_bij
  refine ⟨σ, fun i j hij => ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_get.mp hpair (i.cast hlen.symm) (j.cast hlen.symm) hlt

/-- Prefix subset `P_k = {σ 0, ..., σ (k-1)}` associated with an enumeration `σ : Fin |E| ≃ E`. -/
def enumPrefix (σ : Fin (Fintype.card E) ≃ E) (k : ℕ) : Finset E :=
  Finset.univ.filter fun e => (σ.symm e).1 < k

/-- Greedy integer vector constructed from a polymatroid `f`, ordering `σ`, and objective `c`. -/
noncomputable def greedyVec (f : Polymatroid E) (σ : Fin (Fintype.card E) ≃ E) (c : E → ℝ) :
    E → ℕ :=
  fun e =>
    if 0 ≤ c e then
      f.rank (enumPrefix σ ((σ.symm e).1 + 1)) - f.rank (enumPrefix σ (σ.symm e).1)
    else 0

omit [DecidableEq E] in
lemma enumPrefix_zero (σ : Fin (Fintype.card E) ≃ E) : enumPrefix σ 0 = ∅ := by
  ext e; simp [enumPrefix]

omit [DecidableEq E] in
lemma enumPrefix_univ (σ : Fin (Fintype.card E) ≃ E) : enumPrefix σ (Fintype.card E) = Finset.univ := by
  ext e; simp [enumPrefix]

lemma enumPrefix_succ (σ : Fin (Fintype.card E) ≃ E) {k : ℕ} (hk : k < Fintype.card E) :
    enumPrefix σ (k + 1) = insert (σ ⟨k, hk⟩) (enumPrefix σ k) := by
  ext e
  simp only [enumPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hlt
    by_cases heq : (σ.symm e).1 = k
    · left
      have : σ.symm e = ⟨k, hk⟩ := Fin.ext heq
      rw [← this, Equiv.apply_symm_apply]
    · right; omega
  · rintro (rfl | hlt)
    · simp
    · omega

omit [DecidableEq E] in
lemma notMem_enumPrefix (σ : Fin (Fintype.card E) ≃ E) {k : ℕ} (hk : k < Fintype.card E) :
    σ ⟨k, hk⟩ ∉ enumPrefix σ k := by
  simp [enumPrefix]

lemma greedyVec_inIntPolytope (f : Polymatroid E) (σ : Fin (Fintype.card E) ≃ E) (c : E → ℝ) :
    InIntPolytope f (greedyVec f σ c) := by
  intro S
  have hind : ∀ k : ℕ, k ≤ Fintype.card E →
      ∑ e ∈ S ∩ enumPrefix σ k, greedyVec f σ c e ≤ f.rank (S ∩ enumPrefix σ k) := by
    intro k
    induction k with
    | zero =>
      intro _; simp [enumPrefix_zero, f.rank_empty]
    | succ k ih =>
      intro hk
      have hlt : k < Fintype.card E := by omega
      have hih := ih (by omega)
      let ek : E := σ ⟨k, hlt⟩
      have hPs : enumPrefix σ (k + 1) = insert ek (enumPrefix σ k) := enumPrefix_succ σ hlt
      have hek_not : ek ∉ enumPrefix σ k := notMem_enumPrefix σ hlt
      by_cases hekS : ek ∈ S
      · have hEq : S ∩ enumPrefix σ (k + 1) = insert ek (S ∩ enumPrefix σ k) := by
          rw [hPs]; ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxS, rfl | hxP⟩; exact Or.inl rfl; exact Or.inr ⟨hxS, hxP⟩
          · rintro (rfl | ⟨hxS, hxP⟩); exact ⟨hekS, Or.inl rfl⟩; exact ⟨hxS, Or.inr hxP⟩
        have hnot_inter : ek ∉ S ∩ enumPrefix σ k := fun h => hek_not (Finset.mem_inter.mp h).2
        rw [hEq, Finset.sum_insert hnot_inter]
        by_cases hc : 0 ≤ c ek
        · have hgk : greedyVec f σ c ek =
              f.rank (enumPrefix σ (k + 1)) - f.rank (enumPrefix σ k) := by
            simp [greedyVec, hc, ek]
          have hsub := f.rank_submodular (S ∩ enumPrefix σ (k + 1)) (enumPrefix σ k)
          have hinter : (S ∩ enumPrefix σ (k + 1)) ∩ enumPrefix σ k = S ∩ enumPrefix σ k := by
            rw [hEq]; ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | ⟨hxS, hxP⟩, hxP'⟩; exact (hek_not hxP').elim; exact ⟨hxS, hxP⟩
            · rintro ⟨hxS, hxP⟩; exact ⟨Or.inr ⟨hxS, hxP⟩, hxP⟩
          have hunion : (S ∩ enumPrefix σ (k + 1)) ∪ enumPrefix σ k = enumPrefix σ (k + 1) := by
            rw [hEq, hPs]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]
            constructor
            · rintro ((rfl | ⟨_, hxP⟩) | hxP); exact Or.inl rfl; exact Or.inr hxP; exact Or.inr hxP
            · rintro (rfl | hxP); exact Or.inl (Or.inl rfl); exact Or.inr hxP
          have hmono1 : f.rank (enumPrefix σ k) ≤ f.rank (enumPrefix σ (k + 1)) :=
            f.rank_mono (hPs ▸ Finset.subset_insert ek _)
          rw [hinter, hunion] at hsub
          rw [hgk, ← hEq]
          omega
        · have hgk : greedyVec f σ c ek = 0 := by simp [greedyVec, hc]
          have hmono : f.rank (S ∩ enumPrefix σ k) ≤ f.rank (insert ek (S ∩ enumPrefix σ k)) :=
            f.rank_mono (Finset.subset_insert ek _)
          rw [hgk]; omega
      · have hEq : S ∩ enumPrefix σ (k + 1) = S ∩ enumPrefix σ k := by
          rw [hPs]; ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxS, rfl | hxP⟩; exact (hekS hxS).elim; exact ⟨hxS, hxP⟩
          · rintro ⟨hxS, hxP⟩; exact ⟨hxS, Or.inr hxP⟩
        rw [hEq]; exact hih
  have hfull := hind (Fintype.card E) le_rfl
  rw [enumPrefix_univ, Finset.inter_univ] at hfull
  exact hfull

/-- Abel summation by parts on `Fin m`:
`∑ i, a i * z i = ∑ j, (a j - a_{j+1}) * (∑_{i ≤ j} z i)` (with `a_m = 0`). -/
private lemma abel_summation_fin {m : ℕ} (a z : Fin m → ℝ) :
    ∑ i : Fin m, a i * z i =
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
        · rintro (rfl | hle); exact le_rfl; omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin m => i'.1 ≤ j.1) := by
        simp [i']
      rw [hfilt, Finset.sum_insert hnot, ← ih i' (by simp [i']; omega)]
      simp only [δ, hlt, ↓reduceDIte, i']
      ring
  calc ∑ i : Fin m, a i * z i
      = ∑ i : Fin m, (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.1 ≤ j.1), δ j) * z i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [htel (m - 1 - i.1) i rfl]
    _ = ∑ i : Fin m, ∑ j : Fin m, if i.1 ≤ j.1 then δ j * z i else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
    _ = ∑ j : Fin m, ∑ i : Fin m, if i.1 ≤ j.1 then δ j * z i else 0 := Finset.sum_comm
    _ = ∑ j : Fin m, δ j * (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 ≤ j.1), z i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]

/-- **Edmonds's Polymatroid Greedy Theorem (1970):**
For any polymatroid `f : Polymatroid E` and any real objective `c : E → ℝ`, the greedy integer
vector `x* ∈ P_ℕ(f)` maximizes `∑ e, c e * x e` over the ENTIRE real polymatroid polytope `P_ℝ(f)`. -/
theorem edmonds_polymatroid_greedy (f : Polymatroid E) (c : E → ℝ) :
    ∃ x : E → ℕ, InIntPolytope f x ∧
      ∀ y : E → ℝ, InPolytope f y →
        ∑ e : E, c e * y e ≤ ∑ e : E, c e * (x e : ℝ) := by
  obtain ⟨σ, hσ⟩ := exists_decreasing_equiv c
  let x := greedyVec f σ c
  refine ⟨x, greedyVec_inIntPolytope f σ c, fun y hy => ?_⟩
  let n := Fintype.card E
  let posSet : Finset (Fin n) := Finset.univ.filter fun i => 0 ≤ c (σ i)
  let m := posSet.card
  have hm_le : m ≤ n := by
    have := Finset.card_le_univ posSet
    simpa [m, n] using this
  have hpos_iff : ∀ i : Fin n, 0 ≤ c (σ i) ↔ i.1 < m := by
    have hsub : posSet ⊆ Finset.univ.filter (fun i : Fin n => i.1 < m) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdown : Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1) ⊆ posSet := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, posSet] at hi hj ⊢
        exact le_trans hi (hσ j i hj)
      have hcard_down : (Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1)).card = i.1 + 1 := by
        have hbij : Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1) =
            (Finset.range (i.1 + 1)).attach.image (fun t => ⟨t.1, by
              have := Finset.mem_range.mp t.2; omega⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach]
          constructor
          · intro hle
            refine ⟨⟨j.1, Finset.mem_range.mpr (by omega)⟩, rfl⟩
          · rintro ⟨⟨t, ht⟩, hEq⟩
            have := Finset.mem_range.mp ht
            have hj : t = j.1 := congrArg Fin.val hEq
            omega
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      have hle_m := Finset.card_le_card hdown
      rw [hcard_down] at hle_m
      omega
    have hcard_lt : (Finset.univ.filter (fun i : Fin n => i.1 < m)).card = m := by
      have hbij : Finset.univ.filter (fun i : Fin n => i.1 < m) =
          (Finset.range m).attach.image (fun t => ⟨t.1, by
            have := Finset.mem_range.mp t.2; omega⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        constructor
        · intro hlt; exact ⟨⟨j.1, Finset.mem_range.mpr hlt⟩, rfl⟩
        · rintro ⟨⟨t, ht⟩, hEq⟩
          have := Finset.mem_range.mp ht
          have hj : t = j.1 := congrArg Fin.val hEq
          omega
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hEq : posSet = Finset.univ.filter (fun i : Fin n => i.1 < m) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro i
    have := Finset.ext_iff.mp hEq i
    simpa [posSet] using this
  -- Rewrite sums over `E` via `σ : Fin n ≃ E`
  have hsum_y : ∑ e : E, c e * y e = ∑ i : Fin n, c (σ i) * y (σ i) :=
    (Equiv.sum_comp σ (fun e => c e * y e)).symm
  have hsum_x : ∑ e : E, c e * (x e : ℝ) = ∑ i : Fin n, c (σ i) * (x (σ i) : ℝ) :=
    (Equiv.sum_comp σ (fun e => c e * (x e : ℝ))).symm
  rw [hsum_y, hsum_x]
  -- Split `Fin n` into `posSet` (`i.1 < m`) and complement (`i.1 ≥ m`)
  have hsplit : ∀ z : E → ℝ,
      ∑ i : Fin n, c (σ i) * z (σ i) =
        (∑ i : Fin m, c (σ ⟨i.1, by omega⟩) * z (σ ⟨i.1, by omega⟩)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < m), c (σ i) * z (σ i)) := by
    intro z
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.1 < m)]
    congr 1
    symm
    refine Finset.sum_bij (fun (i : Fin m) _ => (⟨i.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro i _; simp [i.2]
    · intro i _ j _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; rfl
  rw [hsplit y, hsplit (fun e => (x e : ℝ))]
  -- Negative tail: `y` contributes `≤ 0`, while `x` contributes `= 0`
  have htail_y : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < m), c (σ i) * y (σ i) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hc_neg : c (σ i) < 0 := lt_of_not_ge (mt (hpos_iff i).mp hi)
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hc_neg) (hy.1 (σ i))
  have htail_x : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < m), c (σ i) * (x (σ i) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hnot : ¬ (0 ≤ c (σ i)) := mt (hpos_iff i).mp hi
    simp [x, greedyVec, hnot]
  -- Positive head via Abel summation by parts
  have hhead :
      ∑ i : Fin m, c (σ ⟨i.1, by omega⟩) * y (σ ⟨i.1, by omega⟩) ≤
        ∑ i : Fin m, c (σ ⟨i.1, by omega⟩) * (x (σ ⟨i.1, by omega⟩) : ℝ) := by
    rw [abel_summation_fin (fun i : Fin m => c (σ ⟨i.1, by omega⟩))
          (fun i : Fin m => y (σ ⟨i.1, by omega⟩)),
        abel_summation_fin (fun i : Fin m => c (σ ⟨i.1, by omega⟩))
          (fun i : Fin m => (x (σ ⟨i.1, by omega⟩) : ℝ))]
    refine Finset.sum_le_sum fun j _ => ?_
    have hd_nonneg : 0 ≤ c (σ ⟨j.1, by omega⟩) -
        if h : j.1 + 1 < m then c (σ ⟨j.1 + 1, by omega⟩) else 0 := by
      split_ifs with hlt
      · have hle : (⟨j.1, by omega⟩ : Fin n) ≤ ⟨j.1 + 1, by omega⟩ := Nat.le_succ j.1
        linarith [hσ ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ hle]
      · have := (hpos_iff ⟨j.1, by omega⟩).mpr j.2
        linarith
    have hprefix_sum : ∀ z : E → ℝ,
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 ≤ j.1), z (σ ⟨i.1, by omega⟩) =
          ∑ e ∈ enumPrefix σ (j.1 + 1), z e := by
      intro z
      refine Finset.sum_bij (fun (i : Fin m) _ => σ ⟨i.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [enumPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        omega
      · intro i₁ _ i₂ _ h
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (σ.injective h))
      · intro e he
        simp only [enumPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at he
        refine ⟨⟨(σ.symm e).1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · have : (⟨(σ.symm e).1, by omega⟩ : Fin n) = σ.symm e := Fin.ext rfl
          rw [this, Equiv.apply_symm_apply]
      · intro i _; rfl
    have hy_le : ∑ e ∈ enumPrefix σ (j.1 + 1), y e ≤ (f.rank (enumPrefix σ (j.1 + 1)) : ℝ) :=
      hy.2 (enumPrefix σ (j.1 + 1))
    have hx_eq : ∑ e ∈ enumPrefix σ (j.1 + 1), (x e : ℝ) = (f.rank (enumPrefix σ (j.1 + 1)) : ℝ) := by
      have hnat : ∀ k : ℕ, k ≤ m → ∑ e ∈ enumPrefix σ k, x e = f.rank (enumPrefix σ k) := by
        intro k
        induction k with
        | zero => intro _; simp [enumPrefix_zero, f.rank_empty]
        | succ k ih =>
          intro hkm
          have hklt : k < Fintype.card E := by omega
          conv_lhs => rw [enumPrefix_succ σ hklt]
          rw [Finset.sum_insert (notMem_enumPrefix σ hklt), ih (by omega)]
          have hcpos : 0 ≤ c (σ ⟨k, hklt⟩) := (hpos_iff ⟨k, hklt⟩).mpr (by dsimp; omega)
          have hxk : x (σ ⟨k, hklt⟩) = f.rank (enumPrefix σ (k + 1)) - f.rank (enumPrefix σ k) := by
            simp [x, greedyVec, hcpos]
          have hmono : f.rank (enumPrefix σ k) ≤ f.rank (enumPrefix σ (k + 1)) :=
            f.rank_mono (enumPrefix_succ σ hklt ▸ Finset.subset_insert _ _)
          rw [hxk]
          omega
      have := hnat (j.1 + 1) (by omega)
      exact_mod_cast this
    rw [hprefix_sum y, hprefix_sum (fun e => (x e : ℝ)), hx_eq]
    exact mul_le_mul_of_nonneg_left hy_le hd_nonneg
  linarith

/-! ### Edmonds's Polymatroid Intersection Theorem (1970) -/

/-- Weak duality for polymatroid intersection over ℝ. -/
theorem polymatroid_intersection_weak_duality_real (f₁ f₂ : Polymatroid E)
    {y : E → ℝ} (hy₁ : InPolytope f₁ y) (hy₂ : InPolytope f₂ y) (A : Finset E) :
    ∑ e : E, y e ≤ (f₁.rank A : ℝ) + (f₂.rank (Finset.univ \ A) : ℝ) := by
  have h1 := hy₁.2 A
  have h2 := hy₂.2 (Finset.univ \ A)
  have hsplit : ∑ e : E, y e = (∑ e ∈ A, y e) + (∑ e ∈ Finset.univ \ A, y e) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ A)]
  linarith

/-- **Edmonds's Polymatroid Intersection Theorem (1970):**
For any two integer polymatroids `f₁, f₂ : Polymatroid E`, there exist an integer vector
`x ∈ P_ℕ(f₁) ∩ P_ℕ(f₂)` and a bipartition `(A, E \ A)` with exact equality
`∑ e, x e = f₁.rank A + f₂.rank (E \ A)`.
Proved by element replication + Lovász–Edmonds matroid induction + `edmonds_matroid_intersection`. -/
theorem edmonds_polymatroid_intersection (f₁ f₂ : Polymatroid E) :
    ∃ x : E → ℕ, InIntPolytope f₁ x ∧ InIntPolytope f₂ x ∧
      ∃ A : Finset E, ∑ e : E, x e = f₁.rank A + f₂.rank (Finset.univ \ A) := by
  let mult : E → ℕ := fun e => min (f₁.rank {e}) (f₂.rank {e})
  let E' := Σ e : E, Fin (mult e)
  let π : E' → E := Sigma.fst
  let M₁ : FinMatroid E' := (f₁.pullback π).toMatroid
  let M₂ : FinMatroid E' := (f₂.pullback π).toMatroid
  obtain ⟨I, T, hI₁, hI₂, hEq⟩ := edmonds_matroid_intersection M₁ M₂
  let x : E → ℕ := fun e => (I.filter fun p => p.1 = e).card
  have hx_sum : ∀ S : Finset E, ∑ e ∈ S, x e = (I.filter fun p => p.1 ∈ S).card := by
    intro S
    have hEq_filt : I.filter (fun p => p.1 ∈ S) =
        S.biUnion (fun e => I.filter fun p => p.1 = e) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨hp, hS⟩ => ⟨p.1, hS, hp, rfl⟩, fun ⟨_, heS, hp, heq⟩ => ⟨hp, heq ▸ heS⟩⟩
    rw [hEq_filt, Finset.card_biUnion]
    intro e₁ _ e₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hx₁ : InIntPolytope f₁ x := by
    intro S
    rw [hx_sum S]
    have h1 := ((f₁.pullback π).toMatroid_indep_iff I).mp hI₁
      (I.filter fun p => p.1 ∈ S) (Finset.filter_subset _ I)
    have hsub : (I.filter fun p => p.1 ∈ S).image π ⊆ S := by
      intro e he; rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2
    exact h1.trans (f₁.rank_mono hsub)
  have hx₂ : InIntPolytope f₂ x := by
    intro S
    rw [hx_sum S]
    have h2 := ((f₂.pullback π).toMatroid_indep_iff I).mp hI₂
      (I.filter fun p => p.1 ∈ S) (Finset.filter_subset _ I)
    have hsub : (I.filter fun p => p.1 ∈ S).image π ⊆ S := by
      intro e he; rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2
    exact h2.trans (f₂.rank_mono hsub)
  have htotal : ∑ e : E, x e = I.card := by
    simpa using hx_sum Finset.univ
  -- Extract optimal subsets `U₁ ⊆ T` and `U₂ ⊆ univ \ T` achieving `M₁.rank T` and `M₂.rank (univ \ T)`
  dsimp only [M₁, M₂] at hEq
  rw [Polymatroid.toMatroid_rank, Polymatroid.toMatroid_rank] at hEq
  obtain ⟨U₁, hU₁T, hEq₁⟩ := exists_eq_submodInducedRank (f₁.pullback π).rank T
  obtain ⟨U₂, hU₂T, hEq₂⟩ := exists_eq_submodInducedRank (f₂.pullback π).rank (Finset.univ \ T)
  let A₁ : Finset E := U₁.image π
  let A₂ : Finset E := U₂.image π
  let A : Finset E := A₁ ∪ (Finset.univ \ (A₁ ∪ A₂)).filter fun e => f₁.rank {e} ≤ f₂.rank {e}
  -- Bound `f₁(A) ≤ f₁(A₁) + ∑_{e ∈ A \ A₁} mult e`
  have hf₁_le : f₁.rank A ≤ f₁.rank A₁ + ∑ e ∈ A \ A₁, mult e := by
    have hA_eq : A = A₁ ∪ (A \ A₁) := (Finset.union_sdiff_of_subset Finset.subset_union_left).symm
    conv_lhs => rw [hA_eq]
    calc f₁.rank (A₁ ∪ (A \ A₁)) ≤ f₁.rank A₁ + ∑ e ∈ A \ A₁, f₁.rank {e} :=
          f₁.rank_union_le_add_sum A₁ (A \ A₁)
      _ = f₁.rank A₁ + ∑ e ∈ A \ A₁, mult e := by
          congr 1
          refine Finset.sum_congr rfl fun e he => ?_
          have heA := (Finset.mem_sdiff.mp he).1
          have henot1 := (Finset.mem_sdiff.mp he).2
          rcases Finset.mem_union.mp heA with h1 | h2
          · exact (henot1 h1).elim
          · have hle := (Finset.mem_filter.mp h2).2
            simp [mult, hle]
  -- Bound `f₂(univ \ A) ≤ f₂(A₂) + ∑_{e ∈ (univ \ A) \ A₂} mult e`
  have hf₂_le : f₂.rank (Finset.univ \ A) ≤ f₂.rank A₂ + ∑ e ∈ (Finset.univ \ A) \ A₂, mult e := by
    have hsub : Finset.univ \ A ⊆ A₂ ∪ ((Finset.univ \ A) \ A₂) := fun e he => by
      by_cases h2 : e ∈ A₂
      · exact Finset.mem_union_left _ h2
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, h2⟩)
    calc f₂.rank (Finset.univ \ A) ≤ f₂.rank (A₂ ∪ ((Finset.univ \ A) \ A₂)) := f₂.rank_mono hsub
      _ ≤ f₂.rank A₂ + ∑ e ∈ (Finset.univ \ A) \ A₂, f₂.rank {e} :=
          f₂.rank_union_le_add_sum A₂ ((Finset.univ \ A) \ A₂)
      _ = f₂.rank A₂ + ∑ e ∈ (Finset.univ \ A) \ A₂, mult e := by
          congr 1
          refine Finset.sum_congr rfl fun e he => ?_
          have he1 : e ∉ A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).2
          have henot2 : e ∉ A₂ := (Finset.mem_sdiff.mp he).2
          have henot1 : e ∉ A₁ := fun h => he1 (Finset.mem_union_left _ h)
          have hnot_le : ¬ f₁.rank {e} ≤ f₂.rank {e} := by
            intro hle
            exact he1 (Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, fun hu =>
                (Finset.mem_union.mp hu).elim henot1 henot2⟩, hle⟩))
          have hlt : f₂.rank {e} ≤ f₁.rank {e} := by omega
          simp [mult, hlt]
  -- Every copy `(e, j)` with `e ∉ A₁ ∪ A₂` lies in `(T \ U₁) ∪ ((univ \ T) \ U₂)`
  have hcopies_le : ∑ e ∈ Finset.univ \ (A₁ ∪ A₂), mult e ≤
      (T \ U₁).card + ((Finset.univ \ T) \ U₂).card := by
    let D := (T \ U₁) ∪ ((Finset.univ \ T) \ U₂)
    have hdisjD : Disjoint (T \ U₁) ((Finset.univ \ T) \ U₂) :=
      Finset.disjoint_left.mpr fun p hp1 hp2 =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp2).1).2 (Finset.mem_sdiff.mp hp1).1
    have hcardD : D.card = (T \ U₁).card + ((Finset.univ \ T) \ U₂).card :=
      Finset.card_union_of_disjoint hdisjD
    let fibers : Finset E' :=
      (Finset.univ \ (A₁ ∪ A₂)).biUnion fun e => Finset.univ.image fun j : Fin (mult e) => (⟨e, j⟩ : E')
    have hfib_sub : fibers ⊆ D := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨e, he, hpimg⟩
      rcases Finset.mem_image.mp hpimg with ⟨j, _, rfl⟩
      have henot := (Finset.mem_sdiff.mp he).2
      have hp_not1 : (⟨e, j⟩ : E') ∉ U₁ := fun h =>
        henot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨e, j⟩, h, rfl⟩))
      have hp_not2 : (⟨e, j⟩ : E') ∉ U₂ := fun h =>
        henot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨e, j⟩, h, rfl⟩))
      by_cases hpT : (⟨e, j⟩ : E') ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hpT, hp_not1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpT⟩, hp_not2⟩)
    have hfib_card : fibers.card = ∑ e ∈ Finset.univ \ (A₁ ∪ A₂), mult e := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ h => by cases h; rfl),
          Finset.card_univ, Fintype.card_fin]
      · intro e₁ _ e₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
        exact hne (congrArg Sigma.fst h).symm
    rw [← hfib_card, ← hcardD]
    exact Finset.card_le_card hfib_sub
  -- Combine disjoint subsets `A \ A₁` and `(univ \ A) \ A₂` inside `univ \ (A₁ ∪ A₂)`
  have hdisj_parts : Disjoint (A \ A₁) ((Finset.univ \ A) \ A₂) :=
    Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
  have hsub_parts : (A \ A₁) ∪ ((Finset.univ \ A) \ A₂) ⊆ Finset.univ \ (A₁ ∪ A₂) := by
    intro e he
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, ?_⟩
    rcases Finset.mem_union.mp he with h1 | h2
    · have heA := (Finset.mem_sdiff.mp h1).1
      have henot1 := (Finset.mem_sdiff.mp h1).2
      rcases Finset.mem_union.mp heA with hA1 | hf
      · exact (henot1 hA1).elim
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).2
    · have henotA := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2
      have henot2 := (Finset.mem_sdiff.mp h2).2
      have henot1 : e ∉ A₁ := fun h => henotA (Finset.mem_union_left _ h)
      intro hu
      exact (Finset.mem_union.mp hu).elim henot1 henot2
  have hsum_parts : (∑ e ∈ A \ A₁, mult e) + (∑ e ∈ (Finset.univ \ A) \ A₂, mult e) ≤
      ∑ e ∈ Finset.univ \ (A₁ ∪ A₂), mult e := by
    rw [← Finset.sum_union hdisj_parts]
    exact Finset.sum_le_sum_of_subset hsub_parts
  -- Weak duality for `x`
  have hweak : ∑ e : E, x e ≤ f₁.rank A + f₂.rank (Finset.univ \ A) := by
    have hsplit : ∑ e : E, x e = (∑ e ∈ A, x e) + (∑ e ∈ Finset.univ \ A, x e) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ A)]
    have h1 := hx₁ A
    have h2 := hx₂ (Finset.univ \ A)
    omega
  refine ⟨x, hx₁, hx₂, A, ?_⟩
  change I.card = submodInducedRank (f₁.pullback π).rank T +
      submodInducedRank (f₂.pullback π).rank (Finset.univ \ T) at hEq
  rw [hEq₁, hEq₂] at hEq
  change I.card = ((T \ U₁).card + f₁.rank A₁) + (((Finset.univ \ T) \ U₂).card + f₂.rank A₂) at hEq
  omega

/-- **Simultaneous Integer and Real Polymatroid Intersection Minimax:**
There exist an integer vector `x ∈ P_ℕ(f₁) ∩ P_ℕ(f₂)` and bipartition `(A, E \ A)` such that
`∑ x_e = f₁(A) + f₂(E \ A)` AND `∑ y_e ≤ ∑ x_e` for every real vector `y ∈ P_ℝ(f₁) ∩ P_ℝ(f₂)`. -/
theorem edmonds_polymatroid_intersection_real (f₁ f₂ : Polymatroid E) :
    ∃ (x : E → ℕ) (A : Finset E),
      InIntPolytope f₁ x ∧ InIntPolytope f₂ x ∧
      ∑ e : E, x e = f₁.rank A + f₂.rank (Finset.univ \ A) ∧
      ∀ y : E → ℝ, InPolytope f₁ y → InPolytope f₂ y →
        ∑ e : E, y e ≤ ∑ e : E, (x e : ℝ) := by
  obtain ⟨x, hx₁, hx₂, A, hEq⟩ := edmonds_polymatroid_intersection f₁ f₂
  refine ⟨x, A, hx₁, hx₂, hEq, fun y hy₁ hy₂ => ?_⟩
  have hweak := polymatroid_intersection_weak_duality_real f₁ f₂ hy₁ hy₂ A
  have hcast : (∑ e : E, (x e : ℝ)) = (f₁.rank A : ℝ) + (f₂.rank (Finset.univ \ A) : ℝ) := by
    exact_mod_cast hEq
  linarith

end PolymatroidCore

end DATG.Core.MatroidIntersection
